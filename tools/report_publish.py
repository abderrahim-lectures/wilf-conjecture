"""Version state, PDF build and alphaXiv publication for the programme report.

state.json holds the current report version, the content hash of the LaTeX
body, the PDF path and the alphaXiv URL.  A new version is written only when
the hashed content changes; the PDF is rebuilt when missing or older than the
LaTeX; a new alphaXiv version is published when published_version < version.
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import urllib.request
from datetime import date
from pathlib import Path

ALPHAXIV_UPLOAD = "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads"
ALPHAXIV_MCP = "https://api.alphaxiv.org/mcp/v1"
TOKEN_FILE = Path.home() / ".config/openresearch/alphaxiv.json"

AI_DISCLOSURE = {
    "stages": {k: "ai" for k in ("idea", "literature", "experiments", "analysis", "writing")},
    "tools": [
        {"model": "Claude (Anthropic)", "harness": "Claude Code",
         "contribution": "programme design, literature search, proof drafting, "
                         "verification and LaTeX writing"},
        {"model": "DeepSeek and Kimi (OMM Ultramath)", "harness": "Open Math Model",
         "contribution": "proof search, exact computations and Lean formalization"},
    ],
}

LATEXMKRC = """$pdf_mode = 1;
$pdflatex = 'pdflatex -interaction=nonstopmode -halt-on-error %O %S';
$bibtex_use = 0;
@default_files = ('__TEX__');
$clean_ext = 'aux log out toc bbl blg bcf run.xml';
$out_dir = 'build';
$jobname = '__JOB__';
"""

URL_RE = re.compile(r"https?://(?:www\.)?alphaxiv\.org/[^\s\"'<>)\]]+")


def content_hash(doc: dict) -> str:
    """Hash the rendered LaTeX with a fixed version and date, so a change of
    the data or of the template starts a new version."""
    text = _document(doc, 0, "0000/00/00")
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _routes(repo: Path, key: str, version: int) -> dict:
    name = f"{key}-report-v{version}.pdf"
    return {
        "report_dir": repo / "report",
        "tex": repo / "report" / f"{key}-report.tex",
        "latexmkrc": repo / "report" / "latexmkrc",
        "state": repo / "report" / "state.json",
        "build_pdf": repo / "report" / "build" / name,
        "pdf": repo / "pdf" / name,
        "docs_pdf": repo / "docs" / "pdf" / name,
    }


def _jsonrpc_text(raw: str) -> tuple[str, bool]:
    """Return (text, is_error) from a JSON-RPC reply sent as JSON or SSE."""
    data = None
    for line in raw.splitlines():
        if line.startswith("data:"):
            try:
                data = json.loads(line[5:].strip())
                break
            except json.JSONDecodeError:
                continue
    if data is None:
        data = json.loads(raw)
    if "error" in data and "result" not in data:
        return json.dumps(data["error"]), True
    result = data.get("result", {})
    text = "\n".join(c.get("text", "") for c in result.get("content", [])
                     if c.get("type") == "text")
    return text, bool(result.get("isError"))


def _publish(repo: Path, state: dict, key: str) -> str:
    cfg = json.loads(TOKEN_FILE.read_text(encoding="utf-8"))
    token = cfg["accessToken"]
    pending = state.get("pending_pdf_id")
    if pending and pending.get("version") == state["version"]:
        pdf_id = pending["pdf_id"]
    else:
        data = (repo / state["pdf"]).read_bytes()
        # get_upload_instructions: the upload endpoint takes no Authorization
        # header; sending the API key returns 403.
        req = urllib.request.Request(
            ALPHAXIV_UPLOAD, data=data,
            headers={"Content-Type": "application/pdf", "User-Agent": "research-ideas/1.0"})
        up = json.loads(urllib.request.urlopen(req, timeout=120).read().decode())
        pdf_id = up.get("pdfId")
        if not pdf_id:
            raise RuntimeError("alphaXiv upload returned no pdfId: " + json.dumps(up)[:300])
        state["pending_pdf_id"] = {"version": state["version"], "pdf_id": pdf_id}
        _save(state, _routes(repo, key, state["version"])["state"])

    payload = {
        "pdf_id": pdf_id,
        "title": state["title"],
        "abstract": state["abstract_plain"],
        "authors": state["authors"],
        "ai_disclosure": AI_DISCLOSURE,
    }
    if state.get("alphaxiv_url"):
        payload["new_version_of"] = state["alphaxiv_url"]
    payload["url_slug"] = state["slug"]
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                       "params": {"name": "publish_paper", "arguments": payload}}).encode()
    req = urllib.request.Request(
        ALPHAXIV_MCP, data=body,
        headers={"Content-Type": "application/json",
                 "Accept": "application/json, text/event-stream",
                 "User-Agent": "research-ideas/1.0",
                 "Authorization": "Bearer " + token})
    raw = urllib.request.urlopen(req, timeout=300).read().decode()
    text, is_error = _jsonrpc_text(raw)
    if is_error:
        raise RuntimeError("alphaXiv publish_paper error: " + text[:600])
    m = URL_RE.search(text)
    if not m:
        raise RuntimeError("alphaXiv publish_paper returned no URL: " + text[:600])
    url = m.group(0).rstrip(".,;:")
    state["alphaxiv_url"] = url
    state["published_version"] = state["version"]
    state.pop("pending_pdf_id", None)
    return url


def _save(state: dict, path: Path) -> None:
    path.write_text(json.dumps(state, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


def _build(repo: Path, key: str, version: int, tex_name: str) -> int:
    """Compile the report with latexmk and copy the PDF; returns overfull count."""
    r = _routes(repo, key, version)
    r["report_dir"].mkdir(parents=True, exist_ok=True)
    job = f"{key}-report-v{version}"
    r["latexmkrc"].write_text(
        LATEXMKRC.replace("__TEX__", tex_name).replace("__JOB__", job), encoding="utf-8")
    proc = subprocess.run(["latexmk", tex_name], cwd=r["report_dir"],
                          capture_output=True, text=True, errors="replace")
    if proc.returncode != 0:
        raise SystemExit("update_report: latexmk failed:\n" + proc.stdout[-1500:] + proc.stderr[-1500:])
    if not r["build_pdf"].exists():
        raise SystemExit(f"update_report: latexmk produced no {r['build_pdf']}")
    r["pdf"].parent.mkdir(parents=True, exist_ok=True)
    r["docs_pdf"].parent.mkdir(parents=True, exist_ok=True)
    r["pdf"].write_bytes(r["build_pdf"].read_bytes())
    r["docs_pdf"].write_bytes(r["build_pdf"].read_bytes())
    for old in list((repo / "pdf").glob(f"{key}-report-v*.pdf")) + \
            list((repo / "docs" / "pdf").glob(f"{key}-report-v*.pdf")):
        if old != r["pdf"] and old != r["docs_pdf"]:
            old.unlink()
    log = (r["report_dir"] / "build" / f"{key}-report-v{version}.log").read_text(
        encoding="utf-8", errors="replace")
    return log.count("Overfull \\hbox")


def update(repo, key: str, doc: dict, publish: bool = False, force: bool = False) -> dict:
    """Write the report when its content changed, build the PDF, publish if asked."""
    repo = Path(repo)
    (repo / "report").mkdir(parents=True, exist_ok=True)
    state_file = repo / "report" / "state.json"
    state = json.loads(state_file.read_text(encoding="utf-8")) if state_file.exists() else {}
    digest = content_hash(doc)
    changed = force or state.get("content_sha256") != digest
    version = state.get("version", 0)
    if changed:
        version += 1
        routes = _routes(repo, key, version)
        routes["tex"].write_text(_document(doc, version), encoding="utf-8")
        state.update({
            "programme": key,
            "title": doc["title"],
            "slug": doc["slug"],
            "authors": doc["authors"],
            "abstract_plain": doc["abstract_plain"],
            "version": version,
            "content_sha256": digest,
            "date": date.today().isoformat(),
            "tex": routes["tex"].relative_to(repo).as_posix(),
            "pdf": routes["pdf"].relative_to(repo).as_posix(),
        })
        state.setdefault("history", []).append(
            {"version": version, "date": state["date"], "sha256": digest})
        _save(state, state_file)

    routes = _routes(repo, key, version)
    overfull = None
    if not routes["pdf"].exists() or routes["pdf"].stat().st_mtime < routes["tex"].stat().st_mtime:
        overfull = _build(repo, key, version, routes["tex"].name)

    published = False
    if publish and state.get("published_version") != version:
        _publish(repo, state, key)
        _save(state, state_file)
        published = True

    return {
        "programme": key,
        "changed": changed,
        "version": version,
        "pdf": state["pdf"],
        "published": published,
        "published_version": state.get("published_version"),
        "alphaxiv_url": state.get("alphaxiv_url"),
        "overfull_hbox": overfull,
    }


def _document(doc: dict, version: int, date_str: str | None = None) -> str:
    import report_tex as T

    date_tex = (date_str or date.today().isoformat()).replace("-", "/")
    tex = T.document(
        title=doc["title"], author_tex=doc["author_tex"], affil_tex=doc["affil_tex"],
        abstract_tex=doc["abstract_tex"], body_tex=doc["body_tex"],
        website=doc["website"], source=doc["source"],
        version=version, date=date_tex,
        pdf_title=doc["pdf_title"], pdf_author=doc["pdf_author"])
    T.assert_us_english(tex)
    return tex

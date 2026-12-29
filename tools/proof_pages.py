#!/usr/bin/env python3
"""Generate ordered proof pages and the result-proofs build manifest from axiom-path.json."""
import hashlib
import json
import posixpath
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_html import breadcrumb_html, esc, esc_text, page_head, schema_breadcrumbs
from lean_metadata import (EXPECTED_NODE_COUNT, SITE_URL, WILF_IDEA)
from lean_parser import LeanSourceIndex
from site_assets import CSS, THEME_JS

BADGE_STATUSES = {"proved", "refuted", "open"}


def load_axiom_nodes(repo):
    data = json.loads((Path(repo) / "axiom-path.json").read_text(encoding="utf-8"))
    nodes = data.get("nodes")
    if not isinstance(nodes, list):
        raise SystemExit("proof-pages: axiom-path.json must hold a nodes list")
    if len(nodes) != EXPECTED_NODE_COUNT:
        raise SystemExit(f"proof-pages: expected {EXPECTED_NODE_COUNT} nodes, found {len(nodes)}")
    by_id = {}
    for node in nodes:
        node_id = node.get("id")
        if not node_id or node_id in by_id:
            raise SystemExit(f"proof-pages: invalid or duplicate node id {node_id}")
        by_id[node_id] = node
    return nodes, by_id


def topological_order(target, by_id):
    """Return target and all dependencies in dependency-first order; raise on cycles."""
    state = {}
    order = []

    def visit(node_id, trail):
        if node_id not in by_id:
            raise SystemExit(f"proof-pages: unknown dependency {node_id}")
        if state.get(node_id) == 1:
            start = trail.index(node_id)
            raise SystemExit("proof-pages: dependency cycle: " + " -> ".join(trail[start:] + [node_id]))
        if state.get(node_id) == 2:
            return
        state[node_id] = 1
        for dependency in by_id[node_id].get("depends_on") or []:
            visit(dependency, trail + [node_id])
        state[node_id] = 2
        order.append(node_id)

    visit(target, [])
    return order


def page_filenames(ids):
    result = {}
    used = set()
    for node_id in ids:
        base = re.sub(r"[^A-Za-z0-9_.-]+", "_", node_id).strip("_") or "node"
        if base in used:
            base = base + "-" + hashlib.sha1(node_id.encode("utf-8")).hexdigest()[:8]
        used.add(base)
        result[node_id] = base + ".html"
    return result


def _resolve_file(path, current, sources):
    if path in sources:
        return path
    if path.startswith(("./", "../")) and current:
        candidate = posixpath.normpath(posixpath.join(posixpath.dirname(current), path))
        if candidate in sources:
            return candidate
    candidate = posixpath.normpath(path)
    if candidate in sources:
        return candidate
    stripped = posixpath.normpath(re.sub(r"^(?:\.\./|\./)+", "", path))
    if stripped in sources:
        return stripped
    matches = [relative for relative in sources
               if relative == path or relative.endswith("/" + path)]
    if len(matches) == 1:
        return matches[0]
    return None


def _render_lean_field(lean_text, parser, node_id):
    """Render Lean references; local declarations link to source pages, external refs stay text."""
    if not lean_text:
        return "", [], []
    sources = parser.sources
    current = None
    prefix = ""
    rendered = []
    local_refs = []
    unresolved = []
    unresolved_file = None
    for segment in [part.strip() for part in lean_text.split(";") if part.strip()]:
        match = re.match(r"^([^\s;]+\.lean):(.*)$", segment)
        if match:
            path, rest = match.group(1), match.group(2).strip()
            unresolved_file = None
            file_rel = _resolve_file(path, current, sources)
            if file_rel is None:
                rendered.append(esc(segment))
                if not path.startswith(("Mathlib", "TauCeti", "Init", "Lean", "Std", "Batteries")):
                    unresolved.append({"node": node_id, "path": path, "raw": segment})
                    unresolved_file = path
                current = None
                prefix = ""
                continue
            current = file_rel
            name_match = re.match(r"([A-Za-z_][\w'.!]*)", rest)
            if not name_match:
                rendered.append(esc(segment))
                continue
            name = name_match.group(1)
            tail = rest[name_match.end():]
            try:
                full, _line, anchor = parser.resolve_declaration(file_rel, name, prefix)
            except SystemExit as error:
                raise SystemExit(f"proof-pages: missing declaration anchor in node {node_id}: {error}") from error
            prefix = full.rsplit(".", 1)[0] if "." in full else ""
            href = f"../code/source/{file_rel}.html#{anchor}"
            rendered.append(
                f"{esc(path)}:<a class=\"lean-declaration-link\" href=\"{esc(href)}\" "
                f"title=\"{esc(file_rel)}\">{esc(name)}</a>{esc(tail)}"
            )
            local_refs.append({
                "relative": file_rel,
                "declaration": full,
                "name": name,
                "anchor": anchor,
                "url": f"code/source/{file_rel}.html#{anchor}",
            })
            continue
        if current and re.fullmatch(r"[A-Za-z_][\w'.!]*", segment):
            try:
                full, _line, anchor = parser.resolve_declaration(current, segment, prefix)
            except SystemExit as error:
                raise SystemExit(f"proof-pages: missing declaration anchor in node {node_id}: {error}") from error
            prefix = full.rsplit(".", 1)[0] if "." in full else ""
            href = f"../code/source/{current}.html#{anchor}"
            rendered.append(
                f"<a class=\"lean-declaration-link\" href=\"{esc(href)}\" "
                f"title=\"{esc(current)}\">{esc(segment)}</a>"
            )
            local_refs.append({
                "relative": current,
                "declaration": full,
                "name": segment,
                "anchor": anchor,
                "url": f"code/source/{current}.html#{anchor}",
            })
            continue
        if unresolved_file and re.fullmatch(r"[A-Za-z_][\w'.!]*", segment):
            unresolved.append({"node": node_id, "path": unresolved_file, "raw": segment})
            rendered.append(esc(segment))
            continue
        rendered.append(esc(segment))
    return "; ".join(rendered), local_refs, unresolved


def _render_status(status):
    cls = status if status in BADGE_STATUSES else ""
    return f'<span class="badge {esc(cls)}">{esc(status or "unknown")}</span>'


def build_proof_pages(repo, parser=None):
    repo = Path(repo)
    parser = parser or LeanSourceIndex(repo)
    nodes, by_id = load_axiom_nodes(repo)
    filenames = page_filenames([node["id"] for node in nodes])
    docs = repo / "docs"
    proofs_root = docs / "proofs"
    proofs_root.mkdir(parents=True, exist_ok=True)
    expected = set()
    pages = []
    unresolved_refs = []
    local_link_count = 0
    precomputed = {}
    for node in nodes:
        node_id = node["id"]
        name_html = esc(node.get("name") or node_id)
        statement_source = node.get("statement") or node.get("title") or ""
        statement_html = esc(statement_source)
        task_html = esc(node.get("task") or "") if node.get("task") else ""
        lean_html, local_refs, unresolved = _render_lean_field(node.get("lean"), parser, node_id)
        unresolved_refs.extend(unresolved)
        local_link_count += len(local_refs)
        precomputed[node_id] = {
            "name_html": name_html,
            "statement_html": statement_html,
            "task_html": task_html,
            "lean_html": lean_html,
            "local_refs": local_refs,
            "source": node.get("source"),
            "lean_url": node.get("lean_url"),
        }
    for node in nodes:
        node_id = node["id"]
        order = topological_order(node_id, by_id)
        cached = precomputed[node_id]
        filename = filenames[node_id]
        page_rel = "proofs/" + filename
        canonical = SITE_URL + page_rel
        short_name = node.get("name") or node_id
        title = f"{node_id} — {short_name} — Lean proof chain | Wilf's conjecture"
        description = (
            f"Ordered proof chain for {node_id}: {len(order)} steps in dependency-first "
            f"order with exact statements, statuses and local Lean source links."
        )
        crumbs = [("Home", SITE_URL), ("Proof chains", SITE_URL + "proofs/"), (node_id, canonical)]
        schemas = [
            {"@type": "WebPage", "@id": canonical, "url": canonical, "name": title,
             "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
             "breadcrumb": {"@id": canonical + "#breadcrumb"}},
            schema_breadcrumbs(crumbs),
        ]
        steps = []
        for step_id in order:
            step = by_id[step_id]
            info = precomputed[step_id]
            classes = "proof-step target-step" if step_id == node_id else "proof-step"
            target_badge = ' <span class="badge">target</span>' if step_id == node_id else ""
            statement = f'<p>{info["statement_html"]}</p>' if info["statement_html"] else ""
            lean = (f'<div class="proof-lean"><code>{info["lean_html"]}</code></div>'
                    if info["lean_html"] else "")
            source = (f'<div class="proof-source"><code>{esc(info["source"])}</code></div>'
                      if info["source"] else "")
            lean_url = (f'<p><a href="{esc(info["lean_url"])}" target="_blank" rel="noopener">'
                        'External Lean reference</a></p>' if info["lean_url"] else "")
            task = (f'<p class="proof-task"><strong>Missing step.</strong> '
                    f'{info["task_html"]}</p>' if info["task_html"] else "")
            steps.append(
                f'<li id="step-{esc(step_id)}" class="{classes}">'
                f'<div class="proof-step-head"><span class="proof-kind">{esc(step.get("kind", "result"))}</span> '
                f'<strong>{info["name_html"]}</strong> {_render_status(step.get("status"))}{target_badge}</div>'
                f'{statement}{lean}{source}{lean_url}{task}</li>'
            )
        body = f"""<body><nav><div class="wrap"><a class="brand" href="{esc(posixpath.relpath("index.html", posixpath.dirname(page_rel)))}"><span class="prompt">❯</span> wilf <span class="brand-dim">/ proof chain</span></a>
<div class="navlinks"><a href="./">All proof chains</a><a href="../code/index.html">All sources</a><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">{esc(node.get("kind", "result"))} · {esc(node.get("status", "unknown"))} · dependency order</span>
<h1>{cached["name_html"]}</h1>
<p class="paper-idea"><strong>The idea.</strong> {WILF_IDEA}</p>
<p class="paper-doc-summary">Target node <code>{esc(node_id)}</code> with {len(order) - 1} dependencies. Dependencies come before the target; shared dependencies appear once.</p>
<ol class="proof-steps">{''.join(steps)}</ol>
<p><a class="btn" href="./">All proof chains</a></p>
</div></section></main><script>{THEME_JS}</script></body></html>"""
        head = page_head(title, description, canonical, schemas, CSS)
        target = docs / page_rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(head + body, encoding="utf-8")
        expected.add(target)
        pages.append({
            "id": node_id,
            "kind": node.get("kind"),
            "status": node.get("status"),
            "name": node.get("name") or node_id,
            "url": f"proofs/{filename}",
            "dependencies": list(node.get("depends_on") or []),
            "order": order,
            "lean_refs": cached["local_refs"],
        })
    _write_proof_index(docs, nodes, precomputed, filenames, expected)
    _clean_proof_outputs(docs, expected)
    by_status = {}
    by_kind = {}
    for node in nodes:
        by_status[node.get("status")] = by_status.get(node.get("status"), 0) + 1
        by_kind[node.get("kind")] = by_kind.get(node.get("kind"), 0) + 1
    manifest = {
        "project": "wilf-conjecture",
        "source": "axiom-path.json",
        "nodes": len(nodes),
        "proof_pages": len(pages),
        "by_status": by_status,
        "by_kind": by_kind,
        "local_lean_links": local_link_count,
        "cycles": [],
        "missing_declaration_anchors": [],
        "unresolved_local_refs": unresolved_refs,
        "pages": pages,
    }
    (repo / "tools" / "result-proofs.json").write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(
        f"proof pages: {len(pages)} pages; {len(nodes)} nodes; "
        f"{local_link_count} local Lean declaration links; "
        f"{len(unresolved_refs)} unresolved local file refs"
    )
    return {
        "proof_pages": len(pages),
        "nodes": len(nodes),
        "local_lean_links": local_link_count,
        "unresolved_refs": len(unresolved_refs),
    }


def _write_proof_index(docs, nodes, precomputed, filenames, expected):
    canonical = SITE_URL + "proofs/"
    title = "All Lean proof chains — Wilf's conjecture"
    description = (
        f"Index of {len(nodes)} proof-chain pages from axiom-path.json, each listing "
        "dependencies before the target with exact statements, statuses and Lean source links."
    )
    crumbs = [("Home", SITE_URL), ("Proof chains", canonical)]
    schemas = [
        {"@type": "WebPage", "@id": canonical, "url": canonical, "name": title,
         "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
         "breadcrumb": {"@id": canonical + "#breadcrumb"}},
        schema_breadcrumbs(crumbs),
    ]
    rows = []
    for node in nodes:
        node_id = node["id"]
        info = precomputed[node_id]
        rows.append(
            f'<li><a class="proof-link" href="{esc(filenames[node_id])}">'
            f'<code>{esc(node_id)}</code> — {info["name_html"]}</a> '
            f'<span class="proof-kind">{esc(node.get("kind", "result"))}</span> '
            f'{_render_status(node.get("status"))}</li>'
        )
    body = f"""<body><nav><div class="wrap"><a class="brand" href="../index.html"><span class="prompt">❯</span> wilf <span class="brand-dim">/ proof chains</span></a>
<div class="navlinks"><a href="../code/index.html">All sources</a><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">Proof chains · {len(nodes)} nodes · dependency order</span>
<h1>All proof chains</h1>
<p class="paper-idea"><strong>The idea.</strong> {WILF_IDEA}</p>
<p class="paper-doc-summary">Every page lists the target node and its dependencies in dependency-first topological order, with exact statements, statuses and local Lean source links.</p>
<ul class="module-list">{''.join(rows)}</ul>
</div></section></main><script>{THEME_JS}</script></body></html>"""
    head = page_head(title, description, canonical, schemas, CSS)

    target = docs / "proofs" / "index.html"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(head + body, encoding="utf-8")
    expected.add(target)


def _clean_proof_outputs(docs, expected):
    proofs_root = docs / "proofs"
    if not proofs_root.exists():
        return
    for path in proofs_root.rglob("*.html"):
        if path not in expected:
            path.unlink()
    for directory in sorted(
        (p for p in proofs_root.rglob("*") if p.is_dir()),
        key=lambda p: len(p.parts), reverse=True,
    ):
        try:
            directory.rmdir()
        except OSError:
            pass


def main():
    repo = Path(__file__).resolve().parent.parent
    build_proof_pages(repo)


if __name__ == "__main__":
    main()

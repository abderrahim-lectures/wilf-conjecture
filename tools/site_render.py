"""Citation, KaTeX, Markdown and text helpers for the wilf-conjecture site.

The public helpers here are re-exported by tools/make_site.py.
"""
import html
import json
import re
import subprocess

from site_data import KATEX_JS, REF_BY_KEY, REPO

TEX_FIX = [
    (r"\\'e", "é"), (r"\\'E", "É"), (r"\\'a", "á"), (r"\\'i", "í"), (r"\\'o", "ó"), (r"\\'u", "ú"),
    (r"\\`e", "è"), (r'\\"u', "ü"), (r"\\~n", "ñ"), (r"\\c\{c\}", "ç"),
    (r"\\'\{e\}", "é"), (r"\\'\{a\}", "á"),
    (r"\\emph\{([^{}]*)\}", r"<em>\1</em>"),
    (r"\\textit\{([^{}]*)\}", r"<em>\1</em>"),
    (r"\\textbf\{([^{}]*)\}", r"<strong>\1</strong>"),
    (r"\\,", " "), (r"\\;", " "), (r"\\!", ""), (r"~", " "),
]

MATH_RE = re.compile(r"\$\$(.+?)\$\$|\$([^$]+?)\$", re.S)
CITE_RE = re.compile(r"\[\[([a-z0-9_]+(?:,[a-z0-9_]+)*)\]\]")


def esc(s: str) -> str:
    return html.escape(s, quote=True)


def cite_tokens(text: str) -> str:
    def repl(m):
        keys = m.group(1).split(",")
        parts = []
        for k in keys:
            r = REF_BY_KEY.get(k)
            if not r:
                parts.append(f"[{esc(k)}]")
                continue
            title = esc(re.sub(r"<[^>]+>", "", r["cite"]))
            if r.get("url"):
                parts.append(f'<a class="cite" href="{esc(r["url"])}" target="_blank" rel="noopener" title="{title}">[{esc(r["label"])}]</a>')
            else:
                parts.append(f'<span class="cite" title="{title}">[{esc(r["label"])}]</span>')
        return " ".join(parts)
    return CITE_RE.sub(repl, text)


def link_papers(text: str) -> str:
    return re.sub(r"\bPaper (\d{1,2})\b", r'<a class="plink" href="#paper-\1">Paper \1</a>', text)


def tex_text(s: str) -> str:
    for a, b in TEX_FIX:
        s = re.sub(a, b, s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"\*([^*\n]+)\*", r"<em>\1</em>", s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"[ \t\n]+", " ", s)
    return s


def fix_math(tex: str) -> str:
    return tex.replace("\\vm", "\\operatorname{vm}").replace("\\PF", "\\operatorname{PF}")


def collect_math(texts):
    out = []
    for t in texts:
        for m in MATH_RE.finditer(t):
            tex = m.group(1) if m.group(1) is not None else m.group(2)
            out.append([fix_math(tex), m.group(1) is not None])
    return out


def render_all(formulas):
    if not formulas:
        return []
    node_src = r"""
const katex = require(process.argv[1]);
let data = '';
process.stdin.on('data', c => data += c);
process.stdin.on('end', () => {
  const items = JSON.parse(data);
  const out = items.map(([tex, display]) => {
    try { return katex.renderToString(tex, {displayMode: display, throwOnError: false, strict: 'ignore', trust: false, macros: {'\\vm': '\\operatorname{vm}', '\\PF': '\\operatorname{PF}'}}); }
    catch (e) { return '<code>' + String(tex).replace(/[&<>]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;'}[c])) + '</code>'; }
  });
  process.stdout.write(JSON.stringify(out));
});
"""
    p = subprocess.run(["node", "-e", node_src, str(KATEX_JS)], input=json.dumps(formulas), capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit("node katex failed: " + p.stderr[:500])
    return json.loads(p.stdout)


def md_text(seg: str, state: dict) -> str:
    """Render **bold**, `code` and *em* in a text segment; bold/code state crosses math tokens."""
    out = []
    i = 0
    n = len(seg)
    while i < n:
        if state["code"]:
            j = seg.find("`", i)
            if j < 0:
                out.append(esc(seg[i:]))
                break
            out.append(esc(seg[i:j]))
            out.append("</code>")
            state["code"] = False
            i = j + 1
            continue
        jb = seg.find("**", i)
        jc = seg.find("`", i)
        j = min([x for x in (jb, jc) if x >= 0], default=-1)
        chunk = seg[i:] if j < 0 else seg[i:j]
        chunk = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"<em>\1</em>", chunk)
        out.append(chunk)
        if j < 0:
            break
        if j == jc and (jb < 0 or jc < jb):
            state["code"] = True
            out.append("<code>")
            i = j + 1
        else:
            out.append("</strong>" if state["bold"] else "<strong>")
            state["bold"] = not state["bold"]
            i = j + 2
    return "".join(out)


def render_mixed(text: str, cache) -> str:
    text = cite_tokens(text)
    text = link_papers(text)
    out, last = [], 0
    state = {"bold": False, "code": False}
    for m in MATH_RE.finditer(text):
        out.append(md_text(text[last:m.start()], state))
        tex = fix_math(m.group(1) if m.group(1) is not None else m.group(2))
        disp = m.group(1) is not None
        h = cache.get((tex, disp))
        if h is None:
            h = esc(tex)
        if disp:
            out.append('<div class="math-display">' + h + "</div>")
        else:
            out.append(h)
        last = m.end()
    out.append(md_text(text[last:], state))
    if state["bold"]:
        out.append("</strong>")
    if state["code"]:
        out.append("</code>")
    res = "".join(out).strip()
    res = re.sub(r"<strong>\s*</strong>", "", res)
    return res


def extract(tex_name):
    s = (REPO / "paper" / f"{tex_name}.tex").read_text(encoding="utf-8")
    a = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", s, re.S).group(1).strip()
    macros = re.findall(r"\\newcommand\{?\\([A-Za-z]+)\}?\s*\{([^{}]*)\}", s)
    for name, body in macros:
        a = re.sub(r"\\" + name + r"(?![A-Za-z])", lambda _m, b=body: b, a)
    return a


def extract_title(tex_name):
    s = (REPO / "paper" / f"{tex_name}.tex").read_text(encoding="utf-8")
    m = re.search(r"\\title\{(.+?)\}\s*(?:\n|$)", s)
    t = m.group(1).strip() if m else tex_name
    return t.replace("\\'e", "é").replace("\\'E", "É").replace("--", "–")


def latest_pdf(slug):
    cands = []
    for p in (REPO / "pdf").glob(f"{slug}-v*.pdf"):
        m = re.search(r"-v(\d+)\.pdf$", p.name)
        if m:
            cands.append((int(m.group(1)), p.name))
    return max(cands)[1] if cands else f"{slug}-v1.pdf"


def table(headers, rows, cls="tbl"):
    th = "".join(f"<th>{h}</th>" for h in headers)
    trs = "".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>" for r in rows)
    return f'<div class="table-wrap"><table class="{cls}"><thead><tr>{th}</tr></thead><tbody>{trs}</tbody></table></div>'

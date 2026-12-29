"""Homepage and JSON-LD assembly for the wilf-conjecture site.

Turns site_data, rendered math and axiom-path statistics into docs/index.html.
"""
import html
import json
import re

from site_data import (
    ADRABI_AFFILIATION, BIBTEX, CONJECTURES, DEFS, FAHID_AFFILIATION,
    FORMAL, FORMALIZATION_STATUS, IDEA, METHODS, MILESTONES, PAPERS,
    PROGRESS_ROWS, RANGES, REFERENCES, REPO, SEO_TITLE, SIMPLE_OPEN,
    SIMPLE_PROVED, SIMPLE_REFUTED, SITE_URL, TIMELINE, TITLE,
)
from site_assets import CSS, PDF_JS, THEME_JS
from site_render import collect_math, esc, extract, extract_title, latest_pdf, render_all, render_mixed, table


def plain_title(text):
    """Turn a paper title into readable text for dialog titles and labels."""
    text = re.sub(r"\*\*(.+?)\*\*", r"\1", text)
    text = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"\1", text)
    text = re.sub(r"`([^`]+)`", r"\1", text)
    text = re.sub(r"\\(?:operatorname|mathrm|text|mathcal)\s*\{([^{}]*)\}", r"\1", text)
    for letter, symbol in (("F", "𝔽"), ("R", "ℝ"), ("C", "ℂ"), ("Q", "ℚ"), ("Z", "ℤ")):
        text = re.sub(r"(?:\\mathbb|\bmathbb)\s*\{?" + letter + r"\}?", symbol, text)
    replacements = {
        r"\dim": "dim", r"\ker": "ker", r"\oplus": "⊕", r"\otimes": "⊗",
        r"\times": "×", r"\ge": "≥", r"\le": "≤", r"\to": "→",
        r"\Rightarrow": "⇒", r"\lambda": "λ", r"\varphi": "φ", r"\alpha": "α",
        r"\beta": "β", r"\tau": "τ", r"\pi": "π", r"\infty": "∞", r"\Phi": "Φ",
    }
    for source, replacement in replacements.items():
        text = text.replace(source, replacement)
    subscript = str.maketrans("0123456789+-=()n", "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₙ")
    superscript = str.maketrans("0123456789+-=()n", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿ")

    def convert_script(match):
        table = subscript if match.group(1) == "_" else superscript
        return match.group(2).translate(table)

    text = re.sub(r"([_^])\{?([A-Za-z0-9,+\-=]+)\}?", convert_script, text)
    text = re.sub(r"\\([A-Za-z]+)", r"\1", text)
    text = text.replace("{", "").replace("}", "").replace("\\", "")
    text = text.replace("_", "").replace("^", "")
    return re.sub(r"\s+", " ", text.replace("$", "")).strip()


def load_axiom_stats():
    data = json.loads((REPO / "axiom-path.json").read_text(encoding="utf-8"))
    nodes = data["nodes"]
    ids = {n["id"] for n in nodes}
    refkeys = {n.get("key") for n in nodes if n.get("kind") == "reference"}
    n_nodes = len(nodes)
    n_deps = sum(len([x for x in (n.get("depends_on") or []) if x in ids]) for n in nodes)
    n_cites = sum(1 for n in nodes for r in (n.get("refs") or []) if r in refkeys)
    n_lean = sum(1 for n in nodes if n.get("lean"))
    by_status = {}
    for n in nodes:
        s = n.get("status") or "?"
        by_status[s] = by_status.get(s, 0) + 1
    return {
        "n_nodes": n_nodes,
        "n_deps": n_deps,
        "n_cites": n_cites,
        "n_lean": n_lean,
        "by_status": by_status,
        "n_open": by_status.get("open", 0),
        "n_missing": by_status.get("missing", 0),
        "n_refuted": by_status.get("refuted", 0),
        "n_lean_files": len([p for p in (REPO / "lean").rglob("*.lean") if "native" not in p.parts]),
    }


def build_papers():
    return [{"slug": s, "tag": t, "kicker": k, "simple": sm, "title": extract_title(s),
             "abstract": extract(s), "pdf": latest_pdf(s)}
            for s, t, k, sm in PAPERS]


def collect_texts(papers):
    texts = [p["abstract"] for p in papers] + [p["simple"] for p in papers] + [p["title"] for p in papers] + [IDEA, FORMAL, METHODS]
    texts += SIMPLE_PROVED + SIMPLE_REFUTED + SIMPLE_OPEN + MILESTONES
    texts += [f'{d} {t} {x}' for (_, d, t, x) in TIMELINE]
    texts += [c[0] + " " + c[3] for c in CONJECTURES]
    texts += [d[0] + " " + d[1] for d in DEFS]
    texts += [r["cite"] + " " + r["simple"] for r in REFERENCES]
    texts += ["Depth $q$", "All-profile $\\Phi_q(n)$", "Corrected $W_0\\ge B_q(n)$"]
    for row in PROGRESS_ROWS:
        texts.append(row[0] + " " + row[1] + " " + row[2] + " " + row[3])
    for row in RANGES:
        texts.append(row[0] + " " + row[1] + " " + row[2])
    return texts


def build_cache(papers):
    texts = collect_texts(papers)
    formulas = collect_math(texts)
    rendered = render_all(formulas)
    cache = {}
    for (tex, disp), h in zip(formulas, rendered):
        cache[(tex, disp)] = h
    return cache, len(formulas)


def build_jsonld(papers, seo_description):
    jsonld = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": TITLE,
        "description": seo_description,
        "url": SITE_URL,
        "inLanguage": "en",
        "author": [
            {"@type": "Person", "name": "Abderrahim Adrabi",
             "affiliation": [{"@type": "CollegeOrUniversity", "name": "Mohammed V University in Rabat, Morocco"}]},
            {"@type": "Person", "name": "Brahim Fahid",
             "affiliation": [{"@type": "CollegeOrUniversity", "name": "Superior School of Technology, Ibn Tofail University, Kenitra, Morocco"}]}
        ],
        "about": {"@type": "Thing", "name": "Wilf's conjecture"},
        "hasPart": [
            {"@type": "ScholarlyArticle", "name": p["title"], "url": f"{SITE_URL}pdf/{p['pdf']}"}
            for p in papers
        ]
    }
    jsonld_text = json.dumps(jsonld, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return jsonld_text


def build_page(papers, stats, cache):
    by_status = stats["by_status"]
    n_nodes = stats["n_nodes"]
    n_deps = stats["n_deps"]
    n_cites = stats["n_cites"]
    n_lean = stats["n_lean"]
    n_open = stats["n_open"]
    n_missing = stats["n_missing"]
    n_refuted = stats["n_refuted"]
    n_lean_files = stats["n_lean_files"]

    def lis(items):
        return "".join(f"<li>{render_mixed(t, cache)}</li>" for t in items)

    timeline_items = []
    for pno, date, title, text in TIMELINE:
        pdf = papers[pno - 1]["pdf"]
        timeline_items.append(
            f'<li id="paper-{pno}"><div class="tl-head"><span class="tl-date">{esc(date)}</span>'
            f'<span class="tl-title">{render_mixed(title, cache)}</span></div>'
            f'<div class="tl-text">{render_mixed(text, cache)}'
            f' <a class="tl-pdf" href="pdf/{pdf}">Read the paper (PDF)</a></div></li>')
    timeline_html = "".join(timeline_items)

    def result_list(items, cls):
        out = []
        for t in items:
            mm = re.match(r"^\*\*(.+?)\*\*:?\s*(.*)$", t, re.S)
            if mm:
                lead, body = mm.group(1), mm.group(2)
            else:
                lead, body = "", t
            lead_html = f'<strong class="res-lead">{render_mixed(lead, cache)}</strong> ' if lead else ""
            out.append(f"<li>{lead_html}{render_mixed(body, cache)}</li>")
        return f'<ul class="res-list {cls}">' + "".join(out) + "</ul>"
    proved_cards = result_list(SIMPLE_PROVED, "proved")
    refuted_cards = result_list(SIMPLE_REFUTED, "refuted")
    open_cards = result_list(SIMPLE_OPEN, "open")

    status_counts = {"proved": 0, "done": 0, "partial": 0, "open": 0, "not-started": 0}
    paper_items = []
    for p in papers:
        status_cls, status_label, status_detail = FORMALIZATION_STATUS.get(
            p["slug"], ("not-started", "not started", "no formalization status row yet"))
        status_counts[status_cls] += 1
        plain = plain_title(p["title"])
        pdf_href = f"pdf/{esc(p['pdf'])}"
        paper_items.append(
            f'<li><strong>{render_mixed(p["title"], cache)}</strong> — {esc(p["tag"])}. '
            f'<span class="badge {status_cls}" title="{esc(status_detail)}">Lean: {esc(status_label)}</span> '
            f'<a class="pdf-link" href="{pdf_href}" data-pdf="{pdf_href}" '
            f'data-title="{esc(plain)}" aria-label="Open PDF: {esc(plain)}">PDF</a> · '
            f'<a class="lean-code-link" href="code/{esc(p["slug"])}/" '
            f'aria-label="Read Lean code: {esc(plain)}">Lean code</a> · '
            f'<a href="https://github.com/abderrahim-lectures/wilf-conjecture/blob/main/paper/{esc(p["slug"])}.tex" '
            f'target="_blank" rel="noopener" aria-label="Read LaTeX source: {esc(plain)}">source</a></li>')
    papers_html = '<ul class="paper-list">' + "".join(paper_items) + '</ul>'
    formalization_summary = (
        f'<p class="sec-sub">Lean formalization status: '
        f'{status_counts["proved"]} proved · {status_counts["done"]} done · {status_counts["partial"]} partial · '
        f'{status_counts["open"]} open · {status_counts["not-started"]} not started.</p>')

    defs_html = table(["Symbol", "Meaning"],
                      [(render_mixed(a, cache), render_mixed(b, cache)) for a, b in DEFS],
                      cls="tbl defs")

    prog_rows = []
    for depth, phi, bq, note in PROGRESS_ROWS:
        def badge(txt):
            t = txt.lower()
            cls = "yes" if t.startswith("yes") else ("no" if t.startswith("open") else "part")
            return f'<span class="cellstate {cls}">{render_mixed(txt, cache)}</span>'
        prog_rows.append((render_mixed(depth, cache), badge(phi), badge(bq), render_mixed(note, cache)))
    progress_table = table([render_mixed("Depth $q$", cache), render_mixed("All-profile $W_0\\ge\\Phi_q(n)$", cache),
                            render_mixed("Corrected $W_0\\ge B_q(n)$", cache), "Notes"], prog_rows)

    ranges_rows = [(render_mixed(a, cache), render_mixed(b, cache), render_mixed(c, cache)) for a, b, c in RANGES]
    ranges_table = table(["Condition", "Result", "Source"], ranges_rows)

    conc_cards = []
    for stmt, who, state, ours in CONJECTURES:
        cls = "open"
        sl = state.lower()
        if sl.startswith("proved"):
            cls = "proved"
        elif sl.startswith("refuted"):
            cls = "refuted"
        elif sl.startswith("partial"):
            cls = "partial"
        conc_cards.append(
            f'<li><span class="conc-stmt">{render_mixed(stmt, cache)}</span> '
            f'<span class="badge {cls}">{render_mixed(state, cache)}</span> '
            f'<span class="conc-who">({render_mixed(who, cache)})</span>. '
            f'<span class="conc-ours"><span class="conc-label">What this series adds</span>'
            f'{render_mixed(ours, cache)}</span></li>')
    conc_html = '<ul class="conc-list">' + "".join(conc_cards) + '</ul>'

    ref_items = []
    for i, r in enumerate(REFERENCES, 1):
        link = f'<a href="{esc(r["url"])}" target="_blank" rel="noopener">{render_mixed(r["cite"], cache)}</a>' if r.get("url") else render_mixed(r["cite"], cache)
        ref_items.append(
            f'<li class="ref-item" id="ref-{esc(r["key"])}">'
            f'<span class="ref-num">[{i}]</span> <span class="ref-cite">{link}</span>'
            f'<span class="ref-simple">{render_mixed(r["simple"], cache)}</span></li>')
    references_html = '<ol class="refs">' + "".join(ref_items) + "</ol>"

    order = [("proved", "#1b7a45"), ("checked", "#0f766e"), ("cited", "#6b3fc6"),
             ("refuted", "#b42318"), ("open", "#1d5db3"), ("missing", "#a15c07")]
    bar_parts, legend_parts = [], []
    for s, col in order:
        c = by_status.get(s, 0)
        if not c:
            continue
        pct = 100.0 * c / n_nodes
        bar_parts.append(f'<span style="width:{pct:.2f}%;background:{col}" title="{s}: {c}"></span>')
        legend_parts.append(f'<span><i style="background:{col}"></i>{s} {c}</span>')
    status_bar = '<div class="statusbar">' + "".join(bar_parts) + '</div><div class="legend">' + "".join(legend_parts) + "</div>"
    seo_description = f"{len(papers)} papers on Wilf's conjecture: Apéry bounds through depth 28, counterexamples, sparse ranges and exact Lean formalizations."
    jsonld_text = build_jsonld(papers, seo_description)

    idea_html = render_mixed(IDEA, cache)
    formal_html = render_mixed(FORMAL, cache)
    methods_html = render_mixed(METHODS, cache)

    page = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="theme-color" content="#fbfdfb">
<title>__SEOTITLE__</title>
<meta name="description" content="__SEODESC__">
<meta name="robots" content="index,follow,max-image-preview:large">
<meta name="author" content="Abderrahim Adrabi, Brahim Fahid">
<meta name="keywords" content="Wilf's conjecture, numerical semigroups, Apéry set, Eliahou number, Lean 4, formalized mathematics">
<link rel="canonical" href="__SITEURL__">
<meta property="og:title" content="__SEOTITLE__">
<meta property="og:description" content="__SEODESC__">
<meta property="og:type" content="website">
<meta property="og:url" content="__SITEURL__">
<meta property="og:site_name" content="Wilf's conjecture series">
<meta property="og:locale" content="en_US">
<meta name="twitter:card" content="summary">
<meta name="twitter:title" content="__SEOTITLE__">
<meta name="twitter:description" content="__SEODESC__">
<script type="application/ld+json">__JSONLD__</script>
<link rel="stylesheet" href="assets/katex/katex.min.css">
<style>__CSS__</style>
</head>
<body>
<nav>
  <div class="wrap">
    <a class="brand" href="#top"><span class="prompt">❯</span> wilf <span class="brand-dim">/ conjecture series</span></a>
    <div class="navlinks">
      <a href="#problem">Problem</a>
      <a href="#papers">Papers</a>
      <a href="#timeline">Timeline</a>
      <a href="#results">Results</a>
      <a href="#conjectures">Conjectures</a>
      <a href="#progress">Progress</a>
      <a href="#lean">Lean</a>
      <a href="code/">Lean code</a>
      <a href="proofs/">Proof chains</a>
      <a href="#references">References</a>
      <button class="theme-toggle" type="button" aria-label="Change color scheme" title="Change color scheme">theme: light</button>
      <a class="gh" href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">GitHub</a>
    </div>
  </div>
</nav>

<header class="hero" id="top">
  <div class="wrap">
    <span class="eyebrow">Research series · 2026</span>
    <h1>__TITLE__</h1>
    <p class="sub">__NPAPERS__ self-contained papers on Wilf's conjecture: explicit Apéry bounds through depth twenty-eight, exact refutations, near-miss structure, and sparse ranges up to depth forty, with Lean checks and exact certificates.</p>
    <div class="authors">
      <div>Abderrahim Adrabi <span>· __ADRABI_AFFIL__</span></div>
      <div>Brahim Fahid <span>· __FAHID_AFFIL__</span></div>
    </div>
    <div class="hero-actions">
      <a class="btn primary" href="#results">Results in simple terms</a>
      <a class="btn" href="#papers">Papers</a>
      <a class="btn" href="#timeline">Timeline</a>
      <a class="btn" href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">Source on GitHub</a>
    </div>
    <ul class="status-list">
      <li><strong>Wilf's conjecture is open.</strong> The series proves the results below; the general conjecture is not proved.</li>
      <li><strong>__NPAPERS__</strong> self-contained papers.</li>
      <li><strong>__NREFS__</strong> references.</li>
      <li><strong>__LEAN__</strong> statements with a Lean reference.</li>
    </ul>
  </div>
</header>

<section id="problem">
  <div class="wrap">
    <h2>The problem and notation</h2>
    <p class="sec-sub">The conjecture, the symbols used throughout the series, and the formal core of the programme.</p>
    <div class="prose">__IDEA__</div>
    __DEFS__
    <div class="prose"><p>__FORMAL__</p><p>__METHODS__</p></div>
  </div>
</section>

<section id="papers">
  <div class="wrap">
    <h2>Papers</h2>
    <p class="sec-sub">The series papers in order, with PDF and source links and Lean formalization status. Select PDF to read or annotate a paper. Highlights are saved in this browser and restored when you reopen the paper. Clear local annotations resets only the current paper.</p>
    __FORM_SUMMARY__
    __PAPERS__
  </div>
</section>

<dialog id="pdf-dialog" aria-labelledby="pdf-title">
  <div class="pdf-head"><strong id="pdf-title">Paper PDF</strong><div class="pdf-actions"><span id="pdf-storage-status" role="status" aria-live="polite"></span><button id="pdf-clear" type="button">Clear local annotations</button><a id="pdf-direct" href="#" target="_blank" rel="noopener">Direct PDF</a><button id="pdf-close" type="button" aria-label="Close PDF viewer">Close</button></div></div>
  <iframe id="pdf-frame" title="Paper PDF viewer" loading="lazy"></iframe>
</dialog>

<section id="timeline">
  <div class="wrap">
    <h2>Timeline of discoveries</h2>
    <p class="sec-sub">The series in the order the results were found. Each step states what was proved, refuted or corrected, and links to the paper, so a reader can follow the arguments from the first paper to the last.</p>
    <ol class="timeline">__TIMELINE__</ol>
  </div>
</section>

<section id="results">
  <div class="wrap">
    <h2>Results in simple terms</h2>
    <p class="sec-sub">The short version of what the series proves, refutes and leaves open. Each entry links to the paper and, where relevant, to the reference.</p>
    <ul class="res-jump">
      <li><a href="#res-proved">Proved <b>__NPROVED__</b></a></li>
      <li><a href="#res-refuted">Refuted or corrected <b>__NREFUTED__</b></a></li>
      <li><a href="#res-open">Still open <b>__NOPEN__</b></a></li>
    </ul>
    <h3 class="res-heading proved" id="res-proved"><span class="res-dot"></span>Proved <span class="res-count">__NPROVED__</span></h3>
    __SIMPLE_PROVED__
    <h3 class="res-heading refuted" id="res-refuted"><span class="res-dot"></span>Refuted or corrected <span class="res-count">__NREFUTED__</span></h3>
    __SIMPLE_REFUTED__
    <h3 class="res-heading open" id="res-open"><span class="res-dot"></span>Still open <span class="res-count">__NOPEN__</span></h3>
    __SIMPLE_OPEN__
  </div>
</section>

<section id="conjectures">
  <div class="wrap">
    <h2>Conjectures of other authors and their state</h2>
    <p class="sec-sub">Problems stated in the literature, one bullet each: the conjecture, its author (linked to the reference), its present state, and what this series contributes.</p>
    __CONJECTURES__
  </div>
</section>

<section id="progress">
  <div class="wrap">
    <h2>Progress</h2>
    <p class="sec-sub">Where the bounds stand and how far the verification reaches. The bar shows the status of every statement.</p>
    __STATUSBAR__
    <h3>Depth map</h3>
    __PROGRESS_TABLE__
    <h3>Verified ranges</h3>
    __RANGES_TABLE__
    <h3 id="log">Log</h3>
    <ul class="progress-list">__MILESTONES__</ul>
  </div>
</section>

<section id="lean">
  <div class="wrap">
    <h2>Lean checks and computations</h2>
    <p class="sec-sub">The repository holds native Lean 4 checks with no Mathlib and the Lean 4 + Mathlib files of the programme.</p>
    <ul class="bullet-list">
      <li><strong>Native Lean searches.</strong> <code>lean/native/keylemma_search.lean</code> is exhaustive over all subsets B ⊆ [1, m−1] for m ≤ 20: 1,048,574 subsets and 41,380 concentrated configurations with q ≥ 4, with 0 violations and 759 equality cases. <code>lean/native/completion.lean</code> checks 13,767 Kunz semigroups.</li>
      <li><strong>OMM Lean files.</strong> __LEANFILES__ files under <code>lean/</code> formalize the band, quotient, Macaulay and level-additivity steps over Mathlib and TauCeti; __LEAN__ statements carry a Lean reference and many link to a file in the repository.</li>
      <li><strong>Exact arithmetic.</strong> Every rational LP certificate and every finite search is checked in exact integer or rational arithmetic; the depth-8 theorem rests on three independent certificate packages, the depth-10 bound on 720,216 exact dual certificates, and the sparse range up to depth 40 on the residue-aware cycle DP.</li>
    </ul>
    <a class="btn" href="code/">Browse all Lean source pages</a>
    <a class="btn" href="proofs/">Read ordered proof chains</a>
    <a class="btn" href="https://github.com/abderrahim-lectures/wilf-conjecture/tree/main/lean" target="_blank" rel="noopener">Lean library on GitHub</a>
  </div>
</section>

<section id="references">
  <div class="wrap">
    <h2>References</h2>
    <p class="sec-sub">Every citation on this page links to the corresponding entry. External links open the DOI or arXiv page.</p>
    __REFERENCES__
  </div>
</section>

<section id="cite">
  <div class="wrap">
    <h2>Cite this work</h2>
    <p class="sec-sub">Please cite the series entry; each paper also has its own bib entry in its LaTeX source.</p>
    <pre class="bib"><button class="copy" type="button" onclick="navigator.clipboard.writeText(this.nextSibling.textContent).then(()=>{this.textContent='Copied';setTimeout(()=>this.textContent='Copy',1200)})">Copy</button><code>__BIB__</code></pre>
  </div>
</section>

<footer>
  <div class="wrap">
    <div class="omm">Supported by <b>Open Math Model (OMM)</b> · team <b>1337_M4th</b></div>
    <div><a href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">github.com/abderrahim-lectures/wilf-conjecture</a></div>
  </div>
</footer>
<script>
__THEMEJS__
</script>
<script>
__PDFJS__
</script>
</body>
</html>
"""
    page = (page.replace("__TITLE__", html.escape(TITLE))
                .replace("__SEOTITLE__", html.escape(SEO_TITLE))
                .replace("__SEODESC__", html.escape(seo_description))
                .replace("__SITEURL__", html.escape(SITE_URL))
                .replace("__JSONLD__", jsonld_text)
                .replace("__IDEA__", idea_html).replace("__DEFS__", defs_html)
                .replace("__FORMAL__", formal_html).replace("__METHODS__", methods_html)
                .replace("__SIMPLE_PROVED__", proved_cards).replace("__SIMPLE_REFUTED__", refuted_cards)
                .replace("__SIMPLE_OPEN__", open_cards)
                .replace("__NPROVED__", str(len(SIMPLE_PROVED)))
                .replace("__NREFUTED__", str(len(SIMPLE_REFUTED)))
                .replace("__NOPEN__", str(len(SIMPLE_OPEN)))
                .replace("__TIMELINE__", timeline_html)
                .replace("__CONJECTURES__", conc_html).replace("__STATUSBAR__", status_bar)
                .replace("__PROGRESS_TABLE__", progress_table).replace("__RANGES_TABLE__", ranges_table)
                .replace("__MILESTONES__", lis(MILESTONES))
                .replace("__REFERENCES__", references_html)
                .replace("__BIB__", html.escape(BIBTEX))
                .replace("__NPAPERS__", str(len(papers)))
                .replace("__NODES__", str(n_nodes)).replace("__DEPS__", str(n_deps))
                .replace("__CITES__", str(n_cites)).replace("__LEAN__", str(n_lean))
                .replace("__LEANFILES__", str(n_lean_files))
                .replace("__REFUTED__", str(n_refuted))
                .replace("__OPENC__", str(n_open)).replace("__MISSING__", str(n_missing))
                .replace("__PAPERS__", papers_html)
                .replace("__FORM_SUMMARY__", formalization_summary)
                .replace("__NREFS__", str(len(REFERENCES)))
                .replace("__CSS__", CSS)
                .replace("__ADRABI_AFFIL__", html.escape(ADRABI_AFFILIATION))
                .replace("__FAHID_AFFIL__", html.escape(FAHID_AFFILIATION))
                .replace("__THEMEJS__", THEME_JS)
                .replace("__PDFJS__", PDF_JS))
    return page

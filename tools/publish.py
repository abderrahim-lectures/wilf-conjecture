"""Write generated site files for the wilf-conjecture GitHub Pages site.

Writes docs/index.html, docs/sitemap.xml and docs/robots.txt, prints the build
summary, and fails on KaTeX artifacts in the rendered page.
"""
import html
import time

from site_data import REFERENCES, REPO, SITE_URL


def write_outputs(page, papers, stats, n_formulas):
    out = REPO / "docs" / "index.html"
    out.write_text(page, encoding="utf-8")

    today = time.strftime("%Y-%m-%d", time.gmtime())
    sitemap_urls = [SITE_URL] + [SITE_URL + "pdf/" + p["pdf"] for p in papers]
    generated = []
    for root in (REPO / "docs" / "code", REPO / "docs" / "proofs"):
        if root.is_dir():
            generated.extend(path for path in root.rglob("*.html") if path.is_file())
    axiom_page = REPO / "docs" / "axiom-path.html"
    if axiom_page.is_file():
        generated.append(axiom_page)
    for path in sorted(generated):
        relative = path.relative_to(REPO / "docs").as_posix()
        if relative.endswith("/index.html"):
            relative = relative[:-len("index.html")]
        sitemap_urls.append(SITE_URL + relative)
    sitemap = ('<?xml version="1.0" encoding="UTF-8"?>\n'
               '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
               + "".join(f"  <url><loc>{html.escape(u)}</loc><lastmod>{today}</lastmod></url>\n" for u in sitemap_urls)
               + "</urlset>\n")
    (REPO / "docs" / "sitemap.xml").write_text(sitemap, encoding="utf-8")
    (REPO / "docs" / "robots.txt").write_text(
        "User-agent: *\nAllow: /\n\nSitemap: " + SITE_URL + "sitemap.xml\n", encoding="utf-8")
    print("wrote", out, f"{out.stat().st_size/1024:.0f} KB", "formulas", n_formulas,
          "papers", len(papers), "refs", len(REFERENCES), "nodes", stats["n_nodes"],
          "deps", stats["n_deps"], "cites", stats["n_cites"], "lean", stats["n_lean"],
          "leanfiles", stats["n_lean_files"], "open", stats["n_open"],
          "missing", stats["n_missing"], "refuted", stats["n_refuted"])
    # Guard (owner directive 2026-12-21): a raw Python string with \\command
    # reaches KaTeX as a line break (\\) and drops the command; fail the build
    # instead of publishing broken formulas.
    bad = (page.count("katex-error") + page.count('<mspace linebreak="newline"></mspace>')
           + page.count('mathcolor="#cc0000"'))
    if bad:
        raise SystemExit(f"make_site: {bad} KaTeX error/newline/unknown-macro artifact(s) in docs/index.html; check math macros and backslashes")

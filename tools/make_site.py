#!/usr/bin/env python3
"""Build docs/index.html for the wilf-conjecture GitHub Pages site (pre-rendered KaTeX).

Run from anywhere: python3 -I tools/make_site.py
The repo root is the parent of tools/. KaTeX JS is vendored in tools/vendor/katex.min.js.
This module is a thin orchestrator and re-exports the public helpers and data.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from site_data import (
    ADRABI_AFFILIATION, BIBTEX, CONJECTURES, DEFS, FAHID_AFFILIATION, FORMAL,
    FORMALIZATION_STATUS, IDEA, KATEX_JS, METHODS, MILESTONES, PAPERS,
    PROGRESS_ROWS, QNOTE, RANGES, REF_BY_KEY, REFERENCES, REPO, SEO_TITLE,
    SIMPLE_OPEN, SIMPLE_PROVED, SIMPLE_REFUTED, SITE_URL, TIMELINE, TITLE,
)
from site_render import (
    CITE_RE, MATH_RE, TEX_FIX, cite_tokens, collect_math, esc, extract,
    extract_title, fix_math, latest_pdf, link_papers, md_text, render_all,
    render_mixed, table, tex_text,
)
from site_assets import CSS
from home_page import build_cache, build_page, build_papers, load_axiom_stats
from lean_code import build_all
from publish import write_outputs


def main():
    stats = load_axiom_stats()
    papers = build_papers()
    cache, n_formulas = build_cache(papers)
    page = build_page(papers, stats, cache)
    build_all(REPO)
    write_outputs(page, papers, stats, n_formulas)


if __name__ == "__main__":
    main()

# Site generator development

The wilf-conjecture landing page is generated from Python modules in `tools/`.
Run the generator from anywhere with `python3 -I tools/make_site.py`.
The repo root is the parent of `tools/`.
KaTeX is vendored in `tools/vendor/katex.min.js` and rendered through Node.

## Modules

| Module | Responsibility |
| --- | --- |
| `tools/site_data.py` | Pure data: titles, affiliations, `PAPERS`, `DEFS`, `REFERENCES`, result lists, progress tables, timeline, conjectures and `BIBTEX`. |
| `tools/site_render.py` | Text helpers: escaping, citations, paper links, inline markdown, KaTeX collection and rendering, abstract and title extraction, latest PDF lookup, table helper. |
| `tools/site_assets.py` | Static assets: the page CSS (`CSS`), theme toggle and PDF-dialog controller. |
| `tools/lean_metadata.py` | Source roots, programme idea, recorded paper entry modules and expected counts. |
| `tools/lean_parser.py` | Imports, namespaces, named/local/scoped/anonymous declarations and source lines. |
| `tools/lean_html.py`, `tools/lean_notes.py` | Escaping, anchors, metadata and literal plain-language readings of Lean lines. |
| `tools/paper_docs.py` | Strict declaration-to-paper mappings, validated overrides, notes and coverage. |
| `tools/lean_code.py` | All source pages, paper code indexes and `docs/code/paper-items.json`. |
| `tools/proof_pages.py` | Dependency-first proof pages from `axiom-path.json` and their manifest. |
| `tools/pdf_assets.py` | PDF.js and annotation asset manifest. |
| `tools/build_paper_items.py` | Verified numbered paper items, printed numbers, labels and physical PDF pages. |
| `tools/check_source_pages.py` | Checks every generated source line against the current Lean files without rebuilding. |
| `tools/home_page.py` | Loads `axiom-path.json` statistics, builds the paper list and math cache, renders the homepage HTML and the JSON-LD block. |
| `tools/publish.py` | Writes `docs/index.html`, `docs/sitemap.xml` and `docs/robots.txt`, prints the build summary and runs the KaTeX artifact guard. |
| `tools/make_site.py` | Thin orchestrator and compatibility shim. Re-exports the public helpers and data used by callers. |
| `tools/test_site_modular.py` | Focused unittest suite for the split, exports, generated links, affiliations, SEO, sitemap and deterministic output. |

Keep each module under 800 lines and keep `tools/make_site.py` under 100 lines.

## Data flow

1. `site_data.py` holds all content data with no I/O.
2. `site_render.py` collects math from the text fields and renders every formula once through Node and vendored KaTeX.
3. `home_page.py` reads `axiom-path.json`, builds the paper objects (title, abstract, PDF name), renders the HTML sections and assembles the JSON-LD object.
4. `publish.py` writes `docs/index.html`, regenerates `docs/sitemap.xml` with today's UTC date and writes `docs/robots.txt`. It then fails the build if the page contains KaTeX error or line-break artifacts.
5. `lean_code.build_all()` generates every source page, all 33 paper indexes and every dependency-first proof page.
6. `publish.py` includes those generated pages in the sitemap and checks their canonical paths.
7. `make_site.py` calls these steps in order from `main()`.

## Build and test commands

```bash
python3 -I tools/make_site.py
python3 -I tools/test_site_modular.py
python3 -I tools/test_lean_site.py
python3 -I tools/test_paper_items.py
python3 -I tools/test_pdf_viewer.py
python3 -I tools/check_source_pages.py
python3 -I tools/build_paper_items.py
/home/adrabi/dev/research-ideas/tools/graph-env/.venv/bin/python -I tools/test_site_browser.py
git diff --check
bash tools/update_site.sh
```

If the research-ideas layout helper is available, check the page with:

```bash
node /home/adrabi/dev/research-ideas/tools/scripts/check-page-layout.mjs docs/index.html
```

`bash tools/update_site.sh` syncs the axiom path, copies PDFs to `docs/pdf/`, rebuilds the site and commits the generated files plus the generator modules and this document.

## Adding a paper

1. Put the PDF in `pdf/<slug>-vN.pdf`. `latest_pdf` picks the highest version number for the slug.
2. Put the LaTeX source in `paper/<slug>.tex` with `\title{...}` and an `abstract` environment. `extract_title` and `extract` read both.
3. Add `(slug, "Paper N", kicker, simple)` to `PAPERS` in `tools/site_data.py`. Add a `FORMALIZATION_STATUS` row when a Lean status exists.
4. Add the matching timeline entry to `TIMELINE` with the same paper number. The number is the index in `PAPERS`.
5. Run `python3 -I tools/make_site.py` and `python3 -I tools/test_site_modular.py`.
6. Confirm that `docs/index.html`, `docs/sitemap.xml` and `docs/robots.txt` hold only expected changes.

## Lean source and PDF navigation

Every published `.lean` file under `lean/`, `checks/`, `research/` and `.ultramath/` receives a source page. Each declaration has an anchor and a visible source-based note. Code lines have literal readings. Pages with no recorded paper assignment say so.

A declaration maps to a numbered item only through an immediate result-kind doc comment with exactly one real label, or through the curated `tools/paper-declarations.json` record derived from `lean/README.md` and the formalization status record. `tools/formalization-evidence.json` holds the independent evidence excerpt for every override. The build validates the declaration name and paper label against that excerpt. Section comments, prerequisites and multi-label comments do not create mappings. Unmapped items keep labeled paper-code fallbacks. Do not infer a theorem number, page or declaration from a filename. The generator needs no OMM workspace or temporary directory.

`tools/paper-items.json` currently covers 1,827 items across all 33 papers. Rebuild it after a paper or PDF change. `docs/code/paper-items.json` stores the direct declaration or fallback used by the PDF viewer.

The PDF viewer supports local annotations, selection-safe item links, zoom, rotation and delayed index loading. A short click opens a link. A second click within the pending window cancels navigation so selection and highlighting still work.

`docs/proofs/` contains one dependency-first page per axiom-path node. Local declaration links must resolve. External library references stay external. The build manifest records any missing references instead of hiding them.

The five Envelope certificates use kernel `decide` and an explicit subtraction lemma. All five compile with only `propext`, `Classical.choice` and `Quot.sound`, and pass `lean/scripts/check-explicit-proofs.sh`.

Add every new generator module to `tools/update_site.sh` and the relevant test suites. Keep `tools/make_site.py` as a short orchestrator and preserve its public re-exports.

# Programme report

The LaTeX source, PDF and version state of the programme report.  The report
mirrors the public programme page: it is generated from the same site data and
states the same versions, counts and claims.

- `../tools/make_report.py` builds `wilf-conjecture-report.tex` from the site data.
- `../tools/update_report.sh` rebuilds the report when the content changed,
  compiles it with latexmk, copies the PDF to `pdf/` and `docs/pdf/`, and
  publishes a new version on alphaXiv (`new_version_of` the previous URL).
- `state.json` records the current version, content hash and alphaXiv URL.

Do not edit `wilf-conjecture-report.tex` by hand; it is generated.

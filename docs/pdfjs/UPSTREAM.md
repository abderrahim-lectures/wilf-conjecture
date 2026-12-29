# PDF.js provenance

- Project: Mozilla PDF.js
- Version: 6.5.438
- Release commit: `0a4153349dc473ba950fc17941c5ca7eda43c1de`
- Release asset: https://github.com/mozilla/pdf.js/releases/download/v6.5.438/pdfjs-6.5.438-dist.zip
- Asset SHA-256: `fcbe9ba21d9911843e3502adc178a7f549a524a4055f887bedc942e5490c6ba1`
- License: Apache License 2.0; see `LICENSE` and the asset-specific license files.

The viewer, worker, fonts, CMaps, images, ICC profile, WebAssembly decoders and locale files are taken from that release. Source maps, the sample PDF, debugger files, other locales, QuickJS and unused renderer/sandbox bundles are omitted.

Local changes in this directory:

- `web/highlights.js` adds per-document IndexedDB persistence under `wilf-pdf-annotations`, same-origin HTTP(S) validation, atomic compare-and-set writes, clear tombstones, restore-failure protection and the `wilfAnnotationState`, `wilfClearAnnotations`, `wilfFlushAnnotations` and `wilfDiscardChanges` helpers.
- `web/paper-links.js` and `web/paper-links.css` link numbered paper items to checked Lean declaration anchors, with a labeled paper-code fallback when no direct declaration is recorded. The links refresh after zoom and rotation, handle late index loading, and leave text selection and highlighting on the PDF text nodes.
- `web/viewer.html` loads that module before `viewer.mjs`, limits `connect-src` to the current origin, carries a modification comment, and marks the generic viewer `noindex,follow`.
- `web/locale/locale.json` retains only the English locale.
- Trailing whitespace was removed from six license/SVG files to keep the repository whitespace check clean.

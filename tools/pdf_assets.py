"""Vendored Mozilla PDF.js assets and provenance for the wilf-conjecture site."""
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PDFJS_DIR = REPO / "docs" / "pdfjs"
PDFJS_VERSION = "6.5.438"
PDFJS_COMMIT = "0a4153349dc473ba950fc17941c5ca7eda43c1de"
PDFJS_ASSET_SHA256 = "fcbe9ba21d9911843e3502adc178a7f549a524a4055f887bedc942e5490c6ba1"

REQUIRED_ASSETS = (
    "LICENSE",
    "UPSTREAM.md",
    "build/pdf.mjs",
    "build/pdf.worker.mjs",
    "web/viewer.html",
    "web/viewer.mjs",
    "web/viewer.css",
    "web/highlights.js",
    "web/paper-links.js",
    "web/paper-links.css",
    "web/locale/locale.json",
    "web/locale/en-US/viewer.ftl",
    "web/cmaps/LICENSE",
    "web/standard_fonts/LICENSE_FOXIT",
    "web/standard_fonts/LICENSE_LIBERATION",
    "web/iccs/LICENSE",
    "web/iccs/CGATS001Compat-v2-micro.icc",
    "web/wasm/jbig2.wasm",
    "web/wasm/openjpeg.wasm",
    "web/wasm/qcms_bg.wasm",
    "web/wasm/LICENSE_JBIG2",
    "web/wasm/LICENSE_OPENJPEG",
    "web/wasm/LICENSE_QCMS",
)


def missing_assets(root=PDFJS_DIR):
    root = Path(root)
    return [name for name in REQUIRED_ASSETS if not (root / name).is_file()]


def check_assets(root=PDFJS_DIR):
    missing = missing_assets(root)
    if missing:
        raise SystemExit("pdfjs: missing vendored assets: " + ", ".join(missing))

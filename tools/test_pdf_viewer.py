#!/usr/bin/env python3
"""Focused static checks for the vendored PDF.js viewer and PDF dialog."""
import re
import sys
import unittest
from html import unescape
from html.parser import HTMLParser
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))

import home_page  # noqa: E402
import pdf_assets  # noqa: E402
import site_assets  # noqa: E402


class LinkParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self.ids = set()
        self.li_stack = []
        self.rows = []

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.add(values["id"])
        if tag == "li":
            self.li_stack.append([])
        if tag == "a":
            self.links.append(values)
            if self.li_stack:
                self.li_stack[-1].append(values.get("class", "").split())

    def handle_endtag(self, tag):
        if tag == "li" and self.li_stack:
            self.rows.append(self.li_stack.pop())


def generated_page():
    papers = home_page.build_papers()
    stats = home_page.load_axiom_stats()
    return papers, home_page.build_page(papers, stats, {})


class PdfViewerStaticTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        pdf_assets.check_assets()
        cls.viewer = (ROOT / "docs" / "pdfjs" / "web" / "viewer.html").read_text(encoding="utf-8")
        cls.persistence = (ROOT / "docs" / "pdfjs" / "web" / "highlights.js").read_text(encoding="utf-8")
        cls.paper_links = (ROOT / "docs" / "pdfjs" / "web" / "paper-links.js").read_text(encoding="utf-8")
        cls.paper_links_css = (ROOT / "docs" / "pdfjs" / "web" / "paper-links.css").read_text(encoding="utf-8")
        cls.upstream = (ROOT / "docs" / "pdfjs" / "UPSTREAM.md").read_text(encoding="utf-8")
        cls.papers, cls.page = generated_page()
        cls.parser = LinkParser()
        cls.parser.feed(cls.page)

    def test_vendored_pdfjs_assets_and_provenance(self):
        self.assertEqual(pdf_assets.missing_assets(), [])
        self.assertIn("Version: 6.5.438", self.upstream)
        self.assertIn(pdf_assets.PDFJS_COMMIT, self.upstream)
        self.assertIn(pdf_assets.PDFJS_ASSET_SHA256, self.upstream)
        self.assertIn("https://github.com/mozilla/pdf.js/releases/download/v6.5.438/", self.upstream)
        self.assertIn("Apache License 2.0", self.upstream)
        self.assertIn("wilf-pdf-annotations", self.upstream)
        license_text = (ROOT / "docs" / "pdfjs" / "LICENSE").read_text(encoding="utf-8")
        self.assertIn("Apache License", license_text)
        self.assertTrue((ROOT / "docs" / "pdfjs" / "web" / "locale" / "en-US" / "viewer.ftl").is_file())
        locales = [p.name for p in (ROOT / "docs" / "pdfjs" / "web" / "locale").iterdir() if p.is_dir()]
        self.assertEqual(locales, ["en-US"])

    def test_generic_viewer_is_noindex_follow_and_https_connect_only(self):
        self.assertIn('<meta name="robots" content="noindex,follow" />', self.viewer)
        self.assertIn("connect-src 'self'", self.viewer)
        self.assertNotIn("frame-ancestors", self.viewer)
        self.assertNotIn("https://", self.viewer.split("connect-src", 1)[1].split(";", 1)[0])
        self.assertLess(self.viewer.index('src="highlights.js"'),
                        self.viewer.index('src="viewer.mjs"'))
        self.assertLess(self.viewer.index('src="paper-links.js"'),
                        self.viewer.index('src="viewer.mjs"'))
        self.assertIn('href="paper-links.css"', self.viewer)
        self.assertNotIn("ZPD", self.viewer)

    def test_highlights_use_wilf_database_and_helpers(self):
        self.assertIn('const DB_NAME = "wilf-pdf-annotations";', self.persistence)
        for name in ("wilfAnnotationState", "wilfClearAnnotations",
                     "wilfFlushAnnotations", "wilfDiscardChanges"):
            self.assertIn("window." + name, self.persistence)
        self.assertNotIn("zpd-pdf-annotations", self.persistence)
        self.assertNotIn("zpdFlushAnnotations", self.persistence)
        self.assertIn("parsed.origin !== window.location.origin", self.persistence)
        self.assertIn('["http:", "https:"].includes(parsed.protocol)', self.persistence)
        self.assertIn("disablePreferences", self.persistence)
        self.assertIn("sandboxBundleSrc", self.persistence)
        self.assertIn("secondaryOpenFile", self.persistence)
        self.assertIn("annotationMode", self.persistence)
        self.assertIn("annotationEditorMode", self.persistence)

    def test_annotation_writes_are_atomic_with_tombstones_and_restore_guard(self):
        self.assertIn("saveDocument()", self.persistence)
        self.assertIn("indexedDB.open", self.persistence)
        write_body = self.persistence.split("async function writeSavedDocument", 1)[1].split(
            "function putSavedDocument", 1)[0]
        self.assertIn('database.transaction(STORE_NAME, "readwrite")', write_body)
        self.assertIn("store.get(pdfUrl)", write_body)
        self.assertNotIn("getSavedDocument()", write_body)
        self.assertIn("current?.writeId ?? null", write_body)
        self.assertIn("transaction.abort()", write_body)
        self.assertIn("cleared", write_body)
        self.assertIn("return writeSavedDocument(bytes, false)", self.persistence)
        self.assertIn("return writeSavedDocument(null, true)", self.persistence)
        self.assertIn("crypto.getRandomValues", self.persistence)
        self.assertIn("Restore failed; saved annotations were left unchanged.", self.persistence)
        self.assertIn("Could not restore local annotations.", self.persistence)
        self.assertIn('type === "drop"', self.persistence)
        self.assertIn('for (const type of ["change", "fileinputchange", "dragover", "drop"])',
                      self.persistence)

    def test_paper_links_are_selection_safe_and_geometry_aware(self):
        self.assertIn("../../code/paper-items.json", self.paper_links)
        self.assertIn('link.href = "../../" + declaration.url', self.paper_links)
        self.assertIn('link.href = "../../" + item.fallback', self.paper_links)
        self.assertIn("No direct Lean declaration is recorded", self.paper_links)
        self.assertIn("selection.isCollapsed", self.paper_links)
        self.assertIn('event.target.closest(".paper-pdf-link")', self.paper_links)
        self.assertIn('["scalechanging", "rotationchanging", "pagesupdate"]', self.paper_links)
        self.assertIn('document.querySelectorAll(".page .textLayer")', self.paper_links)
        self.assertIn("ResizeObserver", self.paper_links)
        self.assertIn(r'(?:\\s*\\((?:[^()]|\\([^()]*\\))*\\))?', self.paper_links)
        self.assertIn("pointer-events: none", self.paper_links_css)
        self.assertIn("rgba(7, 89, 133, 0)", self.paper_links_css)
        self.assertIn("transform: none", self.paper_links_css)

    def test_pdf_dialog_controller_and_theme_styles(self):
        self.assertIn("wilfFlushAnnotations", site_assets.PDF_JS)
        self.assertIn("wilfDiscardChanges", site_assets.PDF_JS)
        self.assertIn("wilfClearAnnotations", site_assets.PDF_JS)
        self.assertIn("pdfjs/web/viewer.html", site_assets.PDF_JS)
        self.assertIn("showModal", site_assets.PDF_JS)
        self.assertIn("Save failed. Select Close again to close without saving.", site_assets.PDF_JS)
        self.assertNotIn("zpdFlushAnnotations", site_assets.PDF_JS)
        self.assertIn("#pdf-dialog{", site_assets.CSS)
        self.assertIn("#pdf-dialog:not([open]){display:none}", site_assets.CSS)
        self.assertIn("#pdf-dialog::backdrop", site_assets.CSS)
        self.assertIn("max-width:640px", site_assets.CSS)
        self.assertIn("#pdf-dialog{width:100vw", site_assets.CSS)
        self.assertIn('data-theme="dark"', site_assets.CSS)

    def test_homepage_has_dialog_and_33_viewer_rows(self):
        for ident in ("pdf-dialog", "pdf-frame", "pdf-direct", "pdf-title",
                      "pdf-storage-status", "pdf-clear", "pdf-close"):
            self.assertIn(ident, self.parser.ids)
        pdf_links = [a for a in self.parser.links if "pdf-link" in a.get("class", "").split()]
        code_links = [a for a in self.parser.links if "lean-code-link" in a.get("class", "").split()]
        self.assertEqual(len(pdf_links), 33)
        self.assertEqual(len(code_links), 33)
        self.assertEqual(len(self.papers), 33)
        expected_pdfs = {p["pdf"] for p in self.papers}
        expected_slugs = {p["slug"] for p in self.papers}
        for link in pdf_links:
            href = link.get("href", "")
            self.assertEqual(href, link.get("data-pdf", ""))
            self.assertTrue(href.startswith("pdf/"), href)
            self.assertTrue((ROOT / "pdf" / href[len("pdf/"):]).is_file(), href)
            self.assertTrue((ROOT / "docs" / "pdf" / href[len("pdf/"):]).is_file(), href)
            title = unescape(link.get("data-title", ""))
            self.assertTrue(title)
            self.assertNotIn("\\", title)
            self.assertNotIn("\\", unescape(link.get("aria-label", "")))
        for link in code_links:
            href = link.get("href", "")
            self.assertRegex(href, r"^code/[^/]+/$")
            self.assertIn(href.split("/")[1], expected_slugs)
            self.assertIn("aria-label", link)
        rows = [row for row in self.parser.rows
                if any("pdf-link" in classes for classes in row)]
        self.assertEqual(len(rows), 33)
        for row in rows:
            classes = {name for item in row for name in item}
            self.assertIn("pdf-link", classes)
            self.assertIn("lean-code-link", classes)

    def test_direct_pdf_fallback_and_no_script_links(self):
        direct = [a for a in self.parser.links if a.get("id") == "pdf-direct"]
        self.assertEqual(len(direct), 1)
        self.assertEqual(direct[0].get("target"), "_blank")
        self.assertEqual(direct[0].get("href"), "#")
        for a in self.parser.links:
            if "pdf-link" in a.get("class", "").split():
                self.assertTrue(a.get("href", "").startswith("pdf/"))
                self.assertNotIn("javascript:", a.get("href", ""))
        self.assertIn("__PDFJS__", (ROOT / "tools" / "home_page.py").read_text(encoding="utf-8"))
        self.assertNotIn("__PDFJS__", self.page)
        self.assertIn("wilfFlushAnnotations", self.page)


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Real-browser checks for the Wilf PDF dialog, annotations and item links."""
import functools
import os
import sys
import tempfile
import threading
import time
import unittest
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlparse

from playwright.sync_api import sync_playwright

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))

import home_page  # noqa: E402

VIEWPORTS = (
    ("desktop", {"width": 1280, "height": 900}),
    ("phone", {"width": 390, "height": 844}),
)
ITEM_INDEX = ROOT / "docs" / "code" / "paper-items.json"


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


class SiteBrowserTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tempdir = tempfile.TemporaryDirectory()
        root = Path(cls.tempdir.name)
        for name in ("assets", "pdf", "pdfjs"):
            os.symlink(ROOT / "docs" / name, root / name)
        if (ROOT / "docs" / "code").is_dir():
            os.symlink(ROOT / "docs" / "code", root / "code")
        papers = home_page.build_papers()
        cache, _n = home_page.build_cache(papers)
        stats = home_page.load_axiom_stats()
        (root / "index.html").write_text(
            home_page.build_page(papers, stats, cache), encoding="utf-8"
        )
        cls.papers = papers
        cls.paper_pdfs = [paper["pdf"] for paper in papers]
        handler = functools.partial(QuietHandler, directory=str(root))
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()
        cls.base = f"http://127.0.0.1:{cls.server.server_port}"
        cls.playwright = sync_playwright().start()
        cls.browser = cls.playwright.chromium.launch(headless=True)

    @classmethod
    def tearDownClass(cls):
        cls.browser.close()
        cls.playwright.stop()
        cls.server.shutdown()
        cls.thread.join()
        cls.server.server_close()
        cls.tempdir.cleanup()

    def new_page(self, context):
        page = context.new_page()
        errors = []

        def ignored(url):
            path = urlparse(url).path
            if path.endswith("/code/paper-items.json") and not ITEM_INDEX.is_file():
                return True
            return path.endswith("/favicon.ico")

        page.on("pageerror", lambda error: errors.append(str(error)))

        def console_error(message):
            if message.type != "error":
                return
            # The optional paper-item index is fetched by the viewer; its 404 is a console error.
            if not ITEM_INDEX.is_file() and message.text.startswith("Failed to load resource"):
                return
            errors.append(message.text)

        page.on("console", console_error)

        def request_failed(request):
            if ignored(request.url):
                return
            if request.url.startswith(self.base) and "ERR_ABORTED" not in (request.failure or ""):
                errors.append(request.url + ": " + (request.failure or "failed"))

        page.on("requestfailed", request_failed)
        page.on("response", lambda response: errors.append(f"{response.status} {response.url}")
                if response.status >= 400 and not ignored(response.url) else None)
        return page, errors

    def open_pdf(self, page, index):
        link = page.locator("a.pdf-link").nth(index)
        parsed = urlparse(page.url)
        expected = f"{parsed.scheme}://{parsed.netloc}/" + link.get_attribute("data-pdf")
        link.click()
        frame = None
        for _ in range(100):
            matches = [f for f in page.frames
                       if "/pdfjs/web/viewer.html" in f.url and expected in unquote(f.url)]
            if matches:
                frame = matches[-1]
                break
            page.wait_for_timeout(100)
        self.assertIsNotNone(frame, "PDF viewer frame did not open")
        frame.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(
            state="attached", timeout=30000
        )
        return frame

    def click_pdf_item(self, page, link):
        link.scroll_into_view_if_needed()
        box = link.bounding_box()
        self.assertIsNotNone(box)
        page.mouse.click(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)

    def wait_for_saved(self, page):
        page.wait_for_function(
            "() => { const state = document.getElementById('pdf-frame').contentWindow.wilfAnnotationState(); "
            "return state.revision > 0 && state.revision === state.savedRevision && !state.saveError; }",
            timeout=20000,
        )

    def create_highlight(self, page, viewer, text):
        target = viewer.locator(
            '.page[data-page-number="1"] > .textLayer span'
        ).filter(has_text=text).first
        target.wait_for(state="visible", timeout=30000)
        target.scroll_into_view_if_needed()
        target.dblclick(delay=100)
        self.wait_for_saved(page)

    def annotation_geometry(self, page):
        return page.evaluate(
            "() => { const app = document.getElementById('pdf-frame').contentWindow.PDFViewerApplication; "
            "return [...app.pdfDocument.annotationStorage.serializable.map.values()]"
            ".filter(value => value.annotationType === 9 && !value.deleted)"
            ".map(value => ({annotationType: value.annotationType, pageIndex: value.pageIndex, "
            "color: Array.from(value.color || []), quadPoints: Array.from(value.quadPoints || []), "
            "outlines: value.outlines})); }"
        )

    def highlight_svg(self, viewer):
        return viewer.locator('.page[data-page-number="1"] svg.highlight').evaluate_all(
            "nodes => nodes.map(node => node.outerHTML.toLowerCase().replace(/path_\\d+/g, 'path'))"
        )

    def saved_pdf_info(self, page):
        return page.evaluate(
            "() => new Promise((resolve, reject) => {"
            " const request = indexedDB.open('wilf-pdf-annotations', 1);"
            " request.onerror = () => reject(request.error);"
            " request.onsuccess = () => {"
            "   const database = request.result;"
            "   const read = database.transaction('documents', 'readonly').objectStore('documents').getAll();"
            "   read.onerror = () => reject(read.error);"
            "   read.onsuccess = () => { database.close(); resolve(read.result.map(value => ({"
            "     url: value.url, cleared: value.cleared, bytes: value.bytes ? value.bytes.byteLength : 0,"
            "     highlights: value.bytes ? (new TextDecoder('latin1').decode(value.bytes).match(/\\/Highlight/g) || []).length : 0"
            "   }))); };"
            " }; })"
        )

    def wait_for_restored_highlight(self, page, viewer, errors):
        try:
            viewer.locator(".highlightEditor").first.wait_for(timeout=60000)
        except Exception:
            state = page.evaluate(
                "() => { const frame = document.getElementById('pdf-frame'); "
                "const app = frame.contentWindow.PDFViewerApplication; "
                "return {annotationState: frame.contentWindow.wilfAnnotationState(), "
                "status: document.getElementById('pdf-storage-status').textContent, "
                "storageSize: app.pdfDocument ? app.pdfDocument.annotationStorage.size : null, "
                "pages: app.pdfDocument ? app.pdfDocument.numPages : null}; }"
            )
            print("ANNOTATION RESTORE DIAGNOSTICS", state, "SAVED PDF", self.saved_pdf_info(page),
                  "BROWSER ERRORS", errors, flush=True)
            raise

    def annotation_keys(self, page):
        return page.evaluate(
            "() => new Promise((resolve, reject) => {"
            " const request = indexedDB.open('wilf-pdf-annotations', 1);"
            " request.onerror = () => reject(request.error);"
            " request.onsuccess = () => {"
            "   const database = request.result;"
            "   const read = database.transaction('documents', 'readonly').objectStore('documents').getAll();"
            "   read.onsuccess = () => { database.close(); resolve(read.result.filter(value => !value.cleared).map(value => value.url).sort()); };"
            "   read.onerror = () => { database.close(); reject(read.error); };"
            " }; })"
        )

    def test_every_pdf_link_opens_and_closes_the_viewer(self):
        for label, viewport in VIEWPORTS:
            with self.subTest(viewport=label):
                context = self.browser.new_context(
                    viewport=viewport,
                    is_mobile=label == "phone",
                    has_touch=label == "phone",
                    device_scale_factor=1,
                )
                page, errors = self.new_page(context)
                page.goto(self.base + "/index.html")
                links = page.locator("a.pdf-link")
                self.assertEqual(links.count(), 33)
                for index in range(links.count()):
                    link = links.nth(index)
                    expected = link.get_attribute("data-pdf")
                    self.assertEqual(link.get_attribute("href"), expected)
                    if index == 0:
                        link.focus()
                        page.keyboard.press("Enter")
                    else:
                        link.click()
                    dialog = page.locator("#pdf-dialog")
                    self.assertTrue(dialog.is_visible())
                    viewer_src = page.locator("#pdf-frame").get_attribute("src")
                    self.assertTrue(urlparse(viewer_src).path.endswith("/pdfjs/web/viewer.html"))
                    self.assertEqual(parse_qs(urlparse(viewer_src).query)["file"][0],
                                     self.base + "/" + expected)
                    self.assertTrue(page.locator("#pdf-direct").get_attribute("href").endswith(expected))
                    viewer = page.frame_locator("#pdf-frame")
                    viewer.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(
                        state="attached", timeout=30000
                    )
                    response = page.request.get(self.base + "/" + expected)
                    self.assertEqual(response.status, 200)
                    self.assertIn("application/pdf", response.headers.get("content-type", ""))
                    self.assertLessEqual(
                        page.evaluate("document.documentElement.scrollWidth"),
                        viewport["width"],
                    )
                    page.locator("#pdf-frame").click(position={"x": 40, "y": 40})
                    page.keyboard.press("Escape")
                    dialog.wait_for(state="hidden", timeout=15000)
                    self.assertTrue(link.evaluate("element => document.activeElement === element"))
                self.assertEqual(errors, [])
                context.close()

    def test_direct_pdfs_work_without_javascript(self):
        context = self.browser.new_context(
            viewport={"width": 390, "height": 844},
            is_mobile=True,
            has_touch=True,
            java_script_enabled=False,
        )
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        self.assertFalse(page.locator("#pdf-dialog").is_visible())
        links = page.locator("a.pdf-link")
        self.assertEqual(links.count(), 33)
        for index in range(links.count()):
            href = links.nth(index).get_attribute("href")
            self.assertTrue(href.startswith("pdf/"), href)
            response = page.request.get(self.base + "/" + href)
            self.assertEqual(response.status, 200, href)
            self.assertIn("application/pdf", response.headers.get("content-type", ""), href)
            self.assertTrue((ROOT / "pdf" / href[len("pdf/"):]).is_file(), href)
        self.assertEqual(errors, [])
        context.close()

    def test_highlights_persist_by_document_and_clear_independently(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        self.create_highlight(page, viewer, "ABSTRACT")
        self.create_highlight(page, viewer, "Introduction")
        self.assertEqual(viewer.locator(".highlightEditor").count(), 2)

        viewer.locator(".highlightEditor").first.focus()
        page.keyboard.press("Enter")
        delete = viewer.locator(".highlightEditor.selectedEditor button.deleteButton")
        delete.wait_for(state="visible")
        delete.focus()
        page.keyboard.press("Space")
        self.wait_for_saved(page)
        self.assertEqual(viewer.locator(".highlightEditor").count(), 1)
        geometry = self.annotation_geometry(page)
        self.assertEqual(len(geometry), 1)
        self.assertEqual(geometry[0]["annotationType"], 9)
        self.assertEqual(geometry[0]["pageIndex"], 0)
        self.assertEqual(len(geometry[0]["quadPoints"]), 8)
        self.assertTrue(all(isinstance(point, (int, float)) for point in geometry[0]["quadPoints"]))
        self.assertTrue(geometry[0]["outlines"])
        svg = self.highlight_svg(viewer)

        page.locator("#pdf-close").click()
        viewer = self.open_pdf(page, 0)
        self.wait_for_restored_highlight(page, viewer, errors)
        self.assertEqual(self.highlight_svg(viewer), svg)
        page.reload()
        viewer = self.open_pdf(page, 0)
        self.wait_for_restored_highlight(page, viewer, errors)
        self.assertEqual(self.highlight_svg(viewer), svg)
        page.locator("#pdf-close").click()

        second = self.open_pdf(page, 1)
        self.assertEqual(second.locator(".highlightEditor").count(), 0)
        self.create_highlight(page, second, "ABSTRACT")
        self.assertEqual(len(self.annotation_keys(page)), 2)
        page.locator("#pdf-clear").click()
        page.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
        second.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(state="attached")
        self.assertEqual(second.locator(".highlightEditor").count(), 0)
        self.assertEqual(len(self.annotation_keys(page)), 1)
        page.locator("#pdf-close").click()

        viewer = self.open_pdf(page, 0)
        self.wait_for_restored_highlight(page, viewer, errors)
        self.assertEqual(self.highlight_svg(viewer), svg)
        page.locator("#pdf-clear").click()
        page.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
        viewer.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(state="attached")
        self.assertEqual(viewer.locator(".highlightEditor").count(), 0)
        self.assertEqual(self.annotation_keys(page), [])
        self.assertEqual(errors, [])
        context.close()

    def test_internal_pdf_dialog_escape_precedes_parent_close(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        viewer.locator("#viewFindButton").click()
        viewer.locator("#findInput").focus()
        page.keyboard.press("Escape")
        self.assertTrue(viewer.locator("#findbar").is_hidden())
        self.assertTrue(page.locator("#pdf-dialog").is_visible())
        page.keyboard.press("Escape")
        page.locator("#pdf-dialog").wait_for(state="hidden", timeout=15000)
        self.assertEqual(errors, [])
        context.close()

    def test_stale_tabs_cannot_overwrite_or_resurrect_annotations(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        first, _ = self.new_page(context)
        second, _ = self.new_page(context)
        first.goto(self.base + "/index.html")
        second.goto(self.base + "/index.html")
        first_viewer = self.open_pdf(first, 0)
        second_viewer = self.open_pdf(second, 0)
        self.create_highlight(first, first_viewer, "ABSTRACT")
        second_viewer.locator(
            '.page[data-page-number="1"] > .textLayer span'
        ).filter(has_text="Introduction").first.dblclick(delay=100)
        second.locator("#pdf-storage-status").filter(has_text="Could not save").wait_for()
        self.assertEqual(len(self.annotation_geometry(first)), 1)
        self.assertIn(
            "another tab",
            second.evaluate(
                "document.getElementById('pdf-frame').contentWindow.wilfAnnotationState().saveError.message"
            ),
        )
        self.assertEqual(len(self.annotation_keys(first)), 1)

        second.locator("#pdf-clear").click()
        second.locator("#pdf-storage-status").filter(has_text="Could not clear").wait_for()
        self.assertEqual(len(self.annotation_keys(first)), 1)

        first.locator("#pdf-clear").click()
        first.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
        second.evaluate(
            "document.getElementById('pdf-frame').contentWindow.wilfFlushAnnotations().catch(() => {})"
        )
        self.assertEqual(self.annotation_keys(first), [])
        self.assertIn(
            "another tab",
            second.evaluate(
                "document.getElementById('pdf-frame').contentWindow.wilfAnnotationState().saveError.message"
            ),
        )
        context.close()

    def test_restore_read_failure_cannot_overwrite_saved_annotations(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        first, _ = self.new_page(context)
        first.goto(self.base + "/index.html")
        viewer = self.open_pdf(first, 0)
        self.create_highlight(first, viewer, "ABSTRACT")
        geometry = self.annotation_geometry(first)
        svg = self.highlight_svg(viewer)
        second, _ = self.new_page(context)
        second.add_init_script(
            "IDBObjectStore.prototype.get = function () { throw new Error('Read blocked'); };"
        )
        second.goto(self.base + "/index.html")
        second_viewer = self.open_pdf(second, 0)
        second.locator("#pdf-storage-status").filter(has_text="Could not restore").wait_for()
        second_viewer.locator(
            '.page[data-page-number="1"] > .textLayer span'
        ).filter(has_text="Introduction").first.dblclick(delay=100)
        second.locator("#pdf-storage-status").filter(has_text="Could not save").wait_for()
        self.assertEqual(self.annotation_geometry(first), geometry)
        third, _ = self.new_page(context)
        third.goto(self.base + "/index.html")
        third_viewer = self.open_pdf(third, 0)
        self.wait_for_restored_highlight(third, third_viewer, [])
        self.assertEqual(self.highlight_svg(third_viewer), svg)
        context.close()

    def test_invalid_external_pdf_url_is_rejected(self):
        context = self.browser.new_context()
        page, _ = self.new_page(context)
        external = []
        page.on("request", lambda request: external.append(request.url)
                if request.url.startswith("https://example.com") else None)
        page.goto(self.base + "/pdfjs/web/viewer.html?file=https%3A%2F%2Fexample.com%2Finvalid.pdf")
        page.wait_for_timeout(500)
        self.assertEqual(page.evaluate("typeof window.wilfFlushAnnotations"), "undefined")
        self.assertEqual(external, [])
        for query in ("", "?file="):
            page.goto(self.base + "/pdfjs/web/viewer.html" + query)
            self.assertEqual(page.evaluate("typeof window.wilfFlushAnnotations"), "undefined")
        context.close()

    def test_open_file_and_drop_paths_are_disabled(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        original_pages = page.evaluate(
            "document.getElementById('pdf-frame').contentWindow.PDFViewerApplication.pdfDocument.numPages"
        )
        self.assertTrue(viewer.locator("#secondaryOpenFile").is_hidden())
        other_pdf = next(p for p in self.paper_pdfs if p != self.paper_pdfs[0])
        viewer.locator("#fileInput").set_input_files(str(ROOT / "docs" / "pdf" / other_pdf))
        page.wait_for_timeout(500)
        self.assertEqual(page.evaluate(
            "document.getElementById('pdf-frame').contentWindow.PDFViewerApplication.pdfDocument.numPages"
        ), original_pages)
        page.evaluate(
            "document.getElementById('pdf-frame').contentDocument.dispatchEvent(new Event('drop', { bubbles: true }))"
        )
        page.locator("#pdf-storage-status").filter(has_text="Open file is disabled").wait_for()

        def parent_file_drop():
            return page.evaluate(
                "() => { const transfer = new DataTransfer();"
                " transfer.items.add(new File(['%PDF-1.4'], 'local.pdf', {type: 'application/pdf'}));"
                " const event = new DragEvent('drop', {bubbles: true, cancelable: true, dataTransfer: transfer});"
                " document.dispatchEvent(event); return event.defaultPrevented; }"
            )

        self.assertTrue(parent_file_drop())
        page.locator("#pdf-close").click()
        page.locator("#pdf-dialog").wait_for(state="hidden")
        viewer = self.open_pdf(page, 0)
        self.assertTrue(parent_file_drop())

        page.locator("#pdf-frame").evaluate(
            "frame => new Promise(resolve => {"
            " frame.addEventListener('load', () => resolve(true), {once: true});"
            " frame.contentWindow.location.reload(); })"
        )
        viewer.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(state="attached")
        self.assertTrue(parent_file_drop())
        self.assertTrue(page.url.endswith("/index.html"))
        self.assertIn("Open file is disabled", page.locator("#pdf-storage-status").text_content())
        self.assertEqual(page.evaluate(
            "document.getElementById('pdf-frame').contentWindow.PDFViewerApplication.pdfDocument.numPages"
        ), original_pages)
        self.assertEqual(errors, [])
        context.close()

    def test_annotations_work_on_plain_http_origins(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        origin = "http://insecure.test"

        def serve_local(route):
            response = route.fetch(url=route.request.url.replace(origin, self.base, 1))
            route.fulfill(response=response)

        context.route(origin + "/**", serve_local)
        page, errors = self.new_page(context)
        page.goto(origin + "/index.html")
        self.assertFalse(page.evaluate("window.isSecureContext"))
        viewer = self.open_pdf(page, 0)
        self.create_highlight(page, viewer, "ABSTRACT")
        self.assertEqual(viewer.locator(".highlightEditor").count(), 1)
        page.locator("#pdf-clear").click()
        page.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
        self.assertEqual(self.annotation_keys(page), [])
        self.assertEqual(errors, [])
        context.close()

    def test_storage_failure_requires_an_explicit_discard_close(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        context.add_init_script(
            "Object.defineProperty(window, 'indexedDB', { get() { throw new Error('IndexedDB blocked'); } });"
        )
        page, _errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        target = viewer.locator(
            '.page[data-page-number="1"] > .textLayer span'
        ).filter(has_text="ABSTRACT").first
        target.dblclick(delay=100)
        page.locator("#pdf-storage-status").filter(has_text="Could not").wait_for()
        page.locator("#pdf-close").click()
        self.assertTrue(page.locator("#pdf-dialog").is_visible())
        self.assertIn("Save failed", page.locator("#pdf-storage-status").text_content())
        page.locator("#pdf-close").click()
        page.locator("#pdf-dialog").wait_for(state="hidden")
        context.close()

    def test_zoom_updates_the_rendered_pdf_page(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        before = viewer.locator('.page[data-page-number="1"]').bounding_box()
        page.evaluate(
            "() => { const app = document.getElementById('pdf-frame').contentWindow.PDFViewerApplication; "
            "app.pdfViewer.currentScale = 1.5; }"
        )
        page.wait_for_function(
            "oldWidth => { const doc = document.getElementById('pdf-frame').contentDocument; "
            "const page = doc.querySelector('.page[data-page-number=\"1\"]'); "
            "return page && page.getBoundingClientRect().width > oldWidth * 1.2; }",
            arg=before["width"], timeout=20000,
        )
        self.assertEqual(errors, [])
        context.close()

    def test_pdf_item_geometry_follows_rotation(self):
        if not ITEM_INDEX.is_file():
            self.skipTest("docs/code/paper-items.json is not generated yet")
        items = __import__("json").loads(ITEM_INDEX.read_text(encoding="utf-8"))["items"]
        item = next(item for item in items if item.get("declarations"))
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, self.paper_pdfs.index(item["pdf"]))
        pdf_page = viewer.locator(f'.page[data-page-number="{item["page"]}"]')
        pdf_page.scroll_into_view_if_needed()
        pdf_page.locator(".endOfContent").wait_for(state="attached", timeout=20000)
        link = pdf_page.locator(f'[data-paper-label="{item["label"]}"]').first
        link.wait_for(state="attached", timeout=20000)
        heading_text = item["kind"] + " " + item["number"]
        heading = pdf_page.locator(".textLayer span").filter(has_text=heading_text).first

        def assert_geometry():
            actual = link.bounding_box()
            expected = heading.bounding_box()
            for key in ("x", "y", "width", "height"):
                self.assertAlmostEqual(actual[key], expected[key], delta=3.0, msg=key)

        assert_geometry()
        page.evaluate(
            "() => { const app = document.getElementById('pdf-frame').contentWindow.PDFViewerApplication; "
            "app.pdfViewer.pagesRotation = 90; }"
        )
        page.wait_for_timeout(500)
        assert_geometry()
        self.assertEqual(errors, [])
        context.close()

    def test_slow_double_click_does_not_open_pdf_item(self):
        if not ITEM_INDEX.is_file():
            self.skipTest("docs/code/paper-items.json is not generated yet")
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        popups = []
        page.on("popup", lambda popup: popups.append(popup))
        items = __import__("json").loads(ITEM_INDEX.read_text(encoding="utf-8"))["items"]
        item = next(item for item in items if item["page"] == 1)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, self.paper_pdfs.index(item["pdf"]))
        link = viewer.locator('.page[data-page-number="1"] .paper-pdf-link').first
        link.wait_for(state="attached", timeout=20000)
        link.scroll_into_view_if_needed()
        box = link.bounding_box()
        page.mouse.move(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)
        page.mouse.down()
        page.mouse.up()
        page.wait_for_timeout(350)
        page.mouse.down()
        page.mouse.up()
        page.wait_for_timeout(600)
        self.assertEqual(popups, [])
        self.assertEqual(errors, [])
        context.close()

    def test_pdf_item_navigation_uses_the_generated_index(self):
        if not ITEM_INDEX.is_file():
            self.skipTest(
                "docs/code/paper-items.json is not generated yet; "
                "item navigation waits for the Lean site agent (no fake mappings)"
            )
        if not (Path(self.tempdir.name) / "code").exists() and (ROOT / "docs" / "code").is_dir():
            os.symlink(ROOT / "docs" / "code", Path(self.tempdir.name) / "code")
        items = __import__("json").loads(ITEM_INDEX.read_text(encoding="utf-8"))["items"]

        def pdf_index(item):
            return self.paper_pdfs.index(item["pdf"])

        anchored = next(item for item in items if item.get("declarations"))
        fallback = next((item for item in items if not item.get("declarations")), None)
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        popups = []
        page.on("popup", lambda popup: popups.append(popup))

        def delayed_index(route):
            time.sleep(1.0)
            route.continue_()

        page.route("**/code/paper-items.json", delayed_index)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, pdf_index(anchored))
        pdf_page = viewer.locator(f'.page[data-page-number="{anchored["page"]}"]')
        pdf_page.scroll_into_view_if_needed()
        link = pdf_page.locator(f'[data-paper-label="{anchored["label"]}"]').first
        link.wait_for(state="attached", timeout=30000)
        self.assertEqual(link.get_attribute("href"), "../../" + anchored["declarations"][0]["url"])
        self.assertEqual(link.get_attribute("title"),
                         "Open Lean declaration: " + anchored["declarations"][0]["name"])
        before = link.bounding_box()
        page.evaluate(
            "() => { const app = document.getElementById('pdf-frame').contentWindow.PDFViewerApplication; "
            "app.pdfViewer.currentScale = 1.5; }"
        )
        page.wait_for_function(
            "([label, oldWidth]) => { const doc = document.getElementById('pdf-frame').contentDocument; "
            "const link = doc.querySelector('.paper-pdf-link[data-paper-label=\"' + label + '\"]'); "
            "return link && link.getBoundingClientRect().width > oldWidth * 1.2; }",
            arg=[anchored["label"], before["width"]], timeout=20000,
        )
        with page.expect_popup() as popup_info:
            self.click_pdf_item(page, link)
        popup = popup_info.value
        popup.wait_for_load_state("domcontentloaded")
        self.assertTrue(popup.url.endswith(anchored["declarations"][0]["url"]), popup.url)
        popup.close()

        box = link.bounding_box()
        self.assertIsNotNone(box)
        page.mouse.dblclick(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2, delay=100)
        self.wait_for_saved(page)
        annotations = self.annotation_geometry(page)
        self.assertTrue(any(value["quadPoints"] for value in annotations), annotations)
        self.assertEqual(len(popups), 1)
        page.locator("#pdf-clear").click()
        page.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
        page.locator("#pdf-close").click()

        if fallback is not None:
            viewer = self.open_pdf(page, pdf_index(fallback))
            pdf_page = viewer.locator(f'.page[data-page-number="{fallback["page"]}"]')
            pdf_page.scroll_into_view_if_needed()
            link = pdf_page.locator(f'[data-paper-label="{fallback["label"]}"]').first
            link.wait_for(state="attached", timeout=30000)
            self.assertEqual(link.get_attribute("href"), "../../" + fallback["fallback"])
            self.assertIn("No direct Lean declaration", link.get_attribute("title"))
            with page.expect_popup() as popup_info:
                self.click_pdf_item(page, link)
            popup = popup_info.value
            popup.wait_for_load_state("domcontentloaded")
            self.assertTrue(popup.url.endswith(fallback["fallback"]), popup.url)
            popup.close()
            page.locator("#pdf-close").click()
        self.assertEqual(errors, [])
        context.close()
    def test_supporting_declaration_text_does_not_overlap_code(self):
        for label, viewport in VIEWPORTS:
            with self.subTest(viewport=label):
                context = self.browser.new_context(viewport=viewport)
                page, errors = self.new_page(context)
                page.goto(self.base + "/code/source/lean/NumericalSemigroup/Paper6Corrected.lean.html")
                overlaps = page.evaluate(
                    "() => { const collides = (a, b) => !(a.right <= b.left || b.right <= a.left || "
                    "a.bottom <= b.top || b.bottom <= a.top); "
                    "const rects = element => { const range = document.createRange(); "
                    "range.selectNodeContents(element); return [...range.getClientRects()]; }; "
                    "const labels = [...document.querySelectorAll('.supporting-declaration,.paper-item-links,.declaration-note,.lean-reading')];"
                    " const others = [...document.querySelectorAll('.line-text,.declaration-note,.lean-reading,.line-number,.paper-item-links,.supporting-declaration')];"
                    " return labels.flatMap(label => rects(label).flatMap(rect => "
                    "others.filter(other => other !== label && rects(other).some(otherRect => collides(rect, otherRect)))"
                    ".map(other => ({line: label.closest('.code-line').id, label: rect.toJSON(),"
                    " otherClass: other.className})))); }"
                )
                outside = page.evaluate(
                    "() => { const bounds = document.querySelector('pre.source-code').getBoundingClientRect(); "
                    "const labels = [...document.querySelectorAll('.supporting-declaration,.paper-item-links,.declaration-note,.lean-reading')];"
                    "return labels.flatMap(element => { const range = document.createRange(); "
                    "range.selectNodeContents(element); return [...range.getClientRects()]"
                    ".filter(rect => rect.left < bounds.left - 1 || rect.right > bounds.right + 1)"
                    ".map(rect => ({line: element.closest('.code-line').id, className: element.className})); }); }"
                )
                self.assertEqual(overlaps, [])
                self.assertEqual(outside, [])
                self.assertEqual(errors, [])
                context.close()


if __name__ == "__main__":
    unittest.main()

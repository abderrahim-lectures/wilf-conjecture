#!/usr/bin/env python3
"""Focused tests for the modular wilf-conjecture site generator.

Run with: python3 -I tools/test_site_modular.py
"""
import hashlib
import html
import json
import re
import subprocess
import sys
import unittest
from unittest import mock
import xml.etree.ElementTree as ET
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))

import make_site  # noqa: E402
import site_assets  # noqa: E402
import site_data  # noqa: E402
import site_render  # noqa: E402

GENERATED = ("docs/index.html", "docs/robots.txt", "docs/sitemap.xml")
PUBLIC_FUNCTIONS = (
    "esc", "cite_tokens", "link_papers", "tex_text", "fix_math", "collect_math",
    "render_all", "md_text", "render_mixed", "extract", "extract_title",
    "latest_pdf", "table", "main",
)
PUBLIC_CONSTANTS = (
    "REPO", "KATEX_JS", "TITLE", "FORMALIZATION_STATUS", "SEO_TITLE", "SITE_URL",
    "PAPERS", "DEFS", "REFERENCES", "REF_BY_KEY", "IDEA", "FORMAL", "METHODS",
    "SIMPLE_PROVED", "SIMPLE_REFUTED", "SIMPLE_OPEN", "QNOTE", "PROGRESS_ROWS",
    "RANGES", "MILESTONES", "TIMELINE", "CONJECTURES", "BIBTEX", "TEX_FIX",
    "MATH_RE", "CITE_RE", "ADRABI_AFFILIATION", "FAHID_AFFILIATION", "CSS",
)
FAHID_JSONLD_AFFILIATION = (
    "Superior School of Technology, Ibn Tofail University, Kenitra, Morocco"
)


def hash_generated():
    return {
        name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        for name in GENERATED
    }


def build_once():
    proc = subprocess.run(
        [sys.executable, "-I", str(TOOLS / "make_site.py")],
        cwd=ROOT, capture_output=True, text=True,
    )
    if proc.returncode != 0:
        raise AssertionError(
            "generator failed: " + proc.stdout[-500:] + proc.stderr[-1000:]
        )


class SiteModularTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_once()
        cls.first_hashes = hash_generated()
        build_once()
        cls.second_hashes = hash_generated()
        cls.html = (ROOT / "docs" / "index.html").read_text(encoding="utf-8")
        cls.robots = (ROOT / "docs" / "robots.txt").read_text(encoding="utf-8")
        cls.sitemap_text = (ROOT / "docs" / "sitemap.xml").read_text(encoding="utf-8")
        cls.expected_pdfs = [make_site.latest_pdf(slug) for slug, *_ in make_site.PAPERS]

    def jsonld(self):
        match = re.search(
            r'<script type="application/ld\+json">(.*?)</script>', self.html, re.S
        )
        self.assertIsNotNone(match)
        return json.loads(match.group(1))

    def meta(self):
        return dict(re.findall(r'<meta (?:name|property)="([^"]+)" content="([^"]*)">', self.html))

    def test_main_builds_lean_pages_before_publication(self):
        calls = []
        with mock.patch.object(make_site, "build_all", side_effect=lambda _repo: calls.append("lean")), \
                mock.patch.object(make_site, "write_outputs", side_effect=lambda *_args: calls.append("publish")):
            make_site.main()
        self.assertEqual(calls, ["lean", "publish"])

    def test_paper_source_links_use_published_github_files(self):
        self.assertNotIn('href="paper/', self.html)
        self.assertEqual(self.html.count("https://github.com/abderrahim-lectures/wilf-conjecture/blob/main/paper/"), 33)

    def test_shim_exports(self):
        for name in PUBLIC_FUNCTIONS:
            self.assertTrue(callable(getattr(make_site, name, None)), name)
        for name in PUBLIC_CONSTANTS:
            self.assertTrue(hasattr(make_site, name), name)
        self.assertIs(make_site.esc, site_render.esc)
        self.assertIs(make_site.md_text, site_render.md_text)
        self.assertIs(make_site.TITLE, site_data.TITLE)
        self.assertIs(make_site.PAPERS, site_data.PAPERS)
        self.assertIs(make_site.CSS, site_assets.CSS)
        self.assertEqual(make_site.fix_math(r"\vm G"), r"\operatorname{vm} G")
        self.assertIn('class="cite"', make_site.cite_tokens("[[wilf1978]]"))
        self.assertIn('href="#paper-3"', make_site.link_papers("Paper 3"))
        self.assertTrue(make_site.table(["A"], [["B"]]).startswith('<div class="table-wrap">'))
        self.assertIs(make_site.main, __import__("make_site").main)

    def test_module_sizes(self):
        modules = (
            "site_data.py", "site_render.py", "site_assets.py",
            "home_page.py", "publish.py",
        )
        for name in modules:
            lines = len((TOOLS / name).read_text(encoding="utf-8").splitlines())
            self.assertLess(lines, 800, name)
        make_lines = len((TOOLS / "make_site.py").read_text(encoding="utf-8").splitlines())
        self.assertLess(make_lines, 100)
        self.assertTrue((ROOT / "DEVELOPMENT.md").is_file())

    def test_paper_pdf_links(self):
        self.assertEqual(len(make_site.PAPERS), 33)
        self.assertEqual(len(self.expected_pdfs), 33)
        self.assertEqual(len(set(self.expected_pdfs)), 33)
        found = re.findall(r'href="pdf/([^"]+)"', self.html)
        self.assertEqual(set(found), set(self.expected_pdfs))
        for pdf in self.expected_pdfs:
            self.assertTrue((ROOT / "pdf" / pdf).is_file(), pdf)

    def test_corrected_affiliations(self):
        self.assertEqual(
            make_site.FAHID_AFFILIATION,
            "Superior School of Technology, Scientific Research and Innovation "
            "Laboratory, Ibn Tofail University, Kenitra, Morocco",
        )
        self.assertNotIn("Higher School of Technology", self.html)
        self.assertNotIn("Higher School of Technology", make_site.FAHID_AFFILIATION)
        self.assertIn(html.escape(make_site.FAHID_AFFILIATION), self.html)
        self.assertIn(html.escape(make_site.ADRABI_AFFILIATION), self.html)
        self.assertEqual(self.html.count("Superior School of Technology"), 2)
        authors = {a["name"]: a for a in self.jsonld()["author"]}
        self.assertEqual(
            authors["Brahim Fahid"]["affiliation"][0]["name"],
            FAHID_JSONLD_AFFILIATION,
        )
        self.assertEqual(
            authors["Abderrahim Adrabi"]["affiliation"][0]["name"],
            "Mohammed V University in Rabat, Morocco",
        )

    def test_seo_and_jsonld(self):
        self.assertIn(
            "<title>" + html.escape(make_site.SEO_TITLE) + "</title>", self.html
        )
        self.assertIn('<link rel="canonical" href="' + make_site.SITE_URL + '">', self.html)
        metas = self.meta()
        self.assertIn("33 papers on Wilf's conjecture", html.unescape(metas["description"]))
        self.assertEqual(html.unescape(metas["og:title"]), make_site.SEO_TITLE)
        self.assertEqual(html.unescape(metas["twitter:title"]), make_site.SEO_TITLE)
        self.assertEqual(metas["og:url"], make_site.SITE_URL)
        self.assertEqual(metas["robots"], "index,follow,max-image-preview:large")
        self.assertEqual(metas["twitter:card"], "summary")
        data = self.jsonld()
        self.assertEqual(data["@context"], "https://schema.org")
        self.assertEqual(data["@type"], "CollectionPage")
        self.assertEqual(data["name"], make_site.TITLE)
        self.assertEqual(data["url"], make_site.SITE_URL)
        self.assertEqual(data["inLanguage"], "en")
        self.assertEqual(len(data["author"]), 2)
        self.assertEqual(len(data["hasPart"]), 33)
        self.assertEqual(
            {entry["url"] for entry in data["hasPart"]},
            {make_site.SITE_URL + "pdf/" + pdf for pdf in self.expected_pdfs},
        )

    def test_sitemap_and_robots(self):
        self.assertEqual(
            self.robots,
            "User-agent: *\nAllow: /\n\nSitemap: " + make_site.SITE_URL + "sitemap.xml\n",
        )
        ns = {"s": "http://www.sitemaps.org/schemas/sitemap/0.9"}
        root = ET.fromstring(self.sitemap_text)
        self.assertTrue(root.tag.endswith("urlset"))
        urls = root.findall("s:url", ns)
        locs = [u.find("s:loc", ns).text for u in urls]
        expected = {make_site.SITE_URL} | {
            make_site.SITE_URL + "pdf/" + pdf for pdf in self.expected_pdfs
        }
        for directory in (ROOT / "docs" / "code", ROOT / "docs" / "proofs"):
            for path in directory.rglob("*.html"):
                relative = path.relative_to(ROOT / "docs").as_posix()
                if relative.endswith("/index.html"):
                    relative = relative[:-len("index.html")]
                expected.add(make_site.SITE_URL + relative)
        if (ROOT / "docs" / "axiom-path.html").is_file():
            expected.add(make_site.SITE_URL + "axiom-path.html")
        self.assertEqual(locs[0], make_site.SITE_URL)
        self.assertEqual(len(locs), len(set(locs)))
        self.assertEqual(set(locs), expected)
        for entry in urls:
            lastmod = entry.find("s:lastmod", ns).text
            self.assertRegex(lastmod, r"^\d{4}-\d{2}-\d{2}$")

    def test_deterministic_build(self):
        self.assertEqual(self.first_hashes, self.second_hashes)
        for name in GENERATED:
            self.assertRegex(self.second_hashes[name], r"^[0-9a-f]{64}$")


if __name__ == "__main__":
    unittest.main()

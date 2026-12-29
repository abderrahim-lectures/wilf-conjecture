#!/usr/bin/env python3
"""Focused tests for the numbered paper-item index."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
REPO = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import build_paper_items as builder

INDEX = TOOLS / "paper-items.json"
BUILDER = TOOLS / "build_paper_items.py"


class PaperItemsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(INDEX.read_text(encoding="utf-8"))
        cls.papers = {paper["slug"]: paper for paper in cls.data["papers"]}
        cls.inventory = builder.paper_inventory(REPO)
        cls.pdf_pages = {
            slug: builder.pdf_pages(pdf_path)
            for slug, _tex_path, pdf_path in cls.inventory
        }

    def test_record_shape_and_all_33_slugs(self):
        self.assertEqual(len(self.data["papers"]), 33)
        slugs = [paper["slug"] for paper in self.data["papers"]]
        self.assertEqual(len(slugs), len(set(slugs)))
        self.assertEqual(slugs, sorted(slugs))
        self.assertEqual(set(slugs), {slug for slug, _tex, _pdf in self.inventory})
        for paper in self.data["papers"]:
            self.assertEqual(
                set(paper),
                {"slug", "pdf", "pdf_sha256", "tex_sha256", "items"},
            )
            self.assertIsInstance(paper["items"], list)
            for item in paper["items"]:
                self.assertEqual(set(item), {"label", "kind", "number", "page"})
                self.assertIsInstance(item["label"], str)
                self.assertTrue(item["label"])
                self.assertIn(item["kind"], builder.KIND.values())
                self.assertIsInstance(item["number"], str)
                self.assertRegex(item["number"], r"^\d+\.\d+$")
                self.assertIsInstance(item["page"], int)
                self.assertNotIsInstance(item["page"], bool)
                self.assertGreaterEqual(item["page"], 1)

    def test_unique_slug_label(self):
        pairs = []
        for paper in self.data["papers"]:
            labels = [item["label"] for item in paper["items"]]
            self.assertEqual(len(labels), len(set(labels)), paper["slug"])
            pairs.extend((paper["slug"], label) for label in labels)
        self.assertEqual(len(pairs), len(set(pairs)))

    def test_hashes_match_sources_and_current_pdfs(self):
        for slug, tex_path, pdf_path in self.inventory:
            paper = self.papers[slug]
            self.assertEqual(paper["pdf"], pdf_path.name)
            self.assertEqual(paper["tex_sha256"], builder.sha256(tex_path))
            self.assertEqual(paper["pdf_sha256"], builder.sha256(pdf_path))
            self.assertRegex(paper["tex_sha256"], r"^[0-9a-f]{64}$")
            self.assertRegex(paper["pdf_sha256"], r"^[0-9a-f]{64}$")

    def test_index_matches_real_source_environments(self):
        for slug, tex_path, _pdf_path in self.inventory:
            environments = builder.parse_environments(
                tex_path.read_text(encoding="utf-8")
            )
            source = {}
            for label, kind, _line in environments:
                if label is None:
                    continue
                self.assertNotIn(label, source, f"{slug}: duplicate {label}")
                source[label] = kind
            indexed = {
                item["label"]: item["kind"]
                for item in self.papers[slug]["items"]
            }
            self.assertEqual(set(indexed), set(source), slug)
            for label, kind in source.items():
                self.assertEqual(indexed[label], kind, f"{slug}:{label}")

    def test_physical_page_headings(self):
        total = 0
        for paper in self.data["papers"]:
            pages = self.pdf_pages[paper["slug"]]
            previous_page = 0
            for item in paper["items"]:
                page = item["page"]
                self.assertLessEqual(page, len(pages), f'{paper["slug"]}:{item["label"]}')
                self.assertGreaterEqual(page, previous_page,
                                        f'{paper["slug"]}:{item["label"]}')
                previous_page = page
                self.assertTrue(
                    builder.heading_present(
                        pages[page - 1], item["kind"], item["number"]
                    ),
                    f'{paper["slug"]}:{item["label"]} '
                    f'{item["kind"]} {item["number"]} missing on page {page}',
                )
                total += 1
        count, _skipped = builder.verify_index(REPO, INDEX)
        self.assertEqual(count, total)

    def test_nested_citation_headings(self):
        self.assertTrue(builder.heading_present(
            "Proposition 15.2 ([20, Proposition 2.2(b)]). If a2 > 0.\n",
            "Proposition",
            "15.2",
        ))
        self.assertTrue(builder.heading_present(
            "Theorem 1.1 ([2, Lemma 3.1(c)(ii)]).\n",
            "Theorem",
            "1.1",
        ))
        self.assertFalse(builder.heading_present(
            "Proposition 15.20 ([20, Proposition 2.2(b)]).\n",
            "Proposition",
            "15.2",
        ))
        paper = self.papers["wilf-counterexample-obstructions"]
        item = next(
            entry for entry in paper["items"] if entry["label"] == "rec:spirito22b"
        )
        page_text = self.pdf_pages[paper["slug"]][item["page"] - 1]
        self.assertIn("2.2(b)", page_text)
        self.assertTrue(
            builder.heading_present(page_text, item["kind"], item["number"])
        )
        self.assertTrue(builder.heading_present(
            "       2.3 ([1, Lemma 2.5]). Assume\nLemma\n",
            "Lemma",
            "2.3",
        ))

    def test_verification_command_does_not_need_latex(self):
        before = INDEX.read_bytes()
        pdftotext = shutil.which("pdftotext")
        self.assertIsNotNone(pdftotext)
        with tempfile.TemporaryDirectory() as bin_dir:
            os.symlink(pdftotext, Path(bin_dir) / "pdftotext")
            env = dict(os.environ, PATH=bin_dir)
            result = subprocess.run(
                [sys.executable, "-I", str(BUILDER)],
                cwd=REPO,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        total = sum(len(paper["items"]) for paper in self.data["papers"])
        self.assertIn(f"Verified {total}", result.stdout)
        self.assertEqual(INDEX.read_bytes(), before)
        self.assertFalse(list((REPO / "paper").glob("*.aux")))

    def test_deterministic_rebuild(self):
        with tempfile.TemporaryDirectory(prefix="wilf-items-test-") as tmp:
            output = Path(tmp) / "paper-items.json"
            result = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    str(BUILDER),
                    "--rebuild",
                    "--output",
                    str(output),
                ],
                cwd=REPO,
                capture_output=True,
                text=True,
                timeout=300,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_bytes(), INDEX.read_bytes())
        self.assertFalse(list((REPO / "paper").glob("*.aux")))


if __name__ == "__main__":
    unittest.main()

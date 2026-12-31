#!/usr/bin/env python3
"""Tests for the programme report generator.  Run: python3 -I tools/test_report.py"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import make_report as M  # noqa: E402
import report_publish as P  # noqa: E402
import report_tex as T  # noqa: E402


class ReportTexTest(unittest.TestCase):
    def test_escape_text(self):
        self.assertEqual(T.escape_text("Ap\\'ery"), "Ap\\'{e}ry")
        self.assertEqual(T.escape_text("50% & #1 x_2"), "50\\% \\& \\#1 x\\_2")
        self.assertEqual(T.escape_text("a \u2013 b \u2014 c"), "a -- b --- c")
        self.assertEqual(T.escape_text("Bre\u0161ar"), "Bre\\v{s}ar")
        self.assertEqual(T.escape_text("\u03b1 \u2264 \u03b2"), "\\ensuremath{\\alpha} \\ensuremath{\\le} \\ensuremath{\\beta}")
        with self.assertRaises(ValueError):
            T.escape_text("\u4e2d")

    def test_render_mixed(self):
        self.assertEqual(T.render_mixed("**Lead:** $x_0$ [[k]]", {"k"}),
                         "\\textbf{Lead:} \\(x_0\\) \\cite{k}")
        self.assertEqual(T.render_mixed("[[missing]]", {"k"}), "[missing]")
        self.assertEqual(T.render_mixed("`a/b`"), "\\texttt{a/\\allowbreak{}b}")
        self.assertEqual(T.render_mixed("*it* and <em>that</em>"), "\\emph{it} and \\emph{that}")
        self.assertEqual(T.render_mixed("$a,b$"), "\\(a,\\allowbreak{}b\\)")

    def test_no_double_item(self):
        self.assertNotIn("\\item \\item", M.build_document()["body_tex"])

    def test_regressions(self):
        self.assertEqual(T.render_mixed("`\u03b1\u2087`"),
                         "\\texttt{\\ensuremath{\\alpha}\\ensuremath{{}_{7}}}")
        self.assertEqual(T.render_mixed("*Low $x$ form*"), "\\emph{Low \\(x\\) form}")
        self.assertNotIn("chat-", T.strip_internal("a `chat-abcdef1234` b"))
        self.assertNotIn("results/scripts", T.strip_internal("`bash results/scripts/x.sh`"))
        self.assertNotIn("project record", T.strip_internal("the project record"))

    def test_us_english(self):
        self.assertEqual(T.us_english("The programme centre is realisable"),
                         "The program center is realizable")
        with self.assertRaises(ValueError):
            T.assert_us_english("the programme")
        doc = M.build_document()
        T.assert_us_english(doc["abstract_tex"] + doc["body_tex"])


class ReportDocumentTest(unittest.TestCase):
    def test_sections_present(self):
        doc = M.build_document()
        self.assertEqual(doc["title"], "Wilf's conjecture: program report")
        for name in ("The problem and notation", "Papers", "Timeline of discoveries",
                     "Results in simple terms", "Conjectures of other authors and their state",
                     "Progress", "Lean checks and computations", "References", "Cite this work"):
            self.assertIn("\\section{" + name + "}", doc["body_tex"])

    def test_hash_is_stable_and_content_sensitive(self):
        doc = M.build_document()
        self.assertEqual(P.content_hash(doc), P.content_hash(dict(doc)))
        changed = dict(doc, body_tex=doc["body_tex"] + "\nextra")
        self.assertNotEqual(P.content_hash(doc), P.content_hash(changed))

    def test_no_internal_identifiers(self):
        body = M.build_document()["body_tex"]
        for bad in ("chat-", "results/scripts", "ledger/", "project record", "/home/adrabi"):
            self.assertNotIn(bad, body)

    def test_document_template_english(self):
        doc = M.build_document()
        tex = P._document(doc, 1, "2026/12/31")
        self.assertIn("\\date{Program report, version \\reportversion, compiled \\reportdate}", tex)
        T.assert_us_english(tex)


if __name__ == "__main__":
    unittest.main()

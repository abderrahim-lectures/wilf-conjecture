#!/usr/bin/env python3
"""Regression tests for the Wilf Lean source pages, paper navigation and proof pages."""
import hashlib
import html
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
import unittest
from html.parser import HTMLParser
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
REPO = TOOLS.parent
sys.path.insert(0, str(TOOLS))

from lean_metadata import (EXPECTED_ITEM_COUNT, EXPECTED_MODULE_COUNT,
                           EXPECTED_NODE_COUNT, PAPER_ENTRY_RECORDS, SITE_URL,
                           WILF_IDEA, paper_display_name, recorded_entries)


class SourceTextParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.lines = []
        self.ids = []
        self.current = None

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.append(values["id"])
        if tag == "span" and "line-text" in values.get("class", "").split():
            self.current = []

    def handle_endtag(self, tag):
        if tag == "span" and self.current is not None:
            self.lines.append("".join(self.current))
            self.current = None

    def handle_data(self, data):
        if self.current is not None:
            self.current.append(data)


def load_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def schemas(text):
    result = []
    for block in re.findall(r'<script type="application/ld\+json">(.*?)</script>', text, re.S):
        data = json.loads(block)
        result.extend(data.get("@graph", [data]))
    return result


def code_line_html(relative, number):
    text = (REPO / "docs" / "code" / "source" / (relative + ".html")).read_text(encoding="utf-8")
    marker = f'<span class="code-line" id="L{number}">'
    start = text.index(marker)
    end = text.find('<span class="code-line" id="L', start + len(marker))
    if end < 0:
        end = text.find("</code></pre>", start)
    return text[start:end]


class LeanSiteTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.build = subprocess.run(
            [sys.executable, "-I", str(TOOLS / "lean_code.py")],
            cwd=REPO, check=True, capture_output=True, text=True,
        )
        cls.items = load_json(REPO / "docs" / "code" / "paper-items.json")["items"]
        cls.coverage = load_json(REPO / "docs" / "code" / "coverage.json")
        cls.manifest = load_json(TOOLS / "result-proofs.json")
        cls.axiom_nodes, cls.by_id = cls._load_nodes()
        from lean_parser import LeanSourceIndex
        cls.index = LeanSourceIndex(REPO)
        from paper_docs import PaperDocumentation
        cls.documentation = PaperDocumentation(REPO)

    @staticmethod
    def _load_nodes():
        data = load_json(REPO / "axiom-path.json")
        nodes = data["nodes"]
        return nodes, {node["id"]: node for node in nodes}

    def test_source_pages_preserve_every_lean_source_exactly(self):
        source_root = REPO / "docs" / "code" / "source"
        pages = sorted(source_root.glob("**/*.html"))
        self.assertEqual(len(pages), EXPECTED_MODULE_COUNT)
        for page in pages:
            relative = page.relative_to(source_root).as_posix()[:-len(".html")]
            text = page.read_text(encoding="utf-8")
            parser = SourceTextParser()
            parser.feed(text)
            original = (REPO / relative).read_text(encoding="utf-8").splitlines()
            self.assertEqual(parser.lines, original, relative)
            self.assertEqual(len(parser.ids), len(set(parser.ids)), relative)
            self.assertNotIn("highlight.js", text, relative)
            self.assertIn(WILF_IDEA, text, relative)
        unicode_line = code_line_html("lean/NumericalSemigroup/Paper33TwoDBase.lean", 389)
        self.assertIn("noncomputable def γ", unicode_line)

    def test_every_declaration_has_anchor_and_visible_source_note(self):
        totals = {"anchors": 0, "notes": 0, "paper": 0, "supporting": 0}
        readings = 0
        for page in (REPO / "docs" / "code" / "source").glob("**/*.html"):
            text = page.read_text(encoding="utf-8")
            totals["anchors"] += text.count('class="decl-anchor"')
            totals["notes"] += text.count('class="declaration-note"')
            totals["paper"] += text.count('class="paper-item-links"')
            totals["supporting"] += text.count('class="supporting-declaration"')
            readings += text.count('class="lean-reading"')
            for block in text.split('<span class="code-line"')[1:]:
                if 'class="decl-anchor"' in block:
                    self.assertIn('class="declaration-note"', block, str(page))
            for href in re.findall(r'class="paper-item-link" href="([^"]+)"', text):
                target, fragment = href.split("#", 1)
                self.assertTrue((page.parent / target).resolve().is_file(), href)
                self.assertRegex(fragment, r"^page=[1-9][0-9]*$", href)
        self.assertEqual(totals["anchors"], self.coverage["declarations"])
        self.assertEqual(totals["notes"], self.coverage["declarations"])
        self.assertEqual(totals["paper"], self.coverage["paper_items"])
        self.assertEqual(totals["supporting"], self.coverage["supporting"])
        self.assertEqual(totals["anchors"], totals["notes"])
        self.assertEqual(totals["paper"] + totals["supporting"], totals["anchors"])
        self.assertGreater(readings, 10000)

    def test_anonymous_local_scoped_unicode_and_nested_declarations(self):
        basic = code_line_html("lean/NumericalSemigroup/Basic.lean", 23)
        self.assertIn('class="decl-anchor"', basic)
        self.assertIn("Typeclass instance at line 23", basic)
        anon_instance = code_line_html("lean/NumericalSemigroup/Paper31Families.lean", 76)
        self.assertIn("Typeclass instance at line 76", anon_instance)
        anon_example = code_line_html("lean/NumericalSemigroup/BoolTruncationArchive.lean", 1277)
        self.assertIn("Example at line 1277", anon_example)
        local = code_line_html("lean/NumericalSemigroup/Paper11LPSemantic.lean", 36)
        self.assertIn('class="decl-anchor"', local)
        self.assertIn('class="declaration-note"', local)
        self.assertIn("validRawDecidable", local)
        unicode_anchor = "decl-" + hashlib.sha256(
            "NumericalSemigroup.Paper33.γ".encode("utf-8")
        ).hexdigest()[:20]
        unicode_line = code_line_html("lean/NumericalSemigroup/Paper33TwoDBase.lean", 389)
        self.assertIn(f'id="{unicode_anchor}"', unicode_line)
        nested = self.index.sources["lean/NumericalSemigroup/Paper9Mixed.lean"]["declarations"]
        self.assertIn("NumericalSemigroup.Paper9.MixedInput.thm_mixed", nested)
        self.assertIn("NumericalSemigroup.Paper9.thm_mixed", nested)
        self.assertNotEqual(nested["NumericalSemigroup.Paper9.MixedInput.thm_mixed"][1],
                            nested["NumericalSemigroup.Paper9.thm_mixed"][1])
        from lean_parser import LeanSourceIndex
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "lean").mkdir()
            (root / "lean" / "TestFile.lean").write_text(
                "namespace Outer\nnamespace Inner\n"
                "scoped instance instFoo : Inhabited Nat := ⟨0⟩\n"
                "local instance : Inhabited Bool := ⟨true⟩\n"
                "example : True := trivial\n"
                "noncomputable def γ (n : ℕ) : ℕ := n\n"
                "end Inner\nend Outer\n",
                encoding="utf-8",
            )
            test_index = LeanSourceIndex(root)
            declarations = test_index.sources["lean/TestFile.lean"]["declarations"]
            for name in ("Outer.Inner.instFoo", "Outer.Inner.anonymous_instance_4",
                         "Outer.Inner.anonymous_example_5", "Outer.Inner.γ"):
                self.assertIn(name, declarations)

    def test_literal_line_readings_use_zpd_coverage(self):
        import lean_notes
        self.assertEqual(
            lean_notes.reading_for_line("  intro x"),
            "Introduce hypotheses into the proof context.",
        )
        self.assertEqual(lean_notes.reading_for_line("  rw [foo]"), "Rewrite with the named lemmas.")
        self.assertEqual(
            lean_notes.reading_for_line("  · exact h"),
            "Work on the next subgoal. Finish the current goal with this term.",
        )
        self.assertEqual(
            lean_notes.reading_for_line("  rintro t ⟨x, y, rfl⟩"),
            "Introduce hypotheses and destructure their data.",
        )
        self.assertEqual(
            lean_notes.reading_for_line("  rwa [foo]"),
            "Rewrite with the named lemmas, then close with an assumption.",
        )
        self.assertEqual(
            lean_notes.reading_for_line("  linear_combination h0 + h1"),
            "Finish an equality by the displayed linear combination of hypotheses.",
        )
        self.assertEqual(lean_notes.reading_for_line("theorem foo : True := trivial"), "")
        page = (REPO / "docs" / "code" / "source" /
                "lean/NumericalSemigroup/Depth4Concentrated.lean.html").read_text(encoding="utf-8")
        self.assertIn('<span class="lean-reading">Introduce hypotheses into the proof context.</span>', page)
        self.assertIn('<span class="lean-reading">Rewrite with the named lemmas.</span>', page)

    def test_comment_mapping_validation_and_false_comment_rejection(self):
        from paper_docs import PaperDocumentation
        doc = PaperDocumentation(REPO)
        self.assertEqual(len(doc.papers), 33)
        self.assertTrue(doc.overrides)
        doc.attach_sources(self.index.sources, {})
        for key, override in doc.overrides.items():
            relative, full = key.split("::", 1)
            self.assertIn(full, self.index.sources[relative]["declarations"], key)
            items = doc.items_for(relative, full)
            self.assertEqual([(item["slug"], item["label"]) for item in items],
                             [(override["slug"], override["label"])], key)

        lines = [
            "/-! Theorem `thm:B` section -/",
            "theorem a : True := trivial",
            "",
            "/-- Theorem `thm:B` -/",
            "theorem b : True := trivial",
            "/-- Theorem `thm:B` from `lem:x` -/",
            "theorem c : True := trivial",
            "/-- From `thm:B` -/",
            "theorem d : True := trivial",
            "/-- Theorem `thm:no-such-label` -/",
            "theorem e : True := trivial",
            "/-- **Theorem B (`thm:B`)** chain -/",
            "theorem g : True := trivial",
        ]
        decl_lines = {2: "a", 5: "b", 7: "c", 9: "d", 11: "e", 13: "g"}
        source = {
            "lines": lines,
            "declarations": {name: (line, f"decl-{name}") for line, name in decl_lines.items()},
            "declaration_kinds": {name: "theorem" for name in decl_lines.values()},
            "anonymous_declarations": set(),
        }
        other = {
            "lines": ["/-- Theorem `prop:45` -/", "theorem f : True := trivial"],
            "declarations": {"f": (2, "decl-f")},
            "declaration_kinds": {"f": "theorem"},
            "anonymous_declarations": set(),
        }
        doc.overrides = {}
        doc.scan({"synthetic.lean": source, "other.lean": other},
                 {"synthetic.lean": {"wilf-depth4-concentrated"}})
        self.assertEqual(doc.items_for("synthetic.lean", "a"), [])
        self.assertEqual([(i["slug"], i["label"]) for i in doc.items_for("synthetic.lean", "b")],
                         [("wilf-depth4-concentrated", "thm:B")])
        self.assertEqual(doc.items_for("synthetic.lean", "c"), [])
        self.assertEqual(doc.items_for("synthetic.lean", "d"), [])
        self.assertEqual(doc.items_for("synthetic.lean", "e"), [])
        self.assertEqual([(i["slug"], i["label"]) for i in doc.items_for("synthetic.lean", "g")],
                         [("wilf-depth4-concentrated", "thm:B")])
        self.assertEqual(doc.items_for("other.lean", "f"), [])
        self.assertEqual(doc.items_for("synthetic.lean", "missing"), [])

        bad_slug = PaperDocumentation(REPO)
        bad_slug.overrides = {
            "lean/NumericalSemigroup/Paper29Core.lean::NumericalSemigroup.NS.ell":
                {"slug": "no-such-paper", "label": "def:notation"}
        }
        with self.assertRaises(SystemExit):
            bad_slug._validate_overrides()
        bad_doc = PaperDocumentation(REPO)
        bad_doc.overrides[
            "lean/NumericalSemigroup/Paper29Core.lean::NumericalSemigroup.NS.ell"
        ]["label"] = "lem:shift-criterion"
        with self.assertRaises(SystemExit):
            bad_doc._validate_overrides()
        missing_decl = PaperDocumentation(REPO)
        missing_decl.overrides = doc.overrides or {
            "synthetic.lean::NoSuchDeclaration":
                {"slug": "wilf-depth4-concentrated", "label": "thm:B"}
        }
        with self.assertRaises(SystemExit):
            missing_decl.scan({"synthetic.lean": source}, {})

        stale = dict(self.documentation.papers["wilf-depth4-concentrated"])
        stale["pdf_sha256"] = "0" * 64
        with self.assertRaises(SystemExit):
            self.documentation._validate_paper(stale)

    def test_every_item_direct_or_labeled_fallback_and_exact_declaration_choice(self):
        self.assertEqual(len(self.items), EXPECTED_ITEM_COUNT)
        source_items = load_json(TOOLS / "paper-items.json")["papers"]
        expected_pairs = {
            (paper["slug"], item["label"], item["kind"], item["number"], item["page"])
            for paper in source_items for item in paper["items"]
        }
        actual_pairs = {
            (item["slug"], item["label"], item["kind"], item["number"], item["page"])
            for item in self.items
        }
        self.assertEqual(actual_pairs, expected_pairs)
        source_cache = {}
        for item in self.items:
            self.assertEqual(item["fallback"], f"code/{item['slug']}/")
            self.assertTrue(item["declarations"] or item["fallback"].startswith("code/"))
            for record in item["declarations"]:
                target, anchor = record["url"].split("#", 1)
                page = REPO / "docs" / target
                self.assertTrue(page.is_file(), record["url"])
                if target not in source_cache:
                    source_cache[target] = page.read_text(encoding="utf-8")
                self.assertIn(f'id="{anchor}"', source_cache[target], record["url"])
        for slug in self.documentation.paper_order:
            paper = self.documentation.papers[slug]
            page_text = (REPO / "docs" / "code" / slug / "index.html").read_text(encoding="utf-8")
            fallbacks = 0
            for item in paper["items"]:
                item_records = [r for r in self.items
                                if r["slug"] == slug and r["label"] == item["label"]][0]
                safe = re.sub(r"[^A-Za-z0-9_-]+", "-", item["label"]).strip("-")
                self.assertIn(f'id="item-{safe}"', page_text, item["label"])
                fallbacks += not item_records["declarations"]
            self.assertEqual(page_text.count('class="item-fallback"'), fallbacks, slug)
        from lean_code import LeanCodeSite
        for item in self.items:
            records = item["declarations"]
            if len(records) <= 1:
                continue
            entries = set(recorded_entries(REPO, item["slug"]) or [])
            relatives = [r["url"].split("code/source/", 1)[1].split(".html#", 1)[0] for r in records]
            if any(rel in entries for rel in relatives):
                self.assertIn(relatives[0], entries, (item["slug"], item["label"]))
            exact = [LeanCodeSite._exact_result_name(r["name"], item["label"]) for r in records]
            if any(exact):
                self.assertTrue(exact[0], (item["slug"], item["label"], records[0]["name"]))
        thm_b = next(i for i in self.items
                     if i["slug"] == "wilf-depth4-concentrated" and i["label"] == "thm:B")
        self.assertEqual(thm_b["declarations"][0]["name"],
                         "NumericalSemigroup.Depth4Concentrated.theorem_B_concentrated")
        universal = next(i for i in self.items
                         if i["slug"] == "wilf-universal-genus" and i["label"] == "thm:universal-counting")
        self.assertEqual(universal["declarations"][0]["name"],
                         "NumericalSemigroup.Paper31.thm_universal_counting")
        self.assertIn("Paper31Bound.lean.html#", universal["declarations"][0]["url"])

    def test_all_33_paper_indexes_entry_rules_and_all_source_navigation(self):
        slugs = self.documentation.paper_order
        self.assertEqual(len(slugs), 33)
        for slug in slugs:
            page = REPO / "docs" / "code" / slug / "index.html"
            self.assertTrue(page.is_file(), slug)
            text = page.read_text(encoding="utf-8")
            self.assertIn(paper_display_name(slug), text)
            self.assertIn('href="../../pdf/', text)
            self.assertIn(WILF_IDEA, text)
            if slug not in PAPER_ENTRY_RECORDS:
                self.assertIn("No entry list is recorded for this paper.", text, slug)
            else:
                entries = recorded_entries(REPO, slug)
                self.assertTrue(entries, slug)
                for entry in entries:
                    self.assertIn(f'<code>{html.escape(entry)}</code>', text, (slug, entry))
        all_sources = (REPO / "docs" / "code" / "index.html").read_text(encoding="utf-8")
        links = re.findall(r'class="module-link" href="([^"]+)"', all_sources)
        self.assertEqual(len(links), EXPECTED_MODULE_COUNT)
        for link in links:
            self.assertTrue((REPO / "docs" / "code" / link).resolve().is_file(), link)
        self.assertEqual(len(re.findall(r'class="paper-code-link"', all_sources)), 33)
        unassigned = (REPO / "docs" / "code" / "source" / "lean" / "CheckGeneralQ4.lean.html"
                      ).read_text(encoding="utf-8")
        self.assertIn("No paper assignment is recorded for this module.", unassigned)
        assigned = (REPO / "docs" / "code" / "source" / "lean" / "NumericalSemigroup" /
                    "Depth4Concentrated.lean.html").read_text(encoding="utf-8")
        self.assertNotIn("No paper assignment is recorded for this module.", assigned)
        self.assertIn('class="paper-link"', assigned)

    def test_ordered_proof_pages_dependencies_statuses_and_local_links(self):
        self.assertEqual(len(self.axiom_nodes), EXPECTED_NODE_COUNT)
        self.assertEqual(self.manifest["nodes"], 1802)
        self.assertEqual(self.manifest["proof_pages"], 1802)
        self.assertEqual(len(self.manifest["pages"]), 1802)
        self.assertEqual(self.manifest["cycles"], [])
        self.assertEqual(self.manifest["missing_declaration_anchors"], [])
        self.assertEqual(self.manifest["unresolved_local_refs"], [])
        index_text = (REPO / "docs" / "proofs" / "index.html").read_text(encoding="utf-8")
        index_links = set(re.findall(r'href="([^"]+)"', index_text))
        source_cache = {}
        for record in self.manifest["pages"]:
            page = REPO / "docs" / record["url"]
            self.assertTrue(page.is_file(), record["url"])
            self.assertIn(Path(record["url"]).name, index_links)
            order = record["order"]
            self.assertEqual(order[-1], record["id"])
            self.assertEqual(len(order), len(set(order)))
            node = self.by_id[record["id"]]
            for dep in node.get("depends_on") or []:
                self.assertIn(dep, order)
                self.assertLess(order.index(dep), order.index(record["id"]))
            expected = set()
            stack = [record["id"]]
            while stack:
                current = stack.pop()
                if current in expected:
                    continue
                expected.add(current)
                stack.extend(self.by_id[current].get("depends_on") or [])
            self.assertEqual(set(order), expected)
            self.assertEqual(record["status"], node.get("status"))
            for ref in record["lean_refs"]:
                source = REPO / "docs" / ref["url"].split("#", 1)[0]
                self.assertTrue(source.is_file(), ref["url"])
                key = ref["url"].split("#", 1)[0]
                if key not in source_cache:
                    source_cache[key] = source.read_text(encoding="utf-8")
                self.assertIn(f'id="{ref["anchor"]}"', source_cache[key], ref["url"])
        local_links = 0
        for record in self.manifest["pages"]:
            page = REPO / "docs" / record["url"]
            text = page.read_text(encoding="utf-8")
            self.assertIn(WILF_IDEA, text)
            self.assertIn(record["id"], text)
            for href in re.findall(r'class="lean-declaration-link" href="([^"]+)"', text):
                local_links += 1
                target, anchor = href.split("#", 1)
                source = (page.parent / target).resolve()
                self.assertTrue(source.is_file(), href)
                key = source.relative_to(REPO / "docs").as_posix()
                if key not in source_cache:
                    source_cache[key] = source.read_text(encoding="utf-8")
                self.assertIn(f'id="{anchor}"', source_cache[key], href)
        self.assertGreater(local_links, 0)
        external = (REPO / "docs" / "proofs" / "def_wilf.html").read_text(encoding="utf-8")
        self.assertIn("TauCeti/NumberTheory/NumericalSemigroup/Basic.lean", external)
        self.assertNotIn("code/source/TauCeti", external)
        self.assertNotIn('class="lean-declaration-link"', external)
        wrapper = self.by_id["def_wilf"]
        self.assertIn("AddSubmonoid.IsNumericalSemigroup", external)
        self.assertIn(wrapper["statement"], html.unescape(external))
        self.assertEqual(wrapper.get("kind"), "definition")
        ordered = self.manifest["pages"][next(i for i, p in enumerate(self.manifest["pages"])
                                              if p["id"] == "def_wilf")]
        self.assertEqual(ordered["order"][-1], "def_wilf")
        self.assertIn('id="step-ax_nat"', external)
        self.assertLess(external.index('id="step-ax_nat"'), external.index('id="step-def_wilf"'))
        self.assertIn("proved", external)

    def test_proof_cycle_and_missing_anchor_detection(self):
        from proof_pages import _render_lean_field, topological_order
        with self.assertRaises(SystemExit):
            topological_order("a", {"a": {"depends_on": ["b"]}, "b": {"depends_on": ["a"]}})
        with self.assertRaises(SystemExit):
            topological_order("a", {"a": {"depends_on": ["missing"]}})

        class FakeParser:
            sources = {"lean/X.lean": {"declarations": {}}}

            def resolve_declaration(self, relative, name, prefix=""):
                raise SystemExit("missing declaration")

        with self.assertRaises(SystemExit):
            _render_lean_field("lean/X.lean:NoSuch", FakeParser(), "node")
        _markup, _refs, unresolved = _render_lean_field("NoSuch.lean:foo;bar", FakeParser(), "node")
        self.assertEqual([entry["raw"] for entry in unresolved], ["NoSuch.lean:foo", "bar"])
        class AmbiguousParser:
            sources = {"a/X.lean": {"declarations": {}}, "b/X.lean": {"declarations": {}}}
        _markup, _refs, unresolved = _render_lean_field("X.lean:foo", AmbiguousParser(), "node")
        self.assertEqual([entry["raw"] for entry in unresolved], ["X.lean:foo"])

    def test_generator_has_no_workspace_paths(self):
        for name in ("make_site.py", "publish.py", "home_page.py", "site_assets.py", "pdf_assets.py",
                     "build_paper_items.py", "lean_metadata.py", "lean_parser.py", "lean_html.py",
                     "lean_notes.py", "paper_docs.py", "lean_code.py", "proof_pages.py", "check_source_pages.py"):
            text = (TOOLS / name).read_text(encoding="utf-8")
            self.assertNotIn("/tmp/", text, name)
            self.assertNotIn("/home/", text, name)

    def test_seo_metadata_canonical_urls_and_wilf_idea(self):
        pages = sorted((REPO / "docs" / "code").glob("**/*.html")) + \
            sorted((REPO / "docs" / "proofs").glob("**/*.html"))
        self.assertEqual(len(pages), EXPECTED_MODULE_COUNT + 33 + 1 + 1802 + 1)
        canonical_urls = []
        titles = []
        descriptions = []
        for page in pages:
            text = page.read_text(encoding="utf-8")
            rel = page.relative_to(REPO / "docs").as_posix()
            if page.name == "index.html":
                canonical = SITE_URL + rel[:-len("index.html")]
            else:
                canonical = SITE_URL + rel
            canonical_urls.append(canonical)
            self.assertEqual(len(re.findall(r"<title>.+?</title>", text, re.S)), 1, rel)
            self.assertEqual(len(re.findall(r'<meta name="description" content="[^"]+">', text)), 1, rel)
            self.assertEqual(len(re.findall(r'<link rel="canonical" href="[^"]+">', text)), 1, rel)
            self.assertIn(f'<link rel="canonical" href="{html.escape(canonical, quote=True)}">', text, rel)
            self.assertIn('<meta name="robots" content="index,follow">', text, rel)
            self.assertIn('aria-label="Breadcrumb"', text, rel)
            self.assertIn(WILF_IDEA, text, rel)
            self.assertNotIn("human-approved", text.lower(), rel)
            self.assertNotIn("approved by a human", text.lower(), rel)
            title = re.search(r"<title>(.*?)</title>", text, re.S).group(1)
            description = re.search(r'<meta name="description" content="([^"]+)"', text).group(1)
            self.assertGreaterEqual(len(description), 40, rel)
            titles.append(title)
            descriptions.append(description)
            metadata = schemas(text)
            types = {item.get("@type") for item in metadata}
            self.assertTrue(types & {"WebPage", "CollectionPage"}, rel)
            self.assertIn("BreadcrumbList", types, rel)
            if rel == "code/index.html" or (rel.startswith("code/") and rel.endswith("/index.html")
                                             and not rel.startswith("code/source/")):
                self.assertIn("CollectionPage", types, rel)
            if rel.startswith("code/source/"):
                self.assertEqual(len(re.findall(r"<h1>.*?</h1>", text, re.S)), 1, rel)
                code = [item for item in metadata if item.get("@type") == "SoftwareSourceCode"]
                self.assertEqual(len(code), 1, rel)
                self.assertEqual(code[0].get("programmingLanguage"), "Lean 4", rel)
                self.assertEqual(code[0].get("url"), canonical, rel)
                self.assertEqual(code[0].get("codeRepository"),
                                 "https://github.com/abderrahim-lectures/wilf-conjecture")
        self.assertEqual(len(canonical_urls), len(set(canonical_urls)))
        self.assertEqual(len(titles), len(set(titles)))
        self.assertEqual(len(descriptions), len(set(descriptions)))

    def test_stale_code_and_proof_pages_are_removed(self):
        from lean_code import LeanCodeSite
        from proof_pages import _clean_proof_outputs
        code_root = REPO / "docs" / "code"
        proofs_root = REPO / "docs" / "proofs"
        expected_code = set(code_root.rglob("*.html"))
        expected_proofs = set(proofs_root.rglob("*.html"))
        stale_code = code_root / "stale-dir" / "index.html"
        stale_proof = proofs_root / "stale-dir" / "old.html"
        for path in (stale_code, stale_proof):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("stale", encoding="utf-8")

        class Dummy:
            docs = REPO / "docs"

        LeanCodeSite._clean_code_outputs(Dummy(), expected_code)
        _clean_proof_outputs(REPO / "docs", expected_proofs)
        self.assertFalse(stale_code.exists())
        self.assertFalse(stale_code.parent.exists())
        self.assertFalse(stale_proof.exists())
        self.assertFalse(stale_proof.parent.exists())
        self.assertEqual(len(list((code_root / "source").glob("**/*.html"))),
                         EXPECTED_MODULE_COUNT)

    def test_generator_modules_stay_under_800_lines(self):
        names = [
            "lean_metadata.py", "lean_parser.py", "lean_html.py", "lean_notes.py",
            "paper_docs.py", "lean_code.py", "proof_pages.py", "check_source_pages.py",
            "test_lean_site.py",
        ]
        for name in names:
            path = TOOLS / name
            self.assertTrue(path.is_file(), name)
            lines = len(path.read_text(encoding="utf-8").splitlines())
            self.assertLess(lines, 800, (name, lines))


if __name__ == "__main__":
    unittest.main()

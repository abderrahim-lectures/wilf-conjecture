#!/usr/bin/env python3
"""Generate static Lean source pages, paper code indexes and paper-item links."""
import json
import posixpath
import re
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_html import breadcrumb_html, esc, esc_text, page_head, schema_breadcrumbs
from lean_metadata import (EXPECTED_MODULE_COUNT, PAPER_ENTRY_RECORDS,
                           REPOSITORY_URL, SITE_URL, SOURCE_ROOTS, WILF_IDEA,
                           paper_display_name, recorded_entries)
from lean_notes import reading_for_line
from lean_parser import LeanSourceIndex
from paper_docs import PaperDocumentation
from site_assets import CSS, THEME_JS


def _rel(from_rel, target_rel):
    return posixpath.relpath(target_rel, posixpath.dirname(from_rel))


def _safe_id(label):
    return re.sub(r"[^A-Za-z0-9_-]+", "-", label).strip("-")


class LeanCodeSite(LeanSourceIndex):
    def __init__(self, repo):
        super().__init__(repo)
        self.docs = self.repo / "docs"
        self.documentation = PaperDocumentation(self.repo)
        if len(self.sources) != EXPECTED_MODULE_COUNT:
            raise SystemExit(
                f"lean-code: expected {EXPECTED_MODULE_COUNT} published Lean files, "
                f"found {len(self.sources)}"
            )
        self.entry_files = {}
        self.entry_owner = defaultdict(set)
        self.has_entry_record = {}
        self.paper_files = {}
        self.file_papers = defaultdict(set)
        self.mapped_by_item = defaultdict(list)
        self.mapped_modules = defaultdict(set)
        self._prepare_papers()

    def _prepare_papers(self):
        for slug in self.documentation.paper_order:
            entries = recorded_entries(self.repo, slug)
            self.has_entry_record[slug] = entries is not None
            entries = set(entries or [])
            missing = sorted(entry for entry in entries if entry not in self.sources)
            if missing:
                raise SystemExit(
                    f"lean-code: recorded entry modules missing for {slug}: {', '.join(missing)}"
                )
            self.entry_files[slug] = entries
            for entry in entries:
                self.entry_owner[entry].add(slug)
        self.documentation.attach_sources(self.sources, self.entry_owner)
        for relative in sorted(self.sources):
            source = self.sources[relative]
            for full, (line, anchor) in source["declarations"].items():
                for item in self.documentation.items_for(relative, full):
                    key = (item["slug"], item["label"])
                    self.mapped_by_item[key].append({
                        "name": full,
                        "relative": relative,
                        "anchor": anchor,
                        "line": line,
                    })
                    self.mapped_modules[item["slug"]].add(relative)
        for slug in self.documentation.paper_order:
            base = set(self.entry_files[slug]) | set(self.mapped_modules.get(slug, set()))
            files = self.closure(base) if base else set()
            self.paper_files[slug] = files
            for relative in files:
                self.file_papers[relative].add(slug)
        self.documentation.validate_used(set(self.sources))

    @staticmethod
    def _exact_result_name(full, label):
        prefix, _sep, suffix = label.partition(":")
        base = full.rsplit(".", 1)[-1].lower()
        normalized = re.sub(r"[^a-z0-9]+", "_", suffix.lower()).strip("_")
        kind = {
            "thm": "theorem", "lem": "lemma", "prop": "proposition",
            "cor": "corollary", "def": "definition", "ex": "example",
            "rem": "remark", "rec": "rec", "conj": "conjecture",
        }.get(prefix, prefix)
        forms = {
            normalized, f"{prefix}_{normalized}", f"{kind}_{normalized}",
            f"paper_{normalized}", f"paper_{prefix}_{normalized}",
            f"paper_{kind}_{normalized}",
        }
        for form in forms:
            if form and (base == form or (len(form) >= 3 and base.startswith(form + "_"))):
                return True
        return False

    def _declaration_rank(self, slug, label, record):
        direct_entry = record["relative"] in self.entry_files.get(slug, set())
        exact = self._exact_result_name(record["name"], label)
        return (not direct_entry, not exact, record["relative"],
                record["name"].rsplit(".", 1)[-1].lower(), record["line"], record["name"])

    def _declarations_for_item(self, slug, label):
        records = list(self.mapped_by_item.get((slug, label), []))
        records.sort(key=lambda record: self._declaration_rank(slug, label, record))
        return records

    def _declaration_documentation(self, relative, full):
        items = self.documentation.items_for(relative, full)
        note = self.documentation.note_for(relative, full, items)
        note_html = f' — <span class="declaration-note">{esc(note)}</span>'
        if not items:
            label = '<span class="supporting-declaration">supporting declaration</span>'
            return f'<span class="declaration-annotation">{label}{note_html}</span>', False
        links = []
        for item in items:
            href = self.documentation.pdf_href(relative, item)
            text = f"{item['kind']} {item['number']}, p. {item['page']}"
            links.append(
                f'<a class="paper-item-link" href="{esc(href)}" '
                f'aria-label="{esc(full)} corresponds to {esc(text)}" '
                f'title="{esc(item["slug"])} · {esc(item["label"])}">{esc(text)}</a>'
            )
        label = '<span class="paper-item-links">Paper: ' + " · ".join(links) + "</span>"
        return f'<span class="declaration-annotation">{label}{note_html}</span>', True

    def _source_url(self, relative):
        return SITE_URL + "code/source/" + relative + ".html"

    def _write_source_page(self, relative):
        source = self.sources[relative]
        page_rel = "code/source/" + relative + ".html"
        target = self.docs / page_rel
        canonical = self._source_url(relative)
        declaration_count = len(source["declarations"])
        title = relative + " — Lean 4 source | Wilf's conjecture"
        description = (
            f"Lean 4 source {relative}: {declaration_count} anchored declarations, "
            "line numbers, plain-language line readings and linked paper items for "
            "Wilf's conjecture."
        )
        crumbs = [("Home", SITE_URL), ("All Lean sources", SITE_URL + "code/"), (relative, canonical)]
        code_id = canonical + "#code"
        schemas = [
            {"@type": "WebPage", "@id": canonical, "url": canonical, "name": title,
             "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
             "mainEntity": {"@id": code_id}, "breadcrumb": {"@id": canonical + "#breadcrumb"}},
            {"@type": "SoftwareSourceCode", "@id": code_id, "name": relative, "url": canonical,
             "programmingLanguage": "Lean 4", "codeRepository": REPOSITORY_URL},
            schema_breadcrumbs(crumbs),
        ]
        anchors = defaultdict(list)
        declaration_docs = defaultdict(list)
        mapped_count = 0
        for full, (number, anchor) in source["declarations"].items():
            anchors[number].append(anchor)
            doc_html, mapped = self._declaration_documentation(relative, full)
            declaration_docs[number].append(doc_html)
            mapped_count += int(mapped)
        code_lines = source.get("code_lines") or self._code_lines(source["text"])
        lines = []
        for number, line in enumerate(source["lines"], 1):
            marker = "".join(
                f'<span class="decl-anchor" id="{anchor}"></span>' for anchor in anchors[number]
            )
            reading = reading_for_line(code_lines[number - 1])
            reading_html = (f'<span class="declaration-annotation"> — '
                            f'<span class="lean-reading">{esc(reading)}</span></span>') if reading else ""
            lines.append(
                f'<span class="code-line" id="L{number}">{marker}'
                f'<a class="line-number" href="#L{number}" aria-label="Line {number}">{number}</a>'
                f'<span class="line-text">{esc(line)}</span>'
                f'{"".join(declaration_docs[number])}{reading_html}</span>'
            )
        papers = sorted(self.file_papers.get(relative, set()))
        if papers:
            paper_items = "".join(
                f'<li><a class="paper-link" href="{esc(_rel(page_rel, f"code/{slug}/index.html"))}">'
                f'{esc(paper_display_name(slug))}</a></li>'
                for slug in papers
            )
            paper_html = f'<ul class="module-list">{paper_items}</ul>'
        else:
            paper_html = '<p class="no-paper-assignment">No paper assignment is recorded for this module.</p>'
        github = REPOSITORY_URL + "/blob/main/" + relative
        body = f"""<body><nav><div class="wrap"><a class="brand" href="{esc(_rel(page_rel, "index.html"))}"><span class="prompt">❯</span> wilf <span class="brand-dim">/ Lean source</span></a>
<div class="navlinks"><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">Lean 4 source · {len(source['lines'])} lines · {declaration_count} declarations</span>
<h1><code>{esc(relative)}</code></h1>
<p class="paper-idea"><strong>The idea.</strong> {WILF_IDEA} This page shows the Lean definitions and proof steps behind that idea. A paper link appears beside each declaration whose paper item is recorded.</p>
<p><a href="{esc(github)}" target="_blank" rel="noopener">View this file on GitHub</a></p>
<h2>Papers using this module</h2>{paper_html}
<p class="paper-doc-summary">{mapped_count} declarations link to numbered paper items and PDF pages. {declaration_count - mapped_count} supporting declarations have no one-to-one numbered item recorded.</p>
<pre id="code" class="source-code" aria-label="Lean source code"><code>{''.join(lines)}</code></pre>
</div></section></main><script>{THEME_JS}</script></body></html>"""
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(page_head(title, description, canonical, schemas, CSS) + body, encoding="utf-8")

    def _write_paper_page(self, slug, paper):
        page_rel = f"code/{slug}/index.html"
        target = self.docs / page_rel
        canonical = SITE_URL + f"code/{slug}/"
        short = paper_display_name(slug)
        files = sorted(self.paper_files.get(slug, set()))
        entries = sorted(self.entry_files.get(slug, set()))
        mapped = sorted(self.mapped_modules.get(slug, set()))
        imported = sorted(set(files) - set(entries) - set(mapped))
        title = short + " — Lean 4 code | Wilf's conjecture"
        description = (
            f"Browse {len(files)} Lean 4 source files for {slug}: recorded entry modules, "
            "mapped declaration modules, import closures and every numbered paper item."
        )
        crumbs = [("Home", SITE_URL), ("All Lean sources", SITE_URL + "code/"),
                  (short + " Lean code", canonical)]
        module_items = [
            {"@type": "ListItem", "position": index,
             "url": SITE_URL + "code/source/" + relative + ".html#code"}
            for index, relative in enumerate(files, 1)
        ]
        schemas = [
            {"@type": "CollectionPage", "@id": canonical, "url": canonical, "name": title,
             "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
             "mainEntity": {"@type": "ItemList", "numberOfItems": len(files),
                            "itemListElement": module_items},
             "breadcrumb": {"@id": canonical + "#breadcrumb"}},
            schema_breadcrumbs(crumbs),
        ]

        def module_list(paths):
            return "".join(
                f'<li><a class="module-link" href="{esc(_rel(page_rel, f"code/source/{path}.html"))}">'
                f'<code>{esc(path)}</code></a></li>'
                for path in paths
            )

        if self.has_entry_record.get(slug) and entries:
            entry_html = f'<ul class="module-list">{module_list(entries)}</ul>'
        elif self.has_entry_record.get(slug):
            entry_html = '<p class="paper-doc-summary">No entry module matches the recorded pattern.</p>'
        else:
            entry_html = '<p class="no-entry-list">No entry list is recorded for this paper.</p>'
        mapped_html = (f'<ul class="module-list">{module_list(mapped)}</ul>'
                       if mapped else '<p class="paper-doc-summary">No mapped declaration modules are recorded.</p>')
        imported_html = (f'<ul class="module-list">{module_list(imported)}</ul>'
                         if imported else '<p class="paper-doc-summary">No further imported modules are recorded.</p>')
        item_rows = []
        for item in paper["items"]:
            label = item["label"]
            records = self._declarations_for_item(slug, label)
            pdf_rel = _rel(page_rel, "pdf/" + paper["pdf"])
            heading = (
                f'<a href="{esc(pdf_rel)}#page={item["page"]}">'
                f'{esc(item["kind"])} {esc(item["number"])}, p. {item["page"]}</a> '
                f'<code>{esc(label)}</code>'
            )
            if records:
                links = " · ".join(
                    f'<a class="lean-declaration-link" '
                    f'href="{esc(_rel(page_rel, f"code/source/{rec["relative"]}.html") + "#" + rec["anchor"])}">'
                    f'<code>{esc(rec["name"])}</code></a>'
                    for rec in records
                )
                detail = f'<div class="item-declarations">Declarations: {links}</div>'
            else:
                fallback = f"code/{slug}/"
                detail = (
                    '<div class="item-fallback">No mapped Lean declaration. '
                    f'Fallback: <a href="./#item-{esc(_safe_id(label))}">{esc(fallback)}</a></div>'
                )
            item_rows.append(
                f'<li id="item-{esc(_safe_id(label))}">{heading}{detail}</li>'
            )
        body = f"""<body><nav><div class="wrap"><a class="brand" href="{esc(_rel(page_rel, "index.html"))}"><span class="prompt">❯</span> wilf <span class="brand-dim">/ paper code</span></a>
<div class="navlinks"><a href="{esc(_rel(page_rel, "code/index.html"))}">All sources</a><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">Lean 4 code · {len(files)} source files · {len(paper['items'])} numbered items</span>
<h1>{esc(short)} — Lean code</h1>
<p class="paper-idea"><strong>The idea.</strong> {WILF_IDEA}</p>
<p><a href="{esc(_rel(page_rel, "pdf/" + paper['pdf']))}">PDF</a></p>
<h2>Entry modules</h2>{entry_html}
<h2>Mapped declaration modules</h2>{mapped_html}
<h2>Imported modules</h2>{imported_html}
<h2>Numbered paper items</h2><ul class="item-list">{''.join(item_rows)}</ul>
</div></section></main><script>{THEME_JS}</script></body></html>"""
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(page_head(title, description, canonical, schemas, CSS) + body, encoding="utf-8")

    def _write_all_sources_page(self):
        page_rel = "code/index.html"
        target = self.docs / page_rel
        canonical = SITE_URL + "code/"
        title = "All Lean sources — Wilf's conjecture"
        description = (
            f"Index of all {len(self.sources)} published Lean 4 source files, "
            "with declaration anchors, line readings and links to the 33 paper code indexes."
        )
        crumbs = [("Home", SITE_URL), ("All Lean sources", canonical)]
        schemas = [
            {"@type": "CollectionPage", "@id": canonical, "url": canonical, "name": title,
             "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
             "breadcrumb": {"@id": canonical + "#breadcrumb"}},
            schema_breadcrumbs(crumbs),
        ]
        groups = []
        for top in SOURCE_ROOTS:
            paths = sorted(rel for rel in self.sources if rel.startswith(top + "/"))
            links = "".join(
                f'<li><a class="module-link" href="{esc(_rel(page_rel, f"code/source/{path}.html"))}">'
                f'<code>{esc(path)}</code></a></li>'
                for path in paths
            )
            groups.append(f'<h2>{esc(top)}/ ({len(paths)} files)</h2><ul class="module-list">{links}</ul>')
        papers = "".join(
            f'<li><a class="paper-code-link" href="{esc(_rel(page_rel, f"code/{slug}/index.html"))}">'
            f'{esc(paper_display_name(slug))}</a></li>'
            for slug in self.documentation.paper_order
        )
        body = f"""<body><nav><div class="wrap"><a class="brand" href="{esc(_rel(page_rel, "index.html"))}"><span class="prompt">❯</span> wilf <span class="brand-dim">/ all Lean sources</span></a>
<div class="navlinks"><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">Lean 4 sources · {len(self.sources)} files · {len(self.documentation.paper_order)} papers</span>
<h1>All Lean sources</h1>
<p class="paper-idea"><strong>The idea.</strong> {WILF_IDEA}</p>
<p><a class="btn" href="{esc(_rel(page_rel, "proofs/index.html"))}">Proof pages</a></p>
<h2>Paper code indexes</h2><ul class="module-list">{papers}</ul>
{''.join(groups)}
</div></section></main><script>{THEME_JS}</script></body></html>"""
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(page_head(title, description, canonical, schemas, CSS) + body, encoding="utf-8")

    def _paper_item_index(self):
        records = []
        for slug in self.documentation.paper_order:
            paper = self.documentation.papers[slug]
            for item in paper["items"]:
                record = dict(item)
                record["slug"] = slug
                record["pdf"] = paper["pdf"]
                declarations = self._declarations_for_item(slug, item["label"])
                record["declarations"] = [
                    {"name": rec["name"],
                     "url": f"code/source/{rec['relative']}.html#{rec['anchor']}"}
                    for rec in declarations
                ]
                record["fallback"] = f"code/{slug}/"
                records.append(record)
        return records

    def _clean_code_outputs(self, expected):
        code_root = self.docs / "code"
        if not code_root.exists():
            return
        for path in code_root.rglob("*.html"):
            if path not in expected:
                path.unlink()
        for directory in sorted(
            (p for p in code_root.rglob("*") if p.is_dir()),
            key=lambda p: len(p.parts), reverse=True,
        ):
            try:
                directory.rmdir()
            except OSError:
                pass

    def build(self):
        expected = set()
        for relative in sorted(self.sources):
            self._write_source_page(relative)
            expected.add(self.docs / "code" / "source" / (relative + ".html"))
        for slug in self.documentation.paper_order:
            paper = self.documentation.papers[slug]
            self._write_paper_page(slug, paper)
            expected.add(self.docs / "code" / slug / "index.html")
        self._write_all_sources_page()
        expected.add(self.docs / "code" / "index.html")
        self._clean_code_outputs(expected)
        code_root = self.docs / "code"
        code_root.mkdir(parents=True, exist_ok=True)
        items = self._paper_item_index()
        (code_root / "paper-items.json").write_text(
            json.dumps({"items": items}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        coverage = self.documentation.coverage(self.sources)
        (code_root / "coverage.json").write_text(
            json.dumps(coverage, indent=2) + "\n", encoding="utf-8")
        mapped_items = sum(1 for item in items if item["declarations"])
        summary = {
            "source_pages": len(self.sources),
            "declarations": coverage["declarations"],
            "mapped_declarations": coverage["paper_items"],
            "supporting_declarations": coverage["supporting"],
            "paper_items": len(items),
            "mapped_items": mapped_items,
            "fallback_items": len(items) - mapped_items,
            "paper_indexes": len(self.documentation.paper_order),
            "overrides": len(self.documentation.overrides),
        }
        print(
            f"code pages: {summary['source_pages']} source pages; "
            f"{summary['paper_indexes']} paper indexes; "
            f"{summary['declarations']} declarations; "
            f"{summary['mapped_declarations']} mapped declarations; "
            f"{summary['paper_items']} paper items ({summary['mapped_items']} mapped, "
            f"{summary['fallback_items']} fallback); {summary['overrides']} overrides"
        )
        return summary


def build_all(repo):
    site = LeanCodeSite(repo)
    summary = site.build()
    from proof_pages import build_proof_pages
    proof_summary = build_proof_pages(repo, parser=site)
    summary["proof_pages"] = proof_summary["proof_pages"]
    summary["proof_nodes"] = proof_summary["nodes"]
    summary["local_lean_links"] = proof_summary["local_lean_links"]
    return summary


def main():
    repo = Path(__file__).resolve().parent.parent
    build_all(repo)


if __name__ == "__main__":
    main()

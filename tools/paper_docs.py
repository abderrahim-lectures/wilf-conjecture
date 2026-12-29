"""Resolve Lean declarations to verified paper items and recorded overrides."""
import hashlib
import json
import posixpath
import re
from collections import defaultdict
from pathlib import Path

from lean_metadata import (EXPECTED_ITEM_COUNT, EXPECTED_PAPER_COUNT,
                           KIND_START_RE, LABEL_RE, RESULT_KINDS)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class PaperDocumentation:
    def __init__(self, repo):
        self.repo = Path(repo)
        data = json.loads((self.repo / "tools" / "paper-items.json").read_text(encoding="utf-8"))
        records = data.get("papers") if isinstance(data, dict) else None
        if not isinstance(records, list):
            raise SystemExit("paper-docs: paper-items.json must hold a papers list")
        if len(records) != EXPECTED_PAPER_COUNT:
            raise SystemExit(f"paper-docs: expected {EXPECTED_PAPER_COUNT} papers, found {len(records)}")
        self.papers = {}
        self.paper_order = []
        self.by_label = defaultdict(list)
        self._items = {}
        total_items = 0
        for paper in records:
            slug = paper.get("slug")
            if not slug or slug in self.papers:
                raise SystemExit(f"paper-docs: invalid or duplicate paper slug {slug}")
            self._validate_paper(paper)
            self.papers[slug] = paper
            self.paper_order.append(slug)
            seen = set()
            for item in paper["items"]:
                label = item["label"]
                if label in seen:
                    raise SystemExit(f"paper-docs: duplicate item {slug}:{label}")
                seen.add(label)
                record = dict(item)
                record.update(slug=slug, pdf=paper["pdf"])
                self.by_label[label].append(record)
                self._items[(slug, label)] = record
                total_items += 1
        if total_items != EXPECTED_ITEM_COUNT:
            raise SystemExit(f"paper-docs: expected {EXPECTED_ITEM_COUNT} items, found {total_items}")
        override_path = self.repo / "tools" / "paper-declarations.json"
        self.overrides = {}
        if override_path.is_file():
            self.overrides = json.loads(override_path.read_text(encoding="utf-8"))
            if not isinstance(self.overrides, dict):
                raise SystemExit("paper-docs: paper-declarations.json must hold an object")
        self._validate_overrides()
        self._sources = {}
        self.entry_owners = {}

    def _validate_paper(self, paper):
        slug = paper["slug"]
        tex = self.repo / "paper" / f"{slug}.tex"
        pdf = self.repo / "pdf" / paper["pdf"]
        if not tex.is_file() or not pdf.is_file():
            raise SystemExit(f"paper-docs: missing paper source or PDF for {slug}")
        if sha256(tex) != paper["tex_sha256"] or sha256(pdf) != paper["pdf_sha256"]:
            raise SystemExit(f"paper-docs: stale paper index hashes for {slug}")
        labels = set(re.findall(r"\\label\{([^}]+)\}", tex.read_text(encoding="utf-8")))
        items = paper.get("items")
        if not isinstance(items, list):
            raise SystemExit(f"paper-docs: {slug} items must be a list")
        for item in items:
            label = item.get("label")
            if label not in labels:
                raise SystemExit(f"paper-docs: unknown label {slug}:{label}")
            if item.get("kind") not in {k.title() for k in RESULT_KINDS} and item.get("kind") != "Remark":
                raise SystemExit(f"paper-docs: invalid item kind {slug}:{label}")
            if not isinstance(item.get("number"), str) or not re.fullmatch(r"\d+\.\d+", item["number"]):
                raise SystemExit(f"paper-docs: invalid item number {slug}:{label}")
            if not isinstance(item.get("page"), int) or item["page"] < 1:
                raise SystemExit(f"paper-docs: invalid item page {slug}:{label}")

    def _doc_lines(self):
        paths = [self.repo / "lean" / "README.md",
                 Path("/tmp/omm-sched/formalization-status.md")]
        lines = []
        for path in paths:
            if path.is_file():
                lines.extend(path.read_text(encoding="utf-8").splitlines())
        return lines

    @staticmethod
    def _doc_mentions_name(line, full):
        parts = full.split(".")
        names = {full, parts[-1]}
        for size in (2, 3):
            if len(parts) >= size:
                names.add(".".join(parts[-size:]))
        for name in names:
            if re.search(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", line):
                return True
        for token in re.findall(r"[A-Za-z_][\w'.!]*(?:/[A-Za-z_][\w'.!]*)+", line):
            slash = token.split("/")
            first = slash[0]
            base = first.rsplit(".", 1)[-1]
            stem = base.rsplit("_", 1)[0] if "_" in base else ""
            for part in slash[1:]:
                candidates = [part, base + "_" + part]
                if stem:
                    candidates.append(stem + "_" + part)
                if any(full == candidate or full.endswith("." + candidate)
                       for candidate in candidates):
                    return True
        return False

    def _validate_overrides(self):
        doc_lines = self._doc_lines()
        for key, override in self.overrides.items():
            if "::" not in key or not isinstance(override, dict):
                raise SystemExit(f"paper-docs: invalid override {key}")
            relative, full = key.split("::", 1)
            slug, label = override.get("slug"), override.get("label")
            if (slug, label) not in self._items:
                raise SystemExit(f"paper-docs: invalid override item {key}")
            label_pattern = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(label) + r"(?![A-Za-z0-9_-])")
            backed = any(
                (slug in line or f"| {slug} |" in line)
                and any(
                    label_pattern.search(segment)
                    and self._doc_mentions_name(segment, full)
                    for segment in line.split(";")
                )
                for line in doc_lines
            )
            if not backed:
                raise SystemExit(f"paper-docs: override not recorded in README/status: {key}")
        for key, override in self.overrides.items():
            if "note" in override and not isinstance(override["note"], str):
                raise SystemExit(f"paper-docs: invalid override note {key}")

    @staticmethod
    def _doc_comment(lines, declaration_line):
        index = declaration_line - 2
        while index >= 0 and (not lines[index].strip() or lines[index].lstrip().startswith("@[")):
            index -= 1
        if index < 0 or not lines[index].rstrip().endswith("-/"):
            return ""
        end = index
        while index >= 0:
            stripped = lines[index].lstrip()
            if stripped.startswith("/--"):
                return "\n".join(lines[index:end + 1])
            if stripped.startswith("/-"):
                return ""
            index -= 1
        return ""

    @staticmethod
    def _clean_comment(comment):
        body = re.sub(r"^\s*/--", "", comment, count=1)
        body = re.sub(r"-/\s*$", "", body)
        return re.sub(r"\s+", " ", body).strip()

    def scan(self, sources, entry_owners=None):
        self._sources = sources
        self.entry_owners = entry_owners or getattr(self, "entry_owners", {})
        seen_overrides = set()
        for relative, source in sources.items():
            source["paper_labels"] = {}
            source["paper_overrides"] = {}
            source["declaration_notes"] = {}
            for full, (line, _anchor) in source["declarations"].items():
                key = relative + "::" + full
                if key in self.overrides:
                    seen_overrides.add(key)
                    source["paper_overrides"][full] = self.overrides[key]
                comment = self._doc_comment(source["lines"], line)
                if not comment:
                    continue
                note = self._clean_comment(comment)
                if note:
                    source["declaration_notes"][full] = note
                body = re.sub(r"^\s*/--", "", comment, count=1)
                body = re.sub(r"-/\s*$", "", body)
                clean = re.sub(r"\s+", " ", body).strip()
                stripped = re.sub(r"^[*_`\s]+", "", clean)
                labels = LABEL_RE.findall(body)
                if len(labels) == 1 and KIND_START_RE.match(stripped):
                    source["paper_labels"][full] = labels
        missing = sorted(set(self.overrides) - seen_overrides)
        if missing:
            raise SystemExit("paper-docs: overrides name missing declarations: " + ", ".join(missing))

    def attach_sources(self, sources, entry_owners=None):
        self.scan(sources, entry_owners)

    def validate_used(self, used_files):
        unused = sorted(key for key in self.overrides
                        if key.split("::", 1)[0] not in used_files)
        if unused:
            raise SystemExit("paper-docs: overrides name unused modules: " + ", ".join(unused))

    def items_for(self, relative, full):
        source = self._sources.get(relative)
        if source is None:
            return []
        override = self.overrides.get(relative + "::" + full)
        if override is not None:
            return [self._items[(override["slug"], override["label"])]]
        records = []
        for label in source.get("paper_labels", {}).get(full, []):
            candidates = self.by_label.get(label, [])
            if len(candidates) == 1:
                records.append(candidates[0])
                continue
            owners = self.entry_owners.get(relative, set())
            if owners:
                matches = [item for item in candidates if item["slug"] in owners]
                if len(matches) == 1:
                    records.append(matches[0])
        unique = {(item["slug"], item["label"]): item for item in records}
        return [unique[key] for key in sorted(unique)]

    def note_for(self, relative, full, items):
        override = self.overrides.get(relative + "::" + full, {})
        if override.get("note"):
            return override["note"]
        note = self._sources[relative].get("declaration_notes", {}).get(full)
        if note:
            return note
        if items:
            item = items[0]
            return f"This declaration formalizes {item['kind']} {item['number']} in {item['slug']}."
        line, _anchor = self._sources[relative]["declarations"][full]
        kind = self._sources[relative]["declaration_kinds"].get(full, "declaration")
        name = full.rsplit(".", 1)[-1]
        if full in self._sources[relative]["anonymous_declarations"]:
            if kind == "instance":
                return f"Typeclass instance at line {line}. It supplies the displayed construction to Lean's typeclass system."
            return f"Example at line {line}. It checks the displayed statement in the proof library."
        if kind in {"theorem", "lemma"}:
            return f"{kind.capitalize()} {name}. The displayed Lean declaration gives its exact statement and proof."
        if kind in {"def", "abbrev"}:
            return f"Definition {name}. It introduces a notion used by the formal proof library."
        if kind == "instance":
            return f"Typeclass instance {name}. It supplies this construction to Lean's typeclass system."
        if kind == "example":
            return f"Example {name}. It checks the displayed statement in the proof library."
        if kind in {"structure", "inductive", "class"}:
            return f"Data definition {name}. It packages the data used by the formal proofs."
        return f"Declaration {name}. Its exact statement is shown in the source lines below."

    def pdf_href(self, relative, item):
        page_path = "code/source/" + relative + ".html"
        base = posixpath.relpath("pdf/" + item["pdf"], posixpath.dirname(page_path))
        return f"{base}#page={item['page']}"

    def coverage(self, sources):
        total = mapped = 0
        for relative in sorted(sources):
            for full in sources[relative]["declarations"]:
                total += 1
                if self.items_for(relative, full):
                    mapped += 1
        return {"declarations": total, "paper_items": mapped, "supporting": total - mapped}

#!/usr/bin/env python3
"""Build or verify the numbered paper-item and physical-PDF-page index."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

KIND = {
    "theorem": "Theorem",
    "lemma": "Lemma",
    "proposition": "Proposition",
    "corollary": "Corollary",
    "conjecture": "Conjecture",
    "definition": "Definition",
    "example": "Example",
    "remark": "Remark",
}
ENV_PATTERN = re.compile(r"\\begin\{(" + "|".join(KIND) + r")\}")
LABEL_PATTERN = re.compile(r"\\label\{([^{}]+)\}")
NEWLABEL_PATTERN = re.compile(r"\\newlabel\{([^}]+)\}\{\{([^{}]+)\}\{(\d+)\}")
CONTROL_PATTERN = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f]")


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def paper_inventory(repo):
    """Return (slug, tex_path, pdf_path) for every paper, sorted by slug."""
    tex_dir = repo / "paper"
    pdf_dir = repo / "pdf"
    sources = {tex.stem: tex for tex in sorted(tex_dir.glob("*.tex"))}
    records = []
    matched_pdfs = set()
    for slug, tex in sorted(sources.items()):
        matches = sorted(pdf_dir.glob(f"{slug}-v*.pdf"))
        if len(matches) != 1:
            raise SystemExit(
                f"paper-items: expected one current PDF for {slug} in {pdf_dir}, found {len(matches)}"
            )
        pdf = matches[0]
        if pdf.name in matched_pdfs:
            raise SystemExit(f"paper-items: duplicate PDF for {slug}: {pdf.name}")
        matched_pdfs.add(pdf.name)
        records.append((slug, tex, pdf))
    all_pdfs = {pdf.name for pdf in pdf_dir.glob("*.pdf")}
    extra = sorted(all_pdfs - matched_pdfs)
    if extra:
        raise SystemExit("paper-items: PDFs without a matching source: " + ", ".join(extra))
    if not records:
        raise SystemExit(f"paper-items: no paper sources found under {tex_dir}")
    return records


def strip_comments(text):
    cleaned = []
    for line in text.split("\n"):
        cut = len(line)
        backslashes = 0
        for index, char in enumerate(line):
            if char == "%" and backslashes % 2 == 0:
                cut = index
                break
            backslashes = backslashes + 1 if char == "\\" else 0
        cleaned.append(line[:cut])
    return "\n".join(cleaned)


def _after_optional_argument(text, pos):
    length = len(text)
    while pos < length and text[pos] in " \t\r\n":
        pos += 1
    if pos >= length or text[pos] != "[":
        return pos
    depth = 0
    while pos < length:
        char = text[pos]
        if char == "\\":
            pos += 2
            continue
        if char == "[":
            depth += 1
        elif char == "]":
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    return pos


def parse_environments(text):
    """Return (label, kind, line) for each numbered environment; label is None when absent."""
    cleaned = strip_comments(text)
    records = []
    for match in ENV_PATTERN.finditer(cleaned):
        kind = KIND[match.group(1)]
        pos = _after_optional_argument(cleaned, match.end())
        while pos < len(cleaned) and cleaned[pos] in " \t\r\n":
            pos += 1
        label_match = LABEL_PATTERN.match(cleaned, pos)
        label = label_match.group(1) if label_match else None
        line = cleaned[: match.start()].count("\n") + 1
        records.append((label, kind, line))
    return records


def parse_aux(text):
    labels = {}
    for match in NEWLABEL_PATTERN.finditer(text):
        labels[match.group(1)] = (match.group(2), int(match.group(3)))
    return labels


def pdf_pages(pdf_path):
    result = subprocess.run(
        ["pdftotext", "-layout", str(pdf_path), "-"],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    pages = result.stdout.split("\f")
    if pages and pages[-1] == "":
        pages.pop()
    return pages


def _balanced_tail(rest):
    rest = rest.lstrip()
    if rest.startswith("."):
        return True
    if not rest.startswith("("):
        return False
    depth = 0
    for index, char in enumerate(rest):
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return rest[index + 1:index + 2] == "."
    return False


def heading_present(page_text, kind, number):
    """Check the layout text of one page for the numbered heading."""
    lines = CONTROL_PATTERN.sub(" ", page_text).split("\n")
    start_re = re.compile(
        r"^\s*" + re.escape(kind) + r"\s+" + re.escape(number) + r"(?=$|[.\s(])"
    )
    merged_re = re.compile(
        r"^\s*" + re.escape(kind) + r"[^\w\s]{0,2}[A-Za-z]?\s*"
        + re.escape(number) + r"(?=$|[.\s(])"
    )
    number_line_re = re.compile(r"^\s*" + re.escape(number) + r"(?=$|[.\s])")
    kind_line_re = re.compile(r"^\s*" + re.escape(kind) + r"\b")
    for index, line in enumerate(lines):
        match = start_re.search(line)
        if match:
            rest = line[match.end():].lstrip()
            if _balanced_tail(rest) or rest.startswith("("):
                return True
        match = merged_re.search(line)
        if match:
            rest = line[match.end():].lstrip()
            if rest.startswith(".") or rest.startswith("("):
                return True
        if kind_line_re.match(line):
            for delta in (-2, -1, 1, 2):
                neighbour = index + delta
                if not 0 <= neighbour < len(lines):
                    continue
                number_match = number_line_re.match(lines[neighbour])
                if not number_match:
                    continue
                rest = lines[neighbour][number_match.end():].lstrip()
                if rest.startswith(".") or rest.startswith("("):
                    return True
    return False


def _physical_page(pages, kind, number, logical_page):
    # The LaTeX page counter can lag the shipped page by one when a heading
    # paragraph breaks to the next page after the label is read.
    for candidate in (logical_page, logical_page + 1):
        if 1 <= candidate <= len(pages) and heading_present(
                pages[candidate - 1], kind, number):
            return candidate
    return None


def find_aux_file(aux_root, slug):
    candidates = [
        aux_root / slug / f"{slug}.aux",
        aux_root / slug / "build" / f"{slug}.aux",
        aux_root / f"{slug}.aux",
    ]
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    raise SystemExit(
        f"paper-items: missing LaTeX auxiliary file for {slug} under {aux_root}"
    )


def compile_aux(repo, work_root):
    sources = paper_inventory(repo)
    env = os.environ.copy()
    env["TEXINPUTS"] = str(repo / "cls") + ":" + env.get("TEXINPUTS", "")

    def compile_one(entry):
        slug, tex_path, _pdf_path = entry
        out_dir = work_root / slug
        out_dir.mkdir(parents=True, exist_ok=True)
        previous = None
        for _ in range(4):
            result = subprocess.run(
                [
                    "pdflatex",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "-output-directory=" + str(out_dir),
                    "-jobname=" + slug,
                    str(tex_path),
                ],
                cwd=repo,
                env=env,
                capture_output=True,
                text=True,
            )
            if result.returncode != 0:
                tail = (result.stdout or result.stderr)[-1200:]
                raise RuntimeError(f"pdflatex failed for {slug}:\n{tail}")
            aux_path = out_dir / f"{slug}.aux"
            if not aux_path.is_file():
                raise RuntimeError(f"pdflatex wrote no auxiliary file for {slug}")
            current = parse_aux(aux_path.read_text(encoding="utf-8"))
            if previous == current and previous is not None:
                return
            previous = current
        raise RuntimeError(f"auxiliary file did not stabilize for {slug}")

    workers = min(8, os.cpu_count() or 1)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(compile_one, entry) for entry in sources]
        for future in futures:
            try:
                future.result()
            except RuntimeError as error:
                raise SystemExit(f"paper-items: {error}") from error


def build_records(repo, aux_root):
    records = []
    skipped = []
    for slug, tex_path, pdf_path in paper_inventory(repo):
        tex = tex_path.read_text(encoding="utf-8")
        aux_path = find_aux_file(aux_root, slug)
        aux = parse_aux(aux_path.read_text(encoding="utf-8"))
        pages = pdf_pages(pdf_path)
        items = []
        seen_labels = set()
        for label, kind, line in parse_environments(tex):
            if label is None:
                skipped.append((slug, kind, line))
                continue
            if label in seen_labels:
                raise SystemExit(f"paper-items: duplicate label {slug}:{label}")
            seen_labels.add(label)
            if label not in aux:
                raise SystemExit(
                    f"paper-items: {slug}:{label} missing from {aux_path}"
                )
            number, logical_page = aux[label]
            page = _physical_page(pages, kind, number, logical_page)
            if page is None:
                raise SystemExit(
                    f"paper-items: {slug}:{label} heading {kind} {number} "
                    f"not found on PDF pages {logical_page} or {logical_page + 1}"
                )
            items.append({
                "label": label,
                "kind": kind,
                "number": number,
                "page": page,
            })
        records.append({
            "slug": slug,
            "pdf": pdf_path.name,
            "pdf_sha256": sha256(pdf_path),
            "tex_sha256": sha256(tex_path),
            "items": items,
        })
    return records, skipped


def dump_index(records):
    return json.dumps({"papers": records}, ensure_ascii=False, indent=2) + "\n"


def _require(condition, message):
    if not condition:
        raise SystemExit(f"paper-items: {message}")


def verify_index(repo, index_path):
    _require(index_path.is_file(), f"missing index {index_path}")
    try:
        data = json.loads(index_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as error:
        raise SystemExit(f"paper-items: invalid JSON in {index_path}: {error}") from error
    records = data.get("papers") if isinstance(data, dict) else None
    _require(isinstance(records, list), f"index must hold a papers list: {index_path}")

    inventory = {slug: (tex, pdf) for slug, tex, pdf in paper_inventory(repo)}
    slugs = []
    seen_labels = set()
    total = 0
    skipped = 0
    for paper in records:
        _require(isinstance(paper, dict), "paper record must be an object")
        for key in ("slug", "pdf", "pdf_sha256", "tex_sha256", "items"):
            _require(key in paper, f"paper record missing {key}")
        slug = paper["slug"]
        _require(isinstance(slug, str) and slug, "paper slug must be nonempty text")
        _require(slug not in slugs, f"duplicate paper slug {slug}")
        _require(slug in inventory, f"unknown paper slug {slug}")
        slugs.append(slug)
        tex_path, pdf_path = inventory[slug]
        _require(paper["pdf"] == pdf_path.name,
                 f"{slug}: PDF name mismatch {paper['pdf']} != {pdf_path.name}")
        _require(paper["tex_sha256"] == sha256(tex_path),
                 f"stale source hash for {slug}; rebuild tools/paper-items.json")
        _require(paper["pdf_sha256"] == sha256(pdf_path),
                 f"stale PDF hash for {slug}; rebuild tools/paper-items.json")
        items = paper["items"]
        _require(isinstance(items, list), f"{slug}: items must be a list")

        env_kinds = {}
        for label, kind, _line in parse_environments(tex_path.read_text(encoding="utf-8")):
            if label is None:
                skipped += 1
                continue
            _require(label not in env_kinds, f"{slug}: duplicate source label {label}")
            env_kinds[label] = kind
        pages = pdf_pages(pdf_path)
        seen_in_paper = set()
        previous_page = 0
        for item in items:
            _require(isinstance(item, dict), f"{slug}: item must be an object")
            for key in ("label", "kind", "number", "page"):
                _require(key in item, f"{slug}: item missing {key}")
            label = item["label"]
            kind = item["kind"]
            number = item["number"]
            page = item["page"]
            _require(isinstance(label, str) and label, f"{slug}: invalid item label")
            _require(kind in KIND.values(), f"{slug}:{label}: invalid kind {kind}")
            _require(isinstance(number, str) and number, f"{slug}:{label}: invalid number")
            _require(isinstance(page, int) and not isinstance(page, bool) and page >= 1,
                     f"{slug}:{label}: invalid page {page}")
            _require(label in env_kinds, f"{slug}: unknown label {label}")
            _require(env_kinds[label] == kind,
                     f"{slug}:{label}: kind {kind} does not match source {env_kinds[label]}")
            _require(label not in seen_in_paper, f"{slug}: duplicate item label {label}")
            seen_in_paper.add(label)
            key = (slug, label)
            _require(key not in seen_labels, f"duplicate (slug,label) {slug}:{label}")
            seen_labels.add(key)
            _require(page <= len(pages), f"{slug}:{label}: page {page} beyond PDF")
            _require(page >= previous_page,
                     f"{slug}:{label}: page {page} decreases from {previous_page}")
            previous_page = page
            _require(heading_present(pages[page - 1], kind, number),
                     f"{slug}:{label}: {kind} {number} heading missing on PDF page {page}")
            total += 1
        missing = sorted(set(env_kinds) - seen_in_paper)
        _require(not missing,
                 f"{slug}: indexed items miss source labels: {', '.join(missing[:8])}")

    expected = sorted(inventory)
    _require(sorted(slugs) == expected,
             f"index papers {len(slugs)} do not match inventory {len(expected)}")
    return total, skipped


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rebuild",
        action="store_true",
        help="compile fresh LaTeX auxiliary files and rebuild the index",
    )
    parser.add_argument(
        "--aux-root",
        type=Path,
        help="directory holding <slug>/<paper>.aux or <slug>/build/<paper>.aux",
    )
    parser.add_argument(
        "--output",
        type=Path,
        help="index path to write in build mode (default: tools/paper-items.json)",
    )
    args = parser.parse_args()
    repo = Path(__file__).resolve().parent.parent
    index_path = (args.output or (repo / "tools" / "paper-items.json")).resolve()

    if args.rebuild or args.aux_root:
        if args.rebuild and args.aux_root:
            parser.error("use either --rebuild or --aux-root")
        if args.rebuild:
            with tempfile.TemporaryDirectory(prefix="wilf-paper-items-") as temp:
                aux_root = Path(temp)
                compile_aux(repo, aux_root)
                records, skipped = build_records(repo, aux_root)
        else:
            records, skipped = build_records(repo, args.aux_root)
        index_path.write_text(dump_index(records), encoding="utf-8")
        count = sum(len(paper["items"]) for paper in records)
        print(f"Wrote {count} numbered paper items to {index_path}")
        if skipped:
            print(f"Skipped {len(skipped)} numbered theorem-like environments without \\label")
        checked, _ = verify_index(repo, index_path)
        print(f"Verified {checked} numbered paper items across {len(records)} papers")
        return

    count, skipped = verify_index(repo, index_path)
    print(f"Verified {count} numbered paper items across {len(paper_inventory(repo))} papers "
          "against their source labels and physical PDF pages")
    if skipped:
        print(f"Skipped {skipped} numbered theorem-like environments without \\label")


if __name__ == "__main__":
    main()

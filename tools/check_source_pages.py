#!/usr/bin/env python3
"""Check checked-in Lean source pages against the current repository sources."""
import sys
from html.parser import HTMLParser
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_metadata import EXPECTED_MODULE_COUNT, published_lean_files


class SourceTextParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.lines = []
        self.current = None

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if tag == "span" and "line-text" in values.get("class", "").split():
            self.current = []

    def handle_endtag(self, tag):
        if tag == "span" and self.current is not None:
            self.lines.append("".join(self.current))
            self.current = None

    def handle_data(self, data):
        if self.current is not None:
            self.current.append(data)


def main():
    repo = Path(__file__).resolve().parent.parent
    source_root = repo / "docs" / "code" / "source"
    pages = sorted(source_root.glob("**/*.html"))
    expected = {source_root / (relative + ".html")
                for relative in published_lean_files(repo)}
    actual = set(pages)
    if len(pages) != EXPECTED_MODULE_COUNT:
        raise SystemExit(
            f"source-pages: expected {EXPECTED_MODULE_COUNT} pages, found {len(pages)}; "
            "run tools/lean_code.py"
        )
    missing = sorted(path.relative_to(source_root).as_posix() for path in expected - actual)
    stale = sorted(path.relative_to(source_root).as_posix() for path in actual - expected)
    if missing or stale:
        details = []
        if missing:
            details.append("missing pages: " + ", ".join(missing[:8]))
        if stale:
            details.append("stale pages: " + ", ".join(stale[:8]))
        raise SystemExit("source-pages: " + "; ".join(details) + "; run tools/lean_code.py")
    for page in pages:
        relative = page.relative_to(source_root).as_posix()[:-len(".html")]
        source = repo / relative
        if not source.is_file():
            raise SystemExit(f"source-pages: stale page has no Lean source: {relative}")
        parser = SourceTextParser()
        parser.feed(page.read_text(encoding="utf-8"))
        if parser.lines != source.read_text(encoding="utf-8").splitlines():
            raise SystemExit(
                f"source-pages: checked-in page is stale: {relative}; run tools/lean_code.py"
            )
    print(f"source-pages: {len(pages)} checked-in pages match their Lean sources")


if __name__ == "__main__":
    main()

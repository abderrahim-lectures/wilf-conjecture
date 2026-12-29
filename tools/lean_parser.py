"""Scan published Lean sources, declarations, imports and anchors."""
import re
from collections import defaultdict
from pathlib import Path

from lean_html import anchor_for
from lean_metadata import (DECL_RE, EXCLUDED_DIRS, EXTERNAL_IMPORTS, IMPORT_RE,
                           SOURCE_ROOTS, published_lean_files)

NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$")
SECTION_RE = re.compile(
    r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.]+))?\s*(?:--.*)?$"
)
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\s*(?:--.*)?$")


class LeanSourceIndex:
    def __init__(self, repo):
        self.repo = Path(repo)
        self.sources = {}
        self.module_map = {}
        self.basenames = defaultdict(list)
        self._scan_sources()
        self._check_graph()

    @staticmethod
    def _code_lines(text):
        """Return source lines with comments blanked, preserving line numbers."""
        result = []
        depth = 0
        in_string = False
        for raw in text.splitlines():
            line = []
            index = 0
            escaped = False
            while index < len(raw):
                if depth:
                    if raw.startswith("-/", index):
                        depth -= 1
                        index += 2
                    else:
                        index += 1
                    continue
                char = raw[index]
                if char == '"' and not escaped:
                    in_string = not in_string
                    line.append(char)
                    index += 1
                    continue
                if not in_string and raw.startswith("--", index):
                    break
                if not in_string and raw.startswith("/-", index):
                    depth += 1
                    index += 2
                    continue
                line.append(char)
                escaped = in_string and char == "\\" and not escaped
                if char != "\\":
                    escaped = False
                index += 1
            result.append("".join(line))
        return result

    def _scan_sources(self):
        files = published_lean_files(self.repo)
        for relative in files:
            path = self.repo / relative
            text = path.read_text(encoding="utf-8")
            self.sources[relative] = {
                "path": path,
                "text": text,
                "lines": text.splitlines(),
                "imports": [],
                "import_names": [],
                "external_imports": [],
                "unresolved_imports": [],
                "declarations": {},
                "declaration_kinds": {},
                "anonymous_declarations": set(),
                "anchors": {},
                "by_basename": defaultdict(list),
            }
            self.basenames[path.name].append(relative)
            if relative.startswith("lean/"):
                module = relative[len("lean/"):-len(".lean")].replace("/", ".")
                self.module_map[module] = relative
        for relative, source in self.sources.items():
            self._scan_declarations(relative, source)

    def _scan_declarations(self, relative, source):
        namespace = []
        frames = []
        code_lines = self._code_lines(source["text"])
        source["code_lines"] = code_lines
        for number, line in enumerate(code_lines, 1):
            match = NAMESPACE_RE.match(line)
            if match:
                parts = match.group(1).split(".")
                namespace.extend(parts)
                frames.append(("namespace", len(parts)))
                continue
            match = SECTION_RE.match(line)
            if match:
                frames.append(("section", 0))
                continue
            match = END_RE.match(line)
            if match and frames:
                kind, count = frames.pop()
                if kind == "namespace":
                    del namespace[-count:]
                continue
            match = DECL_RE.match(line)
            if not match:
                continue
            kind = match.group("kind")
            name = match.group("name")
            anonymous = name is None
            if anonymous:
                if kind not in {"instance", "example"}:
                    continue
                name = f"anonymous_{kind}_{number}"
            name = name.rstrip(".")
            full = ".".join(namespace + [name]) if namespace else name
            if full in source["declarations"]:
                raise SystemExit(f"lean-parser: duplicate declaration {relative}:{full}")
            anchor = anchor_for(full)
            if anchor in source["anchors"]:
                raise SystemExit(f"lean-parser: anchor collision {relative}:{full}")
            source["anchors"][anchor] = full
            source["declarations"][full] = (number, anchor)
            source["declaration_kinds"][full] = kind
            if anonymous:
                source["anonymous_declarations"].add(full)
            source["by_basename"][name].append(full)
        for line in code_lines:
            match = IMPORT_RE.match(line)
            if match:
                name = match.group(1)
                source["import_names"].append(name)
                resolved, external = self._resolve_import(relative, name)
                if resolved:
                    if resolved not in source["imports"]:
                        source["imports"].append(resolved)
                elif external:
                    source["external_imports"].append(name)
                else:
                    source["unresolved_imports"].append(name)

    def _resolve_import(self, importer, name):
        if name in self.module_map:
            return self.module_map[name], False
        if name.startswith(EXTERNAL_IMPORTS):
            # TauCetiTransport and similar local modules may share a prefix;
            # resolve those through the suffix lookup below first.
            if not name.startswith(("TauCetiTransport", "TauCetiQuotients", "TauCetiDepth5")):
                return None, True
        parent = Path(importer).parent
        for candidate in (parent / (name.replace(".", "/") + ".lean"),
                          parent / (name + ".lean")):
            relative = candidate.as_posix()
            if relative in self.sources:
                return relative, False
        suffix = "." + name
        matches = [path for module, path in self.module_map.items()
                   if module == name or module.endswith(suffix)]
        if len(matches) == 1:
            return matches[0], False
        base = Path(name.replace(".", "/") + ".lean").name
        matches = self.basenames.get(base, [])
        if len(matches) == 1:
            return matches[0], False
        return None, False

    def _check_graph(self):
        state = {}

        def visit(relative, trail):
            if state.get(relative) == 1:
                start = trail.index(relative)
                raise SystemExit("lean-parser: import cycle: " + " -> ".join(trail[start:] + [relative]))
            if state.get(relative) == 2:
                return
            state[relative] = 1
            for dependency in self.sources[relative]["imports"]:
                visit(dependency, trail + [relative])
            state[relative] = 2

        for relative in self.sources:
            visit(relative, [])

    def closure(self, entries):
        seen = set()

        def visit(relative):
            if relative in seen:
                return
            if relative not in self.sources:
                raise SystemExit(f"lean-parser: missing source module {relative}")
            seen.add(relative)
            for dependency in self.sources[relative]["imports"]:
                visit(dependency)

        for entry in entries:
            visit(entry)
        return seen

    def resolve_declaration(self, relative, name, prefix=""):
        if relative not in self.sources:
            raise SystemExit(f"lean-parser: missing source {relative}")
        source = self.sources[relative]
        declarations = source["declarations"]
        if name in declarations:
            full = name
        elif prefix and prefix + "." + name in declarations:
            full = prefix + "." + name
        else:
            matches = [candidate for candidate in declarations
                       if candidate.endswith("." + name)]
            if len(matches) == 1:
                full = matches[0]
            else:
                basename = name.rsplit(".", 1)[-1]
                matches = [candidate for candidate in declarations
                           if candidate.rsplit(".", 1)[-1] == basename]
                if len(matches) != 1:
                    raise SystemExit(
                        f"lean-parser: unresolved or ambiguous declaration {relative}:{name} "
                        f"({len(matches)} matches)"
                    )
                full = matches[0]
        number, anchor = declarations[full]
        return full, number, anchor

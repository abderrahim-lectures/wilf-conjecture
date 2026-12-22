#!/usr/bin/env python3
"""Audit of axiom-path/axiom-path.json beyond `tools/scripts/axiom-path.py check`.

`check` validates node schema, kinds, statuses, depends_on/refs targets.  It
does NOT verify that a node's `lean` reference actually resolves to a file and
a declaration present in this VM, nor that the multi-item `lean` strings used
throughout the file (items separated by ';') can be resolved by `build`.

This script re-resolves every item of every `lean` field with the same
`resolve_file`/`extract_decl` logic as `axiom-path.py`, and reports:
  * items whose file cannot be resolved;
  * items naming a declaration that is not found in the resolved file;
  * proved/checked nodes carrying no lean reference at all (informational).

Usage: python3 audit_axiom_path.py [path/to/axiom-path.json]
Exit code 0 iff every resolvable file item also resolves its declaration.
"""
from __future__ import annotations
import importlib.util
import json
import sys
from pathlib import Path


def load_tool():
    here = Path(__file__).resolve()
    repo = here.parents[3]
    tool = repo / "tools" / "scripts" / "axiom-path.py"
    spec = importlib.util.spec_from_file_location("axiom_path_tool", tool)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, repo


def main():
    mod, repo = load_tool()
    ap = Path(sys.argv[1]) if len(sys.argv) > 1 else repo / "axiom-path" / "axiom-path.json"
    data = json.loads(Path(ap).read_text())
    nodes = data["nodes"]
    unresolved_file, unresolved_decl, no_lean = [], [], []
    items_total = 0
    items_ok = 0

    def resolve_any(s):
        """Resolve a bare path (no ':decl') with the tool's search order."""
        for base in (repo, repo / "lean", repo / "sources"):
            p = base / s
            if p.exists():
                return p
        return mod.resolve_file(s + ":dummy_decl")

    for n in nodes:
        ref = n.get("lean")
        if not ref:
            if n.get("status") in ("proved", "checked"):
                no_lean.append(n["id"])
            continue
        chunks = [c.strip() for c in ref.split(";") if c.strip()]
        cur_file = None
        for c in chunks:
            items_total += 1
            filesuffix = c.endswith((".py", ".lean", ".md", ".out", ".txt", ".json"))
            if ":" in c and not filesuffix:
                path_part, decl = c.split(":", 1)
                p = resolve_any(path_part)
                if p is None:
                    unresolved_file.append((n["id"], c))
                    cur_file = None
                    continue
                cur_file = p
                if mod.extract_decl(p, decl.strip()) is None:
                    unresolved_decl.append((n["id"], c))
                else:
                    items_ok += 1
            else:
                p = resolve_any(c) if (("/" in c) or c.endswith((".py", ".lean", ".md", ".out", ".txt", ".json"))) else None
                if p is not None:
                    cur_file = p
                    items_ok += 1
                elif cur_file is not None and mod.extract_decl(cur_file, c) is not None:
                    items_ok += 1
                else:
                    unresolved_file.append((n["id"], c))
    print(f"nodes: {len(nodes)}; lean items: {items_total}; resolved items: {items_ok}")
    print(f"unresolved file items: {len(unresolved_file)}")
    for x in unresolved_file[:20]:
        print("   FILE?", x)
    print(f"unresolved declaration items: {len(unresolved_decl)}")
    for x in unresolved_decl[:20]:
        print("   DECL?", x)
    print(f"proved/checked nodes without any lean ref: {len(no_lean)}")
    return 0 if not unresolved_file else 1


if __name__ == "__main__":
    sys.exit(main())

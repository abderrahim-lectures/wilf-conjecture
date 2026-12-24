#!/usr/bin/env python3
"""AST audit: no floats/complex/true division/banned numeric libraries in this package."""
import ast, sys, os
from pathlib import Path
BANNED = {"math","cmath","decimal","statistics","numpy","scipy","pandas","torch","jax","sympy","fractions"}
# fractions is exact, but we do not even need it; allow only int arithmetic.
class Audit(ast.NodeVisitor):
    def __init__(self):
        self.bad=[]
    def visit_Constant(self,node):
        if isinstance(node.value,(float,complex)):
            self.bad.append(("float_or_complex_literal",node.lineno))
        self.generic_visit(node)
    def visit_BinOp(self,node):
        if isinstance(node.op,ast.Div):
            self.bad.append(("true_division",node.lineno))
        if isinstance(node.op,ast.FloorDiv):
            pass
        self.generic_visit(node)
    def visit_AugAssign(self,node):
        if isinstance(node.op,ast.Div):
            self.bad.append(("aug_true_division",node.lineno))
        self.generic_visit(node)
    def visit_Call(self,node):
        if isinstance(node.func,ast.Name) and node.func.id in ("float","complex"):
            self.bad.append(("cast_to_float_complex",node.lineno))
        self.generic_visit(node)
    def visit_Import(self,node):
        for a in node.names:
            root=a.name.split('.')[0]
            if root in BANNED:
                self.bad.append(("banned_import_"+root,node.lineno))
        self.generic_visit(node)
    def visit_ImportFrom(self,node):
        root=(node.module or '').split('.')[0]
        if root in BANNED:
            self.bad.append(("banned_import_"+root,node.lineno))
        self.generic_visit(node)
def main():
    base=Path(__file__).resolve().parent
    files=sorted(list(base.glob("*.py"))+list(base.joinpath("src").glob("*.py")))
    total_nodes=0; violations=[]
    for p in files:
        tree=ast.parse(p.read_text())
        total_nodes+=sum(1 for _ in ast.walk(tree))
        a=Audit(); a.visit(tree)
        for kind,lineno in a.bad:
            violations.append((p.name,kind,lineno))
    if violations:
        print("EXACT_ONLY_AUDIT_FAIL", violations)
        sys.exit(1)
    print("EXACT_ONLY_AUDIT_OK files_audited=%d ast_nodes=%d violations=0" % (len(files),total_nodes))
if __name__=="__main__":
    main()

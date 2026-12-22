#!/usr/bin/env python3
"""Standalone exact verification of the q=9 concentrated strong-form trees."""
import json, os, sys, time
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE)
from gen_q9_conc_trees import build_exact, verify_tree

def count_leaves(tree):
    if 'leaf' in tree: return 1
    return count_leaves(tree['0'])+count_leaves(tree['1'])

def main():
    base=os.path.dirname(HERE)
    data=json.load(open(os.path.join(base,'certs','q9_conc_trees.json')))
    t0=time.time(); minlb=None
    for rec in data['trees']:
        q=rec['q']; n=rec['n']
        model=build_exact(q,n)
        lb=verify_tree(model,rec['tree'])
        assert lb==F(rec['lb'])
        assert lb>F(-1)
        leaves=count_leaves(rec['tree'])
        print(f'q={q} n={n} nodes={rec["nodes"]} leaves={leaves} lb={lb} ok')
        if minlb is None or lb<minlb: minlb=lb
    print('EXACT VERIFICATION PASSED: q=9 concentrated strong gaps >=0; min lb =',minlb,'time',round(time.time()-t0,1))

if __name__=='__main__':
    main()

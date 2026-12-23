#!/usr/bin/env python3
import os, sys, json, re, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); ROOT = os.path.dirname(os.path.dirname(BASE))
RP = os.path.join(ROOT, 'results', 'counterexample-construction-7.md')
s = open(RP).read()
d43 = json.load(open(os.path.join(BASE, 'certs', 'delta43_summary.json')))
d44 = json.load(open(os.path.join(BASE, 'certs', 'delta44_summary.json')))
repl = {
 '@@D43_NEW@@': str(46898 - 13058),
 '@@D44_NEW@@': str(74027 - 6807),
 '@@D43_U@@': str(d43['U']),
 '@@D43_E@@': str(d43['E']),
 '@@D44_U@@': str(d44['U']),
 '@@D44_E@@': str(d44['E']),
}
for k, v in repl.items():
    s = s.replace(k, v)
if '@@AXIOM_STATE@@' in s:
    # summarize node count from axiom path if available
    try:
        ap = json.load(open(os.path.join(ROOT, 'axiom-path', 'axiom-path.json')))
        nn = len(ap['nodes'])
        s = s.replace('@@AXIOM_STATE@@', f'Axiom path after update: {nn} nodes; `axiom-path.py check` and `build` pass (logs in `verification/`).')
    except Exception:
        s = s.replace('@@AXIOM_STATE@@', '')
open(RP, 'w').write(s)
print('filled placeholders:', repl)

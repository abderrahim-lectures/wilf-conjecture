#!/usr/bin/env python3
"""Independent enumerator wrapper: emits all rows for (q,L) in decimal format,
sorted by integer tuple so two independent enumerations can be compared
byte-for-byte after canonical sorting."""
import argparse, hashlib, sys
import indep_enum

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('q', type=int)
    ap.add_argument('L', type=int)
    ap.add_argument('out')
    args=ap.parse_args()
    rows=indep_enum.enum_sigs(args.q, args.L)
    out_lines=[]
    for r in rows:
        if len(r) != 2*args.q+8:
            raise SystemExit(f'bad row length {len(r)}')
        out_lines.append(tuple(int(x) for x in r))
    out_lines.sort()
    with open(args.out,'w') as f:
        for r in out_lines:
            f.write(' '.join(map(str,r))+'\n')
    h=hashlib.sha256(open(args.out,'rb').read()).hexdigest()
    print(f'q={args.q} L={args.L} rows={len(out_lines)} sorted_sha256={h}')

if __name__=='__main__':
    main()

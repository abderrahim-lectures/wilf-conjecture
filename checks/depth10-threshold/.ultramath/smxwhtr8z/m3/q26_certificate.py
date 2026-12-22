#!/usr/bin/env python3
"""Read the exact q=26 failure certificate fp26.txt (produced by sweep3)
and assert the two and only two B3/matching failures at q=26."""
def main():
    lines=[l for l in open('fp26.txt') if l.startswith('FP')]
    assert len(lines)==2, lines
    expected={
      (48,20,12,13,(24,3,3,3,2,2,2,2,2,1,1,1,1,1)),
      (51,21,13,14,(24,3,3,3,3,2,2,2,2,2,1,1,1,1,1)),
    }
    got=set()
    for l in lines:
        t=l.split()
        q=int(t[1]); D=int(t[2]); m=int(t[3]); fl=int(t[4]); Bm=int(t[5])
        parts=tuple(int(x) for x in t[6].split(','))
        assert q==26
        got.add((D,m,fl,Bm,parts))
    assert got==expected, got
    print('q=26 certificate OK: exactly the two failures (D,m)=(48,20) and (51,21)')
if __name__=='__main__': main()

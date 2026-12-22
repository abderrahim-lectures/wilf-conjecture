#!/usr/bin/env python3
"""Explore critical edge type I and type II among small Kunz semigroups."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..', 'smxwagqtv', 'm3'))
import ns

def analyze(m, qmax):
    # enumerate all Kunz vectors with k_i <= qmax
    res = []
    x = [0]*m
    def ok_partial(i):
        for a in range(1, i+1):
            xa = x[a]
            for b in range(a, i+1):
                s = a+b
                if s < m:
                    if s <= i and xa + x[b] < x[s]:
                        return False
                else:
                    r = s - m
                    if 0 < r <= i and xa + x[b] + 1 < x[r]:
                        return False
        return True
    def rec(i):
        if i == m:
            maxw = max(x[r]*m+r for r in range(1,m))
            c = maxw - m + 1
            q = (c + m - 1)//m
            if q <= qmax:
                res.append(tuple(x[1:]))
            return
        for v in range(1, qmax+1):
            x[i] = v
            if ok_partial(i):
                rec(i+1)
        x[i] = 0
    rec(1)
    return res

def main():
    maxm = int(sys.argv[1]) if len(sys.argv)>1 else 8
    qmax = int(sys.argv[2]) if len(sys.argv)>2 else 5
    typeI = []
    typeII = []
    total = 0
    for m in range(2, maxm+1):
        vecs = analyze(m, qmax)
        total += len(vecs)
        cntI = cntII = 0
        for kv in vecs:
            inv = ns.from_kunz(m, kv)
            if inv['q'] < 2:
                continue
            w = inv['w']; c = inv['c']; P = inv['P']
            # Type I: W(R)=0, c in P(R), x=c, S=R\{c}
            if inv['W'] == 0 and c in P:
                # construct S by replacing w[c mod m]=c with c+m
                r = c % m
                wS = list(w)
                assert wS[r] == c
                wS[r] = c + m
                try:
                    invS = ns.invariants(m, wS)
                    if invS['W'] < 0:
                        cntI += 1
                        typeI.append((m, inv, invS))
                except AssertionError as e:
                    print('assert', m, kv, e)
            # top-strip primitives x in P with x >= c and x != m
            for x in P:
                if x >= c and x != m:
                    # S = R \ {x}: replace w[x mod m]=x by x+m
                    r = x % m
                    wS = list(w)
                    assert wS[r] == x, (m, kv, x, wS[r])
                    wS[r] = x + m
                    try:
                        invS = ns.invariants(m, wS)
                    except AssertionError:
                        continue
                    if invS['W'] < 0:
                        # determine delta
                        delta = invS['e'] - inv['e'] + 1
                        if delta == 0:
                            cntII += 1
                            typeII.append((m, x-c, inv, invS))
        print(f'm={m}: vecs={len(vecs)} typeI(W0)={cntI} typeII(W<0)={cntII}', flush=True)
        for (mm, inv, invS) in typeI[-5:]:
            print('  TYPEI', 'm',mm,'q',inv['q'],'rho',inv['rho'],'e',inv['e'],'n',inv['n'],'L',inv['L'],'alpha',inv['alpha'],'p',inv['p'],'Salpha',invS['alpha'],'Sp',invS['p'])
        for (mm, d, inv, invS) in typeII[-5:]:
            print('  TYPEII', 'm',mm,'d',d,'R(q,rho,e,n,L,W,W0,p,alpha)=',(inv['q'],inv['rho'],inv['e'],inv['n'],inv['L'],inv['W'],inv['W0'],inv['p'],inv['alpha']),'S=',(invS['q'],invS['rho'],invS['e'],invS['n'],invS['L'],invS['W'],invS['W0'],invS['p'],invS['alpha']))
    print('TOTAL', total, 'typeI', len(typeI), 'typeII', len(typeII))

if __name__ == '__main__':
    main()

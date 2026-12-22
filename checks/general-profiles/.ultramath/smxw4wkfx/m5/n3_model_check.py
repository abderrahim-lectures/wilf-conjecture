"""1-D extremal model for n=3 concentrated rho=0: W(q,p/t) = sum_{r: r+floor(pr/t)<=q} (r+1)(2q-3(r+floor(pr/t)))."""
from math import comb

def Wmodel(q, p, t):
    tot = 0; r = 0
    while True:
        L = r + (p*r)//t
        if L > q: break
        tot += (r+1)*(2*q - 3*L)
        r += 1
    return tot

def Phi(n,q): return n*n - comb(n+q-2, q-1)

if __name__ == '__main__':
    bad = []; worst = None
    for q in range(4, 81):
        best = None
        for t in range(2, 81):
            for p in range(1, t):
                w = Wmodel(q, p, t)
                if best is None or w < best[0]: best = (w, p, t)
                if w < Phi(3, q): bad.append((q, p, t, w, Phi(3,q)))
        gap = best[0] - Phi(3,q)
        if worst is None or gap < worst[0]: worst = (gap, q, best)
        if q % 10 == 0 or q < 12: print("q=%2d  minW=%5d at %d/%d   Phi_3=%6d  gap=%d" % (q, best[0], best[1], best[2], Phi(3,q), gap))
    print("violations:", len(bad), "worst:", worst)

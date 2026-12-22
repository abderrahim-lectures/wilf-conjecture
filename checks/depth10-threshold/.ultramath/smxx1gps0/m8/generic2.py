from fractions import Fraction as F
from collections import Counter

def generic_val(q, alpha, eps, eta, Lp=2, n=3):
    base = n*(n-1)*(q-1) - n*Lp
    tot = base
    cnt = 0
    vals = {}
    for r in range(2, q+1):
        for i in range(r+1):
            x = r*(2 - alpha + eta) + alpha + i*(eps - eta)
            j = x.numerator // x.denominator
            if j <= q:
                tot += n*(q-j)-q
                cnt += 1
                vals[(r,i)] = j
    return tot, cnt, vals

if __name__=='__main__':
    cases = [(10,88,85,0,7),(11,106,101,1,6),(12,126,119,0,5)]
    for q,m,rho,da,db in cases:
        al=F(rho,m); ep=F(da,m); et=F(db,m)
        tot,cnt,vals = generic_val(q,al,ep,et)
        c=Counter(vals.values())
        print('q',q,'generic',tot,'cnt',cnt,'dist',sorted(c.items()))

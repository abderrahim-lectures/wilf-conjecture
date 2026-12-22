from fractions import Fraction as F

def generic_val(q, alpha, eps, eta, Lp=2, n=3):
    # profile p1=1,p2=2 (levels both 2)
    base = n*(n-1)*(q-1) - n*Lp
    tot = base
    cnt = 0
    for r in range(2, q+1):
        for i in range(r+1):
            x = r*(2 - alpha + eta) + alpha + i*(eps - eta)
            j = x.numerator // x.denominator  # floor
            if j <= q:
                tot += n*(q-j)-q
                cnt += 1
    return tot, cnt

if __name__=='__main__':
    for q,rho,m,da,db in [(10,85,88,0,7),(11,101,106,? ,?)]:
        pass

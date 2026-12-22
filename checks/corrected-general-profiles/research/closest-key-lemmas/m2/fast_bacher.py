from math import comb, gcd, floor
from fractions import Fraction as F

def E0_int(h,a,b,n):
    """Exact integer E0 via formula (11) scaled by b."""
    # s_i = moc(n-1,i)=C(n+i-2,i) for i=0..h
    # compute s_h and s
    sh=comb(n+h-2,h)
    s=comb(n+h-1,h)
    # sum over i: r_{h-i} * moc(n-1,i), r_j=(-j*a)%b
    # compute moc(n-1,i) iteratively
    total=0
    m=1  # i=0: C(n-2,0)=1
    for i in range(0,h):
        j=h-i
        r=(-j*a)%b
        total += r*m
        # m_{i+1}=m_i*(n+i-1)//(i+1)? moc(n-1,i)=C(n-1+i-1,i)=C(n+i-2,i)
        m = m*(n+i-1)//(i+1)
    r_h=(-h*a)%b
    num = -b*(h-1)*sh + n*total - r_h*s
    assert num % b == 0
    return num//b

def Bq_fast(q,n, retarg=False):
    # iterate k from 1 to q; C(n+k-1,k)
    c=n  # k=1 C(n,1)=n
    best=None; bk=None
    for k in range(1,q+1):
        val=(q-k)*(n*n-c)
        if best is None or val<best:
            best=val; bk=k
        # next c_{k+1}=C(n+k,k)=c_k*(n+k)//(k+1)
        if k<q:
            c=c*(n+k)//(k+1)
    return (best,bk) if retarg else best

if __name__=='__main__':
    import sys
    # sanity
    print(E0_int(16,19,16,10), E0_int(73,79,73,5), E0_int(58,61,58,58))

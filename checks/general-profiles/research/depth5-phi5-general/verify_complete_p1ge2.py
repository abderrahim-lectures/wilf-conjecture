import sympy as sp
from fractions import Fraction
from math import comb

n,k,s,t = sp.symbols('n k s t')
a,b,x,y,c,d,e,f,g,h = sp.symbols('a b x y c d e f g h')
rho,z = sp.symbols('rho z')
q = k+s
def C2(X): return X*(X-1)/2
def C3(X): return X*(X-1)*(X-2)/6
def C4(X): return X*(X-1)*(X-2)*(X-3)/24
B2=C2(n); B3=C3(n+1)
K=C4(n)+n*(n-1)*(n+7)/2
Obj=(3*n-5)*a+(2*n-5)*(b+c)+(n-5)*(x+d+f)-5*(y+e+g+h)
T14=(k+2)*c-4*f; T15=(k+3)*f-5*h
T23=(q+1)*(a+b)-3*(c+d); T24=(q+2)*(c+d)-4*(f+g)
T33=(n+1)*(a+b+x)-3*(c+d+e)
T2=B2-a-b-x-y; T3=B3-c-d-e

# LOW identity with arbitrary mu, C4k
mu=sp.symbols('mu'); zeta=5-4*mu
C4k=C4(k+2)+s*C3(k+1)
ML=K-n*s-2*n*t-5*B2-(2*n+5)/(n+1)*B3-zeta*C4k+2
SL=sp.Rational(1,2)*T14+T15+n/(n+1)*(T23+T33)+mu*T24+5*T2+(2*n+5)/(n+1)*T3+zeta*(C4k+z-f-g)
RL=n*(2*n-q+1)/(n+1)*a+n*(n-q)/(n+1)*b-(k*(n+1)+2*mu*(n+1)*(q+2)-4*n**2-8*n+2)/(2*(n+1))*c+(n*(n+4)-mu*(q+2)*(n+1))/(n+1)*d+(n-k-1)*f+(1-zeta)*z
assert sp.simplify((K-n*s-2*n*t+rho+Obj)-(ML+(rho-2-z)+SL+RL))==0
print('LOW identity exact: OK')

# HIGH
A,Bc,muH=sp.symbols('A B muH'); tauH=9-4*muH
Hform=2*K+n-2*n*s-4*n*t+2*Obj+(a+b+x+y+c+d+e+f+g+h)
C4H=C4(q+2)
MH=2*K+n-2*n*s-4*n*t-9*B2-3*(n+3)/(n+1)*B3-tauH*C4H
SH=A*T14+Bc*T15+2*n/(n+1)*(T23+T33)+muH*T24+9*T2+3*(n+3)/(n+1)*T3+tauH*(C4H-f-g)
DeltaH=(2*n*(n+4)-muH*(n+1)*(q+2))/(n+1)
RH=2*n*(2*n-q+1)/(n+1)*a+2*n*(n-q)/(n+1)*b+(2*n-A*(k+2))*c+DeltaH*(c+d)+(2*n+4*A-Bc*(k+3))*f+(5*Bc-9)*h
assert sp.simplify(Hform-(MH+SH+RH))==0
print('HIGH identity exact: OK')

# exact finite ML table
def C(N,r): return comb(N,r) if N>=r>=0 else 0
def ML_exact(n,k,s,t):
    qq=k+s
    Kq=Fraction(C(n,4))+Fraction(n*(n-1)*(n+7),2)
    B2q=C(n,2); B3q=C(n+1,3)
    mu0=Fraction(n*(n+4),(n+1)*(qq+2)); muv=min(Fraction(5,4),mu0); ze=5-4*muv
    C4q=C(k+2,4)+s*C(k+1,3)
    return Kq-n*s-2*n*t-5*B2q-Fraction(2*n+5,n+1)*B3q-ze*C4q+2, ze, mu0
exceptions={(3,2,0,1),(3,2,1,0),(4,2,0,2),(4,2,1,1),(5,2,0,3)}
for n0 in range(3,12):
    for k0 in range(2,n0+1):
        for s0 in range(0,n0-k0+1):
            t0=n0-k0-s0
            if s0+t0==0: continue
            v,ze,mu0=ML_exact(n0,k0,s0,t0)
            if (n0,k0,s0,t0) in exceptions:
                print('EXC', (n0,k0,s0,t0), 'ML',v,'zeta',ze,'mu0',mu0)
            else:
                assert v>=2,(n0,k0,s0,t0,v)
print('finite ML>=2 for n<=11 outside exceptions: OK')

# analytic polynomial checks
nn=sp.symbols('nn')
checks = {
 'clipped k>=3 >=2': nn*(nn**3-2*nn**2-37*nn+134)/24 - 2*0, # we need >=0 of expr T-2n(n-3)-2 = n*(...)/24
 'clipped k=2,s>=1 >=2': nn*(nn-5)*(nn**2+3*nn-22)/24,
 'clipped pureP3 >=2': nn*(nn**3-2*nn**2-37*nn+86)/24,
 't0 min -2': nn*(nn**3-4*nn**2+5*nn-14)/(2*(nn+1)*(nn+2)),
 't1 min -2': nn*(2*nn**3-4*nn**2-5*nn-17)/(6*(nn+1)),
 'LB2 -2': nn*(nn**2-6*nn-1)/6,
}
for name,ex in checks.items():
    # evaluate at n=6 or 12
    start = 12 if 't1' in name or 'LB2' in name else 6
    val=sp.simplify(ex.subs(nn,start))
    print(name,'at n=',start,':',val)
# verify t0 and t1 threshold polynomials positive at start and increasing
for name,ex in [('t0 thresh',2*(nn**3-6*nn**2+17*nn-30)),('t1 thresh',2*nn**3-29*nn**2+68*nn-45)]:
    start=6 if name.startswith('t0') else 12
    print(name,'value',ex.subs(nn,start),'deriv',sp.diff(ex,nn).subs(nn,start))

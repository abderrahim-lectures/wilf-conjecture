import sympy as sp
from fractions import Fraction
from math import comb

# independent symbolic verification of the p1>=2 LOW/HIGH identities
n,k,s,t = sp.symbols('n k s t')
a,b,x,y,c,d,e,f,g,h = sp.symbols('a b x y c d e f g h')
rho,p5 = sp.symbols('rho p5')
q = k+s
def C2(X): return X*(X-1)/2
def C3(X): return X*(X-1)*(X-2)/6
def C4(X): return X*(X-1)*(X-2)*(X-3)/24
B2=C2(n); B3=C3(n+1)
K=C4(n)+n*(n-1)*(n+7)/2
Obj=(3*n-5)*a+(2*n-5)*(b+c)+(n-5)*(x+d+f)-5*(y+e+g+h)
# W0-Phi5 = K - n*s - 2n*t + rho + Obj  (check against standard formula)
# Standard: W0-rho = 5(n-1)+(4n-5)(k-1)+(3n-5)(s+a)+(2n-5)(t+b+c)+(n-5)(x+d+f)-5(y+e+g+h)
std = 5*(n-1)+(4*n-5)*(k-1)+(3*n-5)*(s+a)+(2*n-5)*(t+b+c)+(n-5)*(x+d+f)-5*(y+e+g+h)
Phi = -C4(n)-n*(n-1)**2/2
assert sp.simplify((K - n*s - 2*n*t + rho + Obj - (std + rho - Phi)).subs(t, n-k-s)) == 0, 'Obj formula mismatch'
print('base objective identity OK')

T14=(k+2)*c-4*f
T15=(k+3)*f-5*h
T23=(q+1)*(a+b)-3*(c+d)
T24=(q+2)*(c+d)-4*(f+g)
T33=(n+1)*(a+b+x)-3*(c+d+e)
T2=B2-a-b-x-y
T3=B3-c-d-e

# LOW identity
mu=sp.symbols('mu')
zeta=5-4*mu
C4k=C4(k+2)+s*C3(k+1)
ML=K-n*s-2*n*t-5*B2-(2*n+5)/(n+1)*B3-zeta*C4k+2
SL=sp.Rational(1,2)*T14+T15+n/(n+1)*(T23+T33)+mu*T24+5*T2+(2*n+5)/(n+1)*T3+zeta*(C4k+sp.symbols('z')-f-g)
RL=n*(2*n-q+1)/(n+1)*a+n*(n-q)/(n+1)*b-(k*(n+1)+2*mu*(n+1)*(q+2)-4*n**2-8*n+2)/(2*(n+1))*c+(n*(n+4)-mu*(q+2)*(n+1))/(n+1)*d+(n-k-1)*f+(1-zeta)*sp.symbols('z')
LHS=K-n*s-2*n*t+rho+Obj
zz=sp.symbols('z')
assert sp.simplify(LHS-(ML+(rho-2-zz)+SL+RL))==0
print('LOW identity OK (with z variable)')
# check coefficients in RL at mu=min(5/4,mu0) symbolically: c coeff >= (n-1)/2 when k<=n-1 and mu<=mu0
# c coefficient = [4n^2+8n-2-k(n+1)-2mu(n+1)(q+2)]/(2(n+1))
# at mu0: (4n^2+8n-2-k(n+1)-2n(n+4))/(2(n+1)) = (2n^2-2-k(n+1))/(2(n+1))
cmu0=sp.simplify((2*n**2-2-k*(n+1))/(2*(n+1)))
print('c coeff at mu0 =', sp.factor(cmu0), '; at k=n-1:', sp.factor(cmu0.subs(k,n-1)))

# HIGH identity
A=sp.symbols('A'); Bc=sp.symbols('B'); muH=sp.symbols('muH'); tauH=9-4*muH
Hform=2*K+n-2*n*s-4*n*t+2*Obj+(a+b+x+y+c+d+e+f+g+h)
C4H=C4(q+2)
MH=2*K+n-2*n*s-4*n*t-9*B2-3*(n+3)/(n+1)*B3-tauH*C4H
SH=A*T14+Bc*T15+2*n/(n+1)*(T23+T33)+muH*T24+9*T2+3*(n+3)/(n+1)*T3+tauH*(C4H-f-g)
DeltaH=(2*n*(n+4)-muH*(n+1)*(q+2))/(n+1)
RH=2*n*(2*n-q+1)/(n+1)*a+2*n*(n-q)/(n+1)*b+(2*n-A*(k+2))*c+DeltaH*(c+d)+(2*n+4*A-Bc*(k+3))*f+(5*Bc-9)*h
assert sp.simplify(Hform-(MH+SH+RH))==0
print('HIGH identity OK')

# exact ML checks and finite table
def C(N,r): return comb(N,r) if N>=r>=0 else 0
def ML_exact(n,k,s,t):
    q=k+s
    Kq=Fraction(C(n,4))+Fraction(n*(n-1)*(n+7),2)
    B2q=C(n,2); B3q=C(n+1,3)
    mu0=Fraction(n*(n+4),(n+1)*(q+2)); muv=min(Fraction(5,4),mu0); ze=5-4*muv
    C4q=C(k+2,4)+s*C(k+1,3)
    return Kq-n*s-2*n*t-5*B2q-Fraction(2*n+5,n+1)*B3q-ze*C4q+2, ze
exceptions={(3,2,0,1),(3,2,1,0),(4,2,0,2),(4,2,1,1),(5,2,0,3)}
bad=[]; small_bad=[]
for n in range(3,12):
    for k in range(2,n+1):
        for s in range(0,n-k+1):
            t=n-k-s
            if s+t==0: continue
            v,ze=ML_exact(n,k,s,t)
            if (n,k,s,t) in exceptions:
                print('exception',n,k,s,t,'ML=',v,'zeta=',ze)
            elif v<2:
                bad.append((n,k,s,t,v,ze))
print('non-exception profiles with ML<2 for n<=11:',bad)
# analytic threshold checks
print('t=0 min formula numerator positivity n=6:', 6**4-4*6**3+9*6**2-2*6+8-4*7*8)
# t=1 n>=12 monotonic condition check at n=12 and symbolic diff
expr=3*(n-3)*(n-1)*(n-5)-n*(n+1)**2
print('t=1 threshold expr at n=12:',sp.expand(expr).subs(n,12),'factor',sp.factor(sp.expand(expr)))
# LB(n,2)>=2 for n>=7
print('LB(n,2)-2 at n=7:', (7**3-6*7**2-7+12)/6 - 2)

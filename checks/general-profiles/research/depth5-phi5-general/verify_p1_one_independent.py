import sys, sympy as sp
from math import comb
sys.path.insert(0,'research/graph-combinatorics')
from explore import gen_depth, invariants_from_kunz
n,z,b,u,v,d,e,g,rho,p5=sp.symbols('n z b u v d e g rho p5')
H=sp.Rational(1,24)*n*(n-1)*(n-2)*(n-3)+n*(n-1)*(n+5)/2
G=H-n*z+(2*n-5)*b+(n-5)*(u+d)-5*(v+e+g)+rho
a=n-1-z
B2=n*(n-1)/2; T2=B2-b-u-v
C3=(a+2)*(a+1)*a/6+z*(a+1)*a/2; T3=C3-d-e
Q=(a*(z+1)*z/2+(z+2)*(z+1)*z/6)
M23=(n+1)*b-3*d; M24=(n+2)*d-4*g; M33=(n+1)*(b+u)-3*(d+e)
lam0=sp.Rational(3,2)*(n+3)/(n+1)
R0=sp.Rational(1,24)*n*(n-1)*(n-2)*(n-3)+n*(n-1)*(n-3)/4
rhs0=R0-n*z+lam0*Q+n*b+(n-sp.Rational(1,2))*d+5*T2+lam0*T3+n/(n+1)*M33+sp.Rational(1,2)*(2*rho-e)
assert sp.simplify((G-rhs0).subs(g,0))==0
lam1=(4*n+13)/(3*(n+1))
R1=sp.Rational(1,24)*n*(n-1)*(n-2)*(n-3)+(5*n**3-12*n**2+19*n)/18
rhs1=(R1-n*z+lam1*Q+(n-2)/3*b+sp.Rational(2,3)*p5+sp.Rational(13,3)*T2+lam1*T3+sp.Rational(1,3)*(3*rho-2*(n+b+u+v+d+e+g+p5)-g)+sp.Rational(2,3)*M23+M24+n/(n+1)*M33)
assert sp.simplify(G-rhs1)==0
assert sp.simplify(6*Q-z*(z+1)*(2*(n-1-z)+n+1))==0
print('symbolic OK')
checked=0; bad=0
for m in range(5,9):
    for x in gen_depth(m,5):
        inv=invariants_from_kunz(x,m,5)
        prof=inv['p']
        if prof[4]!=0 or prof[1]!=1: continue
        nn=inv['n']
        if nn<3: continue
        rr=inv['rho']; cc=inv['c']
        P=set(inv['P']); X=set(inv['Xset']); D=set(inv['D'])
        A={q for q in P if q<cc}
        X5dec={xx for xx in X if xx>=cc and xx not in P}
        sums=[None]
        cur={0}
        for r in range(1,6):
            cur={a0+a1 for a0 in cur for a1 in A}
            sums.append(set(cur))
        beta={}
        for xx in (X|X5dec):
            if xx==0: continue
            j=(xx+rr)//m
            if j==0 or j>5: continue
            if j==5 and xx not in X5dec: continue
            r0=None
            for t in range(1,6):
                if xx in sums[t]: r0=t; break
            if r0 is None:
                print('NO REP',m,xx); bad+=1; continue
            beta[(j,r0)]=beta.get((j,r0),0)+1
        a=beta.get((2,1),0); zz=beta.get((3,1),0)
        bb=beta.get((3,2),0); uu=beta.get((4,2),0); vv=beta.get((5,2),0)
        dd=beta.get((4,3),0); ee=beta.get((5,3),0); gg=beta.get((5,4),0)
        allowed={(2,1),(3,1),(3,2),(4,2),(5,2),(4,3),(5,3),(5,4)}
        extra={k:val for k,val in beta.items() if k not in allowed}
        if extra: print('EXTRA',m,extra); bad+=1
        if prof[2]!=a or prof[3]!=zz: print('prof mismatch'); bad+=1
        al=inv['alpha']; al5=inv['alphaq']
        if not (al[3]==zz+bb and al[4]==uu+dd and al5==vv+ee+gg): print('alpha mismatch',m,al,al5,zz,bb,uu,dd,vv,ee,gg); bad+=1
        if a+zz!=nn-1: bad+=1
        if not (bb+uu+vv<=comb(nn,2)): print('T2 fail',m); bad+=1
        C3v=comb(a+2,3)+zz*comb(a+1,2)
        if not (dd+ee<=C3v): print('T3 fail',m); bad+=1
        if not (3*dd<=(a+2)*bb and 4*gg<=(a+3)*dd and 3*(dd+ee)<=(nn+1)*(bb+uu)):
            print('macro fail',m,a,zz,bb,uu,dd,ee,gg); bad+=1
        if not (ee<=2*rr): print('e bound fail',m); bad+=1
        if 3*rr<=2*m and gg!=0: print('g low fail',m); bad+=1
        if 3*rr>2*m and not (3*rr-2*m-gg>=0): print('g high fail',m); bad+=1
        Phi=-comb(nn,4)-nn*(nn-1)**2//2
        if inv['W0']<Phi: print('TARGET FAIL',m); bad+=1
        checked+=1
print('checked p1=1 n>=3 semigroups m<=9:',checked,'bad:',bad)

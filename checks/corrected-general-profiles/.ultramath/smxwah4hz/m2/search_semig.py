import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
from validate_semigroups import make_semigroup, invariants
from fractions import Fraction as F
from math import comb
import itertools, random, time

def check_gens(m,gens):
    c=9*m # rho=0? Need choose rho; easier construct S from gens + [c]? We need conductor c=9m-rho unknown.
    pass
# Instead use Kunz coordinates? Let's brute numerical semigroups via Apéry/Kunz for fixed m,q<=9.
def gen_kunz(m,qmax=9):
    # x_i for i=1..m-1, 1<=x_i<=qmax; Kunz inequalities
    # w_i = x_i*m+i. max level? q=ceil(c/m); c=max w_i - m +1; q = ceil(c/m)
    # enumerate recursively with pruning
    vals=[None]*m; vals[0]=0
    def rec(i):
        if i==m:
            # check q=9 and profile support{1,2}
            w=[vals[k]*m+k for k in range(m)]
            maxw=max(w); c=maxw-m+1
            q=(c+m-1)//m
            if q!=9: return
            rho=9*m-c
            # compute S below c+m via reachability? From Apéry X, S={w_i + t m}
            # P below c: elements x<c in S primitive iff x=w_i (Apéry) and not sum? criterion w_i primitive if no j,k nonzero with w_j+w_k=w_i
            W=w
            P=[]
            for idx in range(1,m):
                x=W[idx]
                if x>=c: continue
                # primitive if cannot write x=w_j+w_k (j,k residues incl0?) or x=m+w_i? minimal generator either w_i or? every generator in S is w_i (Apéry) except m? Yes minimal generators are Apéry elements w_i not expressible as sum of two nonzero Apéry elements (since any s=w_j+tm; if t>0 decompose m+w_j)
                prim=True
                for j in range(1,m):
                    if W[j]>=x: continue
                    rem=x-W[j]
                    # rem in S iff rem>=w[rem%m] and same residue
                    if rem>=W[rem%m]: prim=False; break
                if prim: P.append(x)
            # profile p_j levels I_j=[j*m-rho,(j+1)*m-rho)
            p=[0]*7
            ok=True
            for x in P:
                j=(x+rho)//m
                if 1<=j<=7: p[j-1]+=1
                elif j==8: ok=False; break
                elif j==9: pass # top primitive outside L? P below c so j<=8 likely
                elif j<1: ok=False
            if not ok: return
            if p[0]>=1 and sum(p)>=3 and all(v==0 for v in p[2:]) and p[1]>=1:
                # profile support{1,2}
                # compute invariants directly
                L=sum(x for x in range(c) if x>0 and (x>=W[x%m])) # x in S iff x>=W[x%m]
                # d9=m-p9? p9 count P in I9; P below c none; but P may include >=c? minimal generators w_i>=c? check
                p9=sum(1 for x in P if (x+rho)//m==9)
                d9=m-p9
                W0=sum(p)*L-9*d9+rho
                Phi=sum(p)**2-comb(sum(p)+7,8)
                G=W0-Phi
                print('FOUND',m,'rho',rho,'c',c,'p',tuple(p),'n',sum(p),'G',G,'L',L,'d9',d9,'P',sorted(P))
            return
        # choose x_i from 1..qmax with constraints with previous j
        for x in range(1,min(qmax,9)+1):
            vals[i]=x
            good=True
            # Kunz inequalities: x_i + x_j >= x_{i+j} if i+j<m; x_i+x_j+1 >= x_{i+j-m} if i+j>=m
            for j in range(1,i):
                if i+j<m:
                    if vals[i]+vals[j] < x: good=False;break
                else:
                    # x_i+x_j+1 >= x_{i+j-m}, RHS already assigned if i+j-m < i
                    if vals[i]+vals[j]+1 < vals[i+j-m]: good=False;break
            if not good: continue
            # also inequalities with j? i+j can be >i; handled later; x_i+x_i etc if 2i<m needs x_{2i} not assigned yet; when later assigned checks.
            rec(i+1)
    rec(1)
if __name__=='__main__':
    for m in range(10,16):
        print('m',m,flush=True)
        gen_kunz(m,9)

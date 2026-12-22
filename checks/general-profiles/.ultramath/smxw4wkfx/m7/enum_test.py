from semi import invariants
from math import comb
import sys
sys.setrecursionlimit(10000)

def Phi(q,n): return n*n-comb(n+q-2,q-1)

def enum_semigroups(m,c):
    # enumerate A subset [m,c) containing m, minimal generators, S=<A> cup [c,inf), conductor exactly c
    # DFS over x increasing; maintain reachability bool up to c+m maybe only need [0,c]
    out=[]
    # reach list size c (membership below c); start with 0,m? We'll build incrementally.
    # Use recursion with reach bitset int (bit i = representable i<c)
    fullmask=(1<<c)-1
    # bitset reach of <A> below c starting from 0
    def add_gen(reach, g):
        # closure adding g repeatedly via DP
        new=reach
        # compute reachability with generators? we maintain only reach for current A; need list gens to recompute? easier recompute closure
        return new
    # simpler recursive maintaining reach array recomputed by DP each time expensive but c small
    def reach_of(A):
        r=[False]*c; r[0]=True
        for x in range(c):
            if r[x]:
                for g in A:
                    if x+g<c: r[x+g]=True
        return r
    A=[m]
    r=reach_of(A)
    def dfs(x, A, r):
        if r[c-1]:
            return
        if x>=c:
            # conductor exact c: c-1 not reachable and all x>=c in S by definition
            inv=invariants(A,c)
            if inv['Pcap']==A:
                out.append((tuple(A),inv))
            return
        if r[x]:
            dfs(x+1,A,r)
        else:
            # option skip x
            dfs(x+1,A,r)
            # option add x
            A2=A+[x]
            r2=reach_of(A2)
            dfs(x+1,A2,r2)
    # start x=m+1 since m already gen; but need process m? A=[m], r includes m multiples
    dfs(m+1,A,r)
    return out

if __name__=="__main__":
    import random
    # test small enumeration and deletion hypothesis
    cnt=0; fail=0; worst=None
    for m in range(3,11):
      for q in range(4,9):
        for rho in range(m):
          c=q*m-rho
          if c<=m: continue
          # avoid huge count
          if c>70: continue
          lst=enum_semigroups(m,c)
          for A,inv in lst:
            cnt+=1
            n=inv['n']; G=inv['G']
            if n<=1: continue
            # try delete each generator except m
            best=None
            for i in range(1,len(A)):
                Q=list(A[:i]+A[i+1:])
                # check T has same c conductor: c-1 not reachable from Q
                r=[False]*c; r[0]=True
                for x in range(c):
                    if r[x]:
                        for g in Q:
                            if x+g<c: r[x+g]=True
                if r[c-1]:
                    continue
                try: invT=invariants(Q,c)
                except Exception: continue
                if invT['n']!=n-1: continue
                if invT['Pcap']!=Q: continue
                dG=G-invT['G'] # want >=0
                if best is None or dG>best[0]: best=(dG,i,invT)
            if best is None: continue
            if best[0]<0:
                fail+=1
                if worst is None or best[0]<worst[0]:
                    worst=(best[0],m,q,rho,A,inv['n'],G,best[2]['G'])
    print('total',cnt,'failures exists-no-deletion',fail,'worst',worst)

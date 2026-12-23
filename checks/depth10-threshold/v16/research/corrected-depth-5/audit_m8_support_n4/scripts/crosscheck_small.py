#!/usr/bin/env python3
"""Independent Python brute-force cross-check of finite_support_n4 for small m.
Uses witness_eval.eval_semigroup_gens (Dijkstra/Apery from definitions) for every candidate."""
import sys, os, itertools
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from witness_eval import eval_semigroup_gens, eta_from

def run(q, M):
    profiles = [(2,1),(1,2),(0,3),(3,0)]
    res = {id: dict(count=0, minW=None, witnesses=0) for id in range(4)}
    for m in range(2, M+1):
        for rho in range(m):
            top = m - rho - 1
            for id,(a,b) in enumerate(profiles):
                levels=[1]*a+[2]*b
                # generate ordered offsets with ties broken within equal level
                ranges=[]
                idx_by_level={1:[],2:[]}
                for i,l in enumerate(levels): idx_by_level[l].append(i)
                # it => itertools combinations_with_replacement over sorted choices
                choices={}
                choices[1]=list(range(1, top+1))
                choices[2]=list(range(-rho, top+1))
                for u1s in ([()] if a==0 else itertools.combinations_with_replacement(choices[1], a)):
                    for u2s in ([()] if b==0 else itertools.combinations_with_replacement(choices[2], b)):
                        us=list(u1s)+list(u2s)
                        if any(v==0 for v in us[ a: ]): continue
                        # distinct nonzero residues mod m
                        gs=[l*m+u for l,u in zip(levels,us)]
                        rs=[g%m for g in gs]
                        if len(set(rs))!=len(rs) or any(r==0 for r in rs): continue
                        r=eval_semigroup_gens(m,q,rho,gs)
                        if r is None or r['n']!=4: continue
                        exp=[0]*(q-1); exp[0]=a+1; exp[1]=b
                        if r['prof'][1:q]!=exp: continue
                        # verify expansion identity
                        Lp=sum((j-1)*exp[j-1] for j in range(1,q))
                        eta=eta_from(r)
                        assert r['W0'] == rho + 4*3*(q-1) - 4*Lp + sum((4*(q-j)-q)*eta[j] for j in range(2,q+1))
                        d=res[id]; d['count']+=1
                        if d['minW'] is None or r['W0']<d['minW']:
                            d['minW']=r['W0']; d['witnesses']=1
                            d['arg']=(m,rho,us)
    return res

if __name__=='__main__':
    q=int(sys.argv[1]); M=int(sys.argv[2])
    r=run(q,M)
    for id in range(4):
        print('id',id,r[id])

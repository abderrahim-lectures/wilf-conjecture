#!/usr/bin/env python3
import sys,time
from math import comb
sys.path.insert(0,'scripts')
from check_R9 import compute
from check_multitrunc import invariants
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth

def trunc_at(w,m,cp):
    # T=(S cap [0,cp)) U [cp,inf); need cp-1 not in S; require cp > max(w)-m+1-m? closed if cp>=c-m? 
    c=max(w)-m+1
    # Apéry of T: for each residue i, smallest x>=cp? Actually elements >=cp all in T; below cp T=S.
    wT=[0]*m
    for i in range(1,m):
        if w[i] < cp: wT[i]=w[i]
        else:
            # smallest i+km >= cp, but also T has S elements below cp? w[i] is min S in residue; if >=cp then min T in residue is >=cp (could be w[i] or cp-rounded)
            k=(cp - i + m - 1)//m
            wT[i]=i+k*m
    return wT

if __name__=='__main__':
    ms=[int(a) for a in sys.argv[1:]] or [4,5,6,7]
    for cp_mode in ['8m','c-m']:
      print('=== mode',cp_mode)
      for m in ms:
        xs=gen_depth(m,9); cnt=0; minR=None; neg=0; ex=[]
        for x in xs:
            d9=compute(x,m,9)
            if d9['p'][8]!=0: continue
            w=[0]+[i+m*x[i] for i in range(1,m)]
            c=max(w)-m+1
            cp = 8*m if cp_mode=='8m' else c-m
            wT=trunc_at(w,m,cp)
            # check conductor
            cT=max(wT)-m+1
            qT=-(-cT//m)
            assert qT<=8, (m,x,c,cp,cT,qT)
            # invariants at qT
            dT=invariants(wT,m,qT)
            # T profile and n
            R=d9['G9']-dT['G']
            cnt+=1
            if R<0:
                neg+=1
                if len(ex)<5: ex.append((x,d9['n'],d9['p'],d9['G9'],dT['G'],R,dT['n'],dT['rho'],qT))
            if minR is None or R<minR[0]: minR=(R,x,d9['n'],d9['p'],d9['G9'],dT['G'],dT['n'])
        print(f'm={m} cnt={cnt} neg={neg} minR={minR}')
        for e in ex: print('  NEG',e)

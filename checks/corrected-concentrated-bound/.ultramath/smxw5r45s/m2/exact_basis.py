from fractions import Fraction as F

def solve_linear(mat, rhs):
    # mat list of rows (Fractions), rhs list Fractions; return solution or None
    n=len(mat); m=len(mat[0]) if n else 0
    if n!=m: return None
    A=[row[:] + [rhs[i]] for i,row in enumerate(mat)]
    for col in range(n):
        piv=None
        for r in range(col,n):
            if A[r][col]!=0: piv=r; break
        if piv is None: return None
        A[col],A[piv]=A[piv],A[col]
        pv=A[col][col]
        A[col]=[x/pv for x in A[col]]
        for r in range(n):
            if r!=col and A[r][col]!=0:
                fac=A[r][col]
                A[r]=[A[r][c]-fac*A[col][c] for c in range(n+1)]
    return [A[i][n] for i in range(n)]

def exact_dual_basis(m, rows, fixed, res, target=F(-1)):
    N=m['N']; TOT=m['TOT']
    fixed_vars={N+z for z in fixed}
    # free variable list
    Vlist=[i for i in range(TOT) if i not in fixed_vars]
    yfloat=res.ineqlin.marginals
    M=len(rows)
    S=[j for j in range(M) if yfloat[j] < -1e-9]
    # if too many, sort by most negative
    if len(S)>len(Vlist):
        S=sorted(S,key=lambda j:yfloat[j])[:len(Vlist)]
    # tight primal variables: x_i > 1e-9
    T=[i for i in Vlist if res.x[i] > 1e-8]
    # Build equations rows for i in T: sum_{j in S} A[j,i]_free y_j = c_i (fixed z contributions zero since row coeff on fixed z? rows include fixed z but y multiplies fixed z constant in RHS not column; A coeff for fixed var doesn't enter dual constraint for free var)
    # Note verify_leaf only checks free variables; dual constraint uses free columns only.
    eqs=[]
    for i in T:
        coeff=[]
        for j in S:
            d=rows[j][0]
            coeff.append(F(d.get(i,0)))
        eqs.append((coeff,F(m['c'][i]),i))
    # pick |S| independent equations greedily
    k=len(S)
    if k==0:
        # all zero dual; check objective
        lb=F(m['const'])
        return lb if lb>target else None
    chosen=[]; basis=[]
    # Gaussian incremental to select independent
    import copy
    mat=[]
    for coeff,rhs,i in eqs:
        # test if coeff independent of mat rows
        v=coeff[:]
        # reduce by existing echelon rows (store pivots)
        # simpler: build candidate matrix and compute rank via elimination
        cand=mat+[v]
        # rank test
        def rank(M):
            if not M: return 0
            A=[row[:] for row in M]; nr=len(A); nc=len(A[0]); rk=0
            for c in range(nc):
                piv=None
                for r in range(rk,nr):
                    if A[r][c]!=0: piv=r; break
                if piv is None: continue
                A[rk],A[piv]=A[piv],A[rk]
                pv=A[rk][c]
                for r in range(nr):
                    if r!=rk and A[r][c]!=0:
                        fac=A[r][c]/pv
                        for cc in range(nc): A[r][cc]-=fac*A[rk][cc]
                rk+=1
            return rk
        if rank(cand)>len(mat):
            mat.append(v); chosen.append((coeff,rhs,i))
        if len(chosen)==k: break
    if len(chosen)<k:
        # fallback: use first k independent columns? try all rows eqs and solve least? fail
        return None
    ys=solve_linear([c for c,r,i in chosen],[r for c,r,i in chosen])
    if ys is None: return None
    yfull=[F(0)]*M
    for j,y in zip(S,ys): yfull[j]=y
    # verify dual feasibility for free vars and y<=0
    for j in S:
        if yfull[j]>0: return None
    for i in Vlist:
        acc=F(0)
        for j in range(M):
            if yfull[j]!=0:
                acc+=F(rows[j][0].get(i,0))*yfull[j]
        if acc>F(m['c'][i]): return None
    dualobj=F(0)
    for j in S:
        d,ub=rows[j]; rhs=F(ub)
        for old,v in d.items():
            if old in fixed_vars: rhs-=F(v)*F(fixed[old-N])
        dualobj+=yfull[j]*rhs
    lb=F(m['const'])+dualobj
    return lb if lb>target else None

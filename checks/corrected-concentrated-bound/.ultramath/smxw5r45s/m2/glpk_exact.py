import subprocess, os
from fractions import Fraction as F
from exact_basis import solve_linear

def glpk_exact_dual(m, rows, fixed, target=F(-1), tmproot='glpk_tmp'):
    N=m['N']; TOT=m['TOT']; fixed_vars={N+z for z in fixed}
    Vlist=[i for i in range(TOT) if i not in fixed_vars]
    pos={old:new for new,old in enumerate(Vlist)}
    nv=len(Vlist); M=len(rows)
    # reduced rows
    A=[]; b=[]
    for d,ub in rows:
        rhs=F(ub); coeff=[F(0)]*nv
        for old,v in d.items():
            if old in fixed_vars: rhs-=F(v)*F(fixed[old-N])
            else: coeff[pos[old]]+=F(v)
        A.append(coeff); b.append(rhs)
    c=[F(m['c'][old]) for old in Vlist]
    lp=tmproot+'.lp'; sol=tmproot+'.sol'
    lines=['minimize']
    obj=[]
    for i,ci in enumerate(c):
        if ci!=0: obj.append(f"{'+' if ci>0 else '-'} {abs(ci)} x{i}")
    lines.append(' obj: '+(' '.join(obj) if obj else '0 x0'))
    lines.append('subject to')
    for ri in range(M):
        d=A[ri]
        if any(v!=0 for v in d):
            s=' '.join(f"{'+' if d[k]>0 else '-'} {abs(d[k])} x{k}" for k in range(nv) if d[k]!=0)
        else:
            s='0 x0'
        lines.append(f" r{ri}: {s} <= {b[ri]}")
    lines.append('bounds')
    for i in range(nv): lines.append(f" x{i} >= 0")
    lines.append('end')
    open(lp,'w').write('\n'.join(lines)+'\n')
    proc=subprocess.run(['glpsol','--exact','--lp',lp,'-o',sol],capture_output=True,text=True)
    if proc.returncode!=0:
        # infeasible or error
        return None, proc.stdout+proc.stderr
    txt=open(sol).read().splitlines()
    row_status={}; col_status={}
    mode=None
    for line in txt:
        if 'Row name' in line: mode='row'; continue
        if 'Column name' in line: mode='col'; continue
        if mode and line.startswith('---'): continue
        if mode=='row':
            parts=line.split()
            if len(parts)>=3 and parts[0].isdigit():
                row_status[int(parts[0])-1]=parts[2]
            elif line.strip()=='':
                mode=None
        elif mode=='col':
            parts=line.split()
            if len(parts)>=3 and parts[0].isdigit():
                col_status[int(parts[0])-1]=parts[2]
            elif line.strip()=='':
                mode=None
        if 'Karush' in line or 'Column name' in line: mode=None
    # find unknown y rows: nonbasic rows (status != B)
    R=[j for j in range(M) if row_status.get(j)!='B']
    Cb=[i for i in range(nv) if col_status.get(i)=='B']
    if len(R)!=len(Cb):
        # try include rows with nonzero marginal unknown? fallback
        pass
    # solve equations for basic columns
    mat=[[A[j][i] for j in R] for i in Cb]
    rhs=[c[i] for i in Cb]
    ys=solve_linear(mat,rhs) if R else []
    if ys is None:
        return None, ('linear solve fail',len(R),len(Cb),row_status,col_status)
    yfull=[F(0)]*M
    for j,y in zip(R,ys): yfull[j]=y
    # verify y<=0 and dual feasibility
    for j in range(M):
        if yfull[j]>0: return None,('y>0',j,yfull[j])
    for i in range(nv):
        acc=F(0)
        for j in range(M):
            if yfull[j]!=0: acc+=A[j][i]*yfull[j]
        if acc>c[i]: return None,('infeas',i,acc,c[i])
    dualobj=F(0)
    for j in range(M):
        if yfull[j]!=0: dualobj+=yfull[j]*b[j]
    lb=F(m['const'])+dualobj
    ypairs=[[j,str(yfull[j])] for j in range(M) if yfull[j]!=0]
    if lb<=target: return None,('weak',lb)
    return lb, ypairs

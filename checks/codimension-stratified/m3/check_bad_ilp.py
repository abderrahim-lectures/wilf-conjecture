import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from fractions import Fraction

D=int(sys.argv[1])
P,Delta,Er={4:(6,3,[0,0,0,1,1,1]),5:(1,1,[-3]),6:(12,12,[None]*12),7:(3,3,[0,0,0])}[D]
if D==6:
    f=[-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2]
    Er=[r+f[r] for r in range(12)]

def parse_cells():
    for line in open(f'cells_D{D}.txt'):
        nums=[]; cur=0; innum=False; neg=False
        for ch in line:
            if ch=='-': neg=True
            elif ch.isdigit(): cur=cur*10+int(ch); innum=True
            else:
                if innum: nums.append(-cur if neg else cur); cur=0; innum=False; neg=False
                else: neg=False
        if innum: nums.append(-cur if neg else cur)
        W=[(nums[2*i],nums[2*i+1]) for i in range(D)]
        e=nums[2*D:3*D]
        yield W,e

badcount=0; viol=0
for W,e in parse_cells():
    A=sum(a for a,b in W); B=sum(b for a,b in W); SE=sum(e)
    for w0,(a0,b0) in enumerate(W):
        e0=e[w0]
        for j0 in range(P):
            for k0 in range(P):
                Q0=a0*j0+b0*k0+e0
                r=Q0%P; q1=(Q0-r)//P
                cx=(D*P-Delta)*a0-P*A
                cy=(D*P-Delta)*b0-P*B
                c0=(D*P-Delta)*q1+D*r-Er[r]-(A*j0+B*k0+SE)
                # constraints a x+b y <= c in x,y
                rows=[]; bs=[]
                def add(a,b,c): rows.append([a,b]); bs.append(c)
                add(-P,0,j0-1); add(0,-P,k0-1)
                for v,(av,bv) in enumerate(W):
                    add(-P*av,-P*bv,av*j0+bv*k0+e[v]-2)
                    if v!=w0:
                        add(-P*(a0-av),-P*(b0-bv),(a0-av)*j0+(b0-bv)*k0+e0-e[v])
                # check real max of -F first via? just run milp maximize -F = -cx x -cy y
                c=np.array([-float(cx),-float(cy)])
                cons=LinearConstraint(np.array(rows,float), -np.inf, np.array(bs,float))
                # need integer x,y unbounded; milp requires finite bounds; get from LP? set wide [-1e4,1e4]
                res=milp(c, integrality=np.array([1,1]), bounds=Bounds([-10000,-10000],[10000,10000]), constraints=cons, options={'time_limit':2})
                if res.status==0 and res.success:
                    # objective = -F - c0? our c is [-cx,-cy], objective = -cx x-cy y; -F = -cx x -cy y - c0
                    val=res.fun - c0
                    if val > 1e-6:
                        viol+=1
                        if viol<=10: print('INT VIOL D',D,'W',w0,'j0,k0',j0,k0,'val',val,'W',W,'e',e)
                else:
                    # infeasible or other
                    pass
print('D',D,'done viol',viol)

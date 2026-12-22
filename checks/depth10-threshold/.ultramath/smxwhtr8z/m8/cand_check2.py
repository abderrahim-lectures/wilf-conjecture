import random

def cand210(m,r,u,v):
    C3=[]; C4=[]
    for p in range(5):
        for q in range(5-p):
            if p+q<2: continue
            x=p*(m+u)+q*(2*m+v)
            l=(x+r)//m
            if l==3: C3.append((p,q))
            elif l==4: C4.append((p,q))
    return C3,C4

def cand120(m,r,u,v):
    C3=[];C4=[]
    for p in range(5):
        for q in range(5-p):
            if p+q<2: continue
            x=p*(2*m+u)+q*(2*m+v)
            l=(x+r)//m
            if l==3: C3.append((p,q))
            elif l==4: C4.append((p,q))
    return C3,C4

# exhaustive small r with m up to 100, u,v grid all integer (could be many: for r small v range ~m, u~m -> m² per m; sum m³ ~25m at100 okay Python maybe)
for prof,fn,base in [(210,cand210,15),(120,cand120,12)]:
    maxex=-999; ex=None
    violations=[]
    for r in range(0,10):
        for m in range(max(3,r+2),80):
            tau=m-r
            if prof==210:
                ur=range(1,tau)
                vr=range(-r,tau)
            else:
                ur=[z for z in range(-r,tau) if z!=0]
                vr=[z for z in range(-r,tau) if z!=0]
            for u in ur:
                for v in vr:
                    if prof==120 and u==v: continue
                    C3,C4=fn(m,r,u,v)
                    val=len(C3)+4*len(C4)
                    exv=val-(base+r)
                    if exv>maxex:
                        maxex=exv; ex=(r,m,u,v,val,C3,C4)
                    if exv>0:
                        violations.append((exv,r,m,u,v,val,C3,C4))
                        if len(violations)>5: break
                if len(violations)>5: break
            if len(violations)>5: break
        if len(violations)>5: break
    print('PROF',prof,'maxex',maxex,'ex',ex,'violations count(first)',len(violations))
    for z in violations[:6]: print('V',z)

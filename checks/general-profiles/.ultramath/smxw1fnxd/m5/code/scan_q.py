from code.ns import *
import sys, collections

def scan(mmax, qtarget):
    stats = {}
    byn = {}
    byprof = {}
    worst = []
    total=0
    for m in range(2, mmax+1):
        for x in enumerate_kunz(m):
            sg = Semigroup(m,x)
            if sg.q != qtarget: continue
            total += 1
            n = sg.n
            margin = sg.W0 - Phi(qtarget, n)
            # strong margin
            smargin = sg.W0 - sg.rho - Phi(qtarget, n)
            key = (n, tuple(sg.p[1:qtarget]))
            if key not in byprof or margin < byprof[key][0]:
                byprof[key] = (margin, smargin, m, x, sg.W0, sg.nL, sg.dq)
            if n not in byn or margin < byn[n][0]:
                byn[n] = (margin, smargin, m, x, sg.p[1:qtarget])
            if margin < 0:
                worst.append((margin, m, x, n, sg.p[1:qtarget]))
    return total, byn, byprof, worst

if __name__ == "__main__":
    mmax = int(sys.argv[1]) if len(sys.argv)>1 else 9
    qt = int(sys.argv[2]) if len(sys.argv)>2 else 7
    total, byn, byprof, worst = scan(mmax, qt)
    print("q=",qt,"m<=",mmax,"total",total,"negative",len(worst))
    for n in sorted(byn):
        v=byn[n]
        print("n=",n,"min margin",v[0],"strong",v[1],"at m",v[2],"x",v[3],"p",v[4])
    negprof = [(k,v) for k,v in byprof.items() if v[0]<0]
    print("num profiles",len(byprof),"negative profiles",len(negprof))
    for k,v in sorted(negprof)[:20]:
        print("NEGPROF",k,v)

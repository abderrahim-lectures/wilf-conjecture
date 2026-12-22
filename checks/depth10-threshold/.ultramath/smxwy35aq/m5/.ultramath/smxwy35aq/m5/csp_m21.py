"""Exact combinatorial feasibility search for the residual shape
lambda=(q-2,2,2,2,1^8), m=21, q>=121, D=11.
We enumerate (i0, rho) and solve the forced recurrence along the cycles of +i0 mod 21."""
from functools import lru_cache

M=21

def solve_for(i0, rho):
    # delta_x = 1 iff x > r* = 20-rho
    rstar = 20-rho
    delta = {x: (1 if x>rstar else 0) for x in range(0,M)}
    sigma = 2-delta[i0]
    # variables d[x] for x in 1..20, x!=i0
    nodes = [x for x in range(1,M) if x!=i0]
    # successor map
    s = {x: (x+i0)%M for x in range(1,M)}
    eps = {x: (1 if x+i0>=M else 0) for x in range(1,M)}
    # constraint: d[rstar]=0 (rstar!=0 always since rstar in 1..20; and i0 != rstar because d[i0]=q-2>0)
    if i0==rstar: return []
    # if s(x)=0 then d[x] must be 0
    # Build solutions by cycle decomposition of +i0 on Z/21.
    # cycles
    seen=set(); cycles=[]
    for start in range(M):
        if start in seen: continue
        cyc=[]; x=start
        while x not in seen:
            seen.add(x); cyc.append(x); x=(x+i0)%M
        cycles.append(cyc)
    sols=[]
    # We'll do DFS over cycles, assigning d values, with counts caps (2:3, 1:8, 0:8) over nodes 1..20 excluding i0
    # For a cycle not containing 0 and i0: all nodes are variables.
    # For cycle containing 0: contains i0 too; other L-2 nodes are variables.
    # Along a cycle, the constraint is: for x in cycle, x not in {0,i0}: if d[x]>=1 then
    #   d[s(x)] = d[x] - sigma + delta[x]-delta[s(x)] - eps[x], and s(x)!=0 required? If s(x)=0, then d[x]=0 required.
    # if d[x]==0 no constraint.
    # Note: if s(x)==0, d[x]=0; if s(x)==i0, target is i0 with d=q-2 (large); equation can't hold for d[x]>=1?
    #   s(x)=i0 => x=0 (not variable), so fine.
    # Wait s(x)=i0 => x+i0 ≡ i0 => x≡0. yes.
    # if s(x) in variables and d[x]>=1, then d[s(x)] determined.
    # Enumerate assignments per cycle by brute force with propagation.
    # Represent cycle in order c[0]->c[1]->...->c[-1]->c[0].
    def valid_full(d):
        # check all forced constraints
        for x in nodes:
            y=s[x]
            if d[x]>=1:
                if y==0: return False
                if y==i0: return False
                # equality
                if d[y] != d[x]-sigma+delta[x]-delta[y]-eps[x]: return False
            else:
                # inequality only (vacuous mostly) and s(x)=0 ok
                if y!=0 and y!=i0:
                    if d[y] < d[x]-sigma+delta[x]-delta[y]-eps[x]: return False
        # counts
        from collections import Counter
        c=Counter(d[x] for x in nodes)
        return c[0]==8 and c[1]==8 and c[2]==3

    # DFS over nodes in cycle order with propagation
    # Simpler: iterate all cycles; for each cycle, generate all valid local assignments of its variable nodes
    # consistent with counts, using brute force over first variable then propagate.
    cyc_options=[]
    for cyc in cycles:
        vars_=[x for x in cyc if x!=0 and x!=i0]
        # if i0 not in cyc and 0 not in cyc, vars_=cyc (all nodes)
        # generate assignments to vars_ satisfying constraints internal to cycle
        opts=[]
        # order vars along cycle starting after a break (where predecessor not in vars_)
        # propagate: pick values for each maximal run
        # Brute force via recursion over vars_ in cyclic order, with pruning using constraints whose both ends assigned
        n=len(vars_)
        # Use backtracking
        assign={}
        def rec(idx):
            if idx==n:
                # verify all constraints where x in vars_ (target must be in vars_ or 0/i0)
                for x in vars_:
                    y=s[x]
                    dx=assign[x]
                    if dx>=1:
                        if y==0 or y==i0: return
                        if y not in assign: return
                        if assign[y]!=dx-sigma+delta[x]-delta[y]-eps[x]: return
                    else:
                        if y!=0 and y!=i0 and y in assign:
                            if assign[y] < dx-sigma+delta[x]-delta[y]-eps[x]: return
                        elif y==0 or y==i0:
                            pass
                opts.append(dict(assign))
                return
            x=vars_[idx]
            # if y=s(x) is i0 or 0, then d[x] must be 0? only if y==0 (since s(x)=i0 impossible); so if y==0: d[x]=0 forced
            if s[x]==0:
                choices=[0]
            else:
                choices=[0,1,2]
            # if predecessor p with s(p)==x is already assigned and d[p]>=1, then d[x] forced
            p=(x-i0)%M
            if p in assign and assign[p]>=1:
                forced=assign[p]-sigma+delta[p]-delta[x]-eps[p]
                choices=[forced] if forced in (0,1,2) else []
            for v in choices:
                assign[x]=v
                # check immediate constraint from x to assigned successor
                y=s[x]
                ok=True
                if v>=1:
                    if y==0 or y==i0: ok=False
                    elif y in assign and assign[y]!=v-sigma+delta[x]-delta[y]-eps[x]: ok=False
                else:
                    if y in assign and y!=0 and y!=i0:
                        if assign[y] < v-sigma+delta[x]-delta[y]-eps[x]: ok=False
                if ok: rec(idx+1)
                del assign[x]
        rec(0)
        cyc_options.append(opts)
    # combine cycles with count constraints
    from collections import Counter
    total=[0,0,0]  # counts of 0,1,2
    result=[]
    def combine(ci, counts, acc):
        if ci==len(cyc_options):
            if counts==[8,8,3]: result.append(dict(acc))
            return
        for opt in cyc_options[ci]:
            cc=Counter(opt.values())
            add=[cc.get(0,0),cc.get(1,0),cc.get(2,0)]
            if all(counts[k]+add[k]<= [8,8,3][k] for k in range(3)):
                acc.update(opt)
                combine(ci+1,[counts[k]+add[k] for k in range(3)],acc)
                for k in opt: del acc[k]
    combine(0,[0,0,0],{})
    return result

if __name__=='__main__':
    found=[]
    for rho in range(20):
        for i0 in range(1,21):
            sols=solve_for(i0,rho)
            if sols:
                found.append((rho,i0,len(sols),sols[:2]))
    print("num (rho,i0) with solutions:", len(found))
    for x in found[:10]:
        print(x)

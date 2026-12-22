import random, sys
from math import comb
from chamber import min_beta

def eval_int(q, alpha_num, alpha_den, ws_num):
    # ws_num scaled by alpha_den, exact ints
    D=alpha_den; A=alpha_num
    n=len(ws_num)+1
    u=[]
    for W in ws_num:
        ui=(W+A)//D
        if ui<1 or ui>q-1: return None
        if ui==1 and W<=D: return None
        u.append(ui)
    Lp=sum(ui-1 for ui in u)
    const=n*(n-1)*(q-1)-n*Lp
    b=len(ws_num)
    total=0
    # enumerate count vectors with sum r in 2..q
    # recursive compositions of r into b parts
    def rec(idx, rem, s, mult):
        nonlocal total
        if idx==b-1:
            cnt=rem
            s2=s+cnt*ws_num[idx]
            J=(s2+A)//D
            if J<=q and J>=2:
                total += mult*(n*(q-J)-q)
            return
        for cnt in range(rem+1):
            rec(idx+1, rem-cnt, s+cnt*ws_num[idx], mult)
    for r in range(2,q+1):
        # multinomial multiplicity for count vector; iterate all count vectors directly with multiplicity
        # easier: combinations_with_replacement on scaled values? multiset counts weighted 1 each; use recursive with mult 1 actually each count vector is one multiset
        def rec2(idx, rem, s):
            nonlocal total
            if idx==b-1:
                s2=s+rem*ws_num[idx]
                J=(s2+A)//D
                if J<=q and J>=2:
                    total += (n*(q-J)-q)
                return
            for cnt in range(rem+1):
                rec2(idx+1, rem-cnt, s+cnt*ws_num[idx])
        rec2(0, r, 0)
    return const+total

def search(q,n,trials=20000,D=60,seed=1):
    rng=random.Random(seed)
    b=n-1
    best=None; bestdata=None
    # include beta-line: w all equal 1+beta
    for beta_num in range(0,D):
        W=D+beta_num
        v=eval_int(q, D-1, D, [W]*b)  # alpha ~ 1
        if v is not None and (best is None or v<best):
            best=v; bestdata=(f"alpha=1", [W]*b, 'beta', beta_num)
    for t in range(trials):
        A=rng.randrange(0,D)
        ws=[rng.randrange(D+1, q*D) for _ in range(b)]
        # sometimes make some equal or structured
        if t%5==0 and b>=2:
            k=rng.randrange(b)
            j=rng.randrange(b)
            ws[k]=ws[j]
        v=eval_int(q,A,D,ws)
        if v is not None and (best is None or v<best):
            best=v; bestdata=(A/D, sorted(ws), 'rand')
    return best,bestdata

if __name__=='__main__':
    for q in [10,11,12]:
        for n in [3,4]:
            H=min_beta(q,n)[0]
            b,bd=search(q,n,trials=4000,D=60)
            print(f"q={q} n={n} H={H} bestfree={b} data={bd}", flush=True)

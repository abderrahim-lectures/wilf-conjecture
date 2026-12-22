#!/usr/bin/env python3
"""Test the local inequality LI(x):
sum_{y<=x, y!=x} (floor((w(x)-1-w(y))/m) - kappa(y)) >= kappa(x)+1
for admissible x (residues of box [0,x] injective mod m), weights w(y)=m*sum y_i a_i + sum y_i r_i.
"""
import itertools, random, sys

def kappa(y, r, m):
    return sum((y[i]*r[i]) % m for i in range(4)) // m

def check_x(m, r, a, x):
    # box residues injective?
    res = set()
    ranges = [range(xi+1) for xi in x]
    box = list(itertools.product(*ranges))
    for y in box:
        rr = sum(y[i]*r[i] for i in range(4)) % m
        if rr in res: return None
        res.add(rr)
    def w(y): return m*sum(y[i]*a[i] for i in range(4)) + sum(y[i]*r[i] for i in range(4))
    wx = w(x)
    if wx <= m: return None
    s = 0
    for y in box:
        if y == x: continue
        s += (wx - 1 - w(y))//m - kappa(y, r, m)
    return s - kappa(x, r, m)

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv)>1 else 'random'
    if mode == 'random':
        random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
        trials = int(sys.argv[3]) if len(sys.argv)>3 else 20000
        worst = (99, None)
        for tr in range(trials):
            m = random.randint(5, 60)
            r = random.sample(range(1,m), 4)
            a = [random.choice([1,1,1,2,3]) for _ in range(4)]
            # random x with rank up to 5, coordinates small
            x = tuple(random.randint(0,4 if random.random()<0.7 else 8) for _ in range(4))
            if sum(x)==0: continue
            v = check_x(m, r, a, x)
            if v is None: continue
            if v < worst[0]:
                worst = (v, (m, r, a, x))
                print('new worst', worst, flush=True)
        print('done worst', worst)
    elif mode == 'exhaust':
        # exhaustive small m, level 1: all x in [0,6]^4
        mmax = int(sys.argv[2]) if len(sys.argv)>2 else 8
        for m in range(5, mmax+1):
            worst = (99, None); cnt = 0
            for r in itertools.combinations(range(1,m),4):
                for a in itertools.product([1], repeat=4):
                    for x in itertools.product(range(0, 7), repeat=4):
                        if sum(x)==0: continue
                        v = check_x(m, r, a, x)
                        if v is None: continue
                        cnt += 1
                        if v < worst[0]:
                            worst = (v, (m, r, a, x))
                            print(' m',m,'new worst', worst, flush=True)
            print(f'm={m} tested={cnt} worst={worst[0]}', flush=True)

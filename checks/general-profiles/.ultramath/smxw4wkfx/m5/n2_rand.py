import random
from math import gcd
from n2formula import formula
from n2fast import wvec, eval_case
random.seed(12345)
worst = None; tested = 0; neg = 0
for trial in range(400000):
    m = random.randint(3, 120)
    q = random.randint(3, 30)
    x = random.randint(m+1, max(m+1,(q-1)*m))
    if x % m == 0: continue
    c = random.randint(max(x+1,(q-1)*m+1), q*m)
    if c <= x: continue
    r = eval_case(m,x,c)
    if r is None: continue
    tested += 1
    G, qq, rho, L, dq, W0 = r
    W0f, a, e = formula(m,x,c)
    assert W0f == W0, (m,x,c,W0,W0f)
    if W0 < 0: neg += 1
    if worst is None or W0 < worst[0]: worst = (W0, m, x, c, qq, rho)
print("tested", tested, "negative", neg, "worst", worst)

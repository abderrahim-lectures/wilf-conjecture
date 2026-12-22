"""Enumerate down-sets J in N^4 containing 0,e1,e2,e3,e4 with |J| <= cap."""
from itertools import combinations

def gen_downsets(cap):
    base = ((0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
    seen = set()
    out = []
    def key(J): return tuple(sorted(J))
    stack = [base]
    seen.add(key(base))
    while stack:
        J = stack.pop()
        out.append(J)
        if len(J) >= cap: continue
        Jset = set(J)
        cand = set()
        for x in J:
            for i in range(4):
                y = list(x); y[i] += 1; y = tuple(y)
                if y in Jset: continue
                ok = True
                for j in range(4):
                    if y[j] > 0:
                        z = list(y); z[j] -= 1; z = tuple(z)
                        if z not in Jset: ok = False; break
                if ok: cand.add(y)
        for y in sorted(cand):
            J2 = J + (y,)
            k2 = key(J2)
            if k2 not in seen:
                seen.add(k2)
                stack.append(k2)
    return out

if __name__ == "__main__":
    for cap in range(5, 12):
        D = gen_downsets(cap)
        print(cap, len(D))

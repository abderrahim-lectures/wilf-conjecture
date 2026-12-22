from math import comb

def famk(q,n,k):
    C0=n*(n-1)*(q-2); obj=C0; R=0
    for r in range(2,q+1):
        j=r+1+r//k
        if j<=q:
            R=r; obj+=(n*(q-j)-q)*comb(n+r-2,r)
    return obj,R

def bestk(q,n):
    vals=[]
    for k in range(1,q+2):
        if k>q: continue
        v,R=famk(q,n,k)
        vals.append((v,k,R))
    # also Family A (k=inf)
    vals.append((n*n-comb(n+q-2,q-1)-n*(n-1), 10**9, q-1))
    return min(vals)

if __name__=="__main__":
    # compare with line_opt best values from earlier file
    import re
    lines=open("line_opt.out").read().splitlines()
    for line in lines:
        parts=line.split()
        q=int(parts[1]); 
        for tok in parts[2:]:
            m=re.match(r"n(\d+):(-?\d+)(\*?)\((\d+),(\d+)\)A(-?\d+)B(-?\d+)",tok)
            if not m: print("parsefail",tok); continue
            n=int(m.group(1)); lb=int(m.group(2)); Afa=int(m.group(6)); Bfa=int(m.group(7))
            bk=bestk(q,n)
            if lb < bk[0]:
                print(f"q={q} n={n}: line={lb} < bestk={bk} A={Afa} B={Bfa}")

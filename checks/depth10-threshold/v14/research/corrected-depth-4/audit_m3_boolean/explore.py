from math import comb
import sys

def Bqk(q,n,k):
    return (q-k)*(n*n - comb(n+k-1,k))
def Bfun(q,n):
    return min(Bqk(q,n,k) for k in range(1,q+1))
def Phi(q,n):
    return n*n - comb(n+q-2,q-1)
def Delta(q,n):
    return Phi(q,n)-Bfun(q,n)
def Slack(q,n):
    return Delta(q,n)-Delta(q-1,n)
def Fk(q,n,k):
    return q*comb(n+k-2,k) - (n-1)*comb(n+k-2,k-1) - comb(n+q-3,q-1)
def MnoB(q,n):
    return -(n-1)*n - comb(n+q-3,q-1)
def maxF(q,n):
    return max(Fk(q,n,k) for k in range(2,q+1))

# reproduce q<=60 summary quickly
bad_interval=[]
for q in range(17,61):
    lo=(q+3)//2
    for n in range(lo,q-1):
        lhs=max(maxF(q,n),MnoB(q,n))
        if lhs>Slack(q,n):
            bad_interval.append((q,n,lhs,Slack(q,n)))
print("bad_interval 17..60:", bad_interval[:10], len(bad_interval))

# check q=61..120 interval
bad=[]
for q in range(61,121):
    lo=(q+3)//2
    for n in range(lo,q-1):
        lhs=max(maxF(q,n),MnoB(q,n))
        if lhs>Slack(q,n):
            bad.append((q,n,lhs,Slack(q,n)))
print("bad_interval 61..120:", bad[:20], len(bad))

# check large n>=q+1 for q=5..120: Slack should be 0? and lhs<=0
badlarg=[]
for q in range(5,121):
    for n in range(q+1,q+6):
        lhs=max(maxF(q,n),MnoB(q,n))
        if lhs>Slack(q,n):
            badlarg.append((q,n,lhs,Slack(q,n)))
print("bad large n q>=5:", badlarg[:20], len(badlarg))

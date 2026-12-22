from collections import Counter
from partition_margin import admissible_pair

def max_bipartite_matching(adj, nR):
    matchR=[-1]*nR
    def dfs(u,vis):
        for v in adj[u]:
            if vis[v]: continue
            vis[v]=True
            if matchR[v]==-1 or dfs(matchR[v],vis):
                matchR[v]=u; return True
        return False
    res=0
    for u in range(len(adj)):
        if dfs(u,[False]*nR): res+=1
    return res

def B_match_and_P(q, lam, m):
    cnt=Counter(lam); supp=sorted(cnt)
    h=len(lam); z=m-1-h
    assert z>=0
    # target values list: positive deficits repeated n_c times, plus z zeros
    targets=[]
    for c in supp: targets += [c]*cnt[c]
    targets += [0]*z
    # source pair occurrences
    pairs=[]
    for i,a in enumerate(supp):
        occ=cnt[a]*(cnt[a]+1)//2
        pairs += [(a,a)]*occ
        for b in supp[i+1:]:
            pairs += [(a,b)]*(cnt[a]*cnt[b])
    adj=[]
    Ppos=0; Pany=0
    for (a,b) in pairs:
        row=[j for j,c in enumerate(targets) if admissible_pair(a,b,c,q)]
        adj.append(row)
        if any(c>0 for j,c in enumerate(targets) if j in row): Ppos+=1
        if row: Pany+=1
    return max_bipartite_matching(adj,len(targets)), Ppos, Pany, h, z, len(pairs)

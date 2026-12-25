import sys, json, itertools, math
from collections import Counter, defaultdict
from pathlib import Path
REPO = Path('../../..').resolve()
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R
import networkx as nx

data = json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
rows=[]
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    rows.append((r,X))

def negpair_graph(X):
    m=len(X)
    star=[u for u in X if u!=(0,0,0)]
    G=nx.Graph()
    G.add_nodes_from(range(len(star)))
    for a in range(len(star)):
        u=star[a]
        w=tuple(2*x for x in u)
        if w not in X:
            G.add_edge(a,a)  # loop
        for b in range(a+1,len(star)):
            v=star[b]
            s=(u[0]+v[0],u[1]+v[1],u[2]+v[2])
            if s not in X:
                G.add_edge(a,b)
    return G,star

def negpair_obstructed(X):
    m=len(X)
    G,star=negpair_graph(X)
    # loops as self edges in nx; need matching covering all (loops cover 1 vertex)
    # brute force DP? m<=30, use networkx max_weight_matching with loop edges weight 1 and true edges weight 2, maximize covered
    H=nx.Graph()
    H.add_nodes_from(range(len(star)))
    for a in range(len(star)):
        for b in range(a,len(star)):
            if G.has_edge(a,b):
                wt=1 if a==b else 2
                H.add_edge(a,b,weight=wt)
    if H.number_of_edges()==0:
        cover=0; M=[]
    else:
        M=nx.max_weight_matching(H,maxcardinality=False)
        cover=0; used=set()
        for a,b in M:
            if a==b:
                # loop cannot be in nx matching; handle separately? networkx max_weight_matching ignores loops
                pass
            else:
                cover+=2; used.add(a); used.add(b)
        # but loops ignored; need max over matching with possible loops on unmatched vertices
        # actual formula: loops on vertices not used by true matching add 1 each
        # so maximize 2*|M_true| + |unmatched looped|
        # implement exact DP for small n? use weighted matching transformation: double vertices?
    # Exact DP / brute force for n<=? use max weight matching with loop handling: looped vertex as dummy leaf
    H2=nx.Graph()
    H2.add_nodes_from(range(len(star)))
    dummy=len(star); H2.add_node(dummy)
    for a in range(len(star)):
        if G.has_edge(a,a):
            H2.add_edge(a,dummy,weight=1)
        for b in range(a+1,len(star)):
            if G.has_edge(a,b):
                H2.add_edge(a,b,weight=2)
    # But multiple loops share dummy; only one can use dummy. Need one dummy per looped vertex? Actually loop covers its vertex independently, and true matching uses distinct vertices. We can simply compute max over true matching M: 2|M| + #looped vertices not covered by M.
    # Use networkx max_weight_matching with modified weights? For each looped vertex, add a private dummy with weight -1? Let's use exact subset DP on true edges for n up to 29 maybe 2^29 too big; networkx with gadget: create for each looped vertex a private dummy connected weight 1; then matching uses dummy or true edges alternatively.
    H3=nx.Graph()
    for a in range(len(star)):
        H3.add_node(a)
    loops=[a for a in range(len(star)) if G.has_edge(a,a)]
    for a in loops:
        d=('d',a); H3.add_node(d); H3.add_edge(a,d,weight=1)
    for a in range(len(star)):
        for b in range(a+1,len(star)):
            if G.has_edge(a,b):
                H3.add_edge(a,b,weight=2)
    if H3.number_of_edges()==0:
        cover=0
    else:
        M=nx.max_weight_matching(H3,maxcardinality=False)
        cover=sum(H3[a][b]['weight'] for a,b in M)
    return cover < m-1, cover, len(star)

print('Testing negative-pair complement matching obstruction on all 320 wild shapes:')
cnt=Counter()
obstructed=[]
for r,X in rows:
    obs,cover,total=negpair_obstructed(X)
    cnt[(r['m'],obs)]+=1
    if obs: obstructed.append((r,X,cover))
print('obstructed count:', len(obstructed), 'of', len(rows))
for m in sorted(Counter(r['m'] for r,X in rows)):
    print(' m',m,'total',sum(1 for r,X in rows if r['m']==m),'obstructed',cnt[(m,True)],'not',cnt[(m,False)])

# show which minimal m=13 / m=17 are obstructed
print('\nminimal-ish m=13 shapes:')
for r,X in rows:
    if r['m']==13:
        print(negpair_obstructed(X))

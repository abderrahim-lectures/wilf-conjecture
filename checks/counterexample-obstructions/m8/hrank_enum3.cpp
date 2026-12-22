// Exhaustive (H-rank) check over all antichains in the poset of words of rank<=3 in N^4 (34 nonzero words).
#include <cassert>
#include <bits/stdc++.h>
using namespace std;
typedef array<int,4> W4;
static vector<W4> words;
static int n;
static vector<int> supRank; // |supp|, |x|
static vector<vector<int>> divs; // proper divisor indices (nonzero words, plus 0 handled)
static vector<W4> allzero;
int main(){
    for(int a=0;a<=3;a++)for(int b=0;b<=3;b++)for(int c=0;c<=3;c++)for(int d=0;d<=3;d++){
        int s=a+b+c+d; if(s>=1 && s<=3) words.push_back({a,b,c,d});
    }
    n=words.size(); assert(n==34);
    auto le=[](const W4&a,const W4&b){ for(int i=0;i<4;i++) if(a[i]>b[i]) return false; return true; };
    // poset comparisons: comp[i][j] = 1 if words[i] < words[j] (strict)
    vector<vector<char>> lt(n, vector<char>(n,0));
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(i!=j && le(words[i],words[j])) lt[i][j]=1;
    // compute (H-rank) for an antichain given as vector<int>
    auto eval=[&](const vector<int>& A)->long long{
        // rhs = sum over y in N(A) of max_{x in A, y<x} (|x|-|y|)
        // y ranges over proper divisors of elements of A (including 0)
        map<W4,int> b;
        long long lhs=0;
        for(int xi: A){
            W4 x=words[xi]; int t=0; for(int c=0;c<4;c++) if(x[c]>0) t++;
            lhs += max(0,t-1);
            for(int a=0;a<=x[0];a++)for(int bb=0;bb<=x[1];bb++)for(int c=0;c<=x[2];c++)for(int d=0;d<=x[3];d++){
                W4 y={a,bb,c,d}; if(y==x) continue;
                int d2=(x[0]-a)+(x[1]-bb)+(x[2]-c)+(x[3]-d);
                auto it=b.find(y); if(it==b.end()) b[y]=max(1,d2); else it->second=max(it->second,d2);
            }
        }
        long long rhs=0; for(auto &kv:b) rhs+=kv.second;
        return lhs-rhs;
    };
    // recursive antichain enumeration: standard: process elements in order; track forbidden (comparable) set
    long long cnt=0; long long worst=LLONG_MIN; vector<int> worstA;
    vector<int> cur;
    // To reduce search: for each element i, either exclude or include (if not forbidden)
    // order by increasing rank so that when we include i, all smaller elements decided; forbidden = elements comparable to included
    // use bitset masks (n=34 fits in uint64)
    vector<uint64_t> compmask(n,0);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j && (lt[i][j]||lt[j][i])) compmask[i] |= (1ULL<<j);
    function<void(int,uint64_t)> rec = [&](int i, uint64_t forbidden){
        if(i==n){
            cnt++;
            long long v=eval(cur);
            if(v>worst){ worst=v; worstA=cur; }
            return;
        }
        // exclude i
        rec(i+1, forbidden);
        // include i if not forbidden
        if(!((forbidden>>i)&1)){ cur.push_back(i); rec(i+1, forbidden | compmask[i]); cur.pop_back(); }
    };
    rec(0,0);
    printf("antichains in rank<=3 poset: %lld, worst lhs-rhs = %lld, |A|=%zu\n", cnt, worst, worstA.size());
    for(int i: worstA) printf(" (%d,%d,%d,%d)", words[i][0],words[i][1],words[i][2],words[i][3]);
    printf("\n");
    return 0;
}

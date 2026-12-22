#include <cassert>
// exhaustive (H-rank) check over all subsets of the rank-3 layer (20 words) and rank<=4 small boxes.
#include <bits/stdc++.h>
using namespace std;
typedef array<int,4> W4;
int main(){
    // rank-3 words
    vector<W4> R3;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)for(int d=0;d<4;d++) if(a+b+c+d==3) R3.push_back({a,b,c,d});
    int n=R3.size(); assert(n==20);
    // all proper divisors (y<x) of each word in R3 (within box [0,3]^4)
    vector<vector<W4>> divs(n);
    for(int i=0;i<n;i++){
        W4 x=R3[i];
        for(int a=0;a<=x[0];a++)for(int b=0;b<=x[1];b++)for(int c=0;c<=x[2];c++)for(int d=0;d<=x[3];d++){
            W4 y={a,b,c,d}; if(y!=x) divs[i].push_back(y);
        }
    }
    long long worst=LLONG_MIN; unsigned worstmask=0;
    // iterate all nonempty subsets
    for(unsigned mask=1; mask<(1u<<n); mask++){
        map<W4,int> b;
        long long lhs=0;
        for(int i=0;i<n;i++) if(mask>>i&1){
            W4 x=R3[i]; int t=0; for(int c=0;c<4;c++) if(x[c]>0) t++;
            lhs += max(0,t-1);
            for(auto &y: divs[i]){
                int d2 = (x[0]-y[0])+(x[1]-y[1])+(x[2]-y[2])+(x[3]-y[3]);
                auto it=b.find(y); if(it==b.end()) b[y]=max(1,d2); else it->second=max(it->second,d2);
            }
        }
        long long rhs=0; for(auto &kv:b) rhs += kv.second;
        long long v=lhs-rhs;
        if(v>worst){ worst=v; worstmask=mask; }
    }
    printf("rank-3 layer all 2^20-1 subsets: worst lhs-rhs = %lld (mask %u)\n", worst, worstmask);
    // rank-4 layer
    vector<W4> R4;
    for(int a=0;a<5;a++)for(int b=0;b<5;b++)for(int c=0;c<5;c++)for(int d=0;d<5;d++) if(a+b+c+d==4) R4.push_back({a,b,c,d});
    int n4=R4.size(); printf("n4=%d\n",n4);
    // random subsets of rank-4 layer (2^35 too many)
    mt19937 rng(12345);
    long long worst4=LLONG_MIN;
    for(int tr=0; tr<20000; tr++){
        unsigned long long mask = ((unsigned long long)rng()<<32) ^ rng();
        map<W4,int> b; long long lhs=0;
        for(int i=0;i<n4;i++) if(mask>>i&1){
            W4 x=R4[i]; int t=0; for(int c=0;c<4;c++) if(x[c]>0) t++;
            lhs += max(0,t-1);
            for(int a=0;a<=x[0];a++)for(int bb=0;bb<=x[1];bb++)for(int c=0;c<=x[2];c++)for(int d=0;d<=x[3];d++){
                W4 y={a,bb,c,d}; if(y==x) continue;
                int d2=(x[0]-a)+(x[1]-bb)+(x[2]-c)+(x[3]-d);
                auto it=b.find(y); if(it==b.end()) b[y]=max(1,d2); else it->second=max(it->second,d2);
            }
        }
        long long rhs=0; for(auto &kv:b) rhs+=kv.second;
        worst4=max(worst4,lhs-rhs);
    }
    printf("rank-4 layer 20000 random subsets: worst lhs-rhs = %lld\n", worst4);
    return 0;
}

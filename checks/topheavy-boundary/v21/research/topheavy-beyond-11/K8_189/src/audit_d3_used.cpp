// Independent brute-force check of selected exact D3(m,L) table entries.
// D3(m,L) = max #distinct triple sums < L over m-subsets of {0,...,L-1}.
// Exact integer bitmask arithmetic; no floating point.
#include <bits/stdc++.h>
using namespace std;
int m_; int L_; int best_;
int Y[8];
inline int count_mask(){
    uint64_t mask=0;
    for(int a=0;a<m_;a++) for(int b=a;b<m_;b++) for(int c=b;c<m_;c++){
        int s=Y[a]+Y[b]+Y[c];
        if(s<L_) mask |= (1ULL<<s);
    }
    return __builtin_popcountll(mask);
}
void rec(int pos,int start){
    if(pos==m_){ int c=count_mask(); if(c>best_) best_=c; return; }
    int maxv=L_-(m_-pos);
    for(int v=start; v<=maxv; v++){ Y[pos]=v; rec(pos+1,v+1); }
}
int D3(int m,int L){
    if(L<=0||m<=0) return 0;
    if(m>L) m=L;
    m_=m; L_=L; best_=0;
    rec(0,0);
    return best_;
}
int main(int argc,char**argv){
    // args: mode (m4all | m5all | one m L)
    if(argc>=2 && string(argv[1])=="one"){
        int m=atoi(argv[2]), L=atoi(argv[3]);
        printf("%d %d %d\n", m, L, D3(m,L));
    } else if(argc>=2 && string(argv[1])=="m4all"){
        for(int m=1;m<=4;m++) for(int L=1;L<=42;L++) printf("%d %d %d\n",m,L,D3(m,L));
    } else if(argc>=2 && string(argv[1])=="m5all"){
        for(int L=1;L<=51;L++) printf("5 %d %d\n",L,D3(5,L));
    } else if(argc>=2 && string(argv[1])=="m6sel"){
        int Ls[]={27,30,35,40,45,50,55,60};
        for(int L: Ls) printf("6 %d %d\n",L,D3(6,L));
    }
    return 0;
}

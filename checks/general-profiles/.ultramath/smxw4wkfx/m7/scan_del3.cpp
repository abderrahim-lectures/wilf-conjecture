#include <bits/stdc++.h>
using namespace std; using ll=long long;
ll combll(int n,int k){if(k<0||k>n)return 0; ll r=1; for(int i=0;i<k;i++) r=r*(n-i)/(i+1); return r;}
ll Phi(int q,int n){ return (ll)n*n - combll(n+q-2,q-1); }
const int INF=1e9;
// compute Apéry minima for gens A and conductor c (tail >=c), return W0,G,n,L,pq, valid
struct R{bool ok; int n; ll W0,G,L,pq;};
R calc(vector<int> gens,int c,int q,int m,int rho){
    vector<int> d(m,INF); d[0]=0;
    // Bellman-Ford/Dijkstra simple
    priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> pq;
    pq.push({0,0});
    while(!pq.empty()){auto [dd,u]=pq.top();pq.pop(); if(dd!=d[u])continue;
        for(int g:gens){int v=(u+g)%m; int nd=dd+g; if(nd<d[v]&&nd<c+m){d[v]=nd;pq.push({nd,v});}}
    }
    int mx=0;
    for(int r=0;r<m;r++){int tail=c+((r-c%m+m)%m); if(tail<d[r])d[r]=tail; mx=max(mx,d[r]);}
    if(mx!=c+m-1) return {false};
    if(d[(c-1)%m]<=c-1) return {false};
    auto inS=[&](int x){return x>=0 && d[x%m]<=x;};
    vector<int> P;
    for(int x=m;x<c+m;x++){ if(!inS(x))continue; bool prim=true; for(int a=m;a<=x/2;a++) if(inS(a)&&inS(x-a)){prim=false;break;} if(prim)P.push_back(x);}
    int n=0,pqcnt=0; for(int p:P){ if(p<c)n++; else pqcnt++; }
    vector<ll> alpha(q+1,0);
    for(int r=0;r<m;r++){int x=d[r]; if(x==0){alpha[0]++;continue;} int j=(x+rho)/m; if(j<=q-1)alpha[j]++; else if(j==q){ if(!binary_search(P.begin(),P.end(),x)) alpha[q]++; } else return {false};}
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll dq=0; for(int i=0;i<=q;i++)dq+=alpha[i];
    ll W0=(ll)n*L-(ll)q*dq+rho;
    return {true,n,W0,W0-Phi(q,n),L,pqcnt};
}
int main(int argc,char**argv){
    int q=atoi(argv[1]), M=atoi(argv[2]);
    ll worst=1e18; int wm=0,wr=0,wt=0,wn=0; ll worstdiff=0;
    ll fail=0,total=0;
    for(int m=3;m<=M;m++) for(int rho=0;rho<m;rho++){
        int c=q*m-rho;
        for(int t=1;t<=m-rho-1;t++){
            int x=m+t;
            auto S=calc({m,x,x+1},c,q,m,rho);
            if(!S.ok||S.n!=3) continue;
            // ensure Pcap exactly {m,x,x+1}: calc doesn't check; check not needed for testing? require P contains m,x,x+1 and n=3 implies yes if x,x+1 primitive; could be others? n=3 and P contains m,x,x+1 -> yes
            total++;
            ll bestd=-1e18;
            for(int del=0;del<2;del++){
                int a= del==0? x : x+1;
                int b= del==0? x+1 : x;
                auto T=calc({m,b},c,q,m,rho);
                if(!T.ok||T.n!=2) continue;
                ll dG=S.G-T.G; // want >=0
                if(dG>bestd) bestd=dG;
            }
            if(bestd==-1e18) continue;
            if(bestd<0){ fail++; if(bestd<worst){worst=bestd;wm=m;wr=rho;wt=t;wn=S.n;} }
        }
    }
    printf("q=%d M=%d total=%lld fail=%lld worstdG=%lld at m=%d rho=%d t=%d n=%d\n",q,M,total,fail,(long long)worst,wm,wr,wt,wn);
}

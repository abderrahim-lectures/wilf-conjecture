#include <bits/stdc++.h>
using namespace std; using ll=long long;
ll combll(int n,int k){if(k<0||k>n)return 0; ll r=1; for(int i=0;i<k;i++) r=r*(n-i)/(i+1); return r;}
ll Phi(int q,int n){ return (ll)n*n - combll(n+q-2,q-1); }
const int INF=1e9;
struct R{bool ok; int n; ll W0,G; vector<int> P;};
R calc(vector<int> gens,int c,int q,int m,int rho){
    vector<int> d(m,INF); d[0]=0;
    priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> pq; pq.push({0,0});
    while(!pq.empty()){auto [dd,u]=pq.top();pq.pop(); if(dd!=d[u])continue;
        for(int g:gens){int v=(u+g)%m; int nd=dd+g; if(nd<d[v]&&nd<c+m){d[v]=nd;pq.push({nd,v});}}}
    for(int r=0;r<m;r++){int tail=c+((r-c%m+m)%m); if(tail<d[r])d[r]=tail;}
    if(d[(c-1)%m]<=c-1) return {false};
    auto inS=[&](int x){return x>=0 && d[x%m]<=x;};
    vector<int> P;
    for(int x=m;x<c+m;x++){ if(!inS(x))continue; bool prim=true; for(int g:gens) if(x-g>=m && inS(x-g)){prim=false;break;} if(prim)P.push_back(x);}
    int n=0,pqcnt=0; for(int p:P){ if(p<c)n++; else pqcnt++; }
    vector<ll> alpha(q+1,0);
    for(int r=0;r<m;r++){int x=d[r]; if(x==0){alpha[0]++;continue;} int j=(x+rho)/m; if(j<=q-1)alpha[j]++; else if(j==q){ if(!binary_search(P.begin(),P.end(),x)) alpha[q]++; } else return {false};}
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll dq=0; for(int i=0;i<=q;i++)dq+=alpha[i];
    ll W0=(ll)n*L-(ll)q*dq+rho;
    return {true,n,W0,W0-Phi(q,n),P};
}
int main(int argc,char**argv){
    int trials=atoi(argv[1]); unsigned seed=argc>2?atoi(argv[2]):1; mt19937 rng(seed);
    map<int,pair<ll,array<int,5>>> worst; // q -> min dG
    ll valid=0;
    for(int t=0;t<trials;t++){
        int q=4+rng()%7; int m=5+rng()%300; int rho=rng()%m; int c=q*m-rho;
        int a=m+1+rng()%(c-m-1); int b=a+1+rng()%(c-a); if(b>=c) continue;
        auto S=calc({m,a,b},c,q,m,rho); if(!S.ok||S.n!=3) continue;
        // check Pcap exactly m,a,b
        vector<int> Pc; for(int p:S.P) if(p<c)Pc.push_back(p);
        if(Pc.size()!=3||Pc[0]!=m||Pc[1]!=a||Pc[2]!=b) continue;
        valid++;
        int maxlev=-1; for(int p:{a,b}) maxlev=max(maxlev,(p+rho)/m);
        ll bestd=-1e18;
        for(int del=0;del<2;del++){ int gg=del?b:a; if((gg+rho)/m!=maxlev) continue; int other=del?a:b;
            auto T=calc({m,other},c,q,m,rho); if(!T.ok||T.n!=2) continue;
            bestd=max(bestd,S.G-T.G);
        }
        if(bestd==-1e18) continue;
        auto it=worst.find(q); if(it==worst.end()||bestd<it->second.first) worst[q]={bestd,{m,rho,a,b,0}};
    }
    cout<<"valid "<<valid<<"\n";
    for(auto &[q,v]:worst) cout<<"q="<<q<<" min_dG="<<v.first<<" m="<<v.second[0]<<" rho="<<v.second[1]<<" a="<<v.second[2]<<" b="<<v.second[3]<<"\n";
}

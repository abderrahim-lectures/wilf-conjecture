#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

struct Inv {
    int m,c,q,rho,n,pq,L,Lp,e;
    ll W0,W0r,W;
    vector<int> w,P,p;
};

static vector<int> apery_dijkstra(const vector<int>& gens, int c_tail){
    int m=gens[0];
    const int INF=INT_MAX/4;
    vector<int> dist(m,INF); dist[0]=0;
    priority_queue<pair<int,int>, vector<pair<int,int>>, greater<pair<int,int>>> pq;
    pq.push({0,0});
    vector<int> steps;
    for(int g:gens) if(g%m!=0) steps.push_back(g);
    sort(steps.begin(),steps.end()); steps.erase(unique(steps.begin(),steps.end()),steps.end());
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        for(int g:steps){ int nr=(r+g)%m; int nd=d+g; if(nd<dist[nr]){dist[nr]=nd; pq.push({nd,nr});} }
    }
    for(int r=0;r<m;r++){ int wt=c_tail + ((r - c_tail)%m + m)%m; if(wt<dist[r]) dist[r]=wt; }
    return dist;
}

static Inv invariants_fast(const vector<int>& gens_in, int c_tail){
    vector<int> gens=gens_in; sort(gens.begin(),gens.end()); gens.erase(unique(gens.begin(),gens.end()),gens.end());
    int m=gens[0];
    vector<int> w=apery_dijkstra(gens,c_tail);
    Inv S; S.m=m; S.w=w;
    int maxw=*max_element(w.begin(),w.end());
    int c=maxw-m+1; int q=(c+m-1)/m; int rho=q*m-c;
    S.c=c;S.q=q;S.rho=rho;
    vector<char> has(maxw+1,0);
    for(int x:w) has[x]=1;
    auto inS=[&](int y)->bool{
        if(y<0) return false;
        if(y==0) return true;
        return y>=w[y%m];
    };
    auto is_dec_apery=[&](int x)->bool{
        if(x==0||x==m) return false;
        if(x-m>0 && inS(x-m)) return true;
        // pair w[a]+w[b]=x, a,b nonzero residues
        for(int a=1;a<m;a++){
            int u=w[a];
            if(u>=x) continue;
            int v=x-u;
            if(v>0 && v<=maxw && has[v]) return true;
        }
        return false;
    };
    vector<int> P; P.push_back(m);
    // candidates below c are gens
    for(int g:gens){
        if(g==m||g>=c) continue;
        if(w[g%m]!=g) continue; // not Apéry -> decomposable
        if(!is_dec_apery(g)) P.push_back(g);
    }
    // candidates in [c,c+m)
    for(int r=1;r<m;r++){
        int x=w[r];
        if(x>=c && x<c+m){
            if(!is_dec_apery(x)) P.push_back(x);
        }
    }
    sort(P.begin(),P.end()); P.erase(unique(P.begin(),P.end()),P.end());
    S.P=P; S.e=P.size();
    ll L=0;
    for(int r=0;r<m;r++){ int wr=w[r]; if(wr<c) L += (c-1-wr)/m + 1; }
    S.L=(int)L;
    int n=0,pq=0; vector<int> pj(max(0,q-1),0);
    for(int x:P){
        if(x<c){ n++; int lev=(x+rho)/m; if(lev>=1&&lev<=q-1) pj[lev-1]++; }
        else if(x<c+m) pq++;
    }
    S.n=n; S.pq=pq; S.p=pj;
    int Lp=0; for(int j=0;j<q-1;j++) Lp += j*pj[j];
    S.Lp=Lp;
    S.W0=(ll)n*L - (ll)q*(m-pq) + rho;
    S.W0r=(ll)n*L - (ll)q*(m-pq);
    S.W=(ll)S.e*L - c;
    return S;
}

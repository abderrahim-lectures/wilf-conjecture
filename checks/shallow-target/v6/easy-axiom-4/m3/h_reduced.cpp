// Exact scan of the eta=1 reduction for restricted H (member m3, swarm smxyihfw5).
// For every valid Kunz vector k with length m, max k_r <= Q:
//   e=m-s, u=#{r: k_r=1}, G=sum k, c=max w-m+1, ell=c-G, W=e*ell-c,
//   Hm(eta=1)=(e+1)+2W-(e-1)ell.
// If e<m and u>s there exists an eta=1 proper S-ideal with r<e (batch lemma);
// check Hm>=2 (and Hm>=0).  Record minima and witnesses.  All integer.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int m,Q;
vector<int> kk;
ll nsg=0, ncond=0, viol2=0, viol0=0, condWneg=0;
ll minHm=LLONG_MAX, minHmWpos=LLONG_MAX;
vector<string> ex;
void process(){
    ll e=0,s=0,u=0,G=0;
    for(int r=1;r<m;r++){ G+=kk[r]; if(kk[r]==1) u++; }
    // e = 1 + number of primitive Apéry elements; compute via decomposability
    vector<ll> w(m,0);
    for(int r=1;r<m;r++) w[r]=(ll)kk[r]*m+r;
    ll M=*max_element(w.begin(),w.end());
    ll c=M-m+1;
    ll ell=c-G;
    vector<char> dec(m,0);
    for(int a=1;a<m;a++) for(int b=1;b<m;b++){
        ll ss=w[a]+w[b]; int r=ss%m; if(w[r]==ss) dec[r]=1;
    }
    e=1; for(int r=1;r<m;r++) if(!dec[r]) e++;
    s=m-e;
    ll W=e*ell-c;
    ll Hm=e+1+2*W-(e-1)*ell;
    if(e<m && u>s){
        ncond++;
        if(W<0) condWneg++;
        if(Hm<minHm) minHm=Hm;
        if(W>=0 && Hm<minHmWpos) minHmWpos=Hm;
        if(Hm<2){
            viol2++;
            if(ex.size()<10){
                stringstream ss; ss<<"VIOL2 m="<<m<<" Q="<<Q<<" k=[";
                for(int i=0;i<m;i++){if(i)ss<<",";ss<<kk[i];}
                ss<<"] e="<<e<<" s="<<s<<" u="<<u<<" G="<<G<<" c="<<c<<" ell="<<ell<<" W="<<W<<" Hm="<<Hm;
                ex.push_back(ss.str());
            }
        }
        if(W>=0 && Hm<2){ if(ex.size()<20){stringstream ss; ss<<"VIOL2W m="<<m<<" k="<<kk[0]; for(int i=1;i<m;i++)ss<<","<<kk[i]; ss<<" Hm="<<Hm<<" W="<<W; ex.push_back(ss.str());} }
        if(Hm<0) viol0++;
    }
    nsg++;
}
void dfs(int t){
    if(t==m){ process(); return; }
    for(int val=1; val<=Q; val++){
        kk[t]=val; bool ok=true;
        for(int a=1;a<t && ok;a++){
            int b=(t-a)%m; if(b==0||b>=t) continue;
            int carry=(a+b>=m)?1:0;
            if(kk[t]>kk[a]+kk[b]+carry) ok=false;
        }
        if(!ok) continue;
        for(int b=1;b<=t && ok;b++){
            int r=(t+b)%m; if(r==0||r>=t) continue;
            int carry=(t+b>=m)?1:0;
            if(kk[r]>kk[t]+kk[b]+carry) ok=false;
        }
        if(!ok) continue;
        dfs(t+1);
    }
    kk[t]=0;
}
int main(int argc,char**argv){
    if(argc<3){cerr<<"usage: h_reduced m Q\n";return 1;}
    m=atoi(argv[1]); Q=atoi(argv[2]);
    kk.assign(m,0);
    dfs(1);
    cout<<"HRED m="<<m<<" Q="<<Q<<" semigroups="<<nsg<<" cond(u>s,e<m)="<<ncond
        <<" condWneg="<<condWneg<<" minHm="<<minHm<<" minHmWpos="<<minHmWpos
        <<" viol2="<<viol2<<" viol0="<<viol0<<"\n";
    for(auto&s:ex) cout<<s<<"\n";
    return 0;
}

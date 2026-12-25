#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int M,Q;
vector<int> k;
map<tuple<int,int,int,int,int,int,ll,ll,ll,ll,ll,ll>, ll> sigcnt;
map<tuple<int,int,int,int,int,int,ll,ll,ll,ll,ll,ll>, vector<vector<int>>> samples;
ll total_sg=0,total_unres=0;

void process(){
    int m=M;
    vector<ll> w(m);
    for(int i=1;i<m;i++) w[i]=(ll)k[i]*m+i;
    ll maxw=*max_element(w.begin(),w.end());
    ll c=maxw-m+1;
    int q=0; for(int i=1;i<m;i++) q=max(q,k[i]);
    int rmax=0; for(int i=1;i<m;i++) if(k[i]==q) rmax=i;
    ll rho=(ll)q*m-c;
    vector<char> dec(m,0);
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){ ll v=w[a]+w[b]; int r=v%m; if(r && w[r]==v) dec[r]=1; }
    int s=0; for(int i=1;i<m;i++) s+=dec[i];
    int e=m-s;
    ll g=0; for(int i=1;i<m;i++) g+=k[i];
    ll ell=c-g;
    ll W=(ll)e*ell-c;
    total_sg++;
    ll req=(e<m)?1:0;
    for(int r=2;r<e;r++){
        ll N=m-r;
        ll eta=max(1LL, (N + e-2)/(e-1)); // ceil(N/(e-1))
        while(true){
            ll F=0;
            for(int x=1;x<m;x++) F += eta / k[x];
            if(F>=N) break;
            eta++;
        }
        ll kk=e-r;
        ll need=max(0LL, kk+1+eta-ell);
        ll Phi=2*W-kk*ell+(ll)(e+r)*eta+(ll)(e+r-2)*need-4*(e-1);
        if(Phi<req){
            total_unres++;
            auto key=make_tuple(m,e,s,r,q,(int)rho,ell,W,g,eta,need,Phi);
            sigcnt[key]++;
            if(samples[key].size()<3) samples[key].push_back(k);
        }
    }
}
void dfs(int t){
    if(t==M){ process(); return; }
    for(int v=1;v<=Q;v++){
        k[t]=v; bool ok=true;
        for(int a=1;a<t && ok;a++){
            int b=(t-a)%M;
            if(b==0 || b>=t) continue;
            int carry=(a+b>=M)?1:0;
            if(k[t] > k[a]+k[b]+carry) ok=false;
        }
        for(int b=1;b<=t && ok;b++){
            int r=(t+b)%M;
            if(r==0 || r>=t) continue;
            int carry=(t+b>=M)?1:0;
            if(k[r] > k[t]+k[b]+carry) ok=false;
        }
        if(ok) dfs(t+1);
    }
    k[t]=0;
}
int main(int argc,char**argv){
    int mlo=atoi(argv[1]), mhi=atoi(argv[2]), qq=atoi(argv[3]);
    Q=qq;
    for(M=mlo;M<=mhi;M++){
        k.assign(M,0);
        total_sg=total_unres=0;
        sigcnt.clear(); samples.clear();
        dfs(1);
        cout<<"M="<<M<<" Q="<<Q<<" semigroups="<<total_sg<<" unres="<<total_unres<<"\n";
        for(auto &kv:sigcnt){
            auto [m,e,s,r,q,rho,ell,W,g,eta,need,Phi]=kv.first;
            cout<<"  sig m="<<m<<" e="<<e<<" s="<<s<<" r="<<r<<" q="<<q<<" rho="<<rho
                <<" ell="<<ell<<" W="<<W<<" g="<<g<<" eta="<<eta<<" need="<<need<<" Phi="<<Phi
                <<" cnt="<<kv.second<<" ex=";
            auto &v=samples[kv.first][0];
            cout<<"["; for(int i=0;i<m;i++){ if(i)cout<<","; cout<<v[i]; } cout<<"]\n";
        }
    }
}

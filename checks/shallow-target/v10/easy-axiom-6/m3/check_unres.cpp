#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int M,Q;
vector<int> k;
ll total_unres=0, eta1_cases=0, eta2_nonexist=0, eta2_exist=0, bad_next=0, eta_gt2=0;
ll bad_examples=0;
map<string,ll> why;
void process(){
    int m=M;
    vector<ll> w(m);
    for(int i=1;i<m;i++) w[i]=(ll)k[i]*m+i;
    ll maxw=*max_element(w.begin(),w.end());
    ll c=maxw-m+1;
    int q=0; for(int i=1;i<m;i++) q=max(q,k[i]);
    ll rho=(ll)q*m-c;
    vector<char> dec(m,0);
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){ ll v=w[a]+w[b]; int r=v%m; if(r && w[r]==v) dec[r]=1; }
    int s=0; for(int i=1;i<m;i++) s+=dec[i];
    int e=m-s;
    ll g=0; for(int i=1;i<m;i++) g+=k[i];
    ll ell=c-g;
    ll W=(ll)e*ell-c;
    int u=0,t2=0; for(int i=1;i<m;i++){ if(k[i]==1)u++; if(k[i]==2)t2++; }
    for(int r=2;r<e;r++){
        ll N=m-r;
        ll eta=max(1LL,(N+e-2)/(e-1));
        while(true){ ll F=0; for(int x=1;x<m;x++) F+=eta/k[x]; if(F>=N)break; eta++; }
        auto compute=[&](ll et)->ll{
            ll kk=e-r;
            ll need=max(0LL,kk+1+et-ell);
            return 2*W-kk*ell+(ll)(e+r)*et+(ll)(e+r-2)*need-4*(e-1);
        };
        ll Phi=compute(eta);
        if(Phi<0){
            total_unres++;
            if(eta==1){
                eta1_cases++;
                // eta=1 exists only if N<=N_I? max r? for eta=1 classification m-r=A(L0)<=u
                ll Phinext=compute(2);
                if(N>u){ why["eta1_N_gt_u"]++; }
                else { why["eta1_exists_possible"]++;
                    if(Phinext<0 && bad_examples<10){ cout<<"BAD eta1 next<0 m="<<m<<" k=[";for(int i=0;i<m;i++){if(i)cout<<",";cout<<k[i];}cout<<"] e="<<e<<" r="<<r<<" N="<<N<<" u="<<u<<" Phi="<<Phi<<" Phi2="<<Phinext<<"\n"; bad_examples++; }
                }
            } else if(eta==2){
                ll maxN2=max(2LL*u,(ll)u+t2);
                ll Phinext=compute(3);
                if(N>maxN2){ eta2_nonexist++; why["eta2_N_gt_max"]++;
                    if(Phinext<0 && bad_examples<10){ cout<<"BAD eta2 nonexist next<0 m="<<m<<" k=[";for(int i=0;i<m;i++){if(i)cout<<",";cout<<k[i];}cout<<"] e="<<e<<" r="<<r<<" N="<<N<<" u="<<u<<" t2="<<t2<<" Phi="<<Phi<<" Phi3="<<Phinext<<"\n"; bad_examples++; }
                } else { eta2_exist++; why["eta2_possible"]++;
                    if(bad_examples<20){ cout<<"ETA2POSS m="<<m<<" k=[";for(int i=0;i<m;i++){if(i)cout<<",";cout<<k[i];}cout<<"] e="<<e<<" s="<<s<<" r="<<r<<" N="<<N<<" u="<<u<<" t2="<<t2<<" q="<<q<<" rho="<<rho<<" ell="<<ell<<" Phi="<<Phi<<" Phi3="<<Phinext<<"\n"; bad_examples++; }
                }
            } else { eta_gt2++; why["eta_gt2"]++; if(bad_examples<10){ cout<<"ETAGT2 m="<<m<<" eta="<<eta<<" Phi="<<Phi<<" k=[";for(int i=0;i<m;i++){if(i)cout<<",";cout<<k[i];}cout<<"]\n"; bad_examples++; }}
        }
    }
}
void dfs(int t){
    if(t==M){ process(); return; }
    for(int v=1;v<=Q;v++){
        k[t]=v; bool ok=true;
        for(int a=1;a<t&&ok;a++){int b=(t-a)%M; if(b==0||b>=t)continue; int carry=(a+b>=M); if(k[t]>k[a]+k[b]+carry)ok=false;}
        for(int b=1;b<=t&&ok;b++){int r=(t+b)%M; if(r==0||r>=t)continue; int carry=(t+b>=M); if(k[r]>k[t]+k[b]+carry)ok=false;}
        if(ok)dfs(t+1);
    }
    k[t]=0;
}
int main(int argc,char**argv){
    int mlo=atoi(argv[1]),mhi=atoi(argv[2]);Q=atoi(argv[3]);
    for(M=mlo;M<=mhi;M++){
        k.assign(M,0); total_unres=eta1_cases=eta2_nonexist=eta2_exist=bad_next=eta_gt2=0; bad_examples=0; why.clear();
        dfs(1);
        cout<<"M="<<M<<" Q="<<Q<<" fresh="<<total_unres<<" eta1="<<eta1_cases<<" eta2none="<<eta2_nonexist<<" eta2poss="<<eta2_exist<<" etagt2="<<eta_gt2<<" bad="<<bad_next<<"\n";
        for(auto&kv:why) cout<<"   "<<kv.first<<":"<<kv.second<<"\n";
    }
}

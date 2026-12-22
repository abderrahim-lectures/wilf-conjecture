#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Q,N,B,D;
int W[8];
ll eval_rec(int idx,int rem,int s,int A){
    if(idx==B-1){int s2=s+rem*W[idx]; int J=(s2+A)/D; if(J<=Q&&J>=2) return (ll)(N*(Q-J)-Q); return 0;}
    ll t=0; for(int c=0;c<=rem;c++) t+=eval_rec(idx+1,rem-c,s+c*W[idx],A); return t;
}
int main(int argc,char**argv){
    Q=atoi(argv[1]); N=atoi(argv[2]); D=atoi(argv[3]);
    B=N-1;
    vector<int> u(B);
    for(int i=0;i<B;i++) u[i]=atoi(argv[4+i]);
    ll best=LLONG_MAX; int bA=0; vector<int> bestW;
    // recursive enumeration of W_i in their intervals
    vector<int> lo(B), hi(B);
    function<void(int,int)> rec=[&](int idx,int A){
        if(idx==B){
            int Lp=0; for(int i=0;i<B;i++) Lp += u[i]-1;
            ll val=(ll)N*(N-1)*(Q-1)-(ll)N*Lp;
            for(int r=2;r<=Q;r++) val += eval_rec(0,r,0,A);
            if(val<best){best=val;bA=A;bestW.assign(W,W+B);}
            return;
        }
        for(int w=lo[idx]; w<=hi[idx]; w++){ W[idx]=w; rec(idx+1,A); }
    };
    for(int A=0;A<D;A++){
        bool ok=true;
        for(int i=0;i<B;i++){
            if(u[i]==1){lo[i]=D+1; hi[i]=2*D-A-1;}
            else {lo[i]=u[i]*D-A; hi[i]=(u[i]+1)*D-A-1;}
            lo[i]=max(lo[i],1); hi[i]=min(hi[i],Q*D-1);
            if(lo[i]>hi[i]) ok=false;
        }
        if(!ok) continue;
        rec(0,A);
    }
    cout<<"q="<<Q<<" n="<<N<<" prof=";
    for(int x:u) cout<<x<<","; cout<<" D="<<D<<" best="<<best<<" A="<<bA<<" W=";
    for(int x:bestW) cout<<x<<","; cout<<"\n";
}

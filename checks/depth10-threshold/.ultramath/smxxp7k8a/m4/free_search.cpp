#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

int Q,N,B,D;
int W[12];

// enumerate count vectors recursively
ll eval_rec(int idx, int rem, int s, int n, int q, int A) {
    // returns sum over completions of c_J
    if (idx == B-1) {
        int s2 = s + rem*W[idx];
        int J = (s2 + A)/D;
        if (J <= q && J >= 2) return (ll)(n*(q-J)-q);
        return 0;
    }
    ll tot=0;
    for (int cnt=0; cnt<=rem; cnt++) tot += eval_rec(idx+1, rem-cnt, s+cnt*W[idx], n,q,A);
    return tot;
}

ll eval_full(int q,int n,int A,const int* w, int &outLp) {
    for(int i=0;i<n-1;i++) W[i]=w[i];
    int u[12]; int Lp=0;
    for (int i=0;i<n-1;i++){
        int ui=(w[i]+A)/D;
        if (ui<1 || ui>q-1) return LLONG_MAX/4;
        if (ui==1 && w[i]<=D) return LLONG_MAX/4;
        u[i]=ui; Lp += ui-1;
    }
    outLp=Lp;
    ll val = (ll)n*(n-1)*(q-1) - (ll)n*Lp;
    for (int r=2;r<=q;r++) val += eval_rec(0,r,0,n,q,A);
    return val;
}

int main(int argc,char**argv){
    Q=atoi(argv[1]); N=atoi(argv[2]); D=atoi(argv[3]); int trials=atoi(argv[4]);
    B=N-1;
    mt19937_64 rng(12345 + Q*100 + N);
    ll best=LLONG_MAX; int bestA=0; vector<int> bestW;
    int outLp;
    auto consider=[&](int A, const vector<int>& w){
        ll v=eval_full(Q,N,A,w.data(),outLp);
        if (v<best){best=v;bestA=A;bestW=w;}
    };
    // beta line with alpha near 1: A=D-1? use A=D-1 exact approx, W = D+ beta_num if u=2
    for (int b=0;b<D;b++){
        vector<int> w(B, D + b); // w=1+beta, u=floor((D+b+D-1)/D)=2 for b>=1; b=0 gives u=1 invalid unless? check
        consider(D-1,w);
    }
    // random valid sampling: choose u_i in 2..q-1, then W_i such that floor((W+A)/D)=u_i -> W in [u_i*D-A, (u_i+1)*D-A-1]
    for (int t=0;t<trials;t++){
        int A = rng()%D;
        vector<int> w(B);
        bool ok=true;
        for (int i=0;i<B;i++){
            // bias towards u=2 or small u
            int ui;
            if (t%3==0) ui=2;
            else if (t%5==0) ui=min(Q-1, 2+(int)(rng()%3));
            else ui=2+(int)(rng()%(Q-2));
            int lo=ui*D - A;
            int hi=min((ui+1)*D - A -1, Q*D);
            if (lo>hi){ok=false;break;}
            w[i]=lo + (int)(rng()%(hi-lo+1));
        }
        if (ok) consider(A,w);
    }
    // local search from best and random starts
    for (int restart=0; restart<200; restart++){
        int A; vector<int> w(B);
        if (restart==0){A=bestA; w=bestW;}
        else {
            A=rng()%D; w.resize(B);
            for (int i=0;i<B;i++){
                int ui=2+(int)(rng()%(Q-2));
                int lo=ui*D-A, hi=(ui+1)*D-A-1;
                w[i]=lo+(int)(rng()%(hi-lo+1));
            }
            ll v=eval_full(Q,N,A,w.data(),outLp);
            if (v>=LLONG_MAX/8) continue;
        }
        ll cur=eval_full(Q,N,A,w.data(),outLp);
        bool improved=true;
        while(improved){
            improved=false;
            // try +/-1,2,5 on each W and A
            for (int i=0;i<B && !improved;i++){
                for (int d : {-2,-1,1,2,5,-5}){
                    int old=w[i]; w[i]+=d;
                    ll v=eval_full(Q,N,A,w.data(),outLp);
                    if (v<cur){cur=v; improved=true; if(cur<best){best=cur;bestA=A;bestW=w;} break;}
                    w[i]=old;
                }
            }
            for (int d : {-2,-1,1,2}){
                int oldA=A; A+=d; if(A<0||A>=D) {A=oldA; continue;}
                ll v=eval_full(Q,N,A,w.data(),outLp);
                if (v<cur){cur=v; improved=true; if(cur<best){best=cur;bestA=A;bestW=w;} break;}
                A=oldA;
            }
        }
    }
    sort(bestW.begin(),bestW.end());
    cout << "q="<<Q<<" n="<<N<<" D="<<D<<" best="<<best<<" A="<<bestA<<" W=[";
    for(size_t i=0;i<bestW.size();i++) cout<<bestW[i]<<(i+1<bestW.size()?",":"");
    cout<<"]\n";
    return 0;
}

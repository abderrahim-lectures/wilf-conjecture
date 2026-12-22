#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Q,N,S;
int D=1000; // denominator
// w vector levels-1, A delta numerator, B eps numerators
ll eval(const vector<int>& w, int A, const vector<int>& B){
    int L=0; for(int x:w) L+=x;
    ll tot=1LL*N*(N-1)*(Q-1) - 1LL*N*L;
    int s=w.size();
    function<void(int,int,int,int)> rec=[&](int idx,int r,int W,int esum){
        if(idx==s){
            if(r>=2){
                int E=(r-1)*A + esum;
                int e=E/D;
                int j=W+1+e;
                if(j<=Q) tot += 1LL*N*(Q-j)-Q;
            }
            return;
        }
        for(int nu=0; r+nu<=Q+1; nu++){
            int W2=W+nu*w[idx];
            if(W2>Q+2) break; // j>=W+1 so W>Q-1 never included
            rec(idx+1,r+nu,W2,esum+nu*B[idx]);
        }
    };
    rec(0,0,0,0);
    return tot;
}
int main(int argc,char**argv){
    Q=argc>1?atoi(argv[1]):10;
    N=argc>2?atoi(argv[2]):4;
    int trials=argc>3?atoi(argv[3]):20000;
    S=N-1;
    mt19937_64 rng(1234567+Q*100+N);
    ll globalbest=LLONG_MAX;
    vector<int> bw, bB; int bA=0;
    // profile enumeration: w in [0,Q-2]^S, sorted? Profile multiset unordered; levels multiset, so nondecreasing w; but eps permutation matters; just enumerate sorted w and allow B distinct arbitrary
    vector<int> w(S);
    function<void(int,int)> prof=[&](int idx,int lo){
        if(idx==S){
            bool all0=true; for(int x:w) if(x>0) all0=false;
            if(all0) return;
            // constraints: if w_l==0 then B_l > D-A
            // local search over A,B (integers 0..D-1)
            ll local=LLONG_MAX; int lA=0; vector<int> lB(S);
            for(int t=0;t<trials;t++){
                int A=1+rng()%D; // A in 1..D? delta=A/D<1 => A<=D-1; allow D? no
                A%=D; if(A==0) A=1;
                vector<int> B(S);
                for(int l=0;l<S;l++){
                    int loB = (w[l]==0)? (D-A+1) : 0;
                    if(loB>=D) B[l]=(D-1); else B[l]=loB + rng()%(D-loB);
                }
                ll v=eval(w,A,B);
                if(v<local){ local=v; lA=A; lB=B; }
            }
            // coordinate descent on best
            bool improved=true; int iters=0;
            while(improved && iters<200){
                improved=false; iters++;
                // perturb A
                for(int da=-5; da<=5; da++){
                    int A2=lA+da; if(A2<1||A2>=D) continue;
                    bool ok=true;
                    for(int l=0;l<S;l++) if(w[l]==0 && lB[l]<=D-A2) ok=false;
                    if(!ok) continue;
                    ll v=eval(w,A2,lB);
                    if(v<local){local=v;lA=A2;improved=true;}
                }
                for(int l=0;l<S;l++) for(int db=-5;db<=5;db++){
                    vector<int> B2=lB; int b2=lB[l]+db;
                    if(b2<0||b2>=D) continue;
                    if(w[l]==0 && b2<=D-lA) continue;
                    B2[l]=b2;
                    ll v=eval(w,lA,B2);
                    if(v<local){local=v;lB=B2;improved=true;}
                }
            }
            if(local<globalbest){ globalbest=local; bw=w; bA=lA; bB=lB;
                cout<<"new best "<<globalbest<<" w="; for(int x:w) cout<<x<<","; cout<<" A/D="<<lA<<"/"<<D<<" B="; for(int x:lB) cout<<x<<","; cout<<"\n";
            }
            return;
        }
        for(int v=lo; v<=Q-2; v++){ w[idx]=v; prof(idx+1,v); }
    };
    prof(0,0);
    auto C=[&](int a,int b){ if(b<0||b>a) return 0LL; ll v=1; for(int i=0;i<b;i++) v=v*(a-i)/(i+1); return v; };
    cout<<"FINAL q="<<Q<<" n="<<N<<" best="<<globalbest<<" formula="<<(N-C(N+Q-2,Q-1))<<" w="; for(int x:bw) cout<<x<<","; cout<<" A="<<bA<<" B="; for(int x:bB) cout<<x<<","; cout<<"\n";
}

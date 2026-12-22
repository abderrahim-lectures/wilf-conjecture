#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Q,N,S,D=1000;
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
            if(W2>Q+1) break;
            rec(idx+1,r+nu,W2,esum+nu*B[idx]);
        }
    };
    rec(0,0,0,0);
    return tot;
}
int main(int argc,char**argv){
    Q=argc>1?atoi(argv[1]):10;
    N=argc>2?atoi(argv[2]):4;
    int trials=argc>3?atoi(argv[3]):100000;
    S=N-1;
    mt19937_64 rng(98765+Q*1000+N);
    struct Cand{ll v; vector<int> w,B; int A;};
    vector<Cand> bests;
    for(int t=0;t<trials;t++){
        vector<int> w(S);
        for(int l=0;l<S;l++) w[l]=rng()%(Q-1); // 0..Q-2
        bool all0=true; for(int x:w) if(x>0) all0=false; if(all0) w[0]=1;
        int A=1+rng()%(D-1);
        vector<int> B(S);
        for(int l=0;l<S;l++){
            int loB=(w[l]==0)?(D-A+1):0;
            if(loB>=D) { B[l]=D-1; }
            else B[l]=loB + rng()%(D-loB);
        }
        // check constraint
        bool ok=true; for(int l=0;l<S;l++) if(w[l]==0 && B[l]<=D-A) ok=false; if(!ok) continue;
        ll v=eval(w,A,B);
        Cand c{v,w,B,A};
        if(bests.size()<20 || v<bests.back().v){
            bests.push_back(c);
            sort(bests.begin(),bests.end(),[](auto&x,auto&y){return x.v<y.v;});
            if(bests.size()>20) bests.pop_back();
        }
    }
    ll gb=LLONG_MAX; vector<int> gw,gB; int gA=0;
    for(auto c:bests){
        auto w=c.w; int A=c.A; auto B=c.B;
        ll cur=c.v;
        for(int iter=0; iter<500; iter++){
            bool imp=false;
            // try small perturbations incl larger jumps
            for(int da: {-20,-10,-5,-2,-1,1,2,5,10,20}){
                int A2=A+da; if(A2<1||A2>=D) continue;
                bool ok=true; for(int l=0;l<S;l++) if(w[l]==0 && B[l]<=D-A2) ok=false;
                if(!ok) continue;
                ll v=eval(w,A2,B);
                if(v<cur){cur=v;A=A2;imp=true;}
            }
            for(int l=0;l<S;l++) for(int db: {-20,-10,-5,-2,-1,1,2,5,10,20}){
                int b2=B[l]+db; if(b2<0||b2>=D) continue;
                if(w[l]==0 && b2<=D-A) continue;
                auto B2=B; B2[l]=b2;
                ll v=eval(w,A,B2);
                if(v<cur){cur=v;B=B2;imp=true;}
            }
            // try change w_l
            for(int l=0;l<S;l++) for(int dw: {-1,1}){
                int w2=w[l]+dw; if(w2<0||w2>Q-2) continue;
                auto w2v=w; w2v[l]=w2;
                bool all0=true; for(int x:w2v) if(x>0) all0=false; if(all0) continue;
                bool ok=true; for(int j=0;j<S;j++) if(w2v[j]==0 && B[j]<=D-A) ok=false;
                if(!ok) continue;
                ll v=eval(w2v,A,B);
                if(v<cur){cur=v;w=w2v;imp=true;}
            }
            if(!imp) break;
        }
        if(cur<gb){gb=cur;gw=w;gB=B;gA=A;}
    }
    auto C=[&](int a,int b){ if(b<0||b>a) return 0LL; ll v=1; for(int i=0;i<b;i++) v=v*(a-i)/(i+1); return v; };
    cout<<"FINAL q="<<Q<<" n="<<N<<" best="<<gb<<" formula="<<(N-C(N+Q-2,Q-1))<<" w="; for(int x:gw) cout<<x<<","; cout<<" A/D="<<gA<<"/"<<D<<" B="; for(int x:gB) cout<<x<<","; cout<<"\n";
}

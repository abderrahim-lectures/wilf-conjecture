#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Q,N,B,D;
int W[12];
ll eval_rec(int idx,int rem,int s,int A){
    if(idx==B-1){int s2=s+rem*W[idx]; int J=(s2+A)/D; if(J<=Q&&J>=2) return (ll)(N*(Q-J)-Q); return 0;}
    ll t=0; for(int c=0;c<=rem;c++) t+=eval_rec(idx+1,rem-c,s+c*W[idx],A); return t;
}
ll eval_full(int q,int n,int A,const int* w,int &outLp){
    for(int i=0;i<B;i++) W[i]=w[i];
    int Lp=0;
    for(int i=0;i<B;i++){ int ui=(w[i]+A)/D; if(ui<1||ui>q-1) return LLONG_MAX/8; if(ui==1&&w[i]<=D) return LLONG_MAX/8; Lp+=ui-1; }
    outLp=Lp;
    ll val=(ll)n*(n-1)*(q-1)-(ll)n*Lp;
    for(int r=2;r<=q;r++) val+=eval_rec(0,r,0,A);
    return val;
}
int main(int argc,char**argv){
    Q=atoi(argv[1]); N=atoi(argv[2]); D=atoi(argv[3]); int restarts=atoi(argv[4]);
    B=N-1; mt19937_64 rng(987654 + Q*100+N);
    ll best=LLONG_MAX; int bA=0; vector<int> bW;
    int outLp;
    auto upd=[&](int A,const vector<int>& w){ ll v=eval_full(Q,N,A,w.data(),outLp); if(v<best){best=v;bA=A;bW=w;} };
    // beta-line
    for(int b=0;b<D;b++){ vector<int> w(B,D+b); upd(D-1,w); }
    for(int rs=0; rs<restarts; rs++){
        int A; vector<int> w(B);
        if(rs%4==0){
            // random equal w
            A=rng()%D; int ww=D + 1 + rng()%(Q*D-D-2); w.assign(B,ww);
        } else if(rs%4==1){
            // near equal
            A=D-1-(int)(rng()%min(D/3, 200));
            int ww=D + 1 + rng()%(int)(D/2);
            w.assign(B,ww);
            for(int i=0;i<B;i++) w[i]+= (int)(rng()%(D/3)) - (int)(D/6);
        } else if(rs%4==2 && B>=2){
            // two level clusters
            A=rng()%D;
            for(int i=0;i<B;i++){ int ui=2+(rng()%2); int lo=ui*D-A; w[i]=lo+(int)(rng()%D); }
        } else {
            A=rng()%D;
            for(int i=0;i<B;i++){ int ui=2+(int)(rng()%min(3,Q-2)); int lo=ui*D-A; w[i]=lo+(int)(rng()%max(1,D)); }
        }
        ll cur=eval_full(Q,N,A,w.data(),outLp);
        if(cur>=LLONG_MAX/16) continue;
        bool improved=true;
        int steps=0;
        while(improved && steps<5000){
            improved=false; steps++;
            // random move on one coordinate or A, multi-scale
            int type=rng()%5;
            if(type==0){
                int i=rng()%B; int old=w[i];
                int scale=1<< (rng()%8); int d=(rng()%2?1:-1)*scale;
                w[i]+=d; ll v=eval_full(Q,N,A,w.data(),outLp);
                if(v<cur){cur=v; improved=true; upd(A,w);} else w[i]=old;
            } else if(type==1){
                int oldA=A; int scale=1<<(rng()%5); int d=(rng()%2?1:-1)*scale;
                A+=d; if(A<0){A=0;} if(A>=D){A=D-1;}
                ll v=eval_full(Q,N,A,w.data(),outLp);
                if(v<cur){cur=v; improved=true; upd(A,w);} else A=oldA;
            } else {
                // try all single ±1,±2 moves for coordinate descent
                bool did=false;
                for(int i=0;i<B&&!did;i++) for(int d:{-2,-1,1,2}){
                    int old=w[i]; w[i]+=d;
                    ll v=eval_full(Q,N,A,w.data(),outLp);
                    if(v<cur){cur=v;improved=true;did=true;upd(A,w);break;}
                    w[i]=old;
                }
                if(!did) for(int d:{-2,-1,1,2}){
                    int oldA=A; A=min(D-1,max(0,A+d)); if(A==oldA) continue;
                    ll v=eval_full(Q,N,A,w.data(),outLp);
                    if(v<cur){cur=v;improved=true;did=true;upd(A,w);break;}
                    A=oldA;
                }
            }
        }
    }
    sort(bW.begin(),bW.end());
    cout<<"q="<<Q<<" n="<<N<<" D="<<D<<" best="<<best<<" A="<<bA<<" W=[";
    for(size_t i=0;i<bW.size();i++) cout<<bW[i]<<(i+1<bW.size()?",":"");
    cout<<"]\n";
}

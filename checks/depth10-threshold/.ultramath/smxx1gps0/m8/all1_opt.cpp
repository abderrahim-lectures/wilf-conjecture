#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Q,N,S,D=10000;
ll eval(int A, const vector<int>& B){
    ll tot=1LL*N*(N-1)*(Q-2);
    function<void(int,int,int)> rec=[&](int idx,int r,int esum){
        if(idx==S){
            if(r>=2){
                int E=(r-1)*A+esum;
                int e=E/D;
                int j=r+1+e;
                if(j<=Q) tot += 1LL*N*(Q-j)-Q;
            }
            return;
        }
        for(int nu=0; r+nu<=Q; nu++) rec(idx+1,r+nu,esum+nu*B[idx]);
    };
    rec(0,0,0);
    return tot;
}
int main(int argc,char**argv){
    Q=argc>1?atoi(argv[1]):13;
    N=argc>2?atoi(argv[2]):4;
    int trials=argc>3?atoi(argv[3]):200000;
    S=N-1;
    mt19937_64 rng(555+Q*1000+N);
    ll best=LLONG_MAX; int bA=0; vector<int> bB(S);
    // symmetric seeds
    for(int is=1;is<=500;is++){
        double s=is/501.0;
        for(int A: {1,2,3,5,10,20,30,40,60,80}){
            int eps=(int)floor((s - (double)A/D)*D);
            if(eps<0) eps=0; if(eps>=D) eps=D-1;
            vector<int> B(S,eps);
            // tiny distinct perturbations
            for(int l=0;l<S;l++) B[l]=max(0,min(D-1,eps+l));
            ll v=eval(A,B);
            if(v<best){best=v;bA=A;bB=B;}
        }
    }
    for(int t=0;t<trials;t++){
        int A=1+rng()%(D/5); // small delta mostly
        if(t%5==0) A=1+rng()%(D-1);
        vector<int> B(S);
        for(int l=0;l<S;l++) B[l]=rng()%D;
        ll v=eval(A,B);
        if(v<best){best=v;bA=A;bB=B;}
    }
    // local descent from best with larger moves
    for(int iter=0;iter<2000;iter++){
        bool imp=false;
        for(int da: {-50,-20,-10,-5,-2,-1,1,2,5,10,20,50}){
            int A2=bA+da; if(A2<1||A2>=D) continue;
            ll v=eval(A2,bB);
            if(v<best){best=v;bA=A2;imp=true;}
        }
        for(int l=0;l<S;l++) for(int db: {-50,-20,-10,-5,-2,-1,1,2,5,10,20,50}){
            int b2=bB[l]+db; if(b2<0||b2>=D) continue;
            auto B2=bB; B2[l]=b2;
            ll v=eval(bA,B2);
            if(v<best){best=v;bB=B2;imp=true;}
        }
        if(!imp) break;
    }
    cout<<"q="<<Q<<" n="<<N<<" all1 best="<<best<<" A="<<bA<<" B="; for(int x:bB) cout<<x<<","; cout<<"\n";
}

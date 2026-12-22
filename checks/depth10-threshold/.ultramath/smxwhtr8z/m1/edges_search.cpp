#include <bits/stdc++.h>
using namespace std;
int M,Q;

void eval(int m, vector<int>& x){
    vector<long long> w(m); w[0]=0; long long maxw=0;
    for(int r=1;r<m;r++){w[r]=(long long)m*x[r]+r; maxw=max(maxw,w[r]);}
    long long c=maxw-m+1;
    // decomp by residue
    vector<char> dec(m,0);
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        long long s=w[i]+w[j]; int r=s%m; if(w[r]==s) dec[r]=1;
    }
    // primitives: m plus Apery not dec
    vector<pair<long long,int>> P;
    P.push_back({m,0});
    for(int r=1;r<m;r++) if(!dec[r]) P.push_back({w[r],r});
    // invariants R
    long long q=0,rho=0;
    q=(c+m-1)/m; rho=q*m-c;
    long long e=P.size();
    long long L=0;
    for(int r=0;r<m;r++){ long long lev=(w[r]+rho)/m; if(lev<=q-1) L += q-lev; }
    long long W=e*L-c;
    // top-strip primitives x>=c, x!=m
    for(auto [xv,rx]: P){
        if(xv>=c && xv!=m){
            // x is Apery at rx
            // build wS
            vector<long long> wS=w; wS[rx]=xv+m;
            long long maxS=max(xv+m,maxw);
            long long cS=xv+1; // should equal maxS-m+1
            long long qS=(cS+m-1)/m; long long rhoS=qS*m-cS;
            // dec in S
            vector<char> decS(m,0);
            for(int i=1;i<m;i++) for(int j=i;j<m;j++){
                long long s=wS[i]+wS[j]; int r=s%m; if(wS[r]==s) decS[r]=1;
            }
            long long eS=1; for(int r=1;r<m;r++) if(!decS[r]) eS++;
            long long LS=0;
            for(int r=0;r<m;r++){long long lev=(wS[r]+rhoS)/m; if(lev<=qS-1) LS += qS-lev;}
            long long WS=eS*LS-cS;
            int delta=(int)(eS - e + 1);
            long long d=xv-c;
            // report minimum W(S) for delta=0 and type I candidate
            static long long minW_delta0=LLONG_MAX, minW_typeI=LLONG_MAX, minW_all=LLONG_MAX;
            if(WS<minW_all){minW_all=WS; if(WS<=2) printf("minAll W=%lld m=%d x=%lld d=%lld delta=%d R(W=%lld,e=%lld,L=%lld,q=%lld) S(W=%lld,e=%lld,L=%lld,q=%lld)\n",WS,m,xv,d,delta,W,e,L,q,WS,eS,LS,qS);}
            if(delta==0 && WS<minW_delta0){minW_delta0=WS; if(WS<=5) printf("minD0 W=%lld m=%d x=%lld d=%lld R(W=%lld,e=%lld,L=%lld,q=%lld,rho=%lld) S(e=%lld,L=%lld,q=%lld)\n",WS,m,xv,d,W,e,L,q,rho,eS,LS,qS);}
            if(delta==1 && d==0 && WS<minW_typeI){minW_typeI=WS; if(WS<=5) printf("minT1 W=%lld m=%d x=%lld R(W=%lld,e=%lld,L=%lld,q=%lld) S(e=%lld,L=%lld,q=%lld)\n",WS,m,xv,W,e,L,q,eS,LS,qS);}
        }
    }
}

int main(int argc,char**argv){
    M=atoi(argv[1]); Q=atoi(argv[2]);
    for(int m=2;m<=M;m++){
        vector<int> x(m,0);
        long long total=0;
        function<void(int)> rec=[&](int i){
            if(i==m){total++; eval(m,x); return;}
            for(int v=1;v<=Q;v++){
                x[i]=v; bool ok=true;
                for(int a=1;a<=i&&ok;a++) for(int b=a;b<=i;b++){
                    int s=a+b;
                    if(s<m){if(s<=i&&x[a]+x[b]<x[s]){ok=false;break;}}
                    else {int r=s-m; if(r>0&&r<=i&&x[a]+x[b]+1<x[r]){ok=false;break;}}
                }
                if(ok) rec(i+1);
            }
            x[i]=0;
        };
        rec(1);
        printf("m=%d total=%lld\n",m,total); fflush(stdout);
    }
}

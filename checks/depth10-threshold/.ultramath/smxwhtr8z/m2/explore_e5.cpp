#include <bits/stdc++.h>
using namespace std;
int q, n=5;
long long cnt=0, feas=0;
vector<int> a;
long long paircap(const vector<int>& a){
    long long tot=0; int L=q-1;
    for(int i=1;i<=L;i++) for(int j=i;j<=L;j++){
        if(abs(i+j-q)<=1){
            if(i==j) tot += 1LL*a[i-1]*(a[i-1]+1)/2;
            else tot += 1LL*a[i-1]*a[j-1];
        }
    }
    return tot;
}
long long minm=LLONG_MAX;
vector<int> best;
void check(){
    long long sum=0; for(int v:a) sum+=v;
    if(sum<4) return;
    if(a[0]>4) return;
    long long D=sum-4; long long H=n+D;
    long long delta=0;
    for(int i=1;i<=q-2;i++) delta += 1LL*(q-1-i)*a[i-1];
    long long P=paircap(a);
    cnt++;
    for(long long aq=1; aq<=P; aq++){
        long long A0=(q-n)*D + q*aq - n*(n-1+delta);
        long long B0=(q-1)*D - (n+aq)*delta;
        long long m0=H+aq;
        if(A0>=1 && A0>B0 && B0<=m0-1){
            feas++;
            if(m0<minm){minm=m0; best=a; best.push_back((int)aq);}
            if(feas<20){ cerr<<"FEAS q="<<q<<" D="<<D<<" delta="<<delta<<" aq="<<aq<<" m="<<m0<<" A0="<<A0<<" B0="<<B0<<" alpha="; for(int v:a) cerr<<v<<","; cerr<<"\n"; }
            return;
        }
    }
}
long long comb_sum(long long x){return x;}
int Smax;
void rec(int idx, int rem){
    if(idx==q-1){
        // all positions filled; sum = sum(a) = 4 + D, we can allow sum <= Smax (rest unused)
        check();
        return;
    }
    // symmetry? no
    int maxv = rem;
    for(int v=0; v<=maxv; v++){
        if(idx==0 && v>4) break;
        a[idx]=v;
        rec(idx+1, rem-v);
    }
}
int main(int argc,char**argv){
    int qmin=5,qmax=9; if(argc>1) qmax=atoi(argv[1]); if(argc>2) Smax=atoi(argv[2]); else Smax=16;
    for(q=qmin;q<=qmax;q++){
        a.assign(q-1,0); cnt=0; feas=0; minm=LLONG_MAX; best.clear();
        rec(0,Smax);
        cout<<"q="<<q<<" Smax="<<Smax<<" tested="<<cnt<<" feas="<<feas;
        if(feas){ cout<<" minm="<<minm<<" bestalpha="; for(int v:best) cout<<v<<","; }
        cout<<"\n";
    }
}

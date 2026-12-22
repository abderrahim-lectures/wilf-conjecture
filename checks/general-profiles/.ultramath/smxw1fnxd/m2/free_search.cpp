#include <bits/stdc++.h>
using namespace std;
using ll=long long;
long long C(int n,int r){ if(r<0||n<r) return 0; if(r==0)return 1; r=min(r,n-r); __int128 x=1; for(int i=1;i<=r;i++) x=x*(n-r+i)/i; return (ll)x; }
ll Phi(int q,int n){ return (ll)n*n - C(n+q-2,q-1); }

int q,n,nB;
vector<vector<int>> mults; // count vectors length nB for r=2..q

void gen(int idx,int rem, vector<int>& cur, int r){
    if(idx==nB-1){ cur[idx]=rem; mults.push_back(cur); return; }
    for(int k=0;k<=rem;k++){ cur[idx]=k; gen(idx+1,rem-k,cur,r); }
}
int main(int argc,char**argv){
    int qmin=7,qmax=12, trials=20000;
    if(argc>1) trials=stoi(argv[1]);
    mt19937_64 rng(12345);
    uniform_real_distribution<double> U(0,1);
    for(int q=qmin;q<=qmax;q++){
        cout<<"=== q="<<q<<"\n";
        for(int n : {2,3,4,5,6}){
            if(n>q+2) continue;
            nB=n-1;
            mults.clear();
            vector<int> cur(nB);
            for(int r=2;r<=q;r++) gen(0,r,cur,r);
            ll ph=Phi(q,n);
            double best=1e18; vector<int> bestlev; double besta=0,bestth=0; ll besttot=0;
            // random levels, alpha, theta
            for(int tr=0;tr<trials;tr++){
                vector<int> lev(nB); for(auto&x:lev) x=1+rng()%(q-1);
                double alpha=U(rng); vector<double> th(nB); for(auto&x:th) x=U(rng);
                ll Lp=0; for(int u:lev) Lp+=u-1;
                ll tot=(ll)n*(n-1)*(q-1) - (ll)n*Lp;
                for(auto& c:mults){
                    int r=0; double S=0; int Slev=0;
                    for(int i=0;i<nB;i++){ r+=c[i]; S+=c[i]*lev[i]; Slev+=c[i]*lev[i]; }
                    double thsum=0; for(int i=0;i<nB;i++) thsum+=c[i]*th[i];
                    int val=(int)floor(thsum-(r-1)*alpha) + Slev;
                    if(val>=1 && val<=q) tot += (ll)n*(q-val)-q;
                }
                double slack=(double)(tot-ph);
                if(slack<best){ best=slack; bestlev=lev; besta=alpha; besttot=tot; }
            }
            cout<<"n="<<n<<" min slack W0-rho-Phi="<<best<<" tot="<<besttot<<" Phi="<<ph<<" lev=[";
            for(int x:bestlev)cout<<x<<","; cout<<"] alpha="<<besta<<"\n";
        }
    }
}

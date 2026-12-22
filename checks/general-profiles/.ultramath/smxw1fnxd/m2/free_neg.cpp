#include <bits/stdc++.h>
using namespace std;
using ll=long long;
long long C(int n,int r){ if(r<0||n<r) return 0; if(r==0)return 1; r=min(r,n-r); __int128 x=1; for(int i=1;i<=r;i++) x=x*(n-r+i)/i; return (ll)x; }
ll Phi(int q,int n){ return (ll)n*n - C(n+q-2,q-1); }
int q,n,nB; vector<vector<int>> mults;
void gen(int idx,int rem, vector<int>& cur){ if(idx==nB-1){ cur[idx]=rem; mults.push_back(cur); return;} for(int k=0;k<=rem;k++){cur[idx]=k; gen(idx+1,rem-k,cur);} }
int main(int argc,char**argv){
    int trials=argc>1?stoi(argv[1]):20000;
    mt19937_64 rng(777); uniform_real_distribution<double> U(0,1);
    for(int q=7;q<=12;q++){
        cout<<"=== q="<<q<<"\n";
        for(int n:{2,3,4,5,6}){
            nB=n-1; mults.clear(); vector<int> cur(nB);
            for(int r=2;r<=q;r++) gen(0,r,cur);
            ll ph=Phi(q,n);
            double best=1e18; vector<int> bl; double ba=0; ll bt=0;
            for(int tr=0;tr<trials;tr++){
                vector<int> lev(nB); for(auto&x:lev)x=1+rng()%(q-1);
                double alpha=U(rng); vector<double> th(nB); for(auto&x:th)x=U(rng);
                ll Lp=0; for(int u:lev)Lp+=u-1;
                ll tot=(ll)n*(n-1)*(q-1)-(ll)n*Lp;
                for(auto&c:mults){
                    int r=0,Slev=0; double thsum=0;
                    for(int i=0;i<nB;i++){ if(c[i]){r+=c[i]; Slev+=c[i]*lev[i]; thsum+=c[i]*th[i];} }
                    int val=Slev+(int)floor(thsum-(r-1)*alpha);
                    ll w=(ll)n*(q-val)-q;
                    if(val>=1&&val<=q&&w<0) tot+=w;
                }
                double slack=(double)(tot-ph);
                if(slack<best){best=slack;bl=lev;ba=alpha;bt=tot;}
            }
            cout<<"n="<<n<<" min slack lower="<<best<<" tot="<<bt<<" Phi="<<ph<<" lev=[";
            for(int x:bl)cout<<x<<","; cout<<"] a="<<ba<<"\n";
        }
    }
}

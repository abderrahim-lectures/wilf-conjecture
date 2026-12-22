#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll C(int n,int r){ if(r<0||n<r) return 0; if(r==0)return 1; r=min(r,n-r); __int128 x=1; for(int i=1;i<=r;i++) x=x*(n-r+i)/i; return (ll)x; }
ll Phi(int q,int n){ return (ll)n*n - C(n+q-2,q-1); }
int q,n,nB; vector<vector<int>> mults;
void gen(int idx,int rem, vector<int>& cur){ if(idx==nB-1){ cur[idx]=rem; mults.push_back(cur); return;} for(int k=0;k<=rem;k++){cur[idx]=k; gen(idx+1,rem-k,cur);} }
int main(int argc,char**argv){
    int trials=argc>1?stoi(argv[1]):20000;
    mt19937_64 rng(31415); uniform_real_distribution<double> U(0,1);
    for(int q=7;q<=12;q++){
        cout<<"=== q="<<q<<"\n";
        for(int n=2;n<=7;n++){
            nB=n-1; mults.clear(); vector<int> cur(nB);
            for(int r=2;r<=q;r++) gen(0,r,cur);
            double best=1e18; vector<int> bl; double ba=0; double bval=0;
            for(int tr=0;tr<trials;tr++){
                vector<int> lev(nB); for(auto&x:lev)x=1+rng()%(q-1);
                double alpha=U(rng); vector<double> th(nB); for(auto&x:th)x=U(rng);
                ll Lp=0; for(int u:lev)Lp+=u-1;
                ll tot=(ll)n*(n-1)*(q-1)-(ll)n*Lp; ll D=0;
                for(auto&c:mults){
                    int r=0,Slev=0; double thsum=0;
                    for(int i=0;i<nB;i++){ if(c[i]){r+=c[i]; Slev+=c[i]*lev[i]; thsum+=c[i]*th[i];} }
                    int val=Slev+(int)floor(thsum-(r-1)*alpha);
                    if(val>=1&&val<=q){ tot+=(ll)n*(q-val)-q; D++; }
                }
                double val=(double)(tot-Phi(q,n)) + alpha*(n+D);
                if(val<best){best=val;bl=lev;ba=alpha;bval=val;}
            }
            cout<<"n="<<n<<" min gap+alpha(n+D)="<<best<<" at alpha="<<ba<<"\n";
        }
    }
}

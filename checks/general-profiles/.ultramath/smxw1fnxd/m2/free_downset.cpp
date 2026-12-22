#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll C(int n,int r){ if(r<0||n<r) return 0; if(r==0)return 1; r=min(r,n-r); __int128 x=1; for(int i=1;i<=r;i++) x=x*(n-r+i)/i; return (ll)x; }
int q,n,nB; vector<vector<int>> mults;
void gen(int idx,int rem, vector<int>& cur){ if(idx==nB-1){ cur[idx]=rem; mults.push_back(cur); return;} for(int k=0;k<=rem;k++){cur[idx]=k; gen(idx+1,rem-k,cur);} }
// check if c1 submultiset of c2
bool sub(const vector<int>&a,const vector<int>&b){ for(int i=0;i<nB;i++) if(a[i]>b[i]) return false; return true; }

int main(int argc,char**argv){
    int trials=argc>1?stoi(argv[1]):3000;
    mt19937_64 rng(123); uniform_real_distribution<double> U(0,1);
    for(int q=7;q<=12;q++){
        cout<<"=== q="<<q<<"\n";
        for(int n=2;n<=6;n++){
            nB=n-1; mults.clear(); vector<int> cur(nB);
            for(int r=2;r<=q;r++) gen(0,r,cur);
            int M=mults.size();
            // precompute subrelation bitsets? M up to C(5+12,12)=6188; O(M^2) 38M per trial too much. Do random fewer & optimize by grouping counts?
            double best=1e18; vector<int> bl; double ba=0; int bD=0;
            int trs = (M>1500)? 100 : trials;
            for(int tr=0;tr<trs;tr++){
                vector<int> lev(nB); for(auto&x:lev)x=1+rng()%(q-1);
                double alpha=U(rng); vector<double> th(nB); for(auto&x:th)x=U(rng);
                ll Lp=0; for(int u:lev)Lp+=u-1;
                vector<int> levM(M), t(M); vector<double> w(M);
                vector<int> negidx;
                for(int i=0;i<M;i++){
                    int r=0,S=0; double thsum=0;
                    for(int j=0;j<nB;j++) if(mults[i][j]){r+=mults[i][j]; S+=mults[i][j]*lev[j]; thsum+=mults[i][j]*th[j];}
                    int tt=S+(int)floor(thsum-(r-1)*alpha);
                    t[i]=tt;
                    w[i]=(double)n*(q-tt)-q;
                    if(tt>=1&&tt<=q && w[i]<0) negidx.push_back(i);
                }
                // forced downset: M included if subset of some negidx. compute by checking each i against negidx
                // optimize: for each neg N, enumerate submultisets? M small enough 2^r? Instead O(M*neg)
                vector<char> inc(M,0);
                for(int ni: negidx){
                    // enumerate submultisets of mults[ni] with size>=2
                    function<void(int,int,vector<int>&)> rec=[&](int idx,int rem,vector<int>& sub){
                        if(idx==nB-1){ sub[idx]=rem; int sz=0; for(int x:sub)sz+=x; if(sz>=2){ // find index in mults via hash map
                                // compute index by linear? use unordered_map encoded
                            } return;}
                        for(int k=0;k<=rem;k++){sub[idx]=k; rec(idx+1,rem-k,sub);} };
                    // simpler: loop all i and check sub(mults[i],mults[ni]) if size small; negidx maybe many; O(M*M)
                }
                // use encoded index map
                // skip: compute forced sum by loop i and check any neg superset
                double sum=0; int D=0;
                for(int i=0;i<M;i++){
                    if(t[i]<1||t[i]>q) continue;
                    bool forced=false;
                    for(int ni:negidx) if(sub(mults[i],mults[ni])){forced=true;break;}
                    if(forced){ sum+=w[i]; D++; }
                }
                double K=(double)((ll)n*(n-1)*(q-1)-n*n+C(n+q-2,q-1));
                double val=K - (double)n*Lp + alpha*(n+D) + sum;
                if(val<best){best=val;bl=lev;ba=alpha;bD=D;}
            }
            cout<<"n="<<n<<" (M="<<M<<") min forced downset val="<<best<<" alpha="<<ba<<" D="<<bD<<"\n";
        }
    }
}

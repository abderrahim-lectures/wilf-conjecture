#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int q,n,s;
vector<int> w;
// evaluate generic F for w all ones, params delta, eps[n-1]
ll eval_all1(double delta, const vector<double>& eps){
    int L=s;
    ll tot = 1LL*n*(n-1)*(q-1) - 1LL*n*L;
    // enumerate multisets nu of size r>=2; include if j=r+1+floor((r-1)*delta+sum nu eps) <= q
    // Use recursion; prune when r > q (since j>=r+1>q)
    function<void(int,int,double)> rec=[&](int idx,int r,double E){
        if(idx==s){
            if(r>=2){
                int e=(int)floor(E+1e-12);
                int j=r+1+e;
                if(j<=q) tot += 1LL*n*(q-j)-q;
            }
            return;
        }
        for(int nu=0; r+nu<=q; nu++){
            rec(idx+1, r+nu, E + (r+nu>0?0.0:0.0) + nu*eps[idx] + (nu>0?0.0:0.0) + 0.0 + 0.0);
        }
    };
    // fix: E must include (r-1)*delta; handle at leaf instead
    function<void(int,int,double)> rec2=[&](int idx,int r,double esum){
        if(idx==s){
            if(r>=2){
                double E=(r-1)*delta+esum;
                int e=(int)floor(E+1e-12);
                int j=r+1+e;
                if(j<=q) tot += 1LL*n*(q-j)-q;
            }
            return;
        }
        for(int nu=0; r+nu<=q; nu++) rec2(idx+1, r+nu, esum+nu*eps[idx]);
    };
    rec2(0,0,0.0);
    return tot;
}
int main(int argc,char**argv){
    q=argc>1?atoi(argv[1]):10;
    n=argc>2?atoi(argv[2]):4;
    int trials=argc>3?atoi(argv[3]):200000;
    s=n-1;
    mt19937_64 rng(987654321);
    uniform_real_distribution<double> U(0,1);
    ll best=LLONG_MAX; double bd=0; vector<double> be(s);
    for(int t=0;t<trials;t++){
        double delta=U(rng);
        // bias small delta/eps sometimes
        if(t%3==0) delta = U(rng)*0.3;
        vector<double> eps(s);
        for(int l=0;l<s;l++){ eps[l]=U(rng); if(t%3==0) eps[l]*=0.3; }
        ll v=eval_all1(delta,eps);
        if(v<best){ best=v; bd=delta; be=eps; }
    }
    auto C=[&](int a,int b){ if(b<0||b>a) return 0LL; ll v=1; for(int i=0;i<b;i++) v=v*(a-i)/(i+1); return v; };
    cout<<"q="<<q<<" n="<<n<<" best="<<best<<" formula="<<(n-C(n+q-2,q-1))<<" delta="<<bd<<" eps="; for(double x:be) cout<<x<<","; cout<<"\n";
}

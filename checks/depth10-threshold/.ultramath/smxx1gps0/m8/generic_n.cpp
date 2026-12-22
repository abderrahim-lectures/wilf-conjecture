#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int q,n,N;
vector<int> u; // n-1 levels
// enumerate multisets of size r over s=n-1 elements
ll eval(const vector<double>& eps, double alpha){
    int s=u.size();
    int Lp=0; for(int x:u) Lp += x-1;
    ll tot = 1LL*n*(n-1)*(q-1) - 1LL*n*Lp;
    // recursive enumerate multiplicity vectors nu of sum r
    // do for each r=2..q
    // generate recursively
    function<void(int,int,int,double)> rec = [&](int idx, int rem, int S, double esum){
        if(idx==s-1){
            int nu=rem; int Strue = S + nu*u[idx]; double etrue = esum + nu*eps[idx];
            int r = 0; // compute r? need track
            return;
        }
    };
    // simpler iterative dynamic programming over tuple of multiplicities via recursion tracking r
    function<void(int,int,int,double,int)> go = [&](int idx, int r, int S, double esum, int dummy){
        if(idx==s){
            if(r>=2){
                double x = (double)S - (r-1)*alpha + esum;
                int j = (int)floor(x + 1e-12);
                if(j<=q) tot += 1LL*n*(q-j)-q;
            }
            return;
        }
        for(int nu=0; nu<=q-r; nu++){
            go(idx+1, r+nu, S+nu*u[idx], esum+nu*eps[idx], 0);
        }
    };
    go(0,0,0,0.0,0);
    return tot;
}
int main(int argc,char**argv){
    q=argc>1?atoi(argv[1]):10;
    n=argc>2?atoi(argv[2]):4;
    N=argc>3?atoi(argv[3]):6;
    int s=n-1;
    ll global=LLONG_MAX;
    vector<int> bestu; double balpha=0, beps[8];
    // enumerate nondecreasing u in [1,q-1], not all 1
    vector<int> cur(s);
    function<void(int,int)> prof = [&](int idx,int lo){
        if(idx==s){
            bool all1=true; for(int x:cur) if(x>1) all1=false;
            if(all1) return;
            u=cur;
            // grid over alpha, eps in (0,1); for u_l==1 require eps>alpha
            ll best=LLONG_MAX; double ba=0; vector<double> be(s);
            for(int ia=0; ia<N; ia++){
                double alpha=(ia+0.5)/N;
                vector<double> eps(s);
                function<void(int)> rec=[&](int l){
                    if(l==s){
                        ll v=eval(eps,alpha);
                        if(v<best){best=v;ba=alpha;be=eps;}
                        return;
                    }
                    for(int ii=0;ii<N;ii++){
                        double e=(ii+0.5)/N;
                        if(u[l]==1 && e<=alpha+1e-15) continue;
                        if(l>0 && u[l]==u[l-1] && e<eps[l-1]-1e-15) continue;
                        eps[l]=e; rec(l+1);
                    }
                };
                rec(0);
            }
            if(best<global){ global=best; bestu=cur; balpha=ba; for(int l=0;l<s;l++) beps[l]=be[l]; }
            if(best< -50 && q==10) {
                cout<<"u="; for(int x:cur) cout<<x<<","; cout<<" Lp="; int Lp=0; for(int x:cur)Lp+=x-1; cout<<Lp<<" gridbest="<<best<<"\n";
            }
            return;
        }
        for(int v=lo; v<=q-1; v++){ cur[idx]=v; prof(idx+1,v); }
    };
    prof(0,1);
    cout<<"GLOBAL q="<<q<<" n="<<n<<" best="<<global<<" u="; for(int x:bestu) cout<<x<<","; cout<<" alpha="<<balpha<<" eps="; for(int l=0;l<s;l++) cout<<beps[l]<<","; cout<<"\n";
    // expected formula
    // n - C(n+q-2, q-1)
    auto C=[&](int a,int b){ if(b<0||b>a) return 0LL; ll v=1; for(int i=0;i<b;i++) v=v*(a-i)/(i+1); return v; };
    cout<<"formula="<<(n - C(n+q-2,q-1))<<"\n";
}

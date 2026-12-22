// Exact-ish grid search of the uniform single-level chamber objective
// F(e,x)=K+sum_{r=2}^{q-1} B_r c_{r+1+floor((r-1)e+rx)} (include if level<=q).
#include <bits/stdc++.h>
using namespace std; using ll=long long;
ll combll(int n,int r){ if(r<0||r>n)return 0; ll v=1; for(int i=0;i<r;i++)v=v*(n-i)/(i+1); return v; }
int main(int argc,char**argv){
    int q=argc>1?atoi(argv[1]):11;
    int n=argc>2?atoi(argv[2]):4;
    int D=argc>3?atoi(argv[3]):1000;
    ll K=(ll)n*(n-1)*(q-2);
    vector<ll> B(q); for(int r=2;r<q;r++) B[r]=combll(n+r-2,r);
    auto eval=[&](ll en,ll xn){
        ll tot=K;
        for(int r=2;r<q;r++){
            ll k=((ll)(r-1)*en+(ll)r*xn)/D;
            ll j=r+1+k;
            if(j<=q) tot += B[r]*((ll)n*(q-j)-q);
        }
        return tot;
    };
    ll best=LLONG_MAX, be=0,bx=0;
    for(ll en=0;en<D;en++){
        // quick inner loop over x; D^2/2
        for(ll xn=0;xn<D;xn++){
            ll v=eval(en,xn);
            if(v<best){best=v;be=en;bx=xn;}
        }
    }
    // local refine around best with finer scale
    double e0=(double)be/D, x0=(double)bx/D;
    for(int it=0;it<6;it++){
        double step=1.0/D;
        bool improved=false;
        for(int de=-10;de<=10;de++) for(int dx=-10;dx<=10;dx++){
            double e=e0+de*step*0.5, x=x0+dx*step*0.5;
            if(e<0||e>=1||x<0||x>=1) continue;
            // evaluate with rational approx denom 10^7
            ll EE=llround(e*10000000), XX=llround(x*10000000);
            ll tot=K;
            for(int r=2;r<q;r++){
                ll k=((ll)(r-1)*EE+(ll)r*XX)/10000000;
                ll j=r+1+k; if(j<=q) tot+=B[r]*((ll)n*(q-j)-q);
            }
            if(tot<best){best=tot;e0=e;x0=x;improved=true;}
        }
        if(!improved) break;
    }
    cout<<"q="<<q<<" n="<<n<<" best="<<best<<" e="<<e0<<" x="<<x0<<" D="<<D<<"\n";
    return 0;
}

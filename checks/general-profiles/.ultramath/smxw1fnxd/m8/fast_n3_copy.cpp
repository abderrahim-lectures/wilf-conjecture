#include <bits/stdc++.h>
using namespace std; using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }

struct Out{ bool valid; ll W0, ord, strong; vector<int> alpha; };

Out eval3(int q,int m,int rho,int a,int d){
    int n=3; ll c=(ll)q*m-rho;
    int x=m+a, y=x+d;
    if(!(a>=1 && d>=1 && a+d<=m-rho-1)) return {false,0,0,0,{}};
    const ll INF= (1LL<<60);
    vector<ll> ms(m, INF); ms[0]=0;
    for(int r=1;r<=q;r++){
        // values r*x + v*d, v=0..r
        ll base=(ll)r*x;
        if(base >= c+m) break; // increasing r, min value base; if >=c+m no further
        for(int v=0;v<=r;v++){
            ll z=base+(ll)v*d;
            if(z>=c+m) break;
            int res=(int)(z%m);
            if(z<ms[res]) ms[res]=z;
        }
    }
    // conductor exactly c: c-1 not in S iff ms[(c-1)%m] > c-1 (note ms is min sum of x,y; adding multiples of m: c-1 in S iff ms[res]<=c-1)
    if(ms[(c-1)%m] <= c-1) return {false,0,0,0,{}};
    vector<int> alpha(q+1,0); alpha[0]=1;
    for(int res=0;res<m;res++){
        ll z=ms[res];
        if(z==0) continue;
        if(z>=c+m) continue; // P_q not counted in alpha_q; also not in lower levels
        int j=(int)((z+rho)/m);
        if(j<0||j>q) return {false,0,0,0,{}};
        if(j==0) return {false,0,0,0,{}};
        alpha[j]++;
    }
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll dq=0; for(int i=0;i<=q;i++) dq+=alpha[i];
    ll W0=(ll)n*L-(ll)q*dq+rho;
    ll eps=Phi(q,n);
    return {true,W0,W0-eps,W0-rho-eps,alpha};
}


int main(int argc,char**argv){
    mt19937_64 rng(argc>2?stoull(argv[2]):4242);
    int trials=argc>1?atoi(argv[1]):100000;
    ll bestW0=LLONG_MAX,bestM=LLONG_MAX,bestRatio=LLONG_MAX;
    int bq=0,bm=0,br=0,ba=0,bd=0; ll bW=0,bord=0,bstrong=0;
    for(int t=0;t<trials;t++){
        int q=6+(rng()%95); // q 6..100
        int m=3+(rng()%3000);
        int rho=rng()%m;
        int hi=m-rho-1; if(hi<2) continue;
        int a=1+(rng()%(hi-1));
        int d=1+(rng()%(hi-a));
        auto o=eval3(q,m,rho,a,d);
        if(!o.valid) continue;
        ll M=o.W0+(ll)(3-2)*q;
        if(o.W0<bestW0){bestW0=o.W0;bq=q;bm=m;br=rho;ba=a;bd=d;bW=o.W0;bord=o.ord;bstrong=o.strong;}
        if(M<bestM) bestM=M;
    }
    cout<<"trials "<<trials<<" minW0 "<<bestW0<<" q "<<bq<<" m "<<bm<<" rho "<<br<<" a "<<ba<<" d "<<bd<<" ord "<<bord<<" strong "<<bstrong<<" minMargin "<<bestM<<"\n";
}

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
    int mode=atoi(argv[1]);
    if(mode==0){ // cross-check witness
        auto o=eval3(12,4677,3330,1004,1);
        // witness a values are 1004,1005,1060,1070 not AP; eval3 only AP; skip
        auto o2=eval3(8,57,43,7,1);
        cout<<o2.valid<<" W0 "<<o2.W0<<" ord "<<o2.ord<<" strong "<<o2.strong<<" alpha"; for(int z:o2.alpha) cout<<" "<<z; cout<<"\n";
        auto o3=eval3(5,21,13,4,1);
        cout<<o3.valid<<" W0 "<<o3.W0<<" ord "<<o3.ord<<" strong "<<o3.strong<<" alpha"; for(int z:o3.alpha) cout<<" "<<z; cout<<"\n";
    }
    if(mode==1){ // exhaustive m up to M for given q
        int q=atoi(argv[2]), M=atoi(argv[3]);
        ll bestOrd=LLONG_MAX,bestW0=LLONG_MAX,bestStrong=LLONG_MAX,bestH=LLONG_MAX;
        int bm=0,br=0,ba=0,bd=0; ll cnt=0; vector<int> balpha;
        for(int m=3;m<=M;m++) for(int rho=0;rho<m;rho++){
            int hi=m-rho-1; if(hi<2) continue;
            for(int a=1;a<=hi-1;a++) for(int d=1;a+d<=hi;d++){
                auto o=eval3(q,m,rho,a,d); if(!o.valid) continue; cnt++;
                if(o.ord<bestOrd){bestOrd=o.ord;bestW0=o.W0;bestStrong=o.strong;bm=m;br=rho;ba=a;bd=d;balpha=o.alpha;}
                if(o.strong<bestH) bestH=o.strong;
            }
        }
        cout<<"q "<<q<<" M "<<M<<" cnt "<<cnt<<" bestOrd "<<bestOrd<<" W0 "<<bestW0<<" strong "<<bestStrong<<" minH "<<bestH<<" m "<<bm<<" rho "<<br<<" a "<<ba<<" d "<<bd<<" alpha"; for(int z:balpha)cout<<" "<<z; cout<<"\n";
    }
    return 0;
}

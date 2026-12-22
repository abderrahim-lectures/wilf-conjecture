#include <bits/stdc++.h>
using namespace std; using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }
struct Out{ bool valid; ll W0, ord, strong; vector<int> alpha; };
Out eval3(int q,int m,int rho,int a,int d){
    int n=3; ll c=(ll)q*m-rho;
    int x=m+a, y=x+d;
    if(!(a>=1 && d>=1 && a+d<=m-rho-1)) return {false,0,0,0,{}};
    const ll INF=(1LL<<60);
    vector<ll> ms(m, INF); ms[0]=0;
    for(int r=1;r<=q;r++){
        ll base=(ll)r*x;
        if(base >= c+m) break;
        for(int v=0;v<=r;v++){
            ll z=base+(ll)v*d;
            if(z>=c+m) break;
            int res=(int)(z%m);
            if(z<ms[res]) ms[res]=z;
        }
    }
    if(ms[(c-1)%m] <= c-1) return {false,0,0,0,{}};
    vector<int> alpha(q+1,0); alpha[0]=1;
    for(int res=0;res<m;res++){
        ll z=ms[res];
        if(z==0) continue;
        if(z>=c+m) continue;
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
    int q=atoi(argv[1]); long long trials=atoll(argv[2]); int mhi=atoi(argv[3]); unsigned long long seed=argc>4?stoull(argv[4]):4242;
    mt19937_64 rng(seed);
    ll bestH=LLONG_MAX,bestG=LLONG_MAX,bestW0=LLONG_MAX; Out bH,bG; int bm=0,br=0,ba=0,bd=0; long long valid=0,negHcnt=0;
    for(long long t=0;t<trials;t++){
        int m=3+(int)(rng()%mhi);
        int rho=(int)(rng()%m);
        int hi=m-rho-1; if(hi<2) continue;
        int a=1+(int)(rng()%(hi-1));
        int d=1+(int)(rng()%(hi-a));
        auto o=eval3(q,m,rho,a,d);
        if(!o.valid) continue; valid++;
        if(o.strong<0) negHcnt++;
        if(o.ord<bestG){bestG=o.ord;bG=o;bm=m;br=rho;ba=a;bd=d;}
        if(o.W0<bestW0) bestW0=o.W0;
        if(o.strong<bestH){bestH=o.strong;bH=o;}
    }
    auto pr=[&](const char* tag,const Out&o){cout<<tag<<" H "<<o.strong<<" G "<<o.ord<<" W0 "<<o.W0<<" m "<<bm<<" rho "<<br<<" a "<<ba<<" d "<<bd<<" alpha"; for(int z:o.alpha)cout<<" "<<z; cout<<"\n";};
    cout<<"q "<<q<<" trials "<<trials<<" mhi "<<mhi<<" valid "<<valid<<" negHcnt "<<negHcnt<<"\n";
    pr("bestH",bH); pr("bestG",bG);
    return 0;
}

#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }
struct Out{bool valid; ll W0,F,G,strong; int s,t; vector<int> alpha;};
Out eval_gen3(int q,int m,int rho,ll x,ll y){
    if(!(m<x && x<y)) return {false,0,0,0,0,0,0,{}};
    ll c=(ll)q*m-rho;
    if(y>=c) return {false,0,0,0,0,0,0,{}};
    // primitivity of x,y
    if(x%m==0) return {false,0,0,0,0,0,0,{}};
    if(y%m==0) return {false,0,0,0,0,0,0,{}};
    // y not in <m,x>
    for(ll a=1;a*x<=y;a++){ ll rem=y-a*x; if(rem%m==0) return {false,0,0,0,0,0,0,{}}; }
    ll N=c+m;
    const ll INF=(1LL<<60);
    vector<ll> mn(m,INF); mn[0]=0;
    for(int r=1;r<=q;r++){
        for(int a=0;a<=r;a++){
            int b=r-a;
            ll z=(ll)a*x+(ll)b*y;
            if(z>=N) continue;
            int res=(int)(z%m);
            if(z<mn[res]) mn[res]=z;
        }
    }
    int rc=(int)((c-1)%m);
    if(mn[rc] <= c-1) return {false,0,0,0,0,0,0,{}};
    vector<int> alpha(q+1,0); alpha[0]=1;
    for(int res=1;res<m;res++){
        ll z=mn[res];
        if(z>=N) continue;
        int j=(int)((z+rho)/m);
        if(j<1||j>q) return {false,0,0,0,0,0,0,{}};
        alpha[j]++;
    }
    int s=(int)((x+rho)/m), t=(int)((y+rho)/m);
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll dq=0; for(int i=0;i<=q;i++) dq+=alpha[i];
    ll W0=3*L-(ll)q*dq+rho;
    ll ph=Phi(q,3);
    return {true,W0,W0-rho,W0-ph,W0-rho-ph,s,t,alpha};
}
int main(int argc,char**argv){
    int q=atoi(argv[1]); int M=atoi(argv[2]);
    ll bestG=LLONG_MAX,bestW0=LLONG_MAX,bestStrong=LLONG_MAX;
    int bm=0,br=0,bs=0,bt=0; ll bx=0,by=0; vector<int> balpha;
    ll cnt=0;
    for(int m=3;m<=M;m++) for(int rho=0;rho<m;rho++){
        ll c=(ll)q*m-rho;
        for(ll x=m+1;x<c-1;x++) for(ll y=x+1;y<c;y++){
            auto o=eval_gen3(q,m,rho,x,y); if(!o.valid) continue; cnt++;
            if(o.W0<bestW0){bestW0=o.W0;bestG=o.G;bestStrong=o.strong;bm=m;br=rho;bx=x;by=y;bs=o.s;bt=o.t;balpha=o.alpha;}
        }
    }
    cout<<"q "<<q<<" M "<<M<<" cnt "<<cnt<<" minW0 "<<bestW0<<" G "<<bestG<<" strong "<<bestStrong
        <<" m "<<bm<<" rho "<<br<<" x "<<bx<<" y "<<by<<" s "<<bs<<" t "<<bt<<" alpha";
    for(int z:balpha) cout<<" "<<z; cout<<"\n";
    return 0;
}

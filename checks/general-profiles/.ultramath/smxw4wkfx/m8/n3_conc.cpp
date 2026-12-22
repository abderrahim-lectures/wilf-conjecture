#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }
struct Out{bool valid; ll W0,F,G,strong; vector<int> alpha;};
Out eval_conc3(int q,int m,int rho,int u,int v){
    if(!(1<=u && u<v && v<=m-rho-1)) return {false,0,0,0,0,{}};
    ll c=(ll)q*m-rho, N=c+m;
    ll x=m+u, y=m+v;
    const ll INF=(1LL<<60);
    vector<ll> mn(m,INF); mn[0]=0;
    for(int r=1;r<=q;r++){
        ll base=(ll)r*m;
        if(base>=N) break;
        for(int a=0;a<=r;a++){
            int b=r-a;
            ll z=base+(ll)a*u+(ll)b*v;
            if(z>=N) continue; // as a increases? u<v, z increases with a; can break if a loop from0 increasing
            int res=(int)(z%m);
            if(z<mn[res]) mn[res]=z;
        }
    }
    int res_c1=(int)((c-1)%m);
    if(mn[res_c1] <= c-1) return {false,0,0,0,0,{}};
    vector<int> alpha(q+1,0); alpha[0]=1;
    for(int res=1;res<m;res++){
        ll z=mn[res];
        if(z>=N) continue;
        int j=(int)((z+rho)/m);
        if(j<1||j>q) return {false,0,0,0,0,{}};
        alpha[j]++;
    }
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll dq=0; for(int i=0;i<=q;i++) dq+=alpha[i];
    ll W0=3*L-(ll)q*dq+rho;
    ll F=W0-rho;
    ll ph=Phi(q,3);
    ll G=W0-ph;
    return {true,W0,F,G,F-ph,alpha};
}
int main(int argc,char**argv){
    int q=atoi(argv[1]); int M=atoi(argv[2]);
    ll bestG=LLONG_MAX,bestStrong=LLONG_MAX,bestW0=LLONG_MAX;
    int bm=0,br=0,bu=0,bv=0; vector<int> balpha;
    ll cnt=0;
    for(int m=3;m<=M;m++) for(int rho=0;rho<m;rho++){
        int hi=m-rho-1; if(hi<2) continue;
        for(int u=1;u<=hi-1;u++) for(int v=u+1;v<=hi;v++){
            auto o=eval_conc3(q,m,rho,u,v); if(!o.valid) continue; cnt++;
            if(o.G<bestG){bestG=o.G;bestStrong=o.strong;bestW0=o.W0;bm=m;br=rho;bu=u;bv=v;balpha=o.alpha;}
        }
    }
    cout<<"q "<<q<<" M "<<M<<" cnt "<<cnt<<" minG "<<bestG<<" strong "<<bestStrong<<" W0 "<<bestW0
        <<" m "<<bm<<" rho "<<br<<" u "<<bu<<" v "<<bv<<" alpha";
    for(int z:balpha) cout<<" "<<z; cout<<"\n";
    return 0;
}

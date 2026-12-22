#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }
struct Out{bool valid; ll W0,F,G,strong,R; vector<int> alpha;};
Out eval_conc3(int q,int m,int rho,int u,int v){
    if(!(1<=u && u<v && v<=m-rho-1)) return {false,0,0,0,0,0,{}};
    ll c=(ll)q*m-rho, N=c+m;
    const ll INF=(1LL<<60);
    vector<ll> mn(m,INF); mn[0]=0;
    for(int r=1;r<=q;r++){
        ll base=(ll)r*m;
        if(base>=N) break;
        for(int a=0;a<=r;a++){
            int b=r-a;
            ll z=base+(ll)a*u+(ll)b*v;
            if(z>=N) break;
            int res=(int)(z%m);
            if(z<mn[res]) mn[res]=z;
        }
    }
    int res_c1=(int)((c-1)%m);
    if(mn[res_c1] <= c-1) return {false,0,0,0,0,0,{}};
    vector<int> alpha(q+1,0); alpha[0]=1;
    for(int res=1;res<m;res++){
        ll z=mn[res];
        if(z>=N) continue;
        int j=(int)((z+rho)/m);
        if(j<1||j>q) return {false,0,0,0,0,0,{}};
        alpha[j]++;
    }
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll dq=0; for(int i=0;i<=q;i++) dq+=alpha[i];
    ll W0=3*L-(ll)q*dq+rho;
    ll ph=Phi(q,3);
    ll C=dq-alpha[q];
    ll B=q;
    ll R=2*C - (ll)q*alpha[q] + B;
    return {true,W0,W0-rho,W0-ph,W0-rho-ph,R,alpha};
}
int main(int argc,char**argv){
    int q=atoi(argv[1]); int M=atoi(argv[2]);
    ll minR=LLONG_MAX,minG=LLONG_MAX,minStrong=LLONG_MAX,maxAq=0;
    int bm=0,br=0,bu=0,bv=0; vector<int> balpha,bRalpha; int Rm=0,Rr=0,Ru=0,Rv=0;
    ll cnt=0;
    for(int m=3;m<=M;m++) for(int rho=0;rho<m;rho++){
        int hi=m-rho-1; if(hi<2) continue;
        for(int u=1;u<=hi-1;u++) for(int v=u+1;v<=hi;v++){
            auto o=eval_conc3(q,m,rho,u,v); if(!o.valid) continue; cnt++;
            if(o.alpha[q]>maxAq) maxAq=o.alpha[q];
            if(o.R<minR){minR=o.R;Rm=m;Rr=rho;Ru=u;Rv=v;bRalpha=o.alpha;}
            if(o.G<minG){minG=o.G;minStrong=o.strong;bm=m;br=rho;bu=u;bv=v;balpha=o.alpha;}
        }
    }
    cout<<"q "<<q<<" M "<<M<<" cnt "<<cnt<<" maxAq "<<maxAq<<" minR "<<minR<<" at m"<<Rm<<" rho"<<Rr<<" u"<<Ru<<" v"<<Rv<<" alpha";
    for(int z:bRalpha) cout<<" "<<z; cout<<"\n";
    cout<<"   minG "<<minG<<" strong "<<minStrong<<" at m"<<bm<<" rho"<<br<<" u"<<bu<<" v"<<bv<<"\n";
}

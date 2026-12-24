#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const ll INF=4e18;

struct Res { bool ok; int q; ll rho,absL,dq,pq,W0; vector<int> ell; vector<ll> w; };

Res eval(int m, int rho, int u, int v, int qtarget, bool need_full=true){
    // generators g1=m+u, g2=m+v ; c=qtarget*m-rho
    Res R; R.ok=false;
    ll c=1LL*qtarget*m-rho;
    ll g1=m+u, g2=m+v;
    if(g1<=0||g2<=0||g1>=c||g2>=c||g1==g2) return R;
    if(std::gcd(std::gcd((ll)m,g1),g2)!=1) return R;
    vector<ll> dist(m,INF); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq;
    pq.push({0,0});
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        int r1=(r+g1)%m; ll d1=d+g1;
        if(d1<dist[r1]){dist[r1]=d1;pq.push({d1,r1});}
        int r2=(r+g2)%m; ll d2=d+g2;
        if(d2<dist[r2]){dist[r2]=d2;pq.push({d2,r2});}
    }
    for(int r=0;r<m;r++) if(dist[r]==INF) return R;
    // c-1 must be a gap: dist[(c-1)%m] >= c
    if(dist[(c-1)%m] < c) return R;
    vector<ll> w(m);
    for(int r=0;r<m;r++){
        if(dist[r]<c) w[r]=dist[r];
        else w[r]=c + ((r - (c % m) + m)%m);
    }
    if(w[(m-1 - (c%m) + m)%m] != c + m -1) {} // top residue formula check
    ll maxw=*max_element(w.begin(),w.end());
    if(maxw != c + m -1) return R;
    vector<int> ell(m);
    for(int r=0;r<m;r++) ell[r]=(w[r]+rho)/m;
    int qmax=*max_element(ell.begin(),ell.end());
    if(qmax!=qtarget) return R;
    ll absL=0; for(int r=0;r<m;r++){ if(ell[r]>qtarget) return R; absL += qtarget-ell[r]; }
    // count primitives top and decomp total via O(m^2) only if needed
    // build set of w nonzero for membership
    // Use unordered_set<ll>
    unordered_set<ll> nz; nz.reserve(2*m);
    for(int r=1;r<m;r++) nz.insert(w[r]);
    ll prim_top=0, prim_low=0;
    // To test w_r decomposable: exists a,b nonzero with w_a+w_b=w_r.
    // Equivalent exists a nonzero with (w_r-w_a) in nz.
    for(int r=1;r<m;r++){
        ll wr=w[r]; bool dec=false;
        for(int a=1;a<m;a++){
            ll wa=w[a]; if(wa>=wr) continue;
            if(nz.count(wr-wa)){dec=true;break;}
        }
        if(!dec){ if(wr<c) prim_low++; else prim_top++; }
    }
    if(prim_low+1 != 3) return R; // n=3 concentrated
    ll dq=m-prim_top;
    ll W0=3*absL - qtarget*dq + rho;
    R.ok=true; R.q=qtarget; R.rho=rho; R.absL=absL; R.dq=dq; R.pq=prim_top; R.W0=W0; R.ell=ell; R.w=w;
    return R;
}

int main(int argc,char**argv){
    int q=argc>1?atoi(argv[1]):9;
    int M=argc>2?atoi(argv[2]):120;
    long long trials=argc>3?atoll(argv[3]):200000;
    mt19937_64 rng(12345+q);
    ll best=LLONG_MAX; tuple<int,int,int,int> bestparams;
    ll valid=0;
    for(long long t=0;t<trials;t++){
        int m=3 + rng()% (M-2);
        int rho=rng()%(m-1);
        int u=(int)(rng()%(2*m)) - rho; // in [-rho, m-rho)
        int v=(int)(rng()%(2*m)) - rho;
        if(u==0||v==0||u==v||u<u?false:false) continue;
        if(u<0||u>=m-rho) continue; if(v<0||v>=m-rho) continue;
        if(u>v) swap(u,v);
        if(u==v) continue;
        // rho chosen uniformly; u,v uniform in [-rho,m-rho)
        Res R=eval(m,rho,u,v,q,true);
        if(!R.ok) continue;
        valid++;
        if(R.W0<best){ best=R.W0; bestparams=make_tuple(m,rho,u,v);
            cerr<<"new best q="<<q<<" W0="<<best<<" m="<<m<<" rho="<<rho<<" u="<<u<<" v="<<v<<" absL="<<R.absL<<" dq="<<R.dq<<"\n";
        }
    }
    cout<<"q "<<q<<" M "<<M<<" trials "<<trials<<" valid "<<valid<<" best "<<best<<" params ";
    auto [bm,br,bu,bv]=bestparams; cout<<bm<<" "<<br<<" "<<bu<<" "<<bv<<"\n";
}

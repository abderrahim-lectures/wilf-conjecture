#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Q;
// computes profile and W0-rho for S = <m,a,b> union [c,inf), given n=3 assumed
struct Res { ll W0r; int n; int lvla, lvlb; bool ok; };
Res eval(int m,int a,int b,int c,int rho,int q){
    // Apéry of S: use Dijkstra on residues with generators m,a,b and c..c+m-1? Adding range c..c+m-1 ensures conductor.
    // But minimal generators above c are in [c,c+m); any x>=c in S. shortest path from 0 with generators a,b (and c..c+m-1 maybe expensive).
    // Easier: dist0 of <m,a,b>; X_r = min(dist0[r], c + ((r-c)%m+m)%m).
    vector<ll> dist(m, LLONG_MAX);
    priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<>> pq;
    dist[0]=0; pq.push({0,0});
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        int r1=(r+a)%m; ll d1=d+a;
        if(d1<dist[r1]){dist[r1]=d1; pq.push({d1,r1});}
        int r2=(r+b)%m; ll d2=d+b;
        if(d2<dist[r2]){dist[r2]=d2; pq.push({d2,r2});}
    }
    ll c0=*max_element(dist.begin(),dist.end())-m+1;
    // determine minimal generators below c: m plus a,b if primitive (already checked externally); but a,b may be >=c? require c>max(a,b)
    // Build X
    vector<ll> X(m);
    int alpha[64]={0};
    for(int r=0;r<m;r++){
        ll x1 = c + (((r - c)%m)+m)%m;
        ll x = min(dist[r], x1);
        X[r]=x;
        int lvl = (x==0)?0:(int)((x+rho)/m);
        if(lvl>q) lvl=q; // shouldn't
        alpha[lvl]++;
    }
    // P cap L: m,a,b (all <c). check levels
    int p[64]={0};
    // m level: (m+rho)/m = 1
    p[1]++;
    p[(a+rho)/m]++;
    p[(b+rho)/m]++;
    int n=3;
    // count decomposable elements in X_q: x in X with lvl==q (i.e. x>=c) and x not primitive
    // But alpha[q] includes X∩I_q including primitives? Our alpha counts all X; primitives in I_q are those x in X_q that are minimal generators above c, i.e. x not in <m,a,b>? Wait x can be >=c and not decomposable below c.
    // d_q = m - p_q where p_q = # P∩I_q. p_q = # x in X∩I_q that are NOT sum of two positive S elements.
    int pq_=0;
    for(int r=0;r<m;r++){
        ll x=X[r];
        if(x<c || x>=c+m) continue;
        // check decomposable: exists y in S, 1<=y<=x/2 with x-y in S
        bool dec=false;
        for(int y=1;y<=x/2 && !dec;y++){
            int ry=y%m;
            if(!(y>=c || dist[ry]==y)) continue;
            int z=(int)(x-y); int rz=z%m;
            if(z>=c || dist[rz]==z) dec=true;
        }
        if(!dec) pq_++;
    }
    // |L| = sum_{i=0}^{q-1}(q-i) alpha_i  (alpha_i counts X∩I_i)
    ll Lsize=0; for(int i=0;i<=q-1;i++) Lsize += (ll)(q-i)*alpha[i];
    int dq = m - pq_;
    ll W0 = (ll)n*Lsize - (ll)q*dq + rho;
    ll W0r = W0 - rho;
    Res res; res.W0r=W0r; res.n=n; res.lvla=(a+rho)/m; res.lvlb=(b+rho)/m; res.ok=true;
    return res;
}
int main(int argc,char**argv){
    int trials = argc>1? atoi(argv[1]):20000;
    Q = argc>2? atoi(argv[2]):10;
    int Mmax = argc>3? atoi(argv[3]):300;
    mt19937_64 rng(12345);
    ll best=LLONG_MAX; int bm=0,ba=0,bb=0,bc=0,brho=0,bla=0,blb=0;
    map<pair<int,int>,ll> bestprof;
    for(int t=0;t<trials;t++){
        int m = 10 + rng()%(Mmax-9);
        int rho = rng()%m;
        int c = Q*m - rho;
        // choose levels
        int u = 1 + rng()%(Q-1);
        int v = 1 + rng()%(Q-1);
        if(u>v) swap(u,v);
        if(u==1 && v==1) continue; // concentrated
        int da = rng()%m, db = rng()%m;
        int a = u*m - rho + da;
        int b = v*m - rho + db;
        if(a<0||b<0||a==b||a%m==0||b%m==0) continue;
        if(a<=m||b<=m) continue;
        if(a>b) swap(a,b);
        if(a>=c||b>=c) continue;
        // primitivity checks: a not in <m,b>, b not in <m,a>; also a,b not multiples of m
        bool ok=true;
        for(int s=1; s*b<=a && ok; s++) if((a-s*b)%m==0) ok=false;
        if(!ok) continue;
        for(int s=1; s*a<=b && ok; s++) if((b-s*a)%m==0) ok=false;
        if(!ok) continue;
        // check c-1 not in <m,a,b>: need dist; do quick check via eval? eval computes dist; compute inside eval and also return whether c valid.
        // We'll just compute dist quickly here to check gap and profile levels
        vector<ll> dist(m, LLONG_MAX);
        priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<>> pq;
        dist[0]=0; pq.push({0,0});
        while(!pq.empty()){
            auto [d,r]=pq.top(); pq.pop();
            if(d!=dist[r]) continue;
            int r1=(r+a)%m; ll d1=d+a;
            if(d1<dist[r1]){dist[r1]=d1; pq.push({d1,r1});}
            int r2=(r+b)%m; ll d2=d+b;
            if(d2<dist[r2]){dist[r2]=d2; pq.push({d2,r2});}
        }
        int x=c-1; if(dist[x%m]==x) continue;
        int la=(a+rho)/m, lb=(b+rho)/m;
        if(la<1||lb<1||la>Q-1||lb>Q-1) continue;
        Res r=eval(m,a,b,c,rho,Q);
        if(r.W0r<best){
            best=r.W0r; bm=m;ba=a;bb=b;bc=c;brho=rho;bla=la;blb=lb;
        }
        auto key=make_pair(la,lb);
        if(!bestprof.count(key)||r.W0r<bestprof[key]) bestprof[key]=r.W0r;
    }
    cout<<"Q="<<Q<<" best="<<best<<" m="<<bm<<" a="<<ba<<" b="<<bb<<" c="<<bc<<" rho="<<brho<<" levels="<<bla<<","<<blb<<"\n";
    vector<pair<ll,pair<int,int>>> vv;
    for(auto&kv:bestprof) vv.push_back({kv.second,kv.first});
    sort(vv.begin(),vv.end());
    for(size_t i=0;i<min<size_t>(15,vv.size());i++) cout<<"levels "<<vv[i].second.first<<","<<vv[i].second.second<<" best "<<vv[i].first<<"\n";
}

#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }

struct Eval {
    bool valid=false;
    int q=0,n=0,m=0,rho=0;
    ll c=0,L=0,dq=0,W0=0,G=0,H=0,phi=0;
    int C=0,D=0,pq=0;
    ll J=0,Lp=0;
    vector<int> alpha,p;
};

// Gens: any generating set of S below conductor including m. S = <Gens> U [c,inf), c=q*m-rho.
Eval eval_gens(int q,int m,int rho,const vector<int>& Gens){
    Eval e; e.q=q; e.m=m; e.rho=rho;
    ll c=(ll)q*m-rho; e.c=c;
    const ll INF=(1LL<<60);
    vector<ll> dist(m,INF); dist[0]=0;
    priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<>> pq;
    pq.push({0,0});
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        for(int g: Gens){
            ll nd=d+g; if(nd>c+m) continue;
            int nr=(int)(nd%m);
            if(nd<dist[nr]){ dist[nr]=nd; pq.push({nd,nr}); }
        }
    }
    auto inS=[&](ll w)->bool{
        if(w<0) return false;
        if(w>=c) return true;
        return dist[w%m]<=w;
    };
    // multiplicity check
    for(int g: Gens) if(g<m) return e;
    bool hasm=false; for(int g:Gens) if(g==m) hasm=true;
    if(!hasm) return e;
    if(inS(c-1)) return e; // conductor must be exactly c
    // Apery
    vector<ll> ap(m,INF);
    for(int r=0;r<m;r++){
        ll tail=c + (((r - (int)(c%m))%m + m)%m);
        ap[r]=min(dist[r],tail);
    }
    // primitive test for x in S: no g in Gens with 0<g<x and x-g in S
    auto primitive=[&](ll x)->bool{
        for(int g: Gens){
            if(g>=x) continue; // g<x only
            if(g<=0) continue;
            ll z=x-g;
            if(z>0 && inS(z)) return false;
        }
        return true;
    };
    vector<int> alpha(q+1,0), pprof(q+1,0);
    alpha[0]=1;
    // p_1 includes m
    pprof[1]++; // m in I_1 since rho<m
    for(int r=1;r<m;r++){
        ll w=ap[r];
        int j=(int)((w+rho)/m);
        if(j<0||j>q+1) return e;
        if(j<=q-1){
            alpha[j]++;
            if(primitive(w)) pprof[j]++;
        } else if(j==q){
            if(primitive(w)) pprof[q]++; else alpha[q]++;
        } else return e;
    }
    int n=0; for(int j=1;j<=q-1;j++) n+=pprof[j];
    int C_lt=0; for(int j=0;j<=q-1;j++) C_lt+=alpha[j];
    int pqcount=pprof[q];
    if(C_lt + (alpha[q]+pqcount) != m) return e;
    long long L=0; for(int j=0;j<=q-1;j++) L+=(ll)(q-j)*alpha[j];
    long long dq=C_lt+alpha[q];
    long long W0=(ll)n*L - (ll)q*dq + rho;
    long long phi=Phi(q,n);
    e.valid=true; e.n=n; e.L=L; e.dq=dq; e.W0=W0; e.phi=phi; e.G=W0-phi; e.H=W0-rho-phi;
    e.C=C_lt; e.pq=pqcount; e.alpha=alpha; e.p=pprof;
    ll D=0,J=0,Lp=0;
    for(int j=2;j<=q-1;j++){ int bj=alpha[j]-pprof[j]; D+=bj; J+=(ll)j*bj; }
    D+=alpha[q]; J+=(ll)q*alpha[q];
    for(int j=1;j<=q-1;j++) Lp+=(ll)(j-1)*pprof[j];
    e.D=(int)D; e.J=J; e.Lp=Lp;
    ll K=(ll)n*(n-1)*(q-1)+comb(n+q-2,q-1)-(ll)n*n;
    ll H2=K-(ll)n*Lp+(ll)(n-1)*q*D-(ll)n*J;
    if(H2!=e.H){ cerr<<"IDENTITY FAIL H "<<H2<<" vs "<<e.H<<" n "<<n<<"\n"; exit(2); }
    return e;
}

int main(int argc,char**argv){
    if(argc>=2 && string(argv[1])=="evalconc"){
        // evalconc q m rho a1 a2 ...
        int q=atoi(argv[2]),m=atoi(argv[3]),rho=atoi(argv[4]);
        vector<int> G{m};
        for(int i=5;i<argc;i++) G.push_back(m+atoi(argv[i]));
        auto e=eval_gens(q,m,rho,G);
        cout<<"valid "<<e.valid<<" q "<<e.q<<" n "<<e.n<<" m "<<e.m<<" rho "<<e.rho<<" C "<<e.C<<" D "<<e.D<<" J "<<e.J<<" Lp "<<e.Lp<<" pq "<<e.pq<<" W0 "<<e.W0<<" G "<<e.G<<" H "<<e.H<<" phi "<<e.phi<<"\nalpha";
        for(int z: e.alpha) cout<<" "<<z; cout<<"\np";
        for(int z: e.p) cout<<" "<<z; cout<<"\n";
        return 0;
    }
    if(argc>=2 && string(argv[1])=="evalgen"){
        // evalgen q m rho g1 g2 ... (g includes m)
        int q=atoi(argv[2]),m=atoi(argv[3]),rho=atoi(argv[4]);
        vector<int> G;
        for(int i=5;i<argc;i++) G.push_back(atoi(argv[i]));
        auto e=eval_gens(q,m,rho,G);
        cout<<"valid "<<e.valid<<" q "<<e.q<<" n "<<e.n<<" m "<<e.m<<" rho "<<e.rho<<" C "<<e.C<<" D "<<e.D<<" J "<<e.J<<" Lp "<<e.Lp<<" pq "<<e.pq<<" W0 "<<e.W0<<" G "<<e.G<<" H "<<e.H<<" phi "<<e.phi<<"\nalpha";
        for(int z: e.alpha) cout<<" "<<z; cout<<"\np";
        for(int z: e.p) cout<<" "<<z; cout<<"\n";
        return 0;
    }
    if(argc>=2 && string(argv[1])=="randconc"){
        // randconc trials seed qlo qhi nlo nhi mhi
        int trials=atoi(argv[2]); unsigned long long seed=stoull(argv[3]);
        int qlo=atoi(argv[4]),qhi=atoi(argv[5]),nlo=atoi(argv[6]),nhi=atoi(argv[7]),mhi=atoi(argv[8]);
        mt19937_64 rng(seed);
        ll bestH=LLONG_MAX,bestG=LLONG_MAX;
        Eval bH,bG,bprev; long long valid=0,negRq=0,minRq=0,minGprev=LLONG_MAX;
        for(int t=0;t<trials;t++){
            int q=qlo + (int)(rng()%(qhi-qlo+1));
            int n=nlo + (int)(rng()%(nhi-nlo+1)); if(n>q) continue;
            int m=3 + (int)(rng()%mhi);
            int rho=(int)(rng()%m);
            int hi=m-rho-1; if(hi<n-1) continue;
            vector<int> pool(hi); iota(pool.begin(),pool.end(),1);
            shuffle(pool.begin(),pool.end(),rng);
            vector<int> as(pool.begin(),pool.begin()+(n-1)); sort(as.begin(),as.end());
            vector<int> G{m}; for(int a:as) G.push_back(m+a);
            auto e=eval_gens(q,m,rho,G);
            if(!e.valid) continue;
            valid++;
            if(e.n>=3){
              if(e.H<bestH){bestH=e.H;bH=e;}
              if(e.G<bestG){bestG=e.G;bG=e;}
              int Cq=0; for(int j=0;j<=e.q-1;j++) Cq+=e.alpha[j];
              ll Bqm1=comb(e.n+e.q-3,e.q-1);
              ll Rq=(ll)(e.n-1)*Cq+Bqm1-(ll)e.q*e.alpha[e.q];
              if(Rq<0){ negRq++; if(Rq<minRq){minRq=Rq; bRq=e;} if(e.G-Rq<minGprev){minGprev=e.G-Rq; Eval tmp=e; tmp.G=e.G-Rq; tmp.H=e.H-Rq; bprev=tmp;} if(e.G<minGRq){minGRq=e.G; bGRq=e;} }
            }
        }
        auto print=[&](const char* tag,const Eval&e){ cout<<tag<<" H "<<e.H<<" G "<<e.G<<" q "<<e.q<<" n "<<e.n<<" m "<<e.m<<" rho "<<e.rho<<" C "<<e.C<<" D "<<e.D<<" J "<<e.J<<" Lp "<<e.Lp<<" pq "<<e.pq<<" W0 "<<e.W0<<" alpha"; for(int z:e.alpha)cout<<" "<<z; cout<<"\n"; };
        cout<<"trials "<<trials<<" valid "<<valid<<" negRq "<<negRq<<" minRq "<<minRq<<" minGprev "<<minGprev<<"\n"; print("bestH",bH); print("bestG",bG); print("bprev",bprev); print("bRq",bRq); print("bGRq",bGRq); cout<<"minGRq "<<minGRq<<"\n";
        return 0;
    }

    if(argc>=2 && string(argv[1])=="varrho"){
        int q=atoi(argv[2]),m=atoi(argv[3]);
        vector<int> as; for(int i=4;i<argc;i++) as.push_back(atoi(argv[i]));
        ll bestH=LLONG_MAX,bestG=LLONG_MAX; Eval bH,bG,bprev; int negH=0; long long negRq=0,minRq=0,minGprev=LLONG_MAX;
        for(int rho=0;rho<m;rho++){
            vector<int> G{m}; for(int a:as) G.push_back(m+a);
            auto e=eval_gens(q,m,rho,G);
            if(!e.valid) continue;
            if(e.H<0){ negH++; if(negH<=20) cout<<"negH rho "<<rho<<" H "<<e.H<<" G "<<e.G<<" alpha"; for(int z:e.alpha)cout<<" "<<z; cout<<"\n"; }
            if(e.n>=3){
              if(e.H<bestH){bestH=e.H;bH=e;}
              if(e.G<bestG){bestG=e.G;bG=e;}
              int Cq=0; for(int j=0;j<=e.q-1;j++) Cq+=e.alpha[j];
              ll Bqm1=comb(e.n+e.q-3,e.q-1);
              ll Rq=(ll)(e.n-1)*Cq+Bqm1-(ll)e.q*e.alpha[e.q];
              if(Rq<0){ negRq++; if(Rq<minRq){minRq=Rq; bRq=e;} if(e.G-Rq<minGprev){minGprev=e.G-Rq; Eval tmp=e; tmp.G=e.G-Rq; tmp.H=e.H-Rq; bprev=tmp;} if(e.G<minGRq){minGRq=e.G; bGRq=e;} }
            }
        }
        auto print=[&](const char* tag,const Eval&e){ cout<<tag<<" H "<<e.H<<" G "<<e.G<<" q "<<e.q<<" n "<<e.n<<" m "<<e.m<<" rho "<<e.rho<<" C "<<e.C<<" D "<<e.D<<" J "<<e.J<<" Lp "<<e.Lp<<" pq "<<e.pq<<" W0 "<<e.W0<<" alpha"; for(int z:e.alpha)cout<<" "<<z; cout<<"\n"; };
        cout<<"negH_count "<<negH<<"\n"; print("bestH",bH); print("bestG",bG);
        return 0;
    }

    if(argc>=2 && string(argv[1])=="randgen"){
        // randgen trials seed qlo qhi nlo nhi mhi
        int trials=atoi(argv[2]); unsigned long long seed=stoull(argv[3]);
        int qlo=atoi(argv[4]),qhi=atoi(argv[5]),nlo=atoi(argv[6]),nhi=atoi(argv[7]),mhi=atoi(argv[8]);
        mt19937_64 rng(seed);
        ll bestH=LLONG_MAX,bestG=LLONG_MAX;
        Eval bH,bG,bprev,bRq,bGRq; long long valid=0, tried=0, negRq=0, minRq=0, minGprev=LLONG_MAX, minGRq=LLONG_MAX;
        for(int t=0;t<trials;t++){
            int q=qlo+(int)(rng()%(qhi-qlo+1));
            int n=nlo+(int)(rng()%(nhi-nlo+1)); if(n>q) continue;
            int m=3+(int)(rng()%mhi);
            int rho=(int)(rng()%m);
            ll c=(ll)q*m-rho;
            if(c<=m+1) continue;
            // choose n-1 random distinct generators in [m+1,c-1]
            set<int> S;
            int guard=0;
            while((int)S.size()<n-1 && guard++<1000){
                ll span=c-1-m;
                if(span<1) break;
                int g=m+1+(int)(rng()%span);
                S.insert(g);
            }
            if((int)S.size()!=n-1) continue;
            vector<int> G{m}; for(int g:S) G.push_back(g);
            tried++;
            auto e=eval_gens(q,m,rho,G);
            if(!e.valid) continue;
            valid++;
            if(e.n>=3){
              if(e.H<bestH){bestH=e.H;bH=e;}
              if(e.G<bestG){bestG=e.G;bG=e;}
              int Cq=0; for(int j=0;j<=e.q-1;j++) Cq+=e.alpha[j];
              ll Bqm1=comb(e.n+e.q-3,e.q-1);
              ll Rq=(ll)(e.n-1)*Cq+Bqm1-(ll)e.q*e.alpha[e.q];
              if(Rq<0){ negRq++; if(Rq<minRq) minRq=Rq; if(e.G-Rq<minGprev){minGprev=e.G-Rq; Eval tmp=e; tmp.G=e.G-Rq; tmp.H=e.H-Rq; bprev=tmp;} }
            }
        }
        auto print=[&](const char* tag,const Eval&e){ cout<<tag<<" H "<<e.H<<" G "<<e.G<<" q "<<e.q<<" n "<<e.n<<" m "<<e.m<<" rho "<<e.rho<<" C "<<e.C<<" D "<<e.D<<" J "<<e.J<<" Lp "<<e.Lp<<" pq "<<e.pq<<" W0 "<<e.W0<<" alpha"; for(int z:e.alpha)cout<<" "<<z; cout<<" p"; for(int z:e.p)cout<<" "<<z; cout<<"\n"; };
        cout<<"tried "<<tried<<" valid "<<valid<<" negRq "<<negRq<<" minRq "<<minRq<<" minGprev "<<minGprev<<"\n"; print("bestH",bH); print("bestG",bG); print("bprev",bprev); print("bRq",bRq); print("bGRq",bGRq); cout<<"minGRq "<<minGRq<<"\n";
        return 0;
    }
    cerr<<"unknown mode\n"; return 1;
}

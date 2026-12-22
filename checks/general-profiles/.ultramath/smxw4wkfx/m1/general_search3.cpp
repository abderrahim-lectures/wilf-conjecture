#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }

struct Eval {
    bool valid=false; int q=0,n=0,m=0,rho=0; ll c=0,L=0,W0=0,G=0,H=0,phi=0,Rq=0,Gprev=0,sumR8=0;
    int C=0,D=0,pq=0; ll J=0,Lp=0;
    vector<int> alpha,p;
};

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
    auto inS=[&](ll w)->bool{ if(w<0) return false; if(w>=c) return true; return dist[w%m]<=w; };
    for(int g:Gens) if(g<m) return e;
    bool hasm=false; for(int g:Gens) if(g==m) hasm=true; if(!hasm) return e;
    if(inS(c-1)) return e;
    vector<ll> ap(m,INF);
    for(int r=0;r<m;r++){ ll tail=c + (((r - (int)(c%m))%m + m)%m); ap[r]=min(dist[r],tail); }
    auto primitive=[&](ll x)->bool{
        for(int g:Gens){ if(g<=0||g>=x) continue; ll z=x-g; if(z>0 && inS(z)) return false; }
        return true;
    };
    vector<int> alpha(q+1,0), p(q+1,0); alpha[0]=1; p[1]++;
    for(int r=1;r<m;r++){
        ll w=ap[r]; int j=(int)((w+rho)/m);
        if(j<0||j>q+1) return e;
        if(j<=q-1){ alpha[j]++; if(primitive(w)) p[j]++; }
        else if(j==q){ if(primitive(w)) p[q]++; else alpha[q]++; }
        else return e;
    }
    int n=0; for(int j=1;j<=q-1;j++) n+=p[j];
    int C=0; for(int j=0;j<=q-1;j++) C+=alpha[j];
    if(C+alpha[q]+p[q]!=m) return e;
    ll L=0; for(int j=0;j<=q-1;j++) L+=(ll)(q-j)*alpha[j];
    ll dq=C+alpha[q]; ll W0=(ll)n*L-(ll)q*dq+rho; ll phi=Phi(q,n);
    ll D=alpha[q], J=(ll)q*alpha[q]; for(int j=2;j<=q-1;j++){ int bj=alpha[j]-p[j]; D+=bj; J+=(ll)j*bj; }
    ll Lp=0; for(int j=1;j<=q-1;j++) Lp+=(ll)(j-1)*p[j];
    e.valid=true; e.n=n; e.L=L; e.W0=W0; e.phi=phi; e.G=W0-phi; e.H=e.G-rho;
    e.C=C; e.D=(int)D; e.pq=p[q]; e.J=J; e.Lp=Lp; e.alpha=alpha; e.p=p;
    ll Bqm1=comb(n+q-3,q-1);
    e.Rq=(ll)(n-1)*C+Bqm1-(ll)q*alpha[q];
    e.Gprev=e.G-e.Rq;
    { ll acc=0; ll Cj=0; for(int j=0;j<=q;j++){ Cj+=alpha[j]; if(j>=8){ acc+=(ll)(n-1)*(Cj-alpha[j]) - (ll)j*alpha[j] + comb(n+j-3,j-1); } } e.sumR8=acc; }
    // identity check H formula
    ll K=(ll)n*(n-1)*(q-1)+comb(n+q-2,q-1)-(ll)n*n;
    ll H2=K-(ll)n*Lp+(ll)(n-1)*q*D-(ll)n*J;
    if(H2!=e.H){ cerr<<"H identity fail\n"; exit(2); }
    return e;
}

void print_eval(const char* tag,const Eval&e){
    cout<<tag<<" H "<<e.H<<" G "<<e.G<<" Rq "<<e.Rq<<" sumR8 "<<e.sumR8<<" Gprev "<<e.Gprev<<" q "<<e.q<<" n "<<e.n<<" m "<<e.m<<" rho "<<e.rho<<" C "<<e.C<<" D "<<e.D<<" J "<<e.J<<" Lp "<<e.Lp<<" pq "<<e.pq<<" W0 "<<e.W0<<" alpha";
    for(int z:e.alpha) cout<<" "<<z; cout<<" p"; for(int z:e.p) cout<<" "<<z; cout<<"\n";
}

int main(int argc,char**argv){
    if(argc<9){ cerr<<"usage: run trials seed qlo qhi nlo nhi mhi\n"; return 1; }
    long long trials=atoll(argv[1]); unsigned long long seed=stoull(argv[2]);
    int qlo=atoi(argv[3]),qhi=atoi(argv[4]),nlo=atoi(argv[5]),nhi=atoi(argv[6]),mhi=atoi(argv[7]);
    bool onlyp=false; if(argc>8) onlyp=atoi(argv[8]);
    mt19937_64 rng(seed);
    map<pair<int,int>, Eval> bestG,bestH;
    map<pair<int,int>, long long> cnt, negRq, minRq;
    map<pair<int,int>, Eval> bRq,bGRq,bSumR;
    long long valid=0; long long minRhoMinusD=LLONG_MAX, minHplusD=LLONG_MAX; Eval bRhoD,bHD;
    for(long long t=0;t<trials;t++){
        int q=qlo+(int)(rng()%(qhi-qlo+1));
        int n=nlo+(int)(rng()%(nhi-nlo+1)); if(n>q) continue;
        int m=3+(int)(rng()%mhi);
        int rho; if(argc>9) rho=atoi(argv[9]); else rho=(int)(rng()%m);
        ll c=(ll)q*m-rho; if(c<=m+1) continue;
        set<int> S; int guard=0;
        while((int)S.size()<n-1 && guard++<1000){ ll span=c-1-m; int g=m+1+(int)(rng()%span); S.insert(g); }
        if((int)S.size()!=n-1) continue;
        vector<int> G{m}; for(int g:S) G.push_back(g);
        auto e=eval_gens(q,m,rho,G);
        if(!e.valid) continue;
        // Additionally filter exact profile count not necessary; e.n computed
        valid++;
        auto key=make_pair(e.q,e.n);
        cnt[key]++;
        if(e.n>=3){
          if(e.H<0 && (long long)e.rho-e.D < minRhoMinusD){ minRhoMinusD=(long long)e.rho-e.D; bRhoD=e; }
          if(e.H+e.D < minHplusD){ minHplusD=e.H+e.D; bHD=e; }
        }
        if(e.G<0 || e.H<0 || e.Rq<0){ /* track */ }
        auto itSR=bSumR.find(key); if(itSR==bSumR.end() || e.sumR8<itSR->second.sumR8) bSumR[key]=e;
        auto it=bestG.find(key); if(it==bestG.end() || e.G<it->second.G) bestG[key]=e;
        auto it2=bestH.find(key); if(it2==bestH.end() || e.H<it2->second.H) bestH[key]=e;
        if(e.Rq<0){
            negRq[key]++;
            auto it3=minRq.find(key);
            if(it3==minRq.end() || e.Rq<it3->second){ minRq[key]=e.Rq; bRq[key]=e; }
            auto it4=bGRq.find(key);
            if(it4==bGRq.end() || e.G<it4->second.G) bGRq[key]=e;
        }
    }
    cout<<"valid "<<valid<<" minRhoMinusD(H<0) "<<minRhoMinusD<<" minHplusD "<<minHplusD<<"\n"; if(minRhoMinusD<1000000000){print_eval("bRhoD",bRhoD);} print_eval("bHD",bHD);
    for(auto &kv: bestG){
        if(onlyp && kv.second.n<3) continue;
        auto key=kv.first;
        cout<<"=== q "<<key.first<<" n "<<key.second<<" count "<<cnt[key]<<" negRq "<<negRq[key]<<"\n";
        print_eval("bestG",kv.second);
        print_eval("bestH",bestH[key]);
        if(negRq[key]){ print_eval("minRqcase",bRq[key]); print_eval("minG_Rqneg",bGRq[key]); }
        print_eval("minSumR8",bSumR[key]);
    }
    return 0;
}

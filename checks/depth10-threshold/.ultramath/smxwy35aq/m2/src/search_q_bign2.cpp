// Targeted randomized search for support {1,2}, p2>=1, W0<0 at fixed q range.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
static const ll INF=4e18;

int main(int argc,char**argv){
    long long trials=argc>1?atoll(argv[1]):2000000;
    int qlo=argc>2?atoi(argv[2]):10, qhi=argc>3?atoi(argv[3]):12;
    int mmax=argc>4?atoi(argv[4]):120;
    mt19937_64 rng(argc>5?atoll(argv[5]):20261221);
    ll bestW=LLONG_MAX; string bestDesc; ll valid=0,neg=0;
    vector<ll> bestByQ(qhi+2, LLONG_MAX); vector<string> bestDescByQ(qhi+2);
    for(long long t=0;t<trials;t++){
        int m=4+rng()%(mmax-3);
        int nb=1+rng()% min(m-1,25);
        vector<int> ds;
        while((int)ds.size()<nb){ int d=1+rng()%(2*m-1); bool dup=false; for(int e:ds) if(e==d){dup=true;break;} if(!dup) ds.push_back(d);}
        sort(ds.begin(),ds.end());
        vector<int> gens; gens.push_back(m); for(int d:ds) gens.push_back(m+d);
        // Apéry T
        vector<ll> dist(m,INF); dist[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        int cnt=0;
        while(!pq.empty()){
            auto [du,u]=pq.top(); pq.pop(); if(du!=dist[u]) continue;
            for(int g:gens){ if(g%m==0) continue; int v=(u+g)%m; ll nd=du+g; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});}}
        }
        ll wmax=*max_element(dist.begin(),dist.end());
        if(wmax>=INF/2) continue;
        ll cT=wmax-m+1;
        int q=qlo + (int)(rng()%(qhi-qlo+1));
        int rho=rng()%m;
        ll c=(ll)q*m-rho;
        if(c<=m || c>cT) continue;
        if(c-1>=dist[(c-1)%m]) continue; // c-1 must be gap of T
        // w of S
        vector<ll> w(m);
        for(int i=0;i<m;i++){
            ll fill=c + ((ll)i - (c%m) + m)%m;
            w[i]=min(dist[i],fill);
        }
        // check primitives below c are exactly gens? Actually support check via dec Apéry; but P below c might include non-Apéry primitives? No all primitives below c are Apéry (plus m).
        vector<char> dec(m,false);
        for(int a=1;a<m;a++) for(int b=a;b<m;b++){
            ll s=w[a]+w[b]; int r=(int)(s%m); if(r!=0 && w[r]==s) dec[r]=true;
        }
        // Need also elements below c: are there primitives not in w? no.
        int p[300]={0}; int nn=0; bool bad=false;
        for(int i=1;i<m;i++) if(!dec[i]){
            int j=(int)((w[i]+rho)/m); if(j>=300){bad=true;break;} p[j]++;
            if(w[i]<c) nn++;
        }
        if(bad) continue;
        p[1]++; nn++;
        if(nn<2 || p[2]<1) continue;
        bool supp=true; for(int j=3;j<=q-1;j++) if(p[j]!=0){supp=false;break;}
        if(!supp) continue;
        valid++;
        ll L=0; for(int i=0;i<m;i++){ int j=(int)((w[i]+rho)/m); if(j<q) L+=(ll)(q-j); }
        int pqv=p[q];
        ll W0=(ll)nn*L - c + (ll)q*pqv;
        if(W0<bestByQ[q]){
            bestByQ[q]=W0;
            char buf[512]; snprintf(buf,sizeof buf,"q=%d m=%d c=%lld rho=%d n=%d pq=%d L=%lld gens=",q,m,c,rho,nn,pqv,L);
            string s=buf; for(int g:gens) s+=to_string(g)+","; bestDescByQ[q]=s;
            if(W0<0){ cout<<"NEG W0="<<W0<<" "<<s<<"\n"; neg++; }
        }
    }
    cout<<"trials="<<trials<<" valid="<<valid<<" neg="<<neg<<"\n";
    for(int q=qlo;q<=qhi;q++) if(bestByQ[q]<LLONG_MAX) cout<<"BEST "<<bestDescByQ[q]<<" W0="<<bestByQ[q]<<"\n";
}

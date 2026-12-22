// Random search over (m, B, c) constructing S=<A> U [c,inf), support {1,2}, p2>=1.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
static const ll INF=4e18;
int main(int argc,char**argv){
    long long trials=argc>1?atoll(argv[1]):1000000;
    int mmax=argc>2?atoi(argv[2]):80;
    int qmax=argc>3?atoi(argv[3]):30;
    mt19937_64 rng(argc>4?atoll(argv[4]):987654321);
    vector<ll> minW(qmax+2, LLONG_MAX); vector<string> argW(qmax+2);
    ll valid=0, neg=0;
    for(long long t=0;t<trials;t++){
        int m=4+rng()%(mmax-3);
        int nb=1+rng()% min(m-1,4); // |B|
        // choose d's distinct in [1, 2m)
        vector<int> ds; 
        while((int)ds.size()<nb){ int d=1+rng()%(2*m-1); bool dup=false; for(int e:ds) if(e==d) dup=true; if(!dup) ds.push_back(d);}
        sort(ds.begin(),ds.end());
        vector<int> gens; gens.push_back(m); for(int d:ds) gens.push_back(m+d);
        // Apéry T
        vector<ll> dist(m,INF); dist[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        while(!pq.empty()){
            auto [du,u]=pq.top(); pq.pop(); if(du!=dist[u]) continue;
            for(int g:gens){ if(g%m==0) continue; int v=(u+g)%m; ll nd=du+g; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});}}
        }
        ll wmax=*max_element(dist.begin(),dist.end());
        if(wmax>=INF/2) continue;
        ll cT=wmax-m+1;
        // choose q and rho
        int q=3+rng()%(qmax-2);
        int rho=rng()%m;
        ll c=(ll)q*m-rho;
        if(c<=m || c>cT+ m) { if(c>cT) continue; }
        if(c>cT) continue;
        // require c-1 not in T (gap) -> x in T iff x>=dist[x%m]
        if(c-1>=dist[(c-1)%m]) continue;
        // Apéry of S
        vector<ll> w(m);
        for(int i=0;i<m;i++){
            ll fill=c + ((i - (int)(c%m))%m + m)%m;
            w[i]=min(dist[i],fill);
        }
        // decomposable
        vector<char> dec(m,false);
        for(int a=1;a<m;a++) for(int b=a;b<m;b++){
            ll s=w[a]+w[b]; int r=(int)(s%m); if(r!=0 && w[r]==s) dec[r]=true;
        }
        int p[200]={0}; int nn=0;
        for(int i=1;i<m;i++) if(!dec[i]){
            int j=(int)((w[i]+rho)/m); if(j<200) p[j]++;
            if(w[i]<c) nn++;
        }
        p[1]++; nn++;
        if(nn<2 || p[2]<1) continue;
        bool supp=true; for(int j=3;j<=q-1;j++) if(p[j]!=0){supp=false;break;}
        if(!supp) continue;
        // require multiplicity m: min positive S element is m? gens include m and others>=m+1; but w? S contains m yes; multiplicity of S = min positive element in S; could be <m from fill? fill>=c>m; T min positive = m. ok.
        valid++;
        ll L=0; for(int i=0;i<m;i++){ int j=(int)((w[i]+rho)/m); if(j<q) L+=(ll)(q-j); }
        int pqv=p[q];
        ll W0=(ll)nn*L - c + (ll)q*pqv;
        if(W0<minW[q]){
            minW[q]=W0;
            char buf[512]; snprintf(buf,sizeof buf,"m=%d c=%lld rho=%d n=%d pq=%d L=%lld gens=",m,c,rho,nn,pqv,L);
            string s=buf; for(int g:gens) s+=to_string(g)+",";
            argW[q]=s;
        }
        if(W0<0){ neg++; if(neg<=20) cout<<"NEG q="<<q<<" W0="<<W0<<" "<<argW[q]<<"\n"; }
    }
    cout<<"trials="<<trials<<" valid="<<valid<<" neg="<<neg<<"\n";
    for(int q=3;q<=qmax;q++) if(minW[q]<LLONG_MAX) cout<<"q="<<q<<" minW0="<<minW[q]<<" "<<argW[q]<<"\n";
}

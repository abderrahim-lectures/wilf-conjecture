// Exact randomized search over S = <A> U [c,inf), support {1,2}, p_2>=1.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
static const ll INF=4e18;
int main(int argc,char**argv){
    int trials=argc>1?atoi(argv[1]):200000;
    int mmax=argc>2?atoi(argv[2]):60;
    mt19937_64 rng(12345);
    ll bestW=LLONG_MAX; vector<int> bestA; int bestc=0,bestq=0,bestrho=0,bestn=0,bestpq=0,bestL=0;
    ll found=0, valid=0;
    for(int t=0;t<trials;t++){
        int m=4+rng()% (mmax-3);
        int n=2+rng()% (min(m-1,5)); // n-1 = |B| between 1 and min(m-1,4)
        int nb=n-1;
        // choose nb distinct d in [1, 2m-1)
        set<int> ds;
        while((int)ds.size()<nb){ int d=1+rng()%(2*m-1); ds.insert(d);}
        vector<int> gens; gens.push_back(m);
        for(int d:ds) gens.push_back(m+d);
        // compute Apéry of T=<gens> by Dijkstra on residues
        vector<ll> dist(m,INF); dist[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        while(!pq.empty()){
            auto [du,u]=pq.top(); pq.pop();
            if(du!=dist[u]) continue;
            for(int g:gens){ if(g%m==0) continue; int v=(u+g)%m; ll nd=du+g; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});}}
        }
        bool ok=true; for(int i=0;i<m;i++) if(dist[i]>=INF/2) ok=false;
        if(!ok) continue;
        ll wmax=*max_element(dist.begin(),dist.end());
        ll cT=wmax-m+1;
        // sample c in [m+1, cT] with c-1 not in T (conductor exactly c)
        // choose random q,rho maybe
        int tries=3;
        for(int tt=0;tt<tries;tt++){
            ll c;
            if(cT<=m+1) c=m+1;
            else c=m+1 + rng()%(cT-m);
            // c-1 not in T: check if c-1 >= dist[(c-1)%m]? Actually x in T iff x>=dist[x%m]
            if(c-1>=dist[(c-1)%m]) continue;
            int q=(int)((c+m-1)/m); ll rho=(ll)q*m-c;
            if(q<3||q>60) continue;
            // Apéry of S = T U [c,inf)
            vector<ll> w(m);
            for(int i=0;i<m;i++){
                ll fill=c + ((i - c)%m + m)%m; // smallest >=c congruent i mod m
                w[i]=min(dist[i],fill);
            }
            // decomposable
            vector<char> dec(m,false);
            // check all pairs a,b with a<=b
            for(int a=1;a<m;a++) for(int b=a;b<m;b++){
                ll s=w[a]+w[b]; int r=(int)(s%m); if(r!=0 && w[r]==s) dec[r]=true;
            }
            // primitives below c and levels
            int p[128]={0}; int nn=0;
            for(int i=1;i<m;i++) if(!dec[i]){
                int j=(int)((w[i]+rho)/m); if(j<128) p[j]++;
                if(w[i]<c) nn++;
            }
            p[1]++; nn++;
            if(nn<2 || p[2]<1) continue;
            bool supp=true; for(int j=3;j<=q-1;j++) if(p[j]!=0){supp=false;break;}
            if(!supp) continue;
            // also need A to be exactly primitives below c? Our S primitives below c from dec check yes by definition of S; but we constructed S from gens; w computes true Apéry of S? Yes since S=T U [c,inf), Apéry min.
            // require multiplicity m (min positive S = m? T generators all >=m yes)
            valid++;
            int pq=p[q];
            ll L=0; for(int i=0;i<m;i++){ int j=(int)((w[i]+rho)/m); if(j<q) L+=(ll)(q-j); }
            // |L| = sum over all S elements <c: from Apéry translates
            ll W0=(ll)nn*L - c + (ll)q*pq;
            if(W0<bestW){ bestW=W0; bestA=gens; bestc=(int)c; bestq=q; bestrho=(int)rho; bestn=nn; bestpq=pq; bestL=L;}
            if(W0<0){
                cout<<"NEG W0="<<W0<<" m="<<m<<" c="<<c<<" q="<<q<<" rho="<<rho<<" n="<<nn<<" pq="<<pq<<" L="<<L<<" gens=";
                for(int g:gens) cout<<g<<","; cout<<"\n";
                found++;
            }
        }
    }
    cout<<"trials="<<trials<<" valid="<<valid<<" neg="<<found<<" bestW="<<bestW<<" A=";
    for(int g:bestA) cout<<g<<","; cout<<" c="<<bestc<<" q="<<bestq<<" rho="<<bestrho<<" n="<<bestn<<" pq="<<bestpq<<" L="<<bestL<<"\n";
}

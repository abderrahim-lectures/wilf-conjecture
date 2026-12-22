#include <bits/stdc++.h>
using namespace std;
const long long INF = (1LL<<60);
struct Res { int m,q,rho,n,L,dq; long long W0,W; vector<int> p,alpha; };

bool eval(int m, const vector<int>& gens, int c, Res &R){
    vector<long long> dist(m, INF); dist[0]=0;
    priority_queue<pair<long long,int>, vector<pair<long long,int>>, greater<>> pq;
    pq.push({0,0});
    vector<int> gs; gs.reserve(gens.size());
    for(int g: gens){ if(g>0 && g%m) gs.push_back(g); }
    sort(gs.begin(), gs.end()); gs.erase(unique(gs.begin(),gs.end()), gs.end());
    while(!pq.empty()){
        auto [d,u]=pq.top(); pq.pop();
        if(d!=dist[u]) continue;
        for(int g: gs){ int v=(u+g)%m; long long nd=d+g; if(nd<dist[v]){ dist[v]=nd; pq.push({nd,v}); } }
    }
    vector<long long> w(m);
    for(int i=0;i<m;i++){
        long long fill = c + ((i - c)%m + m)%m;
        w[i]=min(dist[i], fill);
    }
    auto inS=[&](long long x)->bool{ if(x<0) return false; return x>=w[x%m]; };
    if(!inS(c) || inS(c-1)) return false;
    for(int i=0;i<m;i++) if(w[i]>0 && w[i]<m) return false;
    int q=(c+m-1)/m, rho=q*m-c;
    if(rho<0||rho>=m) return false;
    long long maxw=c+m-1;
    // present values of Apéry elements
    // mark sums of two nonzero Apéry elements <= maxw
    vector<long long> small;
    for(int i=1;i<m;i++) if(w[i]<=maxw) small.push_back(w[i]);
    // value -> index map using unordered or since values up to 660, vector<char>
    vector<char> isAp(maxw+1,0);
    for(int i=0;i<m;i++) if(w[i]<=maxw) isAp[w[i]]=1;
    vector<char> isSum(maxw+1,0);
    int s=small.size();
    for(int i=0;i<s;i++){
        long long a=small[i];
        for(int j=i;j<s;j++){
            long long z=a+small[j];
            if(z>maxw) break; // small sorted? need sort
            if(isAp[z]) isSum[z]=1;
        }
    }
    vector<int> p(q+1,0), alpha(q+1,0);
    int n=0; long long L=0, dq=0;
    for(int i=1;i<m;i++){
        int j=(int)((w[i]+rho)/m);
        bool prim = !isSum[w[i]];
        if(j<=q-1){ alpha[j]++; if(prim){ p[j]++; n++; } }
        else { if(!prim) alpha[q]++; else p[q]++; }
        if(j<=q-1) alpha[0]=1;
    }
    alpha[0]=1;
    p[1]+=1; n+=1; // multiplicity m is primitive in level 1
    for(int j=0;j<=q;j++){ if(j<=q-1){ L += (long long)(q-j)*alpha[j]; } dq += alpha[j]; }
    long long W0=(long long)n*L-(long long)q*dq+rho;
    long long W=(long long)(n+p[q])*L-c;
    R={m,q,rho,n,(int)L,(int)dq,W0,W,p,alpha};
    return true;
}

int main(int argc,char**argv){
    int trials = argc>1? atoi(argv[1]) : 50000;
    mt19937 rng(987654321);
    long long bestW0=LLONG_MAX; int bestm=-1,bestq=-1; int found=0; long long valid=0, suppcnt=0, byq[20]={0}; long long minW0[20]; for(int i=0;i<20;i++) minW0[i]=LLONG_MAX;
    for(int t=0;t<trials;t++){
        int m = 5 + rng()%36; // 5..40
        int q = 4 + rng()%7;  // 4..10
        int rho = rng()% (m-1);
        int c = q*m - rho;
        int A = rng()%3;
        int B = 1 + rng()%3;
        vector<int> gens; gens.push_back(m);
        set<int> used;
        bool ok=true;
        for(int i=0;i<A;i++){
            int range = m-rho-1; if(range<=0){ ok=false; break; }
            int tries=0;
            while(true){
                int delta = 1 + rng()%range;
                int x=m+delta;
                if(!used.count(x)){ used.insert(x); gens.push_back(x); break; }
                if(++tries>20){ ok=false; break; }
            }
            if(!ok) break;
        }
        if(!ok) continue;
        for(int i=0;i<B;i++){
            int tries=0;
            while(true){
                int delta = rng()%m;
                int x=3*m-rho+delta;
                if(!used.count(x)){ used.insert(x); gens.push_back(x); break; }
                if(++tries>20){ ok=false; break; }
            }
            if(!ok) break;
        }
        if(!ok) continue;
        Res R;
        if(!eval(m,gens,c,R)) continue;
        if(R.q!=q || R.rho!=rho) continue; valid++;
        
        bool supp = (R.p[3]>0);
        for(int j=1;j<q;j++) if(j!=1 && j!=3 && R.p[j]>0) supp=false;
        if(!supp) continue; suppcnt++; byq[q]++; if(R.W0<minW0[q]) minW0[q]=R.W0;
        if(R.W0<0){
            found++;
            if(R.W0<bestW0 || (R.W0==bestW0 && R.m<bestm) || (R.W0==bestW0 && R.m==bestm && R.q<bestq)){
                bestW0=R.W0; bestm=R.m; bestq=R.q;
                cout<<"FOUND W0="<<R.W0<<" m="<<m<<" q="<<q<<" rho="<<rho<<" n="<<R.n<<" p=";
                for(int j=1;j<q;j++) cout<<R.p[j]<<",";
                cout<<" alpha="; for(int j=1;j<=q;j++) cout<<R.alpha[j]<<",";
                cout<<" gens="; for(int g:gens) cout<<g<<",";
                cout<<" L="<<R.L<<" dq="<<R.dq<<" W="<<R.W<<"\n";
                cout.flush();
            }
            if(found>100) break;
        }
    }
    cerr<<"done trials="<<trials<<" valid="<<valid<<" supp="<<suppcnt<<" found="<<found<<" bestW0="<<bestW0<<"\n"; for(int i=0;i<12;i++) if(byq[i]) cerr<<"q="<<i<<" supp="<<byq[i]<<" minW0="<<minW0[i]<<"\n";
    return 0;
}

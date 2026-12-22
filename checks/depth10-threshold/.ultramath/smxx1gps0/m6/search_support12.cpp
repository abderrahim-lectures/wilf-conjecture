// Random search over support-{1,2} profiles with b1 level-1 primitives (>m)
// and b2 level-2 primitives, q fixed.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
    int q=argc>1?atoi(argv[1]):10;
    int b1=argc>2?atoi(argv[2]):1;
    int b2=argc>3?atoi(argv[3]):1;
    int samples=argc>4?atoi(argv[4]):20000;
    int Mmax=argc>5?atoi(argv[5]):500;
    unsigned long long seed=argc>6?stoull(argv[6]):4242;
    mt19937_64 rng(seed);
    ll best=LLONG_MAX; vector<ll> bestpar;
    const ll INF=4e18;
    int n=1+b1+b2;
    auto comb=[&](int a,int b){ if(b<0||b>a)return 0LL; ll r=1; for(int i=0;i<b;i++) r=r*(a-i)/(i+1); return r; };
    auto phi=[&](int nn){ return (ll)nn*nn - comb(nn+q-2,q-1); };
    for(int it=0;it<samples;it++){
        int m= 3 + (int)(rng()%(Mmax-2));
        int eps=2 + (int)(rng()%(m-2)); // eps>=2 so level1 >m possible
        // choose b1 distinct alpha in [1,eps-1]
        if(eps-1 < b1) continue;
        set<int> alphas;
        while((int)alphas.size()<b1) alphas.insert(1+(int)(rng()%(eps-1)));
        set<int> deltas;
        while((int)deltas.size()<b2) deltas.insert((int)(rng()%m));
        vector<int> B;
        for(int a:alphas) B.push_back(m+a);
        for(int d:deltas) B.push_back(m+eps+d);
        sort(B.begin(),B.end());
        if(unique(B.begin(),B.end())!=B.end()) continue;
        ll c=(ll)(q-1)*m+eps;
        vector<ll> w(m,INF); w[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        vector<int> gens; gens.push_back(m); for(int b:B) gens.push_back(b);
        while(!pq.empty()){ auto [d,r]=pq.top();pq.pop(); if(d!=w[r])continue; for(int g:gens){int nr=(r+g)%m; ll nd=d+g; if(nd<w[nr]){w[nr]=nd;pq.push({nd,nr});}}}
        for(int r=0;r<m;r++){ ll cand=c+((r-(int)(c%m)+m)%m); if(cand<w[r]) w[r]=cand; }
        ll c2=*max_element(w.begin(),w.end())-m+1;
        if(c2!=c) continue;
        ll rho=(ll)q*m-c;
        // profile check: B elements levels
        bool ok=true; int p1=1,p2=0; for(int b:B){ int j=(int)((b+rho)/m); if(j==1)p1++; else if(j==2)p2++; else ok=false; }
        if(!ok||p1!=1+b1||p2!=b2) continue;
        unordered_map<ll,int> minr;
        function<void(int,int,ll,int)> rec=[&](int idx,int left,ll s,int r){
            if(left==0){ if(w[s%m]==s && s<c+m){ auto it=minr.find(s); if(it==minr.end()||r<it->second) minr[s]=r;} return; }
            if(idx>=(int)B.size()) return;
            for(int k=0;k<=left;k++) rec(idx+1,left-k,s+(ll)k*B[idx],r);
        };
        for(int r=2;r<=q;r++) rec(0,r,0,r);
        map<int,ll> bj;
        for(auto &[x,r]:minr) if(r>=2){ int j=(int)((x+rho)/m); bj[j]++; }
        ll Lp=1*(p1-1)+2*(p2-1); // p1 weight0, p2 weight1? Lp=sum (j-1)p_j = 0*p1+1*p2
        Lp=p2*1;
        ll K=(ll)n*(n-1)*(q-1)-(ll)n*Lp;
        ll val=K; for(auto &[j,v]:bj) val += ((ll)n*(q-j)-q)*v;
        if(val<best){ best=val; bestpar.clear(); bestpar={m,eps,(ll)p1,(ll)p2}; for(int a:alphas)bestpar.push_back(a); bestpar.push_back(-1); for(int d:deltas)bestpar.push_back(d);
            cerr<<"new best "<<best<<" q="<<q<<" b1="<<b1<<" b2="<<b2<<" m="<<m<<" eps="<<eps<<" alphas"; for(int a:alphas)cerr<<" "<<a; cerr<<" deltas"; for(int d:deltas)cerr<<" "<<d; cerr<<" bj"; for(auto&[j,v]:bj)cerr<<" ("<<j<<":"<<v<<")"; cerr<<"\n";
        }
    }
    cout<<"BEST q="<<q<<" b1="<<b1<<" b2="<<b2<<" n="<<n<<" val="<<best<<" Phi="<<phi(n)<<" Phi-nLp? Lp="<<b2<<"\n";
    return 0;
}

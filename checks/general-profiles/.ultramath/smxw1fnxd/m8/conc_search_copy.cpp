#include <bits/stdc++.h>
using namespace std;
using ll=long long;

struct Res { ll marginStrong, marginOrd; vector<int> alpha; ll L,d,W0,rho,c; int m,q,n; bool valid; };

ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++){ r=r*(a-b+i)/i; } return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }

Res eval(int q,int m,int rho, vector<int> as){ // xs = m+a_i
    int n=as.size()+1;
    ll c=(ll)q*m-rho;
    // minSum per residue from nonneg sums of xs (0 allowed)
    const ll INF=4e18;
    vector<ll> dist(m,INF); dist[0]=0;
    // Dijkstra with unbounded generators xs; weights x
    priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<>> pq;
    pq.push({0,0});
    vector<int> xs; for(int a:as) xs.push_back(m+a);
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        // if d is large > c+m no need expand? but residue min sum could be huge; we only care up to c+m
        if(d> c + m) continue;
        for(int x: xs){
            ll nd=d+x; int nr=(int)(nd % m);
            if(nd<dist[nr] && nd<=c+m+2*m){ dist[nr]=nd; pq.push({nd,nr}); }
        }
    }
    // check conductor c-1 not in S: S membership w iff dist[w%m]<=w (dist from xs, m multiples free)
    auto inS=[&](ll w)->bool{ if(w<0) return false; return dist[w % m] <= w; };
    if(inS(c-1)) return {0,0,{},0,0,0,0,c,m,q,n,false};
    // Apéry per residue: min(dist[r], c+((r-c)%m)), but dist[r] may INF
    vector<ll> ap(m);
    for(int r=0;r<m;r++){
        ll z2 = c + (((r - (int)(c % m)) % m + m) % m);
        ap[r]=min(dist[r], z2);
    }
    // check Apéry elements are distinct residues trivially; and z2 for uncovered
    // alpha
    vector<int> alpha(q+1,0); alpha[0]=1;
    // build set of Apéry elements in I_q and decomposability via sums of nonzero Apéry
    // collect Apéry values sorted/pairs
    vector<ll> apv; apv.reserve(m);
    for(int r=0;r<m;r++) if(ap[r]>0) apv.push_back(ap[r]);
    // sort apv
    sort(apv.begin(),apv.end());
    // decomposition set in I_q: sums u+v of nonzero Apéry that land in I_q and equal some Apéry? z=u+v must be Apéry to count? If u+v∈I_q and in S, any element of I_q is in S; but z must be Apéry? If z=u+v with u,v nonzero Apéry, z=m? Since u+v-m = u+(v-m)? v-m∉S not helpful; u+v could be decomposable but not Apéry (if u+v-m∈S). We only count decomposable Apéry, i.e., z∈Ap∩I_q. So check z is in Ap set.
    // use unordered_set or since Ap elements distinct residues: z Apéry iff z==ap[z % m] (as ll).
    unordered_set<ll> decomp;
    for(size_t i=0;i<apv.size();i++){
        for(size_t j=i;j<apv.size();j++){
            ll z=apv[i]+apv[j];
            if(z>=c && z<c+m && ap[z % m]==z) decomp.insert(z);
            if(z>=c+m) break; // apv sorted, j increasing
        }
    }
    for(int r=0;r<m;r++){
        ll z=ap[r];
        if(z==0) continue;
        int j=(int)((z+rho)/m);
        if(j<=0||j>q) return {0,0,{},0,0,0,0,c,m,q,n,false};
        if(j<=q-1) alpha[j]++;
        else { // j==q
            if(decomp.count(z)) alpha[q]++; // decomposable
            // else primitive P_q
        }
    }
    ll L=0; for(int i=0;i<q;i++) L += (ll)(q-i)*alpha[i];
    ll d=0; for(int i=0;i<=q;i++) d+=alpha[i];
    ll W0=(ll)n*L - (ll)q*d + rho;
    ll eps=Phi(q,n);
    return {W0-rho-eps, W0-eps, alpha, L, d, W0, rho, c, m, q, n, true};
}


int main(int argc,char**argv){
    mt19937_64 rng(argc>2?stoull(argv[2]):777);
    int trials=argc>1?atoi(argv[1]):200000;
    map<int, array<long long,3>> best; // n -> {W0,q,m}
    for(int t=0;t<trials;t++){
        int q=6+(rng()%11);
        int nmax=min(q-1,8);
        int n=2+(rng()%(nmax-1));
        int m=3+(rng()%400);
        int rho=rng()%m;
        int hi=m-rho-1; if(hi<n-1) continue;
        set<int> st; while((int)st.size()<n-1){ int a=1+(rng()%hi); st.insert(a);} 
        vector<int> as(st.begin(),st.end());
        auto res=eval(q,m,rho,as);
        if(!res.valid) continue;
        if(!best.count(n) || res.W0<best[n][0]){
            best[n]={res.W0,q,m};
        }
    }
    for(auto &kv: best){
        int n=kv.first; auto &a=kv.second;
        cout<<"n "<<n<<" minW0 "<<a[0]<<" q "<<a[1]<<" m "<<a[2]<<"\n";
    }
    return 0;
}

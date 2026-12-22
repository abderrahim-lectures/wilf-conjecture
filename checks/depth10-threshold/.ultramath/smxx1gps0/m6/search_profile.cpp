// Random search over semigroups with given support levels (B elements in levels u_i)
// profile p1=1, p_u counts; S=<m, B_i> U [c,inf), c=(q-1)m+eps.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
    int q=argc>1?atoi(argv[1]):10;
    string levs=argc>2?argv[2]:"2,3";
    int samples=argc>3?atoi(argv[3]):20000;
    int Mmax=argc>4?atoi(argv[4]):500;
    unsigned long long seed=argc>5?stoull(argv[5]):999;
    vector<int> lev; { stringstream ss(levs); string tok; while(getline(ss,tok,',')) lev.push_back(atoi(tok.c_str())); }
    mt19937_64 rng(seed);
    int n=1+lev.size();
    auto comb=[&](int a,int b){ if(b<0||b>a)return 0LL; ll r=1; for(int i=0;i<b;i++) r=r*(a-i)/(i+1); return r; };
    auto phi=[&](int nn){ return (ll)nn*nn - comb(nn+q-2,q-1); };
    int Lp=0; map<int,int> cnt; for(int u:lev){ cnt[u]++; Lp += (u-1); }
    ll best=LLONG_MAX; vector<ll> bestpar;
    const ll INF=4e18;
    for(int it=0;it<samples;it++){
        int m= 5 + (int)(rng()%(Mmax-4));
        int eps=1 + (int)(rng()%(m-1));
        vector<int> B; vector<int> offs;
        for(int u:lev){ int d=(int)(rng()%m); offs.push_back(d); B.push_back((u-1)*m+eps+d); }
        // check levels exactly
        ll c=(ll)(q-1)*m+eps;
        ll rho=(ll)q*m-c; // =m-eps
        bool ok=true; for(int i=0;i<(int)B.size();i++){ int j=(int)((B[i]+rho)/m); if(j!=lev[i]) ok=false; }
        if(!ok) continue;
        vector<ll> w(m,INF); w[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        vector<int> gens; gens.push_back(m); for(int b:B) gens.push_back(b);
        while(!pq.empty()){ auto [d,r]=pq.top();pq.pop(); if(d!=w[r])continue; for(int g:gens){int nr=(r+g)%m; ll nd=d+g; if(nd<w[nr]){w[nr]=nd;pq.push({nd,nr});}}}
        for(int r=0;r<m;r++){ ll cand=c+((r-(int)(c%m)+m)%m); if(cand<w[r]) w[r]=cand; }
        ll c2=*max_element(w.begin(),w.end())-m+1;
        if(c2!=c) continue;
        unordered_map<ll,int> minr;
        function<void(int,int,ll,int)> rec=[&](int idx,int left,ll s,int r){
            if(left==0){ if(w[s%m]==s && s<c+m){ auto it=minr.find(s); if(it==minr.end()||r<it->second) minr[s]=r;} return; }
            if(idx>=(int)B.size()) return;
            for(int k=0;k<=left;k++) rec(idx+1,left-k,s+(ll)k*B[idx],r);
        };
        for(int r=2;r<=q;r++) rec(0,r,0,r);
        map<int,ll> bj; for(auto &[x,r]:minr) if(r>=2){ int j=(int)((x+rho)/m); bj[j]++; }
        ll K=(ll)n*(n-1)*(q-1)-(ll)n*Lp;
        ll val=K; for(auto &[j,v]:bj) val += ((ll)n*(q-j)-q)*v;
        if(val<best){ best=val; bestpar.clear(); bestpar={m,eps}; for(int d:offs)bestpar.push_back(d);
            cerr<<"new best "<<best<<" support="<<levs<<" m="<<m<<" eps="<<eps<<" offs"; for(int d:offs)cerr<<" "<<d; cerr<<" bj"; for(auto&[j,v]:bj)cerr<<" ("<<j<<":"<<v<<")"; cerr<<"\n";
        }
    }
    cout<<"BEST q="<<q<<" support="<<levs<<" n="<<n<<" Lp="<<Lp<<" K="<<(ll)n*(n-1)*(q-1)-(ll)n*Lp<<" val="<<best<<" Phi="<<phi(n)<<" shift="<<best+(ll)n*Lp<<"\n";
    return 0;
}

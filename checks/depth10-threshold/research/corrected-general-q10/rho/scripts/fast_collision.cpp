#include <bits/stdc++.h>
using namespace std;
using u64=unsigned long long;
u64 binom64(int n,int k){ if(k<0||k>n)return 0; k=min(k,n-k); __uint128_t r=1; for(int i=1;i<=k;i++) r=r*(n-k+i)/i; return (u64)r; }
int main(int argc,char**argv){
    // args: h a ap bp r base scale ; reads m rho lines from stdin
    int h=stoi(argv[1]),a=stoi(argv[2]),ap=stoi(argv[3]),bp=stoi(argv[4]),r=stoi(argv[5]);
    u64 base=stoull(argv[6]), scale=stoull(argv[7]);
    int q=(h*ap)/bp;
    vector<u64> Delta; Delta.push_back(0); u64 pw=1; for(int j=0;j<r-1;j++){ Delta.push_back(scale*pw); pw*=base; }
    sort(Delta.begin(),Delta.end()); u64 d=Delta.back();
    // Precompute all sumsets i=0..h as vector of (i,A) flattened
    struct Item { int i; u64 A; };
    vector<Item> items; items.reserve((size_t)binom64(r+h,h));
    vector<u64> cur{0};
    for(int i=0;i<=h;i++){
        if(i==0) cur.assign(1,0);
        else { vector<u64> nxt; nxt.reserve(cur.size()*r); for(u64 x:cur) for(u64 a0:Delta) nxt.push_back(x+a0); sort(nxt.begin(),nxt.end()); nxt.erase(unique(nxt.begin(),nxt.end()),nxt.end()); cur.swap(nxt); }
        u64 expect=binom64(r+i-1,i);
        if(cur.size()!=expect){ cerr<<"B_h fail i="<<i<<"\n"; return 1; }
        for(u64 A:cur) items.push_back({i,A});
    }
    cerr<<"items "<<items.size()<<"\n";
    vector<u64> residues(items.size());
    u64 m,rho;
    while(cin>>m>>rho){
        if((u64)q*m <= rho){ cout<<m<<" "<<rho<<" BADQ\n"; continue; }
        u64 c=(u64)q*m-rho;
        if((c+m-1)%h){ cout<<m<<" "<<rho<<" BADMAXG\n"; continue; }
        u64 maxG=(c+m-1)/h;
        if(maxG<d){ cout<<m<<" "<<rho<<" BADG\n"; continue; }
        u64 gamma1=maxG-d;
        // concentration/h-reg
        if(gamma1<m+1 || maxG>=2*m-rho || (u64)h*d>m-1){ cout<<m<<" "<<rho<<" BADCONC\n"; continue; }
        for(size_t idx=0; idx<items.size(); ++idx){
            residues[idx] = ((u64)items[idx].i*gamma1 + items[idx].A) % m;
        }
        sort(residues.begin(),residues.end());
        bool coll=false; size_t collpos=0;
        for(size_t idx=1; idx<residues.size(); ++idx) if(residues[idx]==residues[idx-1]){ coll=true; collpos=idx; break; }
        // c-1 check
        u64 rescm1=(c-1)%m, minSum=ULLONG_MAX;
        for(auto &it: items){ u64 lam=(u64)it.i*gamma1+it.A; if(lam%m==rescm1 && lam<minSum) minSum=lam; }
        bool cond=minSum>c-1;
        cout<<m<<" "<<rho<<" coll="<<coll<<" cond="<<cond<<" x_ok? gamma1="<<gamma1<<"\n"<<flush;
    }
}

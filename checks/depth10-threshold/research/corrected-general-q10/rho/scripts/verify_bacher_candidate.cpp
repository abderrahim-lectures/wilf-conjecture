#include <bits/stdc++.h>
using namespace std;
using u64=unsigned long long;
using i128=__int128_t;
string ts(i128 x){ if(x==0)return "0"; bool neg=x<0; if(neg)x=-x; string s; while(x){s.push_back('0'+int(x%10)); x/=10;} if(neg)s.push_back('-'); reverse(s.begin(),s.end()); return s; }
u64 binom64(int n,int k){ if(k<0||k>n) return 0; k=min(k,n-k); __uint128_t r=1; for(int i=1;i<=k;i++) r=r*(n-k+i)/i; return (u64)r; }
i128 binom128(int n,int k){ if(k<0||k>n) return 0; k=min(k,n-k); i128 r=1; for(int i=1;i<=k;i++) r=r*(n-k+i)/i; return r; }
int main(int argc,char**argv){
    // args: h a ap bp r base m
    if(argc<8){ cerr<<"usage: h a ap bp r base m\n"; return 1; }
    int h=stoi(argv[1]),a=stoi(argv[2]),ap=stoi(argv[3]),bp=stoi(argv[4]),r=stoi(argv[5]);
    u64 base=stoull(argv[6]); u64 m=stoull(argv[7]);
    u64 scale = argc>9? stoull(argv[9]) : 1;
    int b=h;
    vector<u64> Delta; Delta.push_back(0); u64 pw=1; for(int j=0;j<r-1;j++){ Delta.push_back(scale*pw); pw*=base; }
    sort(Delta.begin(),Delta.end()); u64 d=Delta.back();
    // Determine q and rho from chosen maxGamma? Here choose c via rho? We'll pass rho as 8th arg? Currently m only; derive rho from concentration? We'll add rho as 8th arg.
    if(argc<9){ cerr<<"need rho\n"; return 1; }
    u64 rho_given=stoull(argv[8]);
    // maxGamma = (q*m - rho + m -1)/h where q=18? compute q from chosen c; instead pass q too? Derive maxGamma=( (q)*m - rho + m -1)/h with q=h*ap/bp floor? q=18.
    int q = (h*ap)/bp; // floor
    u64 c = (u64)q*m - rho_given;
    if((c + m - 1) % h !=0){ cerr<<"not integer maxGamma\n"; return 1; }
    u64 maxGamma=(c+m-1)/h;
    if(maxGamma < d){ cerr<<"maxGamma<d\n"; return 1; }
    u64 gamma1=maxGamma-d;
    vector<u64> Gamma; for(auto x:Delta) Gamma.push_back(gamma1+x); sort(Gamma.begin(),Gamma.end());
    cout<<"h="<<h<<" a="<<a<<" b="<<b<<" ap="<<ap<<" bp="<<bp<<" r="<<r<<" n="<<r+1<<" base="<<base<<" d="<<d<<"\n";
    cout<<"m="<<m<<" c="<<c<<" q="<<q<<" rho="<<rho_given<<" maxGamma="<<maxGamma<<" gamma1="<<gamma1<<"\n";
    cout<<"concentrated: minGamma>m? "<<(Gamma.front()>m)<<" maxGamma<2m-rho? "<<(Gamma.back()<2*m-rho_given)<<" Gamma_range="<<Gamma.front()<<".."<<Gamma.back()<<"\n";
    vector<u64> cur{0};
    vector<u64> residues; residues.reserve(binom64(r+h,h)-1);
    vector<long long> lev(q+1,0);
    u64 hmin=0,hmax=0; u64 total=0;
    for(int i=0;i<=h;i++){
        if(i==0) cur.assign(1,0);
        else { vector<u64> nxt; nxt.reserve(cur.size()*r); for(u64 x:cur) for(u64 a0:Delta) nxt.push_back(x+a0); sort(nxt.begin(),nxt.end()); nxt.erase(unique(nxt.begin(),nxt.end()),nxt.end()); cur.swap(nxt); }
        u64 expect=binom64(r+i-1,i);
        if(cur.size()!=expect){ cout<<"B_h FAIL i="<<i<<" size="<<cur.size()<<" expect="<<expect<<"\n"; return 1; }
        u64 B=(u64)i*gamma1;
        if(i==h){ if(cur.empty()){cout<<"empty h\n";return 1;} hmin=B+cur.front(); hmax=B+cur.back(); }
        for(u64 A:cur){
            u64 lam=B+A;
            residues.push_back(lam % m);
            int j=(int)((lam+rho_given)/m);
            if(j<0||j>q){ cout<<"LEVEL FAIL lam="<<lam<<" j="<<j<<"\n"; return 1; }
            lev[j]++;
        }
        total+=cur.size();
    }
    bool hreg = (c<=hmin && hmax<c+m);
    cout<<"total sums="<<total<<" expect binom(n+h-1,h)="<<binom64(r+h,h)<<" hGamma range="<<hmin<<".."<<hmax<<" h-regular? "<<hreg<<"\n";
    sort(residues.begin(),residues.end());
    bool coll=false; for(size_t i=1;i<residues.size();i++) if(residues[i]==residues[i-1]){ coll=true; break; }
    cout<<"distinct residues? "<<(!coll)<<" ("<<residues.size()<<" sums, m="<<m<<")\n";
    // c-1 check: min sum with residue (c-1)%m
    u64 rescm1=(c-1)%m, minSum=ULLONG_MAX;
    cur.assign(1,0);
    for(int i=0;i<=h;i++){
        if(i==0) cur.assign(1,0);
        else { vector<u64> nxt; nxt.reserve(cur.size()*r); for(u64 x:cur) for(u64 a0:Delta) nxt.push_back(x+a0); sort(nxt.begin(),nxt.end()); nxt.erase(unique(nxt.begin(),nxt.end()),nxt.end()); cur.swap(nxt); }
        u64 B=(u64)i*gamma1;
        for(u64 A:cur){ u64 lam=B+A; if(lam%m==rescm1 && lam<minSum) minSum=lam; }
    }
    bool cond = (minSum>c-1);
    cout<<"min_sum_res_cm1="<<(minSum==ULLONG_MAX?string("NONE"):to_string(minSum))<<" c-1="<<(c-1)<<" c-1_not_in_S? "<<cond<<"\n";
    i128 Lsize=0; for(int j=0;j<q;j++) Lsize+=(i128)(q-j)*lev[j];
    i128 dq=0; for(int j=0;j<=q;j++) dq+=lev[j];
    int n=r+1; i128 W0=(i128)n*Lsize-(i128)q*dq+rho_given;
    u64 pq=m-total; u64 e=n+pq; i128 W=(i128)e*Lsize-(i128)c;
    i128 Phi=n*n - binom128(n+q-2,q-1);
    cout<<"level_counts:"; for(int j=0;j<=q;j++) cout<<" "<<lev[j]; cout<<"\n";
    cout<<"n="<<n<<" |L|="<<ts(Lsize)<<" d_q="<<ts(dq)<<" p_q="<<pq<<" e="<<e<<"\n";
    cout<<"W0="<<ts(W0)<<" Phi="<<ts(Phi)<<" ordinary_gap G="<<ts(W0-Phi)<<" strong_gap S="<<ts(W0-(i128)rho_given-Phi)<<" W="<<ts(W)<<"\n";
    bool strongonly = (W0>=Phi && W0-(i128)rho_given<Phi);
    cout<<"strongonly? "<<strongonly<<" (rho="<<rho_given<<")\n";
    return (hreg && !coll && cond && strongonly)?0:2;
}

// Exact-integer local search over valid Kunz deficit vectors for fixed (m,rho,q,Delta),
// minimizing the number of primitive nonzero Apery residues n (e = n+1) with p_q=1 penalty.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

int m, rho, q, Delta;
vector<int> eps_, bmax_, d_;
int rstar;
mt19937_64 rng;

inline int eta_val(int a, int b, int t, int delta){
    return eps_[a] + eps_[b] - eps_[t] - delta;
}
bool valid_state(const vector<int>& d){
    if (d[rstar] != 0) return false;
    int s=0;
    for (int r=1;r<m;r++){ if(d[r]<0 || d[r]>bmax_[r]) return false; s+=d[r]; }
    if (s!=Delta) return false;
    for (int a=1;a<m;a++){
        for (int b=a;b<m;b++){
            int t=(a+b)%m; if(t==0) continue;
            int delta=(a+b>=m)?1:0;
            int rhs=d[a]+d[b]-q+eta_val(a,b,t,delta);
            if (d[t] < rhs) return false;
        }
    }
    return true;
}
pair<int,int> eval(const vector<int>& d){
    // returns (nprim, pq)
    int nprim=0, pq=0;
    vector<char> dec(m,0);
    for (int a=1;a<m;a++){
        for (int b=a;b<m;b++){
            int t=(a+b)%m; if(t==0) continue;
            int delta=(a+b>=m)?1:0;
            int rhs=d[a]+d[b]-q+eta_val(a,b,t,delta);
            if (d[t]==rhs) dec[t]=1;
        }
    }
    for (int t=1;t<m;t++) if(!dec[t]){ nprim++; if(d[t]==0) pq++; }
    return {nprim,pq};
}
int main(int argc,char**argv){
    if(argc<7){ fprintf(stderr,"usage: %s m rho start_file steps seed T0\n",argv[0]); return 1; }
    m=atoi(argv[1]); rho=atoi(argv[2]);
    string sf=argv[3]; int steps=atoi(argv[4]); rng.seed(atoll(argv[5])); double T0=atof(argv[6]);
    q=9; Delta=41;
    rstar=m-1-rho;
    eps_.assign(m,0); bmax_.assign(m,0);
    for(int r=1;r<m;r++){ eps_[r]=(r>rstar)?1:0; bmax_[r]=q-1-eps_[r]; }
    d_.assign(m,0);
    {
        ifstream in(sf); vector<int> lev(m);
        for(int r=1;r<m;r++) in>>lev[r];
        for(int r=1;r<m;r++) d_[r]=q-lev[r];
    }
    if(!valid_state(d_)){ cerr<<"initial state invalid\n"; return 2; }
    auto [cur_n,cur_pq]=eval(d_);
    int cur_pen = (cur_pq==1)?0:1000;
    double curE = cur_n + cur_pen;
    auto bestd=d_; int best_n=cur_n, best_pq=cur_pq; double bestE=curE;
    uniform_real_distribution<double> U(0.0,1.0);
    for(int step=0; step<steps; ++step){
        double frac = (double)step/steps;
        double T = T0*(1.0-frac) + 1e-9;
        int r = 1 + (int)(rng()%(m-1));
        int s = 1 + (int)(rng()%(m-1));
        if(r==s || r==rstar || s==rstar) continue;
        int type = rng()%3;
        vector<pair<int,int>> old;
        bool okmove=false;
        if(type==0){ // transfer one unit of deficit from r to s
            if(d_[r]>0 && d_[s]<bmax_[s]){ old={{r,d_[r]},{s,d_[s]}}; d_[r]--; d_[s]++; okmove=true; }
        } else if(type==1){ // reverse transfer
            if(d_[s]>0 && d_[r]<bmax_[r]){ old={{r,d_[r]},{s,d_[s]}}; d_[s]--; d_[r]++; okmove=true; }
        } else { // swap
            if(d_[r]!=d_[s] && d_[s]<=bmax_[r] && d_[r]<=bmax_[s]){ old={{r,d_[r]},{s,d_[s]}}; swap(d_[r],d_[s]); okmove=true; }
        }
        if(!okmove) continue;
        if(!valid_state(d_)){ for(auto&p:old) d_[p.first]=p.second; continue; }
        auto [n2,pq2]=eval(d_);
        double E2 = n2 + ((pq2==1)?0:1000);
        double dE = E2-curE;
        if(dE<=0 || U(rng) < exp(-dE/T)){
            cur_n=n2; cur_pq=pq2; curE=E2;
            if(E2 < bestE){ bestE=E2; best_n=n2; best_pq=pq2; bestd=d_; }
        } else {
            for(auto&p:old) d_[p.first]=p.second;
        }
    }
    printf("BEST nprim=%d e=%d pq=%d W=%d\n", best_n, best_n+1, best_pq, 50*(best_n+1) - (9*m-rho));
    printf("LEV");
    for(int r=1;r<m;r++) printf(" %d", q-bestd[r]);
    printf("\n");
    printf("DEF");
    for(int r=1;r<m;r++) printf(" %d", bestd[r]);
    printf("\n");
    return 0;
}

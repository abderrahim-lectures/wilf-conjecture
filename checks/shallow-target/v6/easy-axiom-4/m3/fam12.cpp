// Exact exhaustive scan of the family k_r in {1,2} (A={r:k_r=1}, B nonempty)
// for node 1 (e*D_q >= s*q), q>=2 variants, and H-eta1 at q=2.
// Every subset A of [1,m-1] gives a valid Kunz vector iff max k=2 (B nonempty);
// if B empty it is the q=1 layer {0}u[m,inf) (e=m) handled separately.
// All integer arithmetic.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int m;
uint64_t FULL; // bits 0..m-2 for residues 1..m-1
ll cnt=0, viol=0, eq=0, eq_res=0, eq_e2=0, es_rows=0, open_rows=0;
ll minSlack=LLONG_MAX; vector<string> ex;
ll max_s_open=0; ll min_e_open=LLONG_MAX; uint64_t ex_open_mask=0; ll ex_open_m=0,ex_open_e=0,ex_open_s=0,ex_open_u=0; ll cnt_e_lt_m3=0;
ll minHm=LLONG_MAX, violH=0; vector<string> exH;
void process(uint64_t mask){
    // B nonempty
    uint64_t B = FULL & ~mask;
    int bmax=0; for(int r=m-1;r>=1;r--) if((B>>(r-1))&1){bmax=r;break;}
    int rho=m-1-bmax;
    int u=__builtin_popcountll(mask);
    // sumset bits of a+c < m
    uint64_t sums=0;
    uint64_t tmp=mask;
    while(tmp){ int a=__builtin_ctzll(tmp)+1; tmp&=tmp-1;
        uint64_t sh;
        if(a>=64) sh=0; else sh=(mask<<a);
        sums |= sh;
    }
    sums &= FULL;
    uint64_t newsums = sums & ~mask;
    int s=__builtin_popcountll(newsums);
    int e=m-s;
    int q=2; // since B nonempty
    int Dq=u; // sum (2-k_r)
    ll slack=(ll)e*Dq - (ll)s*q;
    cnt++;
    if(slack<0){ viol++; if(ex.size()<10){stringstream ss;ss<<"VIOL m="<<m<<" A="<<mask<<" s="<<s<<" e="<<e<<" u="<<u<<" slack="<<slack;ex.push_back(ss.str());}}
    if(slack<minSlack) minSlack=slack;
    if(slack==0){ eq++;
        if(s>0 && e>2) { eq_res++;
            if(e<s){ // residual trichotomy case (iii): rho must be? W=-(e-1)rho; equality with rho>0 impossible (Wilf); record
                // compute rho, W
                int ell=u+2-rho; ll c=(ll)2*m-rho; ll W=(ll)e*ell-c;
                if(eq_res<20) { stringstream ss; ss<<"RESID m="<<m<<" A="<<mask<<" e="<<e<<" s="<<s<<" rho="<<rho<<" W="<<W; ex.push_back(ss.str()); }
            }
        }
        if(e==2) eq_e2++;
    }
    if(e<s){ es_rows++; if(s>max_s_open) max_s_open=s; if(e<min_e_open) min_e_open=e; if(3*e<m){cnt_e_lt_m3++; if(ex_open_mask==0||s>ex_open_s){ex_open_mask=mask;ex_open_m=m;ex_open_e=e;ex_open_s=s;ex_open_u=u;} } }
    // H eta=1 q=2 formula
    ll ell=u+2-rho;
    ll Hm=(ll)(e+1)*(u+3-rho) - 4LL*m + 2*rho;
    if(e<m && u>s){
        if(Hm<minHm) minHm=Hm;
        if(Hm<2){ violH++; if(exH.size()<10){stringstream ss;ss<<"VIOLH m="<<m<<" A="<<mask<<" e="<<e<<" s="<<s<<" u="<<u<<" rho="<<rho<<" Hm="<<Hm;exH.push_back(ss.str());}}
    }
}
int main(int argc,char**argv){
    int mmax=argc>1?atoi(argv[1]):20;
    for(m=2;m<=mmax;m++){
        FULL = (m-1>=64)?~0ULL:((1ULL<<(m-1))-1);
        cnt=viol=eq=eq_res=eq_e2=es_rows=minSlack=0; minSlack=LLONG_MAX; max_s_open=0; min_e_open=LLONG_MAX; ex_open_mask=0; cnt_e_lt_m3=0; minHm=LLONG_MAX; violH=0; ex.clear(); exH.clear();
        uint64_t total = (m-1>=64)?0:(1ULL<<(m-1));
        // include B nonempty only: masks 0..FULL-1 (mask==FULL is A=all, q=1 layer)
        for(uint64_t mask=0; mask<FULL; mask++){
            process(mask);
        }
        cout<<"FAM12 m="<<m<<" rows="<<cnt<<" viol="<<viol<<" eq="<<eq
            <<" eq_res(e>2,s>0)="<<eq_res<<" eq_e2="<<eq_e2
            <<" e<s rows="<<es_rows<<" max_s_open="<<max_s_open<<" min_e_open="<<min_e_open<<" e<m/3_rows="<<cnt_e_lt_m3<<" ex_open_mask="<<ex_open_mask<<"(m="<<ex_open_m<<",e="<<ex_open_e<<",s="<<ex_open_s<<",u="<<ex_open_u<<") minSlack="<<minSlack
            <<" minHm(u>s,e<m)="<<minHm<<" violH="<<violH<<"\n";
        for(auto&s:ex) cout<<s<<"\n";
        for(auto&s:exH) cout<<s<<"\n";
    }
    return 0;
}

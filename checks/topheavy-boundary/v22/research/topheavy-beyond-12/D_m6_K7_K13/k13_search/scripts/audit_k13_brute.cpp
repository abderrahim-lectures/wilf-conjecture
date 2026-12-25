// Independent brute force for K=13 concentrated depth-4 realizations (small m); K runtime arg 5.
// Adapted from X_audit_m4/scripts/audit_k10_brute.cpp (exact levels + exact
// (alpha2,U,V,W) set definitions); emits positive-control case/allowed files
// with expected found counts for search_k11_gen.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static int K = 13;
static int MAXA = 91;
int main(int argc,char**argv){
    if(argc>5) K=atoi(argv[5]); else K=13;
    MAXA=K*(K+1)/2;
    int m_lo=argc>1?atoi(argv[1]):15, m_hi=argc>2?atoi(argv[2]):24;
    int rho_max=argc>3?atoi(argv[3]):4;
    string outdir=argc>4?argv[4]:"out";
    { ofstream fm(outdir+"/brute_meta.txt"); fm<<"K="<<K<<" MAXA="<<MAXA<<"\n"; }
    map<array<int,7>, ll> bysig; // a2,a3,a4,rho,p4,def,0
    map<array<int,10>, ll> bytuple; // a2,a3,a4,rho,p4,U,V,W,0,0
    ll total_real=0;
    for(int m=m_lo; m<=m_hi; m++){
        for(int rho=0; rho<=rho_max && rho<=m-(K+2); rho++){
            int tau=m-rho;
            int maxel=tau-2; if(maxel<K) continue;
            vector<int> d(K);
            function<void(int,int)> rec=[&](int pos,int start){
                if(pos==K){
                    static unsigned char lev[2048];
                    for(int i=0;i<m;i++) lev[i]=99;
                    lev[rho % m]=0;
                    for(int i=0;i<K;i++){ int s=d[i]; int j=1+(s+rho)/m; if(j<=4){ int idx=(s+rho)%m; if(j<lev[idx]) lev[idx]=j; } }
                    for(int i=0;i<K;i++) for(int j=i;j<K;j++){ int s=d[i]+d[j]; int lv=2+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
                    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int k=j;k<K;k++){ int s=d[i]+d[j]+d[k]; int lv=3+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
                    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int k=j;k<K;k++) for(int l=k;l<K;l++){ int s=d[i]+d[j]+d[k]+d[l]; int lv=4+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
                    if(lev[m-1]<=3) return;
                    int a2=0,a3=0,a4=0,p4=0;
                    for(int r=0;r<m;r++){ int j=lev[r]; if(j==2)a2++; else if(j==3)a3++; else if(j==4)a4++; else if(j>4)p4++; }
                    if(m != (K+1)+a2+a3+a4+p4){
                        fprintf(stderr,"m identity fail m=%d rho=%d sig=(%d,%d,%d,%d)\n",m,rho,a2,a3,a4,p4); exit(3);
                    }
                    static int pairMult[900], triMark[900];
                    static unsigned char inD[900], inD2[900], inD2low[900], d3low[900], unionDW[900];
                    int lim=3*maxel+5; if(lim>=890) lim=889;
                    for(int i=0;i<=lim;i++){ pairMult[i]=0; triMark[i]=0; inD[i]=0; inD2[i]=0; inD2low[i]=0; d3low[i]=0; unionDW[i]=0; }
                    for(int x:d) inD[x]=1;
                    for(int i=0;i<K;i++) for(int j=i;j<K;j++){ int s=d[i]+d[j]; if(pairMult[s]==0) inD2[s]=1; pairMult[s]++; }
                    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int k=j;k<K;k++){ triMark[d[i]+d[j]+d[k]]=1; }
                    int A2=0;
                    for(int s=1;s<tau;s++) if(inD2[s]){ inD2low[s]=1; if(!inD[s]) A2++; }
                    int V=0;
                    for(int s=1;s<tau;s++) if(triMark[s]){ d3low[s]=1; if(!inD[s] && !inD2low[s]) V++; }
                    for(int s=0;s<=lim;s++) unionDW[s]=(unsigned char)(inD[s]||inD2[s]||d3low[s]);
                    int T=2*tau+rho;
                    int U=0,W=0;
                    for(int s=tau;s<T && s<=lim;s++){
                        if(inD2[s]){
                            if(s!=m && (s<m || !(inD[s-m]||inD2low[s-m]))) U++;
                        }
                        if(triMark[s]){
                            if(inD2[s]||s==m) continue;
                            if(s>m && unionDW[s-m]) continue;
                            W++;
                        }
                    }
                    if(A2!=a2){ fprintf(stderr,"A2 mismatch m=%d rho=%d A2=%d a2=%d\n",m,rho,A2,a2); exit(4); }
                    int def=(3*(K+1)*K + (int)((1LL*(K+1)*K*(K-1))/6)) + (2*K-2)*a2 + (K-3)*a3 - 4*a4;
                    int g=a2+U; int loss=MAXA-g;
                    if(loss<0){ fprintf(stderr,"loss<0 m=%d rho=%d g=%d\n",m,rho,g); exit(5); }
                    if(W>a4){ fprintf(stderr,"W>a4 m=%d rho=%d W=%d a4=%d\n",m,rho,W,a4); exit(6); }
                    array<int,7> k1={a2,a3,a4,rho,p4,def,0};
                    bysig[k1]++;
                    array<int,10> k2={a2,a3,a4,rho,p4,U,V,W,0,0};
                    bytuple[k2]++;
                    total_real++;
                    return;
                }
                for(int v=start; v<=maxel-(K-pos)+1; v++){ d[pos]=v; rec(pos+1,v+1); }
            };
            rec(0,1);
        }
    }
    ofstream fcn(outdir+"/brute_cases_none.txt"), fen(outdir+"/brute_expected_none.txt");
    for(auto &kv:bysig){
        auto k=kv.first;
        fcn<<"genD3R "<<k[0]<<" "<<k[1]<<" "<<k[2]<<" "<<k[5]<<" "<<k[3]<<" "<<k[4]<<" "<<MAXA<<" 0\n";
        fen<<k[0]<<" "<<k[1]<<" "<<k[2]<<" "<<k[3]<<" "<<k[4]<<" "<<kv.second<<"\n";
    }
    ofstream fct(outdir+"/brute_cases_tuple.txt"), fat(outdir+"/brute_allowed_tuple.txt"), fet(outdir+"/brute_expected_tuple.txt");
    for(auto &kv:bytuple){
        auto k=kv.first;
        int a2=k[0],a3=k[1],a4=k[2],rho=k[3],p4=k[4],U=k[5],V=k[6],W=k[7];
        int def=(3*(K+1)*K + (int)((1LL*(K+1)*K*(K-1))/6)) + (2*K-2)*a2 + (K-3)*a3 - 4*a4;
        int dmax=MAXA-(a2+U);
        fct<<"genD3R "<<a2<<" "<<a3<<" "<<a4<<" "<<def<<" "<<rho<<" "<<p4<<" "<<dmax<<" 1\n";
        fat<<a2<<" "<<a3<<" "<<a4<<" "<<rho<<" "<<p4<<" genD3R "<<U<<" "<<V<<" "<<W<<"\n";
        fet<<a2<<" "<<a3<<" "<<a4<<" "<<rho<<" "<<p4<<" "<<U<<" "<<V<<" "<<W<<" "<<kv.second<<"\n";
    }
    printf("BRUTE_K%d m=%d..%d rho<=%d realizations=%lld sig_groups=%zu tuple_groups=%zu\n",
           K,m_lo,m_hi,rho_max,total_real,bysig.size(),bytuple.size());
    int d0=0; for(auto &kv:bytuple){ auto k=kv.first; if(MAXA-(k[0]+k[5])==0) d0++; }
    printf("tuple_groups_dmax0=%d\n",d0);
    return 0;
}

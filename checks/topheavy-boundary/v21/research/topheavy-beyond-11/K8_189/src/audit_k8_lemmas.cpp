// K=8 specialization (constants only) of D10 audit_k10_lemmas.cpp: exhaustive/random exact check of Lemmas 1-3
// against the exact set definitions. Uses the accepted exact D3(m,L) tables
// (byte-identical to prior packages) for m<=6; pure integer arithmetic.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static ll C(int n,int r){ if(n<r||r<0||n<0) return 0; ll s=1; for(int i=0;i<r;i++) s=s*(n-i)/(i+1); return s; }
static const int K=8, MAXA=36, C3TOT=120, SZ=2048;
static int D3tab[16][256];

static void load_d3(const string& dir){
    for(int i=0;i<16;i++) for(int j=0;j<256;j++) D3tab[i][j]=-1;
    for(int mm=1;mm<=5;mm++){
        ifstream f(dir+"/d3_m"+to_string(mm)+"_60.txt");
        int a,b,c; while(f>>a>>b>>c){ if(b>=0&&b<256&&a<16) D3tab[a][b]=c; }
    }
    { ifstream f(dir+"/d3_m6.txt"); int a,b,c; while(f>>a>>b>>c){ if(b<256) D3tab[a][b]=c; } }
    { ifstream f(dir+"/d3_m6_27_60.txt"); string s;
      while(getline(f,s)){ if(s.empty()) continue;
        int L=0,v=0; if(sscanf(s.c_str(),"L=%d D3_6=%d",&L,&v)==2){ if(L<256) D3tab[6][L]=v; } } }
}
static ll d3ub(int m,int L){
    if(L<=0||m<=0) return 0;
    if(m>L) m=L;
    if(m<=6){
        if(L<256 && D3tab[m][L]>=0) return D3tab[m][L];
        if(m<=4){ int def[5]={0,1,4,10,20}; return def[m]; }
    }
    return min<ll>(C(m+2,3),L);
}

struct Stats { ll sets=0, checks=0, viol1=0, viol2=0, viol3=0;
    ll minSlack1a=0,minSlack1b=0,minSlack2=0,minSlack3=0; };

static void one_set(const vector<int>& delta, int tau, Stats& st, int rho_lo, int rho_hi){
    static int pairMult[SZ], triMark[SZ];
    static unsigned char inDelta[SZ], inD2[SZ], inD2low[SZ], d3low[SZ], unionDW[SZ];
    int limb = 3*delta.back()+5; if(limb>=SZ) limb=SZ-1;
    int lim = max(limb, 2*tau+rho_hi+5); if(lim>=SZ) lim=SZ-1;
    for(int i=0;i<=lim;i++){ pairMult[i]=0; triMark[i]=0; inDelta[i]=0; inD2[i]=0; inD2low[i]=0; d3low[i]=0; unionDW[i]=0; }
    int n=delta.size();
    for(int x: delta) inDelta[x]=1;
    int pairDistinct=0, LP=0;
    for(int i=0;i<n;i++) for(int j=i;j<n;j++){
        int s=delta[i]+delta[j];
        pairMult[s]++;
        if(pairMult[s]==1){ inD2[s]=1; pairDistinct++; }
        if(s<tau) LP++;
    }
    for(int i=0;i<n;i++) for(int j=i;j<n;j++) for(int l=j;l<n;l++){
        int s=delta[i]+delta[j]+delta[l]; triMark[s]=1;
    }
    int a2=0; int inDlow=0;
    for(int s=1;s<tau;s++) if(inD2[s]){ inD2low[s]=1; if(inDelta[s]) inDlow++; else a2++; }
    int V=0;
    for(int s=1;s<tau;s++) if(triMark[s]){ d3low[s]=1; if(!inDelta[s] && !inD2low[s]) V++; }
    for(int s=0;s<=lim;s++) unionDW[s]=(unsigned char)(inDelta[s]||inD2[s]||d3low[s]);
    st.sets++;
    for(int rho=rho_lo; rho<=rho_hi; rho++){
        int m=tau+rho, T=2*tau+rho;
        int U=0, badHigh=0;
        for(int s=tau; s<T && s<=lim; s++) if(inD2[s]){
            if(s==m) badHigh++;
            else if(s>m && (inDelta[s-m]||inD2low[s-m])) badHigh++;
            else U++;
        }
        int loss=(MAXA-pairDistinct)+inDlow+badHigh;
        int g=a2+U;
        if(loss!=MAXA-g){ fprintf(stderr,"loss mismatch tau=%d rho=%d a2=%d U=%d pd=%d inD=%d bh=%d\n",tau,rho,a2,U,pairDistinct,inDlow,badHigh); exit(2); }
        int W=0;
        for(int s=tau; s<T && s<=lim; s++) if(triMark[s]){
            if(inD2[s]||s==m) continue;
            if(s>m && unionDW[s-m]) continue;
            W++;
        }
        st.checks++;
        ll s1a=LP-a2, s1b=(ll)a2+loss-LP;
        st.minSlack1a=min(st.minSlack1a,s1a); st.minSlack1b=min(st.minSlack1b,s1b);
        if(s1a<0||s1b<0) st.viol1++;
        if(V>=1){
            int mup=K-a2-loss; if(mup<0) mup=0;
            int b0=(2*tau)/3+1, L=T-3*b0;
            ll cm=C(mup+2,3);
            ll rhs=C3TOT-cm-V+d3ub(mup,max(0,L));
            ll slack=rhs-W; st.minSlack2=min(st.minSlack2,slack);
            if(slack<0){ st.viol2++; if(st.viol2<=5) fprintf(stderr,"VIOL2 tau=%d rho=%d a2=%d U=%d V=%d W=%d mup=%d rhs=%lld\n",tau,rho,a2,U,V,W,mup,rhs); }
        }
        int A=a2+loss; // ==55-U
        int e1min=(A==0)?(tau+1)/2:max(1,K+1-A);
        ll lo=max(tau,3*e1min), hi=min(T-1,3*tau-6);
        ll rhs3=max(0LL,hi-lo+1);
        ll slack3=rhs3-W; st.minSlack3=min(st.minSlack3,slack3);
        if(slack3<0){ st.viol3++; if(st.viol3<=5) fprintf(stderr,"VIOL3 tau=%d rho=%d a2=%d U=%d V=%d W=%d e1min=%d rhs=%lld\n",tau,rho,a2,U,V,W,e1min,rhs3); }
    }
}

static void enum_sets(int tau, Stats& st, int rho_lo, int rho_hi){
    int maxel=tau-2; if(maxel<K) return;
    vector<int> d(K);
    function<void(int,int)> rec=[&](int pos,int start){
        if(pos==K){ one_set(d,tau,st,rho_lo,rho_hi); return; }
        for(int v=start; v<=maxel-(K-pos)+1; v++){ d[pos]=v; rec(pos+1,v+1); }
    };
    rec(0,1);
}

int main(int argc,char**argv){
    if(argc<4){ fprintf(stderr,"usage: %s d3dir tau_max rho_hi [nrand tau_rand_max]\n",argv[0]); return 1; }
    load_d3(argv[1]);
    int tau_max=atoi(argv[2]), rho_hi=atoi(argv[3]);
    int nrand=argc>4?atoi(argv[4]):0, tau_rand_max=argc>5?atoi(argv[5]):0;
    Stats st;
    for(int tau=K+2; tau<=tau_max; tau++){
        Stats before=st;
        enum_sets(tau,st,0,rho_hi);
        fprintf(stderr,"tau=%d sets=%lld checks=%lld viol=%lld/%lld/%lld slacks=%lld,%lld,%lld,%lld\n",
            tau,st.sets-before.sets,st.checks-before.checks,st.viol1-before.viol1,st.viol2-before.viol2,st.viol3-before.viol3,
            st.minSlack1a,st.minSlack1b,st.minSlack2,st.minSlack3);
    }
    if(nrand>0 && tau_rand_max>tau_max){
        mt19937_64 rng(20261222ULL);
        for(int tau=tau_max+1; tau<=tau_rand_max; tau++){
            vector<int> all(tau-2); iota(all.begin(),all.end(),1);
            Stats before=st;
            for(int it=0; it<nrand; it++){
                shuffle(all.begin(),all.end(),rng);
                vector<int> d(all.begin(),all.begin()+K); sort(d.begin(),d.end());
                one_set(d,tau,st,0,rho_hi);
            }
            fprintf(stderr,"tau=%d random=%d viol=%lld/%lld/%lld slacks=%lld,%lld,%lld,%lld\n",
                tau,nrand,st.viol1-before.viol1,st.viol2-before.viol2,st.viol3-before.viol3,
                st.minSlack1a,st.minSlack1b,st.minSlack2,st.minSlack3);
        }
    }
    printf("SUMMARY sets=%lld checks=%lld violations=%lld/%lld/%lld minSlacks=%lld,%lld,%lld,%lld\n",
        st.sets,st.checks,st.viol1,st.viol2,st.viol3,st.minSlack1a,st.minSlack1b,st.minSlack2,st.minSlack3);
    return (st.viol1||st.viol2||st.viol3)?1:0;
}

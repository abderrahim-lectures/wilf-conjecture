// Exact exhaustive finite verification for support-{1,2}, n=2, q=Q.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; const ll INF=4e18;
static int Qg;
struct Res{bool ok; ll W0,L; int dq,pq; vector<int> eta;};
static ll minval[1024]; static int minsize[1024], minlev[1024];
Res eval_n2(int m,int rho,int l0,int u0,int a,int b){
    int Q=Qg; ll b0=(ll)l0*m+u0; ll c=(ll)Q*m-rho;
    if(b0>=c||b0<=0) return {false,0,0,0,0,{}};
    for(int r=0;r<m;r++){minval[r]=INF;minsize[r]=100;minlev[r]=0;}
    minval[0]=0; minsize[0]=0; minlev[0]=0;
    for(int r=1;r<=Q;r++){
        ll val=(ll)r*b0; int lev=(int)((val+rho)/m);
        if(lev<=Q){ int res=(int)(val%m); if(val<minval[res]||(val==minval[res]&&r<minsize[res])){minval[res]=val;minsize[res]=r;minlev[res]=lev;} }
    }
    int rescm1=(int)((c-1)%m); if(minval[rescm1]<=c-1) return {false,0,0,0,0,{}};
    struct Mod{int res;ll val;int sz,lev;}; vector<Mod> mod;
    for(int r=1;r<m;r++) if(minval[r]<c) mod.push_back({r,minval[r],minsize[r],minlev[r]});
    int nXbelow=1+(int)mod.size();
    struct AEl{int res;ll val;}; vector<AEl> A; A.push_back({0,(ll)m});
    for(auto&z:mod) A.push_back({z.res,z.val});
    sort(A.begin(),A.end(),[](const AEl&x,const AEl&y){return x.val<y.val;});
    static bool covered[1024]; for(int r=0;r<m;r++) covered[r]=false;
    ll lim=c+m-1; int na=A.size();
    for(int i=0;i<na;i++){ ll vi=A[i].val; if(vi+A[0].val>lim) break; for(int j=0;j<na;j++){ if(vi+A[j].val>lim) break; int r=A[i].res+A[j].res; if(r>=m) r-=m; covered[r]=true; } }
    int dq=0; for(int r=0;r<m;r++) if(covered[r]) dq++;
    int pq=m-dq; Res R; R.ok=true; R.eta.assign(Q+1,0);
    ll L=Q;
    for(auto&z:mod){ if(z.lev<1||z.lev>=Q) return {false,0,0,0,0,{}}; L+=(Q-z.lev); if(z.sz>=2) R.eta[z.lev]++; }
    R.eta[Q]=dq-nXbelow; if(R.eta[Q]<0) return {false,0,0,0,0,{}};
    R.W0=2*L-(ll)Q*dq+rho; R.L=L; R.dq=dq; R.pq=pq;
    ll chk=rho+2LL*((Q-1)*a+(Q-2)*b);
    for(int j=2;j<=Q;j++) chk+=(2LL*(Q-j)-Q)*R.eta[j];
    if(chk!=R.W0){cerr<<"ID FAIL\n";exit(2);} return R;
}
int main(int argc,char**argv){
    int Q=atoi(argv[1]), M=atoi(argv[2]); Qg=Q;
    ll best[2]={INF,INF},counts[2]={0,0}; int bm[2]={0},br[2]={0},bu[2]={0}; vector<int> beta[2]; for(int i=0;i<2;i++) beta[i].assign(Q+1,0);
    for(int m=2;m<=M;m++) for(int rho=0;rho<m;rho++){
        int top=m-rho-1;
        auto upd=[&](int id,int m,int rho,int u,Res&R){ counts[id]++; if(R.W0<best[id]||(R.W0==best[id]&&m<bm[id])){best[id]=R.W0;bm[id]=m;br[id]=rho;bu[id]=u;for(int j=0;j<=Q;j++)beta[id][j]=R.eta[j];} };
        // prof A: p=(2,0), level1
        for(int u=1;u<=top;u++){ Res R=eval_n2(m,rho,1,u,1,0); if(R.ok) upd(0,m,rho,u,R); }
        // prof B: p=(1,1), level2
        for(int v=-rho;v<=top;v++){ if(v==0) continue; Res R=eval_n2(m,rho,2,v,0,1); if(R.ok) upd(1,m,rho,v,R); }
    }
    cout<<"q="<<Q<<" n=2 exhaustive m<="<<M<<"\n";
    for(int id=0;id<2;id++){ cout<<"prof"<<id<<" count="<<counts[id]<<" min_W0="<<best[id]<<" m="<<bm[id]<<" rho="<<br[id]<<" u="<<bu[id]<<" eta"; for(int j=0;j<=Q;j++)cout<<" "<<beta[id][j]; cout<<"\n"; }
    cout<<"global_min="<<min(best[0],best[1])<<"\nFINITE N2 CHECK PASSED\n";
}

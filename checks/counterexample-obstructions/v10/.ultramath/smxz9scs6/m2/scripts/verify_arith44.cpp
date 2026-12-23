// Independent exact re-verifier for Delta=44 primitive-capacity+reflection filter.
// Reads input TSV and the saved kill/survivor JSONL files; recomputes every
// profile test by direct enumeration and checks records byte-content fields.
#include <bits/stdc++.h>
using namespace std;
using i64=long long;
struct Row{int idx,rho,m,n[10],aq,rem;};
struct Caps{int LL0_L=0,LL1_L=0,LL1_H=0,LH_L=0,LH_H=0,HH1_L=0,HH1_H=0,HH0_H=0;};
static map<int,Caps> cc;
static Caps caps_of(int m,int rho){
    int key=m*100+rho;
    auto it=cc.find(key); if(it!=cc.end()) return it->second;
    int rs=m-1-rho; Caps c;
    for(int r=1;r<m;r++) for(int s=r;s<m;s++){
        int t=(r+s)%m;
        if(r<=rs&&s<=rs){
            if(r+s<=rs) c.LL0_L++;
            else if(t==0){}
            else if(r+s<m) c.LL1_H++;
            else c.LL1_L++;
        } else if(r>rs&&s>rs){
            int a=r-rs,b=s-rs;
            if(a+b<=rho+1){ if(t==0){} else if(r+s<m) c.HH1_H++; else c.HH1_L++; }
            else c.HH0_H++;
        } else { if(t==0){} else if(r+s<m) c.LH_H++; else c.LH_L++; }
    }
    cc[key]=c; return c;
}
static inline i64 pr(i64 x,i64 y){return (x>0&&y>0)?x*y:0;}
static inline i64 rep(i64 x){return x>0?x*(x+1)/2:0;}
static inline i64 mn(i64 a,i64 b){return a<b?a:b;}
static bool pairfeas(const int cnt[10],int T,bool fixed,int q){
    int tot=0; for(int v=1;v<=q;v++) tot+=cnt[v];
    if(fixed? (tot%2!=1):(tot%2!=0)) return false;
    int lo=fixed?1:0, hi=fixed?q:0;
    for(int fv=lo;fv<=hi;fv++){
        if(fixed && (cnt[fv]<=0 || 2*fv<T)) continue;
        int a[128],len=0; bool ok=true;
        for(int v=1;v<=q;v++){
            int k=cnt[v]-(fixed&&v==fv?1:0);
            if(k<0){ok=false;break;}
            for(int z=0;z<k;z++) a[len++]=v;
        }
        if(!ok) continue;
        int i=0,j=len-1;
        while(i<j){ if(a[i]+a[j]<T){ok=false;break;} i++; j--; }
        if(ok && i==j && 2*a[i]<T) ok=false;
        if(ok) return true;
    }
    return false;
}
static bool refl_ok(const int n[10],const int h[10],int m,int rho){
    int q=9, rs=m-1-rho; int H[10],L[10]; int sH=0,sL=0;
    for(int v=1;v<=q;v++){H[v]=h[v];sH+=H[v];L[v]=n[v]-h[v];sL+=L[v];}
    if(sH!=rho || L[q]<1) return false;
    L[q]--; sL--;
    if(sL!=rs-1) return false;
    return pairfeas(H,q+1,(rho%2)==1,q) && pairfeas(L,q,(rs%2)==0,q);
}
// returns 0 fail combined, 1 pass combined only, 2 pass combined+refl
static int eval(const Row&row,const int n[10],const int h2_8[10],const Caps&c,int h9){
    int n9=row.n[9], m=row.m, rho=row.rho;
    if(h9<0 || h9>n9-1) return 0;
    i64 l[10],hh[10]; for(int v=1;v<=9;v++){ hh[v]=(v>=2&&v<=8)?h2_8[v]:0; l[v]=row.n[v]-hh[v]; }
    i64 LL[19]={0},LH[19]={0},HH[19]={0};
    for(int u=1;u<=9;u++){
        LL[2*u]+=rep(l[u]); HH[2*u]+=rep(hh[u]);
        for(int v=u+1;v<=9;v++){ LL[u+v]+=pr(l[u],l[v]); HH[u+v]+=pr(hh[u],hh[v]); }
        for(int w=1;w<=9;w++) LH[u+w]+=pr(l[u],hh[w]);
    }
    i64 LL0=c.LL0_L, LL1T=c.LL1_L+c.LL1_H, LHT=c.LH_L+c.LH_H, HH1T=c.HH1_L+c.HH1_H, HH0=c.HH0_H;
    i64 need=0;
    for(int v=2;v<=9;v++){
        i64 P=mn(LL[v],LL0)+mn(LL[v-1],LL1T)+mn(LH[v],LHT)+mn(HH[v+1],HH1T)+mn(HH[v],HH0);
        i64 PL=mn(LL[v],LL0)+mn(LL[v-1],c.LL1_L)+mn(LH[v],c.LH_L)+mn(HH[v+1],c.HH1_L);
        i64 PH=mn(LL[v-1],c.LL1_H)+mn(LH[v],c.LH_H)+mn(HH[v+1],c.HH1_H)+mn(HH[v],HH0);
        if(v<=8){
            int lv=row.n[v]-(int)hh[v], hv=(int)hh[v];
            i64 cov=mn(P,mn((i64)lv,PL)+mn((i64)hv,PH));
            need+=row.n[v]-cov;
            if(need>row.rem) return 0;
        }else{
            int l9=n9-h9;
            bool ok9=((PL>=l9-1&&PH>=h9&&P>=row.aq)||(h9>=1&&PL>=l9&&PH>=h9-1&&P>=row.aq));
            if(!ok9) return 0;
        }
    }
    if(need>row.rem) return 0;
    int h[10]={0}; for(int v=2;v<=8;v++)h[v]=(int)hh[v]; h[9]=h9;
    if(!refl_ok(row.n,h,m,rho)) return 1;
    return 2;
}
int main(int argc,char**argv){
    if(argc<4){fprintf(stderr,"usage: %s input.tsv kill.jsonl surv.jsonl\n",argv[0]);return 2;}
    ifstream fin(argv[1]); string line; vector<Row> rows;
    while(getline(fin,line)){
        if(line.empty()||line[0]=='#')continue;
        stringstream ss(line); Row r; ss>>r.idx>>r.rho>>r.m;
        for(int u=1;u<=9;u++) ss>>r.n[u]; ss>>r.aq>>r.rem; rows.push_back(r);
    }
    sort(rows.begin(),rows.end(),[](const Row&a,const Row&b){if(a.idx!=b.idx)return a.idx<b.idx;return a.rho<b.rho;});
    // parse kill records into map key -> (status,tested,passP)
    struct K{string st;int tested,passP;};
    map<pair<int,int>,K> km;
    ifstream fk(argv[2]);
    while(getline(fk,line)){
        if(line.empty())continue;
        int idx,rho,m,tested,passP; char st[8];
        // format: {"Delta":43,"idx":I,"rho":R,"m":M,"status":"SS","tested":T,"passP":P}
        if(sscanf(line.c_str(),"{\"Delta\":44,\"idx\":%d,\"rho\":%d,\"m\":%d,\"status\":\"%7[^\"]\",\"tested\":%d,\"passP\":%d}",&idx,&rho,&m,st,&tested,&passP)!=6){
            fprintf(stderr,"bad kill line %s\n",line.c_str()); return 2;
        }
        km[{idx,rho}]={string(st),tested,passP};
    }
    map<pair<int,int>,vector<int>> sm;
    ifstream fs(argv[3]);
    while(getline(fs,line)){
        if(line.empty())continue;
        int idx,rho,m; int w[9];
        // format: {"Delta":43,"idx":I,"rho":R,"m":M,"status":"R","witness":[w1,...,w9]}
        int got=sscanf(line.c_str(),"{\"Delta\":44,\"idx\":%d,\"rho\":%d,\"m\":%d,\"status\":\"R\",\"witness\":[%d,%d,%d,%d,%d,%d,%d,%d,%d]}",&idx,&rho,&m,&w[0],&w[1],&w[2],&w[3],&w[4],&w[5],&w[6],&w[7],&w[8]);
        if(got!=12){fprintf(stderr,"bad surv line %s\n",line.c_str());return 2;}
        sm[{idx,rho}]=vector<int>(w,w+9);
    }
    size_t pos=0; long long nk=0,ns=0,kP=0,kR=0;
    for(const Row&row:rows){
        Caps c=caps_of(row.m,row.rho);
        int ns_n2=row.n[2],n3=row.n[3],n4=row.n[4],n5=row.n[5],n6=row.n[6],n7=row.n[7],n8=row.n[8];
        long long tested=0,passP=0; bool surv=false; int wit[10]={0};
        for(int h2=0;h2<=ns_n2&&!surv;h2++)for(int h3=0;h3<=n3&&!surv;h3++)for(int h4=0;h4<=n4&&!surv;h4++)
        for(int h5=0;h5<=n5&&!surv;h5++)for(int h6=0;h6<=n6&&!surv;h6++)for(int h7=0;h7<=n7&&!surv;h7++)for(int h8=0;h8<=n8&&!surv;h8++){
            int h[10]={0}; h[2]=h2;h[3]=h3;h[4]=h4;h[5]=h5;h[6]=h6;h[7]=h7;h[8]=h8;
            int s=h2+h3+h4+h5+h6+h7+h8; int h9=row.rho-s;
            if(h9<0||h9>row.n[9]-1)continue;
            tested++;
            int r=eval(row,row.n,h,c,h9);
            if(r==0)continue;
            passP++;
            if(r==2){surv=true; for(int v=2;v<=8;v++)wit[v]=h[v]; wit[9]=h9; break;}
        }
        auto key=make_pair(row.idx,row.rho);
        if(surv){
            ns++;
            auto it=sm.find(key);
            if(it==sm.end()){fprintf(stderr,"missing survivor %d %d\n",row.idx,row.rho);return 1;}
            if(it->second[0]!=0){fprintf(stderr,"witness h1 nonzero\n");return 1;}
            for(int v=2;v<=9;v++) if(it->second[v-1]!=wit[v]){fprintf(stderr,"witness mismatch %d %d v%d stored=%d calc=%d\n",row.idx,row.rho,v,it->second[v-1],wit[v]);return 1;}
            // check no kill record
            if(km.count(key)){fprintf(stderr,"survivor also killed %d %d\n",row.idx,row.rho);return 1;}
        } else {
            nk++;
            if(passP==0)kP++; else kR++;
            auto it=km.find(key);
            if(it==km.end()){fprintf(stderr,"missing kill %d %d\n",row.idx,row.rho);return 1;}
            string expect=passP==0?"P":"PR";
            if(it->second.st!=expect||it->second.tested!=tested||it->second.passP!=passP){
                fprintf(stderr,"kill record mismatch %d %d expect %s %lld %lld got %s %d %d\n",row.idx,row.rho,expect.c_str(),tested,passP,it->second.st.c_str(),it->second.tested,it->second.passP);return 1;
            }
            if(sm.count(key)){fprintf(stderr,"killed also survivor %d %d\n",row.idx,row.rho);return 1;}
        }
    }
    if(km.size()!=nk || sm.size()!=ns){
        fprintf(stderr,"extra records km=%zu/%lld sm=%zu/%lld\n",km.size(),nk,sm.size(),ns);return 1;
    }
    printf("VERIFY_ARITH_OK rows=%zu kill=%lld (P=%lld PR=%lld) surv=%lld\n",rows.size(),nk,kP,kR,ns);
    return 0;
}

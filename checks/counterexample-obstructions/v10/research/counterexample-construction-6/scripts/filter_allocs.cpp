#include <bits/stdc++.h>
using namespace std;
using int64 = long long;
struct Row { int idx, rho, m; int n[10]; int aq, rem; };
struct Caps { int LL0_L=0, LL1_L=0, LL1_H=0, LH_L=0, LH_H=0, HH1_L=0, HH1_H=0, HH0_H=0; };
struct Profile { int s; int h[10]; int64 LL[19], LH[19], HH[19]; };
static inline int64 prod(int64 x,int64 y){return (x>0&&y>0)?x*y:0;}
static inline int64 rep(int64 x){return x>0?x*(x+1)/2:0;}
static unordered_map<int,Caps> capcache;
static Caps getCaps(int m,int rho){
    int key=(m<<8)|rho; auto it=capcache.find(key); if(it!=capcache.end()) return it->second;
    int rstar=m-1-rho; Caps c;
    for(int r=1;r<m;r++) for(int s=r;s<m;s++){
        int t=(r+s)%m;
        if(r<=rstar && s<=rstar){
            if(r+s<=rstar) c.LL0_L++;
            else { if(t==0){} else if(r+s<m) c.LL1_H++; else c.LL1_L++; }
        } else if(r>rstar && s>rstar){
            int a=r-rstar,b=s-rstar;
            if(a+b<=rho+1){ if(t==0){} else if(r+s<m) c.HH1_H++; else c.HH1_L++; }
            else c.HH0_H++;
        } else { if(t==0){} else if(r+s<m) c.LH_H++; else c.LH_L++; }
    }
    capcache[key]=c; return c;
}
static inline int64 minv(int64 a,int64 b){return a<b?a:b;}
static bool pair_feasible(const int cnt[10],int T,bool fixed,int q){
    int total=0; for(int v=1;v<=q;v++) total+=cnt[v];
    if(fixed){ if(total%2!=1) return false; } else { if(total%2!=0) return false; }
    int lo=fixed?1:0, hi=fixed?q:0;
    for(int fv=lo;fv<=hi;fv++){
        if(fixed && (cnt[fv]<=0 || 2*fv<T)) continue;
        int arr[128]; int len=0; bool ok=true;
        for(int v=1;v<=q;v++){
            int c=cnt[v]-(fixed&&v==fv?1:0);
            if(c<0){ok=false;break;}
            for(int k=0;k<c;k++) arr[len++]=v;
        }
        if(!ok) continue;
        int i=0,j=len-1;
        while(i<j){ if(arr[i]+arr[j]<T){ok=false;break;} i++; j--; }
        if(ok && i==j){ if(2*arr[i]<T) ok=false; }
        if(ok) return true;
    }
    return false;
}
static bool reflection_ok(const int n[10],const int h[10],int m,int rho){
    int q=9, rstar=m-1-rho;
    int Hcnt[10]={0}, Lcnt[10]={0}; int sumH=0,sumL=0;
    for(int v=1;v<=q;v++){ Hcnt[v]=h[v]; sumH+=Hcnt[v]; Lcnt[v]=n[v]-h[v]; sumL+=Lcnt[v]; }
    if(sumH!=rho) return false;
    if(Lcnt[q]<1) return false;
    Lcnt[q]-=1; sumL-=1;
    if(sumL!=rstar-1) return false;
    if(!pair_feasible(Hcnt,q+1,(rho%2)==1,q)) return false;
    if(!pair_feasible(Lcnt,q,(rstar%2)==0,q)) return false;
    return true;
}
static int eval_profile(const Row &row,const Profile &p,const Caps &c,int h9){
    int q=9, m=row.m, rho=row.rho, n9=row.n[9];
    if(h9<0 || h9>n9-1) return 0;
    int64 LL0=c.LL0_L, LL1T=c.LL1_L+c.LL1_H, LHT=c.LH_L+c.LH_H, HH1T=c.HH1_L+c.HH1_H, HH0=c.HH0_H;
    int64 need=0;
    for(int v=2;v<=9;v++){
        int64 P=minv(p.LL[v],LL0)+minv(p.LL[v-1],LL1T)+minv(p.LH[v],LHT)+minv(p.HH[v+1],HH1T)+minv(p.HH[v],HH0);
        int64 PL=minv(p.LL[v],LL0)+minv(p.LL[v-1],c.LL1_L)+minv(p.LH[v],c.LH_L)+minv(p.HH[v+1],c.HH1_L);
        int64 PH=minv(p.LL[v-1],c.LL1_H)+minv(p.LH[v],c.LH_H)+minv(p.HH[v+1],c.HH1_H)+minv(p.HH[v],HH0);
        if(v<=8){
            int lv=row.n[v]-p.h[v], hv=p.h[v];
            int64 cov=minv(P,minv((int64)lv,PL)+minv((int64)hv,PH));
            need += row.n[v]-cov;
            if(need>row.rem) return 0;
        } else {
            int l9=n9-h9;
            bool ok9=((PL>=l9-1 && PH>=h9 && P>=row.aq)||(h9>=1 && PL>=l9 && PH>=h9-1 && P>=row.aq));
            if(!ok9) return 0;
        }
    }
    if(need>row.rem) return 0;
    int h[10]={0}; for(int v=2;v<=8;v++) h[v]=p.h[v]; h[9]=h9;
    if(!reflection_ok(row.n,h,m,rho)) return 1;
    return 2;
}
int main(int argc,char**argv){
    if(argc<3){fprintf(stderr,"usage: %s input.tsv out_surv_allocs.jsonl\n",argv[0]);return 2;}
    ifstream fin(argv[1]); string line; vector<Row> rows;
    while(getline(fin,line)){
        if(line.empty()||line[0]=='#')continue;
        stringstream ss(line); Row r; ss>>r.idx>>r.rho>>r.m;
        for(int u=1;u<=9;u++) ss>>r.n[u]; ss>>r.aq>>r.rem; rows.push_back(r);
    }
    sort(rows.begin(),rows.end(),[](const Row&a,const Row&b){if(a.idx!=b.idx)return a.idx<b.idx;return a.rho<b.rho;});
    ofstream fout(argv[2]);
    size_t i=0; long long nsurv=0, nkillP=0, nkillR=0, total_tested=0;
    while(i<rows.size()){
        size_t j=i; int idx=rows[i].idx; while(j<rows.size() && rows[j].idx==idx) j++;
        const Row &r0=rows[i];
        int n2=r0.n[2],n3=r0.n[3],n4=r0.n[4],n5=r0.n[5],n6=r0.n[6],n7=r0.n[7],n8=r0.n[8];
        size_t prodcount=(size_t)(n2+1)*(n3+1)*(n4+1)*(n5+1)*(n6+1)*(n7+1)*(n8+1);
        vector<Profile> profs; profs.reserve(prodcount);
        for(int h2=0;h2<=n2;h2++)for(int h3=0;h3<=n3;h3++)for(int h4=0;h4<=n4;h4++)
        for(int h5=0;h5<=n5;h5++)for(int h6=0;h6<=n6;h6++)for(int h7=0;h7<=n7;h7++)for(int h8=0;h8<=n8;h8++){
            Profile p; memset(&p,0,sizeof(p));
            p.h[2]=h2;p.h[3]=h3;p.h[4]=h4;p.h[5]=h5;p.h[6]=h6;p.h[7]=h7;p.h[8]=h8;
            p.s=h2+h3+h4+h5+h6+h7+h8;
            int l[10],hh[10];
            for(int v=1;v<=9;v++){int hv=p.h[v];hh[v]=hv;l[v]=r0.n[v]-hv;}
            for(int u=1;u<=9;u++){
                p.LL[2*u]+=rep(l[u]); p.HH[2*u]+=rep(hh[u]);
                for(int v=u+1;v<=9;v++){ p.LL[u+v]+=prod(l[u],l[v]); p.HH[u+v]+=prod(hh[u],hh[v]); }
                for(int w=1;w<=9;w++) p.LH[u+w]+=prod(l[u],hh[w]);
            }
            profs.push_back(p);
        }
        for(size_t k=i;k<j;k++){
            const Row &row=rows[k]; Caps c=getCaps(row.m,row.rho);
            total_tested++;
            vector<array<int,8>> allocs;
            for(const Profile &p: profs){
                int h9=row.rho-p.s;
                if(h9<0 || h9>row.n[9]-1) continue;
                int res=eval_profile(row,p,c,h9);
                if(res==2) allocs.push_back({p.h[2],p.h[3],p.h[4],p.h[5],p.h[6],p.h[7],p.h[8],h9});
            }
            if(!allocs.empty()){
                nsurv++;
                fout << "{\"idx\":"<<row.idx<<",\"rho\":"<<row.rho<<",\"m\":"<<row.m<<",\"allocs\":[";
                for(size_t a=0;a<allocs.size();a++){
                    if(a) fout<<",";
                    fout<<"[";
                    for(int z=0;z<8;z++){ if(z) fout<<","; fout<<allocs[a][z]; }
                    fout<<"]";
                }
                fout<<"]}\n";
            } else {
                // distinguish P vs PR: re-run until first res==1
                bool any1=false;
                for(const Profile &p: profs){
                    int h9=row.rho-p.s; if(h9<0||h9>row.n[9]-1)continue;
                    int res=eval_profile(row,p,c,h9);
                    if(res==1){ any1=true; break; }
                }
                if(any1) nkillR++; else nkillP++;
            }
        }
        i=j;
    }
    fout.close();
    printf("ALLOC_SCAN rows=%zu surv=%lld killP=%lld killR=%lld\n",rows.size(),nsurv,nkillP,nkillR);
    return 0;
}

// Exhaustive exact checker for the n=5 combinatorial inequalities on admissible downsets K in N^4.
// Usage: ./bicheck_final MMAX maxlev [verbose]
// For each m = 5..MMAX: all downsets K containing 0,e1,..,e4 with |K|<=m, all 4-subsets r of {1,..,m-1}
// with injective residues rho(x)=sum x_i r_i mod m on K, all level vectors a in {1..maxlev}^4:
//   (W)  walk: for all x in K, Phi_K(w(x)) = sum_{y in K, w(y)<=w(x)} (floor((w(x)-w(y))/m)-kappa(y)) >= 1
//   (LI) local: for all x in K\{0}: sum_{0!=d<=x} floor((w(d)-1)/m) - sum_{y<x} kappa(y) >= kappa(x)+1
//   (BI) boundary: for every downset Y of K (M=max w(K)):
//        sum_{x in boundary_K(Y)} max(0,|supp x|-1) <= sum_{y in Y} floor((M-w(y))/m)
//   (KB) kappa-boundary: sum_{x in boundary_K(Y)} kappa(x) <= sum_{y in Y} floor((M-w(y))/m)
//   (SI) slack: sum_{y in Y} (M-w(y)) >= m*sum_{x in boundary} max(0,|supp x|-1) + |Y|(|Y|-1)/2
// Exact integer arithmetic only (64-bit signed; max weight and sums well below overflow for MMAX<=16).
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
typedef array<int,4> W4;
static int mglob;
static vector<vector<W4>> downs;
static unordered_set<string> seen;
static string encode(const vector<W4>& J){ string s; s.resize(J.size()*4); int p=0; for(auto &x: J) for(int i=0;i<4;i++) s[p++]=char(x[i]); return s; }
static bool addable(const vector<W4>& J,const W4& y){ for(int i=0;i<4;i++) if(y[i]>0){ W4 z=y; z[i]--; if(!binary_search(J.begin(),J.end(),z)) return false; } return true; }
static void gen_downsets(){
    downs.clear(); seen.clear();
    vector<W4> base={{0,0,0,0},{0,0,0,1},{0,0,1,0},{0,1,0,0},{1,0,0,0}};
    function<void(vector<W4>&)> rec = [&](vector<W4>& J){
        if(!seen.insert(encode(J)).second) return;
        downs.push_back(J);
        if((int)J.size()>=mglob) return;
        set<W4> cand;
        for(auto &x: J) for(int i=0;i<4;i++){ W4 y=x; y[i]++; if(binary_search(J.begin(),J.end(),y)) continue; if(addable(J,y)) cand.insert(y); }
        for(auto &y: cand){ vector<W4> J2=J; J2.insert(lower_bound(J2.begin(),J2.end(),y),y); rec(J2); }
    };
    rec(base);
}
int main(int argc,char**argv){
    int MMAX=argc>1?atoi(argv[1]):12, maxlev=argc>2?atoi(argv[2]):2;
    bool verbose = argc>3 && string(argv[3])=="verbose";
    for(int m=5;m<=MMAX;m++){
        mglob=m; gen_downsets();
        long long nAdm=0, nCfg=0, nYtot=0, badW=0, badLI=0, badBI=0, badKB=0, badSI=0;
        ll worstWalk=LLONG_MAX, minSI=LLONG_MAX, maxlhsBI=LLONG_MIN, maxlhsKB=LLONG_MIN;
        for(int r0=1;r0<m;r0++)for(int r1=r0+1;r1<m;r1++)for(int r2=r1+1;r2<m;r2++)for(int r3=r2+1;r3<m;r3++){
            int r[4]={r0,r1,r2,r3};
            for(auto &K: downs){
                int sz=K.size(); if(sz>62) continue;
                int res[64]; bool ok=true;
                for(int i=0;i<sz && ok;i++){ int rr=0; for(int c=0;c<4;c++) rr=(rr + K[i][c]*r[c])%m; for(int j=0;j<i;j++) if(res[j]==rr){ ok=false; break; } res[i]=rr; }
                if(!ok) continue;
                nAdm++;
                vector<int> ord(sz); iota(ord.begin(),ord.end(),0);
                sort(ord.begin(),ord.end(),[&](int i,int j){ int si=0,sj=0; for(int c=0;c<4;c++){si+=K[i][c];sj+=K[j][c];} if(si!=sj) return si<sj; return K[i]<K[j]; });
                vector<W4> Kt(sz); for(int i=0;i<sz;i++) Kt[i]=K[ord[i]];
                vector<int> pm(sz,0);
                for(int i=0;i<sz;i++){ int mask=0; for(int j=0;j<i;j++){ int diff=0; bool le=true; for(int c=0;c<4;c++){ if(Kt[j][c]>Kt[i][c]) le=false; diff+=Kt[i][c]-Kt[j][c]; } if(le&&diff==1) mask|=1<<j; } pm[i]=mask; }
                int tot=1; for(int i=0;i<4;i++) tot*=maxlev;
                for(int lv=0;lv<tot;lv++){
                    int a[4]; int t=lv; for(int i=0;i<4;i++){ a[i]=1+(t%maxlev); t/=maxlev; }
                    nCfg++;
                    vector<ll> w(sz); ll M=0; vector<int> kap(sz),sup(sz);
                    for(int i=0;i<sz;i++){ ll v=0; for(int c=0;c<4;c++) v+=(ll)Kt[i][c]*((ll)a[c]*m+r[c]); w[i]=v; M=max(M,v); int s=0; for(int c=0;c<4;c++) s+=(Kt[i][c]*r[c])%m; kap[i]=s/m; int sp=0; for(int c=0;c<4;c++) if(Kt[i][c]>0) sp++; sup[i]=max(0,sp-1); }
                    for(int i=0;i<sz;i++){
                        ll M2=w[i]; if(M2<m) continue;
                        ll phi=0; for(int j=0;j<sz;j++) if(w[j]<=M2) phi+=(M2-w[j])/m-kap[j];
                        worstWalk=min(worstWalk,phi);
                        if(phi<1){ badW++; if(verbose&&badW<4) printf("WALK FAIL m=%d r=(%d,%d,%d,%d) a=(%d,%d,%d,%d) x=(%d,%d,%d,%d) phi=%lld\n",m,r0,r1,r2,r3,a[0],a[1],a[2],a[3],Kt[i][0],Kt[i][1],Kt[i][2],Kt[i][3],phi); }
                    }
                    for(int i=0;i<sz;i++){
                        if(Kt[i]==W4{0,0,0,0}) continue;
                        ll sum=0; W4 x=Kt[i];
                        for(int d0=0;d0<=x[0];d0++)for(int d1=0;d1<=x[1];d1++)for(int d2=0;d2<=x[2];d2++)for(int d3=0;d3<=x[3];d3++){
                            if(d0==0&&d1==0&&d2==0&&d3==0) continue;
                            int dd[4]={d0,d1,d2,d3}; ll wd=0; for(int c=0;c<4;c++) wd+=(ll)dd[c]*((ll)a[c]*m+r[c]);
                            sum+=(wd-1)/m;
                        }
                        for(int j=0;j<sz;j++) if(j!=i){ bool le=true; for(int c=0;c<4;c++) if(Kt[j][c]>x[c]) le=false; if(le) sum-=kap[j]; }
                        if(sum<kap[i]+1){ badLI++; if(verbose&&badLI<4) printf("LI FAIL m=%d x=(%d,%d,%d,%d)\n",m,x[0],x[1],x[2],x[3]); }
                    }
                    vector<ll> D(sz); for(int i=0;i<sz;i++) D[i]=(M-w[i])/m;
                    function<void(int,uint64_t)> rec2 = [&](int idx, uint64_t mask){
                        if(idx==sz){
                            ll lhs=0,lhsK=0,rhs=0,sy=0; int sY=0;
                            for(int i=0;i<sz;i++) if(mask>>i&1){ rhs+=D[i]; sy += M-w[i]; sY++; }
                            for(int i=0;i<sz;i++) if(!(mask>>i&1) && (pm[i]&~mask)==0){ lhs+=sup[i]; lhsK+=kap[i]; }
                            nYtot++;
                            if(lhs>0 && lhs-rhs>maxlhsBI) maxlhsBI=lhs-rhs;
                            if(lhsK>0 && lhsK-rhs>maxlhsKB) maxlhsKB=lhsK-rhs;
                            if(lhs>rhs){ badBI++; if(verbose&&badBI<4) printf("BI FAIL m=%d\n",m); }
                            if(lhsK>rhs){ badKB++; if(verbose&&badKB<4) printf("KB FAIL m=%d\n",m); }
                            if(sY>0){ ll si = sy - (ll)m*lhs - (ll)sY*(sY-1)/2; minSI=min(minSI,si); if(si<0) badSI++; }
                            return;
                        }
                        rec2(idx+1,mask); if((pm[idx]&~mask)==0) rec2(idx+1, mask|(1ULL<<idx));
                    };
                    rec2(0,0);
                }
            }
        }
        printf("m=%d downsets=%zu admissible_KR=%lld configs=%lld Ytot=%lld | badW=%lld badLI=%lld badBI=%lld badKB=%lld badSI=%lld | worstWalk=%lld minSI=%lld maxlhsBI=%lld maxlhsKB=%lld\n",
               m, downs.size(), nAdm, nCfg, nYtot, badW, badLI, badBI, badKB, badSI, worstWalk, minSI, maxlhsBI, maxlhsKB);
        fflush(stdout);
    }
    return 0;
}

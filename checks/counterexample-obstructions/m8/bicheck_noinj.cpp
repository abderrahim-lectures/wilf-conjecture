// Same as bicheck but WITHOUT injectivity requirement: all downsets K (size<=m) and all r tuples (with repetition).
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
    int MMAX=argc>1?atoi(argv[1]):8, maxlev=argc>2?atoi(argv[2]):2;
    for(int m=5;m<=MMAX;m++){
        mglob=m; gen_downsets();
        long long nCfg=0, badBI=0, badKB=0, badW=0; ll maxlhsBI=LLONG_MIN, maxlhsKB=LLONG_MIN, minWalk=LLONG_MAX;
        for(int r0=1;r0<m;r0++)for(int r1=1;r1<m;r1++)for(int r2=1;r2<m;r2++)for(int r3=1;r3<m;r3++){
            int r[4]={r0,r1,r2,r3};
            for(auto &K: downs){
                int sz=K.size(); if(sz>30) continue;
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
                    for(int i=0;i<sz;i++){ ll M2=w[i]; if(M2<m) continue; ll phi=0; for(int j=0;j<sz;j++) if(w[j]<=M2) phi+=(M2-w[j])/m-kap[j]; minWalk=min(minWalk,phi); if(phi<1) badW++; }
                    vector<ll> D(sz); for(int i=0;i<sz;i++) D[i]=(M-w[i])/m;
                    function<void(int,uint64_t)> rec2 = [&](int idx, uint64_t mask){
                        if(idx==sz){ ll lhs=0,lhsK=0,rhs=0; for(int i=0;i<sz;i++) if(mask>>i&1) rhs+=D[i]; for(int i=0;i<sz;i++) if(!(mask>>i&1) && (pm[i]&~mask)==0){ lhs+=sup[i]; lhsK+=kap[i]; } if(lhs>0 && lhs-rhs>maxlhsBI) maxlhsBI=lhs-rhs; if(lhsK>0 && lhsK-rhs>maxlhsKB) maxlhsKB=lhsK-rhs; if(lhs>rhs) badBI++; if(lhsK>rhs) badKB++; return; }
                        rec2(idx+1,mask); if((pm[idx]&~mask)==0) rec2(idx+1, mask|(1ULL<<idx));
                    };
                    rec2(0,0);
                }
            }
        }
        printf("NOINJ m=%d configs=%lld badW=%lld badBI=%lld badKB=%lld maxlhsBI=%lld maxlhsKB=%lld minWalk=%lld\n",m,nCfg,badW,badBI,badKB,maxlhsBI,maxlhsKB,minWalk); fflush(stdout);
    }
}

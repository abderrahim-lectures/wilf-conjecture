#include <bits/stdc++.h>
using namespace std;

struct Shape { int M; vector<array<int,3>> pts; };

Shape makeY(int d){
    set<array<int,3>> S;
    S.insert({0,0,0});
    for(int i=0;i<=d;i++) for(int k=0;i+k<=d;k++) S.insert({i,0,k});
    for(int j=0;j<=d;j++) for(int k=0;j+k<=d;k++) S.insert({0,j,k});
    S.insert({1,1,0});
    Shape sh; sh.M=S.size(); for(auto&u:S) sh.pts.push_back(u); return sh;
}

bool find_inj(const Shape& sh, bool verbose=false){
    int M=sh.M;
    int W=(M+63)/64;
    vector<uint64_t> full(W, ~0ULL);
    if(M%64) full.back()=(1ULL<<(M%64))-1;
    // dedupe differences mod M, skip zero
    set<array<int,3>> ds;
    int n=sh.pts.size();
    for(int i=0;i<n;i++) for(int j=0;j<i;j++){
        int dx=sh.pts[i][0]-sh.pts[j][0];
        int dy=sh.pts[i][1]-sh.pts[j][1];
        int dz=sh.pts[i][2]-sh.pts[j][2];
        dx%=M; if(dx<0)dx+=M; dy%=M; if(dy<0)dy+=M; dz%=M; if(dz<0)dz+=M;
        if(dx||dy||dz) ds.insert({dx,dy,dz});
    }
    vector<array<int,3>> diffs(ds.begin(),ds.end());
    // For each diff d and R compute mask of c with R+d2*c=0 mod M.
    // Store flat masks[(idx*M+R)*W + w] huge: diffs*M*W maybe n^2*M^2/64.
    // Instead loop a,b and compute bad c mask on fly using precomputed solutions by (d2,R)?
    // Precompute sols[d2][R] list of c (often gcd count).
    vector<vector<vector<int>>> sol(M, vector<vector<int>>(M));
    for(int d2=0;d2<M;d2++) for(int R=0;R<M;R++){
        int g=std::gcd(d2,M);
        if(R%g!=0) continue;
        int mod=M/g;
        if(mod==1){ for(int c=0;c<M;c++) sol[d2][R].push_back(c); continue; }
        int d2p=d2/g, Rp=R/g;
        // inverse d2p mod mod
        int inv=1;
        // extended gcd
        int a=d2p,b=mod,u=1,v=0;
        while(b){int t=a/b; a-=t*b; swap(a,b); u-=t*v; swap(u,v);}
        inv=(u%mod+mod)%mod;
        int c0=(long long)(mod-Rp%mod)*inv%mod; // wrong sign: c ≡ -Rp * inv
        c0=((long long)(-Rp)%mod+mod)%mod*inv%mod;
        for(int c=c0;c<M;c+=mod) sol[d2][R].push_back(c);
    }
    vector<uint64_t> bad(W);
    for(int a=0;a<M;a++){
        for(int b=0;b<M;b++){
            fill(bad.begin(),bad.end(),0);
            bool possible=true;
            for(auto& d:diffs){
                int R=((long long)d[0]*a+(long long)d[1]*b)%M;
                int d2=d[2];
                if(d2==0){ if(R==0){possible=false;break;} continue; }
                for(int c: sol[d2][R]){
                    bad[c>>6] |= 1ULL<<(c&63);
                }
                bool all=true; for(int w=0;w<W;w++) if((bad[w]&full[w])!=full[w]){all=false;break;}
                if(all){possible=false;break;}
            }
            if(possible){
                for(int c=0;c<M;c++) if(!(bad[c>>6]>>(c&63)&1)){
                    if(verbose) cerr<<"FOUND "<<a<<","<<b<<","<<c<<"\n";
                    return true;
                }
            }
        }
    }
    return false;
}

int main(int argc,char**argv){
    int d=stoi(argv[1]);
    bool y = argc<3 || string(argv[2])!="X";
    Shape sh;
    if(y){sh=makeY(d);} else {
        set<array<int,3>> S; S.insert({0,0,0});
        for(int i=0;i<=d;i++) for(int k=0;i+k<=d;k++) S.insert({i,0,k});
        for(int j=0;j<=d;j++) for(int k=0;j+k<=d;k++) S.insert({0,j,k});
        sh.M=S.size(); for(auto&u:S) sh.pts.push_back(u);
    }
    auto t0=chrono::steady_clock::now();
    bool ok=find_inj(sh,true);
    double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    cout<<"d="<<d<<" type="<<(y?"Y":"X")<<" m="<<sh.M<<" inj="<<ok<<" time="<<sec<<"\n";
}

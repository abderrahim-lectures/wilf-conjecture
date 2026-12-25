// Exact verification: for d=2..13, every downset X with B_d subseteq X subseteq S_d
// has no injective linear residue map modulo |X|.
// Here B_d={u in N^3: |u|<=d, at least one coordinate 0}, S_d={u: |u|<=d}.
// Method (exact integer arithmetic, no floating point):
//  M=|X| ranges from |B_d| to |S_d|.
//  (i) M=|B_d|: if X=B_d injected, |X|=M forces surjectivity, hence
//      gcd(a,b,c,M)=1; enumerate all primitive triples modulo units and check.
//  (ii) M>|B_d|: write X=B_d disjoint I (I=interior points). If a+b+c=0 mod M
//      then phi(u)=phi(u-t(1,1,1)) with t=min(u), a boundary point, so no interior
//      point is free. Otherwise enumerate all primitive injective maps of B_d and
//      count the maximum number of distinct free residues attained by interior
//      points; assert this is strictly less than M-|B_d|. Then no I of size M-|B_d|
//      can fill the free residues.
// Candidate enumeration is complete: every primitive triple has some unit entry;
// scale the first unit entry (a,b,c order) to 1 and split into three disjoint cases;
// triples with no unit entry are enumerated separately.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
    int d0=atoi(argv[1]), d1=atoi(argv[2]);
    int Mlo_arg=-1, Mhi_arg=-1;
    if(argc>=5){ Mlo_arg=atoi(argv[3]); Mhi_arg=atoi(argv[4]); }
    bool allok=true;
    for(int d=d0;d<=d1;d++){
        vector<array<int,3>> B,Int;
        for(int i=0;i<=d;i++)for(int j=0;j<=d-i;j++)for(int k=0;k<=d-i-j;k++){
            if(i==0||j==0||k==0) B.push_back({i,j,k}); else Int.push_back({i,j,k});
        }
        int mB=B.size(), nInt=Int.size(), N=mB+nInt;
        cerr<<"d="<<d<<" |B|="<<mB<<" |Int|="<<nInt<<" |S|="<<N<<"\n";
        int Mlo = (Mlo_arg>=0? max(mB, Mlo_arg) : mB);
        int Mhi = (Mhi_arg>=0? min(N, Mhi_arg) : N);
        for(int M=Mlo;M<=Mhi;M++){
            int nfree=M-mB;
            vector<unsigned char> seen(M);
            vector<int> nonunits; for(int u=0;u<M;u++) if(std::gcd(u,M)!=1) nonunits.push_back(u);
            long long inj_count=0; int maxDistinct=0; int nz_inj=0;
            auto test=[&](int a,int b,int c,bool skipDeltaZero)->void{
                if(a==0||b==0||c==0||a==b||a==c||b==c) return;
                if(std::gcd(std::gcd(a,b),std::gcd(c,M))!=1) return;
                if(skipDeltaZero && ((a+b+c)%M==0)) return;
                fill(seen.begin(),seen.end(),0);
                for(auto&p:B){int r=(a*p[0]+b*p[1]+c*p[2])%M; if(seen[r]) return; seen[r]=1;}
                inj_count++;
                if((a+b+c)%M!=0) nz_inj++;
                // distinct free residues attained by interior points
                if(nfree>0){
                    vector<unsigned char> usedFree(M,0);
                    int cnt=0;
                    for(auto&p:Int){
                        int r=(a*p[0]+b*p[1]+c*p[2])%M;
                        if(!seen[r] && !usedFree[r]){ usedFree[r]=1; cnt++; }
                    }
                    if(cnt>maxDistinct) maxDistinct=cnt;
                }
            };
            bool skipDZ = (M>mB);
            // case 1: a unit -> scale a=1
            for(int b=0;b<M;b++)for(int c=0;c<M;c++) test(1,b,c,skipDZ);
            // case 2: a nonunit, b unit -> scale b=1
            int nu=nonunits.size();
            for(int ia=0;ia<nu;ia++){int a=nonunits[ia]; if(a==0)continue; for(int c=0;c<M;c++) test(a,1,c,skipDZ);}
            // case 3: a,b nonunit, c unit -> scale c=1
            for(int ia=0;ia<nu;ia++){int a=nonunits[ia]; if(a==0)continue; for(int ib=0;ib<nu;ib++){int b=nonunits[ib]; if(b==0||b==a)continue; test(a,b,1,skipDZ);}}
            // case 4: no unit entry
            for(int ia=0;ia<nu;ia++){int a=nonunits[ia]; if(a==0)continue;
                for(int ib=0;ib<nu;ib++){int b=nonunits[ib]; if(b==0||b==a)continue;
                    for(int ic=0;ic<nu;ic++){int c=nonunits[ic]; if(c==0||c==a||c==b)continue; test(a,b,c,skipDZ);}
                }
            }
            bool ok;
            if(nfree==0){
                ok = (inj_count==0);
            }else{
                ok = (maxDistinct < nfree);
            }
            if(!ok){
                allok=false;
                cout<<"FAIL d="<<d<<" M="<<M<<" mB="<<mB<<" nfree="<<nfree<<" inj="<<inj_count<<" maxDistinct="<<maxDistinct<<"\n";
            }
            // Compact per-M certificate line (only for audit; saved to file)
            cout<<"REC d="<<d<<" M="<<M<<" mB="<<mB<<" nfree="<<nfree
                <<" inj="<<inj_count<<" nz_inj="<<nz_inj<<" maxDistinct="<<maxDistinct
                <<" ok="<<(ok?1:0)<<"\n";
        }
    }
    cout<<(allok?"ALL SIMPLEX BOUNDARY CHECKS PASSED":"SOME CHECKS FAILED")<<"\n";
    return allok?0:1;
}

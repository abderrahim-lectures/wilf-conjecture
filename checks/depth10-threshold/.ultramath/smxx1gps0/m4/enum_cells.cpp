// Exact Kunz enumeration m<=Mmax, q in [Qmin,Qmax], recording for
// NON-CONCENTRATED profiles:
//   (A) by (q,n): min of W0-rho, W0-rho+n*Lp, W0; counts; witness
//   (B) by (q,n,rho/M Farey cell): min W0-rho, count, witness
//   (C) by (q,n,profile p): mins of W0-rho, W0-rho+nLp, W0; counts
// Exact integers only.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Qmin=10,Qmax=12;
int Mglob;
struct CellKey {
    int a,b,c,d; // interval (a/b, c/d) with endpoints; closed point encoded a/b==c/d and mode=1
    int closed;
    bool operator<(CellKey const& o) const {
        return tie(a,b,c,d,closed)<tie(o.a,o.b,o.c,o.d,o.closed);
    }
};
static string cellstr(CellKey k){
    ostringstream os;
    os<<k.a<<"/"<<k.b<<(k.closed?"[=]":"(")<<k.c<<"/"<<k.d<<(k.closed?"":")");
    return os.str();
}
// Farey breakpoints of order <= q-1 in [0,1]
static void farey(int N, vector<pair<int,int>>& pts){
    pts.clear(); pts.push_back({0,1});
    for(int b=1;b<=N;b++) for(int a=1;a<=b;a++){
        if(std::gcd(a,b)!=1) continue;
        pts.push_back({a,b});
    }
    sort(pts.begin(),pts.end(),[](auto x,auto y){return (ll)x.first*y.second < (ll)y.first*x.second;});
    pts.erase(unique(pts.begin(),pts.end(),[](auto x,auto y){return (ll)x.first*y.second==(ll)y.first*x.second;}),pts.end());
}
static CellKey getcell(int rho,int M,int q){
    vector<pair<int,int>> pts; farey(q-1,pts);
    // compare rho/M with breakpoints
    for(int i=0;i<(int)pts.size();i++){
        ll lhs=(ll)rho*pts[i].second, rhs=(ll)M*pts[i].first;
        if(lhs==rhs){
            return CellKey{pts[i].first,pts[i].second,pts[i].first,pts[i].second,1};
        }
        if(lhs<rhs){
            auto L=pts[i-1]; auto R=pts[i];
            return CellKey{L.first,L.second,R.first,R.second,0};
        }
    }
    auto L=pts[pts.size()-2]; auto R=pts.back();
    return CellKey{L.first,L.second,R.first,R.second,0};
}
struct Stat{ ll cnt=0,minW0r=LLONG_MAX,minW0rnLp=LLONG_MAX,minW0=LLONG_MAX;
  int wm=0,wrho=0; vector<int> wp; };
struct ProfStat{ ll cnt=0,minW0r=LLONG_MAX,minW0rnLp=LLONG_MAX,minW0=LLONG_MAX; int wm=0,wrho=0; };
struct CellStat{ ll cnt=0,minW0r=LLONG_MAX; int wm=0,wrho=0; ll cnt_conc=0,minConc=LLONG_MAX; };

int main(int argc,char**argv){
    int Mmax=argc>1?atoi(argv[1]):8;
    Qmin=argc>2?atoi(argv[2]):10;
    Qmax=argc>3?atoi(argv[3]):12;
    map<pair<int,int>,Stat> byqn;
    map<tuple<int,int,CellKey>,CellStat> bycell;
    map<tuple<int,int,vector<int>>,ProfStat> byprof;
    for(int M=2;M<=Mmax;M++){
        vector<int> k(M,0);
        function<void(int)> rec=[&](int i){
            if(i==M){
                int q=0; for(int r=1;r<M;r++) q=max(q,k[r]);
                if(q<Qmin||q>Qmax) return;
                int imax=0; for(int r=1;r<M;r++) if(k[r]==q) imax=max(imax,r);
                int rho=M-1-imax; int c=q*M-rho;
                vector<int> w(M); for(int r=1;r<M;r++) w[r]=r+M*k[r];
                int lim=c+M;
                vector<char> inX(lim+1,0); for(int r=1;r<M;r++) inX[w[r]]=1;
                vector<char> dec(M,0);
                for(int j=1;j<M;j++) for(int l=j;l<M;l++){
                    int s=w[j]+w[l];
                    if(s<=lim&&inX[s]){ int rr=s%M; if(rr>0&&w[rr]==s) dec[rr]=1; }
                }
                vector<int> P; P.push_back(M);
                for(int r=1;r<M;r++) if(!dec[r]) P.push_back(w[r]);
                int n=0,pq=0; vector<int> pj(q+1,0);
                for(int pp:P){ if(pp<c){ n++; int lvl=(pp+rho)/M; if(lvl>=1&&lvl<=q) pj[lvl]++; } else pq++; }
                if(n<1) return;
                long long genus=0; for(int r=1;r<M;r++) genus+=(w[r]-r)/M;
                long long L=c-genus;
                long long W0r=1LL*n*L-1LL*q*(M-pq);
                long long W0=W0r+rho;
                long long Lp=0; for(int j=1;j<q;j++) Lp+=(long long)(j-1)*pj[j];
                bool conc=(Lp==0);
                auto &s=byqn[{q,n}]; s.cnt++;
                if(!conc){
                    if(W0r<s.minW0r){s.minW0r=W0r;s.wm=M;s.wrho=rho;s.wp.assign(pj.begin()+1,pj.begin()+q);}
                    if(W0r+n*Lp<s.minW0rnLp) s.minW0rnLp=W0r+n*Lp;
                    if(W0<s.minW0) s.minW0=W0;
                }
                CellKey ck=getcell(rho,M,q);
                auto &cs=bycell[{q,n,ck}]; cs.cnt++;
                if(conc){cs.cnt_conc++; cs.minConc=min(cs.minConc,W0r);}
                if(!conc && W0r<cs.minW0r){cs.minW0r=W0r;cs.wm=M;cs.wrho=rho;}
                if(!conc){
                    vector<int> pv(pj.begin()+1,pj.begin()+q);
                    auto &ps=byprof[{q,n,pv}]; ps.cnt++;
                    ps.minW0r=min(ps.minW0r,W0r); ps.minW0rnLp=min(ps.minW0rnLp,W0r+n*Lp);
                    ps.minW0=min(ps.minW0,W0); if(ps.wm==0||W0r<ps.minW0r){ps.wm=M;ps.wrho=rho;}
                }
                return;
            }
            for(int v=1;v<=Qmax;v++){
                k[i]=v; bool ok=true;
                for(int a=1;a<=i/2;a++) if(k[a]+k[i-a]<v){ok=false;break;}
                if(ok) for(int a=1;a<=i;a++) if(a+i>=M && k[a]+k[i]+1<k[a+i-M]){ok=false;break;}
                if(ok) rec(i+1);
            }
            k[i]=0;
        };
        rec(1);
    }
    cout<<"# M<="<<Mmax<<" q="<<Qmin<<".."<<Qmax<<" exact Kunz enumeration, non-concentrated minima\n";
    for(auto &it:byqn){ auto [q,n]=it.first; auto &s=it.second;
        cout<<"QN q="<<q<<" n="<<n<<" cnt="<<s.cnt<<" minW0r="<<s.minW0r<<" minW0rnLp="<<s.minW0rnLp
            <<" minW0="<<s.minW0<<" witness m="<<s.wm<<" rho="<<s.wrho<<" p=";
        for(int x:s.wp) cout<<x<<","; cout<<"\n";
    }
    cout<<"\n# By Farey cell of rho/m\n";
    for(auto &it:bycell){ auto [q,n,ck]=it.first; auto &s=it.second;
        cout<<"CELL q="<<q<<" n="<<n<<" cell="<<cellstr(ck)
            <<" cntNon="<<(s.cnt-s.cnt_conc)<<" minNon="<<(s.minW0r==LLONG_MAX?"-":to_string(s.minW0r))
            <<" cntConc="<<s.cnt_conc<<" minConc="<<(s.minConc==LLONG_MAX?"-":to_string(s.minConc))
            <<" m="<<s.wm<<" rho="<<s.wrho<<"\n";
    }
    cerr<<"profiles="<<byprof.size()<<" cells="<<bycell.size()<<"\n";
    // dump profile minima
    {
        ofstream f(("profiles_min_m" + to_string(Mmax) + ".txt").c_str());
        for(auto &it:byprof){ auto &[q,n,pv]=it.first; auto &ps=it.second;
            f<<"PROF q="<<q<<" n="<<n<<" p=";
            for(int j=0;j<(int)pv.size();j++) f<<pv[j]<<(j+1<(int)pv.size()?",":"");
            f<<" cnt="<<ps.cnt<<" minW0r="<<ps.minW0r<<" minW0rnLp="<<ps.minW0rnLp
             <<" minW0="<<ps.minW0<<" m="<<ps.wm<<" rho="<<ps.wrho<<"\n";
        }
    }
    return 0;
}

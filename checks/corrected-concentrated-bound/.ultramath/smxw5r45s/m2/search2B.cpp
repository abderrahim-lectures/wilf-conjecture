#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int qq=8;
ll comb(ll n,ll k){ if(k<0||k>n) return 0; ll r=1; for(ll i=1;i<=k;i++){ r=r*(n-k+i)/i; } return r; }
ll Bfun(int n,int r){ return comb(n+r-2,r); }
ll Kfun(int n){ return (ll)n*(n-1)*(qq-1)+comb(n+qq-2,qq-1)-(ll)n*n; }

struct Res{ ll G; int m,rho; vector<int> params; vector<ll> bj; };

// levels: vector of levels of B elements (e.g. {1,2} or {2,2})
bool analyze(int m,int rho,const vector<int>& levels,const vector<int>& tvals, Res& out){
    int k=levels.size(); int n=k+1; int c=8*m-rho;
    vector<int> gens; gens.push_back(m);
    for(int i=0;i<k;i++) gens.push_back(levels[i]*m+tvals[i]);
    // basic ranges
    for(int i=0;i<k;i++){
        int t=tvals[i];
        if(levels[i]==1){ if(!(1<=t && t<m-rho)) return false; }
        else { if(!(-rho<=t && t<m-rho)) return false; }
    }
    // distinct gens
    sort(gens.begin(),gens.end());
    if(unique(gens.begin(),gens.end())!=gens.end()) return false;
    int limit=c+m-1;
    // reachability below c using gens; S = <gens> union [c,inf)
    vector<char> reach(c,0); reach[0]=1;
    for(int g: gens){
        for(int x=g;x<c;x++) if(reach[x-g]) reach[x]=1;
    }
    auto inS = [&](int x)->bool { if(x<=0) return x==0; if(x>=c) return true; return x<c && reach[x]; };
    // each gen primitive: check not sum of two positive S elements (both < g < c)
    for(int g: gens){
        if(g==m) continue;
        bool dec=false;
        for(int a=1;a<g;a++) if(inS(a)&&inS(g-a)){dec=true;break;}
        if(dec) return false;
    }
    // conductor = c: c-1 not in S (i.e. not reachable)
    if(c-1>=0 && reach[c-1]) return false;
    // also ensure no gen >=c (not needed)
    // b_j by enumerating multisets of B of size 2..8
    vector<set<int>> levelsets(9);
    // recursive multiset enumeration
    vector<int> Bv(k);
    for(int i=0;i<k;i++) Bv[i]=gens[i+1];
    function<void(int,int,int,int)> rec = [&](int idx,int cnt,int sum,int r){
        if(r>=2 && sum<=limit){
            // check apery: z in S and z-m not in S
            if(inS(sum) && !inS(sum-m)){
                int j=(sum+rho)/m;
                if(j>=1 && j<=8) levelsets[j].insert(sum);
            }
        }
        if(r==8) return;
        for(int i=idx;i<k;i++){
            int ns=sum+Bv[i];
            if(ns>limit) continue;
            rec(i,cnt+1,ns,r+1);
        }
    };
    rec(0,0,0,0);
    vector<ll> bj(9,0);
    for(int j=2;j<=8;j++) bj[j]=levelsets[j].size();
    int Lp=0; for(int i=0;i<k;i++) Lp+=(levels[i]-1);
    ll G=Kfun(n)+rho-(ll)n*Lp;
    for(int j=2;j<=8;j++) G+=((ll)n*(8-j)-8)*bj[j];
    out={G,m,rho,tvals,bj};
    return true;
}

int main(int argc,char**argv){
    string mode = argc>1?argv[1]:"12";
    int Mmax = argc>2?atoi(argv[2]):40;
    vector<int> levels;
    if(mode=="12") levels={1,2};
    else if(mode=="22") levels={2,2};
    else if(mode=="112") levels={1,1,2};
    else { cerr<<"mode?"<<endl; return 1;}
    int k=levels.size();
    ll bestG=LLONG_MAX; Res best; ll validcnt=0;
    for(int m=8;m<=Mmax;m++){
        for(int rho=0;rho<m;rho++){
            int c=8*m-rho;
            // bounds per level
            if(k==2){
                int lo[2],hi[2];
                for(int i=0;i<2;i++){ if(levels[i]==1){lo[i]=1;hi[i]=m-rho-1;} else {lo[i]=-rho;hi[i]=m-rho-1;} }
                for(int t0=lo[0];t0<=hi[0];t0++) for(int t1=lo[1];t1<=hi[1];t1++){
                    if(k==2 && t0>t1 && levels[0]==levels[1]) continue; // avoid duplicates if same level
                    vector<int> tv={t0,t1};
                    Res r;
                    if(analyze(m,rho,levels,tv,r)){ validcnt++; if(r.G<bestG){bestG=r.G; best=r; cout<<"best G="<<bestG<<" m="<<m<<" rho="<<rho<<" tv="<<t0<<","<<t1<<" bj="; for(int j=2;j<=8;j++) cout<<best.bj[j]<<(j<8?",":""); cout<<endl;} }
                }
            } else if(k==3){
                int lo[3],hi[3];
                for(int i=0;i<3;i++){ if(levels[i]==1){lo[i]=1;hi[i]=m-rho-1;} else {lo[i]=-rho;hi[i]=m-rho-1;} }
                for(int t0=lo[0];t0<=hi[0];t0++) for(int t1=lo[1];t1<=hi[1];t1++) for(int t2=lo[2];t2<=hi[2];t2++){
                    vector<int> tv={t0,t1,t2}; // duplicates handled by analyze
                    Res r;
                    if(analyze(m,rho,levels,tv,r)){ validcnt++; if(r.G<bestG){bestG=r.G; best=r; cout<<"best G="<<bestG<<" m="<<m<<" rho="<<rho<<" tv="<<t0<<","<<t1<<","<<t2<<" bj="; for(int j=2;j<=8;j++) cout<<best.bj[j]<<(j<8?",":""); cout<<endl;} }
                }
            }
        }
        cerr<<"m="<<m<<" valid "<<validcnt<<" bestG "<<bestG<<endl;
    }
    cout<<"DONE valid="<<validcnt<<" bestG="<<bestG<<" best m="<<best.m<<" rho="<<best.rho<<endl;
    if(bestG<0) cout<<"COUNTEREXAMPLE G="<<bestG<<" m="<<best.m<<" rho="<<best.rho<<" bj="<<[&](){string s; for(int j=2;j<=8;j++){s+=to_string(best.bj[j]); if(j<8)s+=",";} return s;}()<<endl;
    return 0;
}

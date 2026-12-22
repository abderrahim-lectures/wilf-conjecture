// Independent exact validator + reducer for K=10 auxiliary enumeration stream.
// Reads stdout of enum_abstract 10 1 on stdin, validates every solution
// against the exact K=10 constraints, and computes forced-both / bound A /
// sharp D3 reductions. Exact integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static ll C(int n,int r){
    if(n<r||r<0||n<0) return 0;
    ll s=1; for(int i=0;i<r;i++){ if(s>LLONG_MAX/(n-i)) return LLONG_MAX; s=s*(n-i)/(i+1);} return s;
}
static ll macc(ll h,int d){
    if(h<=0) return 0;
    // Macaulay expansion
    ll rem=h; int kd=0;
    while(C(kd+1,d)<=rem) kd++;
    vector<pair<int,int>> parts; int dd=d;
    while(rem>0 && dd>=1){
        while(kd>=dd && C(kd,dd)>rem) kd--;
        if(kd<dd) break;
        rem-=C(kd,dd); parts.push_back({kd,dd}); kd--; dd--;
    }
    ll s=0;
    for(auto &p:parts) s+=C(p.first+1,p.second+1);
    return s;
}

static ll comb_tmp(int n,int r){ return C(n,r); }
struct SigData {
    map<tuple<int,int,int>, vector<array<int,3>>> bysig; // (g,V,W) distinct? dedup later
};
int main(){
    const int K=10;
    const ll MAXA=C(K+1,2); // 55
    const ll R=3LL*(K+1)*K + C(K+1,3); // 495
    const ll DMAX=C(K+1,3)-1; // 164
    if(MAXA!=55||R!=495||DMAX!=164){ fprintf(stderr,"const fail\n"); return 1; }
    // macc tables
    const int HM=3000;
    vector<ll> ma2(HM+1), ma3(HM+1);
    for(int h=0;h<=HM;h++){ ma2[h]=macc(h,2); ma3[h]=macc(h,3); }
    map<tuple<int,int,int>, set<array<int,3>>> by;
    map<tuple<int,int,int>, array<ll,7>> stats; // cnt,minW,maxW,minV,maxA2U,allA2Umax,def
    ll nsol=0; string line; string summary;
    while(getline(cin,line)){
        if(line.rfind("SOL ",0)!=0){ if(line.rfind("K=",0)==0) summary=line; continue; }
        istringstream iss(line);
        string tag; int K0,a,a3,a4,de,U,V,W,o,r,q0,z,q,S2,S3;
        if(!(iss>>tag>>K0>>a>>a3>>a4>>de>>U>>V>>W>>o>>r>>q0>>z>>q>>S2>>S3)){ fprintf(stderr,"parse fail\n"); return 1; }
        if(K0!=K) { fprintf(stderr,"K mismatch\n"); return 1; }
        if(!(0<=a && a+U<=MAXA)) return 2;
        if(!(0<=U&&0<=V&&0<=W)) return 3;
        if(!(0<=o && o<=min(U,V) && r==V-o)) return 4;
        if(!(a+U<=HM && V+W<=HM && r<=HM && a<=HM)) return 5;
        if(!(V+W<=ma2[a+U])) return 6;
        if(!(r<=ma2[a])) return 7;
        if(!(z<=ma3[V+W])) return 8;
        if(!(q0<=z && q==z-q0 && q<=W)) return 9;
        if(!(q0<=ma3[r])) return 10;
        if(!(a3==U+r && a4==W+q0)) return 11;
        if(!(S2==R+(K-3)*(a+U)-4*(V+W) && S2>=0)) return 12;
        if(!(S3==(K+1)*(a+r)-4*q0 && S3>=0)) return 13;
        if(!(de==S2+S3+4*o)) return 14;
        if(!(de==R+(2*K-2)*a+(K-3)*a3-4*a4)) return 15;
        if(!(0<=de&&de<=DMAX)) return 16;
        auto sig=make_tuple(a,a3,a4);
        by[sig].insert({a+U,V,W});
        auto it=stats.find(sig);
        if(it==stats.end()){
            stats[sig]={1,W,W,V,a+U,(a+U==MAXA?1:0),de};
        } else {
            auto &s=it->second;
            s[0]++; s[1]=min<ll>(s[1],W); s[2]=max<ll>(s[2],W); s[3]=min<ll>(s[3],V);
            s[4]=max<ll>(s[4],a+U); if(a+U!=MAXA) s[5]=0;
        }
        nsol++;
    }
    fprintf(stderr,"SUMMARY_LINE %s\n",summary.c_str());
    printf("VALIDATED nsol=%lld signatures=%zu\n",nsol,by.size());
    if(nsol!=13144005 || by.size()!=2043){ fprintf(stderr,"count mismatch\n"); return 20; }
    // load D3 tables (m<=6,L<=60)
    map<pair<int,int>,int> D3;
    for(int m=1;m<=5;m++){
        char fn[256]; snprintf(fn,sizeof(fn),"data/d3/d3_m%d_60.txt",m);
        ifstream f(fn); int mm,L,v;
        while(f>>mm>>L>>v) D3[{mm,L}]=v;
    }
    {
        ifstream f("data/d3/d3_m6.txt"); int mm,L,v; while(f>>mm>>L>>v) D3[{mm,L}]=v;
        ifstream f2("data/d3/d3_m6_27_60.txt"); string s; while(getline(f2,s)){
            if(s.empty()) continue; // format L=27 D3_6=27
            if(s[0]=='L'){
                int L=atoi(s.c_str()+2); size_t p=s.find('='); int v=atoi(s.c_str()+p+1);
                D3[{6,L}]=v;
            }
        }
    }
    auto d3ub=[&](int m,int L)->int{
        if(L<=0||m<=0) return 0;
        if(m>L) m=L;
        if(m<=6){
            auto it=D3.find({m,L});
            if(it!=D3.end()) return it->second;
            if(m<=4){ int def[5]={0,1,4,10,20}; return def[m]; }
        }
        ll c=comb_tmp(m+2,3);
        return (int)min<ll>(c,L);
    };
    // forced-both partition
    vector<tuple<int,int,int>> forced, nonforced;
    for(auto &kv:by){
        bool f=true;
        for(auto &t:kv.second){ if(t[0]!=MAXA || t[1]<1){ f=false; break; } }
        if(f) forced.push_back(kv.first); else nonforced.push_back(kv.first);
    }
    sort(forced.begin(),forced.end()); sort(nonforced.begin(),nonforced.end());
    printf("FORCED %zu NONFORCED %zu\n",forced.size(),nonforced.size());
    // bound A kills
    vector<tuple<int,int,int>> killA, survA;
    for(auto sig:forced){
        int a=get<0>(sig),a3=get<1>(sig),a4=get<2>(sig);
        int de=(int)(R+(2*K-2)*a+(K-3)*a3-4*a4);
        int rmax=(int)DMAX-de;
        int minW=0; bool first=true;
        for(auto &t:by[sig]){ int g=t[0],V=t[1],W=t[2]; if(g==MAXA){ if(first||W<minW){minW=W;first=false;} } }
        int nA=K+2-a; ll cA=(nA>=3)?C(nA,3):0;
        ll bA=C(K+2,3)-cA+max(0,rmax-1);
        if(minW>bA) killA.push_back(sig); else survA.push_back(sig);
    }
    printf("BOUNDA kills=%zu leaves=%zu\n",killA.size(),survA.size());
    // sharp D3 filter
    vector<tuple<int,int,int>> survD3; long long cases_p0=0; int pmax1=0;
    map<tuple<int,int,int,int,int>, vector<array<int,3>>> allowed;
    vector<array<int,6>> cases; // a2,a3,a4,de,rho,p4
    for(auto sig:survA){
        int a=get<0>(sig),a3=get<1>(sig),a4=get<2>(sig);
        int de=(int)(R+(2*K-2)*a+(K-3)*a3-4*a4);
        int rmax=(int)DMAX-de;
        int Lm4=30+2*a+a3;
        int pm=rmax/Lm4;
        if(pm>=1) pmax1++;
        int mup=max(0,K-a);
        ll Cm=C(mup+2,3);
        bool any=false;
        // p4=0 cases
        int m0=K+1+a+a3+a4;
        for(int rho=0;rho<=rmax;rho++){
            int tau=m0-rho; int T=2*tau+rho; int b0=(2*tau)/3+1; int L=T-3*b0;
            int dd=d3ub(mup,max(0,L));
            vector<array<int,3>> tups;
            for(auto &t:by[sig]){
                int g=t[0],V=t[1],W=t[2];
                if(g!=MAXA || V<1) continue;
                if((ll)V+W <= (ll)C(K+2,3)-Cm+dd){
                    tups.push_back({g-a,V,W});
                }
            }
            if(!tups.empty()){
                any=true; cases_p0++;
                allowed[make_tuple(a,a3,a4,rho,0)]=tups;
                cases.push_back({a,a3,a4,de,rho,0});
            }
        }
        // p4>=1 cases (only if pm>=1) using same D3 bound
        for(int p4=1;p4<=pm;p4++){
            int m0b=K+1+a+a3+a4+p4;
            int rhimax=rmax-p4*Lm4;
            for(int rho=0;rho<=rhimax;rho++){
                int tau=m0b-rho; int T=2*tau+rho; int b0=(2*tau)/3+1; int L=T-3*b0;
                int dd=d3ub(mup,max(0,L));
                vector<array<int,3>> tups;
                for(auto &t:by[sig]){
                    int g=t[0],V=t[1],W=t[2];
                    if(g!=MAXA || V<1) continue;
                    if((ll)V+W <= (ll)C(K+2,3)-Cm+dd) tups.push_back({g-a,V,W});
                }
                if(!tups.empty()){
                    any=true;
                    allowed[make_tuple(a,a3,a4,rho,p4)]=tups;
                    cases.push_back({a,a3,a4,de,rho,p4});
                }
            }
        }
        if(any) survD3.push_back(sig);
    }
    printf("D3 kills=%zu leaves_sigs=%zu cases_p4zero=%lld total_cases=%zu pmax1_sigs=%d\n",
           survA.size()-survD3.size(),survD3.size(),cases_p0,cases.size(),pmax1);
    // write outputs
    {
        ofstream f("data/k10_signatures_all.txt");
        for(auto &kv:stats){
            auto [a,a3,a4]=kv.first; auto &s=kv.second;
            f<<a<<" "<<a3<<" "<<a4<<" def="<<s[6]<<" cnt="<<s[0]<<" minW="<<s[1]<<" maxW="<<s[2]<<" minV="<<s[3]<<" maxA2U="<<s[4]<<" allA2Umax="<<s[5]<<"\n";
        }
        ofstream f2("data/k10_forced.txt");
        for(auto sig:forced) f2<<get<0>(sig)<<" "<<get<1>(sig)<<" "<<get<2>(sig)<<"\n";
        ofstream f3("data/k10_survD3.txt");
        for(auto sig:survD3) f3<<get<0>(sig)<<" "<<get<1>(sig)<<" "<<get<2>(sig)<<"\n";
        ofstream f4("data/k10_cases_full.txt");
        for(auto &c:cases){
            auto key=make_tuple(c[0],c[1],c[2],c[4],c[5]);
            f4<<"forced "<<c[0]<<" "<<c[1]<<" "<<c[2]<<" "<<c[3]<<" "<<c[4]<<" "<<c[5]<<" "<<allowed[key].size()<<"\n";
        }
        ofstream f5("data/k10_allowed_full.txt");
        for(auto &kv:allowed){
            auto [a,a3,a4,rho,p4]=kv.first;
            for(auto &t:kv.second) f5<<a<<" "<<a3<<" "<<a4<<" "<<rho<<" "<<p4<<" forced "<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
        }
    }
    return 0;
}

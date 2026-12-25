// Independent exact validator + reducer for K auxiliary enumeration stream.
// Generalizes accepted analyze_k10.cpp to arbitrary K (verified byte-identically
// at K=10 and against published counts at K=9). Reads stdout of
// enum_abstract_stream K 1 (or original enum_abstract) on stdin.
// Exact integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static ll C(int n,int r){
    if(n<r||r<0||n<0) return 0;
    ll s=1; for(int i=0;i<r;i++){ if(s>LLONG_MAX/(n-i)) return LLONG_MAX; s=s*(n-i)/(i+1);} return s;
}
static ll macc(ll h,int d){
    if(h<=0) return 0;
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
static inline uint64_t pack3(int a,int b,int c){
    return (uint64_t(a)<<42)|(uint64_t(b)<<21)|uint64_t(c);
}
static inline int unpack_a(uint64_t k){ return int(k>>42); }
static inline int unpack_b(uint64_t k){ return int((k>>21)&((1u<<21)-1)); }
static inline int unpack_c(uint64_t k){ return int(k&((1u<<21)-1)); }

struct SigData {
    bool forced=true;
    vector<uint64_t> tups; // packed (g,V,W), only retained while forced
    vector<uint64_t> alltups; // packed (g,V,W), retained if --all
    uint64_t lastTup=~0ULL;
    uint64_t lastAll=~0ULL;
    ll cnt=0, minW=LLONG_MAX, maxW=-1, minV=LLONG_MAX, maxA2U=-1;
    bool allA2Umax=true;
    ll def=-1;
};

struct FastReader {
    static const size_t BUF=(1u<<20);
    vector<char> buf; size_t pos=0,len=0;
    FastReader():buf(BUF){}
    int getc(){
        if(pos>=len){ len=fread(buf.data(),1,BUF,stdin); pos=0; if(len==0) return EOF; }
        return (unsigned char)buf[pos++];
    }
};
static inline bool parse_uint(const char* &p, const char* e, int &out){
    while(p<e && (*p==' '||*p=='\t')) p++;
    if(p>=e || *p<'0'||*p>'9') return false;
    long long v=0;
    while(p<e && *p>='0'&&*p<='9'){ v=v*10+(*p-'0'); p++; if(v>2000000000LL) return false; }
    out=(int)v; return true;
}

int main(int argc, char** argv){
    int K = argc>1 ? atoi(argv[1]) : 10;
    string outprefix = argc>2 ? argv[2] : "data";
    bool keepAll = (argc>3 && string(argv[3])=="--all");
    const int k=K+1;
    const ll MAXA=C(k,2);
    const ll R=3LL*k*(k-1) + C(k,3);
    const ll DMAX=C(k,3)-1;
    const ll Ckp2=C(K+2,3);
    const int HM=3200;
    vector<ll> ma2(HM+1), ma3(HM+1);
    for(int h=0;h<=HM;h++){ ma2[h]=macc(h,2); ma3[h]=macc(h,3); }
    unordered_map<uint64_t, SigData> by;
    by.reserve(200000);
    ll nsol=0; bool got_summary=false; ll summ_nsol=-1, summ_sigs=-1;
    uint64_t lastKey=~0ULL; SigData* lastSd=nullptr;
    string line; line.reserve(128);
    FastReader fr;
    while(true){
        line.clear();
        int c; bool got=false;
        while((c=fr.getc())!=EOF){ got=true; if(c=='\n') break; line.push_back((char)c); }
        if(!got) break;
        if(line.empty()){ if(c=='\n') continue; else break; }
        if(line.rfind("SOL ",0)==0){
            const char* p=line.data()+4; const char* e=line.data()+line.size();
            int K0,a,a3,a4,de,U,V,W,o,r,q0,z,q,S2,S3;
            if(!(parse_uint(p,e,K0)&&parse_uint(p,e,a)&&parse_uint(p,e,a3)&&parse_uint(p,e,a4)&&
                 parse_uint(p,e,de)&&parse_uint(p,e,U)&&parse_uint(p,e,V)&&parse_uint(p,e,W)&&
                 parse_uint(p,e,o)&&parse_uint(p,e,r)&&parse_uint(p,e,q0)&&parse_uint(p,e,z)&&
                 parse_uint(p,e,q)&&parse_uint(p,e,S2)&&parse_uint(p,e,S3))){ fprintf(stderr,"parse fail\n"); return 1; }
            if(K0!=K){ fprintf(stderr,"K mismatch\n"); return 1; }
            if(!(0<=a && (ll)a+U<=MAXA)){ fprintf(stderr,"fail1\n"); return 2; }
            if(!(0<=U&&0<=V&&0<=W)){ fprintf(stderr,"fail2\n"); return 3; }
            if(!(0<=o && o<=min(U,V) && r==V-o)){ fprintf(stderr,"fail3\n"); return 4; }
            if(!(a+U<=HM && V+W<=HM && r<=HM && a<=HM)){ fprintf(stderr,"fail4\n"); return 5; }
            if(!((ll)V+W<=ma2[a+U])){ fprintf(stderr,"fail5\n"); return 6; }
            if(!((ll)r<=ma2[a])){ fprintf(stderr,"fail6\n"); return 7; }
            if(!((ll)z<=ma3[V+W])){ fprintf(stderr,"fail7\n"); return 8; }
            if(!(q0<=z && q==z-q0 && q<=W)){ fprintf(stderr,"fail8\n"); return 9; }
            if(!((ll)q0<=ma3[r])){ fprintf(stderr,"fail9\n"); return 10; }
            if(!(a3==U+r && a4==W+q0)){ fprintf(stderr,"fail10\n"); return 11; }
            if(!(S2==R+(ll)(K-3)*(a+U)-4LL*(V+W) && S2>=0)){ fprintf(stderr,"fail11\n"); return 12; }
            if(!(S3==(ll)k*(a+r)-4LL*q0 && S3>=0)){ fprintf(stderr,"fail12\n"); return 13; }
            if(!(de==S2+S3+4*o)){ fprintf(stderr,"fail13\n"); return 14; }
            ll def2=R+(ll)(2*K-2)*a+(ll)(K-3)*a3-4LL*a4;
            if(!(de==def2)){ fprintf(stderr,"fail14\n"); return 15; }
            if(!(0<=de&&de<=DMAX)){ fprintf(stderr,"fail15\n"); return 16; }
            uint64_t key=pack3(a,a3,a4);
            SigData* sd;
            if(key==lastKey) sd=lastSd;
            else {
                auto it=by.find(key);
                if(it==by.end()){
                    SigData nd; nd.cnt=0; nd.minW=LLONG_MAX; nd.maxW=-1; nd.minV=LLONG_MAX;
                    nd.maxA2U=-1; nd.allA2Umax=true; nd.forced=true; nd.def=de;
                    if(!((ll)a+U==MAXA && V>=1)) nd.forced=false;
                    auto res=by.emplace(key,std::move(nd));
                    sd=&res.first->second;
                } else sd=&it->second;
                lastKey=key; lastSd=sd;
            }
            sd->cnt++;
            if(W<sd->minW) sd->minW=W;
            if(W>sd->maxW) sd->maxW=W;
            if(V<sd->minV) sd->minV=V;
            if(a+U>sd->maxA2U) sd->maxA2U=a+U;
            if((ll)a+U!=MAXA) sd->allA2Umax=false;
            if(keepAll){
                uint64_t tp=pack3(a+U,V,W);
                if(tp!=sd->lastAll){ sd->alltups.push_back(tp); sd->lastAll=tp; }
            }
            if(sd->forced){
                if((ll)a+U==MAXA && V>=1){
                    uint64_t tp=pack3(a+U,V,W);
                    if(tp!=sd->lastTup){ sd->tups.push_back(tp); sd->lastTup=tp; }
                } else { sd->forced=false; vector<uint64_t>().swap(sd->tups); sd->lastTup=~0ULL; }
            }
            nsol++;
        } else if(line.rfind("K=",0)==0){
            got_summary=true;
            size_t p=line.find("auxsols="); if(p!=string::npos) summ_nsol=atoll(line.c_str()+p+8);
            p=line.find("signatures="); if(p!=string::npos) summ_sigs=atoll(line.c_str()+p+11);
        }
    }
    if(got_summary){
        fprintf(stderr,"SUMMARY_LINE K=%d auxsols=%lld signatures=%lld\n",K,summ_nsol,summ_sigs);
        if(summ_nsol!=nsol){ fprintf(stderr,"summary nsol mismatch %lld vs %lld\n",summ_nsol,nsol); return 21; }
        if(summ_sigs!=(ll)by.size()){ fprintf(stderr,"summary sig mismatch %lld vs %zu\n",summ_sigs,by.size()); return 22; }
    } else { fprintf(stderr,"missing summary line\n"); return 23; }
    printf("VALIDATED nsol=%lld signatures=%zu\n",nsol,by.size());
    // load D3 tables (m<=6,L<=60) relative to outprefix
    map<pair<int,int>,int> D3;
    for(int m=1;m<=6;m++){
        char fn[512];
        if(m<=5) snprintf(fn,sizeof(fn),"%s/d3/d3_m%d_60.txt",outprefix.c_str(),m);
        else snprintf(fn,sizeof(fn),"%s/d3/d3_m6.txt",outprefix.c_str());
        ifstream f(fn); if(!f){ fprintf(stderr,"cannot open %s\n",fn); return 24; }
        int mm,L,v; while(f>>mm>>L>>v) D3[{mm,L}]=v;
    }
    {
        char fn[512]; snprintf(fn,sizeof(fn),"%s/d3/d3_m6_27_60.txt",outprefix.c_str());
        ifstream f2(fn); if(!f2){ fprintf(stderr,"cannot open %s\n",fn); return 24; }
        string s; while(getline(f2,s)){
            if(s.empty()) continue;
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
            if(m<=4){ int defv[5]={0,1,4,10,20}; return defv[m]; }
        }
        ll c=C(m+2,3);
        return (int)min<ll>(c,L);
    };
    // forced/nonforced lists sorted lexicographically (packed numeric)
    vector<uint64_t> forced, nonforced;
    forced.reserve(by.size()); nonforced.reserve(by.size());
    for(auto &kv:by){ if(kv.second.forced) forced.push_back(kv.first); else nonforced.push_back(kv.first); }
    sort(forced.begin(),forced.end()); sort(nonforced.begin(),nonforced.end());
    printf("FORCED %zu NONFORCED %zu\n",forced.size(),nonforced.size());
    auto &byref=by;
    // bound A kills
    vector<uint64_t> killA, survA;
    for(uint64_t key:forced){
        int a=unpack_a(key),a3=unpack_b(key),a4=unpack_c(key);
        ll de=R+(ll)(2*K-2)*a+(ll)(K-3)*a3-4LL*a4;
        ll rmax=DMAX-de;
        auto &sd=byref[key];
        sort(sd.tups.begin(),sd.tups.end());
        sd.tups.erase(unique(sd.tups.begin(),sd.tups.end()),sd.tups.end());
        ll minW=LLONG_MAX;
        for(uint64_t tp:sd.tups){ int W=unpack_c(tp); if(W<minW) minW=W; }
        int nA=K+2-a; ll cA=(nA>=3)?C(nA,3):0;
        ll bA=Ckp2-cA+max(0LL,rmax-1);
        if(minW>bA) killA.push_back(key); else survA.push_back(key);
    }
    printf("BOUNDA kills=%zu leaves=%zu\n",killA.size(),survA.size());
    // sharp D3 filter
    vector<uint64_t> survD3; long long cases_p0=0; int pmax1=0;
    map<tuple<int,int,int,int,int>, vector<array<int,3>>> allowed;
    vector<array<int,6>> cases;
    for(uint64_t key:survA){
        int a=unpack_a(key),a3=unpack_b(key),a4=unpack_c(key);
        ll de=R+(ll)(2*K-2)*a+(ll)(K-3)*a3-4LL*a4;
        ll rmax=DMAX-de;
        ll Lm4=3LL*K+2LL*a+a3;
        ll pm=rmax/Lm4;
        if(pm>=1) pmax1++;
        int mup=max(0,K-a);
        ll Cm=C(mup+2,3);
        bool any=false;
        int m0=K+1+a+a3+a4;
        auto &tupsAll=byref[key].tups; // sorted packed (g=MAXA,V,W) for forced
        auto collect=[&](int m0cur,ll rhimax,int p4){
            for(ll rho=0;rho<=rhimax;rho++){
                int tau=m0cur-(int)rho; int T=2*tau+(int)rho; int b0=(2*tau)/3+1; int L=T-3*b0;
                int dd=d3ub(mup,max(0,L));
                vector<array<int,3>> tups;
                for(uint64_t tp:tupsAll){
                    int g=unpack_a(tp),V=unpack_b(tp),W=unpack_c(tp);
                    (void)g;
                    if(V<1) continue;
                    if((ll)V+W <= Ckp2-Cm+dd) tups.push_back({g-a,V,W});
                }
                if(!tups.empty()){
                    any=true;
                    if(p4==0) cases_p0++;
                    allowed[make_tuple(a,a3,a4,(int)rho,p4)]=tups;
                    cases.push_back({a,a3,a4,(int)de,(int)rho,p4});
                }
            }
        };
        collect(m0,rmax,0);
        for(int p4=1;p4<=pm;p4++){
            ll rhimax=rmax-(ll)p4*Lm4;
            if(rhimax<0) continue;
            collect(m0+p4,rhimax,p4);
        }
        if(any) survD3.push_back(key);
    }
    printf("D3 kills=%zu leaves_sigs=%zu cases_p4zero=%lld total_cases=%zu pmax1_sigs=%d\n",
           survA.size()-survD3.size(),survD3.size(),cases_p0,cases.size(),pmax1);
    // write all distinct tuples if requested
    if(keepAll){
        string fn=outprefix+"/k"+to_string(K)+"_all_tuples.txt";
        ofstream fa(fn);
        vector<uint64_t> keys; keys.reserve(by.size());
        for(auto &kv:by){ keys.push_back(kv.first); sort(kv.second.alltups.begin(),kv.second.alltups.end()); kv.second.alltups.erase(unique(kv.second.alltups.begin(),kv.second.alltups.end()),kv.second.alltups.end()); }
        sort(keys.begin(),keys.end());
        for(uint64_t key:keys){
            int a=unpack_a(key),a3=unpack_b(key),a4=unpack_c(key);
            for(uint64_t tp:by[key].alltups){
                int g=unpack_a(tp),V=unpack_b(tp),W=unpack_c(tp);
                fa<<a<<" "<<a3<<" "<<a4<<" "<<g<<" "<<V<<" "<<W<<"\n";
            }
        }
    }
    // write outputs
    string pre=outprefix+"/k"+to_string(K);
    {
        vector<uint64_t> allKeys; allKeys.reserve(by.size());
        for(auto &kv:by) allKeys.push_back(kv.first);
        sort(allKeys.begin(),allKeys.end());
        ofstream f(pre+"_signatures_all.txt");
        for(uint64_t key:allKeys){
            auto &sd=byref[key];
            int a=unpack_a(key),a3=unpack_b(key),a4=unpack_c(key);
            f<<a<<" "<<a3<<" "<<a4<<" def="<<sd.def<<" cnt="<<sd.cnt
             <<" minW="<<sd.minW<<" maxW="<<sd.maxW<<" minV="<<sd.minV
             <<" maxA2U="<<sd.maxA2U<<" allA2Umax="<<(int)sd.allA2Umax<<"\n";
        }
        ofstream f2(pre+"_forced.txt");
        for(uint64_t key:forced) f2<<unpack_a(key)<<" "<<unpack_b(key)<<" "<<unpack_c(key)<<"\n";
        ofstream f3(pre+"_survD3.txt");
        for(uint64_t key:survD3) f3<<unpack_a(key)<<" "<<unpack_b(key)<<" "<<unpack_c(key)<<"\n";
        ofstream f4(pre+"_cases_full.txt");
        for(auto &c:cases){
            auto key=make_tuple(c[0],c[1],c[2],c[4],c[5]);
            f4<<"forced "<<c[0]<<" "<<c[1]<<" "<<c[2]<<" "<<c[3]<<" "<<c[4]<<" "<<c[5]<<" "<<allowed[key].size()<<"\n";
        }
        ofstream f5(pre+"_allowed_full.txt");
        for(auto &kv:allowed){
            auto [a,a3,a4,rho,p4]=kv.first;
            for(auto &t:kv.second) f5<<a<<" "<<a3<<" "<<a4<<" "<<rho<<" "<<p4<<" forced "<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
        }
    }
    return 0;
}

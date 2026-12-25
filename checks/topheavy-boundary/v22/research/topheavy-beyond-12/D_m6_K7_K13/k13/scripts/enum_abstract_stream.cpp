// Streaming exact abstract near-miss enumeration for concentrated depth-4, general K.
// Derived from accepted research/topheavy-beyond-6/d5/scripts/enum_abstract_inherited.cpp
// (SHA-256 97ea93e2a52825b9fe1e675b2f1cedf79a27ae1c495633c64273590a8b0d5c01),
// same loop order/bounds/constraints. Streams identical SOL lines (verified against
// accepted sols_k9.txt byte-for-byte) and accumulates per-signature summaries only.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static ll C(int n, int r){ if(n<r || r<0 || n<0) return 0; ll s=1; for(int i=0;i<r;i++) s=s*(n-i)/(i+1); return s; }
static vector<pair<int,int>> mac_repr(ll h, int d){
    vector<pair<int,int>> parts;
    if(h<=0) return parts;
    ll rem=h; int kd=0;
    while(C(kd+1,d)<=rem) kd++;
    while(rem>0 && d>=1){
        while(kd>=d && C(kd,d)>rem) kd--;
        if(kd<d) break;
        rem-=C(kd,d);
        parts.push_back({kd,d});
        kd--; d--;
    }
    return parts;
}
static ll macc(ll h, int d){
    if(h<=0) return 0;
    ll s=0; for(auto &p: mac_repr(h,d)) s+=C(p.first+1,p.second+1);
    return s;
}
static ll ceildiv(ll x, ll y){
    if(x>=0) return (x+y-1)/y;
    return -((-x)/y);
}
static inline char* put_int(char* p, long long x){
    if(x==0){ *p++='0'; return p; }
    char tmp[24]; int n=0;
    while(x>0){ tmp[n++]=char('0'+x%10); x/=10; }
    while(n>0) *p++=tmp[--n];
    return p;
}
struct Stats {
    ll cnt=0, minW=LLONG_MAX, maxW=-1, minV=LLONG_MAX, maxA2U=-1;
    bool allA2Umax=true;
};
static inline uint64_t pack3(int a,int b,int c){
    return (uint64_t(a)<<42) | (uint64_t(b)<<21) | uint64_t(c);
}
static const size_t BUF = (1u<<20);
int main(int argc, char** argv){
    int K = argc>1 ? atoi(argv[1]) : 7;
    int a_lo = -1, a_hi = -1;
    if(argc==4){ a_lo=atoi(argv[2]); a_hi=atoi(argv[3]); }
    else if(argc>=3 && string(argv[2])!="0" && string(argv[2])!="1"){ a_lo=atoi(argv[2]); }
    int k=K+1;
    ll R = 3LL*k*(k-1) + C(k,3);
    ll Dmax = C(k,3)-1;
    ll max_a = C(K+1,2);
    if(a_lo<0) a_lo=0;
    if(a_hi<0 || a_hi>max_a) a_hi=(int)max_a;
    int HMAX = 3200;
    while(HMAX < 2*max_a + 100) HMAX*=2;
    vector<ll> ma2(HMAX+1), ma3(HMAX+1);
    for(int h=0;h<=HMAX;h++){ ma2[h]=macc(h,2); ma3[h]=macc(h,3); }
    unordered_map<uint64_t, Stats> bysig;
    bysig.reserve(200000);
    ll nsol=0;
    vector<char> buf(BUF+256);
    char* bp = buf.data(); char* bstart = buf.data();
    auto flush=[&](){
        size_t n = bp - bstart;
        if(n){ size_t off=0; while(off<n){ ssize_t w=fwrite(bstart+off,1,n-off,stdout); if(w<=0){perror("fwrite"); exit(9);} off+=w; } }
        bp=bstart;
    };
    for(int a=a_lo;a<=a_hi;a++){
        ll a2tab = ma2[a];
        for(int U=0; U<=max_a-a; U++){
            int h2=a+U;
            ll mh2=ma2[h2];
            ll vwmax=min(mh2,(R + (ll)(K-3)*h2)/4);
            if(vwmax<0) continue;
            ll vwmin=max(0LL, ceildiv(R+(ll)(K-3)*h2 - Dmax, 4));
            for(int V=0; V<=vwmax; V++){
                int olo=max(0, (int)(V - a2tab));
                int ohi=min(U,V);
                for(int o=olo;o<=ohi;o++){
                    int r=V-o;
                    ll mr3=ma3[r];
                    int Wlo=max(0, (int)(vwmin - V));
                    int Whi=(int)(vwmax - V);
                    for(int W=Wlo; W<=Whi; W++){
                        int vw=V+W;
                        ll S2 = R+(ll)(K-3)*h2 - 4LL*vw;
                        if(S2<0) continue;
                        ll remdef = Dmax - 4LL*o - S2;
                        if(remdef<0) continue;
                        ll mh3=ma3[vw];
                        ll q0max=min({mr3, mh3, ((ll)k*(a+r))/4});
                        ll q0min=max(0LL, ceildiv((ll)k*(a+r) - remdef, 4));
                        for(ll q0=q0min; q0<=q0max; q0++){
                            ll S3=(ll)k*(a+r)-4LL*q0;
                            if(S3<0) continue;
                            ll defect=S2+S3+4LL*o;
                            if(defect>Dmax) continue;
                            int a3=U+r, a4=W+(int)q0;
                            ll zmax=min(mh3, (ll)W+q0);
                            if(zmax<q0) continue;
                            ll nz=zmax-q0+1;
                            nsol += nz;
                            uint64_t key=pack3(a,a3,a4);
                            auto it=bysig.find(key);
                            if(it==bysig.end()){
                                Stats st; st.cnt=nz; st.minW=st.maxW=W; st.minV=V;
                                st.maxA2U=a+U; st.allA2Umax=((ll)a+U==max_a);
                                bysig.emplace(key,st);
                            } else {
                                Stats &st=it->second;
                                st.cnt+=nz;
                                if(W<st.minW) st.minW=W;
                                if(W>st.maxW) st.maxW=W;
                                if(V<st.minV) st.minV=V;
                                if(a+U>st.maxA2U) st.maxA2U=a+U;
                                if((ll)a+U!=max_a) st.allA2Umax=false;
                            }
                            for(ll z=q0; z<=zmax; z++){
                                if(bp-bstart > (long long)(BUF-192)) { flush(); }
                                *bp++='S'; *bp++='O'; *bp++='L'; *bp++=' ';
                                bp=put_int(bp,K); *bp++=' ';
                                bp=put_int(bp,a); *bp++=' ';
                                bp=put_int(bp,a3); *bp++=' ';
                                bp=put_int(bp,a4); *bp++=' ';
                                bp=put_int(bp,(int)defect); *bp++=' ';
                                bp=put_int(bp,U); *bp++=' ';
                                bp=put_int(bp,V); *bp++=' ';
                                bp=put_int(bp,W); *bp++=' ';
                                bp=put_int(bp,o); *bp++=' ';
                                bp=put_int(bp,r); *bp++=' ';
                                bp=put_int(bp,(int)q0); *bp++=' ';
                                bp=put_int(bp,(int)z); *bp++=' ';
                                bp=put_int(bp,(int)(z-q0)); *bp++=' ';
                                bp=put_int(bp,(int)S2); *bp++=' ';
                                bp=put_int(bp,(int)S3); *bp++='\n';
                            }
                        }
                    }
                }
            }
        }
    }
    flush();
    // sorted summaries (match inherited std::map iteration order)
    vector<uint64_t> keys; keys.reserve(bysig.size());
    for(auto &kv: bysig) keys.push_back(kv.first);
    sort(keys.begin(), keys.end());
    char head[320];
    int hlen=snprintf(head,sizeof(head),
        "K=%d k=%d R=%lld Ck=%lld Dmax=%lld max_a=%lld auxsols=%lld signatures=%zu\n",
        K,k,R,C(k,3),Dmax,max_a,nsol,bysig.size());
    fwrite(head,1,hlen,stdout);
    for(uint64_t key: keys){
        int a=(int)(key>>42), a3=(int)((key>>21)&((1u<<21)-1)), a4=(int)(key&((1u<<21)-1));
        auto &st=bysig[key];
        ll de=R+(ll)(2*K-2)*a+(ll)(K-3)*a3-4LL*a4;
        char line[300];
        int len=snprintf(line,sizeof(line),
            "SIG %d %d %d %d def=%lld cnt=%lld minW=%lld maxW=%lld minV=%lld maxA2U=%lld allA2Umax=%d\n",
            K,a,a3,a4,de,st.cnt,st.minW,st.maxW,st.minV,st.maxA2U,(int)st.allA2Umax);
        fwrite(line,1,len,stdout);
    }
    return 0;
}

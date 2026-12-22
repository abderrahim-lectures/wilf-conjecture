// Exact abstract near-miss enumeration for concentrated depth-4, general K.
// Variables follow research/gap-k13/proof.md; see m6 REPORT section 1.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static ll C(int n, int r){ if(n<r || r<0 || n<0) return 0; ll s=1; for(int i=0;i<r;i++) s=s*(n-i)/(i+1); return s; }

// d-th Macaulay representation h = sum C(k_i, i), strictly decreasing k_i, k_i>=i.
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
static ll ceildiv(ll x, ll y){ // y>0
    if(x>=0) return (x+y-1)/y;
    return -((-x)/y);
}

struct Sol { int a,U,V,W,o,r,q0,z,q,a3,a4,defect,S2,S3; };

int main(int argc, char** argv){
    int K = argc>1 ? atoi(argv[1]) : 7;
    int mode = argc>2 ? atoi(argv[2]) : 0; // 0 = summary, 1 = dump all sols
    int k=K+1;
    ll R = 3LL*k*(k-1) + C(k,3);
    ll Dmax = C(k,3)-1;
    ll max_a = C(K+1,2);
    // macc tables for d=2,3 up to some bound
    int HMAX = 2000;
    vector<ll> ma2(HMAX+1), ma3(HMAX+1);
    for(int h=0;h<=HMAX;h++){ ma2[h]=macc(h,2); ma3[h]=macc(h,3); }
    map<tuple<int,int,int,int>, vector<Sol>> bysig;
    ll nsol=0;
    ll cases=0;
    for(int a=0;a<=max_a;a++){
        ll a2tab = ma2[a];
        for(int U=0; U<=max_a-a; U++){
            int h2=a+U;
            ll mh2=ma2[h2];
            ll vwmax=min(mh2,(R + (ll)(K-3)*h2)/4);
            if(vwmax<0) continue;
            // defect = S2+S3+4o, S2 = R+(K-3)h2-4vw, S3>=0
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
                            for(ll z=q0; z<=zmax; z++){
                                Sol s; s.a=a; s.U=U; s.V=V; s.W=W; s.o=o; s.r=r;
                                s.q0=(int)q0; s.z=(int)z; s.q=(int)(z-q0);
                                s.a3=a3; s.a4=a4; s.defect=(int)defect; s.S2=(int)S2; s.S3=(int)S3;
                                bysig[make_tuple(a,a3,a4,(int)defect)].push_back(s);
                                nsol++;
                                if(mode==1) {
                                    printf("SOL %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
                                        K,a,a3,a4,(int)defect,s.U,s.V,s.W,s.o,s.r,(int)q0,(int)z,(int)(z-q0),s.S2,s.S3);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    printf("K=%d k=%d R=%lld Ck=%lld Dmax=%lld max_a=%lld auxsols=%lld signatures=%zu\n",
        K,k,R,C(k,3),Dmax,max_a,nsol,bysig.size());
    // summary per signature
    for(auto &kv: bysig){
        auto [a,a3,a4,def] = kv.first;
        auto &v = kv.second;
        int minW=INT_MAX, maxW=-1, minV=INT_MAX, maxU=-1, min_faU=INT_MAX;
        bool all_aUeq = true;
        for(auto& s: v){
            minW=min(minW,s.W); maxW=max(maxW,s.W);
            minV=min(minV,s.V);
            maxU=max(maxU,s.U+s.a);
            if(s.a+s.U != max_a) all_aUeq=false;
        }
        printf("SIG %d %d %d %d def=%d cnt=%zu minW=%d maxW=%d minV=%d maxA2U=%d allA2Umax=%d\n",
            K,a,a3,a4,def,v.size(),minW,maxW,minV,maxU,(int)all_aUeq);
    }
    return 0;
}

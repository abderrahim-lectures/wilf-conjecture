#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static __int128 comb128(ll n,int r){ if(r<0||n<r||n<0) return 0; if(r==0) return 1; __int128 res=1; for(int i=0;i<r;i++) res=res*(n-i)/(i+1); return res; }
static ll C(ll n,int r){ return (ll)comb128(n,r); }
static vector<ll> MR2,MR3;
static ll mac_raise_safe(ll mm,int rr){ if(mm==0) return 0; ll rem=mm,res=0,prev=1000000LL; for(int i=rr;i>=1&&rem>0;i--){ ll lo=i,hi=prev-1; if(hi<lo) continue; while(lo<hi){ ll mid=(lo+hi+1)/2; if(comb128(mid,i)<=(__int128)rem) lo=mid; else hi=mid-1; } if(comb128(lo,i)<=(__int128)rem){ rem-=(ll)comb128(lo,i); res+=(ll)comb128(lo+1,i+1); prev=lo; } } return res; }
struct Row{ int n,p1,p2,p3,al1,al2,al3,A,P,H,delta,LT,L,m,e,rho,WT,W0T,cap4; };
static ll cmult(int n,int r){ if(r==0) return 1; if(n<=0) return 0; return C(n+r-1,r); }
struct Term{ int c[4]; ll base,cnt; };
static ll ub_delta3_small(int k,int tau,int rho,int S){
    ll T0=(tau+1)/2,Wup=2LL*tau+rho;
    int hmax=0; while(hmax+1<=k && (ll)(hmax+1)*(hmax+2)/2<=S) hmax++;
    if(hmax>3) return -1; // not handled here
    ll best=0;
    for(int hh=0;hh<=hmax;hh++){
        int R=S-hh*(hh+1)/2; int mM=min(R,k-hh),mT=k-hh-mM;
        vector<Term> terms; vector<vector<int>> ms; vector<int> cur;
        for(int rP=0;rP<=3;rP++){
            ms.clear(); cur.clear();
            function<void(int,int)> gen=[&](int r,int start){ if((int)cur.size()==r){ ms.push_back(cur); return;} for(int i=start;i<hh;i++){ cur.push_back(i); gen(r,i); cur.pop_back();} };
            gen(rP,0);
            for(auto&I:ms) for(int rM=0;rM<=3-rP;rM++){
                int rT=3-rP-rM; ll cnt=cmult(mM,rM)*cmult(mT,rT); if(!cnt) continue;
                Term t; for(int j=0;j<4;j++) t.c[j]=0; for(int i:I) t.c[i]++;
                t.c[0]-=rT; t.base=(ll)rM*T0+(ll)rT*tau; t.cnt=cnt; terms.push_back(t);
            }
        }
        auto eval=[&](vector<int> vals)->ll{
            vector<pair<ll,ll>> arr;
            for(auto&t:terms){ ll LB=t.base; for(int i=0;i<hh;i++) LB+=(ll)t.c[i]*vals[i]; if(LB>=Wup) continue; if(LB<tau) LB=tau; arr.push_back({LB,t.cnt}); }
            sort(arr.begin(),arr.end(),[](auto&a,auto&b){return a.first>b.first;});
            ll used=0; for(auto&pr:arr){ ll avail=Wup-pr.first-used; if(avail<=0) continue; used+=min(pr.second,avail); }
            used=min(used,C(k+2,3));
            ll glob=Wup-(hh>0?max((ll)tau,3LL*vals[0]):max((ll)tau,3LL*T0)); if(glob<0) glob=0;
            return min(used,glob);
        };
        ll v=0;
        if(hh==0) v=min(C(k+2,3),max(0LL,Wup-3*T0));
        else if(hh==1){ for(int d1=1;d1<T0;d1++) v=max(v,eval({d1})); }
        else if(hh==2){ for(int d1=1;d1<T0;d1++) v=max(v,eval({d1,d1+1})); }
        else if(hh==3){ for(int d1=1;d1<T0;d1++) v=max(v,eval({d1,d1+1,d1+2})); }
        best=max(best,v);
    }
    return min(best,C(k+2,3));
}
int main(int argc,char**argv){
    MR2.resize(3000); MR3.resize(3000);
    for(int i=0;i<3000;i++){ MR2[i]=mac_raise_safe(i,2); MR3[i]=mac_raise_safe(i,3); }
    const char* fname = argc>1?argv[1]:"../data/survivors_n15_merged_3762rows.txt";
    ifstream in(fname);
    string hdr; getline(in,hdr);
    Row R; vector<Row> rows; while(in>>R.n>>R.p1>>R.p2>>R.p3>>R.al1>>R.al2>>R.al3>>R.A>>R.P>>R.H>>R.delta>>R.LT>>R.L>>R.m>>R.e>>R.rho>>R.WT>>R.W0T>>R.cap4) if(R.p3==0) rows.push_back(R);
    cout<<"p3=0 rows "<<rows.size()<<"\n";
    int idx=-1; long long openrows=0,killedrows=0,nosolrows=0,opensols=0;
    for(auto&R:rows){
        idx++;
        int n=R.n,U=C(n,2),k=R.p1-1,p1=R.p1,p2=R.p2,p3=0;
        int a=R.al2-p2, A=R.A, tau=R.m-R.rho, rho=R.rho;
        if(a>(ll)p1*(p1-1)/2) continue;
        int umax=min((ll)R.al3, (ll)C(k+1,2)+ (ll)k*p2 + (ll)C(p2+1,2));
        bool anysol=false, rowkilled=true; long long minsolmargin=LLONG_MAX; int bestS=-1,bestb2=-1,bestu=-1,bestb4=-1,bestov3=-1,besto=-1;
        for(int u=0;u<=umax && u<=R.al3;u++){
            int r=R.al3-u;
            if(r>MR2[a]) continue;
            if(3LL*r>(ll)(p1+1)*a) continue;
            int b2max=min({(int)((ll)k*p2+C(p2+1,2)), U-(a+u), A});
            if(b2max<0) continue;
            // v max from H1'' : v=r+ov3 <= U2
            ll U2=min((ll)MR2[a+u], (ll)((n+1LL)*(a+u)/3));

            int ov3max=min((ll)u, U2-r);
            if(ov3max<0) continue;
            for(int b2=0;b2<=b2max;b2++){
                int h2=a+u+b2;
                if(h2>U) continue;
                int vmax=r+ov3max;
                ll U1=min({(ll)MR2[h2], (ll)((n+1LL)*h2/3), (ll)MR2[a+u], (ll)((n+1LL)*(a+u)/3)});
                // H1'' v constraints already enforced by ov3max; also H1' upper
                // b4 upper from H2
                ll b4_h2=min((ll)MR3[r], (ll)(p1*(a+r)/4));
                // b4 upper from H1'' vmax
                ll b4_h1pp=min((ll)MR3[vmax], (ll)(n*(a+u+vmax)/4));
                ll b4_up=min({(ll)A-b2, b4_h2, b4_h1pp, (ll)MR3[U1], (ll)(n*(h2+U1)/4)});
                if(b4_up<0) continue;
                // also b3=A-b2-b4; h3 = r+ov3+b3+o = r+A-b2-b4 + x + y with x=ov3 in[0,ov3max], y=o in[0,b2], h3<=U1
                // Need feasibility: choose x<=ov3max,y<=b2 with H0=r+A-b2-b4+x+y <= U1 and zmax>=b4
                // For each b4 from b4_up down to 0, find max feasible...
                for(int b4=(int)b4_up;b4>=0;b4--){
                    int b3=A-b2-b4;
                    // h3 base H0 = r+b3
                    ll H0=(ll)r+b3;
                    if(H0>U1) continue; // even x=y=0 fails, and increasing b4 decreases H0; we're iterating downward so smaller b4 increases H0; could break? H0 increases as b4 decreases, so once H0>U1, smaller b4 also fail -> break
                    // maximize x+y with x<=ov3max,y<=b2, x+y<=U1-H0
                    ll D=U1-H0;
                    int x=(int)min((ll)ov3max,D);
                    int y=(int)min((ll)b2,D-x);
                    int ov3=x,o=y;
                    int v=r+ov3;
                    int h3=H0+ov3+o;
                    ll zmax=min({(ll)A,(ll)MR3[h3],(ll)(n*(h2+h3)/4),(ll)MR3[v],(ll)(n*(a+u+v)/4)});
                    if(b4>zmax){
                        // as b4 decreases, feasibility may improve (h3 increases); continue
                        continue;
                    }
                    // feasible tuple found at this b4; this is max feasible b4 since we scan downward
                    anysol=true;
                    int S=U-u-b2;
                    ll ub3;
                    if(S<=9) ub3=ub_delta3_small(k,tau,rho,S);
                    else ub3=-2; // unhandled
                    int hmax=0; while(hmax+1<=k && (ll)(hmax+1)*(hmax+2)/2<=S) hmax++;
                    ll q1=(ll)p2*min((ll)C(k+1,2),(ll)S+rho);
                    ll q2=(ll)C(p2+1,2)*min((ll)hmax,(ll)max(0,rho-1));
                    if(ub3<0){ cout<<"UNHANDLED S="<<S<<" idx="<<idx<<"\n"; ub3=C(k+2,3); }
                    ll bnd=ub3+q1+q2+b2+b4;
                    ll margin=(ll)A-bnd;
                    minsolmargin=min(minsolmargin,margin);
                    if(margin<=0){ rowkilled=false; opensols++; bestS=S;bestb2=b2;bestu=u;bestb4=b4;bestov3=ov3;besto=o; }
                    break; // only need max feasible b4 for this (u,b2)
                }
            }
        }
        if(!anysol){ nosolrows++; killedrows++; }
        else if(rowkilled) killedrows++;
        else { openrows++; cout<<"OPEN idx="<<idx<<" p="<<p1<<","<<p2<<" al2="<<R.al2<<" al3="<<R.al3<<" A="<<A<<" m="<<R.m<<" rho="<<rho<<" u="<<bestu<<" b2="<<bestb2<<" b4="<<bestb4<<" ov3="<<bestov3<<" o="<<besto<<" S="<<bestS<<" margin="<<minsolmargin<<"\n"; }
    }
    cout<<"p3=0 corrected: total="<<rows.size()<<" killed="<<killedrows<<" openrows="<<openrows<<" nosolrows="<<nosolrows<<" opensols="<<opensols<<"\n";
}

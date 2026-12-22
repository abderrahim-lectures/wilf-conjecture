#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
struct Sol { ll w; int m,a,b,c,q,rho,n; vector<int> prof; };
int QMAX;
int main(int argc,char**argv){
    int Mmax = argc>1? atoi(argv[1]):40;
    QMAX = argc>2? atoi(argv[2]):10;
    vector<Sol> sols;
    ll best[64][64]; // best w for (q,n)
    int ba[64][64][5];
    for(int q=0;q<64;q++)for(int n=0;n<64;n++){best[q][n]=LLONG_MAX;ba[q][n][0]=-1;}
    for(int m=2;m<=Mmax;m++){
        // precompute powers? 
        for(int a=m+1; a<=QMAX*m; a++){
            if(a%m==0) continue;
            for(int b=a+1; b<=QMAX*m; b++){
                if(b%m==0) continue;
                // check a not in <m,b>, b not in <m,a>: quick
                bool ok=true;
                // a in <m,b>: exists t>=1 with t*b<=a and (a-t*b)%m==0
                for(int t=1;t*b<=a && ok;t++) if((a-t*b)%m==0) ok=false;
                if(!ok) continue;
                for(int t=1;t*a<=b && ok;t++) if((b-t*a)%m==0) ok=false;
                if(!ok) continue;
                // Dijkstra Apéry of <m,a,b>
                vector<ll> dist(m, LLONG_MAX);
                priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<>> pq;
                dist[0]=0; pq.push({0,0});
                while(!pq.empty()){
                    auto [d,r]=pq.top(); pq.pop();
                    if(d!=dist[r]) continue;
                    int r1=(r+a)%m; ll d1=d+a;
                    if(d1<dist[r1]){dist[r1]=d1; pq.push({d1,r1});}
                    int r2=(r+b)%m; ll d2=d+b;
                    if(d2<dist[r2]){dist[r2]=d2; pq.push({d2,r2});}
                }
                ll c0=*max_element(dist.begin(),dist.end())-m+1;
                // candidates c = gaps+1 in ((QMAX-1)*m, QMAX*m]? we want q=QMAX and also maybe all q up to QMAX
                // Actually loop q from 4..QMAX and gaps c in ((q-1)m, qm]
                // collect Apéry sorted? check c-1 not representable: c-1 < c0 and c-1 not in S0. S0 membership: residue r=(c-1)%m, dist[r]!=(c-1).
                // For each q, c range ((q-1)m, qm], c>max(a,b)
                for(int q=4;q<=QMAX;q++){
                    int lo=max((q-1)*m+1, b+1);
                    int hi=q*m;
                    if(lo>hi) continue;
                    for(int c=lo;c<=hi;c++){
                        // check c-1 not in <m,a,b>
                        int x=c-1; int r=x%m;
                        if(dist[r]==x) continue;
                        int rho=q*m-c;
                        // build Apéry of S = <m,a,b> union [c,inf): X_r = min(dist[r], smallest >=c with residue r)
                        // smallest >=c congruent r mod m: c + ((r - c)%m+m)%m
                        ll W0r=0;
                        int alpha[64]={0};
                        int dq=0;
                        for(int rr=0;rr<m;rr++){
                            ll x0=dist[rr];
                            ll x1=c + (((rr - c)%m)+m)%m;
                            ll x=min(x0,x1);
                            int lvl=(int)((x+rho)/m);
                            if(lvl<0) lvl=0;
                            if(rr==0) x=0; // wait 0 residue dist0=0
                            if(x>=(ll)c + m) { /* impossible */ }
                            // level up to q
                            if(x==0) lvl=0; else lvl=(int)((x+rho)/m);
                            if(lvl>q) lvl=q; // shouldn't
                            alpha[lvl]++;
                        }
                        // primitives below c: m,a,b (all <c); check a,b<c yes by lo
                        int p[64]={0}; 
                        p[1]++; // m in I_1? level of m: (m+rho)/m =1
                        p[(a+rho)/m]++;
                        p[(b+rho)/m]++;
                        int n=3;
                        int pq=0; // number of primitives in level q: count alpha_q - b_q? need P in I_q.
                        // P∩I_q: elements x in X∩I_q that are primitive (not decomposable, not m)
                        // minimal generators of S above c are in [c,c+m); they are x in X∩I_q with x not sum of two positive S elements.
                        // For n=3 profile p only needs levels 1..q-1; p_q separately for W0. We can compute W0 directly from |L|,d_q.
                        // alpha[lvl] currently counts X∩I_lvl including P? For lvl<=q-1 X elements include primitives a,b and decomposables; alpha_q includes X_q\P (def) but W0 uses d_q=sum_{i=0}^{q-1}alpha_i + alpha_q + p_q = m.
                        // Easier compute |L| = sum_{i=0}^{q-1}(q-i) alpha_i (alpha_i=|X∩I_i|)
                        // d_q = m - p_q; need p_q = # primitives in I_q.
                        // Count decomposable elements of X in I_q: x in X∩I_q with x = y+z, y,z in S positive.
                        // p_q = alpha_q_total - decomposable_count. But d_q=m-p_q.
                        // Alternative: W0 = n|L| - q d_q + rho; use d_q = sum_{i=0}^{q-1} alpha_i + (#decomposable X in I_q).
                        int dsum=0; for(int i=0;i<=q-1;i++) dsum+=alpha[i];
                        // count decomposable in X_q: x>=c+m? X_q level q means x in I_q=[c,c+m). x=c+t. x decomposable if exists s in S, 1<=s<=x-1 with x-s in S. Since S contains all >=c, only need s<c and x-s<c.
                        int decq=0;
                        for(int x=c;x<c+m;x++){
                            // check x in X: x-m not in S
                            int xm=x-m;
                            bool xmInS=false;
                            if(xm>=0){ int rr=xm%m; if(xm>=c || dist[rr]==xm) xmInS=true; }
                            if(xmInS) continue;
                            // x in X; check decomposable in S: x=y+z, y,z>0 in S. Since x<c+m and any y>=c gives x-y<m<c so x-y in S iff... just check y from 1..x/2 with y in S and x-y in S.
                            bool dec=false;
                            for(int y=1;y<=x/2 && !dec;y++){
                                int rr=y%m; bool yin = (y>=c)||(dist[rr]==y);
                                if(!yin) continue;
                                int z=x-y; int rzz=z%m; bool zin=(z>=c)||(dist[rzz]==z);
                                if(zin){dec=true;}
                            }
                            if(dec) decq++;
                        }
                        // |L| = sum_{i=0}^{q-1} (q-i) alpha_i  where alpha_i=|X∩I_i| for i<=q-1. alpha array includes levels up to q; alpha[0]=1 (x=0).
                        ll Lsize=0; for(int i=0;i<=q-1;i++) Lsize += (ll)(q-i)*alpha[i];
                        int dq = dsum + decq;
                        ll W0 = (ll)n*Lsize - (ll)q*dq + rho;
                        ll W0r = W0 - rho;
                        // profile check: levels of a,b <=q-1 (they are <c so level <=q-1 since c=qm-rho, x<c -> x+rho<qm -> lvl<=q-1)
                        int la=(a+rho)/m, lb=(b+rho)/m;
                        // n is |P cap L| = 3 always (m,a,b) provided a,b primitive in S; they are generators below c
                        // record
                        if(W0r < best[q][3]){
                            best[q][3]=W0r;
                            ba[q][3][0]=m; ba[q][3][1]=a; ba[q][3][2]=b; ba[q][3][3]=c; ba[q][3][4]=rho;
                        }
                        if(W0r <= -60 && q==QMAX && n==3){
                            sols.push_back({W0r,m,a,b,c,q,rho,3,{la,lb}});
                        }
                    }
                }
            }
        }
    }
    for(int q=4;q<=QMAX;q++) if(best[q][3]!=LLONG_MAX)
        cout<<"q="<<q<<" n=3 min="<<best[q][3]<<" m,a,b,c,rho="<<ba[q][3][0]<<","<<ba[q][3][1]<<","<<ba[q][3][2]<<","<<ba[q][3][3]<<","<<ba[q][3][4]<<"\n";
    sort(sols.begin(),sols.end(),[](auto&x,auto&y){return x.w<y.w;});
    cout<<"num sols <=-60 at QMAX: "<<sols.size()<<"\n";
    for(size_t i=0;i<min<size_t>(sols.size(),20);i++){
        auto&s=sols[i]; cout<<s.w<<" m="<<s.m<<" a="<<s.a<<" b="<<s.b<<" c="<<s.c<<" rho="<<s.rho<<" la,lb="<<s.prof[0]<<","<<s.prof[1]<<"\n";
    }
}

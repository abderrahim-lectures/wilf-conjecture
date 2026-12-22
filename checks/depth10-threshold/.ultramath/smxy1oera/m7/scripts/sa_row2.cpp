#include <bits/stdc++.h>
using namespace std;
int m,rho,P,p2,al1,al2,al3;
int main(int argc,char**argv){
    m=stoi(argv[1]); rho=stoi(argv[2]); int A1=stoi(argv[3]),A2=stoi(argv[4]),A3=stoi(argv[5]),A4=stoi(argv[6]); P=stoi(argv[7]); p2=stoi(argv[8]);
    int seed=stoi(argv[9]); long long maxiters=atoll(argv[10]);
    mt19937 rng(seed);
    auto epsv=[&](int i){ return i>=m-rho?1:0; };
    auto dommax=[&](int i){ return 4-epsv(i); };
    vector<int> x(m,1); x[0]=0;
    for(int i=1;i<m;i++) x[i]=1+rng()%dommax(i);
    int rs=m-1-rho; x[rs]=4; if(rs-1>=1) x[rs-1]=4;
    auto lev=[&](int i){ return x[i]+epsv(i); };
    // decCount[t]
    vector<int> dc(m,0);
    auto eq_calc=[&](int d,int k,int t,int delta)->bool{
        return x[t]==x[d]+x[k]+delta;
    };
    // initialize dc
    for(int d=1;d<m;d++) for(int k=d;k<m;k++){
        int s=d+k; if(s==m) continue;
        int t,delta; if(s<m){t=s;delta=0;} else {t=s-m;delta=1;}
        if(t==0) continue;
        if(eq_calc(d,k,t,delta)) dc[t]++;
    }
    int cnt[5]={0,0,0,0,0};
    for(int i=1;i<m;i++) cnt[lev(i)]++;
    int prim[5]={0,0,0,0,0};
    for(int i=1;i<m;i++) if(dc[i]==0) prim[lev(i)]++;
    long long kunzViol=0;
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int s=i+j; if(s==m) continue;
        int t,delta; if(s<m){t=s;delta=0;} else {t=s-m;delta=1;}
        if(t==0) continue;
        if(x[t]>x[i]+x[j]+delta) kunzViol++;
    }
    auto cost=[&](){
        long long c=kunzViol*1000;
        c+=llabs((long long)cnt[1]-al1)+llabs((long long)cnt[2]-al2)+llabs((long long)cnt[3]-al3)+llabs((long long)cnt[4]-(m-1-al1-al2-al3));
        c+=llabs((long long)prim[2]-p2)+prim[3]*100+llabs((long long)prim[4]-P);
        return c;
    };
    // helpers modify prim/level counts
    auto set_dec=[&](int t,int delta_sign){
        // change dc[t] by delta_sign; update prim for level(t)
        int L=lev(t);
        if(dc[t]==0){ prim[L]--; }
        dc[t]+=delta_sign;
        if(dc[t]==0){ prim[L]++; }
    };
    long long cur=cost();
    cerr<<"init cost "<<cur<<" kunz "<<kunzViol<<" prims "<<prim[2]<<" "<<prim[3]<<" "<<prim[4]<<"\n";
    double T=5.0;
    long long best=cur;
    for(long long it=0; it<maxiters && cur>0; ++it){
        int i=1+rng()%(m-1);
        int old=x[i]; int mx=dommax(i); int nv=1+rng()%mx;
        if(nv==old) continue;
        // remove contributions involving i as summand: pairs {i,j} for j>=1 canonical
        // Gather list of (j,t,delta,canonical_pair) to re-add after
        vector<array<int,4>> pairs; // d,k,t,delta
        for(int j=1;j<m;j++){
            int d=min(i,j),k=max(i,j);
            int s=d+k; if(s==m) continue;
            int t,delta; if(s<m){t=s;delta=0;} else {t=s-m;delta=1;}
            if(t==0) continue;
            pairs.push_back({d,k,t,delta});
        }
        // target-i pairs
        for(int d=1; d<m; d++){
            int k=(i-d)%m; if(k<0) k+=m;
            if(k==0 || d>k) continue;
            int s=d+k;
            int t,delta; if(s<m){t=s;delta=0;} else {t=s-m;delta=1;}
            if(t!=i) continue; // should be i
            pairs.push_back({d,k,t,delta});
        }
        // sort unique? pairs from summand and target disjoint (target i with summand i impossible since k=0), but duplicates within target loop? d<=k ensures unique
        // remove old
        for(auto &q:pairs){ int d=q[0],k=q[1],t=q[2],delta=q[3];
            if(x[t]>x[d]+x[k]+delta) kunzViol--;
            if(eq_calc(d,k,t,delta)) set_dec(t,-1);
        }
        // remove level counts/prim for i
        int oldL=lev(i); cnt[oldL]--; if(dc[i]==0) prim[oldL]--;
        x[i]=nv;
        int newL=lev(i); cnt[newL]++; if(dc[i]==0) prim[newL]++;
        // re-add
        for(auto &q:pairs){ int d=q[0],k=q[1],t=q[2],delta=q[3];
            if(x[t]>x[d]+x[k]+delta) kunzViol++;
            if(eq_calc(d,k,t,delta)) set_dec(t,+1);
        }
        long long nc=cost();
        if(nc<=cur || ((double)(nc-cur) < 10*T && ((rng()%1000000) < (long long)(1000000.0*exp(-(double)(nc-cur)/T))))){
            cur=nc;
        } else {
            // revert: remove new contributions
            for(auto &q:pairs){ int d=q[0],k=q[1],t=q[2],delta=q[3];
                if(x[t]>x[d]+x[k]+delta) kunzViol--;
                if(eq_calc(d,k,t,delta)) set_dec(t,-1);
            }
            cnt[lev(i)]--; if(dc[i]==0) prim[lev(i)]--;
            x[i]=old;
            cnt[lev(i)]++; if(dc[i]==0) prim[lev(i)]++;
            for(auto &q:pairs){ int d=q[0],k=q[1],t=q[2],delta=q[3];
                if(x[t]>x[d]+x[k]+delta) kunzViol++;
                if(eq_calc(d,k,t,delta)) set_dec(t,+1);
            }
        }
        if(it%50000==0){ T*=0.999; if(T<0.05)T=0.05; }
        if(cur<best){best=cur; cerr<<"it "<<it<<" best "<<best<<"\n";}
    }
    cout<<"BEST "<<best<<" cur "<<cur<<"\n";
    if(cur==0){ cout<<"X"; for(int i=0;i<m;i++) cout<<" "<<x[i]; cout<<"\n"; }
}

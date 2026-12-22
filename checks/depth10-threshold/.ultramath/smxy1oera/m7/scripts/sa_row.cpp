#include <bits/stdc++.h>
using namespace std;
int m,rho,P,p2,al1,al2,al3,al4;
int epsv(int i){ return i>=m-rho ? 1 : 0; }
int dommax(int i){ return 4-epsv(i); }
// cost: kunz violations + level count deviations + primitive deviations
int main(int argc,char**argv){
    // args: m rho al1 al2 al3 al4 P p2 seed gives
    m=stoi(argv[1]); rho=stoi(argv[2]); al1=stoi(argv[3]); al2=stoi(argv[4]); al3=stoi(argv[5]); al4=stoi(argv[6]); P=stoi(argv[7]); p2=stoi(argv[8]);
    int seed=stoi(argv[9]); int maxiters=stoi(argv[10]);
    mt19937 rng(seed);
    vector<int> x(m,1); x[0]=0;
    // random init valid domains
    for(int i=1;i<m;i++) x[i]=1+rng()%dommax(i);
    // force r* and r*-1
    int rs=m-1-rho; x[rs]=4; if(rs-1>=1) x[rs-1]=4;
    auto level=[&](int i){ return x[i]+epsv(i); };
    // cost function components computed naively on rebuild; for speed incremental later
    auto total_cost=[&](){
        long cost=0;
        // kunz
        for(int i=1;i<m;i++) for(int j=i;j<m;j++){
            int s=i+j; if(s==m) continue;
            int t,delta; if(s<m){t=s;delta=0;} else {t=s-m;delta=1;}
            if(t==0) continue;
            if(x[t]>x[i]+x[j]+delta) cost+=1;
        }
        // hist levels1..3
        int cnt[5]={0,0,0,0,0};
        for(int i=1;i<m;i++) cnt[level(i)]++;
        cost+=abs(cnt[1]-al1)+abs(cnt[2]-al2)+abs(cnt[3]-al3)+abs(cnt[4]-(m-1-al1-al2-al3));
        // primitives: compute equality targets
        vector<char> dec(m,0);
        for(int d=1;d<m;d++) for(int k=d;k<m;k++){
            int s=d+k; if(s==m) continue;
            int t,delta; if(s<m){t=s;delta=0;} else {t=s-m;delta=1;}
            if(t==0) continue;
            if(x[t]==x[d]+x[k]+delta) dec[t]=1;
        }
        int prim2=0,prim3=0,prim4=0;
        for(int i=1;i<m;i++){ if(dec[i]) continue; int L=level(i); if(L==2)prim2++; else if(L==3)prim3++; else if(L==4)prim4++; }
        cost+=abs(prim2-p2)+prim3*3+abs(prim4-P);
        return cost;
    };
    long cur=total_cost();
    long best=cur;
    cerr<<"init cost "<<cur<<"\n";
    double T=2.0;
    for(int it=0; it<maxiters && cur>0; it++){
        int i=1+rng()%(m-1);
        int old=x[i];
        int mx=dommax(i);
        int nv=1+rng()%mx;
        if(nv==old) continue;
        x[i]=nv;
        long nc=total_cost();
        if(nc<=cur || (double)(nc-cur)< 8*T && (rng()%1000000) < (int)(1000000*exp(-(double)(nc-cur)/T))){
            cur=nc;
        } else x[i]=old;
        if(it%20000==0){ T*=0.995; if(T<0.05)T=0.05; }
        if(cur<best){best=cur; cerr<<"it "<<it<<" best "<<best<<"\n";}
    }
    cout<<"BEST "<<best<<" cur "<<cur<<"\n";
    if(cur==0){
        cout<<"X"; for(int i=0;i<m;i++) cout<<" "<<x[i]; cout<<"\n";
    }
}

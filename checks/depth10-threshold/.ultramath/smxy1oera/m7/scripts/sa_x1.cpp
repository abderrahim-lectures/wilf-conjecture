#include <bits/stdc++.h>
using namespace std;
int m,rho,Aend,al1,al2,al3,p2,P;
int main(int argc,char**argv){
    m=stoi(argv[1]); rho=stoi(argv[2]); al1=stoi(argv[3]); al2=stoi(argv[4]); al3=stoi(argv[5]); p2=stoi(argv[6]);
    long long maxit=atoll(argv[7]); int seed=stoi(argv[8]);
    P=2; Aend=m-rho;
    int K=al1+al2; // 11
    mt19937 rng(seed);
    // X1: al1 in [1,Aend-1], al2 in [Aend,m-1]
    vector<int> A,B;
    vector<int> permA,permB;
    for(int i=1;i<Aend;i++) permA.push_back(i);
    for(int i=Aend;i<m;i++) permB.push_back(i);
    shuffle(permA.begin(),permA.end(),rng); shuffle(permB.begin(),permB.end(),rng);
    vector<int> arrA=permA, arrB=permB;
    vector<char> inA(m,0),inB(m,0);
    for(int i=0;i<al1;i++) inA[arrA[i]]=1;
    for(int i=0;i<al2;i++) inB[arrB[i]]=1;
    auto build_x=[&](vector<int>& x){
        x.assign(m,0);
        for(int i=1;i<m;i++) if(inA[i]||inB[i]) x[i]=1;
        for(int i=0;i<m;i++){
            if(x[i]!=0) continue;
            x[i]=(i<Aend)?4:3;
        }
    };
    // evaluate cost from X1 directly; returns pair(cost,x)
    auto eval=[&]()->pair<long long,vector<int>>{
        vector<int> x(m,0);
        for(int i=1;i<m;i++) if(inA[i]||inB[i]) x[i]=1;
        long long geom=0;
        vector<char> pairres(m,0);
        // pairs
        vector<int> X1; for(int i=1;i<m;i++) if(inA[i]||inB[i]) X1.push_back(i);
        for(int ii=0;ii<(int)X1.size();ii++) for(int jj=ii;jj<(int)X1.size();jj++){
            int s=X1[ii]+X1[jj];
            if(s<Aend || s>2*m-rho-1){ geom++; continue; }
            int t=s%m;
            if(t==0 || x[t]!=0 || pairres[t]) { geom++; continue; }
            pairres[t]=1;
        }
        for(int t=1;t<m;t++) if(pairres[t]) x[t]=(t<Aend)?3:2;
        for(int i=1;i<m;i++) if(x[i]==0) x[i]=(i<Aend)?4:3;
        // kunz violations
        long long kv=0;
        for(int i=1;i<m;i++) for(int j=i;j<m;j++){
            int s=i+j; if(s==m) continue;
            int t,d; if(s<m){t=s;d=0;} else {t=s-m;d=1;}
            if(t==0) continue;
            if(x[t]>x[i]+x[j]+d) kv++;
        }
        // decomposability
        vector<int> dc(m,0);
        for(int d=1;d<m;d++) for(int k=d;k<m;k++){
            int s=d+k; if(s==m) continue;
            int t,de; if(s<m){t=s;de=0;} else {t=s-m;de=1;}
            if(t==0) continue;
            if(x[t]==x[d]+x[k]+de) dc[t]++;
        }
        int lev[5]={0,0,0,0,0}; int prim[5]={0,0,0,0,0};
        for(int i=1;i<m;i++){
            int L=x[i]+(i>=Aend?1:0);
            if(L>=1&&L<=4){ lev[L]++; if(dc[i]==0) prim[L]++; }
        }
        long long cost=1000*(geom+kv);
        cost+=llabs((long long)lev[1]-al1)+llabs((long long)lev[2]-al2)+llabs((long long)lev[3]-al3);
        cost+=llabs((long long)prim[2]-p2)+100LL*prim[3]+llabs((long long)prim[4]-2);
        return {cost,x};
    };
    auto cur=eval(); long long best=cur.first; cerr<<"init "<<best<<"\n";
    double T=3.0;
    for(long long it=0; it<maxit && cur.first>0; it++){
        // move: swap one element in A with nonA or B with nonB
        bool useA=(rng()&1);
        if(useA && al1>0 && al1<(int)permA.size()){
            int i=rng()%al1; int j=al1+rng()%(arrA.size()-al1);
            int old=arrA[i]; int nw=arrA[j];
            if(inA[nw]) continue;
            inA[old]=0; inA[nw]=1; swap(arrA[i],arrA[j]);
            auto nc=eval();
            if(nc.first<=cur.first || ((double)(nc.first-cur.first)<8*T && (rng()%1000000)<(long long)(1000000*exp(-(double)(nc.first-cur.first)/T)))){
                cur=move(nc);
                if(cur.first<best){best=cur.first; cerr<<"it "<<it<<" best "<<best<<"\n";}
            } else { inA[nw]=0; inA[old]=1; swap(arrA[i],arrA[j]); }
        } else if(al2>0 && al2<(int)arrB.size()){
            int i=rng()%al2; int j=al2+rng()%(arrB.size()-al2);
            int old=arrB[i]; int nw=arrB[j];
            if(inB[nw]) continue;
            inB[old]=0; inB[nw]=1; swap(arrB[i],arrB[j]);
            auto nc=eval();
            if(nc.first<=cur.first || ((double)(nc.first-cur.first)<8*T && (rng()%1000000)<(long long)(1000000*exp(-(double)(nc.first-cur.first)/T)))){
                cur=move(nc);
                if(cur.first<best){best=cur.first; cerr<<"it "<<it<<" best "<<best<<"\n";}
            } else { inB[nw]=0; inB[old]=1; swap(arrB[i],arrB[j]); }
        }
        if(it%2000==0){ T*=0.995; if(T<0.05)T=0.05; }
    }
    cout<<"BEST "<<cur.first<<"\n";
    if(cur.first==0){
        cout<<"X"; for(int i=0;i<m;i++) cout<<" "<<cur.second[i]; cout<<"\n";
        cout<<"X1"; for(int i=1;i<m;i++) if(inA[i]||inB[i]) cout<<" "<<i; cout<<"\n";
    }
}

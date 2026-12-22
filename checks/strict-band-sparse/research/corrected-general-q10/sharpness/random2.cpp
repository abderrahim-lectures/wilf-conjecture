#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
    int q=10;
    long long samples=argc>1?atoll(argv[1]):1000000;
    int Mmax=argc>2?atoi(argv[2]):200;
    int Jmax=argc>3?atoi(argv[3]):4;
    unsigned long long seed=argc>4?atoll(argv[4]):987654321;
    auto rng=[&](){ seed^=seed<<13; seed^=seed>>7; seed^=seed<<17; return seed; };
    long long best=LLONG_MAX; int bm=0,brho=0,ba=0,bb=0;
    long long valid=0;
    int limmax=12*Mmax+10;
    vector<char> rep(limmax+1);
    for(long long it=0; it<samples; ++it){
        int m=2+rng()%(Mmax-1);
        int rho=rng()%m;
        int c=q*m-rho;
        int J1=1+rng()%Jmax, J2=1+rng()%Jmax;
        if(J1>J2) swap(J1,J2);
        int alo=max(m+1,J1*m-rho), ahi=min(c-1,(J1+1)*m-rho-1);
        int blo=max(m+1,J2*m-rho), bhi=min(c-1,(J2+1)*m-rho-1);
        if(alo>ahi||blo>bhi) continue;
        int a=alo+rng()%(ahi-alo+1);
        int b=blo+rng()%(bhi-blo+1);
        if(a==b){ continue; }
        if(a>b) swap(a,b);
        int lim=c+m;
        fill(rep.begin(),rep.begin()+lim+1,0); rep[0]=1;
        for(int x=1;x<=lim;x++) rep[x]=(x>=m&&rep[x-m])||(x>=a&&rep[x-a])||(x>=b&&rep[x-b]);
        if(rep[c-1]) continue;
        static vector<int> w; w.assign(m,-1);
        int found=0;
        for(int x=0;x<=lim&&found<m;x++) if(rep[x]){ int r=x%m; if(w[r]<0){w[r]=x;found++;} }
        if(found<m) continue;
        vector<char> inX(lim+1,0), decv(lim+1,0);
        for(int r=1;r<m;r++) inX[w[r]]=1;
        for(int i=1;i<m;i++) for(int j=i;j<m;j++){ int s=w[i]+w[j]; if(s<=lim&&inX[s]) decv[s]=1; }
        // decv may need reset; use local vector only when needed; fix below
        vector<int> P; P.push_back(m);
        for(int r=1;r<m;r++) if(!decv[w[r]]) P.push_back(w[r]);
        int n=0,pq=0;
        for(int pp:P){ if(pp<c) n++; else pq++; }
        if(n!=3) continue;
        valid++;
        long long g=0; for(int r=1;r<m;r++) g+=(w[r]-r)/m;
        long long L=c-g;
        long long W0r=(long long)n*L-(long long)q*(m-pq);
        if(W0r<best){ best=W0r; bm=m; brho=rho; ba=a; bb=b; }
    }
    cout<<"samples="<<samples<<" Mmax="<<Mmax<<" Jmax="<<Jmax<<" valid="<<valid<<" bestW0r="<<best<<" m="<<bm<<" rho="<<brho<<" a="<<ba<<" b="<<bb<<"\n";
}

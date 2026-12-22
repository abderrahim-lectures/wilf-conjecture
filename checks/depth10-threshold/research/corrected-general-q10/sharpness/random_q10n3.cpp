#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
    int q=10;
    long long samples=argc>1?atoll(argv[1]):200000;
    int Mmax=argc>2?atoi(argv[2]):150;
    unsigned long long seed=argc>3?atoll(argv[3]):123456789;
    auto rng=[&](){ seed^=seed<<13; seed^=seed>>7; seed^=seed<<17; return seed; };
    long long best=LLONG_MAX; int bm=0,brho=0,ba=0,bb=0;
    long long valid=0; map<vector<int>,long long> bestByProfile;
    int limmax=12*Mmax+10;
    vector<char> rep(limmax+1), decv(limmax+1);
    for(long long it=0; it<samples; ++it){
        int m=2+rng()%(Mmax-1);
        int rho=rng()%m;
        int c=q*m-rho;
        int J1=1+rng()%(q-1), J2=1+rng()%(q-1);
        if(J1>J2) swap(J1,J2);
        int lo1=J1*m-rho, hi1=(J1+1)*m-rho;
        int lo2=J2*m-rho, hi2=(J2+1)*m-rho;
        int alo=max(m+1,lo1), ahi=min(c-1,hi1-1);
        int blo=max(m+1,lo2), bhi=min(c-1,hi2-1);
        if(alo>ahi||blo>bhi) continue;
        int a=alo+rng()%(ahi-alo+1);
        int b=blo+rng()%(bhi-blo+1);
        if(a==b){ if(b<bhi) b++; else if(b>blo) b--; else continue; }
        if(a>b) swap(a,b);
        int lim=c+m;
        // DP rep
        fill(rep.begin(),rep.begin()+lim+1,0); rep[0]=1;
        for(int x=1;x<=lim;x++){
            rep[x] = (x>=m&&rep[x-m]) || (x>=a&&rep[x-a]) || (x>=b&&rep[x-b]);
        }
        if(rep[c-1]) continue;
        // quick primitive checks? skip for now, compute full
        // Apéry w[r]
        static vector<int> w;
        w.assign(m,-1);
        int found=0;
        for(int x=0;x<=lim && found<m;x++) if(rep[x]){ int r=x%m; if(w[r]<0){w[r]=x;found++;} }
        if(found<m) continue;
        // decomposable: w[r]=w[i]+w[j] i,j>=1
        fill(decv.begin(),decv.begin()+lim+1,0);
        vector<char> inX(lim+1,0);
        for(int r=1;r<m;r++) inX[w[r]]=1;
        for(int i=1;i<m;i++) for(int j=i;j<m;j++){ int s=w[i]+w[j]; if(s<=lim&&inX[s]) decv[s]=1; }
        vector<int> P; P.push_back(m);
        for(int r=1;r<m;r++) if(!decv[w[r]]) P.push_back(w[r]);
        int n=0,pq=0; vector<int> pj(q+1,0);
        for(int pp:P){ if(pp<c){n++; int lvl=(pp+rho)/m; if(lvl>=0&&lvl<=q) pj[lvl]++;} else pq++; }
        if(n!=3) continue;
        valid++;
        long long g=0; for(int r=1;r<m;r++) g+=(w[r]-r)/m;
        long long L=c-g;
        long long W0r=(long long)n*L-(long long)q*(m-pq);
        vector<int> prof(pj.begin()+1,pj.begin()+q);
        auto it2=bestByProfile.find(prof);
        if(it2==bestByProfile.end()||W0r<it2->second) bestByProfile[prof]=W0r;
        if(W0r<best){best=W0r;bm=m;brho=rho;ba=a;bb=b;}
    }
    cout<<"samples="<<samples<<" Mmax="<<Mmax<<" seed="<<seed<<" valid_n3="<<valid<<" best="<<best<<" m="<<bm<<" rho="<<brho<<" a="<<ba<<" b="<<bb<<"\n";
    for(auto &kv:bestByProfile){ cout<<"prof"; for(int x:kv.first) cout<<","<<x; cout<<" best="<<kv.second<<"\n"; }
}

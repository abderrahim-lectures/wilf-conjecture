#include <bits/stdc++.h>
using namespace std;
int q,b; 
vector<vector<unsigned char>> comps; vector<int> rs;
void gencomp(int i,int rem,vector<unsigned char>&cur,int tot,int b){
    if(i==b-1){cur[i]=rem; if(tot+rem>=2 && tot+rem<=q){comps.push_back(cur);rs.push_back(tot+rem);} return;}
    for(int v=0;v<=rem;v++){cur[i]=v; gencomp(i+1,rem-v,cur,tot+v,b);}
}
int main(int argc,char**argv){
    q=atoi(argv[1]); b=atoi(argv[2]); int M=atoi(argv[3]); long long Nsamp=atoll(argv[4]); unsigned seed=atoi(argv[5]);
    for(int r=2;r<=q;r++){vector<unsigned char> cur(b,0); gencomp(0,r,cur,0,b);}
    mt19937_64 rng(seed);
    long long best=LLONG_MAX; int bm=0,brho=0; vector<int> ba;
    vector<int> ws;
    for(long long it=0; it<Nsamp; it++){
        int m=2+rng()%M;
        int rho=1+rng()%(m-1); // rho >=1
        int c=q*m-rho;
        vector<int> delta(b);
        for(int i=0;i<b;i++) delta[i]=rng()%min(m-1,rho); // <rho so a_i<2m
        sort(delta.begin(),delta.end());
        bool distinct=true; for(int i=1;i<b;i++) if(delta[i]==delta[i-1]) distinct=false;
        if(!distinct) continue;
        vector<int> a(b);
        for(int i=0;i<b;i++) a[i]=2*m-rho+delta[i];
        ws.assign(m,INT_MAX); ws[0]=0;
        // enumerate multiset sums via compositions stored; need map counts
        // recompute sums for each comp (expensive but okay)
        for(size_t idx=0; idx<comps.size(); ++idx){
            long long s=0; for(int i=0;i<b;i++) s+=(long long)comps[idx][i]*a[i];
            if(s>c+m) continue;
            int res=s%m; if(s<ws[res]) ws[res]=s;
        }
        long long maxW=0;
        vector<int> W(m);
        int cmod=c%m;
        for(int res=0;res<m;res++){
            int cand=c + ((res - cmod + m)%m);
            int v=min(ws[res],cand);
            W[res]=v; if(v>maxW) maxW=v;
        }
        if(maxW!=c+m-1) continue;
        // count bj: sums of size>=2 equal W[res]
        unordered_set<long long> sums;
        for(size_t idx=0; idx<comps.size(); ++idx){
            long long s=0; for(int i=0;i<b;i++) s+=(long long)comps[idx][i]*a[i];
            if(s<=c+m) sums.insert(s);
        }
        vector<int> bj(q+2,0); bool ok=true;
        for(int res=0;res<m;res++){
            int x=W[res]; if(x==0) continue;
            int j=(x+rho)/m;
            if(j>q) continue;
            if(sums.count(x)) bj[j]++;
            else {
                bool isgen=false; for(int aa:a) if(aa==x) isgen=true;
                if(!isgen && x<c){ok=false;break;}
            }
        }
        if(!ok) continue;
        int n=b+1; long long C0=(long long)n*(n-1)*(q-2); long long obj=C0;
        for(int j=2;j<=q;j++) obj+=(long long)(n*(q-j)-q)*bj[j];
        if(obj<best){best=obj;bm=m;brho=rho;ba=a;}
    }
    cout<<"q "<<q<<" b "<<b<<" M "<<M<<" Nsamp "<<Nsamp<<" best "<<best<<" m "<<bm<<" rho "<<brho<<" a"; for(int x:ba)cout<<" "<<x; cout<<"\n";
}

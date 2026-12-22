#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
    int q=atoi(argv[1]); int b=atoi(argv[2]); int M=atoi(argv[3]);
    long long globalBest=LLONG_MAX; int bm=0,brho=0,ba1=0,ba2=0;
    for(int m=2;m<=M;m++){
        vector<int> ws(m);
        for(int rho=0;rho<m;rho++){
            int c=q*m-rho;
            for(int d1=0;d1<m;d1++){
                int a1=2*m-rho+d1;
                if(!(a1<c && a1>m)) continue;
                for(int d2=d1+1;d2<m;d2++){
                    int a2=2*m-rho+d2;
                    if(!(a2<c && a2>m)) continue;
                    // quick conductor/profile need a2 in I2: a2<3m-rho always; and a1>=2m-rho
                    // compute ws minimal sum per residue from multisets of {a1,a2}, size<=q+1
                    fill(ws.begin(),ws.end(),INT_MAX);
                    ws[0]=0;
                    // enumerate r1+r2=r <= q+1; cap sum <= c+m
                    for(int r=0;r<=q+1;r++){
                        for(int r2=0;r2<=r;r2++){
                            int r1=r-r2;
                            long long s=(long long)r1*a1+(long long)r2*a2;
                            if(s>c+m) continue;
                            int res=s%m;
                            if(s<ws[res]) ws[res]=s;
                        }
                    }
                    // include [c,inf)
                    vector<int> W(m);
                    long long maxW=0;
                    for(int res=0;res<m;res++){
                        int cand = c + ((res - (c % m) + m)%m);
                        int v=min(ws[res],cand);
                        W[res]=v;
                        if(v>maxW) maxW=v;
                    }
                    if(maxW != c+m-1) continue; // conductor not c
                    // decomposable Apéry sums: multiset size>=2 sum equals W[res]
                    // collect bj[j]
                    vector<int> bj(q+2,0);
                    // for each residue count if W[res] representable as r>=2 sum
                    // build set of sums size>=2 <=c+m (small count)
                    vector<long long> sums;
                    for(int r=2;r<=q+1;r++) for(int r2=0;r2<=r;r2++){
                        long long s=(long long)(r-r2)*a1+(long long)r2*a2;
                        if(s<=c+m) sums.push_back(s);
                    }
                    sort(sums.begin(),sums.end()); sums.erase(unique(sums.begin(),sums.end()),sums.end());
                    bool ok=true;
                    for(int res=0;res<m;res++){
                        int x=W[res];
                        if(x==0) continue;
                        int j=(x+rho)/m;
                        if(j>q) continue; // shouldn't
                        if(binary_search(sums.begin(),sums.end(),(long long)x)){
                            bj[j]++;
                        } else {
                            // must be primitive: either a1/a2 or top primitive; okay
                            if(x!=a1 && x!=a2 && x<c){ ok=false; break; }
                        }
                    }
                    if(!ok) continue;
                    int n=3; long long C0=6LL*(q-2); long long obj=C0;
                    for(int j=2;j<=q;j++) obj += (long long)(n*(q-j)-q)*bj[j];
                    if(obj<globalBest){globalBest=obj;bm=m;brho=rho;ba1=a1;ba2=a2;}
                }
            }
        }
    }
    cout<<"q "<<q<<" b "<<b<<" M "<<M<<" best "<<globalBest<<" m "<<bm<<" rho "<<brho<<" a "<<ba1<<" "<<ba2<<"\n";
}

#include <bits/stdc++.h>
using namespace std;
long long combll(int n,int r){ if(r<0||r>n)return 0; long long v=1; for(int i=0;i<r;i++) v=v*(n-i)/(i+1); return v;}
long long Bfun(int q,int n){ long long best=LLONG_MAX; for(int k=1;k<=q;k++) best=min(best,(long long)(q-k)*(1LL*n*n-combll(n+k-1,k))); return best;}
int main(){
    for(int M=2;M<=10;M++){
        vector<int> k(M,0);
        function<void(int)> rec=[&](int i){
            if(i==M){
                int q=0; for(int r=1;r<M;r++) q=max(q,k[r]);
                if(q<7||q>10) return;
                int imax=0; for(int r=1;r<M;r++) if(k[r]==q) imax=max(imax,r);
                int rho=M-1-imax; int c=q*M-rho;
                vector<int> w(M); for(int r=1;r<M;r++) w[r]=r+M*k[r];
                int lim=c+M; vector<char> inX(lim+1,0); for(int r=1;r<M;r++) inX[w[r]]=1;
                vector<char> dec(M,0);
                for(int j=1;j<M;j++) for(int l=j;l<M;l++){ int s=w[j]+w[l]; if(s<=lim&&inX[s]){ int rr=s%M; if(rr>0&&w[rr]==s) dec[rr]=1; } }
                vector<int> P; P.push_back(M); for(int r=1;r<M;r++) if(!dec[r]) P.push_back(w[r]);
                int n=0,pq=0; vector<int> pj(q+1,0);
                for(int pp:P){ if(pp<c){n++; int lvl=(pp+rho)/M; if(lvl>=1&&lvl<=q) pj[lvl]++;} else pq++; }
                long long genus=0; for(int r=1;r<M;r++) genus+=(w[r]-r)/M;
                long long L=c-genus; long long W0r=1LL*n*L-1LL*q*(M-pq);
                long long Lp=0; for(int j=1;j<q;j++) Lp+=(long long)(j-1)*pj[j];
                long long slack=W0r+1LL*n*Lp-Bfun(q,n);
                if(slack==1 && q>=7 && n>=2 && n<=q-1){
                    cout<<"q="<<q<<" n="<<n<<" m="<<M<<" rho="<<rho<<" c="<<c<<" W0r="<<W0r<<" Lp="<<Lp<<" pj=";
                    for(int j=1;j<q;j++) cout<<pj[j]<<","; cout<<" k=";
                    for(int r=1;r<M;r++) cout<<k[r]<<","; cout<<"\n";
                }
                return;
            }
            for(int v=1;v<=10;v++){ k[i]=v; bool ok=true; for(int a=1;a<=i/2;a++) if(k[a]+k[i-a]<v){ok=false;break;} if(ok) for(int a=1;a<=i;a++) if(a+i>=M&&k[a]+k[i]+1<k[a+i-M]){ok=false;break;} if(ok) rec(i+1);} k[i]=0;
        };
        rec(1);
    }
}

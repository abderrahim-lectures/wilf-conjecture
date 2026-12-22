#include <bits/stdc++.h>
using namespace std;
int M,Q;
int main(int argc,char**argv){M=atoi(argv[1]);Q=atoi(argv[2]);
 for(int m=2;m<=M;m++){vector<int>x(m,0);long long tot=0,w0=0,w0th=0,w0thT=0;
  function<void(int)>rec=[&](int i){
   if(i==m){tot++;
    vector<long long>w(m);w[0]=0;long long maxw=0;
    for(int r=1;r<m;r++){w[r]=(long long)m*x[r]+r;maxw=max(maxw,w[r]);}
    long long c=maxw-m+1,q=(c+m-1)/m,rho=q*m-c;
    vector<char>dec(m,0);
    for(int a=1;a<m;a++)for(int b=a;b<m;b++){long long s=w[a]+w[b];int r=s%m;if(w[r]==s)dec[r]=1;}
    long long e=1,aq=0;for(int r=1;r<m;r++){if(!dec[r])e++; else if((w[r]+rho)/m==q) aq++;}
    long long L=0;for(int r=0;r<m;r++){long long lev=(w[r]+rho)/m;if(lev<=q-1)L+=q-lev;}
    long long W=e*L-c;
    if(W==0){w0++; if(aq>=1){w0th++; bool isT=(rho==0 && e==m); if(isT)w0thT++; else {printf("NON-T topheavy W=0 m=%d q=%lld rho=%lld c=%lld e=%lld L=%lld aq=%lld x=",m,q,rho,c,e,L,aq);for(int r=1;r<m;r++)printf("%d,",x[r]);printf("\n");}}}
    return;}
   for(int v=1;v<=Q;v++){x[i]=v;bool ok=true;for(int a=1;a<=i&&ok;a++)for(int b=a;b<=i;b++){int s=a+b;if(s<m){if(s<=i&&x[a]+x[b]<x[s]){ok=false;break;}}else{int r=s-m;if(r>0&&r<=i&&x[a]+x[b]+1<x[r]){ok=false;break;}}}if(ok)rec(i+1);}x[i]=0;};
  rec(1);printf("m=%d tot=%lld w0=%lld w0th=%lld T=%lld\n",m,tot,w0,w0th,w0thT);fflush(stdout);}
}

#include <bits/stdc++.h>
using namespace std;
int M,Q;
long long minPrim=LLONG_MAX,minDec=LLONG_MAX; string exP,exD; long long cntP=0,cntD=0;
void eval(int m, vector<int>& x){
 vector<long long> w(m);w[0]=0;long long maxw=0;int rmax=0;
 for(int r=1;r<m;r++){w[r]=(long long)m*x[r]+r;if(w[r]>maxw){maxw=w[r];rmax=r;}}
 long long c=maxw-m+1,q=(c+m-1)/m,rho=q*m-c;
 vector<char> dec(m,0);
 for(int i=1;i<m;i++)for(int j=i;j<m;j++){long long s=w[i]+w[j];int r=s%m;if(w[r]==s)dec[r]=1;}
 long long e=1;for(int r=1;r<m;r++)if(!dec[r])e++;
 long long L=0;for(int r=0;r<m;r++){long long lev=(w[r]+rho)/m;if(lev<=q-1)L+=q-lev;}
 long long W=e*L-c;
 if(q<4)return;
 bool prim=!dec[rmax];
 char buf[300];snprintf(buf,sizeof buf,"m=%d q=%lld rho=%lld c=%lld e=%lld L=%lld W=%lld maxAp=%lld rmax=%d",m,q,rho,c,e,L,W,maxw,rmax);
 if(prim){cntP++;if(W<minPrim){minPrim=W;exP=buf;printf("new minPrim=%lld %s\n",W,exP.c_str());fflush(stdout);}}
 else{cntD++;if(W<minDec){minDec=W;exD=buf;printf("new minDec=%lld %s\n",W,exD.c_str());fflush(stdout);}}
}
int main(int argc,char**argv){M=atoi(argv[1]);Q=atoi(argv[2]);
 for(int m=2;m<=M;m++){vector<int>x(m,0);long long tot=0;
  function<void(int)>rec=[&](int i){if(i==m){tot++;eval(m,x);return;}for(int v=1;v<=Q;v++){x[i]=v;bool ok=true;for(int a=1;a<=i&&ok;a++)for(int b=a;b<=i;b++){int s=a+b;if(s<m){if(s<=i&&x[a]+x[b]<x[s]){ok=false;break;}}else{int r=s-m;if(r>0&&r<=i&&x[a]+x[b]+1<x[r]){ok=false;break;}}}if(ok)rec(i+1);}x[i]=0;};rec(1);printf("m=%d tot=%lld cntP=%lld cntD=%lld\n",m,tot,cntP,cntD);fflush(stdout);}
 printf("FINAL minPrim=%lld %s\nFINAL minDec=%lld %s\n",minPrim,exP.c_str(),minDec,exD.c_str());
}

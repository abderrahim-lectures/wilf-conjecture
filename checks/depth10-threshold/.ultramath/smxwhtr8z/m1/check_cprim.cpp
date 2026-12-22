#include <bits/stdc++.h>
using namespace std;int M,Q;
int main(int argc,char**argv){M=atoi(argv[1]);Q=atoi(argv[2]);long long minWL=LLONG_MAX;string ex;
 for(int m=2;m<=M;m++){vector<int>x(m,0);
  function<void(int)>rec=[&](int i){if(i==m){
   vector<long long>w(m);w[0]=0;long long maxw=0;int rmax=0;
   for(int r=1;r<m;r++){w[r]=(long long)m*x[r]+r;if(w[r]>maxw){maxw=w[r];rmax=r;}}
   long long c=maxw-m+1,q=(c+m-1)/m,rho=q*m-c;
   if(q<2) return;
   vector<char>dec(m,0);for(int a=1;a<m;a++)for(int b=a;b<m;b++){long long s=w[a]+w[b];int r=s%m;if(w[r]==s)dec[r]=1;}
   long long e=1;for(int r=1;r<m;r++)if(!dec[r])e++;
   long long L=0;for(int r=0;r<m;r++){long long lev=(w[r]+rho)/m;if(lev<=q-1)L+=q-lev;}
   long long W=e*L-c;
   // max Ap primitive and c-2 not in S (membership: c-2 in S iff c-2 >= min Ap? Check via generating: x>=c? no c-2<c; in S iff exists Ap <= c-2 same residue)
   if(dec[rmax]) return;
   // check c-2 in S: residue rr=(c-2)%m, w[rr]<=c-2
   long long val=c-2;
   bool inS= (val>=0) && (w[val % m] <= val);
   if(inS) return;
   if(W-L<minWL){minWL=W-L;char buf[300];snprintf(buf,sizeof buf,"m=%d q=%lld rho=%lld c=%lld e=%lld L=%lld W=%lld W-L=%lld",m,q,rho,c,e,L,W,W-L);ex=buf;printf("new min W-L=%lld %s\n",W-L,ex.c_str());fflush(stdout);}
   return;}
   for(int v=1;v<=Q;v++){x[i]=v;bool ok=true;for(int a=1;a<=i&&ok;a++)for(int b=a;b<=i;b++){int s=a+b;if(s<m){if(s<=i&&x[a]+x[b]<x[s]){ok=false;break;}}else{int r=s-m;if(r>0&&r<=i&&x[a]+x[b]+1<x[r]){ok=false;break;}}}if(ok)rec(i+1);}x[i]=0;};rec(1);
  printf("m=%d done\n",m);fflush(stdout);}
 printf("FINAL minWL=%lld %s\n",minWL,ex.c_str());
}

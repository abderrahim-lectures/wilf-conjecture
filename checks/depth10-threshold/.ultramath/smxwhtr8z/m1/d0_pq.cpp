#include <bits/stdc++.h>
using namespace std;
int M,Q;
map<int,long long> hist; long long minW=LLONG_MAX, maxW=LLONG_MIN; string ex;
void eval(int m, vector<int>& x){
 vector<long long> w(m);w[0]=0;long long maxw=0;
 for(int r=1;r<m;r++){w[r]=(long long)m*x[r]+r;maxw=max(maxw,w[r]);}
 long long c=maxw-m+1,q=(c+m-1)/m,rho=q*m-c;
 vector<char> dec(m,0);
 for(int a=1;a<m;a++)for(int b=a;b<m;b++){long long s=w[a]+w[b];int r=s%m;if(w[r]==s)dec[r]=1;}
 vector<pair<long long,int>>P;P.push_back({m,0});for(int r=1;r<m;r++)if(!dec[r])P.push_back({w[r],r});
 long long e=P.size(),L=0;for(int r=0;r<m;r++){long long lev=(w[r]+rho)/m;if(lev<=q-1)L+=q-lev;}
 if(q<4)return;
 for(auto [xv,rx]:P){ if(xv<c||xv==m) continue;
   vector<long long> wS=w;wS[rx]=xv+m; long long cS=xv+1,qS=(cS+m-1)/m,rhoS=qS*m-cS;
   vector<char> decS(m,0);
   for(int a=1;a<m;a++)for(int b=a;b<m;b++){long long s=wS[a]+wS[b];int r=s%m;if(wS[r]==s)decS[r]=1;}
   long long eS=1,pq=0;for(int r=1;r<m;r++){if(!decS[r]){eS++; if((wS[r]+rhoS)/m==qS)pq++;}}
   long long LS=0;for(int r=0;r<m;r++){long long lev=(wS[r]+rhoS)/m;if(lev<=qS-1)LS+=qS-lev;}
   long long WS=eS*LS-cS; int delta=(int)(eS-e+1);
   if(delta==0){ hist[(int)pq]++; if(WS<minW){minW=WS;char buf[300];snprintf(buf,sizeof buf,"m=%d x=%lld d=%lld pqS=%lld qS=%lld rhoS=%lld eS=%lld LS=%lld WS=%lld",m,xv,xv-c,pq,qS,rhoS,eS,LS,WS);ex=buf;} }
 }
}
int main(int argc,char**argv){M=atoi(argv[1]);Q=atoi(argv[2]);
 for(int m=2;m<=M;m++){vector<int>x(m,0);function<void(int)>rec=[&](int i){if(i==m){eval(m,x);return;}for(int v=1;v<=Q;v++){x[i]=v;bool ok=true;for(int a=1;a<=i&&ok;a++)for(int b=a;b<=i;b++){int s=a+b;if(s<m){if(s<=i&&x[a]+x[b]<x[s]){ok=false;break;}}else{int r=s-m;if(r>0&&r<=i&&x[a]+x[b]+1<x[r]){ok=false;break;}}}if(ok)rec(i+1);}x[i]=0;};rec(1);}
 printf("minW=%lld %s\n",minW,ex.c_str());
 for(auto [k,v]:hist)printf("pq=%d count=%lld\n",k,v);
}

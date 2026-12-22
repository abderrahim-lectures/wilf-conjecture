#include <bits/stdc++.h>
using namespace std;
int M,Q;
long long minD0=LLONG_MAX,minT1=LLONG_MAX; 
string exD0,exT1;
void eval(int m, vector<int>& x){
    vector<long long> w(m); w[0]=0; long long maxw=0;
    for(int r=1;r<m;r++){w[r]=(long long)m*x[r]+r; maxw=max(maxw,w[r]);}
    long long c=maxw-m+1; long long q=(c+m-1)/m, rho=q*m-c;
    vector<char> dec(m,0);
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){long long s=w[i]+w[j];int r=s%m;if(w[r]==s)dec[r]=1;}
    vector<pair<long long,int>> P; P.push_back({m,0});
    for(int r=1;r<m;r++) if(!dec[r]) P.push_back({w[r],r});
    long long e=P.size(), L=0;
    for(int r=0;r<m;r++){long long lev=(w[r]+rho)/m; if(lev<=q-1)L+=q-lev;}
    long long W=e*L-c;
    if(q<4) return;
    for(auto [xv,rx]:P){
        if(xv>=c && xv!=m){
            vector<long long> wS=w; wS[rx]=xv+m;
            long long cS=xv+1,qS=(cS+m-1)/m,rhoS=qS*m-cS;
            vector<char> decS(m,0);
            for(int i=1;i<m;i++)for(int j=i;j<m;j++){long long s=wS[i]+wS[j];int r=s%m;if(wS[r]==s)decS[r]=1;}
            long long eS=1;for(int r=1;r<m;r++)if(!decS[r])eS++;
            long long LS=0;for(int r=0;r<m;r++){long long lev=(wS[r]+rhoS)/m;if(lev<=qS-1)LS+=qS-lev;}
            long long WS=eS*LS-cS; int delta=(int)(eS-e+1); long long d=xv-c;
            if(delta==0 && WS<minD0){minD0=WS;char buf[512];snprintf(buf,sizeof buf,"m=%d R(q=%lld,rho=%lld,c=%lld,e=%lld,L=%lld,W=%lld) x=%lld d=%lld S(q=%lld,rho=%lld,c=%lld,e=%lld,L=%lld,W=%lld)",m,q,rho,c,e,L,W,xv,d,qS,rhoS,cS,eS,LS,WS);exD0=buf;printf("new minD0=%lld %s\n",minD0,exD0.c_str());fflush(stdout);}
            if(delta==1 && d==0 && WS<minT1){minT1=WS;char buf[512];snprintf(buf,sizeof buf,"m=%d R(q=%lld,rho=%lld,c=%lld,e=%lld,L=%lld,W=%lld) x=%lld S(q=%lld,rho=%lld,c=%lld,e=%lld,L=%lld,W=%lld)",m,q,rho,c,e,L,W,xv,qS,rhoS,cS,eS,LS,WS);exT1=buf;printf("new minT1=%lld %s\n",minT1,exT1.c_str());fflush(stdout);}
        }
    }
}
int main(int argc,char**argv){M=atoi(argv[1]);Q=atoi(argv[2]);
 for(int m=2;m<=M;m++){vector<int> x(m,0);long long total=0;
  function<void(int)> rec=[&](int i){if(i==m){total++;eval(m,x);return;}for(int v=1;v<=Q;v++){x[i]=v;bool ok=true;for(int a=1;a<=i&&ok;a++)for(int b=a;b<=i;b++){int s=a+b;if(s<m){if(s<=i&&x[a]+x[b]<x[s]){ok=false;break;}}else{int r=s-m;if(r>0&&r<=i&&x[a]+x[b]+1<x[r]){ok=false;break;}}}if(ok)rec(i+1);}x[i]=0;};
  rec(1);printf("m=%d total=%lld\n",m,total);fflush(stdout);}
 printf("FINAL minD0=%lld %s\nFINAL minT1=%lld %s\n",minD0,exD0.c_str(),minT1,exT1.c_str());
}

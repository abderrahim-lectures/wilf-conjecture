// Search q=4 type I arithmetic signatures using aggregated inequalities.
#include <bits/stdc++.h>
using namespace std;
using i128=__int128_t;
long long cap4(int n){ // C(n+3,4)-n
    return (long long)(n+3)*(n+2)*(n+1)*n/24 - n;
}
int main(int argc,char**argv){
    int NMAX=argc>1?atoi(argv[1]):12;
    int HMAX=argc>2?atoi(argv[2]):200;
    int PMAX=argc>3?atoi(argv[3]):200;
    long long total=0;
    map<pair<int,int>,long long> dist;
    for(int n=5;n<=NMAX;n++){
      long long Acap=cap4(n);
      for(int H=n;H<=HMAX;H++){
        for(int delta=1;delta<=2*(H-1);delta++){
          // profile feasibility: exists alpha1 in [max(0,delta-H+1), floor(delta/2)]
          if(max(0,delta-H+1)>delta/2) continue;
          int LT=3+delta; long long L=H+LT;
          for(int P=1;P<=PMAX;P++){
            long long e=n+P;
            // e<m/3 -> 3e < m = H+A+P -> A > 3e-H-P = 3n+2P-H
            long long lo = max(1LL, 3LL*n+2LL*P-H+1);
            // I1: P(H-1) <= A(LT+1)-(n-1)H-1 -> A >= [P(H-1)+(n-1)H+1]/(LT+1)
            lo=max(lo, ( (long long)P*(H-1)+(long long)(n-1)*H+1 + (LT+1)-1)/(LT+1));
            // I2 lower: 4A >= P*delta+(n-4)H+n*LT
            { long long num=(long long)P*delta+(long long)(n-4)*H+(long long)n*LT; long long qq=num>=0?(num+3)/4:num/4; lo=max(lo,qq); }
            // I5: 2(H-n+A)(L-1) >= (n-1)(n+P+1)
            { long long num=(long long)(n-1)*(n+P+1); long long need=(num + 2*(L-1)-1)/(2*(L-1)); lo=max(lo, need-(H-n)); }
            // rho>=0: 4(H+A+P) >= eL+1 -> 4A >= eL+1-4H-4P
            { long long num=e*L+1-4LL*H-4LL*P; long long need=num>=0?(num+3)/4:num/4; lo=max(lo,need); }
            // rho<=m-1: 4(H+A+P)-eL-1 <= H+A+P-1 -> 3(H+A+P) <= eL -> 3A <= eL-3H-3P
            long long hi=min(Acap, (e*L-3LL*H-3LL*P)/3);
            // I3 upper: angle already same as rho<=m-1? I3 is rho<=m-1 exactly! yes.
            // Wait I3 derived from 3m<=eL, same as rho<=m-1. Good.
            if(lo>hi) continue;
            // check integer A in [lo,hi] satisfying rho<=m-1 and rho>=0 (already bounds linear); also need α4<=m-? trivial m=H+A+P, A<=m okay.
            // rho=4(H+A+P)-eL-1; increasing in A slope 4; bounds checked at lo; check lo
            long long A=lo; long long m=H+A+P; long long rho=4*m-e*L-1;
            if(0<=rho && rho<=m-1){
              total++; dist[{n,P}]++;
            }
          }
        }
      }
    }
    cout<<"total "<<total<<"\n";
    for(auto &kv:dist) cout<<"(n="<<kv.first.first<<",P="<<kv.first.second<<"): "<<kv.second<<"\n";
}

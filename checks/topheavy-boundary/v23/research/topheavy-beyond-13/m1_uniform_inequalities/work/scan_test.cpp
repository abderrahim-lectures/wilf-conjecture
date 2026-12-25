#include <bits/stdc++.h>
using namespace std;
using i128=__int128_t;
static inline i128 C2(i128 x){return x*(x+1)/2;}
static inline i128 C3(i128 x){return x*(x+1)*(x+2)/6;}
static inline i128 C4(i128 x){return x*(x+1)*(x+2)*(x+3)/24;}
static inline i128 M4(i128 A,i128 p2,i128 p3){
  return A*p2 + A*p3 + C2(A)*p2 + p2*p3 + (A+1)*C2(p2) + C3(p2);
}
static inline i128 M5(i128 A,i128 p2,i128 p3,i128 p4){
  i128 cA2=C2(A), cA3=C3(A), cA4=C4(A);
  i128 cp2=C2(p2), cp3=C3(p2), cp4=C4(p2), cp3s=C2(p3);
  return A*p2*p3 + A*p3 + A*p4 + A*cp2 + A*cp3 + p2*p3 + p2*p4
       + p2*cA2 + p2*cA3 + p3*cA2 + p3*cp2 + cA2*cp2
       + cA3 + cA4 + cp2 + cp3 + cp4 + cp3s;
}
int main(int argc,char**argv){
  int q=atoi(argv[1]);
  long long n=0,v3=0,v4=0,v5=0,any=0;
  long long mask[8]={0};
  string line;
  while(getline(cin,line)){
    if(line.empty()) continue;
    vector<long long> t; t.reserve(20);
    size_t i=0; while(i<line.size()){ while(i<line.size() && isspace((unsigned char)line[i])) i++; if(i>=line.size())break; long long x=0; while(i<line.size() && !isspace((unsigned char)line[i])){x=x*10+(line[i]-'0');i++;} t.push_back(x);} 
    if((int)t.size()<2*q+8) continue;
    n++;
    long long A=t[1];
    long long a2=t[2],a3=t[3],p2,p3;
    if(q==4){p2=t[4];p3=t[5];}
    else if(q==5){p2=t[5];p3=t[6];}
    else {p2=t[6];p3=t[7];}
    long long aq = (q==4)?t[9]:(q==5?t[11]:t[13]);
    bool s3 = ((i128)3*(a3-p3) > (i128)(A-1)*a2 + (i128)(2*A+1)*p2 + 3*C2(A) + 3*C2(p2));
    bool s4=false,s5=false;
    if(q==4){
      s4 = ((i128)4*aq > (i128)(A-1)*(a3-p3) + 4*C3(A) + 4*M4(A,p2,p3));
    } else {
      long long a4,p4;
      if(q==5){a4=t[4];p4=t[7];} else {a4=t[4];p4=t[8];}
      s4 = ((i128)4*(a4-p4) > (i128)(A-1)*(a3-p3) + 4*C3(A) + 4*M4(A,p2,p3));
      if(q==5){ s5 = ((i128)5*aq > (i128)(A-1)*(a4-p4) + 5*M5(A,p2,p3,p4)); }
      else { long long a5=t[5],p5=t[9]; s5 = ((i128)5*(a5-p5) > (i128)(A-1)*(a4-p4) + 5*M5(A,p2,p3,p4)); }
    }
    if(s3)v3++; if(s4)v4++; if(s5)v5++;
    int m=(s3?1:0)|(s4?2:0)|(s5?4:0);
    if(m){any++;mask[m]++;}
  }
  printf("q=%d rows=%lld v3=%lld v4=%lld v5=%lld any=%lld mask",q,n,v3,v4,v5,any);
  for(int k=0;k<8;k++) if(mask[k]) printf(" %d:%lld",k,mask[k]);
  printf("\n");
}

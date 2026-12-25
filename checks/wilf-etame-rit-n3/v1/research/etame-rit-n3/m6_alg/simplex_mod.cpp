#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int d=argc>1?atoi(argv[1]):3;
  int m0=(d+1)*(d+2)*(d+3)/6;
  int mmax=argc>2?atoi(argv[2]):60;
  vector<array<int,3>> pts;
  for(int i=0;i<=d;i++)for(int j=0;j<=d-i;j++)for(int k=0;k<=d-i-j;k++)pts.push_back({i,j,k});
  int m=pts.size();
  for(int mm=m; mm<=mmax; mm++){
    vector<int> used(mm,0); int stamp=0; bool found=false; array<int,3> sol={};
    for(int a=0;a<mm && !found;a++)for(int b=0;b<mm && !found;b++)for(int c=0;c<mm;c++){
      ++stamp; bool ok=true;
      for(auto&p:pts){int r=(p[0]*a+p[1]*b+p[2]*c)%mm; if(used[r]==stamp){ok=false;break;} used[r]=stamp;}
      if(ok){found=true;sol={a,b,c};break;}
    }
    if(found){cout<<"d="<<d<<" m="<<m<<" first injective modulus="<<mm<<" sol="<<sol[0]<<","<<sol[1]<<","<<sol[2]<<endl; break;}
    else if(mm<=m+5) cout<<"d="<<d<<" m="<<m<<" mod "<<mm<<" no"<<endl;
  }
}

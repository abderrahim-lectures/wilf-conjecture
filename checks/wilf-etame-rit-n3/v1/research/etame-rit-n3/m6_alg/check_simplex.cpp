#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int dmax=argc>1?atoi(argv[1]):7;
  for(int d=2; d<=dmax; d++){
    int m=(d+1)*(d+2)*(d+3)/6;
    vector<array<int,3>> pts;
    for(int i=0;i<=d;i++)for(int j=0;j<=d-i;j++)for(int k=0;k<=d-i-j;k++)pts.push_back({i,j,k});
    vector<int> used(m,0); int stamp=0;
    bool found=false; array<int,3> sol={};
    auto t0=chrono::steady_clock::now();
    for(int a=0;a<m && !found;a++){
      for(int b=0;b<m && !found;b++){
        for(int c=0;c<m;c++){
          ++stamp; bool ok=true;
          for(auto &p:pts){
            int r=(p[0]*a+p[1]*b+p[2]*c)%m;
            if(used[r]==stamp){ok=false;break;}
            used[r]=stamp;
          }
          if(ok){found=true;sol={a,b,c};break;}
        }
      }
    }
    auto t1=chrono::steady_clock::now();
    cout<<"d="<<d<<" m="<<m<<" injectible="<<found;
    if(found) cout<<" sol="<<sol[0]<<","<<sol[1]<<","<<sol[2];
    cout<<" time="<<chrono::duration<double>(t1-t0).count()<<endl;
  }
}

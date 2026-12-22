#include <bits/stdc++.h>
using namespace std;
const int INF=1e9;
int main(){int q=8,m=34,rho=0,c=q*m; vector<int> gens={m,60,61};
 vector<int> d(m,INF); d[0]=0; priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> pq; pq.push({0,0});
 while(!pq.empty()){auto [dd,u]=pq.top();pq.pop(); if(dd!=d[u])continue; for(int g:gens){int v=(u+g)%m; int nd=dd+g; if(nd<d[v]&&nd<c+m){d[v]=nd;pq.push({nd,v});}}}
 for(int r=0;r<m;r++){int tail=c+((r-c%m+m)%m); if(tail<d[r])d[r]=tail;}
 auto inS=[&](int x){return x>=0 && d[x%m]<=x;};
 vector<int> P; for(int x=m;x<c+m;x++){if(!inS(x))continue; bool prim=true; for(int g:gens) if(x-g>=0&&inS(x-g)){prim=false;break;} if(prim)P.push_back(x);}
 cout<<"P size "<<P.size()<<" first "; for(int i=0;i<min(10,(int)P.size());i++)cout<<P[i]<<" ";cout<<"\n";
 vector<int> Pc; for(int p:P) if(p<c)Pc.push_back(p); cout<<"Pc "; for(int p:Pc)cout<<p<<" ";cout<<"\n";
}

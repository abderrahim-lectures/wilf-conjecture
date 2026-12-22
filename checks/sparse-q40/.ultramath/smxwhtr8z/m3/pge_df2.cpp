#include <bits/stdc++.h>
using namespace std;
void gen_parts_upto(int rem,int maxp, vector<int>& cur, vector<vector<int>>& out){ if(!cur.empty()) out.push_back(cur); for(int x=min(rem,maxp);x>=1;x--){cur.push_back(x);gen_parts_upto(rem-x,x,cur,out);cur.pop_back();} }
int main(int argc,char**argv){
    int q0=atoi(argv[1]),q1=atoi(argv[2]); int m=20;
    long long bestMargin=-999; tuple<int,int,int,int,int,long long> best;
    long long bad=0,checked=0;
    for(int q=q0;q<=q1;q++){
        for(int A=(q+5)/6; A<=(q+2)/3; A++){
            for(int A2=A; A2<=min(2*A+2,(q+1)/2); A2++){
                int a1=q-A,a2=q-A2;
                int Rmax=A+A2-1;
                if(a1+a2>2*q-1) continue;
                Rmax=min(Rmax,2*q-1-a1-a2);
                vector<vector<int>> parts; vector<int> cur;
                gen_parts_upto(Rmax,a2,cur,parts);
                parts.push_back({});
                for(auto&rest:parts){
                    vector<int> p=rest; p.push_back(a2); p.push_back(a1);
                    vector<int> cnt; // all occurrences
                    int D=accumulate(p.begin(),p.end(),0);
                    if(D>2*q-1) continue;
                    int h=p.size(); if(h>m-2) continue;
                    long long Pge=0;
                    for(size_t i=0;i<p.size();i++) for(size_t j=i+1;j<p.size();j++) if(p[i]+p[j]>=q-1) Pge++;
                    long long fl=(1LL*m*D)/(q+D);
                    checked++;
                    if(Pge>fl){ bad++; if(bad<10){cout<<"BAD q="<<q<<" A="<<A<<" A2="<<A2<<" D="<<D<<" fl="<<fl<<" Pge="<<Pge<<" p=";for(int x:p)cout<<x<<",";cout<<endl;} }
                    if(Pge-fl>bestMargin){ bestMargin=Pge-fl; best={q,A,A2,D,(int)Pge,fl}; }
                }
            }
        }
    }
    cout<<"checked="<<checked<<" bad="<<bad<<" bestMargin="<<bestMargin<<" best(q,A,A2,D,Pge,fl)="<<get<0>(best)<<","<<get<1>(best)<<","<<get<2>(best)<<","<<get<3>(best)<<","<<get<4>(best)<<","<<get<5>(best)<<endl;
}

#include <bits/stdc++.h>
using namespace std;
long long minW=LLONG_MAX; int bm,brho,bK; vector<int> bD; int ba2,ba3,bpq; long long cnt=0;
long long minmargin=LLONG_MAX; int mm2,mr2,mK2; vector<int> mD2; int mpq2;
void eval(int m,int rho,const vector<int>& D){
    int K=D.size();
    vector<int> two,three;
    for(int a:D)for(int b:D) if(a<=b) two.push_back(a+b);
    sort(two.begin(),two.end()); two.erase(unique(two.begin(),two.end()),two.end());
    for(int a:D)for(int b:D)for(int c:D){ if(a<=b&&b<=c) three.push_back(a+b+c); }
    sort(three.begin(),three.end()); three.erase(unique(three.begin(),three.end()),three.end());
    int a2=two.size(), a3=three.size();
    vector<int> mset; mset.push_back(m); for(int d:D) mset.push_back(m+d); sort(mset.begin(),mset.end());
    for(int x:two) if(binary_search(mset.begin(),mset.end(),x)) return;
    for(int x:three) if(binary_search(two.begin(),two.end(),x)||binary_search(mset.begin(),mset.end(),x)) return;
    if(binary_search(D.begin(),D.end(),m-rho-1)) return;
    long long p4 = m-1-K-a2-a3;
    long long L = 4+3*K+a2;
    long long e = K+1+p4;
    long long W = e*L - (4LL*m-rho);
    cnt++;
    if(W<minW){ minW=W; bm=m;brho=rho;bK=K;bD=D;ba2=a2;ba3=a3;bpq=p4; }
    long long margin = p4 - (3LL*K-3);
    if(margin<minmargin){ minmargin=margin; mm2=m;mr2=rho;mK2=K;mD2=D;mpq2=p4; }
}
void rec(int m,int rho,int B0,int start,int K,vector<int>& D){
    if((int)D.size()==K){ eval(m,rho,D); return; }
    int need=K-D.size();
    for(int v=start; v<=B0-need+1; v++){ D.push_back(v); rec(m,rho,B0,v+1,K,D); D.pop_back(); }
}
int main(int argc,char**argv){
    int M=argc>1?atoi(argv[1]):40, Kmax=argc>2?atoi(argv[2]):4;
    for(int m=4;m<=M;m++) for(int rho=0;rho<m;rho++){
        int Mv=m-rho;
        int A0=(Mv+2)/2; // ceil((Mv+1)/2)
        int B0=min(Mv-1,(2*m-rho-1)/3);
        B0=min(B0,(2*m-rho-1)/2);
        if(B0<A0) continue;
        for(int K=1;K<=Kmax&&K<=B0-A0+1;K++){ vector<int> D; rec(m,rho,B0,A0,K,D); }
    }
    cout<<"cnt="<<cnt<<" minW="<<minW<<" m="<<bm<<" rho="<<brho<<" K="<<bK<<" a2="<<ba2<<" a3="<<ba3<<" pq="<<bpq<<" D=";
    for(int x:bD)cout<<x<<","; cout<<"\n";
    cout<<"min (pq-(3K-3))="<<minmargin<<" m="<<mm2<<" rho="<<mr2<<" K="<<mK2<<" pq="<<mpq2<<" D=";
    for(int x:mD2)cout<<x<<","; cout<<"\n";
}

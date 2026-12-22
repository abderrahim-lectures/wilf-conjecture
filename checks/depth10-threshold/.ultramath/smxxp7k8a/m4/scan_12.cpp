#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int main(int argc,char**argv){
    int q=atoi(argv[1]); int D=atoi(argv[2]); int n=3;
    ll best=LLONG_MAX; int bA=0,bW1=0,bW2=0;
    for(int A=0;A<D;A++){
        int lo1=D+1, hi1=2*D-A-1;
        int lo2=2*D-A, hi2=3*D-A-1;
        lo2=max(lo2,1); hi2=min(hi2,q*D-1);
        for(int W1=lo1; W1<=hi1; W1++){
            for(int W2=lo2; W2<=hi2; W2++){
                int Lp=1; // u1=1,u2=2
                ll val=(ll)n*(n-1)*(q-1)-(ll)n*Lp;
                for(int r=2;r<=q;r++){
                    for(int a=0;a<=r;a++){
                        int b=r-a;
                        int J=(a*W1+b*W2+A)/D;
                        if(J<=q&&J>=2) val += n*(q-J)-q;
                    }
                }
                if(val<best){best=val;bA=A;bW1=W1;bW2=W2;}
            }
        }
    }
    cout<<"q="<<q<<" prof=1,2 D="<<D<<" best="<<best<<" A="<<bA<<" W="<<bW1<<","<<bW2<<"\n";
}

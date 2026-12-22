#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int main(int argc,char**argv){
    int q=atoi(argv[1]); int D=atoi(argv[2]); int noscan=argc>3?atoi(argv[3]):0;
    int n=3;
    ll best=LLONG_MAX; int bA=0,bW1=0,bW2=0;
    // precompute c[J]
    for(int A=0;A<D;A++){
        for(int W1=D+1; W1<q*D; W1++){
            int u1=(W1+A)/D; if(u1<1||u1>q-1) continue;
            if(u1==1 && W1<=D) continue;
            for(int W2=W1; W2<q*D; W2++){
                int u2=(W2+A)/D; if(u2<1||u2>q-1) continue;
                if(u2==1 && W2<=D) continue;
                int Lp=(u1-1)+(u2-1);
                ll val=(ll)n*(n-1)*(q-1)-(ll)n*Lp;
                // multisets a,b counts with total r, sum = a*W1+b*W2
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
    cout<<"q="<<q<<" D="<<D<<" best="<<best<<" A="<<bA<<" W1="<<bW1<<" W2="<<bW2<<"\n";
}

#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
    int D=atoi(argv[1]);
    for(int q=10;q<=45;q++){
        long long best=LLONG_MAX; int ba=0,bd=0;
        int n=3;
        vector<long long> Br(q+1);
        for(int r=2;r<=q;r++) Br[r]=(long long)(r+1)*(r+2)/2; // C(n+r-2,r)=C(r+1,r)=r+1? wait n=3: C(r+1,r)=r+1
        // fix Br
        for(int r=2;r<=q;r++) Br[r]=r+1;
        for(int a=0;a<D;a++){
            for(int d=0;d<D;d++){
                long long mun=2LL*D-a+d;
                long long obj=6LL*(q-2);
                for(int r=2;r<=q;r++){
                    int j=(mun*r+a)/D;
                    if(j<=q) obj += (long long)(3*(q-j)-q)*Br[r];
                }
                if(obj<best){best=obj;ba=a;bd=d;}
            }
        }
        // family B
        int k=q/2; long long fb=6LL*(q-2);
        for(int r=2;r<=q;r++){ int j=r+1+r/k; if(j<=q) fb+=(long long)(3*(q-j)-q)*(r+1);}
        long long fa=3-q*(q+1)/2;
        cout<<q<<" best "<<best<<" at a="<<ba<<" d="<<bd<<" frac "<<(double)ba/D<<","<<(double)bd/D<<" A "<<fa<<" B "<<fb<<"\n";
    }
}

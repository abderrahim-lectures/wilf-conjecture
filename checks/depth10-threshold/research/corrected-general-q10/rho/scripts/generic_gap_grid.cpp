#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll comb_small(int N,int K){ if(K<0||K>N)return 0; K=min(K,N-K); __int128 r=1; for(int i=1;i<=K;i++) r=r*(N-K+i)/i; return (ll)r; }
ll Kval(int q,int n){ return 1LL*n*(n-1)*(q-1)+comb_small(n+q-2,q-1)-1LL*n*n; }

ll gap_b2(int q,int n,int G,int i1,int i2){
    // u1=i1/G, u2=i2/G (perturb +eps => floor((a*i1+b*i2)/G) with exact integer multiples treated as one less)
    int b=n-1;
    ll S=Kval(q,n);
    for(int r=2;r<=q;r++){
        for(int a=0;a<=r;a++){
            int num=a*i1+(r-a)*i2;
            // perturb u by + 1e-7/G? adding tiny eps makes integer num/G -> floor stays num/G if noninteger; if exact multiple G, floor=(num/G) but perturb makes still? +eps*G<1, if num%G==0, (num+eps)/G floor=num/G (same). no change. Fine.
            int fl=num/G;
            int j=r+fl;
            if(j<=q) S += (n*(q-j)-q);
        }
    }
    return S;
}
int main(int argc,char**argv){
    int n=atoi(argv[1]); int QMAX=atoi(argv[2]); int G=atoi(argv[3]);
    int b=n-1;
    for(int q=10;q<=QMAX;q++){
        ll best=1e18; int bi=0,bk=0;
        if(b==2){
            for(int i=1;i<G;i++) for(int k=i+1;k<G;k++){
                ll S=gap_b2(q,n,G,i,k);
                if(S<best){best=S;bi=i;bk=k;}
            }
        } else if(b==3){
            // triple loop expensive; G<=30
            for(int i=1;i<G;i++) for(int k=i+1;k<G;k++) for(int l=k+1;l<G;l++){
                ll S=Kval(q,n);
                for(int r=2;r<=q;r++){
                    for(int a=0;a<=r;a++) for(int c=0;c<=r-a;c++){
                        int d=r-a-c;
                        int num=a*i+c*k+d*l; int j=r+num/G;
                        if(j<=q) S += (n*(q-j)-q);
                    }
                }
                if(S<best){best=S;bi=i;bk=k;}
            }
        }
        cout<<"n="<<n<<" q="<<q<<" best="<<best<<" u=("<<bi<<","<<bk<<")/"<<G<<endl;
    }
}

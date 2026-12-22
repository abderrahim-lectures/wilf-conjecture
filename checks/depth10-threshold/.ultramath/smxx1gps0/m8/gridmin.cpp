#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
    int q = argc>1? atoi(argv[1]):10;
    int N = argc>2? atoi(argv[2]):100;
    long long best = LLONG_MAX;
    double bal=0,bep=0,bet=0;
    int bcnt=0;
    for(int ia=0; ia<N; ia++){
        double alpha = (ia+0.5)/N;
        for(int ie=0; ie<N; ie++){
            double eps = (ie+0.5)/N;
            for(int it=0; it<N; it++){
                double eta = (it+0.5)/N;
                long long tot = 3*2*(q-1) - 3*2;
                int cnt=0;
                for(int r=2; r<=q; r++){
                    for(int i=0;i<=r;i++){
                        double x = r*(2-alpha+eta)+alpha+i*(eps-eta);
                        int j = (int)floor(x + 1e-12);
                        if(j<=q){ tot += 3*(q-j)-q; cnt++; }
                    }
                }
                if(tot<best){ best=tot; bal=alpha;bep=eps;bet=eta;bcnt=cnt; }
            }
        }
    }
    cout<<"q="<<q<<" N="<<N<<" best="<<best<<" at alpha="<<bal<<" eps="<<bep<<" eta="<<bet<<" cnt="<<bcnt<<"\n";
}

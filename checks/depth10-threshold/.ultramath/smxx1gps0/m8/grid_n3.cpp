#include <bits/stdc++.h>
using namespace std;
// generic offset model for n=3 profile with B levels u<=v, u or v can be 1
// level of multiset with i copies of u and r-i copies of v: floor(i*u+(r-i)*v - (r-1)*alpha + i*e1 + (r-i)*e2)
// base = 6(q-1) - 3*Lp,  Lp = max(0,u-1)+max(0,v-1) (p1>=1: if u=1 then p1=2 else p1=1,p_u,p_v)
// if u==v, Lp=(u-1)*2; profile p_u=2.
int main(int argc,char**argv){
    int q = argc>1? atoi(argv[1]):10;
    int N = argc>2? atoi(argv[2]):40;
    long long globalbest=LLONG_MAX; int bu=0,bv=0;
    double bal=0,b1=0,b2=0;
    for(int u=1; u<=q-1; u++) for(int v=u; v<=q-1; v++){
        if(u==1 && v==1) continue;
        int Lp = (u==1? 1 : (u-1)) + (v==1? 0 : (v-1));
        if(u==1 && v==1) Lp=0;
        // careful: p1 = 3 if concentrated; else p1 = 1 + [u==1] + [v==1] (if u<v)
        // Lp = sum (j-1) p_j. If u<v: p1=1+[u==1]+[v==1], p_u=(u>1), p_v=(v>1). Lp = (u>1)(u-1)+(v>1)(v-1).
        Lp = (u>1?(u-1):0) + (v>1?(v-1):0);
        long long base = 6*(q-1) - 3*Lp;
        long long best=LLONG_MAX; double ba=0,be1=0,be2=0;
        for(int ia=0; ia<N; ia++){
            double alpha=(ia+0.5)/N;
            for(int i1=0;i1<N;i1++){
                double e1=(i1+0.5)/N;
                if(u==1 && e1<=alpha+1e-15) continue;
                for(int i2=0;i2<N;i2++){
                    double e2=(i2+0.5)/N;
                    if(v==1 && e2<=alpha+1e-15) continue;
                    if(u==v && i2<i1) continue;
                    long long tot=base;
                    for(int r=2;r<=q+2;r++){
                        bool any=false;
                        for(int i=0;i<=r;i++){
                            double x = i*u + (double)(r-i)*v - (r-1)*alpha + i*e1 + (r-i)*e2;
                            int j=(int)floor(x+1e-12);
                            if(j<=q && j>=2){ tot += 2*q-3*j; any=true; }
                        }
                        if(!any){} 
                    }
                    if(tot<best){ best=tot; ba=alpha;be1=e1;be2=e2;}
                }
            }
        }
        if(best<globalbest){globalbest=best;bu=u;bv=v;bal=ba;b1=be1;b2=be2;}
        // print all profiles with small best
        if(best < -20) cout<<"q="<<q<<" (u,v)=("<<u<<","<<v<<") Lp="<<Lp<<" best="<<best<<" alpha="<<ba<<" e="<<be1<<","<<be2<<"\n";
    }
    cout<<"GLOBAL q="<<q<<" best="<<globalbest<<" at u,v="<<bu<<","<<bv<<" alpha="<<bal<<" e="<<b1<<","<<b2<<"\n";
}

#include "semigroup2.hpp"
int main(int argc,char**argv){
    int mmax=atoi(argv[1]); int ntar=argc>2?atoi(argv[2]):3;
    map<pair<int,int>, tuple<ll,vector<int>,int>> best; // (q,n) -> (W0r, gens, rho)
    for(int m=3;m<=mmax;m++){
        for(int rho=0;rho<m;rho++){
            for(int q=2;q<=12;q++){
                int c=q*m-rho;
                if(ntar==3){
                    for(int d1=0;d1<m;d1++){
                        int a=2*m-rho+d1; if(a<=m||a>=c) continue;
                        for(int d2=d1+1;d2<m;d2++){
                            int b=2*m-rho+d2; if(b<=m||b>=c) continue;
                            auto S=invariants_fast({m,a,b},c);
                            if(S.q!=q||S.n!=3||S.Lp<1) continue;
                            auto key=make_pair(S.q,S.n);
                            auto it=best.find(key);
                            if(it==best.end() || S.W0r < get<0>(it->second)){
                                best[key]={S.W0r,{m,a,b},rho};
                            }
                        }
                    }
                } else if(ntar==4){
                    for(int d1=0;d1<m;d1++){
                        int a=2*m-rho+d1; if(a<=m||a>=c) continue;
                        for(int d2=d1+1;d2<m;d2++){
                            int b=2*m-rho+d2; if(b<=m||b>=c) continue;
                            for(int d3=d2+1;d3<m;d3++){
                                int d=2*m-rho+d3; if(d<=m||d>=c) continue;
                                auto S=invariants_fast({m,a,b,d},c);
                                if(S.q!=q||S.n!=4||S.Lp<1) continue;
                                auto key=make_pair(S.q,S.n);
                                auto it=best.find(key);
                                if(it==best.end() || S.W0r < get<0>(it->second)){
                                    best[key]={S.W0r,{m,a,b,d},rho};
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for(auto& [key,val]: best){
        auto [q,n]=key; auto [w,gens,rho]=val;
        cout<<"q="<<q<<" n="<<n<<" minW0r="<<w<<" rho="<<rho<<" gens=";
        for(int g:gens) cout<<g<<","; cout<<"\n";
    }
}

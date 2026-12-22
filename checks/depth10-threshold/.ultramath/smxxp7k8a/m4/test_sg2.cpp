#include "semigroup2.hpp"
int main(){
    vector<pair<vector<int>,int>> tests={{{24,76,79,81},220},{{88,91,98},795},{{106,112,117},1065},{{126,133,138},1393},{{21,23},233}};
    for(auto& [g,c]:tests){
        auto S=invariants_fast(g,c);
        cout<<S.m<<" c="<<S.c<<" q="<<S.q<<" n="<<S.n<<" rho="<<S.rho<<" W0r="<<S.W0r<<" Lp="<<S.Lp<<" p=";
        for(int x:S.p) cout<<x<<","; cout<<"\n";
    }
    // speed test random m=300 q=10
    mt19937 rng(1);
    auto t0=chrono::steady_clock::now();
    int cnt=0;
    for(int it=0; it<2000; it++){
        int m=100+rng()%400;
        int rho=rng()%m;
        int d1=rng()%m, d2=rng()%m; if(d1==d2) d2=(d2+1)%m;
        int q=10; int c=q*m-rho;
        int a=2*m-rho+d1, b=2*m-rho+d2;
        if(a>=c||b>=c) continue;
        auto S=invariants_fast({m,a,b},c);
        cnt++;
    }
    auto t1=chrono::steady_clock::now();
    cout<<"time "<<chrono::duration<double>(t1-t0).count()<<" for "<<cnt<<"\n";
}

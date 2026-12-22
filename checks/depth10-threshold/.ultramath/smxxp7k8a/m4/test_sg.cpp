#include "semigroup.hpp"
int main(){
    vector<pair<vector<int>,int>> tests={{{24,76,79,81},220},{{88,91,98},795},{{106,112,117},1065},{{126,133,138},1393},{{21,23},233}};
    for(auto& [g,c]:tests){
        auto S=invariants_gens_tail(g,c);
        cout<<S.m<<" c="<<S.c<<" q="<<S.q<<" n="<<S.n<<" rho="<<S.rho<<" W0r="<<S.W0r<<" Lp="<<S.Lp<<" p=";
        for(int x:S.p) cout<<x<<","; cout<<"\n";
    }
}

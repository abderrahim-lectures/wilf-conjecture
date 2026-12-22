#include <bits/stdc++.h>
using namespace std;

long long minW0=LLONG_MAX;
int best_m,best_rho,best_K; vector<int> best_Delta; int best_a3,best_a4;
long long cnt, negcnt;

void eval(int m, int rho, const vector<int>& D) {
    int K = D.size();
    vector<int> two; two.reserve(K*K);
    for (int a : D) for (int b : D) if (a<=b) two.push_back(a+b);
    sort(two.begin(), two.end()); two.erase(unique(two.begin(), two.end()), two.end());
    // mset = {m} U {m+d}
    vector<int> mset; mset.push_back(m);
    for (int d : D) mset.push_back(m+d);
    sort(mset.begin(), mset.end());
    vector<int> Sig;
    for (int s : two) if (!binary_search(mset.begin(), mset.end(), s)) Sig.push_back(s);
    int a3 = Sig.size();
    vector<int> T;
    for (int d : D) for (int s : Sig) {
        int tau = d+s;
        if (tau >= m-rho && tau < 2*m-rho &&
            !binary_search(two.begin(), two.end(), tau) &&
            !binary_search(mset.begin(), mset.end(), tau)) T.push_back(tau);
    }
    sort(T.begin(), T.end()); T.erase(unique(T.begin(), T.end()), T.end());
    int a4 = T.size();
    long long W0 = (long long)rho + 3LL*K*(K+1) + (long long)(K-3)*a3 - 4LL*a4;
    cnt++;
    if (W0 < 0) negcnt++;
    if (W0 < minW0 || (W0==minW0 && a4>best_a4)) {
        minW0 = W0; best_m=m; best_rho=rho; best_K=K; best_Delta=D; best_a3=a3; best_a4=a4;
    }
}

void rec(int m, int K, int start, vector<int>& D) {
    if ((int)D.size()==K) {
        int alpha=D[0], beta=D[K-1];
        if (2*beta < m+alpha) return;
        if (beta > m-2) return;
        for (int rho=0; rho<=m-2-beta; rho++) eval(m,rho,D);
        return;
    }
    int need = K - (int)D.size();
    for (int v=start; v<=m-1-need+1; v++) {
        // beta bound and region B pruning not easy; just go
        D.push_back(v);
        rec(m,K,v+1,D);
        D.pop_back();
    }
}

int main(int argc,char**argv){
    int M = argc>1? atoi(argv[1]):40;
    int Kmax = argc>2? atoi(argv[2]):4;
    for (int m=4; m<=M; m++) {
        for (int K=2; K<=Kmax; K++) {
            vector<int> D;
            // alpha from ceil(m/2) .. m-1
            int lo=(m+1)/2;
            for (int a=lo; a<=m-K; a++) {
                D.push_back(a);
                rec(m,K,a+1,D);
                D.pop_back();
            }
        }
    }
    cout << "cnt="<<cnt<<" neg="<<negcnt<<" minW0="<<minW0<<" m="<<best_m<<" rho="<<best_rho<<" K="<<best_K<<" a3="<<best_a3<<" a4="<<best_a4<<" Delta=";
    for (int x: best_Delta) cout<<x<<",";
    cout<<"\n";
}

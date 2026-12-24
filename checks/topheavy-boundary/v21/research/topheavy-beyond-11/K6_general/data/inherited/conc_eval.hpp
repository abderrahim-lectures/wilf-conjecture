// Exact evaluator for depth-4 concentrated numerical semigroups.
// S = <m> U {m+d : d in Delta} U [4m-rho, infinity), c=4m-rho, tau=m-rho.
// All arithmetic exact integers.
#pragma once
#include <vector>
#include <algorithm>
#include <array>
using namespace std;

struct ConcResult {
    int m, rho, K;
    int alpha2, alpha3, alpha4; // lev==2,3,4
    int p4;                     // lev>4 (top primitives)
    int d4;
    long long L, W0, W, e, n;
    bool conductor_ok;
    vector<int> lev;
};

// Delta must be sorted strictly increasing, in [1,m-rho).
inline ConcResult eval_conc(int m, int rho, const vector<int>& Delta) {
    int K = (int)Delta.size();
    const unsigned char INF = 99;
    vector<unsigned char> lev(m, INF);
    lev[rho % m] = 0; // element 0
    // enumerate multiset sums of size 1..4
    for (int i = 0; i < K; ++i) {
        int s = Delta[i];
        int t = (s + rho) / m;
        int j = 1 + t;
        if (j <= 4) { int idx = (s + rho) % m; if (j < lev[idx]) lev[idx] = (unsigned char)j; }
    }
    for (int i = 0; i < K; ++i) for (int j2 = i; j2 < K; ++j2) {
        int s = Delta[i] + Delta[j2];
        int t = (s + rho) / m;
        int j = 2 + t;
        if (j <= 4) { int idx = (s + rho) % m; if (j < lev[idx]) lev[idx] = (unsigned char)j; }
    }
    for (int i = 0; i < K; ++i) for (int j2 = i; j2 < K; ++j2) for (int l = j2; l < K; ++l) {
        int s = Delta[i] + Delta[j2] + Delta[l];
        int t = (s + rho) / m;
        int j = 3 + t;
        if (j <= 4) { int idx = (s + rho) % m; if (j < lev[idx]) lev[idx] = (unsigned char)j; }
    }
    for (int i = 0; i < K; ++i) for (int j2 = i; j2 < K; ++j2) for (int l = j2; l < K; ++l) for (int q = l; q < K; ++q) {
        int s = Delta[i] + Delta[j2] + Delta[l] + Delta[q];
        int t = (s + rho) / m;
        int j = 4 + t;
        if (j <= 4) { int idx = (s + rho) % m; if (j < lev[idx]) lev[idx] = (unsigned char)j; }
    }
    bool cond = (lev[m-1] > 3); // c-1 = 4m-rho-1 not in S
    int a2=0,a3=0,a4=0,p4=0;
    for (int r = 0; r < m; ++r) {
        int j = lev[r];
        if (j == 2) a2++;
        else if (j == 3) a3++;
        else if (j == 4) a4++;
        else if (j > 4) p4++;
    }
    int d4 = m - p4;
    long long L = 4 + 3LL*K + 2LL*a2 + a3;
    long long n = K + 1;
    long long W0 = 3LL*K*(K+1) + (2LL*K-2)*a2 + (K-3LL)*a3 - 4LL*a4 + rho;
    long long e = n + p4;
    long long W = e*L - (4LL*m - rho);
    ConcResult res;
    res.m=m; res.rho=rho; res.K=K; res.alpha2=a2; res.alpha3=a3; res.alpha4=a4;
    res.p4=p4; res.d4=d4; res.L=L; res.W0=W0; res.W=W; res.e=e; res.n=n;
    res.conductor_ok=cond; res.lev.assign(lev.begin(),lev.end());
    return res;
}

inline long long W0_formula(int K, int rho, int a2, int a3, int a4) {
    return 3LL*K*(K+1) + (2LL*K-2)*a2 + (K-3LL)*a3 - 4LL*a4 + rho;
}

// Independent exact Kunz enumeration for audit (m3, swarm smxx1gps0).
// Enumerates all Kunz vectors x[1..m-1] with 1<=x_i<=Qmax satisfying the
// exact Kunz inequalities, computes invariants directly from the definition
// of the Apéry set, and reports per-(q,n) exact minima over m<=Mmax.
//
// Compile: g++ -O3 -std=c++17 enum_indep.cpp -o enum_indep
// Run:     ./enum_indep 10 10 12
#include <bits/stdc++.h>
using namespace std;
using ll = long long;

struct Stat {
    ll cnt = 0, cnt_conc = 0;
    ll minW0rAll = LLONG_MAX, minW0rNon = LLONG_MAX, minW0rConc = LLONG_MAX;
    ll minW0All = LLONG_MAX, minW0Non = LLONG_MAX, minW0Conc = LLONG_MAX;
    ll minLpAll = LLONG_MAX, minLpNon = LLONG_MAX, minLpConc = LLONG_MAX;
    ll minShiftAll = LLONG_MAX, minShiftNon = LLONG_MAX, minShiftConc = LLONG_MAX;
    int mW0rAll=0, mW0rNon=0, mW0rConc=0, rhoW0rNon=0, rhoW0rConc=0, rhoW0rAll=0;
    vector<int> pNon, pConc;
};

int Qmin, Qmax;

void run_m(int M, map<pair<int,int>, Stat>& st) {
    vector<int> k(M, 0);
    vector<int> w(M);
    vector<char> inX(1);
    function<void(int)> rec = [&](int i) {
        if (i == M) {
            int q = 0;
            for (int r = 1; r < M; ++r) q = max(q, k[r]);
            if (q < Qmin || q > Qmax) return;
            int imax = 0;
            for (int r = 1; r < M; ++r) if (k[r] == q) imax = max(imax, r);
            int rho = M - 1 - imax;
            int c = q * M - rho;
            int lim = c + M;
            for (int r = 1; r < M; ++r) w[r] = r + M * k[r];
            if ((int)inX.size() < lim + 1) inX.assign(lim + 1, 0);
            else fill(inX.begin(), inX.end(), 0);
            for (int r = 1; r < M; ++r) inX[w[r]] = 1;
            // decomposable Apéry residues: w[r] = w[a]+w[b] (a,b>=1, a<=b)
            unsigned dec = 0;
            for (int a = 1; a < M; ++a) {
                for (int b = a; b < M; ++b) {
                    int s = w[a] + w[b];
                    if (s <= lim && inX[s]) {
                        int r = s % M;
                        if (r > 0 && w[r] == s) dec |= (1u << r);
                    }
                }
            }
            // P = {m} union non-decomposable w[r]; profile levels
            int n = 1, pq = 0;   // m itself is always primitive and < c
            int pj[32] = {0};
            pj[1] += 1;          // m lies in level 1 since (m+rho)/m = 1
            for (int r = 1; r < M; ++r) {
                if (!(dec & (1u << r))) {
                    int pp = w[r];
                    if (pp < c) {
                        ++n;
                        int lvl = (pp + rho) / M;
                        if (lvl >= 1 && lvl <= q) pj[lvl]++;
                    } else ++pq;
                }
            }
            if (n < 1) return;
            ll genus = 0;
            for (int r = 1; r < M; ++r) genus += k[r];
            ll L = c - genus;
            ll W0r = 1LL * n * L - 1LL * q * (M - pq);
            ll W0 = W0r + rho;
            ll Lp = 0;
            for (int j = 1; j < q; ++j) Lp += 1LL * (j - 1) * pj[j];
            ll shift = W0r + 1LL * n * Lp;
            bool conc = (Lp == 0);
            auto &s = st[{q, n}];
            s.cnt++;
            if (W0r < s.minW0rAll) { s.minW0rAll = W0r; s.mW0rAll = M; s.rhoW0rAll = rho; }
            s.minW0All = min(s.minW0All, W0);
            s.minLpAll = min(s.minLpAll, Lp);
            s.minShiftAll = min(s.minShiftAll, shift);
            if (conc) {
                s.cnt_conc++;
                if (W0r < s.minW0rConc) {
                    s.minW0rConc = W0r; s.mW0rConc = M; s.rhoW0rConc = rho;
                    s.pConc.assign(pj + 1, pj + q);
                }
                s.minW0Conc = min(s.minW0Conc, W0);
                s.minLpConc = min(s.minLpConc, Lp);
                s.minShiftConc = min(s.minShiftConc, shift);
            } else {
                if (W0r < s.minW0rNon) {
                    s.minW0rNon = W0r; s.mW0rNon = M; s.rhoW0rNon = rho;
                    s.pNon.assign(pj + 1, pj + q);
                }
                s.minW0Non = min(s.minW0Non, W0);
                s.minLpNon = min(s.minLpNon, Lp);
                s.minShiftNon = min(s.minShiftNon, shift);
            }
            return;
        }
        for (int v = 1; v <= Qmax; ++v) {
            k[i] = v;
            bool ok = true;
            for (int a = 1; a <= i / 2; ++a)
                if (k[a] + k[i - a] < v) { ok = false; break; }
            if (ok)
                for (int a = 1; a <= i; ++a)
                    if (a + i >= M && k[a] + k[i] + 1 < k[a + i - M]) {
                        ok = false; break;
                    }
            if (ok) rec(i + 1);
        }
        k[i] = 0;
    };
    rec(1);
}

int main(int argc, char** argv) {
    int Mmax = argc > 1 ? atoi(argv[1]) : 10;
    Qmin = argc > 2 ? atoi(argv[2]) : 10;
    Qmax = argc > 3 ? atoi(argv[3]) : 12;
    map<pair<int,int>, Stat> st;
    auto t0 = chrono::steady_clock::now();
    for (int M = 2; M <= Mmax; ++M) run_m(M, st);
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "# independent enum m=2.." << Mmax << ", q=" << Qmin << ".." << Qmax
         << ", seconds=" << fixed << setprecision(2) << sec << "\n";
    for (auto &it : st) {
        auto [q, n] = it.first; auto &s = it.second;
        auto show = [](ll v){ return v == LLONG_MAX ? string("NONE") : to_string(v); };
        cout << "ROW q=" << q << " n=" << n << " cnt=" << s.cnt
             << " cnt_conc=" << s.cnt_conc
             << " minW0rAll=" << s.minW0rAll
             << " minW0rNon=" << show(s.minW0rNon)
             << " minW0rConc=" << show(s.minW0rConc)
             << " minW0All=" << s.minW0All
             << " minW0Non=" << show(s.minW0Non)
             << " minW0Conc=" << show(s.minW0Conc)
             << " minLpAll=" << s.minLpAll
             << " minLpNon=" << show(s.minLpNon)
             << " minLpConc=" << show(s.minLpConc)
             << " minShiftAll=" << s.minShiftAll
             << " minShiftNon=" << show(s.minShiftNon)
             << " minShiftConc=" << show(s.minShiftConc)
             << " mW0rAll=" << s.mW0rAll << " mW0rNon=" << s.mW0rNon
             << " rhoW0rNon=" << s.rhoW0rNon
             << " pNon=";
        for (int x : s.pNon) cout << x << ",";
        cout << " pConc=";
        for (int x : s.pConc) cout << x << ",";
        cout << "\n";
    }
    return 0;
}

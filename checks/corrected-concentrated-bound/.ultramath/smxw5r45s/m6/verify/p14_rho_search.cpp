// Independent exhaustive search for the minimal rho in the saturated P14
// family at q=14, n=4: B={m+t1,m+t2,m+t3}, 0<t1<t2<t3<m-rho,
// degrees r=2..6 at level r+1, r=7..12 at level r+2, all 454 nonzero
// multiset sums distinct mod m (residue 0 allowed here: superset search).
#include <bits/stdc++.h>
using namespace std;

static inline int ceildiv(int a, int b) { return (a + b - 1) / b; }

int main(int argc, char** argv) {
    int rho_max = argc > 1 ? atoi(argv[1]) : 913;
    int m_min = 455;
    int found_rho = -1, found_m = -1;
    array<int,3> found_t{};
    vector<int> seen; seen.assign(30000, 0);
    int stamp = 0;
    long long checked_triples = 0, checked_pairs = 0;
    for (int rho = 0; rho <= rho_max; ++rho) {
        // necessary bound from L>= (2m-rho)/7, U<= (3m-rho-1)/12, U-L>=2:
        // 5*rho >= 3*m + 175  (derived in report); use m <= floor((5rho-175)/3)
        int m_hi = (5 * rho - 175) / 3;
        if (m_hi < m_min) continue;
        for (int m = m_min; m <= m_hi; ++m) {
            if (rho > m - 1) continue;
            int L = 1, U = m - rho - 1;
            for (int r = 2; r <= 6; ++r) {
                L = max(L, ceildiv(m - rho, r));
                U = min(U, (2 * m - rho - 1) / r);
            }
            for (int r = 7; r <= 12; ++r) {
                L = max(L, ceildiv(2 * m - rho, r));
                U = min(U, (3 * m - rho - 1) / r);
            }
            if (L < 1) L = 1;
            if (U > m - rho - 1) U = m - rho - 1;
            if (U - L < 2) continue;
            ++checked_pairs;
            for (int t1 = L; t1 <= U - 2; ++t1)
            for (int t2 = t1 + 1; t2 <= U - 1; ++t2)
            for (int t3 = t2 + 1; t3 <= U; ++t3) {
                ++checked_triples;
                if (++stamp >= 1000000000) { fill(seen.begin(), seen.end(), 0); stamp = 1; }
                int st = stamp;
                bool ok = true;
                int t[3] = {t1, t2, t3};
                for (int r = 1; r <= 12 && ok; ++r) {
                    // recursive multiset sums of degree r
                    function<void(int,int,int)> rec = [&](int start, int left, int sum) {
                        if (!ok) return;
                        if (left == 0) {
                            int res = sum % m;
                            if (seen[res] == st) { ok = false; return; }
                            seen[res] = st;
                            return;
                        }
                        for (int i = start; i < 3; ++i) {
                            rec(i, left - 1, sum + t[i]);
                        }
                    };
                    rec(0, r, 0);
                }
                if (ok) {
                    cout << "FOUND rho=" << rho << " m=" << m
                         << " t=" << t1 << "," << t2 << "," << t3 << "\n";
                    found_rho = rho; found_m = m; found_t = {t1, t2, t3};
                    goto done;
                }
            }
        }
    }
done:
    if (found_rho < 0) cout << "NONE up to rho=" << rho_max << "\n";
    cerr << "checked_pairs=" << checked_pairs << " checked_triples=" << checked_triples << "\n";
    return 0;
}

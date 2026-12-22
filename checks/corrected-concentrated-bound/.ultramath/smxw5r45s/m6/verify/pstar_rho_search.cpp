// Independent exhaustive verification of the minimal rho for the saturated
// P* = (2,2,2,2,3,3,3,3,3,13,13) strong-form family at q=12, n=5.
//
// Model: B = {m+t_i : i=0..3}, t_i = L + d_i, 0=d0<d1<d2<d3=delta.
// Saturation of P* means every r-multiset sum (r=2..5) has level r+1 and
// every r-multiset sum (r=6..10) has level r+2.  All 1000 multiset sums
// (r=1..10) must have distinct nonzero residues mod m.
// We search from first principles (only the necessary saturation inequalities
// and residue distinctness), generating the admissible offset quadruples
// ourselves up to diameter 80.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;

struct Quad { array<int,4> d; int diam; };

static bool quad_ok(const array<int,4>& d) {
    // distinct multiset sums for r=1..10
    for (int r = 1; r <= 10; ++r) {
        vector<int> sums;
        for (int n0 = 0; n0 <= r; ++n0)
            for (int n1 = 0; n1 <= r - n0; ++n1)
                for (int n2 = 0; n2 <= r - n0 - n1; ++n2) {
                    int n3 = r - n0 - n1 - n2;
                    sums.push_back(n0*d[0] + n1*d[1] + n2*d[2] + n3*d[3]);
                }
        sort(sums.begin(), sums.end());
        for (size_t i = 1; i < sums.size(); ++i)
            if (sums[i] == sums[i-1]) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    int rho_start = argc > 1 ? atoi(argv[1]) : 1;
    int rho_end = argc > 2 ? atoi(argv[2]) : 3074;
    int Cmax = argc > 3 ? atoi(argv[3]) : 80;
    vector<Quad> quads;
    for (int c = 1; c <= Cmax; ++c)
        for (int b = 1; b < c; ++b)
            for (int a = 1; a < b; ++a) {
                array<int,4> d{0, a, b, c};
                if (quad_ok(d)) quads.push_back({d, c});
            }
    sort(quads.begin(), quads.end(), [](const Quad& A, const Quad& B){ return A.diam < B.diam; });
    cerr << "generated " << quads.size() << " admissible quadruples up to diameter " << Cmax << "\n";
    vector<int> seen;
    int maxm = 2 * rho_end + 1000;
    seen.assign(maxm + 10, 0);
    int stamp = 0;
    vector<int> offs; offs.reserve(300);
    for (int rho = rho_start; rho <= rho_end; ++rho) {
        // valid necessary bounds: m > (5*rho+396)/4 and m <= 2*rho-1980, m>=1001
        int mlo = max(1001, (5 * rho + 396) / 4 + 1);
        int mhi = 2 * rho - 1980;
        bool foundRho = false;
        for (int m = mlo; m <= mhi && !foundRho; ++m) {
            int Lmin = (2 * m - rho + 5) / 6;        // ceil((2m-rho)/6) from r=6 lower
            int Lmax = (3 * m - rho - 1) / 10;       // floor((3m-rho-1)/10) from r=10 upper
            for (int L = Lmin; L <= Lmax && !foundRho; ++L) {
                // saturation extremes for each r
                // need 2L+rho>=m, 6L+rho>=2m (latter implies former in our range)
                if (6 * L + rho < 2 * m) continue;
                for (const Quad& Q : quads) {
                    int delta = Q.diam;
                    if (L + delta > Lmax) break;            // sorted by delta
                    if (L + delta >= m - rho) continue;     // t_i < m-rho
                    if (5 * (L + delta) + rho > 2 * m - 1) continue;
                    if (10 * (L + delta) + rho > 3 * m - 1) continue;
                    // residue distinctness of all r=1..10 multiset sums mod m
                    if (++stamp >= 1000000000) { fill(seen.begin(), seen.end(), 0); stamp = 1; }
                    int st = stamp;
                    bool ok = true;
                    seen[0] = st;
                    for (int r = 1; r <= 10 && ok; ++r) {
                        for (int n0 = 0; n0 <= r && ok; ++n0)
                            for (int n1 = 0; n1 <= r - n0 && ok; ++n1)
                                for (int n2 = 0; n2 <= r - n0 - n1 && ok; ++n2) {
                                    int n3 = r - n0 - n1 - n2;
                                    ll off = (ll)n1 * Q.d[1] + (ll)n2 * Q.d[2] + (ll)n3 * Q.d[3];
                                    int val = (int)(((ll)r * L + off) % m);
                                    if (seen[val] == st) { ok = false; break; }
                                    seen[val] = st;
                                }
                    }
                    if (ok) {
                        cout << "FOUND rho=" << rho << " m=" << m << " L=" << L
                             << " diam=" << delta << " quad=" << Q.d[0] << "," << Q.d[1]
                             << "," << Q.d[2] << "," << Q.d[3] << "\n";
                        foundRho = true;
                        break;
                    }
                }
            }
        }
        if (rho % 50 == 0) cerr << "rho " << rho << " done\n";
    }
    cout << "search complete\n";
    return 0;
}

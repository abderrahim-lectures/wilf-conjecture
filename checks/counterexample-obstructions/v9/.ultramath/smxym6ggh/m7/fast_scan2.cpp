// Exact transient classification scan for general t: Delta = 2q + t.
// Exact 64-bit integer arithmetic only.  No floating point.
// Usage: ./fast_scan t A1max Amax_large qmin qmax
// Prints one line per (q, active shape):
//   q=<q> A1=<A1> A2=<A2> rest=<r1,r2,...> h=<h> Pany=<pa> Ppos=<pp> allowed3=<m1,m2,...>
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static int Q, T, A1MAX, AMAXL;
static int maxrest;
static vector<int> vlist;
static int nv;
static vector<vector<unsigned long long>> maskv; // bitmask over c (c < 64 assumed; q<=100)

static inline bool admissible(int q, int a, int b, int c) {
    if (c < 0 || c > q - 1) return false;
    int s0 = a + b - q;
    if (!(c == s0 - 1 || c == s0 || c == s0 + 1)) return false;
    if (c == s0 + 1 && (a == q - 1 || b == q - 1)) return false;
    return true;
}

static int idx_of(int v) {
    return int(lower_bound(vlist.begin(), vlist.end(), v) - vlist.begin());
}

// mask of admissible targets for value pair (a,b): returns two 64-bit words (c in 0..63, 64..127)
static void build_pair_mask(int a, int b, unsigned long long &lo, unsigned long long &hi) {
    lo = hi = 0;
    int s0 = a + b - Q;
    for (int d = -1; d <= 1; ++d) {
        int c = s0 + d;
        if (c < 0 || c > Q - 1) continue;
        if (d == 1 && (a == Q - 1 || b == Q - 1)) continue;
        if (c < 64) lo |= (1ULL << c); else hi |= (1ULL << (c - 64));
    }
}

// enumerate partitions of n with parts <= maxp, non-increasing
static vector<int> curparts;
static ll active_count = 0;

static void process_partition(const vector<int>& rest) {
    int A1 = curparts.size() >= 0 ? 0 : 0; // unused
}

static void enum_partitions(int n, int maxp, vector<int>& rest, int A1, int A2, int q) {
    if (n == 0) {
        // build support (distinct values) of lambda = [q-A1, q-A2] + rest
        vector<int> lam;
        lam.push_back(q - A1);
        lam.push_back(q - A2);
        for (int x : rest) lam.push_back(x);
        // distinct values with multiplicities
        vector<int> sv(lam);
        sort(sv.begin(), sv.end());
        sv.erase(unique(sv.begin(), sv.end()), sv.end());
        int h = (int)lam.size();
        unsigned long long supp_lo = 1ULL; // target 0
        unsigned long long supp_hi = 0;
        unsigned long long pos_lo = 0, pos_hi = 0;
        for (int x : sv) {
            if (x < 64) { supp_lo |= (1ULL << x); pos_lo |= (1ULL << x); }
            else { supp_hi |= (1ULL << (x - 64)); pos_hi |= (1ULL << (x - 64)); }
        }
        ll Pany = 0, Ppos = 0;
        int ns = (int)sv.size();
        for (int i = 0; i < ns; ++i) {
            for (int j = i; j < ns; ++j) {
                int a = sv[i], b = sv[j];
                // multiplicity occurrences
                ll ca = 0, cb = 0;
                for (int x : lam) { if (x == a) ca++; if (x == b) cb++; }
                ll occ;
                if (a == b) occ = ca * (ca + 1) / 2;
                else occ = ca * cb;
                unsigned long long lo, hi;
                build_pair_mask(a, b, lo, hi);
                if ((lo & supp_lo) || (hi & supp_hi)) Pany += occ;
                if ((lo & pos_lo) || (hi & pos_hi)) Ppos += occ;
            }
        }
        int msat = h + 1 + (int)Pany - (int)Ppos;
        ll Delta = 2LL * q + T;
        ll slack;
        if (msat <= 20) slack = 20 * Delta - Pany * (q + Delta);
        else slack = (ll)(h + 1 - Ppos) * Delta - Pany * q;
        if (slack < 0) {
            active_count++;
            printf("q=%d A1=%d A2=%d rest=", q, A1, A2);
            for (size_t k = 0; k < rest.size(); ++k) printf("%s%d", k ? "," : "", rest[k]);
            printf(" h=%d Pany=%lld Ppos=%lld allowed3=", h, Pany, Ppos);
            bool first = true;
            for (int m = max(20, h + 1); m < 80; ++m) {
                if (m % 3) continue;
                ll B3 = min(Pany, Ppos + m - 1 - h);
                if (B3 > 0 && (ll)m * Delta < B3 * (q + Delta)) {
                    printf("%s%d", first ? "" : ",", m);
                    first = false;
                }
            }
            printf("\n");
        }
        return;
    }
    if (maxp > n) maxp = n;
    for (int first = maxp; first >= 1; --first) {
        rest.push_back(first);
        enum_partitions(n - first, first, rest, A1, A2, Q);
        rest.pop_back();
    }
}

int main(int argc, char** argv) {
    if (argc < 6) { fprintf(stderr, "usage: %s t A1max Amax_large qmin qmax [maxrest_override]\n", argv[0]); return 1; }
    T = atoi(argv[1]); A1MAX = atoi(argv[2]); AMAXL = atoi(argv[3]);
    int qmin = atoi(argv[4]), qmax = atoi(argv[5]);
    for (Q = qmin; Q <= qmax; ++Q) {
        // maxrest = largest d with 2d < Q-1
        maxrest = (Q - 2) / 2; // check: 2d <= Q-2
        // vlist = 1..maxrest U Q-AMAXL..Q-1
        vlist.clear();
        for (int v = 1; v <= maxrest; ++v) vlist.push_back(v);
        for (int v = Q - AMAXL; v <= Q - 1; ++v) if (v > maxrest) vlist.push_back(v);
        sort(vlist.begin(), vlist.end());
        active_count = 0;
        for (int A1 = 1; A1 <= A1MAX; ++A1) {
            for (int A2 = A1; A2 <= 2 * A1 + 2; ++A2) {
                int R = T + A1 + A2;
                // Necessary condition for the B3 bound to be negative:
                // Pany >= 14.  Large-large pairs contribute <= 3 occurrences;
                // a cross pair (q-A_i, b) requires b >= A_i - 1.
                // Rest-rest pairs are never admissible since 2*maxrest <= q-2.
                ll ub;
                if (A1 == 1) {
                    if (A2 == 1) ub = 3 + 2LL * R;
                    else ub = 3 + (ll)R + R / (A2 - 1);
                } else {
                    if (A1 == A2) ub = 3 + 2LL * (R / (A1 - 1));
                    else ub = 3 + R / (A1 - 1) + R / (A2 - 1);
                }
                if (ub < 14) continue;
                vector<int> rest;
                enum_partitions(R, min(maxrest, R), rest, A1, A2, Q);
            }
        }
        fprintf(stderr, "q=%d done active=%lld\n", Q, active_count);
    }
    return 0;
}

// Exact eventual-survivor classifier for sparse layers Delta = 2q + t.
// Exact 64-bit integer arithmetic only.  No floating point.
// Usage: ./classify_eventual t A1max qref
// Output: one line per eventual survivor shape:
//   A1=<A1> A2=<A2> rest=<r1,r2,...> h=<h> Pany=<pa> Ppos=<pp> msat=<msat> coef=<c> const=<d> q0=<q0>
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static int T, A1MAX, QREF;
static vector<int> cur;
static ll surv_count = 0;

static void process(int A1, int A2, const vector<int>& rest) {
    // support of lambda = [QREF-A1, QREF-A2] + rest
    // Build distinct positive values: small values <= maxrest, plus two large values.
    // For efficiency use sorted vector of distinct values and multiplicities.
    vector<int> lam;
    lam.reserve(rest.size() + 2);
    lam.push_back(QREF - A1);
    lam.push_back(QREF - A2);
    for (int x : rest) lam.push_back(x);
    int h = (int)lam.size();
    sort(lam.begin(), lam.end());
    vector<int> vals;
    vector<int> mult;
    for (int x : lam) {
        if (vals.empty() || vals.back() != x) { vals.push_back(x); mult.push_back(1); }
        else mult.back()++;
    }
    // membership test of a candidate target c: 0, or a distinct value
    auto in_support = [&](int c) -> bool {
        // vals is sorted; binary search (small n)
        return binary_search(vals.begin(), vals.end(), c);
    };
    ll Pany = 0, Ppos = 0;
    int ns = (int)vals.size();
    for (int i = 0; i < ns; ++i) {
        for (int j = i; j < ns; ++j) {
            int a = vals[i], b = vals[j];
            ll occ = (a == b) ? (ll)mult[i] * (mult[i] + 1) / 2 : (ll)mult[i] * mult[j];
            int s0 = a + b - QREF;
            bool any_ok = false, pos_ok = false;
            for (int d = -1; d <= 1; ++d) {
                int c = s0 + d;
                if (c < 0 || c > QREF - 1) continue;
                if (d == 1 && (a == QREF - 1 || b == QREF - 1)) continue;
                if (c == 0) { any_ok = true; }
                else if (in_support(c)) { any_ok = true; pos_ok = true; }
            }
            if (any_ok) Pany += occ;
            if (pos_ok) Ppos += occ;
        }
    }
    int maxrest = rest.empty() ? 0 : rest[0]; // rest generated non-increasing
    int q0 = max(41, 2 * maxrest + 2);
    ll msat = (ll)h + 1 + Pany - Ppos;
    ll coef, cnst;
    if (msat <= 20) {
        coef = 40 - 3 * Pany;
        cnst = (ll)(20 - Pany) * T;
    } else {
        coef = 2 * ((ll)h + 1 - Ppos) - Pany;
        cnst = ((ll)h + 1 - Ppos) * T;
    }
    bool is_surv;
    if (coef < 0) is_surv = true;
    else if (coef == 0) is_surv = (cnst < 0);
    else is_surv = (coef * q0 + cnst < 0);
    if (is_surv) {
        surv_count++;
        printf("A1=%d A2=%d rest=", A1, A2);
        for (size_t k = 0; k < rest.size(); ++k) printf("%s%d", k ? "," : "", rest[k]);
        printf(" h=%d Pany=%lld Ppos=%lld msat=%lld coef=%lld const=%lld q0=%d\n",
               h, Pany, Ppos, msat, coef, cnst, q0);
    }
}

static void enum_partitions(int n, int maxp, int A1, int A2, vector<int>& rest) {
    if (n == 0) { process(A1, A2, rest); return; }
    if (maxp > n) maxp = n;
    for (int first = maxp; first >= 1; --first) {
        rest.push_back(first);
        enum_partitions(n - first, first, A1, A2, rest);
        rest.pop_back();
    }
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s t A1max qref\n", argv[0]); return 1; }
    T = atoi(argv[1]); A1MAX = atoi(argv[2]); QREF = atoi(argv[3]);
    for (int A1 = 1; A1 <= A1MAX; ++A1) {
        for (int A2 = A1; A2 <= 2 * A1 + 2; ++A2) {
            int R = T + A1 + A2;
            vector<int> rest;
            enum_partitions(R, R, A1, A2, rest);
        }
    }
    fprintf(stderr, "t=%d A1max=%d survivors=%lld\n", T, A1MAX, surv_count);
    return 0;
}

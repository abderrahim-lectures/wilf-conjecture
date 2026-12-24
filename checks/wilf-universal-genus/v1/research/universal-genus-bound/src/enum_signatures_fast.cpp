// Exact C++ port of .ultramath/smxxp4gfx/m1/scripts/enum_signatures.py for q=5.
// Generates rows (L, alpha_1..alpha_{q-1}, p_2..p_{q-1}, n, D, delta, alpha_q,
// p_q, m, e, rho, 0, 0) satisfying N1)-(N5) in the exact loop order of the
// Python reference, so that on L=35 the output must be byte-identical.
// All arithmetic is exact integer (long long).
#include <bits/stdc++.h>
using namespace std;
using ll = long long;

static inline ll floor_div(ll a, ll b) {
    // b > 0, mathematical floor
    if (a >= 0) return a / b;
    return - ((-a + b - 1) / b);
}

static ll comb_int(ll n, ll k) {
    if (k < 0 || n < k) return 0;
    if (k > n - k) k = n - k;
    ll r = 1;
    for (ll i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static ll Phi(int q, ll n) {
    return n * n - comb_int(n + q - 2, q - 1);
}

static ll prod_pair(const vector<ll>& a, int j, int k) {
    if (j == k) return a[j] * (a[j] + 1) / 2;
    return a[j] * a[k];
}

static vector<ll> caps_for(int q, const vector<ll>& a, ll rho, ll m) {
    ll Lm = rho;
    ll L0 = m;
    ll Lp = max(0LL, m - rho - 1);
    vector<ll> cap(q + 1, 0);
    for (int i = 2; i <= q; i++) {
        ll tot = 0;
        for (int kappa = -1; kappa <= 1; kappa++) {
            ll s = 0;
            for (int j = 1; j <= q - 1; j++) {
                int k = i - kappa - j;
                if (k < j || k > q - 1 || k < 1) continue;
                if (kappa == -1 && (j == 1 || k == 1)) continue;
                s += prod_pair(a, j, k);
            }
            if (s == 0) continue;
            ll ln = (kappa == -1 ? Lm : (kappa == 0 ? L0 : Lp));
            tot += min(ln, s);
        }
        cap[i] = tot;
    }
    return cap;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        cerr << "usage: enum_q5_fast q L [outfile]\n";
        return 1;
    }
    int q = atoi(argv[1]);
    ll L = atoll(argv[2]);
    FILE* out = stdout;
    if (argc >= 4) {
        out = fopen(argv[3], "w");
        if (!out) { cerr << "cannot open output\n"; return 1; }
    }
    vector<ll> a(q + 1, 0);      // a[1..q-1] = alpha_1..alpha_{q-1}
    vector<ll> p2(q + 1, 0);     // p2[2..q-1]

    function<void(int, ll)> gen_alpha = [&](int i, ll rem) {
        if (i == q) {
            if (rem != 0) return;
            ll H = 1;
            for (int t = 1; t <= q - 1; t++) H += a[t];
            ll delta = 0;
            for (int t = 1; t <= q - 2; t++) delta += (q - 1 - t) * a[t];
            ll raw = 0;
            for (int j = 1; j <= q - 1; j++) {
                for (int k = j; k <= q - 1; k++) {
                    if (abs(j + k - q) <= 1) raw += prod_pair(a, j, k);
                }
            }
            if (raw == 0) return;

            function<void(int)> gen_p = [&](int i) {
                if (i == q) {
                    ll n = a[1] + 1;
                    for (int t = 2; t <= q - 1; t++) n += p2[t];
                    if (n < 5) return;
                    ll D = 0;
                    for (int t = 2; t <= q - 1; t++) D += a[t] - p2[t];
                    for (ll aq = 1; aq <= raw; aq++) {
                        if (aq * (q + delta) <= (n - 1) * H) continue;
                        ll A0 = (q - n) * D + q * aq - n * (n - 1 + delta);
                        ll B0 = (q - 1) * D - (n + aq) * delta;
                        ll pmax1 = floor_div(A0 - 1, H + delta - 1);
                        ll pmax2 = floor_div(A0 - B0 - 1, H - 1);
                        ll num = B0 - H - aq + 1;
                        ll pmin = max(0LL, -floor_div(-num, delta + 1));
                        ll pmax3 = floor_div(H + aq - 3 * n - 1, 2);
                        ll pmax = min(pmax1, min(pmax2, pmax3));
                        if (pmin > pmax) continue;
                        for (ll pq = pmin; pq <= pmax; pq++) {
                            ll m = H + aq + pq;
                            ll e = n + pq;
                            if (m < 20 || 3 * e >= m) continue;
                            ll A = A0 - pq * (H + delta - 1);
                            ll B = B0 - pq * delta;
                            ll lo = max(0LL, B);
                            ll hi = min(A - 1, min(m - 1, m - 2));
                            if (lo > hi) continue;
                            lo = max(lo, A0 + Phi(q, n));
                            if (lo > hi) continue;
                            ll nT = n - p2[q - 1];
                            if (nT < 2) continue;
                            if (delta < q / 2 - 1) continue;
                            ll pT = p2[q - 1] + pq + aq;
                            lo = max(lo, B + pT * delta + Phi(q - 1, nT));
                            if (lo > hi) continue;
                            for (ll rho = lo; rho <= hi; rho++) {
                                ll rstar = m - 1 - rho;
                                if (a[1] > rstar) continue;
                                vector<ll> cap = caps_for(q, a, rho, m);
                                bool ok = true;
                                for (int i2 = 2; i2 <= q - 1; i2++) {
                                    if (a[i2] - p2[i2] > cap[i2]) { ok = false; break; }
                                }
                                if (!ok || aq > cap[q]) continue;
                                fprintf(out, "%lld", L);
                                for (int t = 1; t <= q - 1; t++) fprintf(out, " %lld", a[t]);
                                for (int t = 2; t <= q - 1; t++) fprintf(out, " %lld", p2[t]);
                                fprintf(out, " %lld %lld %lld %lld %lld %lld %lld %lld 0 0\n",
                                        n, D, delta, aq, pq, m, e, rho);
                            }
                        }
                    }
                    return;
                }
                for (ll val = 0; val <= a[i]; val++) {
                    p2[i] = val;
                    gen_p(i + 1);
                }
            };
            gen_p(2);
            return;
        }
        ll w = q - i;
        for (ll v = 0; v <= rem / w; v++) {
            a[i] = v;
            gen_alpha(i + 1, rem - v * w);
        }
        a[i] = 0;
    };
    gen_alpha(1, L - q);
    if (out != stdout) fclose(out);
    return 0;
}

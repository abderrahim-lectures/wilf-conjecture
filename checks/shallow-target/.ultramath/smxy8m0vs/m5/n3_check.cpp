// Exact check of the n=2-comparison reduction for all n=3 semigroups
// S = <m,a,b> u [c,inf):  S' = <m,a> u [c,inf), DeltaL = |L|-|L'|, delta = p_q' - p_q.
// Needed for (T):  q*delta <= 3*DeltaL + |L'| + p_q  (= 3|L| - 2|L'| + p_q).
// Also checks the upper bound delta <= delta_bar = |L cap [c-b, c-b+m)|.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
static const int WMAX = 16;
static int preT[2048], preTa[2048], preSS[2048], preSSa[2048];
int main(int argc, char **argv) {
    int CMAX = (argc > 1) ? atoi(argv[1]) : 120;
    int B = 2 * CMAX + 64;
    int nw = (B + 63) / 64;
    vector<uint8_t> T(B + 1), Ta(B + 1);
    long long total = 0, failExact = 0, failExact_pq1 = 0, failBar = 0, failBar_pq1 = 0;
    long long minExact = (1LL << 60), minBar_pq1 = (1LL << 60), maxDelta = 0, cnt_pq1 = 0, failGe2q = 0, failLt2q = 0;
    string wExact, wBar1, wMaxD;
    for (int m = 2; m <= CMAX; m++) {
        for (int a = m + 1; a <= CMAX; a++) {
            if (a % m == 0) continue;
            for (int b = a + 1; b <= CMAX; b++) {
                bool inma = false;
                for (int j = 0; j * a <= b; j++) if ((b - j * a) % m == 0) { inma = true; break; }
                if (inma) continue;
                T[0] = 1; Ta[0] = 1;
                for (int x = 1; x <= B; x++) {
                    T[x] = ((x >= m && T[x - m]) || (x >= a && T[x - a]) || (x >= b && T[x - b])) ? 1 : 0;
                    Ta[x] = ((x >= m && Ta[x - m]) || (x >= a && Ta[x - a])) ? 1 : 0;
                }
                preT[0] = preTa[0] = 0;
                for (int x = 0; x <= CMAX; x++) { preT[x + 1] = preT[x] + T[x]; preTa[x + 1] = preTa[x] + Ta[x]; }
                uint64_t ss[WMAX], ssa[WMAX]; memset(ss, 0, sizeof(ss)); memset(ssa, 0, sizeof(ssa));
                for (int which = 0; which < 2; which++) {
                    vector<uint8_t> &A = which ? Ta : T;
                    uint64_t *dst = which ? ssa : ss;
                    for (int s = 1; s <= B; s++) {
                        if (!A[s]) continue;
                        int sh = s & 63, w0 = s >> 6;
                        for (int w = 0; w + w0 < nw; w++) {
                            uint64_t tw = 0;
                            for (int t = 0; t < 64; t++) { int idx = 64 * w + t; if (idx <= B && A[idx]) tw |= (1ULL << t); }
                            if (tw) {
                                if (w + w0 < nw) dst[w + w0] |= tw << sh;
                                if (sh && w + w0 + 1 < nw) dst[w + w0 + 1] |= tw >> (64 - sh);
                            }
                        }
                    }
                }
                preSS[0] = preSSa[0] = 0;
                for (int x = 0; x <= CMAX + m; x++) {
                    preSS[x + 1] = preSS[x] + (int)((ss[x >> 6] >> (x & 63)) & 1);
                    preSSa[x + 1] = preSSa[x] + (int)((ssa[x >> 6] >> (x & 63)) & 1);
                }
                for (int c = b + 1; c <= CMAX; c++) {
                    if (T[c - 1]) continue;
                    int L = preT[c], Lp = preTa[c];
                    long long q = (c + m - 1) / m;
                    int pq = m - (preSS[c + m] - preSS[c]);
                    int pqa = m - (preSSa[c + m] - preSSa[c]);
                    int delta = pqa - pq;                    // exact p_q' - p_q
                    int lo = c - b, hi = c - b + m, dbar = 0;
                    for (int y = lo; y < hi && y < c; y++) if (y >= 0 && T[y]) dbar++;
                    if (delta < 0) { fprintf(stderr, "delta<0?!\n"); return 5; }
                    total++;
                    long long rhs = 3LL * (L - Lp) + Lp + pq;   // = 3|L| - 2|L'| + p_q
                    long long sx = rhs - q * (long long)delta;
                    if (sx < minExact) minExact = sx;
                    if (delta > maxDelta) { maxDelta = delta; char bb[300]; snprintf(bb, sizeof bb, "m=%d a=%d b=%d c=%d q=%lld L=%d Lp=%d pq=%d pqa=%d delta=%d dbar=%d", m,a,b,c,q,L,Lp,pq,pqa,delta,dbar); wMaxD = bb; }
                    if (sx < 0 && L >= 2*q) failGe2q++;
                    if (sx < 0 && L < 2*q) failLt2q++;
                    if (sx < 0) { failExact++; if (wExact.empty()) { char bb[300]; snprintf(bb, sizeof bb, "m=%d a=%d b=%d c=%d q=%lld L=%d Lp=%d pq=%d pqa=%d delta=%d slackS=%lld rhs=%lld", m,a,b,c,q,L,Lp,pq,pqa,delta,sx,rhs); wExact = bb; } }
                    if (pq >= 1) {
                        cnt_pq1++;
                        if (sx < 0) failExact_pq1++;
                        long long sb = rhs - q * (long long)dbar;
                        if (sb < minBar_pq1) minBar_pq1 = sb;
                        if (sb < 0) { failBar_pq1++; if (wBar1.empty()) { char bb[300]; snprintf(bb, sizeof bb, "m=%d a=%d b=%d c=%d q=%lld L=%d Lp=%d pq=%d pqa=%d delta=%d dbar=%d slackS=%lld rhs=%lld", m,a,b,c,q,L,Lp,pq,pqa,delta,dbar,sx,rhs); wBar1 = bb; } }
                    }
                    if (q * (long long)dbar > rhs) failBar++;
                }
            }
        }
    }
    printf("CMAX=%d total=%lld\n", CMAX, total);
    printf("exact delta: fail=%lld  minSlack=%lld  maxDelta=%d  (pq>=1 rows: %lld, fail=%lld)\n", failExact, minExact, maxDelta, cnt_pq1, failExact_pq1);
    printf("window delta_bar: fail(all)=%lld  fail(pq>=1)=%lld minSlack(pq>=1)=%lld\n", failBar, failBar_pq1, minBar_pq1);
    printf("exact failures: with |L|>=2q: %lld, with |L|<2q: %lld\n", failGe2q, failLt2q);
    if (!wExact.empty()) printf("exact worst: %s\n", wExact.c_str());
    if (!wBar1.empty()) printf("bar pq>=1 worst: %s\n", wBar1.c_str());
    printf("maxDelta witness: %s\n", wMaxD.c_str());
    return 0;
}

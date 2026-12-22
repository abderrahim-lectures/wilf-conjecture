// Exhaustive exact n=3 search  S = <m,a,b> u [c,inf),  m<a<b<c<=CMAX.
// Uses bitset sumset  T*+T*  for the top-strip primitivity test.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
static const int WMAX = 16;  // supports B <= 1024
int main(int argc, char **argv) {
    int CMAX = (argc > 1) ? atoi(argv[1]) : 120;
    int B = 2 * CMAX + 64;
    int nw = (B + 63) / 64;
    if (nw > WMAX) { fprintf(stderr, "too big\n"); return 1; }
    vector<uint8_t> T(B + 1);
    long long total = 0, neg = 0, eq = 0, minSlack = (1LL << 60), minW0 = (1LL << 60), minW = (1LL << 60);
    string minwit;
    vector<pair<long long,string>> best;
    vector<vector<long long>> perM(CMAX+1);
    static long long minW0pq[64]; static long long maxDeltaMinusQpq[64]; static long long cntpq[64];
    for (int i=0;i<64;i++){minW0pq[i]=(1LL<<60);maxDeltaMinusQpq[i]=-(1LL<<60);cntpq[i]=0;}
    for (int m = 2; m <= CMAX; m++) {
        for (int a = m + 1; a <= CMAX; a++) {
            if (a % m == 0) continue;
            for (int b = a + 1; b <= CMAX; b++) {
                // b minimal generator of <m,a>?
                bool inma = false;
                for (int j = 0; j * a <= b; j++) if ((b - j * a) % m == 0) { inma = true; break; }
                if (inma) continue;
                // reach of T=<m,a,b> up to B
                T[0] = 1;
                for (int x = 1; x <= B; x++) {
                    T[x] = ((x >= m && T[x - m]) || (x >= a && T[x - a]) || (x >= b && T[x - b])) ? 1 : 0;
                }
                // prefix counts of T up to CMAX+ ...
                static int preT[2048];
                preT[0] = 0;
                for (int x = 0; x <= CMAX; x++) preT[x + 1] = preT[x] + T[x];
                // sumset SS = T*+T* up to B via words
                uint64_t ss[WMAX]; memset(ss, 0, sizeof(ss));
                for (int s = 1; s <= B; s++) {
                    if (!T[s]) continue;
                    int sh = s & 63, w0 = s >> 6;
                    for (int w = 0; w + w0 < nw; w++) {
                        uint64_t v = 0;
                        // T bits in word w -> shift left by sh into word w+w0 and w+w0+1
                        // get T word w
                        uint64_t tw = 0;
                        for (int t = 0; t < 64; t++) { int idx = 64 * w + t; if (idx <= B && T[idx]) tw |= (1ULL << t); }
                        if (tw) {
                            if (w + w0 < nw) ss[w + w0] |= tw << sh;
                            if (sh && w + w0 + 1 < nw) ss[w + w0 + 1] |= tw >> (64 - sh);
                        }
                    }
                }
                static int preSS[2048];
                preSS[0] = 0;
                for (int x = 0; x <= CMAX + m; x++) {
                    int bit = (ss[x >> 6] >> (x & 63)) & 1;
                    preSS[x + 1] = preSS[x] + bit;
                }
                for (int c = b + 1; c <= CMAX; c++) {
                    if (T[c - 1]) continue;
                    int L = preT[c];
                    long long q = (c + m - 1) / m, rho = q * m - c;
                    int pq = m - (preSS[c + m] - preSS[c]);
                    long long dq = m - pq;
                    long long W0 = 3LL * L - q * dq + rho;
                    long long W = (3LL + pq) * L - c;
                    long long Delta = c - 3LL * L;
                    long long slack = W0 + pq;
                    if (slack != (q + 1) * (long long)pq - Delta) { fprintf(stderr, "id fail\n"); return 3; }
                    if (W != W0 + (long long)pq * (L - q)) { fprintf(stderr, "id W fail\n"); return 4; }
                    total++;
                    if (slack < 0) neg++;
                    if (slack == 0) eq++;
                    if (pq < 64) { cntpq[pq]++; if (W0 < minW0pq[pq]) minW0pq[pq]=W0; long long dd = Delta - q*(long long)pq; if (dd > maxDeltaMinusQpq[pq]) maxDeltaMinusQpq[pq]=dd; }
                    if (W0 < minW0) minW0 = W0;
                    if (W < minW) minW = W;
                    if (slack <= 2) perM[m].push_back(slack);
                    if (slack <= minSlack) {
                        char buf[300];
                        snprintf(buf, sizeof buf, "m=%d a=%d b=%d c=%d q=%lld rho=%lld |L|=%d pq=%d W0=%lld W=%lld Delta=%lld slack=%lld", m,a,b,c,q,rho,L,pq,W0,W,Delta,slack);
                        if (slack < minSlack) { minSlack = slack; minwit = buf; best.clear(); }
                        if (best.size() < 25) best.push_back({slack, buf});
                    }
                }
            }
        }
    }
    printf("CMAX=%d total=%lld negative=%lld equality=%lld minSlack=%lld minW0=%lld minW=%lld\n", CMAX, total, neg, eq, minSlack, minW0, minW);
    printf("minwit: %s\n", minwit.c_str());
    for (auto &pr : best) printf("  slack=%lld %s\n", pr.first, pr.second.c_str());
    printf("by p_q: pq count minW0 max(Delta-q*pq)\n");
    for (int i=0;i<64;i++) if (cntpq[i]) printf("  pq=%d cnt=%lld minW0=%lld max(Delta-q*pq)=%lld\n", i, cntpq[i], minW0pq[i], maxDeltaMinusQpq[i]);
    printf("per-m min slack / count(slack<=2):\n");
    for (int m = 2; m <= CMAX; m++) if (!perM[m].empty()) {
        long long mn = *min_element(perM[m].begin(), perM[m].end());
        printf("  m=%d min=%lld count<=2:%zu\n", m, mn, perM[m].size());
    }
    return 0;
}

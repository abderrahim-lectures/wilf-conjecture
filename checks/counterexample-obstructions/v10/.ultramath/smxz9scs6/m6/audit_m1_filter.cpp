// Independent exact C++ auditor for m1's Delta=43 primitive-pair capacity +
// reflection filter on the 152,280 residual calls. Integer arithmetic only.
// Input: TSV idx rho m n1..n9 aq rem (same format as m1 alive_input.tsv).
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using int64 = long long;

struct Row { int idx, rho, m; int n[10]; int aq, rem; };
struct Caps {
    int64 LL0L = 0, LL1L = 0, LL1H = 0;
    int64 LHL = 0, LHH = 0;
    int64 HH1L = 0, HH1H = 0, HH0H = 0;
};
struct Prof {
    int s;
    int h[10]; // h[1]=0,h[2..8] set,h[9]=0
    int64 LL[19], LH[19], HH[19];
};

static inline int64 prod(int64 x, int64 y) { return (x > 0 && y > 0) ? x * y : 0; }
static inline int64 rep(int64 x) { return x > 0 ? x * (x + 1) / 2 : 0; }
static inline int64 minv(int64 a, int64 b) { return a < b ? a : b; }

static unordered_map<long long, Caps> capcache;

static Caps getCaps(int m, int rho) {
    long long key = ((long long)m << 16) | rho;
    auto it = capcache.find(key);
    if (it != capcache.end()) return it->second;
    int rstar = m - 1 - rho;
    Caps c;
    for (int r = 1; r < m; r++) {
        for (int s = r; s < m; s++) {
            int t = (r + s) % m;
            if (t == 0) continue;
            int er = (r > rstar), es = (s > rstar), et = (t > rstar);
            int kap = et + (r + s >= m ? 1 : 0) - er - es;
            if (!er && !es) {
                if (kap == 0) {
                    assert(t <= rstar);
                    c.LL0L++;
                } else {
                    assert(kap == 1);
                    if (t <= rstar) c.LL1L++; else c.LL1H++;
                }
            } else if (er != es) {
                assert(kap == 0);
                if (t <= rstar) c.LHL++; else c.LHH++;
            } else {
                if (kap == -1) {
                    if (t <= rstar) c.HH1L++; else c.HH1H++;
                } else {
                    assert(kap == 0 && t > rstar);
                    c.HH0H++;
                }
            }
        }
    }
    capcache[key] = c;
    return c;
}

static bool greedy_pair(const vector<int>& arr, int T) {
    int i = 0, j = (int)arr.size() - 1;
    while (i < j) {
        if (arr[i] + arr[j] < T) return false;
        i++; j--;
    }
    if (i == j && 2 * arr[i] < T) return false;
    return true;
}

// Reflection feasibility: multiset cnt[1..q] must be pair-able into pairs
// with sum >= T, with one unpaired element if fixed=true (required 2v>=T).
static bool pair_feasible(const int cnt[10], int T, bool fixed, int q) {
    int total = 0;
    for (int v = 1; v <= q; v++) total += cnt[v];
    if (fixed) {
        if (total % 2 != 1) return false;
        for (int fv = 1; fv <= q; fv++) {
            if (cnt[fv] <= 0 || 2 * fv < T) continue;
            vector<int> arr;
            for (int v = 1; v <= q; v++) {
                int c = cnt[v] - (v == fv ? 1 : 0);
                if (c < 0) { arr.clear(); break; }
                for (int k = 0; k < c; k++) arr.push_back(v);
            }
            if (greedy_pair(arr, T)) return true;
        }
        return false;
    } else {
        if (total % 2 != 0) return false;
        vector<int> arr;
        for (int v = 1; v <= q; v++)
            for (int k = 0; k < cnt[v]; k++) arr.push_back(v);
        return greedy_pair(arr, T);
    }
}

static bool reflection_ok(const Row& row, const int h[10]) {
    int q = 9;
    int rstar = row.m - 1 - row.rho;
    int Hcnt[10] = {0}, Lcnt[10] = {0};
    int sumH = 0, sumL = 0;
    for (int v = 1; v <= q; v++) {
        Hcnt[v] = h[v];
        Lcnt[v] = row.n[v] - h[v];
        sumH += Hcnt[v];
        sumL += Lcnt[v];
    }
    if (sumH != row.rho) return false;
    if (Lcnt[q] < 1) return false;
    Lcnt[q] -= 1;
    sumL -= 1;
    if (sumL != rstar - 1) return false;
    if (!pair_feasible(Hcnt, q + 1, (row.rho % 2) == 1, q)) return false;
    if (!pair_feasible(Lcnt, q, (rstar % 2) == 0, q)) return false;
    return true;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s input.tsv out_status.jsonl [detail]\n", argv[0]);
        return 2;
    }
    string inpath = argv[1], outpath = argv[2];
    bool detail = (argc >= 4 && string(argv[3]) == "detail");
    ifstream fin(inpath);
    if (!fin) { perror("open input"); return 2; }
    vector<Row> rows;
    string line;
    while (getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        stringstream ss(line);
        Row r;
        if (!(ss >> r.idx >> r.rho >> r.m)) continue;
        for (int u = 1; u <= 9; u++) ss >> r.n[u];
        ss >> r.aq >> r.rem;
        rows.push_back(r);
    }
    fprintf(stderr, "read %zu rows\n", rows.size());
    sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
        if (a.idx != b.idx) return a.idx < b.idx;
        return a.rho < b.rho;
    });
    ofstream fout(outpath);
    size_t i = 0;
    long long nkillP = 0, nkillR = 0, nsurv = 0, tested_total = 0;
    while (i < rows.size()) {
        size_t j = i;
        int idx = rows[i].idx;
        while (j < rows.size() && rows[j].idx == idx) j++;
        const Row& r0 = rows[i];
        int n2 = r0.n[2], n3 = r0.n[3], n4 = r0.n[4], n5 = r0.n[5],
            n6 = r0.n[6], n7 = r0.n[7], n8 = r0.n[8];
        size_t prodcount = (size_t)(n2 + 1) * (n3 + 1) * (n4 + 1) * (n5 + 1)
                         * (n6 + 1) * (n7 + 1) * (n8 + 1);
        vector<Prof> profs;
        profs.reserve(prodcount);
        for (int h2 = 0; h2 <= n2; h2++)
        for (int h3 = 0; h3 <= n3; h3++)
        for (int h4 = 0; h4 <= n4; h4++)
        for (int h5 = 0; h5 <= n5; h5++)
        for (int h6 = 0; h6 <= n6; h6++)
        for (int h7 = 0; h7 <= n7; h7++)
        for (int h8 = 0; h8 <= n8; h8++) {
            Prof p;
            memset(&p, 0, sizeof(p));
            p.h[2] = h2; p.h[3] = h3; p.h[4] = h4; p.h[5] = h5;
            p.h[6] = h6; p.h[7] = h7; p.h[8] = h8;
            p.s = h2 + h3 + h4 + h5 + h6 + h7 + h8;
            int l[10] = {0}, hh[10] = {0};
            for (int v = 1; v <= 9; v++) { hh[v] = p.h[v]; l[v] = r0.n[v] - hh[v]; }
            for (int u = 1; u <= 9; u++) {
                p.LL[2 * u] += rep(l[u]);
                p.HH[2 * u] += rep(hh[u]);
                for (int v = u + 1; v <= 9; v++) {
                    p.LL[u + v] += prod(l[u], l[v]);
                    p.HH[u + v] += prod(hh[u], hh[v]);
                }
                for (int w = 1; w <= 9; w++) p.LH[u + w] += prod(l[u], hh[w]);
            }
            profs.push_back(p);
        }
        for (size_t k = i; k < j; k++) {
            const Row& row = rows[k];
            Caps c = getCaps(row.m, row.rho);
            long long tested = 0, passP = 0;
            bool surv = false;
            int wit[10] = {0};
            for (const Prof& p : profs) {
                int h9 = row.rho - p.s;
                if (h9 < 0 || h9 > row.n[9] - 1) continue;
                tested++;
                int64 P[10] = {0}, PL[10] = {0}, PH[10] = {0};
                for (int v = 1; v <= 9; v++) {
                    int64 rL0 = minv(p.LL[v], c.LL0L);
                    int64 rL1L = minv(p.LL[v - 1], c.LL1L);
                    int64 rL1H = minv(p.LL[v - 1], c.LL1H);
                    int64 rL1T = minv(p.LL[v - 1], c.LL1L + c.LL1H);
                    int64 rLH = p.LH[v];
                    int64 rH1L = (v + 1 <= 18) ? minv(p.HH[v + 1], c.HH1L) : 0;
                    int64 rH1H = (v + 1 <= 18) ? minv(p.HH[v + 1], c.HH1H) : 0;
                    int64 rH1T = (v + 1 <= 18) ? minv(p.HH[v + 1], c.HH1L + c.HH1H) : 0;
                    int64 rH0 = minv(p.HH[v], c.HH0H);
                    P[v] = rL0 + rL1T + minv(rLH, c.LHL + c.LHH) + rH1T + rH0;
                    PL[v] = rL0 + rL1L + minv(rLH, c.LHL) + rH1L;
                    PH[v] = rL1H + minv(rLH, c.LHH) + rH1H + rH0;
                }
                // capacity check
                int l9 = row.n[9] - h9;
                bool ok9 = ((PL[9] >= l9 - 1 && PH[9] >= h9 && P[9] >= row.aq)
                         || (h9 >= 1 && PL[9] >= l9 && PH[9] >= h9 - 1 && P[9] >= row.aq));
                if (!ok9) continue;
                int64 need = 0;
                bool need_ok = true;
                for (int v = 2; v <= 8; v++) {
                    int lv = row.n[v] - p.h[v];
                    int hv = p.h[v];
                    int64 cov = minv(P[v], minv((int64)lv, PL[v]) + minv((int64)hv, PH[v]));
                    int64 req = (int64)row.n[v] - cov;
                    if (req > 0) need += req;
                    if (need > row.rem) { need_ok = false; break; }
                }
                if (!need_ok || need > row.rem) continue;
                passP++;
                int h[10] = {0};
                for (int v = 2; v <= 8; v++) h[v] = p.h[v];
                h[9] = h9;
                if (reflection_ok(row, h)) {
                    surv = true;
                    for (int v = 1; v <= 9; v++) wit[v] = h[v];
                    break;
                }
            }
            tested_total += tested;
            string status;
            if (surv) { nsurv++; status = "R"; }
            else if (passP == 0) { nkillP++; status = "P"; }
            else { nkillR++; status = "PR"; }
            fout << "{\"idx\":" << row.idx << ",\"rho\":" << row.rho
                 << ",\"status\":\"" << status << "\",\"tested\":" << tested
                 << ",\"passP\":" << passP;
            if (detail && surv) {
                fout << ",\"witness\":[";
                for (int v = 1; v <= 9; v++) { if (v > 1) fout << ","; fout << wit[v]; }
                fout << "]";
            }
            fout << "}\n";
        }
        i = j;
    }
    fprintf(stderr, "DONE rows=%zu killP=%lld killPR=%lld surv=%lld tested_total=%lld\n",
            rows.size(), nkillP, nkillR, nsurv, tested_total);
    return 0;
}

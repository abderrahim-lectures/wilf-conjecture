// Extended exact branch-and-bound search for concentrated depth-4 K=7
// realizations, prescribed (alpha2,alpha3,alpha4), p_4 in [p4lo,p4hi].
// Identical search/pruning/leaf_eval to accepted search_nearmiss.cpp; only
// adds optional p4 range CLI args (argv 6,7) and logs p4lo/p4hi in RESULT.
// All arithmetic exact C++ integers.
// Exact branch-and-bound search for concentrated depth-4 K=7 realizations
// with prescribed signature (alpha_2,alpha_3,alpha_4) and p_4 = p4target,
// conductor c=4m-rho, m=m0+p4target, rho in [0, min(rmax,55-defect-p4*Lm4)].
// All arithmetic is exact C++ integer arithmetic.
// Pruning conditions (proved safe in k7_verify/report):
//  (P1) alpha2_lb_ok: unavoidable distinct level-2 pair sums <tau.
//  (P2) upper_bound_ok: W_aux <= W_upper_partial + (#future triples),
//       and alpha4 <= W_aux + #4-multisets<tau, alpha3 <= (28-alpha2)+V_ub.
//  (P3) max_last_value: necessary #3-multisets<T >= alpha4 - max#4-multisets<tau.
#include <bits/stdc++.h>
#include <chrono>
#include <omp.h>
using namespace std;
typedef long long ll;
static const int K = 7;
int tau_, T_, m_, rho_, a2_, a3_, a4_, p4t_;
int g_p4lo=1, g_p4hi=1000000;
int cur[8];
ll nodes_cnt = 0, leaves_cnt = 0, found_cnt = 0;

inline int count4_lt(const int* A, int n, int limit) {
    int cnt = 0;
    for (int i = 0; i < n; i++) { int ai = A[i]; if (4 * ai >= limit) break;
        for (int j = i; j < n; j++) { int s1 = ai + A[j]; if (s1 + 2 * A[j] >= limit) break;
            for (int l = j; l < n; l++) { int s2 = s1 + A[l]; if (s2 + A[l] >= limit) break;
                for (int q = l; q < n; q++) { if (s2 + A[q] >= limit) break; cnt++; } } } }
    return cnt;
}
inline int count3_lt(const int* A, int n, int limit) {
    int cnt = 0;
    for (int i = 0; i < n; i++) { int ai = A[i]; if (3 * ai >= limit) break;
        for (int j = i; j < n; j++) { int s = ai + A[j]; if (s + A[j] >= limit) break;
            for (int l = j; l < n; l++) { if (s + A[l] >= limit) break; cnt++; } } }
    return cnt;
}
inline int W_upper_partial(int k) {
    int total_triples = (k + 2) * (k + 1) * k / 6;
    if (k <= 2) return 84 - total_triples;
    int s3[84], n3 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) for (int l = j; l < k; l++)
        s3[n3++] = cur[i] + cur[j] + cur[l];
    sort(s3, s3 + n3); n3 = unique(s3, s3 + n3) - s3;
    int s2[32], n2 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) s2[n2++] = cur[i] + cur[j];
    sort(s2, s2 + n2); n2 = unique(s2, s2 + n2) - s2;
    int good = 0;
    for (int t = 0; t < n3; t++) {
        int s = s3[t];
        if (s < tau_ || s >= T_) continue;
        if (binary_search(s2, s2 + n2, s)) continue;
        good++;
    }
    return good + (84 - total_triples);
}
inline int V_upper_partial(int k) {
    int total_triples = (k + 2) * (k + 1) * k / 6;
    if (k <= 2) return 84 - total_triples;
    int s3[84], n3 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) for (int l = j; l < k; l++)
        s3[n3++] = cur[i] + cur[j] + cur[l];
    sort(s3, s3 + n3); n3 = unique(s3, s3 + n3) - s3;
    int s2[32], n2 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) s2[n2++] = cur[i] + cur[j];
    sort(s2, s2 + n2); n2 = unique(s2, s2 + n2) - s2;
    int good = 0;
    for (int t = 0; t < n3; t++) {
        int s = s3[t];
        if (s <= 0 || s >= tau_) continue;
        bool inDelta = false;
        for (int i = 0; i < k; i++) if (cur[i] == s) { inDelta = true; break; }
        if (inDelta) continue;
        if (binary_search(s2, s2 + n2, s)) continue;
        good++;
    }
    return good + (84 - total_triples);
}
inline bool alpha2_lb_ok(int k) {
    int rem = K - k;
    int next = k ? cur[k - 1] + 1 : 1;
    int buf[32], nb = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) {
        int s = cur[i] + cur[j];
        if (s < tau_) buf[nb++] = s;
    }
    sort(buf, buf + nb);
    int nu = 0;
    for (int i = 0; i < nb; i++) if (i == 0 || buf[i] != buf[i - 1]) buf[nu++] = buf[i];
    int cannot = 0, can = 0;
    for (int t = 0; t < nu; t++) {
        int s = buf[t];
        bool incur = false;
        for (int i = 0; i < k; i++) if (cur[i] == s) { incur = true; break; }
        if (incur) continue;
        if (s < next) cannot++; else can++;
    }
    return cannot + max(0, can - rem) <= a2_;
}
inline int max_last_value(int k) {
    int A[8];
    int rem = K - k;
    int next = k ? cur[k - 1] + 1 : 1;
    for (int i = 0; i < k; i++) A[i] = cur[i];
    for (int t = 0; t < rem; t++) A[k + t] = next + t;
    if (A[K - 1] >= tau_) return tau_ - 1;
    int zmax = count4_lt(A, K, tau_);
    int req = a4_ - zmax;
    if (req < 0) req = 0;
    if (req == 0) return tau_ - 1;
    int lo = next + rem - 1;
    if (lo >= tau_) return tau_ - 1;
    auto ok = [&](int v) -> bool {
        int B[8];
        for (int i = 0; i < k; i++) B[i] = cur[i];
        for (int t = 0; t < rem - 1; t++) B[k + t] = next + t;
        B[K - 1] = v;
        if (rem >= 2 && B[K - 2] >= v) return false;
        return count3_lt(B, K, T_) >= req;
    };
    if (!ok(lo)) return lo - 1;
    int hi = tau_ - 1;
    if (ok(hi)) return hi;
    while (lo < hi) { int mid = (lo + hi + 1) / 2; if (ok(mid)) lo = mid; else hi = mid - 1; }
    return lo;
}
inline bool upper_bound_ok(int k) {
    int rem = K - k;
    int next = k ? cur[k - 1] + 1 : 1;
    int Amin[8];
    for (int i = 0; i < k; i++) Amin[i] = cur[i];
    for (int t = 0; t < rem; t++) Amin[k + t] = next + t;
    if (Amin[K - 1] >= tau_) return false;
    int n4tau_min = count4_lt(Amin, K, tau_);
    int Wub = W_upper_partial(k);
    if (Wub + n4tau_min < a4_) return false;
    int Vub = V_upper_partial(k);
    if ((28 - a2_) + Vub < a3_) return false;
    return true;
}
inline void leaf_eval() {
    leaves_cnt++;
    int m = m_, rho = rho_;
    unsigned char lev[300];
    for (int i = 0; i < m; i++) lev[i] = 99;
    lev[rho % m] = 0;
    int idx;
    for (int i = 0; i < K; i++) { int s = cur[i]; int j = 1 + (s + rho) / m; if (j <= 4) { idx = (s + rho) % m; if (j < lev[idx]) lev[idx] = (unsigned char)j; } }
    for (int i = 0; i < K; i++) for (int j = i; j < K; j++) { int s = cur[i] + cur[j]; int lv = 2 + (s + rho) / m; if (lv <= 4) { idx = (s + rho) % m; if (lv < lev[idx]) lev[idx] = (unsigned char)lv; } }
    for (int i = 0; i < K; i++) for (int j = i; j < K; j++) for (int l = j; l < K; l++) { int s = cur[i] + cur[j] + cur[l]; int lv = 3 + (s + rho) / m; if (lv <= 4) { idx = (s + rho) % m; if (lv < lev[idx]) lev[idx] = (unsigned char)lv; } }
    for (int i = 0; i < K; i++) for (int j = i; j < K; j++) for (int l = j; l < K; l++) for (int q = l; q < K; q++) { int s = cur[i] + cur[j] + cur[l] + cur[q]; int lv = 4 + (s + rho) / m; if (lv <= 4) { idx = (s + rho) % m; if (lv < lev[idx]) lev[idx] = (unsigned char)lv; } }
    if (lev[m - 1] <= 3) return;
    int a2 = 0, a3 = 0, a4 = 0, p4 = 0;
    for (int r = 0; r < m; r++) { int j = lev[r]; if (j == 2) a2++; else if (j == 3) a3++; else if (j == 4) a4++; else if (j > 4) p4++; }
    if (p4 == p4t_ && a2 == a2_ && a3 == a3_ && a4 == a4_) {
        found_cnt++;
        if (found_cnt <= 3) {
            printf("FOUND sig=(%d,%d,%d) p4=%d m=%d rho=%d D=(", a2_, a3_, a4_, p4t_, m_, rho_);
            for (int i = 0; i < K; i++) printf("%d%s", cur[i], i + 1 < K ? "," : "");
            printf(")\n"); fflush(stdout);
        }
    }
}
void dfs(int k) {
    nodes_cnt++;
    if (k == K) { leaf_eval(); return; }
    int rem = K - k;
    int low = k ? cur[k - 1] + 1 : 1;
    int high = tau_ - 1 - (rem - 1);
    if (k >= 1) {
        int ml = max_last_value(k);
        if (k == K - 1) high = min(high, ml);
        else high = min(high, ml - (rem - 1));
        if (low > high) return;
    }
    for (int v = low; v <= high; v++) {
        cur[k] = v;
        if (!alpha2_lb_ok(k + 1)) continue;
        if (!upper_bound_ok(k + 1)) continue;
        dfs(k + 1);
    }
}
struct Rec { int a2, a3, a4, de, m0, rmax, pmax; };
int main(int argc, char** argv) {
    string listfile = argc > 1 ? argv[1] : "k7_search_list.txt";
    int nth = argc > 2 ? atoi(argv[2]) : 1;
    string outfile = argc > 3 ? argv[3] : "k7_search_results.txt";
    int start = argc > 4 ? atoi(argv[4]) : 0;
    int end = argc > 5 ? atoi(argv[5]) : 1000000;
    if (argc > 6) g_p4lo = atoi(argv[6]);
    if (argc > 7) g_p4hi = atoi(argv[7]);
    omp_set_num_threads(nth);
    vector<Rec> recs;
    { ifstream f(listfile); Rec r; while (f >> r.a2 >> r.a3 >> r.a4 >> r.de >> r.m0 >> r.rmax >> r.pmax) recs.push_back(r); }
    int n = min((int)recs.size(), end);
    FILE* fo = fopen(outfile.c_str(), "a");
    ll grand_nodes = 0, grand_leaves = 0, grand_found = 0, grand_cases = 0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:grand_nodes,grand_leaves,grand_found,grand_cases)
    for (int i = start; i < n; i++) {
        Rec r = recs[i];
        a2_ = r.a2; a3_ = r.a3; a4_ = r.a4;
        ll s_nodes = 0, s_leaves = 0, s_found = 0; int s_cases = 0;
        auto t0 = chrono::steady_clock::now();
        for (int ps = g_p4lo; ps <= r.pmax && ps <= g_p4hi; ps++) {
            int m0p = r.m0 + ps;
            int Lm4 = 21 + 2 * r.a2 + r.a3;
            int rho_hi = r.rmax; // near-miss W0<0: rho <= 55-defect = rmax
            if (rho_hi < 0) continue;
            for (int rho = 0; rho <= rho_hi; rho++) {
                m_ = m0p; rho_ = rho; tau_ = m_ - rho_; T_ = 2 * tau_ + rho_;
                p4t_ = ps;
                if (tau_ - 1 < K) continue;
                nodes_cnt = leaves_cnt = found_cnt = 0;
                auto tt0 = chrono::steady_clock::now();
                dfs(0);
                auto tt1 = chrono::steady_clock::now();
                double secp = chrono::duration<double>(tt1 - tt0).count();
                char pb[256];
                snprintf(pb, sizeof(pb), "  PROG (%d,%d,%d) p4=%d rho=%d nodes=%lld leaves=%lld found=%lld time=%.2f",
                         r.a2, r.a3, r.a4, ps, rho, nodes_cnt, leaves_cnt, found_cnt, secp);
                #pragma omp critical
                { fprintf(stderr, "%s\n", pb); fflush(stderr); }
                s_nodes += nodes_cnt; s_leaves += leaves_cnt; s_found += found_cnt; s_cases++;
            }
        }
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        char buf[512];
        snprintf(buf, sizeof(buf), "RESULT (%d,%d,%d) def=%d m0=%d rmax=%d p4lo=%d p4hi=%d cases=%d nodes=%lld leaves=%lld found=%lld time=%.2f",
                 r.a2, r.a3, r.a4, r.de, r.m0, r.rmax, g_p4lo, g_p4hi, s_cases, s_nodes, s_leaves, s_found, sec);
        #pragma omp critical
        { fprintf(fo, "%s\n", buf); fflush(fo); printf("%s\n", buf); fflush(stdout); }
        grand_nodes += s_nodes; grand_leaves += s_leaves; grand_found += s_found; grand_cases += s_cases;
    }
    #pragma omp critical
    { fprintf(fo, "GRAND cases=%lld nodes=%lld leaves=%lld found=%lld\n", grand_cases, grand_nodes, grand_leaves, grand_found); fflush(fo); }
    printf("GRAND cases=%lld nodes=%lld leaves=%lld found=%lld\n", grand_cases, grand_nodes, grand_leaves, grand_found);
    fclose(fo);
    return 0;
}

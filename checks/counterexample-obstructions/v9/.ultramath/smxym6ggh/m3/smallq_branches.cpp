// Exact small-q branch enumeration for sparse layers Delta = 2q + t.
// Exact 64-bit integer arithmetic only. No floating point.
// Usage: ./smallq_branches t
// Performs k=3 exact enumeration, k=4 boundary enumeration, k=5 enumeration.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static int T;
static ll k3_cases=0, k3_maxpa=0;
static ll k4_cases=0, k4_maxpa=0;
static ll k5_cases=0, k5_maxpa=0;

static inline bool admissible(int q, int a, int b, int c) {
    if (c < 0 || c > q - 1) return false;
    int s0 = a + b - q;
    if (!(c == s0 - 1 || c == s0 || c == s0 + 1)) return false;
    if (c == s0 + 1 && (a == q - 1 || b == q - 1)) return false;
    return true;
}

// Compute h, Pany, Ppos for partition values lam at given q.
// Use a boolean membership array of size q+1.
static int MEMB[4096];
static int POSVAL[4096];
static ll ADMOCC[4096];
static void pair_counts_vals(const vector<int>& lam, int q, int &h, ll &pa, ll &pp, ll &pos_mult, ll &zpos) {
    h = (int)lam.size();
    // distinct values with multiplicities
    vector<int> vals = lam;
    sort(vals.begin(), vals.end());
    vals.erase(unique(vals.begin(), vals.end()), vals.end());
    for (int x : vals) MEMB[x] = 1;
    int ns = (int)vals.size();
    vector<int> mult(ns, 0);
    for (int x : lam) {
        int idx = lower_bound(vals.begin(), vals.end(), x) - vals.begin();
        mult[idx]++;
    }
    pa = pp = 0;
    for (int i = 0; i < ns; ++i) {
        for (int j = i; j < ns; ++j) {
            int a = vals[i], b = vals[j];
            ll occ = (a == b) ? (ll)mult[i]*(mult[i]+1)/2 : (ll)mult[i]*mult[j];
            int s0 = a + b - q;
            bool any_ok = false, pos_ok = false;
            for (int d = -1; d <= 1; ++d) {
                int c = s0 + d;
                if (c < 0 || c > q - 1) continue;
                if (d == 1 && (a == q - 1 || b == q - 1)) continue;
                if (c == 0) any_ok = true;
                else if (MEMB[c]) {
                    any_ok = true; pos_ok = true; POSVAL[c] = 1;
                    ADMOCC[c] += occ;
                }
            }
            if (any_ok) pa += occ;
            if (pos_ok) pp += occ;
        }
    }
    pos_mult = 0;
    zpos = 0;
    for (int i = 0; i < ns; ++i) {
        int x = vals[i];
        if (x > 0 && POSVAL[x]) {
            pos_mult += mult[i];
            zpos += min((ll)mult[i], ADMOCC[x]);
        }
    }
    for (int x : vals) { MEMB[x] = 0; POSVAL[x] = 0; ADMOCC[x] = 0; }
}

// Refined bound: D <= min(pa, pp + m-1-h, (m-1-h)+pos_mult, (m-1-h)+zpos)
static ll min_f_refined(int q, int t, int h, ll pa, ll pp, ll pos_mult, ll zpos) {
    ll Delta = 2LL*q + t;
    ll m0 = max(20, h + 1);
    vector<ll> cand;
    cand.push_back(m0);
    for (ll base : {pa - pp + h + 1, pa - pos_mult + h + 1, pa - zpos + h + 1}) {
        for (ll m : {base-1, base, base+1}) if (m >= m0) cand.push_back(m);
    }
    ll best = LLONG_MAX;
    for (ll m : cand) {
        ll B4 = min(pa, min(pp + m - 1 - h, (m - 1 - h) + min(pos_mult, zpos)));
        ll val = m*Delta - B4*(q + Delta);
        best = min(best, val);
    }
    return best;
}

// partition enumeration callback
static vector<int> curparts;

// ---------------- k=3 ----------------
static int K3_Q, K3_A1, K3_A2, K3_A3;
static void k3_leaf() {
    vector<int> lam;
    lam.push_back(K3_Q - K3_A1);
    lam.push_back(K3_Q - K3_A2);
    lam.push_back(K3_Q - K3_A3);
    for (int x : curparts) lam.push_back(x);
    int h; ll pa, pp, pm, zp;
    pair_counts_vals(lam, K3_Q, h, pa, pp, pm, zp);
    k3_cases++;
    if (pa > k3_maxpa) k3_maxpa = pa;
    ll mn = min_f_refined(K3_Q, T, h, pa, pp, pm, zp);
    if (mn < 0) {
        printf("K3_SURV q=%d A1=%d A2=%d A3=%d mu=(", K3_Q,K3_A1,K3_A2,K3_A3);
        for (size_t k=0;k<curparts.size();++k) printf("%s%d", k?",":"", curparts[k]);
        printf(") h=%d pa=%lld pp=%lld pm=%lld zp=%lld minf=%lld\n", h,pa,pp,pm,zp,mn);
        fflush(stdout);
    }
}
static void enum_k3(int n, int maxp) {
    if (n == 0) { k3_leaf(); return; }
    if (maxp > n) maxp = n;
    for (int first = maxp; first >= 1; --first) {
        curparts.push_back(first);
        enum_k3(n - first, first);
        curparts.pop_back();
    }
}
static void run_k3() {
    // analytic filter maxp
    int maxp = 0;
    for (int A1 = 2; A1 < 500; ++A1) {
        double RA = 3.0*A1 + T + 2.5 - 20.5; // avoid float: use rational numerator
        // RA = 3A1 + T - 18 exactly (since 5/2 - 41/2 = -18)
        ll RAn = 3LL*A1 + T - 18;
        ll RBn = A1 + T + 1;
        // compare RAn/(1) vs RBn; min
        ll Rmax_num, Rmax_den;
        // Actually floor(min(RA,RB)/(A1-1)); compute min as Fraction
        // min(RA, RB): RA=RAn, RB=RBn
        ll Rnum = min(RAn, (ll)A1*0 + RBn); // both denominator 1? RA integer! yes T int => 3A1+T-18 integer
        if (Rnum < 0) continue;
        int fl = (int)(Rnum / (A1 - 1));
        maxp = max(maxp, 6 + 3*fl);
    }
    if (maxp <= 13) {
        printf("K3_SUMMARY maxp=%d cases=0 maxpa=0\n", maxp); fflush(stdout);
        return;
    }
    int qmax = 2*T + 11;
    int A1max = (T + 4)/2 + 1;
    for (int q = 41; q <= qmax; ++q) {
        for (int A1 = 2; A1 <= A1max; ++A1) {
            ll RAn = 3LL*A1 + T + 2*(0) - 0; // RA = 3A1 + T + 5/2 - q/2 = (6A1+2T+5-q)/2
            ll RAnum = 6LL*A1 + 2LL*T + 5 - q;
            ll RBn = A1 + T + 1;
            // Rmax = min(RAnum/2, RBn/1)
            bool useRA = (RAnum <= 2*RBn);
            if (useRA) {
                if (RAnum < 0) continue;
                if (6 + 3*((RAnum/2) / (A1 - 1)) <= 13) continue; // floor of fraction
                // careful: floor( (RAnum/2) / (A1-1) ) = RAnum / (2*(A1-1))
            } else {
                if (RBn < 0) continue;
                if (6 + 3*(RBn / (A1 - 1)) <= 13) continue;
            }
            for (int A2 = A1; A2 <= 2*A1 + 2; ++A2) {
                for (int A3 = A2; A3 <= (q+1)/2; ++A3) {
                    int R = A1 + A2 + A3 - q + T;
                    if (R < 0) continue;
                    if (6 + 3*(R / (A1 - 1)) <= 13) continue;
                    int maxrest = (q - 2)/2;
                    K3_Q=q; K3_A1=A1; K3_A2=A2; K3_A3=A3;
                    curparts.clear();
                    enum_k3(R, maxrest);
                }
            }
        }
    }
    printf("K3_SUMMARY maxp=%d cases=%lld maxpa=%lld\n", maxp, k3_cases, k3_maxpa);
    fflush(stdout);
}

// ---------------- k=4 ----------------
static int K4_Q,K4_A[4];
static void k4_leaf() {
    vector<int> lam;
    for (int i=0;i<4;i++) lam.push_back(K4_Q - K4_A[i]);
    for (int x : curparts) lam.push_back(x);
    int h; ll pa,pp,pm,zp;
    pair_counts_vals(lam, K4_Q, h, pa, pp, pm, zp);
    k4_cases++;
    if (pa > k4_maxpa) k4_maxpa = pa;
    ll mn = min_f_refined(K4_Q, T, h, pa, pp, pm, zp);
    if (mn < 0) {
        printf("K4_SURV q=%d A=(%d,%d,%d,%d) mu=(", K4_Q,K4_A[0],K4_A[1],K4_A[2],K4_A[3]);
        for (size_t k=0;k<curparts.size();++k) printf("%s%d", k?",":"", curparts[k]);
        printf(") h=%d pa=%lld pp=%lld pm=%lld zp=%lld minf=%lld\n", h,pa,pp,pm,zp,mn);
        fflush(stdout);
    }
}
static void enum_k4(int n, int maxp) {
    if (n == 0) { k4_leaf(); return; }
    if (maxp > n) maxp = n;
    for (int first = maxp; first >= 1; --first) {
        curparts.push_back(first);
        enum_k4(n - first, first);
        curparts.pop_back();
    }
}
static void run_k4() {
    for (int q = 41; q <= 2*T + 5; ++q) {
        int Amax = (q + 1)/2;
        int maxrest = (q - 2)/2;
        for (int A1 = 1; A1 <= Amax; ++A1) {
            for (int A2 = A1; A2 <= min(2*A1+2, Amax); ++A2) {
                for (int A3 = A2; A3 <= Amax; ++A3) {
                    for (int A4 = A3; A4 <= Amax; ++A4) {
                        int R = -2*q + T + A1 + A2 + A3 + A4;
                        if (R < 0 || R > T + 2) continue;
                        if (A1 - 1 > R) continue;
                        K4_Q=q; K4_A[0]=A1; K4_A[1]=A2; K4_A[2]=A3; K4_A[3]=A4;
                        curparts.clear();
                        enum_k4(R, maxrest);
                    }
                }
            }
        }
    }
    printf("K4_SUMMARY cases=%lld maxpa=%lld\n", k4_cases, k4_maxpa);
    fflush(stdout);
}

// ---------------- dominance-holding k=3 ----------------
static ll k3dh_cases=0, k3dh_surv=0;
static void k3dh_leaf() {
    // require at least one rest part >= A2-1 (otherwise |T|=1 killed analytically)
    bool has = false;
    for (int x : curparts) if (x >= K3_A2 - 1) { has = true; break; }
    if (!has) return;
    vector<int> lam;
    lam.push_back(K3_Q - K3_A1);
    lam.push_back(K3_Q - K3_A2);
    lam.push_back(K3_Q - K3_A3);
    for (int x : curparts) lam.push_back(x);
    int h; ll pa, pp, pm, zp;
    pair_counts_vals(lam, K3_Q, h, pa, pp, pm, zp);
    k3dh_cases++;
    ll mn = min_f_refined(K3_Q, T, h, pa, pp, pm, zp);
    if (mn < 0) {
        k3dh_surv++;
        printf("K3DH_SURV q=%d A1=%d A2=%d A3=%d mu=(", K3_Q,K3_A1,K3_A2,K3_A3);
        for (size_t k=0;k<curparts.size();++k) printf("%s%d", k?",":"", curparts[k]);
        printf(") h=%d pa=%lld pp=%lld pm=%lld zp=%lld minf=%lld\n", h,pa,pp,pm,zp,mn);
        fflush(stdout);
    }
}
static void enum_k3dh(int n, int maxp) {
    if (n == 0) { k3dh_leaf(); return; }
    if (maxp > n) maxp = n;
    for (int first = maxp; first >= 1; --first) {
        curparts.push_back(first);
        enum_k3dh(n - first, first);
        curparts.pop_back();
    }
}
static void run_k3dh() {
    int qmax = 4*T + 1;
    for (int q = 41; q <= qmax; ++q) {
        int Amax = (q+1)/2;
        int maxrest = (q-2)/2;
        for (int A1 = 1; A1 <= Amax; ++A1) {
            for (int A2 = 2*A1 + 3; A2 <= Amax; ++A2) {
                for (int A3 = A2; A3 <= Amax; ++A3) {
                    int R = -q + T + A1 + A2 + A3;
                    if (R < 0) continue;
                    K3_Q=q; K3_A1=A1; K3_A2=A2; K3_A3=A3;
                    curparts.clear();
                    enum_k3dh(R, maxrest);
                }
            }
        }
    }
    printf("K3DH_SUMMARY cases_with_Teq2plus=%lld surv=%lld\n", k3dh_cases, k3dh_surv);
    fflush(stdout);
}

// ---------------- dominance-holding k=4 ----------------
static ll k4dh_cases=0, k4dh_surv=0;
static void k4dh_leaf() {
    vector<int> lam;
    for (int i=0;i<4;i++) lam.push_back(K4_Q - K4_A[i]);
    for (int x : curparts) lam.push_back(x);
    int h; ll pa, pp, pm, zp;
    pair_counts_vals(lam, K4_Q, h, pa, pp, pm, zp);
    k4dh_cases++;
    ll mn = min_f_refined(K4_Q, T, h, pa, pp, pm, zp);
    if (mn < 0) {
        k4dh_surv++;
        printf("K4DH_SURV q=%d A=(%d,%d,%d,%d) mu=(", K4_Q,K4_A[0],K4_A[1],K4_A[2],K4_A[3]);
        for (size_t k=0;k<curparts.size();++k) printf("%s%d", k?",":"", curparts[k]);
        printf(") h=%d pa=%lld pp=%lld pm=%lld zp=%lld minf=%lld\n", h,pa,pp,pm,zp,mn);
        fflush(stdout);
    }
}
static void enum_k4dh(int n, int maxp) {
    if (n == 0) { k4dh_leaf(); return; }
    if (maxp > n) maxp = n;
    for (int first = maxp; first >= 1; --first) {
        curparts.push_back(first);
        enum_k4dh(n - first, first);
        curparts.pop_back();
    }
}
static void run_k4dh() {
    int qmax = 4*T + 1;
    for (int q = 41; q <= qmax; ++q) {
        int Amax = (q+1)/2;
        int maxrest = (q-2)/2;
        for (int A1 = 1; A1 <= Amax; ++A1) {
            for (int A2 = 2*A1 + 3; A2 <= Amax; ++A2) {
                for (int A3 = A2; A3 <= Amax; ++A3) {
                    for (int A4 = A3; A4 <= Amax; ++A4) {
                        int R = -2*q + T + A1 + A2 + A3 + A4;
                        if (R < 0) continue;
                        K4_Q=q; K4_A[0]=A1; K4_A[1]=A2; K4_A[2]=A3; K4_A[3]=A4;
                        curparts.clear();
                        enum_k4dh(R, maxrest);
                    }
                }
            }
        }
    }
    printf("K4DH_SUMMARY cases=%lld surv=%lld\n", k4dh_cases, k4dh_surv);
    fflush(stdout);
}

// ---------------- k=5 (both dominance cases) ----------------
static int K5_Q,K5_A[5];
static void k5_leaf() {
    vector<int> lam;
    for (int i=0;i<5;i++) lam.push_back(K5_Q - K5_A[i]);
    for (int x : curparts) lam.push_back(x);
    int h; ll pa,pp,pm,zp;
    pair_counts_vals(lam, K5_Q, h, pa, pp, pm, zp);
    k5_cases++;
    if (pa > k5_maxpa) k5_maxpa = pa;
    ll mn = min_f_refined(K5_Q, T, h, pa, pp, pm, zp);
    if (mn < 0) {
        printf("K5_SURV q=%d A=(%d,%d,%d,%d,%d) mu=(", K5_Q,K5_A[0],K5_A[1],K5_A[2],K5_A[3],K5_A[4]);
        for (size_t k=0;k<curparts.size();++k) printf("%s%d", k?",":"", curparts[k]);
        printf(") h=%d pa=%lld pp=%lld pm=%lld zp=%lld minf=%lld\n", h,pa,pp,pm,zp,mn);
        fflush(stdout);
    }
}
static void enum_k5(int n, int maxp) {
    if (n == 0) { k5_leaf(); return; }
    if (maxp > n) maxp = n;
    for (int first = maxp; first >= 1; --first) {
        curparts.push_back(first);
        enum_k5(n - first, first);
        curparts.pop_back();
    }
}
static void run_k5() {
    int Amaxmax = (2*T + 5 + 1)/2;
    for (int q = 41; q <= 2*T + 5; ++q) {
        int Amax = (q + 1)/2;
        int maxrest = (q - 2)/2;
        for (int A1 = 1; A1 <= Amax; ++A1) {
            for (int A2 = A1; A2 <= Amax; ++A2) {
                for (int A3 = A2; A3 <= Amax; ++A3) {
                    for (int A4 = A3; A4 <= Amax; ++A4) {
                        for (int A5 = A4; A5 <= Amax; ++A5) {
                            int R = 2*q + T - 5*q + A1+A2+A3+A4+A5;
                            if (R < 0 || R > T + 2) continue;
                            K5_Q=q; K5_A[0]=A1;K5_A[1]=A2;K5_A[2]=A3;K5_A[3]=A4;K5_A[4]=A5;
                            curparts.clear();
                            enum_k5(R, maxrest);
                        }
                    }
                }
            }
        }
    }
    printf("K5_SUMMARY cases=%lld maxpa=%lld\n", k5_cases, k5_maxpa);
    fflush(stdout);
}

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s t [k3|k4|k5|all]\n", argv[0]); return 1; }
    T = atoi(argv[1]);
    string mode = (argc >= 3) ? argv[2] : "all";
    if (mode == "all" || mode == "k3") run_k3();
    if (mode == "all" || mode == "k3dh") run_k3dh();
    if (mode == "all" || mode == "k4") run_k4();
    if (mode == "all" || mode == "k4dh") run_k4dh();
    if (mode == "all" || mode == "k5") run_k5();
    return 0;
}

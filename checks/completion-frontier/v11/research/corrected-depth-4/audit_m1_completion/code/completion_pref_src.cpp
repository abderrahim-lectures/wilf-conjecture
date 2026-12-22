#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using u64 = unsigned long long;

// ---------------------------------------------------------------------------
// Exact enumeration / closure / torsion-class bound for the completion frontier
// Adapted from m8's verify_boundary.py, pipeline_C.py, closure_check.py, and
// the new 3-torsion class bound (member m7, direction d3).
// All arithmetic is exact C++ integer arithmetic.
// ---------------------------------------------------------------------------

struct Shape {
    int q;
    vector<int> lam; // nonincreasing
    int h, Ppos, Pzero, Pany;
};

struct Stats { int h, Ppos, Pzero, Pany; };

static inline bool inpos(int c, const int* cnt, int maxv) {
    return c > 0 && c < maxv && cnt[c] > 0;
}

Stats compute_stats(const vector<int>& lam, int q) {
    const int MAXV = 256;
    int cnt[MAXV];
    memset(cnt, 0, sizeof(cnt));
    for (int v : lam) cnt[v]++;
    vector<int> vals;
    for (int v = 0; v < MAXV; ++v) if (cnt[v]) vals.push_back(v);
    int Ppos = 0, Pzero = 0, Pany = 0;
    int qm2 = q - 2;
    auto proc = [&](int x, int y, int mult) {
        int s0 = x + y - q;
        bool pos = false;
        if (x <= qm2 && y <= qm2 && inpos(s0 + 1, cnt, MAXV)) pos = true;
        if (inpos(s0, cnt, MAXV)) pos = true;
        if (inpos(s0 - 1, cnt, MAXV)) pos = true;
        bool zer = (s0 == 0 || s0 == 1 || (s0 == -1 && x <= qm2 && y <= qm2));
        if (pos) Ppos += mult;
        if (zer) Pzero += mult;
        if (pos || zer) Pany += mult;
    };
    for (size_t ai = 0; ai < vals.size(); ++ai) {
        int a = vals[ai], na = cnt[a];
        proc(a, a, na);
        if (na >= 2) proc(a, a, na * (na - 1) / 2);
        for (size_t bi = ai + 1; bi < vals.size(); ++bi) {
            int b = vals[bi];
            proc(a, b, na * cnt[b]);
        }
    }
    return { (int)lam.size(), Ppos, Pzero, Pany };
}

int Pt_fast(const vector<int>& lam, int t) {
    const int MAXV = 256;
    int cnt[MAXV];
    memset(cnt, 0, sizeof(cnt));
    for (int v : lam) cnt[v]++;
    vector<int> vals;
    for (int v = 0; v < MAXV; ++v) if (cnt[v]) vals.push_back(v);
    int tot = 0;
    for (size_t ai = 0; ai < vals.size(); ++ai) {
        int a = vals[ai], na = cnt[a];
        if (2 * a >= t) {
            tot += na;
            if (na >= 2) tot += na * (na - 1) / 2;
        }
        for (size_t bi = ai + 1; bi < vals.size(); ++bi) {
            int b = vals[bi];
            if (a + b >= t) tot += na * cnt[b];
        }
    }
    return tot;
}


struct Dinic {
    struct E { int to, cap, rev; };
    int n; vector<vector<E>> g;
    Dinic(int n): n(n), g(n) {}
    void add(int u, int v, int c) {
        g[u].push_back({v, c, (int)g[v].size()});
        g[v].push_back({u, 0, (int)g[u].size()-1});
    }
    int flow(int s, int t) {
        int ans = 0;
        vector<int> lv(n), it(n);
        while (true) {
            fill(lv.begin(), lv.end(), -1);
            queue<int> q; lv[s] = 0; q.push(s);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (auto& e : g[u]) if (e.cap > 0 && lv[e.to] < 0) { lv[e.to] = lv[u]+1; q.push(e.to); }
            }
            if (lv[t] < 0) return ans;
            fill(it.begin(), it.end(), 0);
            function<int(int,int)> dfs = [&](int u, int f) -> int {
                if (u == t) return f;
                for (int& i = it[u]; i < (int)g[u].size(); ++i) {
                    E& e = g[u][i];
                    if (e.cap > 0 && lv[e.to] == lv[u]+1) {
                        int d = dfs(e.to, min(f, e.cap));
                        if (d) { e.cap -= d; g[e.to][e.rev].cap += d; return d; }
                    }
                }
                return 0;
            };
            while (int f = dfs(s, 1000000000)) ans += f;
        }
    }
};

static inline bool adm_exact(int a, int b, int c, int q) {
    int s0 = a + b - q;
    if (c == 0) {
        if (!(s0 == -1 || s0 == 0 || s0 == 1)) return false;
        if (s0 == -1 && (a > q - 2 || b > q - 2)) return false;
        return true;
    }
    if (c < 0 || (c != s0 - 1 && c != s0 && c != s0 + 1)) return false;
    if (c == s0 + 1 && (a > q - 2 || b > q - 2)) return false;
    return true;
}

// Exact bipartite matching bound on D:
// source classes = admissible unordered pair occurrences by value pair (a,b),
// target capacities = multiplicity of positive value c (and z=m-1-h for c=0).
int bmatch_bound(const vector<int>& lam, int q, int m) {
    const int MAXV = 256;
    int cnt[MAXV]; memset(cnt, 0, sizeof(cnt));
    for (int v : lam) cnt[v]++;
    vector<int> vals;
    for (int v = 0; v < MAXV; ++v) if (cnt[v]) vals.push_back(v);
    int h = (int)lam.size();
    int z = m - 1 - h;
    struct PC { int a, b, mult; };
    vector<PC> pairs;
    for (size_t i = 0; i < vals.size(); ++i) {
        int a = vals[i], na = cnt[a];
        pairs.push_back({a, a, na + na * (na - 1) / 2});
        for (size_t j = i + 1; j < vals.size(); ++j) {
            int b = vals[j];
            pairs.push_back({a, b, na * cnt[b]});
        }
    }
    int P = (int)pairs.size(), Tn = (int)vals.size() + 1;
    int S = 0, TT = 1 + P + Tn;
    Dinic din(TT + 1);
    for (int i = 0; i < P; ++i) {
        din.add(S, 1 + i, pairs[i].mult);
        for (int j = 0; j < (int)vals.size(); ++j)
            if (adm_exact(pairs[i].a, pairs[i].b, vals[j], q))
                din.add(1 + i, 1 + P + j, pairs[i].mult);
        if (adm_exact(pairs[i].a, pairs[i].b, 0, q))
            din.add(1 + i, 1 + P + (int)vals.size(), pairs[i].mult);
    }
    for (int j = 0; j < (int)vals.size(); ++j)
        din.add(1 + P + j, TT, cnt[vals[j]]);
    din.add(1 + P + (int)vals.size(), TT, max(0, z));
    return din.flow(S, TT);
}

bool criterion_resolves(vector<int> lam, int q) {
    sort(lam.rbegin(), lam.rend());
    if (lam.empty()) return false;
    int L = lam[0];
    if (lam.size() > 1 && lam[1] >= L) return false;
    int D = (lam.size() > 1 ? lam[1] : 0);
    int u = q - 1 - L;
    if (u < 0) return false;
    return (2 * D < q - 1) && (q - 1 > D + 2 * u + 3);
}

bool margin_ok(int C, int q, int h, int Ppos, int Pany) {
    int m0 = max(20, h + 2);
    int msat0 = Pany - Ppos + h + 1;
    int msat = max(m0, msat0);
    vector<int> tests = {m0, msat - 1, msat, msat + 1};
    sort(tests.begin(), tests.end());
    tests.erase(unique(tests.begin(), tests.end()), tests.end());
    for (int m : tests) {
        if (m < m0) continue;
        int B = min(Pany, Ppos + m - 1 - h);
        if (1LL * m * (q + C) - 1LL * B * (2 * q + C) < 0) return false;
    }
    return true;
}

bool feas_simple(int a, int b, int c, int q) {
    int s0 = a + b - q;
    if (c < 0 || (c != s0 - 1 && c != s0 && c != s0 + 1)) return false;
    if (c == s0 + 1 && (a >= q - 1 || b >= q - 1)) return false;
    return true;
}

// Number of positive-deficit residues whose deficit value is the target of
// at least one admissible positive pair occurrence.
int hitval_cap(const vector<int>& lam, int q) {
    const int MAXV = 256;
    int cnt[MAXV];
    memset(cnt, 0, sizeof(cnt));
    for (int v : lam) cnt[v]++;
    vector<int> vals;
    for (int v = 0; v < MAXV; ++v) if (cnt[v]) vals.push_back(v);
    int total = 0;
    for (int c : vals) {
        bool hit = false;
        for (size_t i = 0; i < vals.size() && !hit; ++i) {
            int a = vals[i];
            for (size_t j = i; j < vals.size() && !hit; ++j) {
                int b = vals[j];
                if (i == j && cnt[a] < 1) continue; // self-pair needs at least one residue
                // multiplicities: self pair occurrence (a,a) always exists per residue;
                // distinct pairs need >=2, but for existence self is enough when a==b.
                if (a == b) {
                    if (feas_simple(a, b, c, q)) hit = true;
                } else {
                    if (feas_simple(a, b, c, q)) hit = true;
                }
            }
        }
        if (hit) total += cnt[c];
    }
    return total;
}

// Exhaustive check: no 5-subset A of Z_21\{0} has all 15 unordered pair sums
// (with repetition) distinct, nonzero, and outside A.
bool sidon21_empty() {
    int m = 21;
    for (int a = 1; a < m; ++a)
    for (int b = a + 1; b < m; ++b)
    for (int c = b + 1; c < m; ++c)
    for (int d = c + 1; d < m; ++d)
    for (int e = d + 1; e < m; ++e) {
        int A[5] = {a, b, c, d, e};
        bool ok = true;
        bool seen[21] = {false};
        for (int i = 0; i < 5 && ok; ++i) {
            for (int j = i; j < 5 && ok; ++j) {
                int s = (A[i] + A[j]) % m;
                if (s == 0 || seen[s]) { ok = false; break; }
                bool inA = false;
                for (int z = 0; z < 5; ++z) if (A[z] == s) { inA = true; break; }
                if (inA) { ok = false; break; }
                seen[s] = true;
            }
        }
        if (ok) return false;
    }
    return true;
}

// Check if all P_any pair occurrences are the 15 unordered pairs of a set of
// 5 source-capable residues, T=P_any=15, and no source value is a positive
// admissible target. Then the 15 pair sums must be distinct, nonzero and
// outside the 5 source residues; sidon21_empty() rules this out in Z_21.
bool sidon21_applicable(const vector<int>& lam, int q, int m, int Pany, int T) {
    if (m != 21 || Pany != 15 || T != 15) return false;
    const int MAXV = 256;
    int cnt[MAXV];
    memset(cnt, 0, sizeof(cnt));
    for (int v : lam) cnt[v]++;
    vector<int> vals;
    for (int v = 0; v < MAXV; ++v) if (cnt[v]) vals.push_back(v);
    int nv = vals.size();
    vector<vector<char>> pairok(nv, vector<char>(nv, 0));
    vector<char> is_hit(nv, 0);
    for (int i = 0; i < nv; ++i) {
        for (int j = i; j < nv; ++j) {
            int a = vals[i], b = vals[j];
            bool ok = feas_simple(a, b, 0, q);
            if (!ok) {
                for (int t = 0; t < nv; ++t) if (feas_simple(a, b, vals[t], q)) { ok = true; break; }
            }
            if (ok) pairok[i][j] = pairok[j][i] = 1;
            for (int t = 0; t < nv; ++t) if (feas_simple(a, b, vals[t], q)) is_hit[t] = 1;
        }
    }
    vector<char> src(nv, 0);
    for (int i = 0; i < nv; ++i)
        for (int j = 0; j < nv; ++j)
            if (pairok[i][j]) src[i] = 1;
    int hsrc = 0;
    for (int i = 0; i < nv; ++i) {
        if (src[i]) {
            hsrc += cnt[vals[i]];
            if (is_hit[i]) return false; // source values must not be positive targets
        }
    }
    if (hsrc != 5) return false;
    if (Pany != hsrc * (hsrc + 1) / 2) return false;
    return sidon21_empty();
}


// Cheap exact prefilter: residue-doubling L22, crude K2 INV, closure-subgroup T2,
// and two-large-part T3.  All bounds are proved in the reports; this changes only
// the order in which a pair is killed, not the set of surviving OPEN pairs.
int pany_simple(const vector<int>& vals_pos, int q, int zpos) {
    const int MAXV = 256;
    int cnt[MAXV]; memset(cnt, 0, sizeof(cnt));
    for (int v : vals_pos) if (v > 0) cnt[v]++;
    vector<int> vals;
    for (int v = 0; v < MAXV; ++v) if (cnt[v]) vals.push_back(v);
    long long total = 0;
    for (size_t i = 0; i < vals.size(); ++i) {
        int a = vals[i], na = cnt[a];
        bool ok = false;
        for (int c : vals) if (adm_exact(a, a, c, q)) { ok = true; break; }
        if (!ok && zpos > 0 && adm_exact(a, a, 0, q)) ok = true;
        if (ok) total += 1LL * na * (na + 1) / 2;
        for (size_t j = i + 1; j < vals.size(); ++j) {
            int b = vals[j];
            bool ok2 = false;
            for (int c : vals) if (adm_exact(a, b, c, q)) { ok2 = true; break; }
            if (!ok2 && zpos > 0 && adm_exact(a, b, 0, q)) ok2 = true;
            if (ok2) total += 1LL * na * cnt[b];
        }
    }
    return (int)total;
}

bool prefilter_kill(const vector<int>& ls, int q, int m, int T) {
    int t = q - 1;
    int h = (int)ls.size();
    int L = ls[0];
    int sec = (h > 1 ? ls[1] : 0);
    int cntL = 0; for (int v : ls) if (v == L) cntL++;
    // residue-doubling L22
    if (cntL == 1) {
        int u = t - L;
        if (u >= 0 && L > sec && 2 * sec < t && t > sec + 2 * u + 3) {
            if (m % 2 == 1) return true;
            if (m / 2 - 1 < T) return true;
        }
    }
    // crude K2 half-position INV bound: D <= (m/2-1) + P_any(nonmax)
    if (m % 2 == 0 && cntL == 1) {
        int A = q - L;
        if (sec < q - 2 * A - 2) {
            vector<int> rem(ls.begin() + 1, ls.end());
            int z = m - 1 - h;
            int pnp = pany_simple(rem, q, z > 0 ? 1 : 0);
            if (m / 2 - 1 + pnp < T) return true;
        }
    }
    // closure-subgroup T2 and two-large-part T3
    vector<int> R, rest;
    for (int x : ls) { if (2 * x >= t) R.push_back(x); else rest.push_back(x); }
    int a2 = rest.empty() ? 0 : rest[0];
    int k = (int)R.size();
    if (k >= 1 && 2 * a2 < t) {
        if (2 * R.back() > q + a2 + 2) {
            int d = k + 1;
            if (m % d != 0) return true;
            if (m - m / d - 1 < T) return true;
        }
        if (k == 2) {
            int dx = R[0], dy = R[1];
            int A = q - dx, B = q - dy;
            if (a2 < q - 2 * A - 2 && a2 < q - A - B - 2) {
                if (m % 3 != 0) return true;
                if (2 * m / 3 - 1 < T) return true;
            }
        }
    }
    return false;
}

vector<int> negative_m_list(int C, int q, int h, int Ppos, int Pany) {
    int m0 = max(20, h + 2);
    int limit = max(m0, 2 * Pany + 5);
    vector<int> out;
    for (int m = m0; m <= limit; ++m) {
        int B = min(Pany, Ppos + m - 1 - h);
        if (1LL * m * (q + C) - 1LL * B * (2 * q + C) < 0) out.push_back(m);
    }
    return out;
}

void gen_partitions_prefix(int rem, int mx, vector<int>& cur,
                           const function<void()>& cb) {
    if (rem == 0) { cb(); return; }
    int hi = min(rem, mx);
    for (int k = hi; k >= 1; --k) {
        cur.push_back(k);
        gen_partitions_prefix(rem - k, k, cur, cb);
        cur.pop_back();
    }
}

// candidate Part B shapes (u, mu)
vector<pair<int, vector<int>>> candidate_shapes_all(int s) {
    vector<pair<int, vector<int>>> out;
    // u = 0: partitions of s with length >= 10
    {
        vector<int> cur;
        gen_partitions_prefix(s, s, cur, [&]() {
            if ((int)cur.size() >= 10) out.push_back({0, cur});
        });
    }
    for (int u = 1; u <= s / 9; ++u) {
        vector<int> cur;
        gen_partitions_prefix(s + u, s + u, cur, [&]() {
            int k = 0;
            for (int x : cur) { if (x >= u) ++k; else break; }
            if (k >= 10) out.push_back({u, cur});
        });
    }
    return out;
}

bool check_analytic_C(int C, long long& total) {
    int s = C + 1;
    int q0 = max(26, 2 * s + 2);
    int t0 = q0 - 1;
    if (!(t0 > 2 * s)) return false;
    auto cands = candidate_shapes_all(s);
    for (auto& pr : cands) {
        int u = pr.first;
        const vector<int>& mu = pr.second;
        vector<int> lam;
        lam.push_back(t0 - u);
        for (int v : mu) lam.push_back(v);
        sort(lam.rbegin(), lam.rend());
        int L = lam[0];
        int Dmax = (lam.size() > 1 ? lam[1] : 0);
        if (!(L > Dmax)) return false;
        if (!(2 * Dmax < q0 - 1)) return false;
        if (!(q0 - 1 > Dmax + 2 * u + 3)) return false;
        total++;
    }
    return true;
}

vector<Shape> enumerate_C(int C, long long& nA, long long& nB, int qmax_override = -1) {
    int s = C + 1;
    int qmax = 2 * s + 1; // 2C+3
    if (qmax_override >= 0) qmax = min(qmax, qmax_override);
    auto cands_all = candidate_shapes_all(s);
    nA = nB = 0;
    vector<Shape> bad;
    for (int q = 26; q <= qmax; ++q) {
        int t = q - 1;
        int Delta = q + C;
        int low = (t + 1) / 2;
        // Part A
        for (int lam2 = low; lam2 <= t; ++lam2) {
            for (int lam1 = lam2; lam1 <= t; ++lam1) {
                int rest = Delta - lam1 - lam2;
                if (rest < 0) break;
                vector<int> cur = {lam1, lam2};
                gen_partitions_prefix(rest, lam2, cur, [&]() {
                    if (Pt_fast(cur, t) <= 10) return;
                    nA++;
                    Stats st = compute_stats(cur, q);
                    if (st.Pany <= 10) return;
                    if (criterion_resolves(cur, q)) return;
                    if (!margin_ok(C, q, st.h, st.Ppos, st.Pany)) {
                        bad.push_back({q, cur, st.h, st.Ppos, st.Pzero, st.Pany});
                    }
                });
            }
        }
        // Part B
        for (auto& pr : cands_all) {
            int u = pr.first;
            const vector<int>& mu = pr.second;
            if (mu[0] > t) continue;
            vector<int> lam;
            lam.reserve(1 + mu.size());
            lam.push_back(t - u);
            for (int v : mu) lam.push_back(v);
            if (lam[0] <= 0 || 2 * lam[1] >= t) continue;
            nB++;
            if (criterion_resolves(lam, q)) continue;
            Stats st = compute_stats(lam, q);
            if (!margin_ok(C, q, st.h, st.Ppos, st.Pany)) {
                bad.push_back({q, lam, st.h, st.Ppos, st.Pzero, st.Pany});
            }
        }
    }
    return bad;
}

// ---------------------------------------------------------------------------
// Large-part closure topk=2 and torsion class bound
// ---------------------------------------------------------------------------

// Fast exact topk=2 closure check.  Equivalent to the original closure_top2
// (same necessary Kunz inequalities among the placed top-two deficits), but
// avoids rebuilding the b[] array inside the O(m^2) placement / rstar loops.
bool closure_top2(const vector<int>& lam_sorted, int q, int m,
                  bool& any_survivor, bool& all_torsion) {
    int h = (int)lam_sorted.size();
    if (h > m - 1) { any_survivor = false; all_torsion = true; return true; }
    int kbig = min(2, h);
    int big[2] = {lam_sorted[0], (kbig == 2 ? lam_sorted[1] : 0)};
    int Dsmall = (h > kbig ? lam_sorted[kbig] : 0);
    any_survivor = false;
    all_torsion = true;

    auto check_rstar = [&](int r1, int d1, int r2, int d2, int rstar, int kb) -> bool {
        int del[2];
        del[0] = (r1 > rstar);
        if (kb == 2) del[1] = (r2 > rstar);
        int res[2] = {r1, r2};
        int def[2] = {d1, d2};
        // k_r = b_r - d_r >= 1
        for (int z = 0; z < kb; ++z) {
            if (q - del[z] - def[z] < 1) return false;
        }
        for (int zi = 0; zi < kb; ++zi) {
            for (int zj = zi; zj < kb; ++zj) {
                int i = res[zi], j = res[zj];
                int t = (i + j) % m;
                if (t == 0) continue;
                int eps = (i + j >= m ? 1 : 0);
                int lhs = (q - del[zi] - def[zi]) + (q - del[zj] - def[zj]) + eps;
                int rhs;
                if (kb == 2 && t == res[0]) rhs = q - del[0] - def[0];
                else if (kb == 2 && t == res[1]) rhs = q - del[1] - def[1];
                else if (t == rstar) rhs = q;
                else rhs = (q - (t > rstar ? 1 : 0)) - Dsmall;
                if (lhs < rhs) return false;
            }
        }
        return true;
    };

    auto scan_place = [&](int r1, int d1, int r2, int d2, int kb) -> bool {
        bool survives_any = false;
        for (int rstar = 1; rstar < m; ++rstar) {
            if (rstar == r1 || (kb == 2 && rstar == r2)) continue;
            if (!check_rstar(r1, d1, r2, d2, rstar, kb)) continue;
            survives_any = true;
            any_survivor = true;
            bool tor = false;
            if (m % 3 == 0 && kb == 2) {
                int k = m / 3;
                if ((r1 == k && r2 == 2 * k) || (r1 == 2 * k && r2 == k)) tor = true;
            }
            if (!tor) { all_torsion = false; return true; }
        }
        return survives_any;
    };

    if (kbig == 2) {
        int a = big[0], bb = big[1];
        if (a == bb) {
            for (int r1 = 1; r1 < m; ++r1) {
                for (int r2 = r1 + 1; r2 < m; ++r2) {
                    scan_place(r1, a, r2, bb, 2);
                    if (any_survivor && !all_torsion) return false;
                }
            }
        } else {
            for (int r1 = 1; r1 < m; ++r1) {
                for (int r2 = 1; r2 < m; ++r2) {
                    if (r1 == r2) continue;
                    scan_place(r1, a, r2, bb, 2);
                    if (any_survivor && !all_torsion) return false;
                }
            }
        }
    } else if (kbig == 1) {
        for (int r1 = 1; r1 < m; ++r1) {
            scan_place(r1, big[0], 0, 0, 1);
            if (any_survivor && !all_torsion) return false;
        }
    }
    return !any_survivor;
}

// Exact upper bound on D for fixed k=m/3, top two deficits A at k and B at 2k,
// b_r = q if r<=rstar else q-1, d_{rstar}=0, remaining multiset assigned to
// non-large residues. Relaxes Kunz inequalities; small-small pairs must be
// absent (checked; safe=false otherwise).
int class_bound(const vector<int>& lam_sorted, int q, int m, int rstar,
                int A, int B, bool& safe) {
    int k = m / 3;
    int h = (int)lam_sorted.size();
    vector<int> mus(lam_sorted.begin() + 2, lam_sorted.end());
    int z = m - 1 - h;
    int max1 = mus.empty() ? 0 : mus[0];
    int max2 = (mus.size() >= 2 ? mus[1] : max1);
    if (max1 + max2 >= q - 1) { safe = false; return 0; }
    if (2 * max1 >= q - 1) { safe = false; return 0; }
    // values = distinct mus + 0
    vector<int> vals = mus;
    vals.push_back(0);
    sort(vals.begin(), vals.end());
    vals.erase(unique(vals.begin(), vals.end()), vals.end());
    int nv = (int)vals.size();
    vector<int> initc(nv, 0);
    for (int v : mus) {
        int idx = lower_bound(vals.begin(), vals.end(), v) - vals.begin();
        initc[idx]++;
    }
    initc[lower_bound(vals.begin(), vals.end(), 0) - vals.begin()] += z;
    vector<int> b(m);
    for (int r = 1; r < m; ++r) b[r] = (r <= rstar ? q : q - 1);
    int kx = b[k] - A;
    int ky = b[2 * k] - B;
    int extra = 0;
    if (kx + kx == ky) extra++;
    if (ky + ky + 1 == kx) extra++;
    int ncls = k - 1;
    int nv3 = nv * nv * nv;
    vector<vector<int>> tables(ncls, vector<int>(nv3, -1));
    for (int ci = 0; ci < ncls; ++ci) {
        int c = ci + 1;
        int rp = -1;
        for (int p = 0; p < 3; ++p) if (c + p * k == rstar) rp = p;
        for (int i0 = 0; i0 < nv; ++i0) {
            for (int i1 = 0; i1 < nv; ++i1) {
                for (int i2 = 0; i2 < nv; ++i2) {
                    int triple[3] = { vals[i0], vals[i1], vals[i2] };
                    if (rp >= 0 && triple[rp] != 0) continue;
                    int hit = 0;
                    for (int pt = 0; pt < 3; ++pt) {
                        int dt = triple[pt];
                        int rt = c + pt * k;
                        int kt = b[rt] - dt;
                        bool ok = false;
                        int ps = (pt + 2) % 3;
                        int ds = triple[ps];
                        if (ds > 0) {
                            int rs = c + ps * k;
                            int eps = (ps == 2 ? 1 : 0);
                            if ((b[rs] - ds) + kx + eps == kt) ok = true;
                        }
                        if (!ok) {
                            ps = (pt + 1) % 3;
                            ds = triple[ps];
                            if (ds > 0) {
                                int rs = c + ps * k;
                                int eps = (ps >= 1 ? 1 : 0);
                                if ((b[rs] - ds) + ky + eps == kt) ok = true;
                            }
                        }
                        if (ok) hit++;
                    }
                    tables[ci][(i0 * nv + i1) * nv + i2] = hit;
                }
            }
        }
    }
    vector<u64> mult(nv);
    u64 P = 1;
    for (int i = 0; i < nv; ++i) { mult[i] = P; P *= (u64)(initc[i] + 1); }
    unordered_map<u64, int> memo;
    memo.reserve(4096);
    vector<int> counts = initc;
    function<int(int)> dfs = [&](int ci) -> int {
        if (ci == ncls) return 0;
        u64 code = 0;
        for (int i = 0; i < nv; ++i) code += (u64)counts[i] * mult[i];
        u64 key = code * (u64)(ncls + 1) + (u64)ci;
        auto it = memo.find(key);
        if (it != memo.end()) return it->second;
        int best = -1;
        const vector<int>& tab = tables[ci];
        for (int i0 = 0; i0 < nv; ++i0) {
            if (counts[i0] == 0) continue;
            counts[i0]--;
            for (int i1 = 0; i1 < nv; ++i1) {
                if (counts[i1] == 0) continue;
                counts[i1]--;
                for (int i2 = 0; i2 < nv; ++i2) {
                    if (counts[i2] == 0) continue;
                    int w = tab[(i0 * nv + i1) * nv + i2];
                    if (w < 0) continue;
                    counts[i2]--;
                    int sub = dfs(ci + 1);
                    if (sub >= 0 || true) {
                        int val = w + sub;
                        if (val > best) best = val;
                    }
                    counts[i2]++;
                }
                counts[i1]++;
            }
            counts[i0]++;
        }
        memo[key] = best;
        return best;
    };
    int v = dfs(0);
    safe = true;
    return extra + v;
}

int main(int argc, char** argv) {
    int Cmin = 36, Cmax = 36;
    bool do_analytic = true;
    int qmax_override = -1;
    if (argc >= 2) Cmin = atoi(argv[1]);
    if (argc >= 3) Cmax = atoi(argv[2]);
    if (argc >= 4) do_analytic = (atoi(argv[3]) != 0);
    if (argc >= 5) qmax_override = atoi(argv[4]);
    long long analytic_total = 0;
    long long total_open = 0;
    for (int C = Cmin; C <= Cmax; ++C) {
        auto t0 = chrono::steady_clock::now();
        if (do_analytic) {
            long long tot = 0;
            bool ok = check_analytic_C(C, tot);
            analytic_total += tot;
            cout << "ANALYTIC C=" << C << " shapes=" << tot << " " << (ok ? "PASS" : "FAIL") << endl;
            if (!ok) return 1;
        }
        long long nA = 0, nB = 0;
        auto bad = enumerate_C(C, nA, nB, qmax_override);
        auto t1 = chrono::steady_clock::now();
        long long pairs = 0, clo = 0, tor = 0, capk = 0, matk = 0, sidk = 0, prefk = 0, open = 0;
        for (auto& sh : bad) {
            vector<int> ls = sh.lam;
            sort(ls.rbegin(), ls.rend());
            auto mlist = negative_m_list(C, sh.q, sh.h, sh.Ppos, sh.Pany);
            int hitcap = hitval_cap(ls, sh.q);
            for (int m : mlist) {
                pairs++;
                int T = (int)((1LL * m * (sh.q + C)) / (2 * sh.q + C) + 1);
                int zres = m - 1 - sh.h;
                if (prefilter_kill(ls, sh.q, m, T)) { prefk++; continue; }
                if (zres + hitcap < T) { capk++; continue; }
                int Bm = bmatch_bound(ls, sh.q, m);
                if (Bm < T) { matk++; continue; }
                bool any = false, alltor = false;
                bool killed = closure_top2(ls, sh.q, m, any, alltor);
                if (killed) { clo++; continue; }
                if (alltor && m % 3 == 0) {
                    int k = m / 3;
                    int A0 = ls[0], B0 = ls[1];
                    int best = -1000000;
                    bool safe = true;
                    vector<pair<int,int>> orients = {{A0, B0}};
                    if (A0 != B0) orients.push_back({B0, A0});
                    for (auto& AB : orients) {
                        for (int rstar = 1; rstar < m && safe; ++rstar) {
                            if (rstar == k || rstar == 2 * k) continue;
                            bool sf = true;
                            int v = class_bound(ls, sh.q, m, rstar, AB.first, AB.second, sf);
                            if (!sf) { safe = false; break; }
                            if (v > best) best = v;
                        }
                        if (!safe) break;
                    }
                    if (safe) {
                        if (best < T) { tor++; continue; }
                        open++;
                        cout << "OPEN_BOUND C=" << C << " q=" << sh.q << " m=" << m
                             << " T=" << T << " bound=" << best << " lam=";
                        for (int v : ls) cout << v << ",";
                        cout << endl;
                        continue;
                    } else {
                        open++;
                        cout << "OPEN_SMALLSMALL C=" << C << " q=" << sh.q << " m=" << m << " lam=";
                        for (int v : ls) cout << v << ",";
                        cout << endl;
                        continue;
                    }
                }
                if (sidon21_applicable(ls, sh.q, m, sh.Pany, T)) {
                    sidk++; continue;
                }
                open++;
                cout << "OPEN_NONTORSION C=" << C << " q=" << sh.q << " m=" << m << " T=" << T
                     << " cap=" << (zres + hitcap) << " Ppos=" << sh.Ppos << " Pany=" << sh.Pany << " lam=";
                for (int v : ls) cout << v << ",";
                cout << endl;
            }
        }
        auto t2 = chrono::steady_clock::now();
        double enum_s = chrono::duration<double>(t1 - t0).count();
        double kill_s = chrono::duration<double>(t2 - t1).count();
        cout << "C=" << C << " nA=" << nA << " nB=" << nB << " nbad=" << bad.size()
             << " pairs=" << pairs << " closure=" << clo << " torsion=" << tor
             << " pref=" << prefk << " capk=" << capk << " match=" << matk << " sidon=" << sidk << " OPEN=" << open
             << " enum_s=" << (long long)enum_s << " kill_s=" << (long long)kill_s << endl;
        if (open) total_open += open;
    }
    cout << "ALL_DONE analytic_shapes=" << analytic_total << " total_open=" << total_open << endl;
    return (total_open == 0 ? 0 : 2);
}

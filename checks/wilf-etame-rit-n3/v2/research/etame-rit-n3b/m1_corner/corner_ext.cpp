// Exact exhaustive verification of the corner bound C <= floor(2*sqrt(m)-1)
// for residue-injective 3-variable downsets with |X_1|=3.
//
// Covers:
//   * all shapes of sizes m=4..20: counts every residue-injective shape
//     and its maximum corner count (reproducing m<=17 and extending to 20);
//   * all shapes of sizes m=21..30 with C > floor(2*sqrt(m)-1):
//     exact residue-injection search proves none is injective;
//   * MacMahon totals for every m<=30 as a completeness control.
//
// All arithmetic is exact integer arithmetic.  Injection candidate pruning:
// because 0,e1,e2,e3 in X, an injective linear form (a,b,c) mod m (m=|X|)
// has a,b,c nonzero pairwise distinct and gcd(a,b,c,m)=1; unit multiples
// (a,b,c)->u(a,b,c) preserve injectivity, so we check one lexicographically
// minimal representative per unit orbit.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;

const int MAXM = 30;
using Part = vector<int>;
using SliceSeq = vector<Part>;

// All integer partitions of n (nonincreasing positive parts).
static void gen_partitions_rec(int n, int maxpart, Part cur, vector<Part>& out) {
    if (n == 0) { out.push_back(cur); return; }
    int mx = min(n, maxpart);
    for (int first = mx; first >= 1; --first) {
        cur.push_back(first);
        gen_partitions_rec(n - first, first, cur, out);
        cur.pop_back();
    }
}

static map<Part, vector<Part>> sub_cache;

// All nonzero 2D partitions componentwise <= part.
static const vector<Part>& subpartitions(const Part& part) {
    auto it = sub_cache.find(part);
    if (it != sub_cache.end()) return it->second;
    vector<Part> res;
    int L = (int)part.size();
    Part cur;
    // recursively choose nonincreasing v_i <= part[i]
    // We collect all lengths 1..L; trailing zeros are simply omitted by only
    // storing prefixes with positive entries?  Any positive subpartition has a
    // positive last stored entry, so we enumerate lengths where entries >0.
    // Simpler: enumerate all sequences with trailing zeros then trim/dedup.
    vector<vector<int>> seen;
    // Use recursive generation where every entry can be 0; at leaf trim zeros.
    auto rec = [&](auto&& self, int i, int prev) -> void {
        if (i == L) {
            Part v = cur;
            while (!v.empty() && v.back() == 0) v.pop_back();
            if (!v.empty()) res.push_back(v);
            return;
        }
        int mx = min(part[i], prev);
        for (int x = mx; x >= 0; --x) {
            cur.push_back(x);
            self(self, i + 1, x);
            cur.pop_back();
        }
    };
    rec(rec, 0, part[0]);
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    auto ins = sub_cache.emplace(part, move(res));
    return ins.first->second;
}

struct Triple { int a, b, c; };

static vector<Triple> make_candidates(int m) {
    vector<int> units;
    for (int u = 1; u < m; ++u) if (std::gcd(u, m) == 1) units.push_back(u);
    vector<Triple> out;
    for (int a = 1; a < m; ++a)
        for (int b = 1; b < m; ++b) {
            if (b == a) continue;
            for (int c = 1; c < m; ++c) {
                if (c == a || c == b) continue;
                int g = std::gcd(std::gcd(a, b), std::gcd(c, m));
                if (g != 1) continue;
                Triple cur{a,b,c}, best{m,m,m};
                for (int u : units) {
                    Triple q{(u*a)%m, (u*b)%m, (u*c)%m};
                    if (q.a < best.a || (q.a==best.a && (q.b < best.b || (q.b==best.b && q.c < best.c))))
                        best = q;
                }
                if (cur.a==best.a && cur.b==best.b && cur.c==best.c)
                    out.push_back(cur);
            }
        }
    return out;
}

static int isqrt_int(int x) { int r=0; while ((r+1)*(r+1)<=x) ++r; return r; }
static int corner_bound(int m) { return isqrt_int(4*m) - 1; }

struct Stats {
    long long total_all = 0;
    long long total_n1 = 0;
    long long inj_count = 0;
    int max_corner_inj = -1;
    long long high_count = 0;
    long long high_inj = 0;
    long long corner_hist[64] = {0};
};

static Stats stats[MAXM+1];
static vector<array<int,3>> pts;
static vector<Triple> candidates[MAXM+1];
static int witness_a=-1, witness_b=-1, witness_c=-1;

static int count_corners(const SliceSeq& seq) {
    int C = 0;
    int K = (int)seq.size();
    for (int k = 0; k < K; ++k) {
        const Part& s = seq[k];
        int L = (int)s.size();
        for (int i = 0; i < L; ++i) {
            int h = s[i];
            int ni = (i + 1 < L) ? s[i+1] : 0;
            int nk = 0;
            if (k + 1 < K && i < (int)seq[k+1].size()) nk = seq[k+1][i];
            if (h > ni && h > nk) ++C;
        }
    }
    return C;
}

static void build_points(const SliceSeq& seq) {
    pts.clear();
    for (int k = 0; k < (int)seq.size(); ++k) {
        const Part& s = seq[k];
        for (int i = 0; i < (int)s.size(); ++i)
            for (int j = 0; j < s[i]; ++j)
                pts.push_back({i,j,k});
    }
}

static bool has_injection(int m) {
    unsigned char seen[MAXM+5];
    for (const Triple& t : candidates[m]) {
        memset(seen, 0, m);
        bool ok = true;
        for (const auto& p : pts) {
            int r = (t.a * p[0] + t.b * p[1] + t.c * p[2]) % m;
            if (seen[r]) { ok = false; break; }
            seen[r] = 1;
        }
        if (ok) {
            witness_a=t.a; witness_b=t.b; witness_c=t.c;
            return true;
        }
    }
    return false;
}

static void process_shape(const SliceSeq& seq, int m) {
    stats[m].total_all++;
    // n1=3 iff e2=(0,1,0), e1=(1,0,0), e3=(0,0,1) all present
    bool n1_3 = (seq[0][0] >= 2) && (seq[0].size() >= 2) && (seq.size() >= 2);
    if (!n1_3) return;
    stats[m].total_n1++;
    int C = count_corners(seq);
    int bd = corner_bound(m);
    if (C >= 0 && C < 64) stats[m].corner_hist[C]++;
    if (C > bd) stats[m].high_count++;
    if (m >= 4 && m <= 20) {
        build_points(seq);
        assert((int)pts.size() == m);
        bool inj = has_injection(m);
        if (inj) {
            stats[m].inj_count++;
            if (C > stats[m].max_corner_inj) stats[m].max_corner_inj = C;
        }
        if (inj && C > bd) stats[m].high_inj++;
    } else if (m >= 21 && m <= 30 && C > bd) {
        build_points(seq);
        assert((int)pts.size() == m);
        bool inj = has_injection(m);
        if (inj) stats[m].high_inj++;
    }
}

static void extend(SliceSeq& seq, int tot) {
    process_shape(seq, tot);
    if (tot >= MAXM) return;
    const Part last = seq.back();
    const vector<Part>& subs = subpartitions(last);
    for (const Part& sp : subs) {
        int sz = 0; for (int x : sp) sz += x;
        if (tot + sz <= MAXM) {
            seq.push_back(sp);
            extend(seq, tot + sz);
            seq.pop_back();
        }
    }
}

int main() {
    // MacMahon coefficients up to MAXM
    vector<long long> mac(MAXM+1, 0);
    mac[0] = 1;
    for (int k = 1; k <= MAXM; ++k)
        for (int rep = 0; rep < k; ++rep)
            for (int n = k; n <= MAXM; ++n)
                mac[n] += mac[n-k];

    for (int m = 4; m <= 30; ++m) candidates[m] = make_candidates(m);

    // enumerate all nonempty 3-variable downsets of size <= MAXM
    for (int n = 1; n <= MAXM; ++n) {
        vector<Part> roots;
        gen_partitions_rec(n, n, {}, roots);
        for (const Part& p : roots) {
            SliceSeq seq{p};
            extend(seq, n);
        }
    }

    // completeness controls: every size matches MacMahon
    for (int m = 1; m <= MAXM; ++m) {
        if (stats[m].total_all != mac[m]) {
            cerr << "MacMahon mismatch at m=" << m << ": got "
                 << stats[m].total_all << " want " << mac[m] << "\n";
            return 1;
        }
    }

    cout << "MacMahon plane-partition totals matched for all 1<=m<=30\n";
    // expected n1=3 totals and wild/corner checks
    const long long exp_n1[31] = {0,0,0,0,1,6,18,44,97,195,377,694,1251,2185,3765,6354,10607,17446,28449,45863,73400,116421,183472,287021,446472,690162,1061440,1623631,2472083,3745920,5652154};
    const long long exp_inj[21] = {0,0,0,0,1,6,18,43,91,165,273,426,630,890,1269,1584,2142,2643,3615,4042,5181};
    const int exp_maxC[21] = {0,0,0,0,3,3,3,4,4,5,5,5,5,6,6,6,7,7,7,7,7};
    const long long exp_high[13] = {60,172,604,111,328,985,2547,375,1095,3051,8043,20857,49695};
    for (int m = 1; m <= MAXM; ++m) {
        if (stats[m].total_n1 != exp_n1[m]) {
            cerr << "n1=3 count mismatch at m=" << m << ": got "
                 << stats[m].total_n1 << " want " << exp_n1[m] << "\n";
            return 1;
        }
    }
    for (int m = 4; m <= 20; ++m) {
        if (stats[m].inj_count != exp_inj[m]) {
            cerr << "injective count mismatch at m=" << m << ": got "
                 << stats[m].inj_count << " want " << exp_inj[m] << "\n";
            return 1;
        }
        if (stats[m].max_corner_inj != exp_maxC[m]) {
            cerr << "max corner injective mismatch at m=" << m << ": got "
                 << stats[m].max_corner_inj << " want " << exp_maxC[m] << "\n";
            return 1;
        }
    }
    for (int m = 18; m <= 30; ++m) {
        if (stats[m].high_count != exp_high[m-18]) {
            cerr << "high-corner count mismatch at m=" << m << ": got "
                 << stats[m].high_count << " want " << exp_high[m-18] << "\n";
            return 1;
        }
        if (stats[m].high_inj != 0) {
            cerr << "COUNTEREXAMPLE at m=" << m << " high_inj=" << stats[m].high_inj << "\n";
            return 1;
        }
    }

    cout << "size  total_n1=3  bound  high_C>Cbound  high_injective  injective_total  maxC_injective\n";
    for (int m = 4; m <= 30; ++m) {
        cout << "m=" << m
             << "  n1_3=" << stats[m].total_n1
             << "  bound=" << corner_bound(m)
             << "  high=" << stats[m].high_count
             << "  high_inj=" << stats[m].high_inj;
        if (m <= 20)
            cout << "  inj_total=" << stats[m].inj_count
                 << "  maxC_inj=" << stats[m].max_corner_inj;
        cout << "\n";
    }
    cout << "Exhaustive corner-bound verification m=4..30: NO COUNTEREXAMPLE; bound verified for all residue-injective |X1|=3 downsets.\n";
    cout << "Corner histograms (all |X1|=3 shapes, sizes 18..30):\n";
    for (int m = 18; m <= 30; ++m) {
        cout << " m=" << m << ":";
        for (int c = 1; c < 20; ++c) if (stats[m].corner_hist[c])
            cout << " " << c << ":" << stats[m].corner_hist[c];
        cout << "\n";
    }
    return 0;
}

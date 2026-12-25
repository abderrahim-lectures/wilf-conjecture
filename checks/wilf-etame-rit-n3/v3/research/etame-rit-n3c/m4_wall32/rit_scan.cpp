// Exact exhaustive enumeration of 3-variable downsets of size <= MAXM.
// Computes exact vm via verified greedy lower bound + exact subset DP when
// needed, then checks RIT and RIT_m exactly for every wild (|X1|=3) shape.
// This extended copy supports MAXM up to 32 with MEMBITS=28 (|V| <= 28).
//
// Build: g++ -O2 -std=c++17 -DMEMBITS=28 -o rit_scan rit_scan.cpp
// Run:   ./rit_scan 32 --dump
#include <bits/stdc++.h>
using namespace std;

static int MAXM;
static bool dumpWild = false;
#ifndef MEMBITS
#define MEMBITS 28
#endif
static int8_t memoArr[1 << MEMBITS];
static uint32_t seenArr[1 << MEMBITS];
static int maxVdp = 0;
static uint32_t stampCounter = 0;

struct Part { vector<uint8_t> rows; int size; };
static vector<Part> parts;
static map<string, int> partId;
static vector<vector<int>> subparts;

static string keyOf(const vector<uint8_t>& v) {
    string s; s.resize(v.size());
    for (size_t i = 0; i < v.size(); i++) s[i] = char(v[i]);
    return s;
}

static void collectParts(int total, int idx, int rem, int maxpart, vector<uint8_t>& cur) {
    if (rem == 0) {
        Part p; p.rows = cur; p.size = total; parts.push_back(p);
        return;
    }
    int mx = min(rem, maxpart);
    for (int v = mx; v >= 1; v--) {
        cur.push_back((uint8_t)v);
        collectParts(total, idx + 1, rem - v, v, cur);
        cur.pop_back();
    }
}

static void genSubs(const vector<uint8_t>& p, int pos, int prev, vector<uint8_t>& cur, vector<int>& out) {
    if (!cur.empty()) {
        auto it = partId.find(keyOf(cur));
        if (it != partId.end()) out.push_back(it->second);
    }
    if (pos >= (int)p.size()) return;
    int mx = min((int)p[pos], prev);
    for (int v = mx; v >= 1; v--) {
        cur.push_back((uint8_t)v);
        genSubs(p, pos + 1, v, cur, out);
        cur.pop_back();
    }
}

struct Shape {
    vector<pair<int,int>> seqSizes; // unused
    int m, n1, D;
};

struct GraphData {
    int V, loops, E;
    vector<array<int,3>> pts; // nonzero points
    // edges among vertex indices 0..V-1 with weight 1 or 2
    vector<array<int,3>> wedges; // (i,j,w)
};

static inline bool inX(const vector<const Part*>& seq, int a, int b, int c) {
    if (c < 0 || c >= (int)seq.size()) return false;
    const Part* p = seq[c];
    if (a < 0 || a >= (int)p->rows.size()) return false;
    return b >= 0 && b < (int)p->rows[a];
}

static GraphData buildGraph(const vector<const Part*>& seq) {
    GraphData gd;
    vector<array<int,3>> pts;
    for (int k = 0; k < (int)seq.size(); k++) {
        const Part* p = seq[k];
        for (int i = 0; i < (int)p->rows.size(); i++)
            for (int j = 0; j < (int)p->rows[i]; j++)
                pts.push_back({i, j, k});
    }
    // remove origin
    vector<array<int,3>> nz;
    for (auto &u : pts) if (u[0] || u[1] || u[2]) nz.push_back(u);
    int np = (int)nz.size();
    vector<char> isV(np, 0), isLoop(np, 0);
    vector<tuple<int,int>> rawEdges;
    for (int i = 0; i < np; i++) {
        for (int j = i; j < np; j++) {
            int sa = nz[i][0] + nz[j][0];
            int sb = nz[i][1] + nz[j][1];
            int sc = nz[i][2] + nz[j][2];
            if (inX(seq, sa, sb, sc)) {
                isV[i] = isV[j] = 1;
                if (i == j) isLoop[i] = 1;
                else rawEdges.push_back({i, j});
            }
        }
    }
    vector<int> vid(np, -1);
    int nV = 0;
    for (int i = 0; i < np; i++) if (isV[i]) vid[i] = nV++;
    gd.V = nV; gd.E = (int)rawEdges.size();
    gd.loops = 0;
    for (int i = 0; i < np; i++) if (isLoop[i]) gd.loops++;
    // dedupe edges by pair (max weight 2 anyway unique pairs)
    for (auto [i, j] : rawEdges) {
        int u = vid[i], v = vid[j];
        int w = (isLoop[i] ? 0 : 1) + (isLoop[j] ? 0 : 1);
        if (w > 0) {
            if (u > v) swap(u, v);
            gd.wedges.push_back({u, v, w});
        }
    }
    sort(gd.wedges.begin(), gd.wedges.end());
    gd.wedges.erase(unique(gd.wedges.begin(), gd.wedges.end()), gd.wedges.end());
    gd.pts = nz; // not vertex-indexed; kept for injection diffs
    return gd;
}

// exact weighted matching DP on V <= 21
static vector<vector<pair<int,int>>> dpAdj;
static int dpN;
static int solveMask(uint32_t mask) {
    if (mask == 0) return 0;
    if (seenArr[mask] == stampCounter) return memoArr[mask];
    int i = __builtin_ctz(mask);
    uint32_t m1 = mask & ~(1u << i);
    int best = solveMask(m1);
    for (auto &pr : dpAdj[i]) {
        int j = pr.first, w = pr.second;
        if ((m1 >> j) & 1u) {
            int val = w + solveMask(m1 & ~(1u << j));
            if (val > best) best = val;
        }
    }
    seenArr[mask] = stampCounter;
    memoArr[mask] = (int8_t)best;
    return best;
}

static int exactVM(const GraphData& gd) {
    int n = gd.V;
    if (n > MEMBITS) { cerr << "V too large for memo table: " << n << " > " << MEMBITS << "\n"; exit(4); }
    dpAdj.assign(n, {});
    for (auto &e : gd.wedges) {
        int u = e[0], v = e[1], w = e[2];
        dpAdj[u].push_back({v, w});
        dpAdj[v].push_back({u, w});
    }
    dpN = n;
    stampCounter++;
    if (stampCounter == 0) { memset(seenArr, 0, sizeof(seenArr)); stampCounter = 1; }
    uint32_t full = (1u << n) - 1;
    return gd.loops + solveMask(full);
}

static int greedyLB(const GraphData& gd) {
    int n = gd.V;
    vector<char> used(n, 0);
    int covered = gd.loops; // loops counted in formula
    vector<array<int,3>> w2, w1;
    for (auto &e : gd.wedges) {
        if (e[2] == 2) w2.push_back(e); else if (e[2] == 1) w1.push_back(e);
    }
    auto tryList = [&](vector<array<int,3>>& lst) {
        for (auto &e : lst) {
            int u = e[0], v = e[1], w = e[2];
            if (!used[u] && !used[v]) {
                used[u] = used[v] = 1;
                covered += w;
            }
        }
    };
    // vary order? simple: sort w2 by degree ascending maybe; just given order
    tryList(w2);
    tryList(w1);
    return covered;
}

// exact residue injection search mod mod (mod <= 63) on point set pts
static bool findInjection(const vector<array<int,3>>& pts, int mod, int &A, int &B, int &C) {
    int n = (int)pts.size();
    uint64_t full = (mod == 64) ? ~0ULL : ((1ULL << mod) - 1);
    static uint64_t maskTbl[64][64];
    for (int d = 0; d < mod; d++)
        for (int R = 0; R < mod; R++) {
            uint64_t mk = 0;
            for (int c = 0; c < mod; c++)
                if (((long long)R + (long long)d * c) % mod == 0) mk |= 1ULL << c;
            maskTbl[d][R] = mk;
        }
    // dedupe diffs mod mod, omitting zero vector
    vector<array<int,3>> diffs;
    {
        set<array<int,3>> ds;
        for (int i = 0; i < n; i++) {
            // difference from the origin (which is in X but not in pts)
            int dx0 = pts[i][0] % mod; if (dx0 < 0) dx0 += mod;
            int dy0 = pts[i][1] % mod; if (dy0 < 0) dy0 += mod;
            int dz0 = pts[i][2] % mod; if (dz0 < 0) dz0 += mod;
            if (dx0 || dy0 || dz0) ds.insert({dx0, dy0, dz0});
            for (int j = 0; j < i; j++) {
                int dx = (pts[i][0] - pts[j][0]) % mod; if (dx < 0) dx += mod;
                int dy = (pts[i][1] - pts[j][1]) % mod; if (dy < 0) dy += mod;
                int dz = (pts[i][2] - pts[j][2]) % mod; if (dz < 0) dz += mod;
                if (dx || dy || dz) ds.insert({dx, dy, dz});
            }
        }
        diffs.assign(ds.begin(), ds.end());
    }
    for (int a = 0; a < mod; a++) {
        for (int b = 0; b < mod; b++) {
            uint64_t bad = 0;
            bool ok = true;
            for (auto &d : diffs) {
                int R = (int)(((long long)d[0] * a + (long long)d[1] * b) % mod);
                if (d[2] == 0) {
                    if (R == 0) { ok = false; break; }
                } else {
                    bad |= maskTbl[d[2]][R];
                    if (bad == full) { ok = false; break; }
                }
            }
            if (ok) {
                for (int c = 0; c < mod; c++) {
                    if (!((bad >> c) & 1ULL)) { A = a; B = b; C = c; return true; }
                }
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    MAXM = (argc > 1) ? atoi(argv[1]) : 20;
    if (argc > 2 && string(argv[2]) == "--dump") dumpWild = true;
    // extended scan: supports MAXM=32 with MEMBITS=28 (|V| <= MAXM-4 <= 28)
    // generate all partitions of size 1..MAXM
    for (int s = 1; s <= MAXM; s++) {
        vector<uint8_t> cur;
        collectParts(s, 0, s, s, cur);
    }
    // assign ids grouped; map key
    for (int i = 0; i < (int)parts.size(); i++) partId[keyOf(parts[i].rows)] = i;
    // sort parts by size then lex? not needed
    subparts.assign(parts.size(), {});
    for (int i = 0; i < (int)parts.size(); i++) {
        vector<uint8_t> cur;
        genSubs(parts[i].rows, 0, 255, cur, subparts[i]);
        // remove self? keeping self is right (next slice can equal current)
    }
    // MacMahon plane-partition coefficients prod_{k>=1}(1-q^k)^(-k), computed exactly
    vector<long long> mac(MAXM + 1, 0);
    mac[0] = 1;
    for (int k = 1; k <= MAXM; k++)
        for (int rep = 0; rep < k; rep++)
            for (int n = k; n <= MAXM; n++)
                mac[n] += mac[n - k];
    long long totalByM[64] = {0};
    long long n1ByM[64] = {0};
    long long wildByM[64] = {0};
    long long wildCount = 0, tameCount = 0, dpCalls = 0, windowChecks = 0;
    long long tHist[64] = {0};
    long long marginHist[128] = {0};
    bool anyViolation = false;
    struct WildRec { int m,D,vm,margin,corners,t; vector<pair<int,int>> seq; };
    vector<WildRec> wilds;

    vector<const Part*> seq;
    long long shapeCount = 0;

    function<void(int)> eval = [&](int tot) {
        shapeCount++;
        totalByM[tot]++;
        // n1 from seq: e1=(1,0,0), e2=(0,1,0) from seq[0]; e3=(0,0,1) from seq.size()>=2
        int n1 = 0;
        const Part* p0 = seq[0];
        if (p0->rows.size() >= 2) n1++;          // (1,0,0)
        if (p0->rows[0] >= 2) n1++;              // (0,1,0)
        if (seq.size() >= 2) n1++;               // (0,0,1)
        if (n1 != 3) return;
        n1ByM[tot]++;
        int m = tot;
        int D = m - 4;
        // build graph & greedy LB
        // convert vector<const Part*> to GraphData builder expects same
        // (buildGraph recomputes points)
        // We inline build by calling helper (takes seq)
        GraphData gd = buildGraph(seq);
        int lb = greedyLB(gd);
        int vm;
        if (2 * lb >= D) {
            // certified matching covers >= ceil(D/2)? need 2*vm >= D; lb<=vm
            // if 2*lb >= D then RIT holds (margin >=0), shape tame.
            tameCount++;
            return;
        }
        vm = exactVM(gd);
        dpCalls++;
        if (gd.V > maxVdp) maxVdp = gd.V;
        int margin = 4 * vm - 2 * D;
        if (margin >= 0) { tameCount++; return; }
        // wild
        wildCount++;
        wildByM[m]++;
        int t = 0;
        while ((4 + t) * vm < 2 * D) t++;
        if (t >= 64) { cerr << "window too large\n"; exit(3); }
        tHist[t]++;
        if (margin > -64 && margin < 0) marginHist[-margin]++;
        // check injection in all forbidden window moduli
        bool inj = false; int wa=-1,wb=-1,wc=-1,wmod=-1;
        for (int mod = m; mod < m + t; mod++) {
            windowChecks++;
            int a,b,c;
            if (findInjection(gd.pts, mod, a, b, c)) {
                inj = true; wa=a; wb=b; wc=c; wmod=mod; break;
            }
        }
        if (inj) {
            anyViolation = true;
            cout << "RIT_M VIOLATION m=" << m << " D=" << D << " vm=" << vm
                 << " margin=" << margin << " t=" << t << " mod=" << wmod
                 << " map=" << wa << "," << wb << "," << wc << " seq=";
            for (int k = 0; k < (int)seq.size(); k++) {
                cout << ((k) ? ";" : "");
                for (int i = 0; i < (int)seq[k]->rows.size(); i++) {
                    if (i) cout << ",";
                    cout << (int)seq[k]->rows[i];
                }
            }
            cout << "\n";
        }
        if (dumpWild) {
            cout << "W " << m << " " << D << " " << vm << " " << margin << " " << t << " ";
            for (int k = 0; k < (int)seq.size(); k++) {
                if (k) cout << ";";
                for (int i = 0; i < (int)seq[k]->rows.size(); i++) {
                    if (i) cout << ",";
                    cout << (int)seq[k]->rows[i];
                }
            }
            cout << "\n";
        }
    };

    // recursive enumeration over slice sequences
    function<void(int)> rec = [&](int tot) {
        eval(tot);
        if (tot >= MAXM) return;
        const Part* last = seq.back();
        int lastId = -1;
        // find id via map (could store id in seq to avoid map)
        auto it = partId.find(keyOf(last->rows));
        lastId = it->second;
        for (int qid : subparts[lastId]) {
            const Part* q = &parts[qid];
            if (q->size <= 0) continue;
            if (tot + q->size > MAXM) continue;
            seq.push_back(q);
            rec(tot + q->size);
            seq.pop_back();
        }
    };

    for (int pid = 0; pid < (int)parts.size(); pid++) {
        if (parts[pid].size > MAXM) continue;
        seq.clear();
        seq.push_back(&parts[pid]);
        rec(parts[pid].size);
    }

    cout << "MAXM=" << MAXM << " shapes=" << shapeCount << " (MacMahon sum=";
    long long msum = 0; for (int m=1;m<=MAXM;m++) msum += mac[m];
    cout << msum << ")\n";
    bool countsOK = true;
    for (int m = 1; m <= MAXM; m++) {
        if (totalByM[m] != mac[m]) countsOK = false;
    }
    cout << "MacMahon counts match: " << (countsOK ? "YES" : "NO") << "\n";
    cout << "totals by m:";
    for (int m = 1; m <= MAXM; m++) cout << " " << m << ":" << totalByM[m];
    cout << "\n";
    cout << "n1=3 counts:";
    for (int m = 1; m <= MAXM; m++) cout << " " << m << ":" << n1ByM[m];
    cout << "\n";
    cout << "wild total=" << wildCount << " by m:";
    for (int m = 1; m <= MAXM; m++) if (wildByM[m]) cout << " " << m << ":" << wildByM[m];
    cout << "\n";
    cout << "wild margin histogram (absolute negative margin):";
    for (int x = 1; x < 64; x++) if (marginHist[x]) cout << " -" << x << ":" << marginHist[x];
    cout << "\n";
    cout << "wild forbidden-window length t histogram:";
    for (int x = 1; x < 64; x++) if (tHist[x]) cout << " " << x << ":" << tHist[x];
    cout << "\n";
    cout << "dpCalls=" << dpCalls << " maxVdp=" << maxVdp << " windowChecks=" << windowChecks
         << " violations=" << (anyViolation ? 1 : 0) << "\n";
    return anyViolation ? 1 : 0;
}

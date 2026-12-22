// Exact extra filters on residual JSONL lists: closure_top2, torsion
// class_bound, sidon21.  Reuses the exact integer implementations from
// research/completion-pq-gapj-4/code/completion_pref.cpp (unchanged,
// main renamed) and parses residual JSONL lines.
#define main completion_pref_original_main
#include "completion_pref_src.cpp"
#undef main

#include <fstream>
#include <sstream>

static int get_int(const string& line, const string& key) {
    size_t p = line.find("\"" + key + "\"");
    if (p == string::npos) return INT_MIN;
    p = line.find(':', p);
    if (p == string::npos) return INT_MIN;
    return (int)strtol(line.c_str() + p + 1, nullptr, 10);
}

static vector<int> get_list(const string& line, const string& key) {
    vector<int> out;
    size_t p = line.find("\"" + key + "\"");
    if (p == string::npos) return out;
    p = line.find('[', p);
    if (p == string::npos) return out;
    size_t e = line.find(']', p);
    string sub = line.substr(p + 1, e - p - 1);
    stringstream ss(sub);
    string tok;
    while (getline(ss, tok, ',')) {
        if (tok.empty()) continue;
        out.push_back((int)strtol(tok.c_str(), nullptr, 10));
    }
    return out;
}


static int pany_ss(const vector<int>& lam, int q) {
    vector<int> ls = lam; sort(ls.rbegin(), ls.rend());
    vector<int> rest(ls.begin() + min<int>(2, ls.size()), ls.end());
    const int MAXV = 256;
    int cnt[MAXV]; memset(cnt, 0, sizeof(cnt));
    for (int v : rest) if (v < MAXV) cnt[v]++;
    vector<int> vals;
    for (int v = 0; v < MAXV; ++v) if (cnt[v]) vals.push_back(v);
    vector<int> vset = ls;
    long long tot = 0;
    for (size_t i = 0; i < vals.size(); ++i) {
        int a = vals[i], na = cnt[a];
        long long mult = 1LL * na * (na + 1) / 2;
        bool ok = false;
        for (int c : vset) if (feas_simple(a, a, c, q)) { ok = true; break; }
        if (!ok && feas_simple(a, a, 0, q)) ok = true;
        if (ok) tot += mult;
        for (size_t j = i + 1; j < vals.size(); ++j) {
            int b = vals[j];
            bool ok2 = false;
            for (int c : vset) if (feas_simple(a, b, c, q)) { ok2 = true; break; }
            if (!ok2 && feas_simple(a, b, 0, q)) ok2 = true;
            if (ok2) tot += 1LL * na * cnt[b];
        }
    }
    return (int)tot;
}

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: extra_filter IN.jsonl OUT_surv.jsonl\n"; return 1; }
    ifstream in(argv[1]);
    ofstream out(argv[2]);
    string line;
    long long n = 0, kclo = 0, ktor = 0, ksid = 0, ksmall = 0, nsurv = 0, kp3 = 0;
    long long bounds_ge = 0;
    while (getline(in, line)) {
        if (line.empty()) continue;
        int q = get_int(line, "q");
        int m = get_int(line, "m");
        int T = get_int(line, "T");
        vector<int> lam = get_list(line, "lam");
        sort(lam.rbegin(), lam.rend());
        n++;
        bool any = false, alltor = false;
        bool killed = closure_top2(lam, q, m, any, alltor);
        if (killed) { kclo++; continue; }
        if (alltor && m % 3 == 0) {
            int k = m / 3;
            int A0 = lam[0], B0 = (lam.size() > 1 ? lam[1] : 0);
            int best = -1000000;
            bool safe = true;
            vector<pair<int,int>> orients = {{A0, B0}};
            if (A0 != B0) orients.push_back({B0, A0});
            for (auto& AB : orients) {
                for (int rstar = 1; rstar < m && safe; ++rstar) {
                    if (rstar == k || rstar == 2 * k) continue;
                    bool sf = true;
                    int v = class_bound(lam, q, m, rstar, AB.first, AB.second, sf);
                    if (!sf) { safe = false; break; }
                    if (v > best) best = v;
                }
                if (!safe) break;
            }
            if (safe) {
                if (best < T) { ktor++; continue; }
                bounds_ge++;
            } else {
                ksmall++;
                int pss = pany_ss(lam, q);
                if (2 * (m / 3) - 1 + pss < T) { kp3++; continue; }
            }
        }
        Stats st = compute_stats(lam, q);
        if (sidon21_applicable(lam, q, m, st.Pany, T)) { ksid++; continue; }
        nsurv++;
        out << line << "\n";
    }
    cout << "input=" << n << " killed_closure=" << kclo
         << " killed_torsion=" << ktor << " torsion_bound_ge_T=" << bounds_ge
         << " torsion_smallsmall=" << ksmall
         << " killed_sidon=" << ksid << " killed_p3=" << kp3 << " survivors=" << nsurv << "\n";
    return 0;
}

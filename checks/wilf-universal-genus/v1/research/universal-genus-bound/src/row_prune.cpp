// Exact integer checker/pruner for top-heavy signature rows under the universal
// inequality g >= 2m - e - 1, i.e. (q-2)m + e + 1 - rho - L >= 0.
// Row format (topheavy): L, alpha_1..alpha_{q-1}, p_2..p_{q-1},
// n, D, delta, alpha_q, p_q, m, e, rho, 0, 0.
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: row_prune q L [bad_out][sample_out]\n"; return 2; }
    int q = atoi(argv[1]);
    long long L = atoll(argv[2]);
    FILE* badout = (argc >= 4 && string(argv[3]) != "-") ? fopen(argv[3], "w") : nullptr;
    FILE* sample = (argc >= 5 && string(argv[4]) != "-") ? fopen(argv[4], "w") : nullptr;
    string line;
    long long rows = 0, bad = 0, eq = 0;
    long long min_slack = LLONG_MAX, max_slack = LLONG_MIN;
    long long min_m = LLONG_MAX, max_m = LLONG_MIN;
    long long min_rho = LLONG_MAX, max_rho = LLONG_MIN;
    long long min_e = LLONG_MAX, max_e = LLONG_MIN;
    unordered_map<string, int> key_bad; // 1 if any bad row
    unordered_set<string> keys;
    keys.reserve(200000); key_bad.reserve(50000);
    vector<long long> t;
    while (getline(cin, line)) {
        if (line.empty()) continue;
        t.clear();
        const char* p = line.c_str();
        while (*p) {
            while (*p == ' ' || *p == '\t' || *p == '\r') p++;
            if (!*p) break;
            char* end;
            long long v = strtoll(p, &end, 10);
            if (end == p) break;
            t.push_back(v); p = end;
        }
        if ((int)t.size() < 2*q + 6) continue;
        int idx = 2*q - 2;
        long long n = t[idx], D = t[idx+1], delta = t[idx+2], aq = t[idx+3];
        long long pq = t[idx+4], m = t[idx+5], e = t[idx+6], rho = t[idx+7];
        string key;
        for (int i = 1; i < q; i++) { key += to_string(t[i]); key += ','; }
        key += '|';
        for (int i = q; i < 2*q - 2; i++) { key += to_string(t[i]); key += ','; }
        key += '|'; key += to_string(aq);
        keys.insert(key);
        long long slack = (long long)(q)*m - rho - L - (2*m - e - 1);
        long long slack2 = (long long)(q-2)*m + e + 1 - rho - L;
        if (slack != slack2) { cerr << "FORMULA MISMATCH\n"; return 3; }
        rows++;
        min_slack = min(min_slack, slack); max_slack = max(max_slack, slack);
        min_m = min(min_m, m); max_m = max(max_m, m);
        min_rho = min(min_rho, rho); max_rho = max(max_rho, rho);
        min_e = min(min_e, e); max_e = max(max_e, e);
        if (slack < 0) {
            bad++;
            key_bad[key] = 1;
            if (badout) fprintf(badout, "%s\n", line.c_str());
            if (sample && bad <= 20) fprintf(sample, "%s\n", line.c_str());
        } else if (slack == 0) eq++;
    }
    cout << "q=" << q << " L=" << L << " rows=" << rows
         << " bad_rows=" << bad << " eq_rows=" << eq
         << " keys=" << keys.size() << " bad_keys=" << key_bad.size()
         << " min_slack=" << min_slack << " max_slack=" << max_slack
         << " m=[" << min_m << "," << max_m << "] e=[" << min_e << "," << max_e
         << "] rho=[" << min_rho << "," << max_rho << "]\n";
    if (badout) fclose(badout);
    if (sample) fclose(sample);
    return 0;
}

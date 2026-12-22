// Exact order-3 cycle DP (C++ port of baseline/order3_dp.py).
// Exact 64-bit integer arithmetic only. No floating point.
// Input (stdin): one job per line: m A1 A2 r1,r2,...   (rest may be empty or "-")
// Output (stdout): m A1 A2 rest maxD info=(rho,Au,Av,Dspecial,dpfull)
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

struct Job { int m, A1, A2; vector<int> rest; };

static int maxD_order3(const Job& job, string& info_out) {
    int m = job.m, A1 = job.A1, A2 = job.A2;
    if (m % 3 != 0) return -2;
    int u = m / 3, v = 2 * u;
    vector<int> vals(job.rest.begin(), job.rest.end());
    sort(vals.begin(), vals.end());
    vals.erase(unique(vals.begin(), vals.end()), vals.end());
    int nv = (int)vals.size();
    // multiplicities
    vector<int> mult(nv, 0);
    for (int x : job.rest) {
        int idx = lower_bound(vals.begin(), vals.end(), x) - vals.begin();
        mult[idx]++;
    }
    // mixed radix encoding for counts 0..mult[i]
    vector<ll> radix(nv + 1, 1);
    for (int i = 0; i < nv; ++i) radix[i + 1] = radix[i] * (mult[i] + 1);
    ll full_state = 0;
    for (int i = 0; i < nv; ++i) full_state += (ll)mult[i] * radix[i];
    int best = -1;
    int best_rho=-1,best_Au=-1,best_Av=-1,best_Ds=-1,best_dp=-1;
    vector<pair<int,int>> orientations;
    orientations.push_back({A1, A2});
    if (A1 != A2) orientations.push_back({A2, A1});

    vector<int> delta(m, 0), dloc(m, 0);
    vector<int> res(3), allowed[3];
    struct Opt { ll state; int locD; int a,b,c; };
    vector<vector<int>> cyc_res;
    // precompute cycle residues x=1..u-1
    vector<array<int,3>> cycles;
    for (int x = 1; x < u; ++x) cycles.push_back({x, x + u, x + 2 * u});

    for (int rho = 0; rho < m - 1; ++rho) {
        int rstar = m - 1 - rho;
        if (rstar == u || rstar == v) continue;
        for (int r = 1; r < m; ++r) delta[r] = (r > rstar) ? 1 : 0;
        for (auto [Au, Av] : orientations) {
            if (delta[u] > Au - 1) continue;
            if (delta[v] > Av - 1) continue;
            int eta_uu = 2 * delta[u] - delta[v];
            if (Av > 2 * Au - eta_uu) continue;
            int eta_vv = 2 * delta[v] - delta[u] - 1;
            if (Au > 2 * Av - eta_vv) continue;
            int Dspecial = 0;
            if (Au - Av == eta_uu - Au) Dspecial++;
            if (Av - Au == eta_vv - Av) Dspecial++;
            // DP over cycles
            vector<ll> dp_states;
            vector<int> dp_vals;
            dp_states.push_back(0);
            dp_vals.push_back(0);
            bool feasible = true;
            for (auto &cyc : cycles) {
                int r0 = cyc[0], r1 = cyc[1], r2 = cyc[2];
                // allowed values at each position
                for (int pos = 0; pos < 3; ++pos) {
                    int r = cyc[pos];
                    allowed[pos].clear();
                    if (r == rstar) allowed[pos].push_back(0);
                    else { allowed[pos].push_back(0); for (int x : vals) allowed[pos].push_back(x); }
                }
                // generate local options
                vector<Opt> opts;
                int n0=allowed[0].size(), n1=allowed[1].size(), n2=allowed[2].size();
                for (int ia=0; ia<n0; ++ia) {
                    int a=allowed[0][ia];
                    for (int ib=0; ib<n1; ++ib) {
                        int b=allowed[1][ib];
                        for (int ic=0; ic<n2; ++ic) {
                            int c=allowed[2][ic];
                            // count usage
                            ll use_state = 0;
                            bool okuse = true;
                            int arr[3] = {a,b,c};
                            // count per value
                            int used_cnt[16]; // nv <= 15 assumed; fallback vector if needed
                            vector<int> used(nv, 0);
                            for (int t=0;t<3;t++) {
                                int x=arr[t]; if (x==0) continue;
                                int idx = lower_bound(vals.begin(), vals.end(), x) - vals.begin();
                                used[idx]++;
                                if (used[idx] > mult[idx]) { okuse=false; break; }
                            }
                            if (!okuse) continue;
                            for (int i=0;i<nv;i++) use_state += (ll)used[i]*radix[i];
                            // assign dloc for cycle residues
                            dloc[r0]=a; dloc[r1]=b; dloc[r2]=c;
                            bool ok = true;
                            for (int pos=0; pos<3 && ok; ++pos) {
                                int j = cyc[pos];
                                int dj = dloc[j];
                                // u-source
                                int tu = (j + u) % m;
                                int eps_u = (j + u >= m) ? 1 : 0;
                                int etu = delta[u] + delta[j] - delta[tu] - eps_u;
                                if (dloc[tu] < dj - Au + etu) { ok=false; break; }
                                int tv = (j + v) % m;
                                int eps_v = (j + v >= m) ? 1 : 0;
                                int etv = delta[v] + delta[j] - delta[tv] - eps_v;
                                if (dloc[tv] < dj - Av + etv) { ok=false; break; }
                            }
                            if (!ok) continue;
                            int locD = 0;
                            for (int pos=0; pos<3; ++pos) {
                                int r = cyc[pos];
                                int ju = (r - u + m) % m;
                                int jv = (r - v + 2*m) % m;
                                int eps_u = (ju + u >= m) ? 1 : 0;
                                int etu = delta[u] + delta[ju] - delta[r] - eps_u;
                                int eps_v = (jv + v >= m) ? 1 : 0;
                                int etv = delta[v] + delta[jv] - delta[r] - eps_v;
                                bool dec = false;
                                if (dloc[r] - dloc[ju] == etu - Au) dec = true;
                                if (dloc[r] - dloc[jv] == etv - Av) dec = true;
                                if (dec) locD++;
                            }
                            opts.push_back({use_state, locD, a, b, c});
                        }
                    }
                }
                if (opts.empty()) { feasible=false; break; }
                // merge duplicate use_state keeping max locD
                sort(opts.begin(), opts.end(), [](const Opt&x, const Opt&y){return x.state<y.state;});
                vector<Opt> merged;
                for (auto &o : opts) {
                    if (!merged.empty() && merged.back().state == o.state) {
                        if (o.locD > merged.back().locD) merged.back().locD = o.locD;
                    } else merged.push_back(o);
                }
                // DP transition
                unordered_map<ll,int> ndp;
                ndp.reserve(dp_states.size() * 2 + 16);
                for (size_t si=0; si<dp_states.size(); ++si) {
                    ll st = dp_states[si]; int cur = dp_vals[si];
                    for (auto &o : merged) {
                        // decode and add counts; check bounds
                        ll ns = 0; ll tmp = st + o.state;
                        // Need digit-wise check; decode st and o.state
                        bool ok=true;
                        ll s1 = st, s2 = o.state;
                        for (int i=0;i<nv;i++) {
                            int d1 = (int)((s1 / radix[i]) % (mult[i]+1));
                            int d2 = (int)((s2 / radix[i]) % (mult[i]+1));
                            if (d1 + d2 > mult[i]) { ok=false; break; }
                            ns += (ll)(d1+d2)*radix[i];
                        }
                        if (!ok) continue;
                        int nvval = cur + o.locD;
                        auto it = ndp.find(ns);
                        if (it == ndp.end() || nvval > it->second) ndp[ns] = nvval;
                    }
                }
                if (ndp.empty()) { feasible=false; break; }
                dp_states.clear(); dp_vals.clear();
                dp_states.reserve(ndp.size()); dp_vals.reserve(ndp.size());
                for (auto &kv : ndp) { dp_states.push_back(kv.first); dp_vals.push_back(kv.second); }
            }
            if (!feasible) continue;
            // find full_state
            for (size_t si=0; si<dp_states.size(); ++si) {
                if (dp_states[si] == full_state) {
                    int tot = dp_vals[si] + Dspecial;
                    if (tot > best) {
                        best = tot; best_rho=rho; best_Au=Au; best_Av=Av;
                        best_Ds=Dspecial; best_dp=dp_vals[si];
                    }
                    break;
                }
            }
        }
    }
    char buf[128];
    snprintf(buf, sizeof(buf), "(%d,%d,%d,%d,%d)", best_rho,best_Au,best_Av,best_Ds,best_dp);
    info_out = buf;
    return best;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    while (getline(cin, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        Job job;
        string reststr;
        if (!(iss >> job.m >> job.A1 >> job.A2 >> reststr)) continue;
        job.rest.clear();
        if (reststr != "-" && !reststr.empty()) {
            stringstream ss(reststr);
            string tok;
            while (getline(ss, tok, ',')) if (!tok.empty()) job.rest.push_back(stoi(tok));
        }
        string info;
        int d = maxD_order3(job, info);
        printf("%d %d %d ", job.m, job.A1, job.A2);
        for (size_t i=0;i<job.rest.size();++i) printf("%s%d", i?",":"", job.rest[i]);
        printf(" %d %s\n", d, info.c_str());
        fflush(stdout);
    }
    return 0;
}

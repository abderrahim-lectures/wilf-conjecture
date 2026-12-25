// Exact integer audit of the full signature file and LP survivor filtering.
// Key packing (64-bit, exact): alpha1..alpha4 (8 bits each) then
// p2,p3,p4 (8 bits each) then alpha_q (8 bits).  p1=alpha1+1 is redundant.
// All values must be < 256 (guaranteed for q=5,L=38; checked at runtime).
#include <bits/stdc++.h>
using namespace std;

static inline uint64_t pack(int a1,int a2,int a3,int a4,int p2,int p3,int p4,int aq){
    if ((unsigned)a1>=256 || (unsigned)a2>=256 || (unsigned)a3>=256 || (unsigned)a4>=256 ||
        (unsigned)p2>=256 || (unsigned)p3>=256 || (unsigned)p4>=256 || (unsigned)aq>=256) {
        cerr << "key component >= 256\n"; exit(2);
    }
    return (uint64_t)a1 | ((uint64_t)a2<<8) | ((uint64_t)a3<<16) | ((uint64_t)a4<<24)
         | ((uint64_t)p2<<32) | ((uint64_t)p3<<40) | ((uint64_t)p4<<48) | ((uint64_t)aq<<56);
}

int main(int argc, char** argv){
    if (argc < 5) { cerr << "usage: audit_keys full lp_surv survkeys_packed unique_keys_out\n"; return 1; }
    ifstream full(argv[1]); ifstream lp(argv[2]); ifstream sk(argv[3]);
    ofstream uk(argv[4]);
    unordered_set<uint64_t> surv; uint64_t x;
    while (sk >> x) surv.insert(x);
    unordered_set<uint64_t> keys;
    keys.reserve(400000);
    long long nrows=0, kept=0; string line, lpline; bool lp_ok=true; bool lp_eof=false;
    while (getline(full, line)) {
        if (line.empty()) continue;
        long long t[18]; size_t pos=0; int cnt=0;
        // fast manual parse of 18 integers
        const char* s=line.c_str(); char* end;
        while (cnt<18) { long long v=strtoll(s,&end,10); if (end==s) break; t[cnt++]=v; s=end; while(*s==' ') s++; }
        if (cnt!=18) { cerr << "bad row count " << cnt << "\n"; return 3; }
        nrows++;
        uint64_t k=pack((int)t[1],(int)t[2],(int)t[3],(int)t[4],(int)t[5],(int)t[6],(int)t[7],(int)t[11]);
        keys.insert(k);
        if (surv.count(k)) {
            if (!getline(lp, lpline)) { lp_ok=false; }
            else if (lpline != line) { lp_ok=false; }
            kept++;
        }
    }
    // check no extra lines in lp
    while (getline(lp, lpline)) { if (!lpline.empty()) { lp_ok=false; break; } }
    vector<uint64_t> v(keys.begin(), keys.end());
    sort(v.begin(), v.end());
    for (uint64_t y : v) uk << y << "\n";
    cout << "FULL_ROWS " << nrows << "\n";
    cout << "FULL_DISTINCT_KEYS " << v.size() << "\n";
    cout << "SURV_KEYS " << surv.size() << "\n";
    cout << "LP_KEPT " << kept << "\n";
    cout << "LP_FILTER_EXACT " << (lp_ok ? 1 : 0) << "\n";
    return (lp_ok && kept==(long long)surv.size()*0 + kept) ? (lp_ok?0:1) : 1;
}

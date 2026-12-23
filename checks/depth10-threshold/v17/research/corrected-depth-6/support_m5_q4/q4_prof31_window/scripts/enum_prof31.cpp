// Exact exhaustive enumeration, q=4, n=4, support-{1,2}, profile (p1,p2,p3)=(3,1,0),
// S = <m, m+u, m+w, 2m+v> U [c,inf), c=4m-rho.
// All m in [5,M], all rho in [0,m-1].  Exact 64-bit integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF=(ll)4e18;

struct Res { bool ok; ll W0; int eta[5]; int p4; };

static Res eval_fast(int m, int rho, int u, int w, int v) {
    ll c = 4LL*m - rho;
    ll gx = m+u, gy = m+w, gz = 2LL*m + v;
    int R = m - rho;
    if (u <= 0 || w <= u || w > R-1) return {false,0,{0,0,0,0,0},0};
    if (v < -rho || v > R-1 || v == 0) return {false,0,{0,0,0,0,0},0};
    if (gx >= c || gy >= c || gz >= c || gx <= m || gy <= m || gz <= m) return {false,0,{0,0,0,0,0},0};
    int res[3] = {u % m, w % m, ((v % m) + m) % m};
    if (res[0]==0 || res[1]==0 || res[2]==0) return {false,0,{0,0,0,0,0},0};
    if (res[0]==res[1] || res[0]==res[2] || res[1]==res[2]) return {false,0,{0,0,0,0,0},0};
    // Enumerate all multisets of x,y,z of total size <= 4 and value < c+m.
    // Compute for each residue the minimum monoid value and its minimum size.
    vector<ll> minv(m, INF); vector<int> minsz(m, 99);
    minv[0] = 0; minsz[0] = 0;
    for (int cz = 0; cz <= 4; cz++) {
        int rem = 4 - cz; // total size <=4 (lev weights: z is one generator)
        for (int a = 0; a <= rem; a++) for (int b = 0; a+b+cz <= 4; b++) {
            int sz = a + b + cz;
            if (sz < 1) continue;
            ll val = a*gx + b*gy + cz*gz;
            if (val >= c + m) continue;
            int r = (int)(val % m);
            if (val < minv[r] || (val == minv[r] && sz < minsz[r])) {
                minv[r] = val; minsz[r] = sz;
            }
        }
    }
    // Apéry set: w_r = min(monoid min, cap element c + ((r-c) mod m)) for r != 0.
    vector<ll> wr(m, INF); wr[0] = 0;
    for (int r = 1; r < m; r++) {
        ll cap = c + ((r - (c % m) + m) % m);
        wr[r] = min(minv[r], cap);
    }
    auto inS = [&](ll y)->bool { if (y < 0) return false; return y >= wr[(int)(y % m)]; };
    // conductor exactly c: c-1 not in S
    if (inS(c - 1)) return {false,0,{0,0,0,0,0},0};
    // Check all four generators are primitive in the numerical semigroup S.
    // m is primitive (multiplicity).  x,y primitive automatically if u,w<m; verify anyway.
    if (inS(gx - m) || inS(gy - m)) return {false,0,{0,0,0,0,0},0};
    if (inS(gz - m) || inS(gz - gx) || inS(gz - gy)) return {false,0,{0,0,0,0,0},0};
    // Also check x,y not decomposable via z or each other (all smaller positive S elems < m or = m/x/y)
    if (inS(gx - gy) || inS(gx - gz)) return {false,0,{0,0,0,0,0},0};
    if (inS(gy - gx) || inS(gy - gz)) return {false,0,{0,0,0,0,0},0};
    // Compute eta_j and p4; verify profile levels: m,x,y in I1, z in I2.
    int eta[5] = {0,0,0,0,0}; int p4 = 0;
    for (int r = 1; r < m; r++) {
        ll val = wr[r];
        int lev = (int)((val + rho) / m);
        if (lev < 1 || lev > 4) return {false,0,{0,0,0,0,0},0};
        if (lev == 4) {
            bool dec = (minv[r] <= val);
            if (dec) eta[4]++; else p4++;
        } else if (lev >= 2) {
            bool prim = (val == gx || val == gy || val == gz);
            if (!prim) eta[lev]++;
        }
    }
    // Verify the level of the four primitives (m, gx, gy in I1; gz in I2)
    if ((ll)m + rho < m || (ll)m + rho >= 2LL*m) return {false,0,{0,0,0,0,0},0};
    if ((gx + rho) / m != 1 || (gy + rho) / m != 1) return {false,0,{0,0,0,0,0},0};
    if ((gz + rho) / m != 2) return {false,0,{0,0,0,0,0},0};
    int dq = 1 + 2 + (1 + eta[2]) + eta[3] + eta[4];
    ll L = 4 + 6 + 2LL*(1 + eta[2]) + eta[3];
    ll W0 = 4*L - 4LL*dq + rho;
    ll chk = rho + 32 + 4*eta[2] - 4*eta[4];
    if (chk != W0) { cerr << "identity fail\n"; exit(2); }
    Res Rst; Rst.ok=true; Rst.W0=W0; Rst.p4=p4; for(int j=0;j<5;j++) Rst.eta[j]=eta[j];
    return Rst;
}

int main(int argc, char** argv) {
    int M = argc > 1 ? atoi(argv[1]) : 50;
    ll count = 0, best = INF;
    int bm=0, brho=0, bu=0, bw=0, bv=0, beta[5]={0}, bp4=0;
    ll count_rho_max = 0;
    for (int m = 5; m <= M; m++) {
        for (int rho = 0; rho < m; rho++) {
            ll cnt_rho = 0;
            int top = m - rho - 1;
            if (top < 2) continue;
            for (int u = 1; u <= top; u++) for (int w = u+1; w <= top; w++) {
                for (int v = -rho; v <= top; v++) {
                    if (v == 0) continue;
                    Res Rst = eval_fast(m, rho, u, w, v);
                    if (!Rst.ok) continue;
                    count++; cnt_rho++;
                    if (Rst.W0 < best) {
                        best = Rst.W0; bm=m; brho=rho; bu=u; bw=w; bv=v; bp4=Rst.p4;
                        for (int j=0;j<5;j++) beta[j]=Rst.eta[j];
                    }
                }
            }
            count_rho_max = max(count_rho_max, cnt_rho);
        }
    }
    cout << "q=4 n=4 support-{1,2} profile (p1,p2,p3)=(3,1,0) exhaustive m <= " << M << "\n";
    cout << "count=" << count << " min_W0=" << best << " m=" << bm << " rho=" << brho
         << " u,w,v=" << bu << "," << bw << "," << bv << " eta=";
    for (int j=0;j<=4;j++) cout << beta[j] << (j<4?" ":"");
    cout << " p4=" << bp4 << "\n";
    return 0;
}

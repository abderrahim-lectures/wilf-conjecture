// Exact exhaustive check of the arithmetic lemma of the q=4 profile (3,1,0) proof
// over all integer tuples (m,rho,u,w,v) with 51 <= m <= M, 0 <= rho <= 7,
// 1 <= u < w <= m-rho-1, -rho <= v <= m-rho-1, v != 0.
// It verifies: val = N4 - P2 + delta <= 7, except in Family I or Family II,
// where the forced collision killing a level-4 candidate is checked exactly.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

int main(int argc, char** argv) {
    int M = argc > 1 ? atoi(argv[1]) : 80;
    ll cnt=0, big=0, famI=0, famII=0, other=0;
    int maxv=-100;
    for (int m = 51; m <= M; m++) {
        for (int rho = 0; rho <= 7 && rho < m; rho++) {
            int R = m - rho;
            for (int u = 1; u <= R-1; u++) for (int w = u+1; w <= R-1; w++) {
                for (int v = -rho; v <= R-1; v++) {
                    if (v == 0) continue;
                    cnt++;
                    ll T[3] = {2LL*u, (ll)u+w, 2LL*w};
                    int P2 = 0; for (int i=0;i<3;i++) if (T[i] < R) P2++;
                    int A4 = 0;
                    for (int a=0;a<=3;a++) { ll val=(ll)a*u+(3-a)*(ll)w; if (val>=R && val<m+R) A4++; }
                    int Bx = ((ll)u+v >= R), By = ((ll)w+v >= R);
                    int C4 = 0;
                    for (int a=0;a<=4;a++) { ll val=(ll)a*u+(4-a)*(ll)w; if (val < R) C4++; }
                    int D4 = 0;
                    for (int a=0;a<=2;a++) { ll val=(ll)a*u+(2-a)*(ll)w+v; if (val < R) D4++; }
                    int Z4 = (2*v >= -rho && 2LL*v < R);
                    int F4 = 0; if ((ll)u+2*v < -rho) F4++; if ((ll)w+2*v < -rho) F4++;
                    int delta = (w == 2*u) ? 1 : 0;
                    int N4 = A4 + Bx + By + C4 + D4 + Z4 + F4;
                    int val = N4 - P2 + delta;
                    if (val > maxv) maxv = val;
                    if (val > 7) {
                        big++;
                        bool fI = (w == 2*u) && (v < 0) && (4LL*w < R)
                                  && ((ll)u+2*v < -rho) && ((ll)w+2*v < -rho);
                        bool fII = (v == -3) && (rho == 6 || rho == 7)
                                   && (w == u+1) && (2LL*u == R);
                        if (fI) {
                            famI++;
                            // Verify the collision kill: xxxx (offset 4u, value 4m+4u)
                            // and yy (offset 2w=4u, value 2m+4u) satisfy xxxx = yy + 2m.
                            // xxxx is a counted level-4 candidate, yy is in S.
                            if (4LL*u != 2LL*w) { cerr << "famI offset fail\n"; return 2; }
                            ll xxxx = 4LL*m + 4LL*u;
                            ll yy   = 2LL*m + 2LL*w;
                            if (xxxx != yy + 2LL*m) { cerr << "famI identity fail\n"; return 2; }
                            if (!(xxxx >= 4LL*m-rho && xxxx < 5LL*m-rho)) { cerr << "famI level fail\n"; return 2; }
                            if (val != 8) { cerr << "famI val fail\n"; return 2; }
                        } else if (fII) {
                            famII++;
                            // Verify 2z - m equals a level-3 pair element in S:
                            // rho=6: 2z-m = 2x ; rho=7: 2z-m = xy.
                            ll z = 2LL*m + v;
                            ll lhs = 2*z - m;
                            ll rhs = (rho == 6) ? (2LL*(m+u)) : (2LL*m + u + w);
                            if (lhs != rhs) { cerr << "famII identity fail\n"; return 2; }
                            ll twoz = 2*z;
                            if (!(twoz >= 4LL*m-rho && twoz < 5LL*m-rho)) { cerr << "famII level fail\n"; return 2; }
                            if (val != 8) { cerr << "famII val fail\n"; return 2; }
                        } else {
                            other++;
                            if (other <= 5) cout << "OTHER m="<<m<<" rho="<<rho<<" u="<<u<<" w="<<w<<" v="<<v<<" val="<<val<<"\n";
                        }
                    }
                }
            }
        }
    }
    cout << "arithmetic lemma box m in [51,"<<M<<"] rho<=7: cnt="<<cnt
         << " max_val="<<maxv<<" val>7="<<big<<" familyI="<<famI<<" familyII="<<famII<<" other="<<other<<"\n";
    if (other != 0 || maxv > 8) { cerr << "LEMMA CHECK FAILED\n"; return 1; }
    cout << "ARITHMETIC LEMMA BOX CHECK PASSED (val<=7 or forced-collision family)\n";
    return 0;
}

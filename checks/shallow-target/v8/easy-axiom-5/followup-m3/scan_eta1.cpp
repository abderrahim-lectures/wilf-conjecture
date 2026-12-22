// Exact deterministic scan: eta=1 ideals of all semigroups in a Kunz box.
// Verifies (i) Theorem 1: q>=3, eta=1, r<e  =>  D = slack-4(e-1) >= 1;
//          (ii) Theorem 2: q=2, L0=m => D = u(2m-s-u)-3u-2m+s+4, >=0 with
//               equality iff s=0 and u=1;
//          (iii) q=1: D>=0;  Delta >= A(q-1)-min(A,rho).
// All arithmetic is exact 64-bit integer (values are small; no floats).
// Usage: ./scan_eta1 M Q
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static int m, Q; static vector<int> kk;
static ll nsg=0, neta=0, nT1=0, minT1=LLONG_MAX, nq2=0, minq2=LLONG_MAX;
static ll nT2=0, nT2eq=0, nq1=0, minq1=LLONG_MAX, bad=0, ndelta=0;

static void process() {
    vector<ll> w(m,0);
    for (int r=1;r<m;r++) w[r]=(ll)kk[r]*m+r;
    ll maxw=0; for (int r=1;r<m;r++) maxw=max(maxw,w[r]);
    ll c=maxw-m+1; ll q=(c+m-1)/m; ll rho=q*m-c;
    ll g=0; for (int r=1;r<m;r++) g+=kk[r];
    ll ell=c-g;
    vector<char> dec(m,0);
    for (int a=1;a<m;a++) for (int b=a;b<m;b++){ ll s=w[a]+w[b]; int r=(int)(s%m); if(r!=0 && w[r]==s) dec[r]=1; }
    ll sdec=0; for (int r=1;r<m;r++) if(dec[r]) sdec++;
    ll e=m-sdec;
    ll u=0; for (int r=1;r<m;r++) if(kk[r]==1) u++;
    nsg++;
    for (int L0=2; L0<=m; L0++) {
        ll A=0; for (int i=1;i<L0;i++) if(kk[i]==1) A++;
        if (A<=sdec) continue;
        ll r=m-A;
        ll t=c-L0;
        ll xs=LLONG_MAX;
        for (int j=0;j<m;j++){ ll x=w[j]; if(x<t){ ll d=t-x; x+=((d+m-1)/m)*m; } if(x==0) x=m; xs=min(xs,x); }
        ll alpha=xs-t;
        ll D=(e+r)*ell - 2*c + (r-3*e+4) + (e+r-2)*alpha;
        neta++;
        ll Delta=ell-q;
        if (Delta < A*(q-1) - min(A,rho)) { bad++; }
        if (Delta < A*(q-1) - min(A,rho)) ndelta++;
        if (q>=3) { nT1++; minT1=min(minT1,D); if(D<1) bad++; }
        else if (q==2) {
            nq2++; minq2=min(minq2,D); if(D<0) bad++;
            if (L0==m) {
                nT2++;
                ll pred=u*(2*m-sdec-u)-3*u-2*m+sdec+4;
                if (pred!=D) bad++;
                if (D<0) bad++;
                if ((D==0)!=(sdec==0 && u==1)) bad++;
                if (D==0) nT2eq++;
            }
        } else {
            nq1++; minq1=min(minq1,D); if(D<0) bad++;
        }
    }
}
static void dfs(int idx) {
    if (idx==m) { process(); return; }
    for (int v=1; v<=Q; v++) {
        kk[idx]=v; bool ok=true;
        for (int a=1; a<idx && ok; a++) {
            int b=(idx-a)%m; if (b==0||b>=idx) continue;
            int carry=(a+b>=m)?1:0;
            if (kk[idx] > kk[a]+kk[b]+carry) ok=false;
        }
        if (!ok) continue;
        for (int b=1; b<=idx && ok; b++) {
            int r=(idx+b)%m; if (r==0||r>=idx) continue;
            int carry=(idx+b>=m)?1:0;
            if (kk[r] > kk[idx]+kk[b]+carry) ok=false;
        }
        if (!ok) continue;
        dfs(idx+1);
    }
    kk[idx]=0;
}
int main(int argc, char** argv) {
    int M = argc>1 ? atoi(argv[1]) : 9;
    Q = argc>2 ? atoi(argv[2]) : 5;
    for (m=2; m<=M; m++) {
        kk.assign(m,0);
        dfs(1);
    }
    cout << "SCAN_ETA1 M=" << M << " Q=" << Q
         << " semigroups=" << nsg
         << " eta1_lines=" << neta
         << " T1_q_ge_3=" << nT1 << " minD_q_ge_3=" << minT1
         << " q2=" << nq2 << " minD_q2=" << minq2
         << " T2_L0m=" << nT2 << " T2_equal=" << nT2eq
         << " q1=" << nq1 << " minD_q1=" << minq1
         << " delta_bound_checks=" << (neta) << " violations=" << bad << "\n";
    if (bad) { cerr << "SCAN_ETA1_FAIL\n"; return 1; }
    cout << "SCAN_ETA1_OK\n";
    return 0;
}

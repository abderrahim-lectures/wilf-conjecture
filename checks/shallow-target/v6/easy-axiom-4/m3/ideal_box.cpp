// Exact exhaustive S-ideal box checker (member m3, swarm smxyihfw5).
// Enumerates all valid Kunz vectors with length m and max k_r <= Q, then all
// proper S-ideals E whose boundary vector lambda satisfies alpha(E) <= gap.
// All arithmetic is 64-bit / 128-bit integer; no floating point.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using i128 = __int128_t;

int m, Q, gap;
vector<int> kk;
vector<ll> w, Mv;
vector<int> lamv;

long long n_sg=0, n_ideal=0;
long long viol_slack=0, viol_G=0, viol_H=0, viol_S4=0, viol_delta=0;
long long cnt_rlt=0, cnt_eql=0;
ll minSlack=LLONG_MAX, minG=LLONG_MAX, minG_rlt=LLONG_MAX, minG_rge=LLONG_MAX;
ll minH=LLONG_MAX;        // e<m, r<e
ll minH_all=LLONG_MAX;    // all r<e (no e<m)
ll minS4=LLONG_MAX;       // slack - 4(e-1), r<e
ll minS4F=LLONG_MAX;      // slack - F(e,r), r<e (signed)
ll minDelta=LLONG_MAX;    // delta-(e-r+1)
ll eqS4=0, eqH2=0, eqH0=0, eqNode3=0;
vector<string> viol_examples;
bool save_ex = false;

ll cur_e, cur_ell, cur_W, cur_c, cur_g, cur_best_r;

void process_lam() {
    // compute cvec, Cmax, r minimal, etc.
    ll Cmax=0;
    ll delta=0;
    for (int i=0;i<m;i++) delta += lamv[i];
    vector<ll> cv(m);
    for (int i=0;i<m;i++) { cv[i]=Mv[i]+(ll)lamv[i]*m; Cmax=max(Cmax,cv[i]); }
    ll alpha = max(0LL, Cmax - (Mv[0] + 0)); // placeholder replaced below
    // F(S) = max w - m; Mv stores w
    ll maxw = *max_element(Mv.begin(), Mv.end());
    ll F = maxw - m;
    alpha = max(0LL, Cmax - F - 0); // wait alpha=max(0,max D0 - F); boundary gap = Cmax - M? check
    // Actually Cmax = max boundary c_i. max D0 = Cmax - m (since max D0 is largest element of S\E;
    // in residue of max boundary, c_i - m is the largest non-E element of S? yes known max D0=Cmax-m).
    alpha = max(0LL, (Cmax - m) - F);
    if (alpha > gap) return; // should not happen due to bounds
    int r=0;
    for (int i=0;i<m;i++) {
        bool minimal=true;
        for (int j=0;j<m;j++) {
            if (i==j) continue;
            ll d = cv[i]-cv[j];
            if (d>0) {
                int idx=(i-j)%m; if (idx<0) idx+=m;
                if (d >= Mv[idx]) { minimal=false; break; }
            }
        }
        if (minimal) r++;
    }
    if (r==0) return;
    ll eta = cur_ell + alpha - delta;
    i128 slack = (i128)2*r*cur_ell + (i128)2*(cur_e+r-1)*alpha + (i128)2*cur_W - (i128)(cur_e+r)*delta;
    i128 F_er = (i128)cur_e*cur_e - cur_e - (i128)r*r + 3*r;
    i128 Gm = (i128)(cur_e+r)*(cur_ell+eta) - (i128)2*cur_c;
    i128 Hm = (i128)(cur_e+1)*(cur_ell+eta) - (i128)2*cur_c;
    ll s_ll = (ll)slack;
    n_ideal++;
    if (slack < minSlack) minSlack = s_ll;
    if (slack < 0) {
        viol_slack++;
        if (viol_examples.size()<20) {
            stringstream ss; ss<<"SLACK m="<<m<<" Q="<<Q<<" gap="<<gap<<" k=[";
            for(int i=0;i<m;i++){if(i)ss<<",";ss<<kk[i];}
            ss<<"] lam=[";
            for(int i=0;i<m;i++){if(i)ss<<",";ss<<lamv[i];}
            ss<<"] e="<<cur_e<<" r="<<r<<" slack="<<(ll)slack;
            viol_examples.push_back(ss.str());
        }
    }
    if (r < cur_e) {
        cnt_rlt++;
        ll s4 = (ll)(slack - (i128)4*(cur_e-1));
        if (s4 < minS4) minS4 = s4;
        if (s4==0) eqS4++;
        if (s4 < 0) {
            viol_S4++;
            if (viol_examples.size()<20) {
                stringstream ss; ss<<"S4 m="<<m<<" k=[";
                for(int i=0;i<m;i++){if(i)ss<<",";ss<<kk[i];}
                ss<<"] lam=[";
                for(int i=0;i<m;i++){if(i)ss<<",";ss<<lamv[i];}
                ss<<"] e="<<cur_e<<" r="<<r<<" slack="<<(ll)slack<<" s4m="<<s4;
                viol_examples.push_back(ss.str());
            }
        }
        ll sf = (ll)(slack - F_er);
        if (sf < minS4F) minS4F = sf;
        ll dg = delta - (cur_e - r + 1);
        if (dg < minDelta) minDelta = dg;
        if (dg < 0) viol_delta++;
        if (Gm < minG_rlt) minG_rlt = (ll)Gm;
        if (Gm < 0) viol_G++;
        if (cur_e < m) {
            ll hm = (ll)Hm;
            if (hm < minH) minH = hm;
            if (hm==2) eqH2++;
            if (hm==0) eqH0++;
            if (hm < 0) viol_H++;
        }
        if (Hm < minH_all) minH_all = (ll)Hm;
    } else {
        ll gm=(ll)Gm;
        if (gm < minG_rge) minG_rge = gm;
    }
    if (Gm < minG) minG = (ll)Gm;
    if (slack==0) eqNode3++;
}

void dfs_lam(int idx, int lam0, ll delta_so_far) {
    if (idx==m) {
        // final closure check
        for (int i=0;i<m;i++) {
            ll ci = Mv[i] + (ll)lamv[i]*m;
            for (int j=1;j<m;j++) {
                int t=(i+j)%m;
                ll cj = Mv[t] + (ll)lamv[t]*m;
                if (ci + Mv[j] < cj) return;
            }
        }
        process_lam();
        return;
    }
    if (idx==0) {
        ll maxw=*max_element(Mv.begin(),Mv.end());
        ll Mmax = maxw + gap;
        int up0 = (int)((Mmax - Mv[0])/m);
        for (int v=1; v<=up0; v++) {
            lamv[0]=v;
            dfs_lam(1, v, v);
        }
        lamv[0]=0;
        return;
    }
    ll maxw=*max_element(Mv.begin(),Mv.end());
    ll Mmax=maxw+gap;
    int up = (int)((Mmax - Mv[idx])/m);
    if (up > lam0) up = lam0; // closure with i=0
    // additional incremental closure: for all i<idx with t=(i+idx)%m < idx: check
    // general constraint lambda_t <= lambda_i + d_{ij}, j=idx.
    for (int v=0; v<=up; v++) {
        lamv[idx]=v;
        bool ok=true;
        for (int i=0;i<idx && ok;i++) {
            int t=(i+idx)%m;
            if (t<idx) {
                ll diff = (Mv[i]+Mv[idx]-Mv[t])/m; // d_{i,idx}
                if (lamv[t] > lamv[i] + diff) ok=false;
            }
            // also constraints with j=idx where t assigned
        }
        if (ok) {
            // check constraints with j<idx, i=idx? t=(idx+j)%m assigned
            for (int j=1;j<idx && ok;j++) {
                int t=(idx+j)%m;
                if (t<idx) {
                    ll diff=(Mv[idx]+Mv[j]-Mv[t])/m;
                    if (lamv[t] > lamv[idx] + diff) ok=false;
                }
            }
        }
        if (ok) dfs_lam(idx+1, lam0, delta_so_far+v);
    }
    lamv[idx]=0;
}

void process_k() {
    // validate kunz already done incrementally; compute w, etc.
    w.assign(m,0);
    for (int r=1;r<m;r++) w[r]=(ll)kk[r]*m + r;
    ll maxw=*max_element(w.begin(),w.end());
    ll c = maxw - m + 1;
    ll q = (c + m - 1)/m;
    ll rho = q*m - c;
    // decomposable / primitive
    vector<char> dec(m,0);
    for (int a=1;a<m;a++) for (int b=1;b<m;b++) {
        ll s=w[a]+w[b]; int r=s%m; if (w[r]==s) dec[r]=1;
    }
    int e=1;
    for (int r=1;r<m;r++) if (!dec[r]) e++;
    ll g=0; for (int r=1;r<m;r++) g+=kk[r];
    ll ell = c - g;
    ll W = (ll)e*ell - c;
    cur_e=e; cur_ell=ell; cur_W=W; cur_c=c; cur_g=g;
    Mv=w;
    // enumerate lambda
    lamv.assign(m,0);
    dfs_lam(0,0,0);
}

void dfs_k(int t) {
    if (t==m) { n_sg++; process_k(); return; }
    for (int val=1; val<=Q; val++) {
        kk[t]=val;
        bool ok=true;
        for (int a=1;a<t && ok;a++) {
            int b=(t-a)%m;
            if (b==0 || b>=t) continue;
            int carry = (a+b>=m)?1:0;
            if (kk[t] > kk[a]+kk[b]+carry) ok=false;
        }
        if (!ok) continue;
        for (int b=1;b<=t && ok;b++) {
            int r=(t+b)%m;
            if (r==0 || r>=t) continue;
            int carry=(t+b>=m)?1:0;
            if (kk[r] > kk[t]+kk[b]+carry) ok=false;
        }
        if (!ok) continue;
        dfs_k(t+1);
    }
    kk[t]=0;
}

int main(int argc,char**argv){
    if (argc<4) { cerr<<"usage: ideal_box m Q gap [countonly]\n"; return 1; }
    m=atoi(argv[1]); Q=atoi(argv[2]); gap=atoi(argv[3]);
    bool countonly = (argc>4 && string(argv[4])=="count");
    kk.assign(m,0); w.assign(m,0); lamv.assign(m,0);
    if (countonly) {
        // only count Kunz vectors: DFS without processing
        function<void(int)> dfs = [&](int t){
            if (t==m) { n_sg++; return; }
            for (int val=1; val<=Q; val++) {
                kk[t]=val; bool ok=true;
                for (int a=1;a<t && ok;a++) {
                    int b=(t-a)%m; if (b==0||b>=t) continue;
                    int carry=(a+b>=m)?1:0;
                    if (kk[t]>kk[a]+kk[b]+carry) ok=false;
                }
                if (!ok) continue;
                for (int b=1;b<=t && ok;b++) {
                    int r=(t+b)%m; if (r==0||r>=t) continue;
                    int carry=(t+b>=m)?1:0;
                    if (kk[r]>kk[t]+kk[b]+carry) ok=false;
                }
                if (!ok) continue;
                dfs(t+1);
            }
            kk[t]=0;
        };
        dfs(1);
        cout<<"COUNT m="<<m<<" Q="<<Q<<" semigroups="<<n_sg<<"\n";
        return 0;
    }
    dfs_k(1);
    cout<<"BOX m="<<m<<" Q="<<Q<<" gap="<<gap
        <<" semigroups="<<n_sg<<" ideals="<<n_ideal
        <<" minSlack="<<minSlack<<" minG="<<minG
        <<" minG_rlt="<<minG_rlt<<" minG_rge="<<minG_rge
        <<" minH(e<m,r<e)="<<minH<<" minH_all_rlt="<<minH_all
        <<" minS4="<<minS4<<" min(slack-F)="<<minS4F
        <<" minDelta="<<minDelta
        <<" eqNode3="<<eqNode3<<" eqS4="<<eqS4<<" eqH2="<<eqH2<<" eqH0="<<eqH0
        <<" violSlack="<<viol_slack<<" violG="<<viol_G<<" violH="<<viol_H
        <<" violS4="<<viol_S4<<" violDelta="<<viol_delta
        <<" rltCount="<<cnt_rlt<<"\n";
    for (auto &s: viol_examples) cout<<s<<"\n";
    return 0;
}

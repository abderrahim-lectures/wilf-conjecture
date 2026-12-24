#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int K, tau_, T_, m_, rho_, a2_, a3_, a4_, p4t_;
int cur[12];
ll nodes_cnt, leaves_cnt, found_cnt;

inline int count4_lt(const int* A, int n, int limit) {
    int cnt = 0;
    for (int i = 0; i < n; i++) { int ai = A[i]; if (4 * ai >= limit) break;
        for (int j = i; j < n; j++) { int s1 = ai + A[j]; if (s1 + 2 * A[j] >= limit) break;
            for (int l = j; l < n; l++) { int s2 = s1 + A[l]; if (s2 + A[l] >= limit) break;
                for (int q = l; q < n; q++) { if (s2 + A[q] >= limit) break; cnt++; } } } }
    return cnt;
}
inline int count3_lt(const int* A, int n, int limit) {
    int cnt = 0;
    for (int i = 0; i < n; i++) { int ai = A[i]; if (3 * ai >= limit) break;
        for (int j = i; j < n; j++) { int s = ai + A[j]; if (s + A[j] >= limit) break;
            for (int l = j; l < n; l++) { if (s + A[l] >= limit) break; cnt++; } } }
    return cnt;
}
inline int W_upper_partial(int k) {
    int total_triples = (k + 2) * (k + 1) * k / 6;
    int tot = (K + 2) * (K + 1) * K / 6;
    if (k <= 2) return tot - total_triples;
    int s3[200], n3 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) for (int l = j; l < k; l++)
        s3[n3++] = cur[i] + cur[j] + cur[l];
    sort(s3, s3 + n3); n3 = unique(s3, s3 + n3) - s3;
    int s2[64], n2 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) s2[n2++] = cur[i] + cur[j];
    sort(s2, s2 + n2); n2 = unique(s2, s2 + n2) - s2;
    int good = 0;
    for (int t = 0; t < n3; t++) {
        int s = s3[t];
        if (s < tau_ || s >= T_) continue;
        if (binary_search(s2, s2 + n2, s)) continue;
        good++;
    }
    return good + (tot - total_triples);
}
inline int V_upper_partial(int k) {
    int total_triples = (k + 2) * (k + 1) * k / 6;
    int tot = (K + 2) * (K + 1) * K / 6;
    if (k <= 2) return tot - total_triples;
    int s3[200], n3 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) for (int l = j; l < k; l++)
        s3[n3++] = cur[i] + cur[j] + cur[l];
    sort(s3, s3 + n3); n3 = unique(s3, s3 + n3) - s3;
    int s2[64], n2 = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) s2[n2++] = cur[i] + cur[j];
    sort(s2, s2 + n2); n2 = unique(s2, s2 + n2) - s2;
    int good = 0;
    for (int t = 0; t < n3; t++) {
        int s = s3[t];
        if (s <= 0 || s >= tau_) continue;
        bool inDelta = false;
        for (int i = 0; i < k; i++) if (cur[i] == s) { inDelta = true; break; }
        if (inDelta) continue;
        if (binary_search(s2, s2 + n2, s)) continue;
        good++;
    }
    return good + (tot - total_triples);
}
inline bool alpha2_lb_ok(int k) {
    int rem = K - k;
    int next = k ? cur[k - 1] + 1 : 1;
    int buf[64], nb = 0;
    for (int i = 0; i < k; i++) for (int j = i; j < k; j++) {
        int s = cur[i] + cur[j];
        if (s < tau_) buf[nb++] = s;
    }
    sort(buf, buf + nb);
    int nu = 0;
    for (int i = 0; i < nb; i++) if (i == 0 || buf[i] != buf[i - 1]) buf[nu++] = buf[i];
    int cannot = 0, can = 0;
    for (int t = 0; t < nu; t++) {
        int s = buf[t];
        bool incur = false;
        for (int i = 0; i < k; i++) if (cur[i] == s) { incur = true; break; }
        if (incur) continue;
        if (s < next) cannot++; else can++;
    }
    return cannot + max(0, can - rem) <= a2_;
}
inline int max_last_value(int k) {
    int A[12];
    int rem = K - k;
    int next = k ? cur[k - 1] + 1 : 1;
    for (int i = 0; i < k; i++) A[i] = cur[i];
    for (int t = 0; t < rem; t++) A[k + t] = next + t;
    if (A[K - 1] >= tau_) return tau_ - 1;
    int zmax = count4_lt(A, K, tau_);
    int req = a4_ - zmax;
    if (req < 0) req = 0;
    if (req == 0) return tau_ - 1;
    int lo = next + rem - 1;
    if (lo >= tau_) return tau_ - 1;
    auto ok = [&](int v) -> bool {
        int B[12];
        for (int i = 0; i < k; i++) B[i] = cur[i];
        for (int t = 0; t < rem - 1; t++) B[k + t] = next + t;
        B[K - 1] = v;
        if (rem >= 2 && B[K - 2] >= v) return false;
        return count3_lt(B, K, T_) >= req;
    };
    if (!ok(lo)) return lo - 1;
    int hi = tau_ - 1;
    if (ok(hi)) return hi;
    while (lo < hi) { int mid = (lo + hi + 1) / 2; if (ok(mid)) lo = mid; else hi = mid - 1; }
    return lo;
}
inline bool upper_bound_ok(int k) {
    int rem = K - k;
    int next = k ? cur[k - 1] + 1 : 1;
    int Amin[12];
    for (int i = 0; i < k; i++) Amin[i] = cur[i];
    for (int t = 0; t < rem; t++) Amin[k + t] = next + t;
    if (Amin[K - 1] >= tau_) return false;
    int n4tau_min = count4_lt(Amin, K, tau_);
    int Wub = W_upper_partial(k);
    if (Wub + n4tau_min < a4_) return false;
    int Vub = V_upper_partial(k);
    int maxa = K * (K + 1) / 2;
    if ((maxa - a2_) + Vub < a3_) return false;
    return true;
}
inline void leaf_eval(bool count_all) {
    leaves_cnt++;
    int m = m_, rho = rho_;
    unsigned char lev[400];
    for (int i = 0; i < m; i++) lev[i] = 99;
    lev[rho % m] = 0;
    int idx;
    for (int i = 0; i < K; i++) { int s = cur[i]; int j = 1 + (s + rho) / m; if (j <= 4) { idx = (s + rho) % m; if (j < lev[idx]) lev[idx] = (unsigned char)j; } }
    for (int i = 0; i < K; i++) for (int j = i; j < K; j++) { int s = cur[i] + cur[j]; int lv = 2 + (s + rho) / m; if (lv <= 4) { idx = (s + rho) % m; if (lv < lev[idx]) lev[idx] = (unsigned char)lv; } }
    for (int i = 0; i < K; i++) for (int j = i; j < K; j++) for (int l = j; l < K; l++) { int s = cur[i] + cur[j] + cur[l]; int lv = 3 + (s + rho) / m; if (lv <= 4) { idx = (s + rho) % m; if (lv < lev[idx]) lev[idx] = (unsigned char)lv; } }
    for (int i = 0; i < K; i++) for (int j = i; j < K; j++) for (int l = j; l < K; l++) for (int q = l; q < K; q++) { int s = cur[i] + cur[j] + cur[l] + cur[q]; int lv = 4 + (s + rho) / m; if (lv <= 4) { idx = (s + rho) % m; if (lv < lev[idx]) lev[idx] = (unsigned char)lv; } }
    if (lev[m - 1] <= 3) return;
    int a2 = 0, a3 = 0, a4 = 0, p4 = 0;
    for (int r = 0; r < m; r++) { int j = lev[r]; if (j == 2) a2++; else if (j == 3) a3++; else if (j == 4) a4++; else if (j > 4) p4++; }
    if (count_all || (p4 == p4t_ && a2 == a2_ && a3 == a3_ && a4 == a4_)) found_cnt++;
}
void dfs(int k) {
    nodes_cnt++;
    if (k == K) { leaf_eval(false); return; }
    int rem = K - k;
    int low = k ? cur[k - 1] + 1 : 1;
    int high = tau_ - 1 - (rem - 1);
    if (k >= 1) {
        int ml = max_last_value(k);
        if (k == K - 1) high = min(high, ml);
        else high = min(high, ml - (rem - 1));
        if (low > high) return;
    }
    for (int v = low; v <= high; v++) {
        cur[k] = v;
        if (!alpha2_lb_ok(k + 1)) continue;
        if (!upper_bound_ok(k + 1)) continue;
        dfs(k + 1);
    }
}
int main(){
    mt19937 rng(12345);
    int tests=0;
    for(int Kval : {3,4,5}){
        K=Kval;
        for(int trial=0; trial<12; trial++){
            int m = 8 + rng()%8;
            int rho = rng()%m;
            m_=m; rho_=rho; tau_=m-rho; T_=2*tau_+rho;
            if(tau_-1 < K) continue;
            // brute force all K-subsets of [1,tau-1]
            map<array<int,4>,ll> dist;
            vector<int> idx(K); for(int i=0;i<K;i++) idx[i]=i+1;
            while(true){
                for(int i=0;i<K;i++) cur[i]=idx[i];
                leaves_cnt=0; found_cnt=0; leaf_eval(true);
                // recompute signature to record
                // leaf_eval(true) increments found if conductor ok; need signature separately
                // redo quick eval:
                int mm=m_, rr=rho_;
                unsigned char lev[400]; for(int i=0;i<mm;i++) lev[i]=99; lev[rr%mm]=0;
                int idx2;
                for(int i=0;i<K;i++){int s=cur[i];int j=1+(s+rr)/mm;if(j<=4){idx2=(s+rr)%mm;if(j<lev[idx2])lev[idx2]=j;}}
                for(int i=0;i<K;i++)for(int j=i;j<K;j++){int s=cur[i]+cur[j];int lv=2+(s+rr)/mm;if(lv<=4){idx2=(s+rr)%mm;if(lv<lev[idx2])lev[idx2]=lv;}}
                for(int i=0;i<K;i++)for(int j=i;j<K;j++)for(int l=j;l<K;l++){int s=cur[i]+cur[j]+cur[l];int lv=3+(s+rr)/mm;if(lv<=4){idx2=(s+rr)%mm;if(lv<lev[idx2])lev[idx2]=lv;}}
                for(int i=0;i<K;i++)for(int j=i;j<K;j++)for(int l=j;l<K;l++)for(int q=l;q<K;q++){int s=cur[i]+cur[j]+cur[l]+cur[q];int lv=4+(s+rr)/mm;if(lv<=4){idx2=(s+rr)%mm;if(lv<lev[idx2])lev[idx2]=lv;}}
                if(lev[mm-1]>3){int a2=0,a3=0,a4=0,p4=0;for(int r=0;r<mm;r++){int j=lev[r];if(j==2)a2++;else if(j==3)a3++;else if(j==4)a4++;else if(j>4)p4++;}dist[{a2,a3,a4,p4}]++;}
                int p=K-1;
                while(p>=0 && idx[p]==tau_-1-(K-1-p)) p--;
                if(p<0) break;
                idx[p]++; for(int q=p+1;q<K;q++) idx[q]=idx[q-1]+1;
            }
            // For each realized sig and p4, run pruned search check count
            for(auto &kv: dist){
                a2_=kv.first[0]; a3_=kv.first[1]; a4_=kv.first[2]; p4t_=kv.first[3];
                nodes_cnt=leaves_cnt=found_cnt=0; dfs(0);
                if(found_cnt != kv.second){
                    printf("MISMATCH K=%d m=%d rho=%d sig=(%d,%d,%d) p4=%d brute=%lld pruned=%lld\n",K,m,rho,a2_,a3_,a4_,p4t_,(long long)kv.second,found_cnt);
                    return 1;
                }
                tests++;
            }
        }
    }
    printf("PRUNING CROSS-CHECK PASSED: %d signature counts matched brute force\n",tests);
    return 0;
}

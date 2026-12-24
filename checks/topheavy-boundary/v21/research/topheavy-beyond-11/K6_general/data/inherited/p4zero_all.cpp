#include "conc_eval.hpp"
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int tau_,T_,m_,rho_,a2_,a3_,a4_;
vector<int> cur;
ll nodes=0, leaves=0, found=0;
vector<array<int,8>> witnesses;

int count_sums_lt(const vector<int>& A, int r, int limit) {
    int n=A.size(); int cnt=0;
    if(r==3){ for(int i=0;i<n;i++){ if(3*A[i]>=limit) break;
        for(int j=i;j<n;j++){ int s=A[i]+A[j]; if(s+A[j]>=limit) break;
            for(int k=j;k<n;k++){ if(s+A[k]>=limit) break; cnt++; } } } }
    else if(r==4){ for(int i=0;i<n;i++){ if(4*A[i]>=limit) break;
        for(int j=i;j<n;j++){ int s1=A[i]+A[j]; if(s1+2*A[j]>=limit) break;
            for(int k=j;k<n;k++){ int s2=s1+A[k]; if(s2+A[k]>=limit) break;
                for(int l=k;l<n;l++){ if(s2+A[l]>=limit) break; cnt++; } } } } }
    return cnt;
}
bool upper_bound_ok(){
    int k=cur.size(); int rem=6-k;
    int next = k? cur.back()+1 : 1;
    vector<int> A=cur;
    for(int t=0;t<rem;t++) A.push_back(next+t);
    if(A.back()>=tau_) return false;
    if(count_sums_lt(A,3,T_)+count_sums_lt(A,4,tau_) < a4_) return false;
    if(21 + count_sums_lt(A,3,tau_) < a3_) return false;
    return true;
}
bool alpha2_lb_ok(){
    int k=cur.size(); int rem=6-k;
    int next = k? cur.back()+1 : 1;
    static int buf[32]; int nb=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++){ int s=cur[i]+cur[j]; if(s<tau_) buf[nb++]=s; }
    sort(buf,buf+nb); nb=unique(buf,buf+nb)-buf;
    int cannot=0, can=0;
    for(int t=0;t<nb;t++){ int s=buf[t]; bool incur=false; for(int x:cur) if(x==s){incur=true;break;} if(incur) continue; if(s<next) cannot++; else can++; }
    int lb=cannot + max(0, can-rem);
    return lb<=a2_;
}
void dfs(){
    nodes++;
    int k=cur.size();
    if(k==6){
        leaves++;
        auto r=eval_conc(m_,rho_,cur);
        if(r.conductor_ok && r.p4==0 && r.alpha2==a2_ && r.alpha3==a3_ && r.alpha4==a4_){
            found++;
            if(witnesses.size()<50) witnesses.push_back({m_,rho_,cur[0],cur[1],cur[2],cur[3],cur[4],cur[5]});
        }
        return;
    }
    if(!alpha2_lb_ok()) return;
    if(k>0 && !upper_bound_ok()) return;
    int rem=6-k;
    int low=k? cur.back()+1 : 1;
    int high=tau_-1-(rem-1);
    for(int v=low;v<=high;v++){ cur.push_back(v); if(alpha2_lb_ok()) dfs(); cur.pop_back(); }
}

int main(){
    int sigs[][4]={
      {0,20,47,33},{0,20,48,29},{0,20,49,25},{0,20,50,21},
      {0,21,48,32},{0,21,49,28},{0,21,50,24},{0,21,51,20},{0,21,52,16},{0,21,53,12},{0,21,54,8},{0,21,55,4},{0,21,56,0},
      {1,19,49,32},{1,19,50,28},
      {1,20,50,31},{1,20,51,27},{1,20,52,23},{1,20,53,19},{1,20,54,15},{1,20,55,11},{1,20,56,7},
      {2,19,51,34},{2,19,52,30},{2,19,53,26},{2,19,54,22},{2,19,55,18},{2,19,56,14},
      {3,18,53,33},{3,18,54,29},{3,18,55,25},{3,18,56,21},
      {4,17,55,32},{4,17,56,28}
    };
    int ns=sizeof(sigs)/sizeof(sigs[0]);
    ll grand_nodes=0, grand_leaves=0, grand_found=0, grand_cases=0;
    for(int si=0; si<ns; si++){
        a2_=sigs[si][0]; a3_=sigs[si][1]; a4_=sigs[si][2]; int def=sigs[si][3];
        int m=7+a2_+a3_+a4_;
        int rmax=34-def;
        ll sn=0,sl=0,sf=0; int cases=0;
        for(int rho=0; rho<=rmax; rho++){
            int tau=m-rho; if(tau-1<6) continue;
            m_=m; rho_=rho; tau_=tau; T_=2*tau+rho;
            cur.clear(); nodes=leaves=found=0;
            dfs();
            sn+=nodes; sl+=leaves; sf+=found; cases++;
            if(found>0){ printf("FOUND sig=(%d,%d,%d) m=%d rho=%d\n",a2_,a3_,a4_,m,rho); for(auto&w:witnesses) printf("  m=%d rho=%d D=(%d,%d,%d,%d,%d,%d)\n",w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7]); witnesses.clear(); }
        }
        printf("SIG (%d,%d,%d) def=%d m=%d cases=%d nodes=%lld leaves=%lld found=%lld\n",a2_,a3_,a4_,def,m,cases,sn,sl,sf);
        fflush(stdout);
        grand_nodes+=sn; grand_leaves+=sl; grand_found+=sf; grand_cases+=cases;
    }
    printf("TOTAL cases=%lld nodes=%lld leaves=%lld found=%lld\n",grand_cases,grand_nodes,grand_leaves,grand_found);
    return 0;
}

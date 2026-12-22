#include <bits/stdc++.h>
using namespace std;
using i64=long long;
int M,KMAX; int kk[32];
long long validVec=0, qge2=0, qge4=0, violations=0, identityFail=0;
long long eqTotal=0;
map<i64,long long> eqByPq, eqByT, eqByQ;
i64 globalMin=LLONG_MAX; vector<vector<int>> globalMinK; i64 globalMinM=0;
struct Rec { i64 slack,m,c,q,rho,n,e,L,pq,dq,W0,W,t,iso; vector<int> k; };
map<i64,pair<i64,Rec>> minByPq, minByT, minByQ;
vector<Rec> eqList, violList;
long long minSlackGe3=LLONG_MAX; Rec minGe3Rec; bool haveGe3=false;
long long minSlackPqPos=LLONG_MAX; Rec minPqPosRec; bool havePqPos=false;
bool partial_ok(int r){
 for(int i=1;i<r;i++){int j=r-i; if(j>=i&&j<r&&kk[i]+kk[j]<kk[r])return false;}
 for(int i=1;i<r;i++){int j=r+M-i; if(i<=j&&j<r&&kk[i]+kk[j]+1<kk[r])return false;}
 for(int j=1;j<=r;j++){int s=r+j-M; if(s>=1&&s<=r&&kk[r]+kk[j]+1<kk[s])return false;}
 return true;
}
bool full_ok(){for(int i=1;i<M;i++)for(int j=i;j<M;j++){int s=i+j;if(s<M){if(kk[i]+kk[j]<kk[s])return false;}else if(s>M){if(kk[i]+kk[j]+1<kk[s-M])return false;}}return true;}
inline bool inS(const vector<int>&w,int x){ if(x<0) return false; return w[x % (int)w.size()] <= x; }
void process(){
 if(!full_ok()) return;
 validVec++;
 int m=M; vector<int> w(m); w[0]=0; for(int r=1;r<m;r++) w[r]=r+m*kk[r];
 int maxk=0; for(int r=1;r<m;r++) maxk=max(maxk,kk[r]);
 int q=maxk; if(q<2) return; // q=1 separate convention
 qge2++; if(q>=4) qge4++;
 int maxw=*max_element(w.begin(),w.end());
 int c=maxw-m+1, rho=q*m-c;
 vector<char> dec(m,0);
 for(int i=1;i<m;i++) for(int j=i;j<m;j++){ int s=w[i]+w[j]; int r=s%m; if(r!=0 && s==w[r]) dec[r]=1; }
 vector<char> isP(m,0); for(int r=1;r<m;r++) if(!dec[r]) isP[r]=1;
 vector<int> alpha(q+2,0), plev(q+2,0); alpha[0]=1; plev[1]++; // m in P level1
 for(int r=1;r<m;r++){
  int lev=(w[r]+rho)/m;
  if(lev<0||lev>q){ identityFail++; return; }
  if(lev<=q-1) alpha[lev]++; else if(dec[r]) alpha[q]++;
  if(isP[r]) plev[lev]++;
 }
 int dq=0; for(int i=0;i<=q;i++) dq+=alpha[i];
 int pq=plev[q];
 if(dq!=m-pq){ identityFail++; return; }
 int n=0; for(int i=1;i<q;i++) n+=plev[i];
 int L=0; for(int i=0;i<q;i++) L+=(q-i)*alpha[i];
 i64 W0=(i64)n*L-(i64)q*dq+rho;
 i64 W=(i64)(n+pq)*L-c;
 if(W!=(i64)W0+(i64)pq*(L-q)){ identityFail++; return; }
 // poset min/max/isolated via order x<y iff y-x in S^*
 int t=0, mincnt=0, iso=0;
 for(int i=1;i<m;i++){
  bool hasup=false, hasdown=false;
  for(int j=1;j<m && !(hasup&&hasdown);j++) if(i!=j){
   if(w[j]>w[i] && inS(w,w[j]-w[i])) hasup=true;
   if(w[i]>w[j] && inS(w,w[i]-w[j])) hasdown=true;
  }
  if(!hasup) t++;
  if(!hasdown) mincnt++;
  if(!hasup && !hasdown) iso++;
 }
 if(mincnt!=(n+pq-1)) identityFail++;
 if(t < pq + alpha[q]) identityFail++;
 if(iso < pq) identityFail++; // P_q are isolated
 i64 slack=W0+pq;
 Rec r{slack,m,c,q,rho,n,n+pq,L,pq,dq,W0,W,t,iso,{}};
 for(int z=1;z<m;z++) r.k.push_back(kk[z]);
 auto upd=[&](map<i64,pair<i64,Rec>>&mp,i64 key){ auto it=mp.find(key); if(it==mp.end()||slack<it->second.first) mp[key]={slack,r}; };
 upd(minByPq,pq); upd(minByT,t); upd(minByQ,q);
 if(slack<globalMin){ globalMin=slack; globalMinM=m; globalMinK.assign(1,r.k); }
 else if(slack==globalMin && find(globalMinK.begin(),globalMinK.end(),r.k)==globalMinK.end()){ if(globalMinK.size()<200) globalMinK.push_back(r.k); }
 if(r.e>=3 && (!haveGe3 || slack<minSlackGe3)){ minSlackGe3=slack; minGe3Rec=r; haveGe3=true; }
 if(pq>0 && (!havePqPos || slack<minSlackPqPos)){ minSlackPqPos=slack; minPqPosRec=r; havePqPos=true; }
 if(slack<0){ violations++; if(violList.size()<20) violList.push_back(r); }
 if(slack==0){ eqTotal++; eqByPq[pq]++; eqByT[t]++; eqByQ[q]++; if(eqList.size()<500) eqList.push_back(r); }
}
void rec(int r){ if(r==M){ process(); return; } for(int v=1;v<=KMAX;v++){ kk[r]=v; if(partial_ok(r)) rec(r+1); } kk[r]=0; }
void printRec(ostream&os,const Rec&r,bool full=false){
 os<<"{\"slack\":"<<r.slack<<",\"m\":"<<r.m<<",\"c\":"<<r.c<<",\"q\":"<<r.q<<",\"rho\":"<<r.rho<<",\"n\":"<<r.n<<",\"e\":"<<r.e<<",\"L\":"<<r.L<<",\"p_q\":"<<r.pq<<",\"d_q\":"<<r.dq<<",\"W0\":"<<r.W0<<",\"W\":"<<r.W<<",\"t\":"<<r.t<<",\"iso\":"<<r.iso;
 if(full){ os<<",\"k\":["; for(size_t i=0;i<r.k.size();i++){ if(i) os<<","; os<<r.k[i]; } os<<"]"; }
 os<<"}";
}
int main(int argc,char**argv){
 int mmin=argc>1?atoi(argv[1]):2, mmax=argc>2?atoi(argv[2]):12; KMAX=argc>3?atoi(argv[3]):6;
 for(M=mmin;M<=mmax;M++){ long long b=qge2; rec(1); cerr<<"m="<<M<<" qge2_added="<<(qge2-b)<<" total_valid="<<validVec<<"\n"; }
 cout<<"{\n";
 cout<<"  \"box\":{\"m_min\":"<<mmin<<",\"m_max\":"<<mmax<<",\"k_max\":"<<KMAX<<"},\n";
 cout<<"  \"valid_vectors\":"<<validVec<<",\"q_ge_2\":"<<qge2<<",\"q_ge_4\":"<<qge4<<",\n";
 cout<<"  \"identity_failures\":"<<identityFail<<",\"violations\":"<<violations<<",\n";
 cout<<"  \"min_slack\":"<<globalMin<<",\"min_slack_m\":"<<globalMinM<<",\"min_slack_witness_count_stored\":"<<globalMinK.size()<<",\n";
 cout<<"  \"min_slack_witnesses\":["; for(size_t i=0;i<globalMinK.size();i++){ if(i) cout<<","; cout<<"["; for(size_t j=0;j<globalMinK[i].size();j++){ if(j) cout<<","; cout<<globalMinK[i][j]; } cout<<"]"; } cout<<"],\n";
 cout<<"  \"min_slack_e_ge_3\":"<<(haveGe3?to_string(minSlackGe3):string("null"))<<",\"min_slack_e_ge_3_witness\":"; if(haveGe3) printRec(cout,minGe3Rec,true); else cout<<"null"; cout<<",\n";
 cout<<"  \"min_slack_pq_positive\":"<<(havePqPos?to_string(minSlackPqPos):string("null"))<<",\"min_slack_pq_positive_witness\":"; if(havePqPos) printRec(cout,minPqPosRec,true); else cout<<"null"; cout<<",\n";
 cout<<"  \"equality_total\":"<<eqTotal<<",\"equality_by_pq\":{"; bool first=true; for(auto&kv:eqByPq){ if(!first)cout<<","; first=false; cout<<"\""<<kv.first<<"\":"<<kv.second;} cout<<"},\n";
 cout<<"  \"equality_by_t\":{"; first=true; for(auto&kv:eqByT){ if(!first)cout<<","; first=false; cout<<"\""<<kv.first<<"\":"<<kv.second;} cout<<"},\n";
 cout<<"  \"equality_by_q\":{"; first=true; for(auto&kv:eqByQ){ if(!first)cout<<","; first=false; cout<<"\""<<kv.first<<"\":"<<kv.second;} cout<<"},\n";
 cout<<"  \"equality_witnesses\":["; for(size_t i=0;i<eqList.size();i++){ if(i)cout<<","; printRec(cout,eqList[i],true);} cout<<"],\n";
 cout<<"  \"min_by_pq\":{"; first=true; for(auto&kv:minByPq){ if(!first)cout<<","; first=false; cout<<"\""<<kv.first<<"\":{\"min\":"<<kv.second.first<<",\"witness\":"; printRec(cout,kv.second.second,true); cout<<"}";} cout<<"},\n";
 cout<<"  \"min_by_t\":{"; first=true; for(auto&kv:minByT){ if(!first)cout<<","; first=false; cout<<"\""<<kv.first<<"\":{\"min\":"<<kv.second.first<<",\"witness\":"; printRec(cout,kv.second.second,true); cout<<"}";} cout<<"},\n";
 cout<<"  \"min_by_q\":{"; first=true; for(auto&kv:minByQ){ if(!first)cout<<","; first=false; cout<<"\""<<kv.first<<"\":{\"min\":"<<kv.second.first<<",\"witness\":"; printRec(cout,kv.second.second,true); cout<<"}";} cout<<"},\n";
 cout<<"  \"violation_examples\":["; for(size_t i=0;i<violList.size();i++){ if(i)cout<<","; printRec(cout,violList[i],true);} cout<<"]\n";
 cout<<"}\n";
}

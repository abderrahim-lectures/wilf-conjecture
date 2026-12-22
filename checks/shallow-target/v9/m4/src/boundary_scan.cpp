#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int M_,Q=4,RHO_;
int bval(int r){ return r<=M_-1-RHO_ ? Q : Q-1; }
vector<int> d,k;
bool kunz_valid(){
  int m=M_;
  for(int i=1;i<m;i++){ ll ki=k[i];
    for(int j=i;j<m;j++){ int s=i+j;
      if(s<m){ if(ki+k[j]<k[s]) return false; }
      else if(s>m){ if(ki+k[j]+1<k[s-m]) return false; }
    }}
  return true;
}
bool eval_profile(int h, int Z, int m, int rho, const vector<int>& H, ll &Wout, int &s_out,int &T_out){
  M_=m; RHO_=rho;
  d.assign(m,0); k.assign(m,0);
  // H[0],H[1] are P d=2; rest d=1
  for(int idx=0;idx<(int)H.size();idx++) d[H[idx]] = (idx<2?2:1);
  int r0=m-1-rho;
  for(int r=1;r<m;r++){ k[r]=bval(r)-d[r]; if(k[r]<1) return false; }
  if(k[r0]!=Q) return false;
  if(!kunz_valid()) return false;
  vector<ll> w(m,0); for(int r=1;r<m;r++) w[r]=r+(ll)m*k[r];
  vector<char> dec(m,0);
  for(int i=1;i<m;i++)for(int j=i;j<m;j++){
    int rr=(i+j)%m; if(rr==0) continue;
    if(w[i]+w[j]==w[rr]) dec[rr]=1;
  }
  int s=0,T=0,al=0; ll Delta=0;
  for(int r=1;r<m;r++){ if(dec[r]){s++; if(d[r]>0)T++; else al++;} if(d[r]>0)Delta+=d[r]; }
  int n=1+h-T; int pq=m-1-h-al;
  if(!(n>=3 && s>=2 && n<s)) return false;
  s_out=s;T_out=T;
  Wout=(ll)n*Delta-(ll)Q*s+RHO_+pq;
  return true;
}
int main(){
  ll profiles=0,valid_open=0,le0=0;
  for(int Z=3;Z<=5;Z++){
    int h=Z+2;
    int mmin = 6; // at least 1+h
    int mmax = (Z==5?18:(Z==4?24:25));
    for(int m=mmin;m<=mmax;m++){
      int rhomax=min(m-2, Z==5?7:(Z==4?12:15));
      int rhomin= (Z==5?7:(Z==4?6:4));
      for(int rho=rhomin;rho<=rhomax;rho++){
        // For Z=3 and m>=17, must have A=3 (all Z wrapped) from W<=0 bound? We derived if A=2 then m<=16. So require all3 wrapped.
        int require_wrapped = (Z>=4 || m>=17) ? Z : 2;
        int r0=m-1-rho;
        vector<int> wrapped; for(int r=m-rho;r<=m-1;r++) wrapped.push_back(r);
        // choose P two from wrapped
        int nw=wrapped.size();
        for(int ai=0;ai<nw;ai++)for(int bi=ai+1;bi<nw;bi++){
          int P1=wrapped[ai],P2=wrapped[bi];
          vector<int> wrem; for(int r:wrapped) if(r!=P1 && r!=P2) wrem.push_back(r);
          vector<int> allrem; for(int r=1;r<m;r++) if(r!=r0 && r!=P1 && r!=P2) allrem.push_back(r);
          // choose Z wrapped subset of size require_wrapped from wrem; remaining Z-require from allrem excluding chosen wrapped
          int needw=require_wrapped;
          if((int)wrem.size()<needw) continue;
          // recursive choose needw from wrem
          vector<int> wsel;
          function<void(int,int)> recw=[&](int pos,int left){
            if(left==0){
              int remainZ=Z-needw;
              // choose remainZ from allrem excluding wsel
              vector<int> rest; for(int r:allrem){ bool in=false; for(int x:wsel)if(x==r)in=true; if(!in) rest.push_back(r); }
              if(remainZ==0){
                vector<int> H={P1,P2}; for(int x:wsel)H.push_back(x);
                profiles++;
                ll W;int s,T;
                if(eval_profile(h,Z,m,rho,H,W,s,T)){ valid_open++; if(W<=0){le0++; cout<<"VIOL m="<<m<<" rho="<<rho<<" Z="<<Z<<" s="<<s<<" T="<<T<<" W="<<W<<"\n";} }
              } else { // remainZ should only be 1 (Z=3, needw=2) ; general recursion
                function<void(int,int)> recr=[&](int p2,int l2){
                  if(l2==0){
                    vector<int> H={P1,P2}; for(int x:wsel)H.push_back(x); for(int x:rest)x, H.push_back(x);
                    // oops capture chosen; need selr vector
                  }
                };
              }
              return;
            }
            if(pos>=(int)wrem.size() || (int)wrem.size()-pos<left) return;
            wsel.push_back(wrem[pos]); recw(pos+1,left-1); wsel.pop_back();
            recw(pos+1,left);
          };
          // Simpler handle cases explicit
          if(Z-needw==0){
            // enumerate needw comb from wrem
            vector<int> comb(needw);
            function<void(int,int)> gen=[&](int start,int idx){
              if(idx==needw){
                vector<int> H={P1,P2}; for(int x:comb)H.push_back(x);
                profiles++;
                ll W;int s,T;
                if(eval_profile(h,Z,m,rho,H,W,s,T)){ valid_open++; if(W<=0){le0++; cout<<"VIOL m="<<m<<" rho="<<rho<<" Z="<<Z<<" s="<<s<<" T="<<T<<" W="<<W<<"\n";} }
                return;
              }
              for(int p=start;p<=(int)wrem.size()-(needw-idx);p++){ comb[idx]=wrem[p]; gen(p+1,idx+1); }
            };
            gen(0,0);
          } else { // Z=3,needw=2, remainZ=1
            for(int il=0;il<(int)wrem.size();il++)for(int jl=il+1;jl<(int)wrem.size();jl++){
              int z1=wrem[il],z2=wrem[jl];
              for(int z3:allrem){ if(z3==z1||z3==z2)continue;
                vector<int> H={P1,P2,z1,z2,z3};
                profiles++;
                ll W;int s,T;
                if(eval_profile(h,Z,m,rho,H,W,s,T)){ valid_open++; if(W<=0){le0++; cout<<"VIOL m="<<m<<" rho="<<rho<<" Z="<<Z<<" s="<<s<<" T="<<T<<" W="<<W<<"\n";} }
              }
            }
          }
        }
      }
    }
  }
  cout<<"checked_profiles "<<profiles<<" valid_open "<<valid_open<<" W_le_0 "<<le0<<"\n";
  return 0;
}

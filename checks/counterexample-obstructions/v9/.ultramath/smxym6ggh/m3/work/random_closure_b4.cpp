#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static bool admissible(int q,int a,int b,int c){
  if(c<0||c>q-1) return false;
  int s0=a+b-q;
  if(!(c==s0-1||c==s0||c==s0+1)) return false;
  if(c==s0+1&&(a==q-1||b==q-1)) return false;
  return true;
}
// returns h, pa, pp, zp
static void full(const vector<int>& lam,int q,int&h,ll&pa,ll&pp,ll&zp){
  h=lam.size();
  vector<int> vals=lam; sort(vals.begin(),vals.end()); vals.erase(unique(vals.begin(),vals.end()),vals.end());
  int ns=vals.size();
  vector<int> mult(ns,0);
  for(int x:lam){ int idx=lower_bound(vals.begin(),vals.end(),x)-vals.begin(); mult[idx]++;}
  pa=pp=0; vector<ll> admocc(ns,0);
  auto member=[&](int c)->int{ auto it=lower_bound(vals.begin(),vals.end(),c); return (it!=vals.end()&&*it==c)?1:0;};
  for(int i=0;i<ns;i++)for(int j=i;j<ns;j++){
    int a=vals[i],b=vals[j];
    ll occ=(a==b)?(ll)mult[i]*(mult[i]+1)/2:(ll)mult[i]*mult[j];
    bool any_ok=false,pos_ok=false;
    for(int d=-1;d<=1;d++){
      int c=a+b-q+d;
      if(c<0||c>q-1) continue;
      if(d==1&&(a==q-1||b==q-1)) continue;
      if(c==0){ any_ok=true; }
      else if(member(c)){ any_ok=true; pos_ok=true; int idx=lower_bound(vals.begin(),vals.end(),c)-vals.begin(); admocc[idx]+=occ;}
    }
    if(any_ok) pa+=occ;
    if(pos_ok) pp+=occ;
  }
  zp=0;
  for(int i=0;i<ns;i++) if(admocc[i]>0) zp+=min((ll)mult[i],admocc[i]);
}
static bool surv_b4(int t,int q0,int A1,int A2,const vector<int>&rest,bool&b4neg){
  int q=100000;
  vector<int> lam={q-A1,q-A2}; for(int x:rest) lam.push_back(x);
  int h; ll pa,pp,zp; full(lam,q,h,pa,pp,zp);
  ll z=min(pp,zp);
  ll msat=h+1+pa-z;
  ll coef,cnst;
  if(msat<=20){ coef=40-3*pa; cnst=(ll)(20-pa)*t; }
  else { coef=2*((ll)h+1-z)-pa; cnst=((ll)h+1-z)*t; }
  bool s;
  if(coef<0) s=true; else if(coef==0) s=(cnst<0); else s=(coef*q0+cnst<0);
  b4neg=s;
  return s;
}
int main(int argc,char**argv){
  int tmax=argc>1?atoi(argv[1]):200;
  mt19937 rng(12345);
  ll tests=0, found=0;
  for(int t=27;t<=tmax;t++){
    for(int trial=0;trial<200000;trial++){
      int A1=7+rng()%30;
      int A2=A1+rng()%min(60,2*A1+3-A1);
      if(A2<A1) continue;
      int R=t+A1+A2;
      // random partition: choose M first, then random composition of rem with parts <= M
      int M=1+rng()%min(R,200);
      int rem=R-M;
      if(rem<0) continue;
      vector<int> rest={M};
      int left=rem;
      // random parts count / sizes
      while(left>0){
        int maxpart=min(M,left);
        int x;
        int mode=rng()%4;
        if(mode==0) x=maxpart;
        else if(mode==1) x=1+rng()%min(maxpart,8);
        else x=1+rng()%maxpart;
        rest.push_back(x); left-=x;
      }
      // sort not needed
      int Mmax=*max_element(rest.begin(),rest.end());
      int q0=max(41,2*Mmax+2);
      // closure failure test
      bool closure_ok=(q0-A1-A2-1>Mmax)&&(q0-2*A1-1>Mmax);
      if(closure_ok) continue;
      // ensure A1,A2 large deficits at q0: A1<= (q0+1)/2, A2<=...
      if(A2>(q0+1)/2) continue;
      tests++;
      bool neg; surv_b4(t,q0,A1,A2,rest,neg);
      if(neg){
        found++;
        printf("FOUND t=%d A1=%d A2=%d q0=%d M=%d parts=",t,A1,A2,q0,Mmax);
        for(size_t i=0;i<rest.size();i++) printf("%s%d",i?",":"",rest[i]);
        printf("\n"); fflush(stdout);
        if(found>=5) return 0;
      }
    }
  }
  printf("done tests=%lld found=%lld\n",tests,found);
}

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
      if(!admissible(q,a,b,c)) continue;
      any_ok=true;
      if(c>0&&member(c)){ pos_ok=true; int idx=lower_bound(vals.begin(),vals.end(),c)-vals.begin(); admocc[idx]+=occ;}
    }
    if(any_ok) pa+=occ;
    if(pos_ok) pp+=occ;
  }
  zp=0;
  for(int i=0;i<ns;i++) if(admocc[i]>0) zp+=min((ll)mult[i],admocc[i]);
}
int main(){
  int t=68,A1=7,A2=14,q=100000;
  vector<int> rest={19,19,6,19,13,13};
  vector<int> lam={q-A1,q-A2}; for(int x:rest) lam.push_back(x);
  int h; ll pa,pp,zp; full(lam,q,h,pa,pp,zp);
  printf("h=%d pa=%lld pp=%lld zp=%lld\n",h,pa,pp,zp);
  ll z=min(pp,zp); ll msat=h+1+pa-z;
  ll coef,cnst;
  if(msat<=20){coef=40-3*pa;cnst=(ll)(20-pa)*t;}
  else{coef=2*(h+1-z)-pa;cnst=(h+1-z)*t;}
  printf("z=%lld msat=%lld coef=%lld cnst=%lld q0=41 f=%lld\n",z,msat,coef,cnst,coef*41+cnst);
}

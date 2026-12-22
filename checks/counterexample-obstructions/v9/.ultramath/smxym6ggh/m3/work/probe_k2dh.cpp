#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static void full(const vector<int>& lam,int q,int&h,ll&pa,ll&pp,ll&zp){
  h=lam.size();
  vector<int> vals=lam; sort(vals.begin(),vals.end()); vals.erase(unique(vals.begin(),vals.end()),vals.end());
  int ns=vals.size(); vector<int> mult(ns,0);
  for(int x:lam){int idx=lower_bound(vals.begin(),vals.end(),x)-vals.begin(); mult[idx]++;}
  pa=pp=0; vector<ll> admocc(ns,0);
  auto member=[&](int c)->int{auto it=lower_bound(vals.begin(),vals.end(),c); return (it!=vals.end()&&*it==c)?1:0;};
  for(int i=0;i<ns;i++)for(int j=i;j<ns;j++){
    int a=vals[i],b=vals[j];
    ll occ=(a==b)?(ll)mult[i]*(mult[i]+1)/2:(ll)mult[i]*mult[j];
    bool any=false,pos=false;
    for(int d=-1;d<=1;d++){
      int c=a+b-q+d; if(c<0||c>q-1) continue;
      if(d==1&&(a==q-1||b==q-1)) continue;
      if(c==0) any=true; else if(member(c)){ any=true; pos=true; int idx=lower_bound(vals.begin(),vals.end(),c)-vals.begin(); admocc[idx]+=occ;}
    }
    if(any) pa+=occ; if(pos) pp+=occ;
  }
  zp=0; for(int i=0;i<ns;i++) if(admocc[i]>0) zp+=min((ll)mult[i],admocc[i]);
}
static ll minf(int q,int t,int h,ll pa,ll pp,ll zp){
  ll D=2LL*q+t; ll m0=max(20,h+1); ll z=min(pp,zp);
  vector<ll> cand={m0}; ll base=pa-z+h+1;
  for(ll m=base-1;m<=base+1;m++) if(m>=m0) cand.push_back(m);
  ll best=LLONG_MAX; for(ll m:cand){ ll B=min(pa,z+m-1-h); ll val=m*D-B*(q+D); best=min(best,val);} return best;
}
int main(){
  mt19937 rng(777);
  ll tests=0,neg=0;
  for(int t=0;t<=150;t++) for(int tt=0;tt<20000;tt++){
    int q=4*t+2 + (rng()%50);
    if(q<41) q=41+ rng()%20;
    int Amax=(q+1)/2;
    int A1=1+rng()%min(Amax, max(1,t/2+5));
    int lo=2*A1+3; if(lo>Amax) continue;
    int A2=lo+rng()%(Amax-lo+1);
    int R=t+A1+A2; int Mmax=(q-2)/2;
    // random partition of R with parts <= Mmax
    if(Mmax<=0) continue;
    // choose parts count random and composition
    vector<int> rest; int left=R;
    while(left>0){
      int cap=min(Mmax,left);
      int x=1+rng()%cap;
      if(rng()%3==0) x=cap;
      if(rng()%10==0) x=1+rng()%min(cap, max(1,A2-1));
      rest.push_back(x); left-=x;
    }
    vector<int> lam={q-A1,q-A2}; for(int x:rest) lam.push_back(x);
    int h; ll pa,pp,zp; full(lam,q,h,pa,pp,zp);
    ll val=minf(q,t,h,pa,pp,zp);
    tests++;
    if(val<0){
      neg++;
      printf("NEG t=%d q=%d A1=%d A2=%d h=%d pa=%lld pp=%lld zp=%lld minf=%lld parts=",t,q,A1,A2,h,pa,pp,zp,val);
      for(size_t i=0;i<rest.size();i++) printf("%s%d",i?",":"",rest[i]);
      printf("\n"); fflush(stdout);
      if(neg>=5) return 0;
    }
  }
  printf("done tests=%lld neg=%lld\n",tests,neg);
}

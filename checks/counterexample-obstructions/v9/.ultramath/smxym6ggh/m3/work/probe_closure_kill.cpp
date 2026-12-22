#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static void full(const vector<int>& lam,int q,int&h,ll&pa,ll&pp,ll&zp){
  h=lam.size();
  vector<int> vals=lam; sort(vals.begin(),vals.end()); vals.erase(unique(vals.begin(),vals.end()),vals.end());
  int ns=vals.size();
  vector<int> mult(ns,0);
  for(int x:lam){int idx=lower_bound(vals.begin(),vals.end(),x)-vals.begin(); mult[idx]++;}
  pa=pp=0; vector<ll> admocc(ns,0);
  auto member=[&](int c)->int{auto it=lower_bound(vals.begin(),vals.end(),c); return (it!=vals.end()&&*it==c)?1:0;};
  for(int i=0;i<ns;i++)for(int j=i;j<ns;j++){
    int a=vals[i],b=vals[j];
    ll occ=(a==b)?(ll)mult[i]*(mult[i]+1)/2:(ll)mult[i]*mult[j];
    bool any_ok=false,pos_ok=false;
    for(int d=-1;d<=1;d++){
      int c=a+b-q+d;
      if(c<0||c>q-1) continue;
      if(d==1&&(a==q-1||b==q-1)) continue;
      if(c==0) any_ok=true;
      else if(member(c)){ any_ok=true; pos_ok=true; int idx=lower_bound(vals.begin(),vals.end(),c)-vals.begin(); admocc[idx]+=occ;}
    }
    if(any_ok) pa+=occ;
    if(pos_ok) pp+=occ;
  }
  zp=0; for(int i=0;i<ns;i++) if(admocc[i]>0) zp+=min((ll)mult[i],admocc[i]);
}
static ll minf(int q,int t,int h,ll pa,ll pp,ll zp){
  ll D=2LL*q+t; ll m0=max(20,h+1);
  ll z=min(pp,zp);
  vector<ll> cand={m0};
  ll base=pa-z+h+1;
  for(ll m=base-1;m<=base+1;m++) if(m>=m0) cand.push_back(m);
  ll best=LLONG_MAX;
  for(ll m:cand){
    ll B4=min(pa, z+m-1-h);
    ll val=m*D-B4*(q+D);
    best=min(best,val);
  }
  return best;
}
int main(){
  mt19937 rng(999);
  ll tests=0,neg=0;
  for(int q=41;q<=120;q++){
    for(int t=0;t<=120;t++){
      for(int trial=0;trial<200;trial++){
        int Amax=(q+1)/2; int Mmax=(q-2)/2;
        int A1=1+rng()%Amax;
        int A2=A1+rng()%(Amax-A1+1);
        int R=t+A1+A2;
        // generate partition of R with parts <=Mmax, include a max part M
        if(Mmax<=0||R<=0) continue;
        int M=1+rng()%min(Mmax,R);
        int rem=R-M;
        vector<int> rest={M}; int left=rem;
        while(left>0){
          int cap=min(Mmax,left);
          int x=1+rng()%cap;
          // occasionally large
          if((rng()%4)==0) x=cap;
          rest.push_back(x); left-=x;
        }
        int actualM=*max_element(rest.begin(),rest.end());
        // k=2 requires large deficits are q-A1 >= q-A2 >= (q-1)/2 and rest < (q-1)/2; check A2<=Amax and Mmax
        // closure fail at this q:
        bool closure_ok=(q-A1-A2-1>actualM)&&(q-2*A1-1>actualM);
        if(closure_ok) continue;
        vector<int> lam={q-A1,q-A2}; for(int x:rest) lam.push_back(x);
        int h; ll pa,pp,zp; full(lam,q,h,pa,pp,zp);
        ll val=minf(q,t,h,pa,pp,zp);
        tests++;
        if(val<0){
          neg++;
          printf("NEG q=%d t=%d A1=%d A2=%d M=%d h=%d pa=%lld pp=%lld zp=%lld minf=%lld parts=",q,t,A1,A2,actualM,h,pa,pp,zp,val);
          for(size_t i=0;i<rest.size();i++) printf("%s%d",i?",":"",rest[i]);
          printf("\n"); fflush(stdout);
          if(neg>=10) return 0;
        }
      }
    }
  }
  printf("done tests=%lld neg=%lld\n",tests,neg);
}

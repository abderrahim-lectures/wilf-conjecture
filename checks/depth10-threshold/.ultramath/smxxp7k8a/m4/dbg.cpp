#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int B,D,W[12];
ll eval_rec(int idx,int rem,int s,int n,int q,int A){
 if(idx==B-1){int s2=s+rem*W[idx]; int J=(s2+A)/D; if(J<=q&&J>=2) return (ll)(n*(q-J)-q); return 0;}
 ll tot=0; for(int cnt=0;cnt<=rem;cnt++) tot+=eval_rec(idx+1,rem-cnt,s+cnt*W[idx],n,q,A); return tot;
}
int main(){int q=10,n=3; B=2; D=60; W[0]=W[1]=61; int A=59; int Lp=0; for(int i=0;i<B;i++){int ui=(W[i]+A)/D; cout<<"ui "<<ui<<"\n"; Lp+=ui-1;} cout<<"Lp "<<Lp<<"\n"; ll val=(ll)n*(n-1)*(q-1)-(ll)n*Lp; cout<<"const "<<val<<"\n"; for(int r=2;r<=q;r++){ ll t=eval_rec(0,r,0,n,q,A); cout<<"r "<<r<<" t "<<t<<"\n"; val+=t;} cout<<"val "<<val<<"\n";}

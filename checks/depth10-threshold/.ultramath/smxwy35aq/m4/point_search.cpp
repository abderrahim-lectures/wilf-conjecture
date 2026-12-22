#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int Q,U,B;
bool check(int m,int rho,const vector<int>& bs,ll &W0r_out,int* pqout=nullptr){
    int c=Q*m-rho;
    const ll INF=4e18;
    vector<ll> dist(m,INF); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq;
    pq.push({0,0});
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        for(int b:bs){ int nr=(r+b)%m; ll nd=d+b; if(nd<dist[nr]){ dist[nr]=nd; pq.push({nd,nr}); } }
    }
    if(dist[(c-1)%m]<=c-1) return false;
    vector<ll> w(m);
    for(int r=0;r<m;r++) w[r]=(dist[r]<c)?dist[r]:(ll)c+((r-(c%m)+m)%m);
    ll mx=0; for(ll x:w) mx=max(mx,x);
    if(mx!=(ll)c+m-1) return false;
    vector<char> dec(m,0);
    for(int j=1;j<m;j++) for(int l=j;l<m;l++){
        ll s=w[j]+w[l];
        if(s<=c+m-1){ int rr=(int)(s%m); if(rr>0 && w[rr]==s) dec[rr]=1; }
    }
    int n=0,pq_=0; vector<int> pj(Q+1,0);
    if((m+rho)/m!=1) return false;
    n=1; pj[1]++;
    for(int r=1;r<m;r++){
        if(dec[r]) continue;
        ll pp=w[r];
        if(pp<c){ n++; int lvl=(int)((pp+rho)/m); if(lvl<1||lvl>Q-1) return false; pj[lvl]++; }
        else pq_++;
    }
    for(int j=1;j<Q;j++){ int want=(j==1?1:(j==U?B:0)); if(pj[j]!=want) return false; }
    ll genus=0; for(int r=1;r<m;r++) genus+=(w[r]-r)/m;
    ll L=c-genus;
    W0r_out=1LL*n*L-1LL*Q*(m-pq_);
    if(pqout)*pqout=pq_;
    return true;
}
int main(int argc,char**argv){
    int q=atoi(argv[1]), u=atoi(argv[2]), b=atoi(argv[3]);
    double lam=atof(argv[4]), y1=atof(argv[5]), y2=atof(argv[6]);
    int Mmax=argc>7?atoi(argv[7]):200;
    int P=argc>8?atoi(argv[8]):2;
    Q=q;U=u;B=b;
    ll best=LLONG_MAX; int bm=0,brho=0; vector<int> bbs; int bpq=0;
    for(int m=10;m<=Mmax;m++){
        int rho0=(int)llround(lam*m), y10=(int)llround(y1*m), y20=(int)llround(y2*m);
        for(int dr=-P;dr<=P;dr++){
            int rho=rho0+dr; if(rho<0||rho>=m) continue;
            for(int d1=-P;d1<=P;d1++){
                int yy1=y10+d1; if(yy1<0||yy1>=m) continue;
                for(int d2=-P;d2<=P;d2++){
                    int yy2=y20+d2; if(yy2<0||yy2>=m||yy1==yy2) continue;
                    vector<int> bs(b);
                    bs[0]=u*m-rho+yy1; if(b>=2) bs[1]=u*m-rho+yy2;
                    sort(bs.begin(),bs.end());
                    ll w0r; int pq_;
                    if(check(m,rho,bs,w0r,&pq_)){
                        if(w0r<best){ best=w0r; bm=m; brho=rho; bbs=bs; bpq=pq_; }
                    }
                }
            }
        }
    }
    cout<<"BEST "<<best<<" m="<<bm<<" rho="<<brho<<" pq="<<bpq<<" bs=";
    for(int x:bbs) cout<<x<<","; cout<<"\n";
}

#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int Q,U,B;
ll bestW; int bm,brho; vector<int> bbs; long long foundcnt;

// compute semigroup from m, bs (sorted), c=Q*m-rho
// returns false if conductor != c or q != Q or profile != target
bool check(int m,int rho,const vector<int>& bs,ll &W0r_out,vector<int>* Pout=nullptr){
    int c=Q*m-rho;
    // Dijkstra on residues mod m with edges bs
    const ll INF=4e18;
    vector<ll> dist(m,INF); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq;
    pq.push({0,0});
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        for(int b:bs){
            int nr=(r+b)%m; ll nd=d+b;
            if(nd<dist[nr]){ dist[nr]=nd; pq.push({nd,nr}); }
        }
    }
    // conductor c requires c-1 not in S = <m,bs> U [c,inf)
    int rc=(c-1)%m;
    if(dist[rc]<=c-1) return false;
    // Apery w[r] = dist[r] if dist[r]<c else smallest >=c congruent r
    vector<ll> w(m);
    for(int r=0;r<m;r++){
        if(dist[r]<c) w[r]=dist[r];
        else {
            ll base=c + ((r - (c%m) + m)%m);
            w[r]=base;
        }
    }
    // check max w = c+m-1 (should hold: residue (c+m-1)%m has rep c+m-1; if dist<c then smaller? dist<=c+m-1 with same residue -> dist congruent; could be c-1? impossible because c-1 not in S; so dist>=c -> w=c+m-1)
    ll mx=0; for(ll x:w) mx=max(mx,x);
    if(mx != (ll)c+m-1) return false;
    // decomposable Apery elements
    vector<char> inX(m,0);
    for(int r=0;r<m;r++) inX[(int)(w[r]%m)]=1; // trivial
    // map value->residue: w[r]%m==r
    vector<char> dec(m,0);
    for(int j=1;j<m;j++) for(int l=j;l<m;l++){
        ll s=w[j]+w[l];
        if(s<=c+m-1){
            int rr=(int)(s%m);
            if(rr>0 && w[rr]==s) dec[rr]=1;
        }
    }
    int n=0,pq_=0; vector<int> pj(Q+1,0);
    // P = m plus nondec w[r]
    // m itself
    int lvlm=(m+rho)/m; if(lvlm!=1) return false; // should be 1
    n=1; pj[1]++;
    for(int r=1;r<m;r++){
        if(dec[r]) continue;
        ll pp=w[r];
        if(pp<c){
            n++; int lvl=(int)((pp+rho)/m);
            if(lvl<1||lvl>Q-1) return false;
            pj[lvl]++;
        } else pq_++;
    }
    // profile must be p1=1, pu=B, others 0 (and p_Q? P∩L excludes pq)
    for(int j=1;j<Q;j++){
        int want=(j==1?1:(j==U?B:0));
        if(pj[j]!=want) return false;
    }
    ll genus=0; for(int r=1;r<m;r++) genus+=(w[r]-r)/m;
    ll L=c-genus;
    ll W0r=1LL*n*L-1LL*Q*(m-pq_);
    W0r_out=W0r;
    if(Pout) { Pout->clear(); Pout->push_back(m); for(int r=1;r<m;r++) if(!dec[r]) Pout->push_back((int)w[r]); }
    return true;
}

void rec_y(int idx,int start,int m,int rho,int u,vector<int>& ys,int c,int &count){
    if(idx==B){
        vector<int> bs(B);
        for(int i=0;i<B;i++) bs[i]=u*m-rho+ys[i];
        // distinct residues check
        static vector<int> seen; // use small array
        bool ok=true;
        for(int i=0;i<B;i++) for(int j=0;j<i;j++) if(bs[i]%m==bs[j]%m){ok=false;break;}
        if(!ok) return;
        ll w0r;
        if(check(m,rho,bs,w0r,nullptr)){
            count++; foundcnt++;
            if(w0r<bestW){ bestW=w0r; bm=m; brho=rho; bbs=bs; }
        }
        return;
    }
    for(int y=start;y<m;y++){
        ys[idx]=y;
        rec_y(idx+1,y,m,rho,u,ys,c,count);
    }
}

int main(int argc,char**argv){
    int Mmax=argc>1?atoi(argv[1]):20;
    int qlo=argc>2?atoi(argv[2]):10;
    int qhi=argc>3?atoi(argv[3]):12;
    int bmax=argc>4?atoi(argv[4]):3;
    for(int q=qlo;q<=qhi;q++){
      for(int b=1;b<=bmax;b++){
        for(int u=2;u<=q-1;u++){
            Q=q;U=u;B=b; bestW=LLONG_MAX; foundcnt=0; bm=0;brho=0;bbs.clear();
            auto t0=chrono::steady_clock::now();
            for(int m=max(3,b+2);m<=Mmax;m++){
                for(int rho=0;rho<m;rho++){
                    int c=q*m-rho;
                    vector<int> ys(b);
                    int cnt=0;
                    rec_y(0,0,m,rho,u,ys,c,cnt);
                }
            }
            double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
            cout<<"SL q="<<q<<" u="<<u<<" b="<<b<<" best="<<(bestW==LLONG_MAX?string("NONE"):to_string(bestW))
                <<" m="<<bm<<" rho="<<brho<<" bs=";
            for(int x:bbs) cout<<x<<",";
            cout<<" found="<<foundcnt<<" time="<<fixed<<setprecision(2)<<el<<"\n";
            cout.flush();
        }
      }
    }
}

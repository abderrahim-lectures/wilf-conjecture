#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll comb(int a,int b){ if(b<0||b>a) return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r; }
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v; }

struct Info {
    bool valid=false;
    int q=0,m=0,rho=0,R=0,n=0,C=0,D=0,pq=0;
    ll J=0,Lp=0,W0=0,phi=0,G=0,H=0;
    vector<int> alpha,p,profile,k;
};

Info analyze(int q,int m,int rho,const vector<int>& k){
    Info in; in.q=q; in.m=m; in.rho=rho; in.R=m-1-rho; in.k=k;
    int R=in.R;
    // validations
    for(int r=1;r<m;r++){
        if(k[r]<1) return in;
        int cap = (r<=R? q : q-1);
        if(k[r]>cap) return in;
    }
    if(k[R]!=q) return in;
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int s=i+j, rr=s%m, eps=(s>=m?1:0);
        if(rr && k[rr] > k[i]+k[j]+eps) return in;
    }
    vector<int> alpha(q+1,0), p(q+1,0), prof(q,0);
    alpha[0]=1;
    vector<char> dec(m,0);
    for(int i=1;i<m;i++){
        for(int j=i;j<m;j++){
            int s=i+j, rr=s%m, eps=(s>=m?1:0);
            if(rr && k[rr]==k[i]+k[j]+eps){ dec[rr]=1; }
        }
    }
    // dec[rr] computed when equality; careful: equality inequality is k_rr = k_i+k_j+eps
    for(int r=1;r<m;r++){
        int lev = k[r] + (r>R ? 1 : 0);
        if(lev<1||lev>q) return in;
        if(lev<=q-1){ alpha[lev]++; if(!dec[r]){ p[lev]++; prof[lev]++; } }
        else { // lev==q
            if(!dec[r]) p[q]++; else alpha[q]++;
        }
    }
    // wait p[q] primitive above conductor counted separately; prof only j<=q-1
    int n=1; for(int j=1;j<=q-1;j++) n+=p[j]; // +1 for m in P_1
    int C=0; for(int j=0;j<=q-1;j++) C+=alpha[j];
    // check m = C + |Xq| and dq = m - p_q = C + alpha_q
    int Xq=0; for(int r=1;r<m;r++) if(k[r]+(r>R?1:0)==q) Xq++;
    if(C+Xq != m) { cerr<<"Xq fail\n"; exit(2); }
    if(C+alpha[q] != m-p[q]) { cerr<<"dq fail\n"; exit(2); }
    ll L=0; for(int j=0;j<=q-1;j++) L+=(ll)(q-j)*alpha[j];
    ll dq=C+alpha[q];
    ll W0=(ll)n*L - (ll)q*dq + rho;
    ll phi=Phi(q,n);
    ll D=alpha[q], J=(ll)q*alpha[q], Lp=0;
    for(int j=2;j<=q-1;j++){ int bj=alpha[j]-p[j]; D+=bj; J+=(ll)j*bj; }
    for(int j=1;j<=q-1;j++) Lp+=(ll)(j-1)*p[j];
    ll K=(ll)n*(n-1)*(q-1)+comb(n+q-2,q-1)-(ll)n*n;
    ll H=K-(ll)n*Lp+(ll)(n-1)*q*D-(ll)n*J;
    if(H != W0-rho-phi){ cerr<<"H fail "<<H<<" "<<W0-rho-phi<<"\n"; exit(2); }
    in.valid=true; in.n=n; in.C=C; in.D=(int)D; in.pq=p[q]; in.J=J; in.Lp=Lp;
    in.W0=W0; in.phi=phi; in.G=W0-phi; in.H=H; in.alpha=alpha; in.p=p; in.profile=prof;
    return in;
}

bool kunz_ok(int m,const vector<int>& k){
    for(int i=1;i<m;i++){
        if(k[i]<1) return false;
        for(int j=i;j<m;j++){
            int s=i+j, r=s%m, eps=(s>=m?1:0);
            if(r && k[r]>k[i]+k[j]+eps) return false;
        }
    }
    return true;
}
bool can_dec(int m,int R,const vector<int>& k,int r){
    if(r==R||k[r]<=1) return false;
    for(int j=1;j<m;j++){
        int s=r+j, t=s%m, eps=(s>=m?1:0);
        if(t && k[t] > (k[r]-1)+k[j]+eps) return false;
    }
    int s=2*r, t=s%m, eps=(s>=m?1:0);
    if(t && k[t] > 2*(k[r]-1)+eps) return false;
    return true;
}
bool can_inc(int m,int R,int q,const vector<int>& k,int r){
    int cap=(r<=R? q:q-1);
    if(k[r]>=cap) return false;
    for(int i=1;i<m;i++){
        int j=(r-i)%m; if(j<0) j+=m; if(j==0) continue;
        int s=i+j, eps=(s>=m?1:0);
        if(k[r]+1 > k[i]+k[j]+eps) return false;
    }
    return true;
}

int main(int argc,char**argv){
    string mode=argc>1?argv[1]:"";
    if(mode=="walk"){
        // walk q m rho steps seed sampleEvery
        int q=atoi(argv[2]),m=atoi(argv[3]),rho=atoi(argv[4]);
        long long steps=atoll(argv[5]); unsigned long long seed=stoull(argv[6]);
        long long every=argc>7?atoll(argv[7]):100;
        int R=m-1-rho;
        mt19937_64 rng(seed);
        vector<int> k(m,0);
        for(int r=1;r<m;r++) k[r]=(r<=R? q:q-1);
        if(!kunz_ok(m,k)){ cerr<<"base fails\n"; return 3; }
        ll bestH=LLONG_MAX,bestG=LLONG_MAX; Info bH,bG;
        long long samples=0,negH=0,negG=0;
        for(long long step=0; step<steps; step++){
            int r=1+(int)(rng()%(m-1));
            bool up=rng()&1;
            if(up){ if(can_inc(m,R,q,k,r)) k[r]++; }
            else { if(can_dec(m,R,k,r)) k[r]--; }
            if(step%every==0 || step==steps-1){
                auto in=analyze(q,m,rho,k);
                if(!in.valid) continue;
                samples++;
                if(in.H<0) negH++;
                if(in.G<0) negG++;
                if(in.H<bestH){bestH=in.H;bH=in;}
                if(in.G<bestG){bestG=in.G;bG=in;}
            }
        }
        auto print=[&](const char* tag,const Info&in){
            cout<<tag<<" H "<<in.H<<" G "<<in.G<<" q "<<in.q<<" n "<<in.n<<" m "<<in.m<<" rho "<<in.rho<<" C "<<in.C<<" D "<<in.D<<" J "<<in.J<<" Lp "<<in.Lp<<" pq "<<in.pq<<" W0 "<<in.W0<<" profile";
            for(int j=1;j<in.q;j++) cout<<" "<<in.profile[j]; cout<<" alpha";
            for(int j=0;j<=in.q;j++) cout<<" "<<in.alpha[j]; cout<<" k";
            for(int r=1;r<in.m;r++) cout<<" "<<in.k[r]; cout<<"\n";
        };
        cout<<"samples "<<samples<<" negH "<<negH<<" negG "<<negG<<"\n";
        print("bestH",bH); print("bestG",bG);
        return 0;
    }
    if(mode=="enum"){
        // enum q m rho  (enumerate all valid Kunz vectors with exact q,rho) - careful huge
        int q=atoi(argv[2]),m=atoi(argv[3]),rho=atoi(argv[4]);
        int R=m-1-rho;
        vector<int> k(m,0);
        ll bestH=LLONG_MAX,bestG=LLONG_MAX; Info bH,bG; long long cnt=0,negH=0;
        function<void(int)> dfs=[&](int i){
            if(i==m){
                auto in=analyze(q,m,rho,k); if(!in.valid) return;
                cnt++; if(in.H<0) negH++;
                if(in.H<bestH){bestH=in.H;bH=in;}
                if(in.G<bestG){bestG=in.G;bG=in;}
                return;
            }
            int cap=(i<=R? q:q-1);
            if(i==R){ k[i]=q; // must equal q
                bool ok=true; // check constraints involving i with already assigned? i is max index currently; only future need check, but check pairs among assigned
                for(int a=1;a<=i&&ok;a++) for(int b=a;b<=i;b++){ int s=a+b, rr=s%m, eps=(s>=m?1:0); if(rr && rr<=i && k[rr]>k[a]+k[b]+eps) ok=false; }
                if(ok) dfs(i+1);
                return;
            }
            for(int v=1;v<=cap;v++){
                k[i]=v; bool ok=true;
                // check constraints among indices <=i (where result <=i)
                for(int a=1;a<=i&&ok;a++) for(int b=a;b<=i;b++){ int s=a+b, rr=s%m, eps=(s>=m?1:0); if(rr && rr<=i && k[rr]>k[a]+k[b]+eps) ok=false; }
                if(ok) dfs(i+1);
            }
        };
        dfs(1);
        auto print=[&](const char* tag,const Info&in){
            cout<<tag<<" H "<<in.H<<" G "<<in.G<<" q "<<in.q<<" n "<<in.n<<" m "<<in.m<<" rho "<<in.rho<<" C "<<in.C<<" D "<<in.D<<" J "<<in.J<<" Lp "<<in.Lp<<" pq "<<in.pq<<" W0 "<<in.W0<<" profile";
            for(int j=1;j<in.q;j++) cout<<" "<<in.profile[j]; cout<<" alpha";
            for(int j=0;j<=in.q;j++) cout<<" "<<in.alpha[j]; cout<<" k";
            for(int r=1;r<in.m;r++) cout<<" "<<in.k[r]; cout<<"\n";
        };
        cout<<"count "<<cnt<<" negH "<<negH<<"\n"; print("bestH",bH); print("bestG",bG);
        return 0;
    }
    cerr<<"unknown mode\n"; return 1;
}

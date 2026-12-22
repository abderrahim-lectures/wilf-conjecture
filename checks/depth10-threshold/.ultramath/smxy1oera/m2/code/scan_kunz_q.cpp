// Exact scan of all Kunz vectors of multiplicity m and depth q=max x_i.
// Computes W0 from the definitions (Apery values, primitive generators, |L|, d_q).
#include <bits/stdc++.h>
using namespace std;
int m,qmax;
int x[32];
long long cnt=0, negcnt=0;
long long bestW= (1LL<<60);
vector<int> bestx; int bestq=0;

bool valid_partial(int i){
    // check all Kunz inequalities among assigned x[1..i]
    for(int a=1;a<=i;a++) for(int b=a;b<=i;b++){
        int s=a+b;
        if(s<=i){ if(x[a]+x[b] < x[s]) return false; }
        else if(s>=m){ int k=s-m; if(k>=1 && k<=i){ if(x[a]+x[b]+1 < x[k]) return false; } }
    }
    return true;
}
long long evalW(int &outn,int &outpq,int &outrho,int &outq,int &outL,int &outdq){
    int q=0,istar=0;
    for(int i=1;i<m;i++){ if(x[i]>q){q=x[i];istar=i;} else if(x[i]==q && i>istar){istar=i;} }
    int rho=m-1-istar;
    long long g=0; for(int i=1;i<m;i++) g+=x[i];
    long long c=(long long)q*m-rho;
    long long L=c-g;
    // primitive Apéry elements: i>=1 with no a,b>=1 s.t. w_a+w_b=w_i
    bool decomp[32]; memset(decomp,0,m*sizeof(bool));
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){
        int s=a+b;
        int i=s%m; int carry=(s>=m)?1:0;
        if(i==0) continue;
        if(x[i]==x[a]+x[b]+carry) decomp[i]=true;
    }
    int n=1, pq=0;
    for(int i=1;i<m;i++){
        if(decomp[i]) continue;
        long long wi=(long long)i+(long long)m*x[i];
        if(wi<c) n++;
        else if(wi>=c && wi<c+m) pq++;
        else { cerr<<"bad level\n"; exit(1); }
    }
    int dq=m-pq;
    long long W0=(long long)n*L-(long long)q*dq+rho;
    outn=n; outpq=pq; outrho=rho; outq=q; outL=(int)L; outdq=dq;
    return W0;
}
void rec(int i,int curmax){
    if(i==m){
        if(curmax!=qmax) return;
        cnt++;
        int n,pq,rho,q,L,dq;
        long long W0=evalW(n,pq,rho,q,L,dq);
        if(W0<bestW){ bestW=W0; bestx.assign(x+1,x+m); bestq=q; }
        if(W0<0){
            negcnt++;
            if(negcnt<=20){
                cout<<"NEG m="<<m<<" q="<<q<<" rho="<<rho<<" n="<<n<<" pq="<<pq<<" dq="<<dq<<" L="<<L<<" W0="<<W0<<" x=";
                for(int j=1;j<m;j++) cout<<x[j]<<(j+1<m?",":"");
                cout<<"\n";
            }
        }
        return;
    }
    for(int v=1;v<=qmax;v++){
        // prune if even with remaining max cannot reach qmax? handled at leaf
        x[i]=v;
        if(valid_partial(i)) rec(i+1,max(curmax,v));
    }
    x[i]=0;
}
int main(int argc,char**argv){
    if(argc<3){cerr<<"usage: scan_kunz_q m q\n";return 1;}
    m=atoi(argv[1]); qmax=atoi(argv[2]);
    rec(1,0);
    cout<<"DONE m="<<m<<" q="<<qmax<<" count="<<cnt<<" bestW="<<bestW<<" bestq="<<bestq<<" neg="<<negcnt<<" bestx=";
    for(size_t j=0;j<bestx.size();j++) cout<<bestx[j]<<(j+1<bestx.size()?",":"");
    cout<<"\n";
    return 0;
}

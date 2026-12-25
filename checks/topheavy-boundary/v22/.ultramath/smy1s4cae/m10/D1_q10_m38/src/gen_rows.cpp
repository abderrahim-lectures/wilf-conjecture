#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

static int Q, M, MINL;
static i64 combv[80][16];
i64 C(int n,int k);

static i64 PhiQ(int q,int n){ return (i64)n*n - C(n+q-2,q-1); }
static i64 BQ(int q,int n){
    i64 best = LLONG_MAX;
    for(int k=1;k<=q;k++){
        i64 v = (i64)(q-k)*((i64)n*n - C(n+k-1,k));
        if(v<best) best=v;
    }
    return best;
}
static i64 safeBound(int q,int n){
    // All-profile W0 >= Phi_q(n) is proved for q<=9 (q=4..9);
    // for q=10 the proved all-profile bound is W0 >= B_q(n).
    if(q<=9) return PhiQ(q,n);
    return BQ(q,n);
}

i64 C(int n,int k){
    if(k<0||k>n||n<0) return 0;
    if(n<80 && k<16) return combv[n][k];
    // fallback
    __int128 r=1;
    for(int i=1;i<=k;i++){ r=r*(n-k+i)/i; }
    return (i64)r;
}

struct Gen {
    int al[16];
    vector<array<int,32>> rows;
    // temporary p
    int pv[16];
    long long nodes=0;

    i64 caps_q(int i, int rho, int m){
        int Lm=rho, L0=m, Lp=max(0,m-rho-1);
        i64 tot=0;
        for(int kap=-1; kap<=1; kap++){
            i64 s=0;
            for(int j=1;j<Q;j++){
                int k=i-kap-j;
                if(k<j || k>Q-1 || k<1) continue;
                if(kap==-1 && (j==1 || k==1)) continue;
                i64 x=al[j], y=al[k];
                s += (j==k ? x*(x+1)/2 : x*y);
            }
            if(s==0) continue;
            i64 ln = (kap==-1?Lm:(kap==0?L0:Lp));
            tot += min(ln,s);
        }
        return tot;
    }

    void emit(int rho, int L, int n, int D, int delta, int aq, int pq, int e){
        array<int,32> v{};
        int idx=0;
        v[idx++]=L;
        for(int i=1;i<Q;i++) v[idx++]=al[i];
        for(int i=2;i<Q;i++) v[idx++]=pv[i];
        v[idx++]=n; v[idx++]=D; v[idx++]=delta; v[idx++]=aq; v[idx++]=pq;
        v[idx++]=M; v[idx++]=e; v[idx++]=rho; v[idx++]=0; v[idx++]=0;
        rows.push_back(v);
    }

    void process_rho_p(int rho,int L,int Delta,int H,int delta,int top,int capq){
        int h=H-1;
        int LT=L-H;
        int n=1+al[1];
        for(int i=2;i<Q;i++) n+=pv[i];
        if(n<5 || 3*n>=M) return;
        int pq_lo=max(0, top-capq);
        int pq_hi=min(top-1, (M-1)/3 - n); // 3e<M, e=n+pq
        if(pq_lo>pq_hi) return;
        i64 phiS = safeBound(Q,n);
        int p_last = pv[Q-1];
        int nT = n - p_last;
        if(nT<2) return;
        i64 phiT = safeBound(Q-1,nT);
        for(int pq=pq_lo; pq<=pq_hi; pq++){
            int aq=top-pq;
            int e=n+pq;
            if(e*L >= Q*M - rho) continue; // W<0
            int ptop=p_last+pq+aq;
            int eT=n+pq+aq; // e+aq
            if((i64)eT*LT < (i64)(Q-1)*M - rho) continue; // W(T)>=0
            i64 W0=(i64)n*L - (i64)Q*(M-pq) + rho;
            if(W0 < phiS) continue;
            i64 W0T=(i64)nT*LT - (i64)(Q-1)*(M-ptop) + rho;
            if(W0T < phiT) continue;
            int D=H-n; // D_0 = H - n, matching accepted enum_signatures.py
            emit(rho,L,n,D,delta,aq,pq,e);
        }
    }

    void rec_p(int i, int rho, int L, int Delta, int H, int delta, int top, int* cap, int capq){
        if(i==Q){
            process_rho_p(rho,L,Delta,H,delta,top,capq);
            return;
        }
        int lo=max(0, al[i]-cap[i]);
        int hi=al[i];
        for(int v=lo; v<=hi; v++){
            pv[i]=v;
            rec_p(i+1,rho,L,Delta,H,delta,top,cap,capq);
        }
    }

    void process_alpha(int Delta){
        int L=Q+Delta;
        if(L<MINL) return;
        int H=1, h=0;
        for(int i=1;i<Q;i++){ H+=al[i]; h+=al[i]; }
        int top=M-1-h;
        if(top<1) return;
        int delta=0;
        for(int i=1;i<Q-1;i++) delta+=(Q-1-i)*al[i];
        if(delta < Q/2 - 1) return;
        int cap[16];
        for(int rho=0; rho<=M-2; rho++){
            int rstar=M-1-rho;
            if(al[1] > rstar) continue;
            for(int i=2;i<=Q;i++) cap[i]=(int)caps_q(i,rho,M);
            rec_p(2,rho,L,Delta,H,delta,top,cap,cap[Q]);
        }
    }

    void rec_alpha(int j, int rem){
        if(j==Q-1){
            al[j]=rem;
            process_alpha(0); // Delta computed separately
            return;
        }
        int w=Q-j;
        for(int v=0; v*w<=rem; v++){
            al[j]=v;
            rec_alpha(j+1, rem-v*w);
        }
    }

    void run(){
        rows.clear();
        int maxDelta = (Q*M-1)/5 - Q; // 5*(Q+Delta)<Q*M
        if(maxDelta<0) return;
        for(int Delta=0; Delta<=maxDelta; Delta++){
            // enumerate alphas with weighted sum Delta
            function<void(int,int)> rec = [&](int j,int rem){
                if(j==Q-1){ al[j]=rem; process_alpha(Delta); return; }
                int w=Q-j;
                for(int v=0; v*w<=rem; v++){ al[j]=v; rec(j+1, rem-v*w); }
            };
            rec(1,Delta);
        }
    }
};

int main(int argc,char**argv){
    if(argc<4){ cerr<<"usage: gen_rows q m minL [out]\n"; return 2; }
    Q=atoi(argv[1]); M=atoi(argv[2]); MINL=atoi(argv[3]);
    for(int n=0;n<80;n++){ combv[n][0]=1; for(int k=1;k<16;k++){ combv[n][k]=0; if(k<=n) combv[n][k]=(__int128)n*combv[n-1][k-1]/k; } }
    Gen g; g.run();
    // sort rows for deterministic output
    sort(g.rows.begin(), g.rows.end(), [](const array<int,32>&a,const array<int,32>&b){
        for(int i=0;i<32;i++) if(a[i]!=b[i]) return a[i]<b[i];
        return false;
    });
    if(argc>=5){
        ofstream fout(argv[4]);
        for(auto &v:g.rows){
            // determine count by Q
            int len=1+(Q-1)+(Q-2)+10; // L + alphas + p2.. + n,D,delta,aq,pq,m,e,rho,0,0 = 2Q+8
            for(int i=0;i<len;i++){ if(i) fout<<" "; fout<<v[i]; }
            fout<<"\n";
        }
    }
    map<int,int> dist; for(auto &v:g.rows) dist[v[0]]++;
    cout<<"q="<<Q<<" m="<<M<<" minL="<<MINL<<" rows="<<g.rows.size()<<" distL=";
    bool first=true; for(auto &kv:dist){ if(!first) cout<<","; first=false; cout<<kv.first<<":"<<kv.second; }
    cout<<"\n";
    return 0;
}

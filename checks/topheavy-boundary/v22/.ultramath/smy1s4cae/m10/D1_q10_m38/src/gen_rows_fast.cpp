// Exact block-aggregated enumerator/counter/slice writer equivalent to
// accepted gen_rows_stream.cpp (q,m,minL).  Same canonical row order and
// byte-identical row format; no floating point; integer arithmetic only.
// Modes:
//   count                        -> prints q=.. m=.. minL=.. rows=<exact>
//   count_delta                  -> per-Delta exact counts + total
//   prefix OUTDIR NSHARDS        -> writes NSHARDS shards of 500000 rows each
//                                   (s_0000.txt ....) in canonical order
//   slice START COUNT OUTFILE    -> writes canonical rows [START,START+COUNT)
//   stdout                       -> writes full canonical stream to stdout
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static int Q, M, MINL;
static i64 combv[80][16];
static i64 phiSafeS[40], phiSafeT[40];

static i64 C(int n,int k){
    if(k<0||k>n||n<0) return 0;
    if(n<80 && k<16) return combv[n][k];
    i128 r=1;
    for(int i=1;i<=k;i++){ r=r*(n-k+i)/i; }
    return (i64)r;
}
static i64 PhiQ(int q,int n){ return (i64)n*n - C(n+q-2,q-1); }
static i64 BQ(int q,int n){
    i64 best = LLONG_MAX;
    for(int k=1;k<=q;k++){
        i64 v = (i64)(q-k)*((i64)n*n - C(n+k-1,k));
        if(v<best) best=v;
    }
    return best;
}
static i64 safeBoundRaw(int q,int n){
    if(q<=9) return PhiQ(q,n);
    return BQ(q,n);
}
static inline i64 phiS(int n){ return phiSafeS[n]; }
static inline i64 phiT(int n){ return phiSafeT[n]; }

static inline i64 ceil_div(i128 a, i64 b){
    // b > 0
    if(a>=0) return (i64)((a + b - 1)/b);
    return -(i64)((-a)/b);
}

struct FastGen {
    int al[16];
    int pv[16];
    long long rowcount=0;
    // output
    bool emitting=false;
    FILE* out=nullptr;
    string obuf;
    long long start=0, end=0;
    bool stopflag=false;
    // prefix multi-shard
    bool shardmode=false;
    string sharddir;
    int shard_idx=0;
    long long shard_cur=0;
    FILE* shardfp=nullptr;
    static const long long SHARD_LINES=500000;
    int nshards=0;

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

    // count of pq values emitted for fixed n and p_last=v, given block params
    inline long long pq_count(long long n, long long v, int L, int H, int top, i64 capq, int rho) const {
        long long LT=(long long)L - H;
        long long nT=n-v;
        if(nT<2) return 0;
        long long pq_lo = max(0LL, (long long)top - (long long)capq);
        long long pq_hi = min((long long)top - 1, (long long)((M-1)/3) - n);
        if(pq_lo>pq_hi) return 0;
        i64 phS = phiS(n);
        i64 phT = phiT(nT);
        // condition 2 (T side W(T)>=0) and condition 4 (T depth bound)
        long long ptop = v + top;
        long long eT = n + top;
        if((i64)eT*LT < (i64)(Q-1)*M - rho) return 0;
        i64 W0T = (i64)nT*LT - (i64)(Q-1)*(M-ptop) + rho;
        if(W0T < phT) return 0;
        // condition 1: (n+pq)*L < Q*M-rho
        long long hi1 = (long long)(((long long)Q*M - rho - 1) / L) - n;
        // condition 3: W0 >= phiS
        i128 numS = (i128)phS + (i128)Q*M - rho - (i128)n*L;
        long long lo2 = ceil_div(numS, (i64)Q);
        long long lo = max(pq_lo, lo2);
        long long hi = min(pq_hi, hi1);
        if(hi<lo) return 0;
        return hi-lo+1;
    }

    // aggregate count for one (al, rho) block (all p vectors and pq)
    long long block_count(int rho, int L, int H, int top, i64* capOut=nullptr){
        i64 cap[16];
        for(int i=2;i<=Q;i++) cap[i]=caps_q(i,rho,M);
        if(capOut) for(int i=2;i<=Q;i++) capOut[i]=cap[i];
        int al1=al[1];
        int nmax=(M-1)/3;
        int maxT = nmax - 1 - al1;
        if(maxT < 0) return 0;
        // dp over T = sum_{i=2}^{Q-2} p_i, only sums <= maxT matter
        i64 dp[64], nd[64];
        if(maxT+2 >= 64) { fprintf(stderr,"maxT too large\n"); exit(3); }
        for(int s=0;s<=maxT+1;s++) dp[s]=0;
        dp[0]=1;
        for(int i=2;i<=Q-2;i++){
            int lo=max(0, al[i]-(int)cap[i]);
            int hi=al[i];
            int l=max(lo,0), h=min(hi,maxT);
            for(int s=0;s<=maxT+1;s++) nd[s]=0;
            for(int s=0;s<=maxT;s++) if(dp[s]){
                int hh=min(h, maxT-s);
                for(int v=l; v<=hh; v++) nd[s+v]+=dp[s];
            }
            for(int s=0;s<=maxT+1;s++) dp[s]=nd[s];
        }
        int vlo=max(0, al[Q-1]-(int)cap[Q-1]);
        int vhi=min(al[Q-1], maxT);
        long long total=0;
        for(int T=0;T<=maxT;T++) if(dp[T]){
            long long mult=dp[T];
            for(int v=vlo; v<=vhi; v++){
                long long n=1+al1+T+v;
                if(n<5 || 3*n>=M) continue;
                long long c=pq_count(n,v,L,H,top,cap[Q],rho);
                if(c) total += mult*c;
            }
        }
        return total;
    }

    // -------- emit helpers --------
    void write_row_fp(FILE* fp, int L0, const int* al_, const int* pv_, int n,int D,int delta,int aq,int pq,int e,int rho){
        // produce exactly: L al[1..Q-1] pv[2..Q-1] n D delta aq pq M e rho 0 0
        char buf[512]; int pos=0;
        auto add=[&](int x){ 
            if(x==0){ buf[pos++]='0'; return; }
            if(x<0){ buf[pos++]='-'; x=-x; }
            char t[16]; int k=0; while(x){ t[k++]='0'+(x%10); x/=10; }
            while(k) buf[pos++]=t[--k];
        };
        add(L0);
        for(int i=1;i<Q;i++){ buf[pos++]=' '; add(al_[i]); }
        for(int i=2;i<Q;i++){ buf[pos++]=' '; add(pv_[i]); }
        buf[pos++]=' '; add(n);
        buf[pos++]=' '; add(D);
        buf[pos++]=' '; add(delta);
        buf[pos++]=' '; add(aq);
        buf[pos++]=' '; add(pq);
        buf[pos++]=' '; add(M);
        buf[pos++]=' '; add(e);
        buf[pos++]=' '; add(rho);
        buf[pos++]=' '; add(0);
        buf[pos++]=' '; add(0);
        buf[pos++]='\n';
        fwrite(buf,1,pos,fp);
    }
    void emit_row(int n,int D,int delta,int aq,int pq,int L,int e,int rho){
        if(shardmode){
            if(!shardfp){
                char nm[1024]; snprintf(nm,sizeof(nm),"%s/s_%04d.txt", sharddir.c_str(), shard_idx);
                shardfp=fopen(nm,"wb");
                if(!shardfp){ perror(nm); exit(4); }
                shard_cur=0;
            }
            write_row_fp(shardfp, L, al, pv, n,D,delta,aq,pq,e,rho);
            shard_cur++; rowcount++;
            if(shard_cur==SHARD_LINES){
                fclose(shardfp); shardfp=nullptr; shard_idx++;
                if(shard_idx>=nshards){ stopflag=true; }
            }
        } else if(emitting){
            if(rowcount>=start && rowcount<end){
                write_row_fp(out, L, al, pv, n,D,delta,aq,pq,e,rho);
            }
            rowcount++;
            if(rowcount>=end) stopflag=true;
        } else {
            rowcount++;
        }
    }

    // full traversal expanding p vectors, with subtree pruning for impossible n
    void rec_p_emit(int i, int rho, int L, int H, int delta, int top, i64* cap, int partial){
        if(stopflag) return;
        if(i==Q){
            // leaf: p[vars 2..Q-1] set; compute n
            int n=1+al[1];
            for(int j=2;j<Q;j++) n+=pv[j];
            if(n<5 || 3*n>=M) return;
            int v=pv[Q-1];
            int nT=n-v;
            if(nT<2) return;
            int pq_lo=max(0, top-(int)cap[Q]);
            int pq_hi=min(top-1, (M-1)/3 - n);
            if(pq_lo>pq_hi) return;
            i64 phS=phiS(n), phT=phiT(nT);
            long long LT=(long long)L-H;
            int p_last=v;
            for(int pq=pq_lo; pq<=pq_hi; pq++){
                if(stopflag) return;
                int aq=top-pq; int e=n+pq;
                if((i64)e*L >= (i64)Q*M - rho) continue;
                int ptop=p_last+pq+aq; int eT=n+pq+aq;
                if((i64)eT*LT < (i64)(Q-1)*M - rho) continue;
                i64 W0=(i64)n*L - (i64)Q*(M-pq) + rho;
                if(W0 < phS) continue;
                i64 W0T=(i64)nT*LT - (i64)(Q-1)*(M-ptop) + rho;
                if(W0T < phT) continue;
                int D=H-n;
                emit_row(n,D,delta,aq,pq,L,e,rho);
                if(stopflag) return;
            }
            return;
        }
        int lo=max(0, al[i]-(int)cap[i]);
        int hi=al[i];
        // pruning: minimal/maximal possible total n from remaining variables
        int minRem=0, maxRem=0;
        for(int j=i;j<Q;j++){
            int l=max(0, al[j]-(int)cap[j]);
            minRem += l;
            maxRem += (j==Q-1 ? min(al[j], max(0,(M-1)/3 - 1 - al[1])) : min(al[j], max(0,(M-1)/3)));
        }
        int nmax=(M-1)/3;
        for(int v=lo; v<=hi; v++){
            if(stopflag) return;
            int minRest=0; for(int j=i+1;j<Q;j++){ int l=max(0, al[j]-(int)cap[j]); if(j==Q-1) l=min(l, max(0,nmax)); minRest+=l; }
            if(1+al[1]+partial+v+minRest > nmax) break; // since v increases
            pv[i]=v;
            // only recurse if some completion can have n<=nmax and n>=5 maybe
            int cur=partial+v;
            // max possible remaining (capped)
            int maxRest=0; for(int j=i+1;j<Q;j++){ maxRest+=al[j]; }
            if(1+al[1]+cur < 5 + 0 && 1+al[1]+cur+maxRest < 5) continue;
            rec_p_emit(i+1, rho,L,H,delta,top,cap,cur);
        }
    }

    void process_alpha(int Delta){
        if(stopflag) return;
        int L=Q+Delta;
        if(L<MINL) return;
        int H=1, h=0;
        for(int i=1;i<Q;i++){ H+=al[i]; h+=al[i]; }
        int top=M-1-h;
        if(top<1) return;
        int delta=0;
        for(int i=1;i<Q-1;i++) delta+=(Q-1-i)*al[i];
        if(delta < Q/2 - 1) return;
        i64 cap[16];
        for(int rho=0; rho<=M-2; rho++){
            if(stopflag) return;
            int rstar=M-1-rho;
            if(al[1] > rstar) continue;
            // compute block total fast if skipping/stopping
            long long bc;
            if(shardmode || emitting){
                bc=block_count(rho,L,H,top,cap);
                // advance/skip logic handled inside block for shardmode/emitting
            } else {
                bc=block_count(rho,L,H,top,cap);
                rowcount += bc;
                continue;
            }
            if(shardmode){
                // if entire block fits before completion? in prefix mode we need rows; just expand when stopflag not set
                if(bc==0) continue;
                rec_p_emit(2,rho,L,H,delta,top,cap,0);
                continue;
            }
            if(emitting){
                if(rowcount + bc <= start){ rowcount += bc; continue; }
                if(rowcount >= end){ stopflag=true; return; }
                rec_p_emit(2,rho,L,H,delta,top,cap,0);
                continue;
            }
        }
    }

    void rec_alpha(int j,int rem,int Delta){
        if(stopflag) return;
        if(j==Q-1){
            al[j]=rem;
            process_alpha(Delta);
            return;
        }
        int w=Q-j;
        for(int v=0; v*w<=rem; v++){
            al[j]=v;
            rec_alpha(j+1, rem-v*w, Delta);
            if(stopflag) return;
        }
    }

    void run_count(){
        int maxDelta=(Q*M-1)/5 - Q;
        if(maxDelta<0) return;
        for(int Delta=0; Delta<=maxDelta; Delta++){
            rec_alpha(1, Delta, Delta);
        }
    }
    void run_count_delta(){
        int maxDelta=(Q*M-1)/5 - Q;
        if(maxDelta<0) return;
        for(int Delta=0; Delta<=maxDelta; Delta++){
            long long before=rowcount;
            rec_alpha(1, Delta, Delta);
            printf("delta=%d rows=%lld\n", Delta, rowcount-before);
        }
    }
    void run_emit_stdout(){
        emitting=true; out=stdout; start=0; end=LLONG_MAX;
        setvbuf(stdout,nullptr,_IOFBF,1<<20);
        int maxDelta=(Q*M-1)/5 - Q;
        if(maxDelta<0) return;
        for(int Delta=0; Delta<=maxDelta; Delta++){
            rec_alpha(1, Delta, Delta);
            if(stopflag) break;
        }
    }
    void run_slice(long long st,long long cnt,const char* path){
        emitting=true; out=fopen(path,"wb");
        if(!out){perror(path); exit(4);} 
        start=st; end=st+cnt; rowcount=0;
        setvbuf(out,nullptr,_IOFBF,1<<20);
        int maxDelta=(Q*M-1)/5 - Q;
        if(maxDelta<0) return;
        for(int Delta=0; Delta<=maxDelta; Delta++){
            rec_alpha(1, Delta, Delta);
            if(stopflag) break;
        }
        fclose(out);
    }
    void run_prefix(const string& dir, int K){
        shardmode=true; sharddir=dir; nshards=K; shard_idx=0; rowcount=0;
        int maxDelta=(Q*M-1)/5 - Q;
        if(maxDelta<0) return;
        for(int Delta=0; Delta<=maxDelta; Delta++){
            rec_alpha(1, Delta, Delta);
            if(stopflag) break;
        }
        if(shardfp){ fclose(shardfp); shardfp=nullptr; }
    }
};

int main(int argc,char**argv){
    if(argc<5){ cerr<<"usage: gen_rows_fast q m minL mode [...]\n"; return 2; }
    Q=atoi(argv[1]); M=atoi(argv[2]); MINL=atoi(argv[3]);
    string mode=argv[4];
    for(int n=0;n<80;n++){ combv[n][0]=1; for(int k=1;k<16;k++){ combv[n][k]=0; if(k<=n) combv[n][k]=(__int128)n*combv[n-1][k-1]/k; } }
    for(int n=0;n<40;n++){ phiSafeS[n]=safeBoundRaw(Q,n); phiSafeT[n]=safeBoundRaw(Q-1,n); }
    FastGen g;
    if(mode=="count"){
        g.run_count();
        cout<<"q="<<Q<<" m="<<M<<" minL="<<MINL<<" rows="<<g.rowcount<<"\n";
    } else if(mode=="count_delta"){
        g.run_count_delta();
        cout<<"q="<<Q<<" m="<<M<<" minL="<<MINL<<" rows="<<g.rowcount<<"\n";
    } else if(mode=="stdout"){
        g.run_emit_stdout();
    } else if(mode=="prefix"){
        if(argc<7){ cerr<<"prefix OUTDIR NSHARDS\n"; return 2; }
        g.run_prefix(argv[5], atoi(argv[6]));
        // report number of rows written
        cerr<<"prefix rows="<<g.rowcount<<"\n";
    } else if(mode=="slice"){
        if(argc<8){ cerr<<"slice START COUNT OUTFILE\n"; return 2; }
        g.run_slice(atoll(argv[5]), atoll(argv[6]), argv[7]);
        cerr<<"slice rows="<<g.rowcount<<"\n";
    } else { cerr<<"bad mode\n"; return 2; }
    return 0;
}

// Staged exact branch-and-bound for Kunz deficit partitions, q>=4, m<=64.
// H = positions with deficit >=2, O = positions with deficit 1.
// Fact (proved): (1,1) source pairs never have a valid decomposition or
// nontrivial Kunz inequality for q>=4; all Kunz constraints involving a
// zero-deficit source are automatic.  Hence only H-H and H-O pairs matter.
//
// Usage: bnb_stage q Delta L m a1 a2 ... a_{q-1} [rho_lo rho_hi] [verbose]
// Exact integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using u64 = uint64_t;
static inline int popc(u64 x){ return __builtin_popcountll(x); }
static inline u64 bit(int r){ return 1ULL<<r; }

static int Q, Delta, LL, M;
static int lamCnt[16];
static int Htot, a1;
static int B[64], d[64];
static int rhoCur, rstarCur, Tcur;
static i64 minW, nodes, leaves, totalLeaves;
static int maxD;
static bool foundNeg, verbose;
static long long bound_skips=0;
static bool use_rb=true;
static u64 Hmask;
static int Hlist[64], hH, hHtot;
static int Hval[16][16]; // unused

// H recursion state
static int Hpos[16], Hdep[16], Hn;
static u64 HmaskCur;
static u64 sumMaskCur;
static u64 C3maskCur;
static int reqM[64], reqMax[64];

static inline int bval(int r){ return r <= rstarCur ? Q : Q-1; }

// Compute exact D from full d[1..m-1] for validation
static int exactD_from_d(){
    int k[64];
    for(int r=1;r<M;r++) k[r]=B[r]-d[r];
    // include r=0? target nonzero; sources positive-deficit only? For safety include all
    // sources positive deficit only per proof; but brute check uses all residues
    u64 targets=0;
    for(int i=1;i<M;i++) if(d[i]>0){
        for(int j=i;j<M;j++) if(d[j]>0){
            int s=i+j; int r=s%M; if(r==0) continue;
            int eps=(s>=M);
            if(k[i]+k[j]+eps==k[r]) targets |= bit(r);
        }
    }
    return popc(targets);
}

static void processH();

// choose positions for H values in descending v from Q-1..2
static void choosePos(int v, int left, int startPos);

static void nextValue(int v){
    if(foundNeg) return;
    if(v<=1){ processH(); return; }
    if(lamCnt[v]==0){ nextValue(v-1); return; }
    choosePos(v, lamCnt[v], 1);
}

static void choosePos(int v, int left, int startPos){
    if(foundNeg) return;
    nodes++;
    if(left==0){
        nextValue(v-1);
        return;
    }
    int cand[64], nc=0;
    for(int r=startPos; r<M; r++){
        if(r==rstarCur) continue;
        if(d[r]!=0) continue;
        if(B[r]-1 < v) continue;
        cand[nc++]=r;
    }
    if(nc<left) return;
    for(int ii=0; ii+left<=nc; ii++){
        int x=cand[ii];
        u64 savedSumMask = sumMaskCur;
        u64 savedC3 = C3maskCur;
        d[x]=v; Hpos[Hn]=x; Hdep[Hn]=v; Hn++; HmaskCur |= bit(x);
        // update pair-sum mask for all pairs (x,y) with y assigned incl x
        for(int jj=0; jj<Hn; jj++){
            int y=Hpos[jj];
            int t=(x+y)%M;
            if(t!=0) sumMaskCur |= bit(t);
            if(Q==4 && lamCnt[3]==0 && v==2 && Hdep[jj]==2 && t!=0){
                int ss=x+y; int eps=(ss>=M);
                int C=B[x]+B[y]+eps-B[t];
                if(C==3) C3maskCur |= bit(t);
            }
        }
        bool ok=true;
        if(reqMax[x] > v) ok=false;
        int newReq[64]; // stack; only use entries touched in reqTouched
        int reqTouched[64]; int nrt=0;
        if(ok){
            for(int jj=0; jj<Hn && ok; jj++){
                int y=Hpos[jj]; int vy=Hdep[jj];
                int s=x+y; int t=s%M; if(t==0) continue;
                int eps=(s>=M);
                int C=B[x]+B[y]+eps-B[t];
                int treq=v+vy-C;
                if(treq>0){
                    if(t==rstarCur){ ok=false; break; }
                    if(d[t]!=0){
                        if(d[t]<treq){ ok=false; break; }
                    } else {
                        int mx=B[t]-1; if(mx>Q-1) mx=Q-1;
                        if(treq>mx){ ok=false; break; }
                        if(newReq[t]==0) reqTouched[nrt++]=t;
                        newReq[t] |= (1<<treq);
                    }
                }
            }
        }
        int savedMask[64], savedMax[64];
        if(ok){
            for(int z=0; z<nrt; z++){
                int t=reqTouched[z];
                savedMask[z]=reqM[t]; savedMax[z]=reqMax[t];
                reqM[t] |= newReq[t];
                int hi=31-__builtin_clz((unsigned)newReq[t]);
                if(hi>reqMax[t]) reqMax[t]=hi;
            }
            // feasibility of unassigned requirements
            int remH[16];
            int hHtot=Htot-a1;
            for(int u=2; u<=Q-1; u++) remH[u]=lamCnt[u];
            for(int i=0;i<Hn;i++) remH[Hdep[i]]--;
            int remHSlots=hHtot-Hn;
            int reqGe[16]; memset(reqGe,0,sizeof(reqGe));
            int req1=0;
            for(int t=1; t<M && ok; t++){
                if(d[t]!=0 || t==rstarCur) continue;
                int rm=reqMax[t]; if(rm<=0) continue;
                int mx=B[t]-1; if(mx>Q-1) mx=Q-1;
                if(mx<1){ ok=false; break; }
                if(rm<=1){
                    // can be H or O; need some future positive slot (H or O)
                    bool can = (a1>0) || (remHSlots>0);
                    if(!can) ok=false;
                    req1++;
                    // for thresholds >=2 not needed
                } else {
                    bool can=false;
                    for(int u=rm; u<=mx; u++) if(remH[u]>0){ can=true; break; }
                    if(!can){ ok=false; break; }
                    if(mx>=Q-1){} // all
                    for(int u=2; u<=rm; u++) reqGe[u]++; // require value >=u for all u<=rm? actually reqmax>=u
                }
            }
            if(ok){
                // recompute reqGe properly: number req with reqMax>=u
                for(int u=2; u<=Q-1; u++){
                    int need=0;
                    for(int t=1;t<M;t++){
                        if(d[t]!=0 || t==rstarCur) continue;
                        if(reqMax[t]>=u) need++;
                    }
                    int avail=0;
                    for(int w=u; w<=Q-1; w++) avail += remH[w];
                    if(need>avail){ ok=false; break; }
                }
                // total requirements (including req1) <= remaining slots H+O
                int reqTot=0;
                for(int t=1;t<M;t++){
                    if(d[t]!=0 || t==rstarCur) continue;
                    if(reqMax[t]>0) reqTot++;
                }
                if(reqTot > remHSlots + a1) ok=false;
            }
            if(ok){
                int processed = Hn*(Hn+1)/2;
                int totalpairs = Htot*(Htot+1)/2;
                int future = totalpairs - processed;
                bool pass = (popc(sumMaskCur) + future >= Tcur);
                if(pass && Q==4 && lamCnt[3]==0){
                    int HtotH = Htot - a1;
                    int rem = HtotH - Hn;
                    int zAs=0; for(int i=0;i<Hn;i++) if(Hpos[i]>rstarCur) zAs++;
                    int futureC3 = rem*zAs + rem*(rem+1)/2;
                    int c3 = popc(C3maskCur & ~HmaskCur);
                    int n0 = M-1-Htot;
                    int ub = n0 + min(a1, c3 + futureC3);
                    if(ub < Tcur) pass=false;
                }
                if(pass)
                    choosePos(v, left-1, x+1);
            }
            for(int z=nrt-1; z>=0; z--){
                int t=reqTouched[z]; reqM[t]=savedMask[z]; reqMax[t]=savedMax[z];
            }
        }
        Hn--; HmaskCur &= ~bit(x); d[x]=0; sumMaskCur = savedSumMask; C3maskCur = savedC3;
        if(foundNeg) return;
    }
}

// Process complete H assignment: compute masks, forced O, then select remaining O positions.
struct CandInfo { int x; u64 zm, om, rm, cm; bool bad; };

static void processH(){
    nodes++;
    u64 Hm=HmaskCur;
    // H-H pairs
    u64 constMask=0, Z0=0, O1=0;
    bool reqO[64]; memset(reqO,0,sizeof(reqO));
    for(int ai=0; ai<Hn; ai++){
        for(int bi=ai; bi<Hn; bi++){
            int i=Hpos[ai], j=Hpos[bi];
            int di=Hdep[ai], dj=Hdep[bi];
            int s=i+j; int r=s%M; if(r==0) continue;
            int eps=(s>=M);
            int C=B[i]+B[j]+eps-B[r];
            int t=di+dj-C;
            if(t>0){
                if(r==rstarCur) return;
                if((Hm>>r)&1){
                    int dr=B[r]-d[r]; // not needed; d[r] is deficit
                    if(d[r]<t) return;
                } else {
                    if(t>1) return; // target not H can only deficit 0/1; Kunz needs >=t>1 impossible
                    reqO[r]=true;
                }
            }
            if(t<0 || t>Q-1) continue;
            if((Hm>>r)&1){
                if(d[r]==t) constMask |= bit(r);
            } else {
                if(t==0) Z0 |= bit(r);
                else if(t==1) O1 |= bit(r);
            }
        }
    }
    // forced O positions
    u64 forcedMask=0; int fc=0;
    for(int r=1;r<M;r++) if(reqO[r]){
        if((Hm>>r)&1) continue; // should not happen (r not H in branch)
        if(r==rstarCur) return;
        if(B[r]-1 < 1) return;
        forcedMask |= bit(r); fc++;
    }
    int extra = a1 - fc;
    if(extra<0) return;
    if(a1==0){
        // no O positions: every non-H target with t>0 already failed via reqO/fc
        // (fc must be 0 since extra=0)
        u64 targets = (constMask | Z0) & ~1ULL;
        leaves++;
        int D=popc(targets);
        i64 W=(i64)M*Delta + rhoCur - (i64)D*LL;
        if(D>maxD) maxD=D;
        if(W<minW) minW=W;
        if(W<0){
            foundNeg=true;
            cout<<"COUNTEREXAMPLE q="<<Q<<" L="<<LL<<" m="<<M<<" rho="<<rhoCur<<" D="<<D<<" W="<<W<<" H=";
            for(int i=0;i<Hn;i++) cout<<Hpos[i]<<":"<<Hdep[i]<<",";
            cout<<"\n";
        }
        return;
    }
    // gather candidates and masks
    CandInfo cands[64];
    int nc=0;
    for(int x=1;x<M;x++){
        if(x==rstarCur) continue;
        if((Hm>>x)&1) continue;
        if((forcedMask>>x)&1) continue;
        // compute masks for x (O deficit 1) paired with H
        u64 zm=0,om=0,rm=0,cm=0; bool bad=false;
        for(int ai=0; ai<Hn && !bad; ai++){
            int i=Hpos[ai]; int di=Hdep[ai];
            int s=i+x; int r=s%M; if(r==0) continue;
            int eps=(s>=M);
            int C=B[i]+B[x]+eps-B[r];
            int t=di+1-C;
            if(t>0){
                if(r==rstarCur){ bad=true; break; }
                if((Hm>>r)&1){
                    if(d[r]<t){ bad=true; break; }
                    if(d[r]==t) cm |= bit(r);
                } else {
                    if(t>1){ bad=true; break; }
                    rm |= bit(r); // t==1 requires target O
                }
            }
            if(t<0 || t>Q-1) continue;
            if((Hm>>r)&1){
                if(d[r]==t) cm |= bit(r);
            } else {
                if(t==0) zm |= bit(r);
                else if(t==1) om |= bit(r);
            }
        }
        if(bad) continue;
        cands[nc++]={x,zm,om,rm,cm};
    }
    // forced O masks
    u64 baseZ=0, baseO=0, baseC=0, baseR=0;
    {
        int xiter[64], nf=0;
        for(int r=1;r<M;r++) if((forcedMask>>r)&1) xiter[nf++]=r;
        for(int ii=0; ii<nf; ii++){
            int x=xiter[ii];
            u64 zm=0,om=0,rm=0,cm=0; bool bad=false;
            for(int ai=0; ai<Hn && !bad; ai++){
                int i=Hpos[ai]; int di=Hdep[ai];
                int s=i+x; int r=s%M; if(r==0) continue;
                int eps=(s>=M);
                int C=B[i]+B[x]+eps-B[r];
                int t=di+1-C;
                if(t>0){
                    if(r==rstarCur){ bad=true; break; }
                    if((Hm>>r)&1){
                        if(d[r]<t){ bad=true; break; }
                        if(d[r]==t) cm|=bit(r);
                    } else {
                        if(t>1){ bad=true; break; }
                        rm|=bit(r);
                    }
                }
                if(t<0 || t>Q-1) continue;
                if((Hm>>r)&1){ if(d[r]==t) cm|=bit(r); }
                else { if(t==0) zm|=bit(r); else if(t==1) om|=bit(r); }
            }
            if(bad) return;
            baseZ|=zm; baseO|=om; baseC|=cm; baseR|=rm;
        }
    }
    if(extra>nc) return;
    // Suffix union masks for upper bound
    u64 sufZ[65], sufO[65], sufC[65], sufR[65], sufPos[65];
    sufZ[nc]=sufO[nc]=sufC[nc]=sufR[nc]=sufPos[nc]=0;
    for(int i=nc-1;i>=0;i--){
        sufZ[i]=sufZ[i+1]|cands[i].zm;
        sufO[i]=sufO[i+1]|cands[i].om;
        sufC[i]=sufC[i+1]|cands[i].cm;
        sufR[i]=sufR[i+1]|cands[i].rm;
        sufPos[i]=sufPos[i+1]|bit(cands[i].x);
    }
    // required positions from O-H t=1: must be in forced or selected O; if already H? rm only set when r not H
    auto recO = [&](auto&& self, int start, int left, u64 Omask, u64 uZ, u64 uO, u64 uC, u64 uR)->void{
        nodes++;
        u64 req = baseR | uR;
        // required bits not in H (by construction); must be in Omask or future candidates
        if((req & ~(Omask | sufPos[start])) != 0) return;
        if(left==0){
            if((req & ~Omask)!=0) return;
            leaves++;
            u64 U = Hm | Omask;
            u64 Zall = Z0 | baseZ | uZ;
            u64 Oall = O1 | baseO | uO;
            u64 targets = constMask | baseC | uC | (Zall & ~U) | (Oall & Omask);
            targets &= ~1ULL;
            int D=popc(targets);
            i64 W=(i64)M*Delta + rhoCur - (i64)D*LL;
            if(D>maxD) maxD=D;
            if(W<minW) minW=W;
            if(W<0){
                foundNeg=true;
                cout<<"COUNTEREXAMPLE q="<<Q<<" L="<<LL<<" m="<<M<<" rho="<<rhoCur<<" D="<<D<<" W="<<W<<" H=";
                for(int i=0;i<Hn;i++) cout<<Hpos[i]<<":"<<Hdep[i]<<",";
                cout<<" O=";
                for(int r=1;r<M;r++) if((Omask>>r)&1) cout<<r<<",";
                cout<<"\n";
            }
            return;
        }
        if(nc-start<left) return;
        // optimistic target union (old)
        u64 possible = constMask | baseC | uC | sufC[start] | Z0 | baseZ | uZ | sufZ[start] | O1 | baseO | uO | sufO[start];
        possible &= ~1ULL;
        if(popc(possible) < Tcur) return;
        // stronger top-left coverage upper bound
        {
            u64 cur = constMask | baseC | uC | Z0 | baseZ | uZ | O1 | baseO | uO;
            cur &= ~1ULL;
            int curcnt = popc(cur);
            if(curcnt < Tcur) {
                int gains[64]; int ng=0;
                for(int idx=start; idx<nc; idx++) {
                    u64 cmask = cands[idx].zm | cands[idx].om | cands[idx].cm;
                    gains[ng++] = popc(cmask & ~cur);
                }
                if(ng < left) return;
                int add=0;
                if(left >= ng) { for(int i=0;i<ng;i++) add += gains[i]; }
                else {
                    nth_element(gains, gains+left, gains+ng, greater<int>());
                    for(int i=0;i<left;i++) add += gains[i];
                }
                if(curcnt + add < Tcur) return;
            }
        }
        for(int idx=start; idx+left<=nc; idx++){
            int x=cands[idx].x;
            d[x]=1;
            self(self, idx+1, left-1, Omask|bit(x), uZ|cands[idx].zm, uO|cands[idx].om,
                 uC|cands[idx].cm, uR|cands[idx].rm);
            d[x]=0;
            if(foundNeg) return;
        }
    };
    recO(recO,0,extra,forcedMask,baseZ,baseO,baseC,baseR);
}


// ---- Refined q=4 witness bound RB (analytic upper bound on D) ----
static int q4_fmax_offsets(int rho,int z2,int z1){
    if(z2<0||z1<0||z2+z1>rho) return -1;
    int h=z2+z1;
    if(h==0) return 0;
    int base=rho-h;
    int best=0;
    int lim=1<<h;
    for(int mask=0; mask<lim; mask++){
        if(__builtin_popcount((unsigned)mask)!=z2) continue;
        int cnt=0;
        for(int i=0;i<h;i++) if(mask>>i&1){
            int u=base+i;
            for(int j=0;j<h;j++) if(!(mask>>j&1)){
                int v=base+j;
                if(u+v>=rho-1) cnt++;
            }
        }
        if(cnt>best) best=cnt;
    }
    return best;
}
static int q4_gmax_offsets(int rho,int z){
    if(z<=0) return 0;
    int base=rho-z; int c=0;
    for(int a=0;a<z;a++) for(int b=a;b<z;b++)
        if(base+a+base+b>=rho-1) c++;
    return c;
}
static int q4_minC5_offsets(int rstar,int k){
    if(k<=1) return 0;
    int c=0;
    for(int a=1;a<=k;a++) for(int b=a;b<=k;b++)
        if(a+b>rstar) c++;
    return c;
}
static int q4_partition_bound(int a3,int a2,int a1,int m,int rho){
    int rstar=m-1-rho;
    long long P22=1LL*a2*(a2+1)/2;
    long long P33=1LL*a3*(a3+1)/2;
    int n0=m-1-(a3+a2+a1);
    long long A0=1LL*a3*a1+1LL*a3*a2;
    long long A1=1LL*a3*a2+P33;
    long long A2=P33;
    long long best=0;
    for(int z2=0; z2<=a2 && z2<=rho; z2++){
        int mc5=q4_minC5_offsets(rstar,a2-z2);
        int gz=q4_gmax_offsets(rho,z2);
        for(int z1=0; z1<=a1 && z2+z1<=rho; z1++){
            int f=q4_fmax_offsets(rho,z2,z1);
            if(f<0) continue;
            for(int c22=0;c22<=gz;c22++){
                long long P1=1LL*c22+A1;
                long long P0=P22-c22-mc5+f+A0;
                long long v=min<long long>(a1,P1)+min<long long>(a2,A2)+min<long long>(n0,P0);
                if(v>best) best=v;
            }
        }
    }
    long long cap=n0+a1+a2;
    if(best>cap) best=cap;
    if(best<0) best=0;
    return (int)best;
}

int main(int argc,char** argv){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    if(argc<6){ cerr<<"usage: bnb_stage q Delta L m a1 ... a_{q-1} [rho_lo rho_hi] [verbose]\n"; return 2; }
    Q=stoi(argv[1]); Delta=stoi(argv[2]); LL=stoi(argv[3]); M=stoi(argv[4]);
    if(Q<4||Q>10||M>64){ cerr<<"unsupported\n"; return 2; }
    memset(lamCnt,0,sizeof(lamCnt));
    Htot=0;
    for(int v=1;v<=Q-1;v++){ lamCnt[v]=stoi(argv[4+v]); Htot+=lamCnt[v]; }
    a1=lamCnt[1];
    int rho_lo=0, rho_hi=M-2;
    int idx=5+Q-1;
    if(argc>=idx+2){ rho_lo=stoi(argv[idx]); rho_hi=stoi(argv[idx+1]); idx+=2; }
    if(argc>idx) verbose=(stoi(argv[idx])!=0);
    if(Htot>M-2){ cout<<"EMPTY\n"; return 3; }
    minW=(1LL<<60); maxD=-1; nodes=leaves=0;
    for(rhoCur=rho_lo; rhoCur<=rho_hi && rhoCur<=M-2; rhoCur++){
        rstarCur=M-1-rhoCur;
        for(int r=1;r<M;r++){ B[r]=bval(r); d[r]=0; reqM[r]=0; reqMax[r]=0; }
        Tcur=(int)(((i64)M*Delta+rhoCur)/LL)+1;
        if(getenv("BNB_FULL")) Tcur=0;
        if(use_rb && Q==4 && !getenv("BNB_FULL")){
            int rb = q4_partition_bound(lamCnt[3],lamCnt[2],lamCnt[1],M,rhoCur);
            if(rb < Tcur){ bound_skips++; if(verbose) cerr<<"rho="<<rhoCur<<" skipped_by_RB bound="<<rb<<" T="<<Tcur<<"\n"; continue; }
            if(getenv("BNB_BOUND_ONLY")) continue;
        }
        Hn=0; hH=0; HmaskCur=0; sumMaskCur=0; C3maskCur=0;
        // start with highest value >=2
        int nv=Q-1; while(nv>=2 && lamCnt[nv]==0) nv--;
        if(nv>=2) choosePos(nv, lamCnt[nv], 1); else processH();
        if(foundNeg) break;
        if(verbose) cerr<<"rho="<<rhoCur<<" nodes="<<nodes<<" leaves="<<leaves<<" minW="<<minW<<" maxD="<<maxD<<"\n";
    }
    cout<<"RESULT q="<<Q<<" Delta="<<Delta<<" L="<<LL<<" m="<<M<<" lam=";
    for(int v=Q-1;v>=1;v--) for(int c=0;c<lamCnt[v];c++) cout<<v<<",";
    cout<<" rho_range="<<rho_lo<<"-"<<min(rho_hi,M-2)<<" minW="<<minW<<" maxD="<<maxD
        <<" neg="<<(foundNeg?1:0)<<" nodes="<<nodes<<" leaves="<<leaves<<" rb_skips="<<bound_skips<<"\n";
    return foundNeg?1:0;
}

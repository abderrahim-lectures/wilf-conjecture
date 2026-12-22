// Exact q=4 deficit-placement branch-and-bound (variant of gen_bnb.cpp with
// class-capped pruning and suffix-OR masks).  Algorithm is the same
// exhaustive enumeration: H = positions of d>=2 deficits are enumerated
// explicitly; the d=1 positions are chosen by recursion over `avail`.
// Only branches that provably cannot reach D>=minS (i.e. cannot give W<0)
// are pruned; prune rule:
//   targets <= min(a2, #H-targets reachable) + min(a1, #O-targets reachable)
//            + min(n0, #zero-targets reachable),
//   required-O residues not yet chosen must fit in the remaining `left`.
#include <bits/stdc++.h>
using namespace std;
using i64=long long;
using u64=uint64_t;
int M,Q,Delta,LL;
int b[64],d[64];
int a3,a2,a1,hH,hTot;
int Hlist[16];
u64 Hmask;
i64 nodes=0,leaves=0,neg=0,minW=LLONG_MAX;
int rhoCur,rstarCur,minS;
string best;
inline int popc(u64 x){return __builtin_popcountll(x);}
u64 bit(int r){return 1ULL<<r;}

void processH(){
    u64 constMask=0,Z0=0,O1=0,Hm=Hmask;
    bool reqO[64]={};
    for(int ai=0;ai<hH;ai++) for(int bi=ai;bi<hH;bi++){
        int i=Hlist[ai],j=Hlist[bi];
        int s=i+j,r=s%M,eps=(s>=M); if(!r) continue;
        int C=b[i]+b[j]+eps-b[r];
        int t=d[i]+d[j]-C;
        if(t>0){
            if(r==rstarCur) return;
            if((Hm>>r&1)){ if(d[r]<t) return; }
            else { if(t>1) return; if(r!=rstarCur) reqO[r]=true; }
        }
        if(t<0 || t>3) continue;
        if((Hm>>r&1)){
            if(d[r]==t) constMask|=bit(r);
        } else {
            if(t==0) Z0|=bit(r);
            else if(t==1) O1|=bit(r);
        }
    }
    u64 forced=0; int fc=0;
    for(int r=1;r<M;r++) if(reqO[r]){
        if((Hm>>r&1)) continue;
        if(r==rstarCur) return;
        if(!(forced>>r&1)){forced|=bit(r);fc++;}
    }
    int extra=a1-fc; if(extra<0) return;
    u64 zx[64]={}, ox[64]={}, rx[64]={}, cx[64]={};
    vector<int> cand;
    for(int x=1;x<M;x++) if(x!=rstarCur && !(Hm>>x&1)) cand.push_back(x);
    for(int x:cand){
        u64 zm=0,om=0,rm=0,cm=0; bool bad=false;
        for(int ai=0;ai<hH;ai++){
            int i=Hlist[ai]; int s=i+x,r=s%M,eps=(s>=M); if(!r) continue;
            int C=b[i]+b[x]+eps-b[r];
            int t=d[i]+1-C;
            if(t>0){
                if(r==rstarCur){bad=true;break;}
                if((Hm>>r&1)){ if(d[r]<t){bad=true;break;} }
                else { if(t>1){bad=true;break;} rm|=bit(r); }
            }
            if(t<0 || t>3) continue;
            if((Hm>>r&1)){
                if(d[r]==t) cm|=bit(r);
            } else {
                if(t==0) zm|=bit(r);
                else if(t==1) om|=bit(r);
            }
        }
        if(bad){ zx[x]=ox[x]=rx[x]=cx[x]=~0ULL; }
        else { zx[x]=zm; ox[x]=om; rx[x]=rm; cx[x]=cm; }
    }
    vector<int> usable;
    for(int x:cand) if(zx[x]!=~0ULL) usable.push_back(x);
    u64 baseO=forced, baseZ=Z0, baseOO=O1, baseC=0;
    for(int r=1;r<M;r++) if(forced>>r&1){
        if(zx[r]==~0ULL) return;
        baseZ|=zx[r]; baseOO|=ox[r]; baseC|=cx[r];
    }
    vector<int> avail; vector<u64> zM,oM,rM,cM; vector<u64> availbit;
    for(int x:usable) if(!(forced>>x&1)){ avail.push_back(x); zM.push_back(zx[x]); oM.push_back(ox[x]); rM.push_back(rx[x]); cM.push_back(cx[x]); }
    int nc=avail.size();
    if(extra>nc) return;
    // suffix ORs
    vector<u64> sufZ(nc+1,0),sufO(nc+1,0),sufR(nc+1,0),sufC(nc+1,0),sufB(nc+1,0);
    for(int i=nc-1;i>=0;i--){ sufZ[i]=sufZ[i+1]|zM[i]; sufO[i]=sufO[i+1]|oM[i]; sufR[i]=sufR[i+1]|rM[i]; sufC[i]=sufC[i+1]|cM[i]; sufB[i]=sufB[i+1]|bit(avail[i]); }
    const int n0tot = M-1-hTot;
    function<void(int,int,u64,u64,u64,u64,u64)> rec=[&](int start,int left,u64 Omask,u64 unionZ,u64 unionO,u64 allReq,u64 unionC){
        nodes++;
        if(left==0){
            leaves++;
            if((allReq & ~(Hm|Omask)) !=0) return;
            u64 U=Hm|Omask;
            u64 Zall=(Z0|unionZ);
            u64 Oall=(O1|unionO);
            u64 targets= constMask | unionC | (Zall & ~U) | (Oall & Omask);
            { u64 Hcls=(constMask|unionC)&Hm; for(int rr=1;rr<M;rr++) if((Hcls>>rr&1) && d[rr]!=2){ cerr<<"BADHCLS r="<<rr<<" d="<<d[rr]<<"\n"; exit(7);} if(popc(Hcls)>a2){cerr<<"BADCOUNT\n";exit(8);} }
            int s=popc(targets & ~1ULL);
            i64 W=(i64)(M-s)*LL-((i64)Q*M-rhoCur);
            if(W<minW){minW=W;ostringstream os;os<<"minW="<<W<<" rho="<<rhoCur<<" s="<<s<<" d=[";for(int r=1;r<M;r++)os<<d[r]<<(r+1<M?",":"");os<<"]";best=os.str();}
            if(W<0){neg++;cout<<"NEG W="<<W<<" rho="<<rhoCur<<" s="<<s<<" d=[";for(int r=1;r<M;r++)cout<<d[r]<<(r+1<M?",":"");cout<<"]\n";}
            return;
        }
        if(nc-start<left)return;
        // prune 1: required-O residues must all be selectable from avail[start:]
        u64 reqmiss = allReq & ~(Hm|Omask);
        if(reqmiss){
            if((reqmiss & ~sufB[start])!=0) return;
            if(popc(reqmiss & sufB[start])>left) return;
        }
        // prune 2: class-capped target count
        u64 Hall = (constMask|unionC|sufC[start]);
        u64 Oall = ((O1|unionO)|sufO[start]) & ~1ULL;
        u64 Zall = ((Z0|unionZ)|sufZ[start]) & ~1ULL;
        int bound = min(a2,popc(Hall)) + min(a1,popc(Oall)) + min(n0tot,popc(Zall));
        if(bound < minS) return;
        for(int idx=start;idx+left<=nc;idx++){
            int x=avail[idx];
            d[x]=1;
            rec(idx+1,left-1,Omask|bit(x),unionZ|zM[idx],unionO|oM[idx],allReq|rM[idx],unionC|cM[idx]);
            d[x]=0;
        }
    };
    for(int r=1;r<M;r++) if(forced>>r&1)d[r]=1;
    u64 initR=0; for(int r=1;r<M;r++) if(forced>>r&1) initR|=rx[r];
    rec(0,extra,forced,baseZ,baseOO,initR,baseC);
    for(int r=1;r<M;r++) if(forced>>r&1)d[r]=0;
}

int main(int argc,char**argv){
    if(argc<8){cerr<<"usage: gen_bnb2 Q D LL M a3 a2 a1 [verbose]\n";return 2;}
    Q=stoi(argv[1]);Delta=stoi(argv[2]);LL=stoi(argv[3]);M=stoi(argv[4]);
    a3=stoi(argv[5]);a2=stoi(argv[6]);a1=stoi(argv[7]);hTot=a3+a2+a1;
    for(rhoCur=0;rhoCur<=M-2;rhoCur++){
        rstarCur=M-1-rhoCur;
        for(int r=1;r<M;r++) b[r]=(r<=rstarCur?Q:Q-1);
        minS=(int)(((i64)Delta*M+rhoCur)/LL)+1;
        vector<int> c3; for(int r=1;r<M;r++) if(r!=rstarCur && b[r]>=4) c3.push_back(r);
        if(a3>(int)c3.size()) continue;
        vector<int> H3,H2;
        function<void(int,int)> rec3=[&](int st,int left){
            if(left==0){
                for(int r=1;r<M;r++)d[r]=0;
                Hmask=0;hH=0;
                for(int x:H3){d[x]=3;Hlist[hH++]=x;Hmask|=bit(x);}
                vector<int> c2; for(int r=1;r<M;r++) if(r!=rstarCur && !(Hmask>>r&1))c2.push_back(r);
                if(a2>(int)c2.size())return;
                function<void(int,int)> rec2=[&](int st2,int left2){
                    if(left2==0){
                        Hmask=0;hH=0;
                        for(int x:H3){d[x]=3;Hlist[hH++]=x;Hmask|=bit(x);}
                        for(int x:H2){d[x]=2;Hlist[hH++]=x;Hmask|=bit(x);}
                        processH();
                        for(int x:H2)d[x]=0;
                        return;
                    }
                    for(int idx=st2;idx+left2<=(int)c2.size();idx++){
                        H2.push_back(c2[idx]);rec2(idx+1,left2-1);H2.pop_back();
                    }
                };
                rec2(0,a2);
                for(int x:H3)d[x]=0;
                return;
            }
            for(int idx=st;idx+left<=(int)c3.size();idx++){
                H3.push_back(c3[idx]);rec3(idx+1,left-1);H3.pop_back();
            }
        };
        rec3(0,a3);
    }
    cout<<"Q="<<Q<<" D="<<Delta<<" LL="<<LL<<" M="<<M<<" a3="<<a3<<" a2="<<a2<<" a1="<<a1<<" nodes="<<nodes<<" leaves="<<leaves<<" neg="<<neg<<" minW="<<minW<<"\n";
    return neg?1:0;
}

#include <bits/stdc++.h>
using namespace std;
using i64=long long;
using u64=uint64_t;
int M,Q,Delta,LL;
int b[64],d[64];
int a3,a2,a1,hH,hTot;
int Hlist[16], T3list[8];
u64 Hmask;
i64 nodes=0,leaves=0,neg=0,minW=LLONG_MAX;
int rhoCur,rstarCur,minS;
string best;
inline int popc(u64 x){return __builtin_popcountll(x);}
u64 bit(int r){return 1ULL<<r;}

void processH(){
    // Hlist/hH and d set for H; build masks and forced O
    u64 constMask=0,Z0=0,O1=0,Hm=Hmask;
    bool reqO[64]={};
    // H-H pairs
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
    // precompute per candidate x
    u64 zx[64]={}, ox[64]={}, rx[64]={}, cx[64]={};
    vector<int> cand;
    for(int x=1;x<M;x++) if(x!=rstarCur && !(Hm>>x&1)) cand.push_back(x);
    for(int x:cand){
        u64 zm=0,om=0,rm=0,cm=0; bool bad=false;
        for(int ai=0;ai<hH;ai++){
            int i=Hlist[ai]; int s=i+x,r=s%M,eps=(s>=M); if(!r) continue;
            int C=b[i]+b[x]+eps-b[r];
            int t=d[i]+1-C; // sum deficits, also Kunz lower bound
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
    // filter usable candidates
    vector<int> usable;
    for(int x:cand) if(zx[x]!=~0ULL) usable.push_back(x);
    // forced must be among usable and its closure req satisfied? forced is selected O; include its masks
    u64 baseO=forced, baseZ=Z0, baseOO=O1, baseC=0;
    for(int r=1;r<M;r++) if(forced>>r&1){
        if(zx[r]==~0ULL) return;
        baseZ|=zx[r]; baseOO|=ox[r]; baseC|=cx[r];
    }
    // remove forced from usable, exclude H,rstar
    vector<int> avail;
    for(int x:usable) if(!(forced>>x&1)) avail.push_back(x);
    int nc=avail.size();
    if(extra>nc) return;
    // precompute masks
    vector<u64> zM(nc),oM(nc),rM(nc),cM(nc);
    for(int i=0;i<nc;i++){int x=avail[i];zM[i]=zx[x];oM[i]=ox[x];rM[i]=rx[x];cM[i]=cx[x];}
    // candidate selection recursion
    function<void(int,int,u64,u64,u64,u64,u64)> rec=[&](int start,int left,u64 Omask,u64 unionZ,u64 unionO,u64 allReq,u64 unionC){
        nodes++;
        if(left==0){
            leaves++;
            // closure: allReq subset H|O
            if((allReq & ~(Hm|Omask)) !=0) return;
            u64 U=Hm|Omask;
            u64 Zall=(Z0|unionZ);
            u64 Oall=(O1|unionO);
            u64 targets= constMask | unionC | (Zall & ~U) | (Oall & Omask);
            int s=popc(targets & ~1ULL); // exclude residue0 just in case
            i64 W=(i64)(M-s)*LL-((i64)Q*M-rhoCur);
            if(W<minW){minW=W;ostringstream os;os<<"minW="<<W<<" rho="<<rhoCur<<" s="<<s<<" d=[";for(int r=1;r<M;r++)os<<d[r]<<(r+1<M?",":"");os<<"]";best=os.str();}
            if(W<0){neg++;cout<<"NEG W="<<W<<" rho="<<rhoCur<<" s="<<s<<" d=[";for(int r=1;r<M;r++)cout<<d[r]<<(r+1<M?",":"");cout<<"]\n";}
            return;
        }
        if(nc-start<left)return;
        // optimistic upper bound on targets: union all remaining masks & possible O targets
        u64 allZ=baseZ|unionZ, allO=baseOO|unionO, allR=allReq, allC=baseC|unionC;
        for(int i=start;i<nc;i++){allZ|=zM[i];allO|=oM[i];allR|=rM[i];allC|=cM[i];}
        u64 possible = (constMask | allC | allZ | allO) & ~1ULL;
        if(popc(possible)<minS) return;
        for(int idx=start;idx+left<=nc;idx++){
            int x=avail[idx];
            d[x]=1;
            rec(idx+1,left-1,Omask|bit(x),unionZ|zM[idx],unionO|oM[idx],allReq|rM[idx],unionC|cM[idx]);
            d[x]=0;
        }
    };
    // set forced d=1
    for(int r=1;r<M;r++) if(forced>>r&1)d[r]=1;
    // initial allReq from forced
    u64 initR=0; for(int r=1;r<M;r++) if(forced>>r&1) initR|=rx[r];
    rec(0,extra,forced,baseZ,baseOO,initR,baseC);
    for(int r=1;r<M;r++) if(forced>>r&1)d[r]=0;
}

int main(int argc,char**argv){
    if(argc<8){cerr<<"usage: gen_bnb Q D LL M a3 a2 a1 [verbose]\n";return 2;}
    Q=stoi(argv[1]);Delta=stoi(argv[2]);LL=stoi(argv[3]);M=stoi(argv[4]);
    a3=stoi(argv[5]);a2=stoi(argv[6]);a1=stoi(argv[7]);hTot=a3+a2+a1;
    bool verbose=argc>8&&stoi(argv[8]);
    for(rhoCur=0;rhoCur<=M-2;rhoCur++){
        rstarCur=M-1-rhoCur;
        for(int r=1;r<M;r++) b[r]=(r<=rstarCur?Q:Q-1);
        minS=(int)(((i64)Delta*M+rhoCur)/LL)+1;
        // H3 candidates: need d=3 allowed => b-1>=3 => b>=4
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
        if(verbose)cerr<<"rho="<<rhoCur<<" nodes="<<nodes<<" leaves="<<leaves<<" neg="<<neg<<" minW="<<minW<<"\n";
    }
    cout<<"Q="<<Q<<" D="<<Delta<<" LL="<<LL<<" M="<<M<<" a3="<<a3<<" a2="<<a2<<" a1="<<a1<<" nodes="<<nodes<<" leaves="<<leaves<<" neg="<<neg<<" minW="<<minW<<"\n";
    if(verbose)cout<<best<<"\n";
    return neg?1:0;
}

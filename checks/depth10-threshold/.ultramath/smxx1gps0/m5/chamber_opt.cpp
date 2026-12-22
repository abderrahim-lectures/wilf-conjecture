#include <bits/stdc++.h>
using namespace std;
struct Type { vector<int> cnt; int r; };
int q,b,n,D;
vector<Type> types;
long long C0;
int flr(long long num, int den){ if(num>=0) return num/den; return - (int)((-num + den -1)/den); }
long long eval(const vector<int>& a, const vector<int>& d){
    // a[0]=alpha*D, d[i]=beta_i*D
    long long obj=C0;
    int alpha=a[0];
    for(auto &t: types){
        long long num = -(long long)(t.r-1)*alpha;
        for(int i=0;i<b;i++) if(t.cnt[i]) num += (long long)t.cnt[i]*(2LL*D + d[i]);
        int j=flr(num,D);
        if(j<=q) obj += (long long)(n*(q-j)-q);
    }
    return obj;
}
void gen_types(int i,int rem,vector<int>& cur,int total){
    if(i==b-1){ cur[i]=rem; if(total>=2 && total<=q) types.push_back({cur,total}); return;}
    for(int v=0;v<=rem;v++){ cur[i]=v; gen_types(i+1,rem-v,cur,total); }
}
void gen_all(int i,int bound,vector<int>& cur){
    // generate compositions with total r in [2,q] by choosing each count
    if(i==b-1){
        for(int v=0;v<=q;v++){
            int tot=0; for(int k=0;k<b-1;k++) tot+=cur[k]; tot+=v;
            if(tot>=2 && tot<=q){ cur[b-1]=v; types.push_back({cur,tot}); }
        }
        return;
    }
    for(int v=0;v<=q;v++){ cur[i]=v; gen_all(i+1,bound,cur); }
}
int main(int argc,char**argv){
    // args: q b D restarts iters seed
    q=atoi(argv[1]); b=atoi(argv[2]); D=atoi(argv[3]); int restarts=atoi(argv[4]); long long iters=atoll(argv[5]); unsigned seed=atoi(argv[6]);
    n=b+1;
    vector<int> cur(b,0);
    gen_all(0,q,cur);
    int Lp=b;
    C0=(long long)n*(n-1)*(q-1) - (long long)n*Lp;
    mt19937_64 rng(seed);
    long long globalBest=LLONG_MAX; vector<int> bestA, bestD;
    // include family A start: a=D-2, d small distinct 1..b
    auto tryStart=[&](vector<int> a, vector<int> d){
        // local search coordinate descent with decreasing step
        long long curVal=eval(a,d);
        for(int step=D/4; step>=1; step/=2){
            bool improved=true; int guard=0;
            while(improved && guard++<200){
                improved=false;
                // try +/- step on each coord
                for(int which=0; which<=b; which++){
                    for(int sgn=-1; sgn<=1; sgn+=2){
                        vector<int> aa=a, dd=d;
                        if(which==0){ aa[0]+=sgn*step; if(aa[0]<0||aa[0]>=D) continue; }
                        else { dd[which-1]+=sgn*step; if(dd[which-1]<0||dd[which-1]>=D) continue; }
                        long long v=eval(aa,dd);
                        if(v<curVal){ curVal=v; a=aa; d=dd; improved=true; }
                    }
                }
            }
        }
        if(curVal<globalBest){ globalBest=curVal; bestA=a; bestD=d; }
    };
    // deterministic starts
    { vector<int> a={D-2}; vector<int> d(b); for(int i=0;i<b;i++) d[i]=1+ (i*2)% (D/10+1); tryStart(a,d); }
    for(int rs=0; rs<restarts; rs++){
        vector<int> a(1), d(b);
        // biased half: a near 0 or near D; d random / small / large
        int mode=rng()%4;
        if(mode==0) a[0]=rng()%D;
        else if(mode==1) a[0]=rng()%max(1,D/10);
        else if(mode==2) a[0]=D-1-(rng()%max(1,D/10));
        else a[0]=rng()%D;
        for(int i=0;i<b;i++){
            int m2=rng()%3;
            if(m2==0) d[i]=rng()%D;
            else if(m2==1) d[i]=rng()%max(1,D/8);
            else d[i]=D-1-(rng()%max(1,D/8));
        }
        tryStart(a,d);
        if(rs%200==0){ /*cerr<<rs<<" best "<<globalBest<<"\n";*/ }
    }
    cout<<"q "<<q<<" b "<<b<<" n "<<n<<" D "<<D<<" best "<<globalBest<<"\n";
    cout<<"a "<<bestA[0]<<" d"; for(int x:bestD) cout<<" "<<x; cout<<"\n";
    return 0;
}

// Exact explorer for special (m | c) numerical semigroups in Kunz coordinates.
// Own enumerator for direction d8 (m2): records W-margin e*tau-q*D and star margin e*vm-2*D.
#include <bits/stdc++.h>
using namespace std;
int m,q;
vector<int> k;
long long total=0, badW=0, badStar=0, eqW=0, eqStar=0;
long long minW=LLONG_MAX, minStar=LLONG_MAX;
vector<int> bestWk, bestStark; int bestW_e=0,bestW_D=0,bestW_tau=0,bestStar_vm=0,bestStar_e=0,bestStar_D=0;
map<pair<int,int>, tuple<long long,long long,long long,long long,long long,vector<int>>> byED; // count,minW,minStar,minTau,maxTau,sample k for minTau
vector<int> bestKprofile; // for fixed (q,e,D) max K = min tau

int maxw_matching(const vector<vector<pair<int,int>>>& adj,int V){
    int full=(1<<V)-1;
    vector<int> memo(1<<V,-1);
    function<int(int)> dp=[&](int mask)->int{
        if(mask==0) return 0;
        int &res=memo[mask]; if(res!=-1) return res;
        int i=__builtin_ctz(mask);
        int best=dp(mask & ~(1<<i));
        for(auto [j,w]: adj[i]) if(mask>>j&1){
            int val=w+dp(mask & ~(1<<i) & ~(1<<j));
            if(val>best) best=val;
        }
        return res=best;
    };
    return dp(full);
}

int eval_vm(const vector<int>& kk, int mm, int &Dout, int &eout, int &tauout, vector<int>* vout=nullptr, vector<pair<int,int>>* eoutv=nullptr){
    int qq=kk[mm-1]; // special q = k[m-1]
    vector<int> w(mm); w[0]=0; for(int i=1;i<mm;i++) w[i]=i+mm*kk[i];
    int maxW=0; for(int x:w) maxW=max(maxW,x);
    vector<int> idx(maxW+1,-1); for(int i=1;i<mm;i++) idx[w[i]]=i;
    vector<char> loop(mm,0), active(mm,0), dec(mm,0);
    for(int i=1;i<mm;i++) for(int j=i;j<mm;j++){
        int s=w[i]+w[j]; if(s>maxW) continue;
        int r=idx[s]; if(r<0) continue;
        dec[r]=1; active[i]=active[j]=1; if(i==j) loop[i]=1;
        if(eoutv) eoutv->push_back({i,j});
    }
    int D=0; for(int r=1;r<mm;r++) if(dec[r]) D++;
    int e=mm-D;
    int tau=0; for(int i=1;i<mm;i++) tau += qq-kk[i];
    vector<int> orig; vector<int> vid(mm,-1);
    for(int i=1;i<mm;i++) if(active[i]){vid[i]=orig.size();orig.push_back(i);}
    int V=orig.size(); int lam=0;
    for(int i:orig) if(loop[i]) lam++;
    vector<vector<pair<int,int>>> adj(V);
    for(int a=0;a<V;a++){ int i=orig[a];
        for(int b=a+1;b<V;b++){ int j=orig[b];
            if(w[i]+w[j]<=maxW && idx[w[i]+w[j]]>=0){
                int wt=(loop[i]?0:1)+(loop[j]?0:1);
                if(wt>0){adj[a].push_back({b,wt});adj[b].push_back({a,wt});}
            }
        }
    }
    int vm=lam+maxw_matching(adj,V);
    Dout=D; eout=e; tauout=tau;
    if(vout) *vout=orig;
    return vm;
}

void process(){
    // full validation
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int t=i+j,r=t%m; if(r==0) continue; int eps=(t>=m)?1:0;
        if(k[r]>k[i]+k[j]+eps) return;
    }
    total++;
    int D,e,tau; vector<int> V; vector<pair<int,int>> ed;
    int vm=eval_vm(k,m,D,e,tau,&V,&ed);
    long long Wm=1LL*e*tau-1LL*q*D;
    long long Sm=1LL*e*vm-2LL*D;
    if(Wm<0) badW++;
    if(Sm<0) badStar++;
    if(Wm==0) eqW++;
    if(Sm==0) eqStar++;
    if(Wm<minW){minW=Wm;bestWk=k;bestW_e=e;bestW_D=D;bestW_tau=tau;}
    if(Sm<minStar){minStar=Sm;bestStark=k;bestStar_vm=vm;bestStar_e=e;bestStar_D=D;}
    auto key=make_pair(e,D);
    if(!byED.count(key)) byED[key]={0,LLONG_MAX,LLONG_MAX,LLONG_MAX,LLONG_MIN,k};
    auto &t=byED[key];
    get<0>(t)++;
    if(Wm<get<1>(t)) get<1>(t)=Wm;
    if(Sm<get<2>(t)) get<2>(t)=Sm;
    if(tau<get<3>(t)){ get<3>(t)=tau; get<5>(t)=k; }
    if(tau>get<4>(t)) get<4>(t)=tau;
}

void rec(int pos){
    if(pos==m-1){ process(); return; }
    for(int v=1;v<=q;v++){
        k[pos]=v; bool good=true;
        for(int i=1;i<=pos&&good;i++) for(int j=i;j<=pos;j++){
            int t=i+j,r=t%m; if(r==0||r>pos) continue; int eps=(t>=m)?1:0;
            if(k[r]>k[i]+k[j]+eps){good=false;break;}
        }
        if(good) rec(pos+1);
    }
    k[pos]=0;
}

int main(int argc,char**argv){
    m=stoi(argv[1]); q=stoi(argv[2]);
    k.assign(m,0); k[m-1]=q;
    rec(1);
    cout<<"m="<<m<<" q="<<q<<" total="<<total<<" badW="<<badW<<" eqW="<<eqW<<" badStar="<<badStar<<" eqStar="<<eqStar
        <<" minW="<<minW<<" minStar="<<minStar<<"\n";
    cout<<" bestW e="<<bestW_e<<" D="<<bestW_D<<" tau="<<bestW_tau<<" k="; for(int i=1;i<m;i++) cout<<bestWk[i]<<","; cout<<"\n";
    cout<<" bestStar e="<<bestStar_e<<" D="<<bestStar_D<<" vm="<<bestStar_vm<<" k="; for(int i=1;i<m;i++) cout<<bestStark[i]<<","; cout<<"\n";
    cout<<" (e,D): count minW minStar minTau maxTau sampleMinTauK\n";
    for(auto &kv: byED){ auto &t=kv.second; cout<<"  ("<<kv.first.first<<","<<kv.first.second<<") cnt="<<get<0>(t)<<" minW="<<get<1>(t)<<" minStar="<<get<2>(t)<<" minTau="<<get<3>(t)<<" maxTau="<<get<4>(t)<<" k="; for(int i=1;i<m;i++) cout<<get<5>(t)[i]<<","; cout<<"\n"; }
    return 0;
}

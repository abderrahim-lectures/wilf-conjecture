#include <bits/stdc++.h>
using namespace std;
int m,q,mode; // mode0 general (max=q), mode1 special k[m-1]=q
vector<int> karr;
long long total=0,bad=0,eqcnt=0,exact_used=0;
long long best_marg=LLONG_MAX;
vector<int> best_k; int best_vm=0,best_D=0,best_e=0;
vector<int> bad_k;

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

void process(){
    // full kunz validation and max=q check
    int mx=0; for(int i=1;i<m;i++) mx=max(mx,karr[i]);
    if(mx!=q) return;
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int t=i+j, r=t%m; if(r==0) continue; int eps=(t>=m)?1:0;
        if(karr[r] > karr[i]+karr[j]+eps) return;
    }
    total++;
    int mm=m; vector<int> w(mm); w[0]=0;
    for(int i=1;i<mm;i++) w[i]=i+mm*karr[i];
    int maxW=0; for(int x:w) maxW=max(maxW,x);
    vector<int> idx(maxW+1,-1); for(int i=1;i<mm;i++) idx[w[i]]=i;
    vector<char> loop(mm,0), active(mm,0), dec(mm,0);
    for(int i=1;i<mm;i++) for(int j=i;j<mm;j++){
        int s=w[i]+w[j]; if(s>maxW) continue;
        int r=idx[s]; if(r<0) continue;
        dec[r]=1; active[i]=active[j]=1; if(i==j) loop[i]=1;
    }
    int D=0; for(int r=1;r<mm;r++) if(dec[r]) D++;
    int e=mm-D;
    vector<int> orig; vector<int> vid(mm,-1);
    for(int i=1;i<mm;i++) if(active[i]){vid[i]=orig.size();orig.push_back(i);}
    int V=orig.size(); int lam=0;
    for(int i:orig) if(loop[i]) lam++;
    vector<vector<pair<int,int>>> adj(V);
    vector<tuple<int,int,int>> tredges;
    for(int a=0;a<V;a++){
        int i=orig[a];
        for(int b=a+1;b<V;b++){
            int j=orig[b];
            if(w[i]+w[j]<=maxW && idx[w[i]+w[j]]>=0){
                int wt=(loop[i]?0:1)+(loop[j]?0:1);
                if(wt>0){adj[a].push_back({b,wt});adj[b].push_back({a,wt});tredges.push_back({wt,a,b});}
            }
        }
    }
    // greedy lower bound for vm
    sort(tredges.rbegin(),tredges.rend());
    vector<char> used(V,0); int gw=0;
    for(auto [wt,a,b]:tredges) if(!used[a]&&!used[b]){used[a]=used[b]=1;gw+=wt;}
    int vm_lb=lam+gw;
    long long lb_marg=1LL*e*vm_lb-2*D;
    // if lower bound > best_marg, actual margin >= lb_marg > best -> cannot improve; and cannot be bad if lb_marg>=0
    if(lb_marg>best_marg) return;
    // exact compute
    exact_used++;
    int vm=lam+maxw_matching(adj,V);
    long long marg=1LL*e*vm-2*D;
    if(marg<0){ bad++; if(bad<=5){cout<<"BAD m "<<mm<<" q "<<q<<" e "<<e<<" D "<<D<<" vm "<<vm<<" marg "<<marg<<" k"; for(int i=1;i<m;i++) cout<<" "<<karr[i]; cout<<"\n";} }
    if(marg==0) eqcnt++;
    if(marg<best_marg){best_marg=marg;best_k=karr;best_vm=vm;best_D=D;best_e=e;}
}

void enumerate_general(){
    karr.assign(m,0);
    // assign indices 1..m-1 values 1..q
    function<void(int)> rec=[&](int pos){
        if(pos==m){process();return;}
        for(int v=1;v<=q;v++){
            karr[pos]=v; bool good=true;
            for(int i=1;i<=pos&&good;i++) for(int j=i;j<=pos;j++){
                int t=i+j,r=t%m; if(r==0||r>pos) continue; int eps=(t>=m)?1:0;
                if(karr[r]>karr[i]+karr[j]+eps){good=false;break;}
            }
            if(good) rec(pos+1);
        }
        karr[pos]=0;
    };
    rec(1);
}
void enumerate_special(){
    if(q==0) return;
    karr.assign(m,0); karr[m-1]=q;
    function<void(int)> rec=[&](int pos){
        if(pos==m-1){process();return;}
        for(int v=1;v<=q;v++){
            karr[pos]=v; bool good=true;
            // include index m-1 preset in checks only if r<=pos? process validates full; incremental among assigned 1..pos
            for(int i=1;i<=pos&&good;i++) for(int j=i;j<=pos;j++){
                int t=i+j,r=t%m; if(r==0||r>pos) continue; int eps=(t>=m)?1:0;
                if(karr[r]>karr[i]+karr[j]+eps){good=false;break;}
            }
            if(good) rec(pos+1);
        }
        karr[pos]=0;
    };
    rec(1);
}
int main(int argc,char**argv){
    m=stoi(argv[1]); q=stoi(argv[2]); mode=stoi(argv[3]); // 0 general depth q, 1 special
    if(mode==1) enumerate_special(); else enumerate_general();
    cout<<"DONE mode "<<mode<<" m "<<m<<" q "<<q<<" total "<<total<<" bad "<<bad<<" eq "<<eqcnt<<" best_marg "<<best_marg<<" at e,D,vm "<<best_e<<","<<best_D<<","<<best_vm<<" exact_used "<<exact_used<<" best_k";
    for(int i=1;i<m;i++) cout<<" "<<best_k[i]; cout<<"\n";
}

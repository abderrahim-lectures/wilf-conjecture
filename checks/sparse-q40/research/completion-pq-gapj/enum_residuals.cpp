// Independent exact enumeration of the residual boundary partitions:
// R1: q=12,m=20,lambda=(11,10,2,2,1^5)
// R2: q=13,m=20 and m=21, lambda=(6^5)
// R3: q=13,m=21, lambda=(7,6^4)
// Enumerates all placements of the deficit multiset on nonzero residues with
// d_{r*}=0, r*=m-1-rho, checks all Kunz inequalities, and computes
// D = #{r in 1..m-1 : w_r = w_u + w_v for some u,v in 1..m-1}
// exactly; reports max D, min W=(m-D)L-(qm-rho), and any W<0.
#include <bits/stdc++.h>
using namespace std;
struct Res { long long valid=0, total=0; int maxD=-1; long long minW=LLONG_MAX; bool neg=false; vector<int> arg; };
int m,q;
vector<int> d,k,w;
bool kunz_ok(){
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int s=i+j, eps=s>=m, r=s-eps*m;
        if(r && k[i]+k[j]+eps < k[r]) return false;
    }
    return true;
}
int compute_D(){
    for(int r=1;r<m;r++) w[r]=r+m*k[r];
    int D=0;
    for(int r=1;r<m;r++){
        bool ok=false;
        for(int u=1;u<m && !ok;u++){
            if(w[u]>=w[r]) continue;
            int s=(r-u)%m; if(s<0) s+=m;
            if(s && w[u]+w[s]==w[r]) ok=true;
        }
        if(ok) D++;
    }
    return D;
}
Res run(int mm,int qq, vector<int> multiset){
    m=mm; q=qq;
    int Delta=accumulate(multiset.begin(),multiset.end(),0);
    map<int,int> cnt; for(int x:multiset) cnt[x]++;
    vector<int> vals; for(auto &kv:cnt) vals.push_back(kv.first);
    Res R; d.assign(m,0); k.assign(m,0); w.assign(m,0);
    for(int rho=0; rho<=m-2; rho++){
        int rstar=m-1-rho;
        map<int,int> rem=cnt;
        function<void(int)> rec=[&](int r){
            if(r==m){
                for(auto &kv:rem) if(kv.second) return;
                if(d[rstar]!=0) return;
                R.total++;
                for(int t=1;t<m;t++){
                    int b=q-(t>rstar?1:0);
                    k[t]=b-d[t];
                    if(k[t]<1) return;
                }
                if(!kunz_ok()) return;
                R.valid++;
                int D=compute_D();
                long long L=q+Delta;
                long long W=(long long)(m-D)*L-(long long)(q*m-rho);
                if(D>R.maxD){R.maxD=D; R.arg={rho}; for(int t=1;t<m;t++) if(d[t]) R.arg.push_back(t*100+d[t]);}
                if(W<R.minW) R.minW=W;
                if(W<0) R.neg=true;
                return;
            }
            if(r==rstar){ d[r]=0; rec(r+1); return; }
            int remaining=0; for(auto &kv:rem) remaining+=kv.second;
            int free=(m-r)-((rstar>=r)?1:0);
            if(free>remaining){ d[r]=0; rec(r+1); }
            for(int v:vals) if(rem[v]){ rem[v]--; d[r]=v; rec(r+1); rem[v]++; }
        };
        rec(1);
    }
    return R;
}
void show(const char* name,int mm,int qq,vector<int> ms){
    auto R=run(mm,qq,ms);
    cout<<name<<" m="<<mm<<" q="<<qq<<" valid="<<R.valid<<" total="<<R.total
        <<" maxD="<<R.maxD<<" minW="<<R.minW<<" any_neg="<<R.neg<<"\n";
    cout<<"  arg:"; for(int z:R.arg) cout<<" "<<z; cout<<"\n";
}
int main(int argc, char** argv){
    if(argc > 2){
        int mm = atoi(argv[1]);
        int qq = atoi(argv[2]);
        vector<int> ms;
        for(int i=3;i<argc;i++) ms.push_back(atoi(argv[i]));
        show("ARG", mm, qq, ms);
        return 0;
    }
    show("R2",20,13,{6,6,6,6,6});
    show("R2",21,13,{6,6,6,6,6});
    show("R3",21,13,{7,6,6,6,6});
    return 0;
}

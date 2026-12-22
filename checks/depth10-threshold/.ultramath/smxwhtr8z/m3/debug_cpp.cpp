#include <bits/stdc++.h>
using namespace std;

struct Solver {
    int q,m,A,a,i,rstar,di;
    vector<int> vals;
    vector<int> cap; // multiplicities in multiset after removing rstar zero
    int nv;
    vector<pair<int,int>> cycles;
    unordered_map<long long,int> memo;
    long long encode(const vector<int>& st){
        long long code=0, mult=1;
        for(int k=0;k<nv;k++){ code += (long long)st[k]*mult; mult*= (cap[k]+1); }
        return code;
    }
    int rec(int idx, const vector<int>& st){
        if(idx==(int)cycles.size()) return 0;
        long long code=idx*1000000000LL+encode(st); // idx included
        auto it=memo.find(code);
        if(it!=memo.end()) return it->second;
        int x=cycles[idx].first, y=cycles[idx].second;
        int dx = (x>rstar)?1:0;
        int dy = (y>rstar)?1:0;
        int best=-1;
        vector<int> choicesX, choicesY;
        if(x==rstar) choicesX.push_back(-1); // label 0 fixed, no consumption
        else { for(int k=0;k<nv;k++) if(st[k]>0) choicesX.push_back(k); }
        for(int kx: choicesX){
            vector<int> st1=st;
            int bx;
            if(kx==-1) bx=0; else { bx=vals[kx]; st1[kx]--; }
            choicesY.clear();
            if(y==rstar) choicesY.push_back(-1);
            else { for(int k=0;k<nv;k++) if(st1[k]>0) choicesY.push_back(k); }
            for(int ky: choicesY){
                vector<int> st2=st1;
                int by;
                if(ky==-1) by=0; else { by=vals[ky]; st2[ky]--; }
                bool ok=true; int contrib=0;
                // x->y eps=0
                if(bx>0){
                    int eta=bx-by-A;
                    int rhs=0+dy-di-dx;
                    if(eta>rhs) ok=false; else if(eta==rhs) contrib++;
                }
                if(ok && by>0){
                    int eta=by-bx-A;
                    int rhs=1+dx-di-dy;
                    if(eta>rhs) ok=false; else if(eta==rhs) contrib++;
                }
                if(!ok) continue;
                int sub=rec(idx+1, st2);
                if(sub>=0 && sub+contrib>best) best=sub+contrib;
            }
        }
        memo[code]=best;
        return best;
    }
    // returns -1 infeasible, else max s over given rho
    int solve_rho(int q_,int m_,int rho,int A_,int a_,const vector<int>& small){
        q=q_; m=m_; A=A_; a=a_; rstar=m-1-rho;
        if(m%2) return -1;
        i=m/2;
        if(rstar==i) return -1;
        di=(i>rstar)?1:0;
        if(a==q-1 && di==1) return -1;
        int h=1+(int)small.size();
        int z=m-1-h;
        if(z<0) return -1;
        map<int,int> cnt;
        for(int v: small) cnt[v]++;
        cnt[0]+=z;
        if(cnt[0]<1) return -1;
        cnt[0]--; // fixed zero at rstar
        vals.clear(); cap.clear();
        for(auto&kv: cnt){ vals.push_back(kv.first); cap.push_back(kv.second); }
        nv=vals.size();
        cycles.clear();
        for(int x=1;x<m/2;x++) cycles.push_back({x, x+m/2});
        memo.clear();
        vector<int> st=cap;
        return rec(0, st);
    }
    int solve_all_rho(int q,int m,int A,const vector<int>& small){
        int a=q-A; int best=-1;
        for(int rho=0;rho<=m-2;rho++){
            int v=solve_rho(q,m,rho,A,a,small);
            if(v>best) best=v;
        }
        return best; // -1 means infeasible for all rho
    }
};

int main_orig(int argc,char**argv){
    long long tot=0, nonstruct=0, nodom=0, bad=0, infeas=0;
    long long margins[100]; memset(margins,0,sizeof(margins));
    map<pair<int,int>,long long> stat; // (A,ms) count
    Solver S;
    for(int ai=1; ai<argc; ai++){
        ifstream in(argv[ai]);
        string line;
        while(getline(in,line)){
            if(line.size()<2 || line[0]!='F' || line[1]!='P') continue;
            stringstream ss(line);
            string tag; int q,D,m,floorv,Bm;
            ss>>tag>>q>>D>>m>>floorv>>Bm;
            string partstr; ss>>partstr;
            vector<int> parts;
            { string cur; for(char c: partstr){ if(c==','){ parts.push_back(stoi(cur)); cur.clear(); } else cur+=c; } if(!cur.empty()) parts.push_back(stoi(cur)); }
            tot++;
            int big=parts[0];
            vector<int> small(parts.begin()+1, parts.end());
            int A=q-big;
            int a2=small.empty()?0:small[0];
            bool okstruct = (A==1||A==2) && (small.empty() || 2*small[0] < q-1);
            if(!okstruct) nonstruct++;
            if(!(a2 < q-2*A-2)) nodom++;
            int ms=S.solve_all_rho(q,m,A,small);
            if(ms<0) infeas++;
            else {
                stat[{A,ms}]++;
                if(ms>floorv) bad++;
                int mar=floorv-ms; if(mar>=0 && mar<100) margins[mar]++;
            }
        }
    }
    cout<<"total_failures="<<tot<<" nonstruct="<<nonstruct<<" nodom="<<nodom<<" infeasible="<<infeas<<" bad="<<bad<<"\n";
    cout<<"margins(floor-ms):";
    for(int k=0;k<100;k++) if(margins[k]) cout<<" "<<k<<":"<<margins[k];
    cout<<"\nstats(A,ms):";
    for(auto&kv:stat) cout<<" ("<<kv.first.first<<","<<kv.first.second<<"):"<<kv.second;
    cout<<"\n";
}

int main(){
    Solver S;
    vector<int> small={3,3,3,2,2,2,2,2,1,1,1,1,1};
    for(int rho=0;rho<=18;rho++){
        int v=S.solve_rho(26,20,rho,2,24,small);
        cout<<"rho "<<rho<<" v "<<v<<"\n";
    }
}

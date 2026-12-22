#include <bits/stdc++.h>
using namespace std;
int M,K;
long long cnt=0;
int best_small=INT_MAX,best_wrap=-1;
vector<int> bestT;
// closure of current T with generator g
vector<int> extend(const vector<int>& T,int g){
    // T contains 0 sorted; add j*g + t <= M
    vector<char> in(M+1,false);
    for(int t:T) in[t]=true;
    vector<int> queuev;
    for(int j=1; j*g<=M; ++j){
        int base=j*g;
        for(int t:T){ int s=base+t; if(s<=M && !in[s]){in[s]=true; queuev.push_back(s);} }
    }
    // newly added elements can also combine with g; iterate to fixpoint
    // simpler: compute all sums t + j*g <= M with t in original T? need combinations of new too.
    // do closure under adding g repeatedly using BFS over sums in T + N*g: since adding g repeatedly already j*g + t
    // But new elements are t'+j*g with t' from T; that's covered by t' in T. If T already closed, T + j*g covers all.
    // queuev may include sums of new elements not of form t+jg? new = t1+jg; +t2 = t1+t2+jg, T closed so t1+t2 might exceed M? if <=M it's in T. ok.
    vector<int> R;
    for(int i=0;i<=M;i++) if(in[i]) R.push_back(i);
    return R;
}
int count_pairs_small(const vector<int>& T){
    int c=0; int n=T.size();
    for(int i=1;i<n;i++) for(int j=i;j<n;j++) if(T[i]+T[j]<=M) c++;
    return c;
}
int count_pairs_wrap(const vector<int>& T){
    // original wrap is sum>=m=M+rho+1; for T enumeration just count sum>M (non-small)
    int c=0,n=T.size();
    for(int i=1;i<n;i++) for(int j=i;j<n;j++) if(T[i]+T[j]>M) c++;
    return c;
}
void rec(vector<int>& T,int lastg){
    if((int)T.size()>K) return;
    if((int)T.size()==K){
        cnt++;
        int ws=count_pairs_small(T);
        if(ws<best_small){best_small=ws;bestT=T;}
        int ww=count_pairs_wrap(T);
        if(ww>best_wrap) best_wrap=ww;
        return;
    }
    // need add a generator g > lastg; g<=M
    // prune: max possible size after adding generators? just loop
    for(int g=lastg+1; g<=M; ++g){
        // check g not already in T
        if(binary_search(T.begin(),T.end(),g)) continue;
        // quick prune: adding g creates at least ... 
        vector<int> T2=extend(T,g);
        if((int)T2.size()>K) continue;
        rec(T2,g);
    }
}
int main(int argc,char**argv){
    M=stoi(argv[1]); K=stoi(argv[2]);
    vector<int> T={0};
    // generator 0? start lastg=0; g from1
    rec(T,0);
    cout<<"M="<<M<<" K="<<K<<" count="<<cnt<<" min_small="<<best_small<<" max_nonsmall="<<best_wrap<<"\n";
    cout<<"bestT:"; for(int t:bestT) cout<<" "<<t; cout<<"\n";
}

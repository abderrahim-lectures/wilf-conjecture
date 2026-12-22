// Enumerate Kunz vectors k_r in [1,Q] for m up to M, search for W=0 and c in P.
#include <bits/stdc++.h>
using namespace std;
int M, Q;
long long total=0, w0cnt=0, w0cp=0, neg=0;
vector<int> x; // x[1..m-1]
vector<long long> examples;

void evaluate(int m) {
    vector<long long> w(m);
    w[0]=0;
    long long maxw=0;
    for(int r=1;r<m;r++){ w[r]=(long long)m*x[r]+r; maxw=max(maxw,w[r]); }
    long long c=maxw-m+1;
    long long q=(c+m-1)/m;
    long long rho=q*m-c;
    // pairwise sums
    vector<char> isAp(m,0);
    // map value -> residue
    // values up to c+m-1
    vector<char> dec(m,0); // by residue
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        long long s=w[i]+w[j];
        // s <= 2*maxw; check if s is an Apery element
        int r=s % m;
        if(w[r]==s) dec[r]=1;
    }
    long long e=0;
    for(int r=1;r<m;r++) if(!dec[r]) e++;
    e++; // m
    // L = sum (q-i)*alpha_i, where alpha_i counts Apery elements in level i (all, including top? |L| uses i<=q-1 only)
    long long L=0;
    for(int r=0;r<m;r++){
        long long val=w[r];
        long long lev=(val+rho)/m;
        if(lev<=q-1) L += (q-lev);
    }
    long long W=e*L-c;
    if(W<0) neg++;
    if(W==0){
        w0cnt++;
        // c in P? c = q*m-rho. It is Apery iff some w[r]==c.
        int rc = c % m;
        if(w[rc]==c && !dec[rc]){
            w0cp++;
            if(examples.size()<50){
                examples.push_back(c);
                printf("FOUND W=0 c in P: m=%d q=%lld rho=%lld c=%lld e=%lld L=%lld x=",m,q,(long long)rho,c,e,L);
                for(int r=1;r<m;r++) printf("%d,",x[r]);
                printf("\n"); fflush(stdout);
            }
        }
    }
}

bool ok_partial(int i){
    for(int a=1;a<=i;a++){
        for(int b=a;b<=i;b++){
            int s=a+b;
            if(s<M){
                if(s<=i && x[a]+x[b]<x[s]) return false;
            } else {
                int r=s-M;
                if(r>0 && r<=i && x[a]+x[b]+1<x[r]) return false;
            }
        }
    }
    return true;
}

int main(int argc,char**argv){
    M=argc>1?atoi(argv[1]):8;
    Q=argc>2?atoi(argv[2]):5;
    for(int m=2;m<=M;m++){
        x.assign(m,0);
        total=0; w0cnt=w0cp=neg=0; examples.clear();
        function<void(int)> rec = [&](int i){
            if(i==m){ total++; evaluate(m); return; }
            for(int v=1;v<=Q;v++){
                x[i]=v;
                // partial check only within this m
                bool ok=true;
                for(int a=1;a<=i && ok;a++){
                    for(int b=a;b<=i;b++){
                        int s=a+b;
                        if(s<m){ if(s<=i && x[a]+x[b]<x[s]){ok=false;break;} }
                        else { int r=s-m; if(r>0 && r<=i && x[a]+x[b]+1<x[r]){ok=false;break;} }
                    }
                }
                if(ok) rec(i+1);
            }
            x[i]=0;
        };
        rec(1);
        printf("m=%d total=%lld W0=%lld W0cp=%lld neg=%lld\n",m,total,w0cnt,w0cp,neg); fflush(stdout);
    }
    return 0;
}

#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

struct Inv {
    i64 m,c,q,rho,d,n,dq,W0,F,Phi,G;
    vector<int> prof;
    vector<i64> alpha;
    vector<i64> P;
    vector<i64> X;
    bool concentrated;
};

long long C(long long n,long long r){
    if(r<0||n<r) return 0;
    if(r==0) return 1;
    r=min(r,n-r);
    __int128 res=1;
    for(long long i=1;i<=r;i++){ res=res*(n-r+i)/i; }
    return (long long)res;
}
long long phi(long long q,long long n){
    __int128 tot=0;
    if(n>=3) tot+=C(n,3);
    for(long long r=4;r<q;r++){ if(n+r-2>=r) tot+=C(n+r-2,r); }
    return -(long long)tot;
}

Inv compute(i64 d, i64 rho, i64 q, vector<i64> offsets, i64 alpha_num=2, i64 alpha_den=3){
    i64 m=d+rho, c=q*m-rho;
    vector<i64> b, x;
    for(auto o: offsets){ i64 bi=(d*alpha_num)/alpha_den+o; b.push_back(bi); x.push_back(m+bi); }
    i64 limit=c+m;
    // best per residue from sums of x (no m)
    vector<i64> best(m, LLONG_MAX);
    best[0]=0;
    // DFS over multisets of x sorted
    sort(x.begin(), x.end());
    function<void(int,i64)> dfs = [&](int start, i64 total){
        if(total>=limit) return;
        i64 r=total % m;
        if(total<best[r]) best[r]=total;
        for(int i=start;i<(int)x.size();i++){
            if(total+x[i]>=limit) break;
            dfs(i,total+x[i]);
        }
    };
    dfs(0,0);
    vector<i64> X(m);
    for(i64 r=0;r<m;r++){
        i64 top=c + ((r - c)%m + m)%m;
        i64 val=best[r];
        if(val==LLONG_MAX || top<val) val=top;
        X[r]=val;
    }
    // w for minimal positive in residue
    vector<i64> w(m);
    w[0]=m; for(i64 r=1;r<m;r++) w[r]=X[r];
    // decomposition check for each Apéry value x (residue r): min_s w[s]+w[(r-s)%m] <= x
    // We'll compute decomposable bool for all residues via O(m^2) min-plus on w, but only need <=c+m.
    // Optimize: for each residue r, minpair[r] = min_s w[s]+w[(r-s+m)%m].
    vector<i64> minpair(m, LLONG_MAX);
    for(i64 s=0;s<m;s++){
        i64 ws=w[s];
        // loop t
        for(i64 t=0;t<m;t++){
            i64 val=ws+w[t];
            i64 r=s+t; if(r>=m) r-=m;
            if(val<minpair[r]) minpair[r]=val;
        }
    }
    vector<i64> P;
    P.push_back(m);
    for(i64 r=0;r<m;r++){
        i64 v=X[r];
        if(v==0) continue;
        bool dec = (minpair[r] <= v);
        if(!dec) P.push_back(v);
    }
    sort(P.begin(),P.end());
    auto level=[&](i64 y){ return (y+rho)/m; };
    vector<int> prof(q-1,0);
    for(auto p:P){ if(p<c){ i64 j=level(p); if(j>=1 && j<=q-1) prof[j-1]++; } }
    i64 n=0; for(int z:prof) n+=z;
    vector<i64> alpha(q+1,0);
    alpha[0]=1;
    for(i64 r=0;r<m;r++){
        i64 v=X[r]; if(v==0) continue;
        i64 j=level(v);
        if(j>=0 && j<=q-1) alpha[j]++;
    }
    // alpha_q = |X_q \ P| = count X in I_q that are decomposable
    i64 alphaq=0;
    for(i64 r=0;r<m;r++){
        i64 v=X[r]; if(v==0) continue;
        i64 j=level(v);
        if(j==q && minpair[r]<=v) alphaq++;
    }
    alpha[q]=alphaq;
    i64 dq=0; for(auto a:alpha) dq+=a;
    // |L| via sum (q-i) alpha_i
    i64 Llen=0; for(i64 i=0;i<q;i++) Llen += (q-i)*alpha[i];
    i64 W0=n*Llen - q*dq + rho;
    i64 F=W0-rho;
    i64 Ph=phi(q,n);
    return {m,c,q,rho,d,n,dq,W0,F,Ph,F-Ph,prof,alpha,P,X,true};
}

int main(int argc,char**argv){
    // args: d rho q offsets comma sep
    i64 d=stoll(argv[1]), rho=stoll(argv[2]), q=stoll(argv[3]);
    vector<i64> offs;
    { string s=argv[4]; stringstream ss(s); string tok; while(getline(ss,tok,',')) if(!tok.empty()) offs.push_back(stoll(tok)); }
    i64 an=2,ad=3; if(argc>5){an=stoll(argv[5]);ad=stoll(argv[6]);}
    auto r=compute(d,rho,q,offs,an,ad);
    cout<<"m="<<r.m<<" c="<<r.c<<" q="<<r.q<<" rho="<<r.rho<<" d="<<r.d<<"\n";
    cout<<"profile="; for(auto p:r.prof) cout<<p<<","; cout<<" n="<<r.n<<"\n";
    cout<<"alpha="; for(auto a:r.alpha) cout<<a<<","; cout<<"\n";
    cout<<"dq="<<r.dq<<" W0="<<r.W0<<" F="<<r.F<<" Phi="<<r.Phi<<" G="<<r.G<<"\n";
    cout<<"P=[";
    for(size_t i=0;i<r.P.size();i++){ if(i<50) { if(i) cout<<","; cout<<r.P[i]; } else { cout<<",..."; break; } }
    cout<<"] (#P="<<r.P.size()<<")\n";
    return 0;
}

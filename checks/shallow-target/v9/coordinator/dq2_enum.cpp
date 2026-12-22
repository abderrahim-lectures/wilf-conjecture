// Exact exhaustive enumerator for valid Kunz vectors with fixed depth q and D=Delta-h=q-2,
// i.e. sum_r max(d_r-1,0) = q-2 (all r=1..m-1, d_r=b_r-k_r>=0).
#include <bits/stdc++.h>
using namespace std;
int q, Dtarget, Mmax;
long long rows=0, viol=0, eq_rows=0, eq_n3=0, minF=LLONG_MAX, minF3=LLONG_MAX, minFopen=LLONG_MAX, openrows=0;
long long hsum=0;
string first_viol="", first_eq="", min_detail="", first_eq_any="", min3_detail="", minopen_detail="";
int mglob,rhoglob;
vector<int> k,b,d,wval;
void process(){
    int m=mglob;
    // exact Kunz check
    for(int i=1;i<=m-1;i++) for(int j=i;j<=m-1;j++){
        int s=i+j;
        if(s<m){ if(k[i]+k[j]<k[s]) { cerr<<"BAD KUNZ\n"; exit(2);} }
        else if(s>m){ if(k[i]+k[j]+1<k[s-m]) { cerr<<"BAD KUNZ2\n"; exit(2);} }
    }
    rows++;
    for(int r=1;r<=m-1;r++) wval[r]=r+m*k[r];
    int sdec=0; vector<char> dec(m,0);
    for(int r=1;r<=m-1;r++){
        for(int i=1;i<=m-1 && !dec[r];i++){
            int need=wval[r]-wval[i];
            if(need<=0) continue;
            int jj=need%m; if(jj==0) continue;
            if(wval[jj]==need){ dec[r]=1; sdec++; }
        }
    }
    int c=q*m-rhoglob, pq=0,n=1;
    for(int r=1;r<=m-1;r++) if(!dec[r]){ if(wval[r]>=c) pq++; else n++; }
    int ell=q+ (int)accumulate(d.begin()+1,d.begin()+m,0);
    long long W0=(long long)n*ell-(long long)q*(m-pq)+rhoglob;
    long long F=W0+pq;
    long long F2=(long long)n*(ell-q)-(long long)q*sdec+rhoglob+pq;
    if(F!=F2){ cerr<<"F IDENTITY FAIL\n"; exit(2);}
    int hcnt=0; for(int r=1;r<=m-1;r++) if(d[r]>0) hcnt++;
    if(n>=3 && n<sdec){ openrows++; if(F<minFopen){ minFopen=F; ostringstream os5; os5<<"m="<<m<<" rho="<<rhoglob<<" q="<<q<<" n="<<n<<" pq="<<pq<<" s="<<sdec<<" h="<<hcnt<<" F="<<F<<" k:"; for(int r=1;r<=m-1;r++) os5<<" "<<k[r]; minopen_detail=os5.str(); } }
    if(n>=3 && F<minF3){ minF3=F; ostringstream os4; os4<<"m="<<m<<" rho="<<rhoglob<<" q="<<q<<" n="<<n<<" pq="<<pq<<" s="<<sdec<<" h="<<hcnt<<" F="<<F<<" k:"; for(int r=1;r<=m-1;r++) os4<<" "<<k[r]; min3_detail=os4.str(); }
    if(F<minF){ minF=F; ostringstream os2; os2<<"m="<<m<<" rho="<<rhoglob<<" q="<<q<<" n="<<n<<" pq="<<pq<<" s="<<sdec<<" h="<<hcnt<<" F="<<F<<" k:"; for(int r=1;r<=m-1;r++) os2<<" "<<k[r]; min_detail=os2.str(); }
    if(F<0){
        viol++;
        if(viol<=20){
            ostringstream os; os<<"VIOL m="<<m<<" rho="<<rhoglob<<" q="<<q<<" n="<<n<<" pq="<<pq<<" s="<<sdec<<" F="<<F<<" k:";
            for(int r=1;r<=m-1;r++) os<<" "<<k[r];
            if(first_viol.empty()) first_viol=os.str();
            cout<<os.str()<<"\n";
        }
    }
    if(F==0){
        eq_rows++;
        if(first_eq_any.empty()){ ostringstream os3; os3<<"m="<<m<<" rho="<<rhoglob<<" q="<<q<<" n="<<n<<" pq="<<pq<<" s="<<sdec<<" h="<<hcnt<<" F=0 k:"; for(int r=1;r<=m-1;r++) os3<<" "<<k[r]; first_eq_any=os3.str(); }
        if(n>=3){
            eq_n3++;
            if(eq_n3<=20){
                ostringstream os; os<<"EQN3 m="<<m<<" rho="<<rhoglob<<" q="<<q<<" n="<<n<<" pq="<<pq<<" s="<<sdec<<" k:";
                for(int r=1;r<=m-1;r++) os<<" "<<k[r];
                if(first_eq.empty()) first_eq=os.str();
                cout<<os.str()<<"\n";
            }
        }
    }
}
void dfs(int r,int remExcess,int m){
    if(r==m){ if(remExcess==0) process(); return; }
    // d_r can be 0..b[r]-1; excess contribution max(d-1,0)
    int maxd=b[r]-1;
    // direct Kunz upper bound on k_r => lower bound d_r? k_r >= max over earlier constraints
    int ub=b[r]; // k_r <= b[r]
    // Kunz upper bounds: for i+j=r (no wrap), k_i+k_j >= k_r
    for(int i=1;i<=r-1;i++){
        int j=r-i;
        if(j<i) break;
        if(j>m-1) continue;
        ub=min(ub,k[i]+k[j]);
    }
    // lower bounds from wrap: i+j=r+m => k_i+k_j+1>=k_r => k_r<=... no that's upper; 
    // lower bounds k_r >= k_s-1-k_i for i+r = s+m (s=r+i-m>=1, <r)
    int lb=1;
    for(int i=1;i<=r-1;i++){
        int s=i+r-m;
        if(s>=1 && s<r) lb=max(lb,k[s]-1-k[i]);
    }
    if(2*r>m){
        int s=2*r-m;
        if(s>=1 && s<r) lb=max(lb,(k[s]-1+1)/2);
    }
    // also from i+j = r with i,j>r? impossible since i,j>=r? i+j>=2r>r, modulo m maybe; wrap with i,j < r covered above for i+r wrap; pairs i,j<r with i+j=r+m impossible since i+j<=2r-2 < r+m if r<=m? wait i+j could be >=r; if no wrap i+j=r only; if i+j=r+m impossible as i,j<=m-1 and r<m; if i+j not r or r+m not constraint.
    // excess bounds: remaining vertices r..m-1 can contribute at most sum_{t=r}^{m-1} max(b[t]-1-1,0) = sum max(b[t]-2,0)
    int cap=0;
    for(int t=r;t<=m-1;t++) cap += max(0,b[t]-2);
    if(remExcess<0 || remExcess>cap) return;
    // k_r range: d_r=b[r]-k_r; if d=0 -> excess0, k=b; d=1->excess0,k=b-1; d>=2 -> excess=d-1=b-k-1 -> k=b-1-excess.
    // so for given excess e, k=b if e? wait d=0 and d=1 both excess0, giving k=b and k=b-1; for e>=1 d=e+1 => k=b-1-e.
    int kr_hi=min(ub,b[r]);
    int kr_lo=max(lb,b[r]-1-remExcess);
    // also cap handling: d max = remExcess+1 <= b-1? if remExcess=0 max d=1 => k>=b-1 (unless b-1<1)
    int r0=m-1-rhoglob;
    for(int kr=kr_hi; kr>=kr_lo; kr--){
        if(kr<1) continue;
        if(r==r0 && kr!=q) continue; // enforce max k_r=q at r0 (d_{r0}=0)
        int dr=b[r]-kr;
        if(dr<0) continue;
        int ex=max(dr-1,0);
        if(ex>remExcess) continue;
        k[r]=kr; d[r]=dr;
        dfs(r+1,remExcess-ex,m);
    }
}
int main(int argc,char**argv){
    if(argc!=3){ cerr<<"usage: dq2_enum q Mmax\n"; return 1; }
    q=stoi(argv[1]); Mmax=stoi(argv[2]); Dtarget=q-2;
    if(q<4) return 1;
    for(int m=2;m<=Mmax;m++){
        for(int rho=0;rho<=m-2;rho++){
            mglob=m; rhoglob=rho;
            k.assign(m,0); b.assign(m,0); d.assign(m,0); wval.assign(m,0);
            for(int r=1;r<=m-1;r++) b[r]=(r<=m-1-rho)? q : q-1;
            // need k_{r0}=q for max exactly q: r0=m-1-rho must have d=0 => excess 0 possible; dfs with k? We enforce later? Kunz valid with some k_r=q because b uses rho from c; if k_{r0}<q then actual rho different. Need require d_{r0}=0 (k=q). We handle by restricting at r==r0: kr must equal q.
            // We'll pass r0 global via mglob/rhoglob.
            dfs(1,Dtarget,m);
        }
    }
    cout<<"{\"q\":"<<q<<",\"D\":"<<Dtarget<<",\"Mmax\":"<<Mmax
        <<",\"rows\":"<<rows<<",\"viol\":"<<viol
        <<",\"eq_rows\":"<<eq_rows<<",\"eq_n3\":"<<eq_n3
        <<",\"minF\":"<<(minF==LLONG_MAX?0:minF)<<",\"minF3\":"<<(minF3==LLONG_MAX?0:minF3)<<",\"minFopen\":"<<(minFopen==LLONG_MAX?0:minFopen)<<",\"openrows\":"<<openrows<<"}\n";
    if(!first_viol.empty()) cout<<"FIRST_VIOL "<<first_viol<<"\n";
    if(!first_eq.empty()) cout<<"FIRST_EQN3 "<<first_eq<<"\n";
    if(!first_eq_any.empty()) cout<<"FIRST_EQANY "<<first_eq_any<<"\n";
    if(!min_detail.empty()) cout<<"MINROW "<<min_detail<<"\n";
    if(!min3_detail.empty()) cout<<"MIN3ROW "<<min3_detail<<"\n";
    if(!minopen_detail.empty()) cout<<"MINOPENROW "<<minopen_detail<<"\n";
    return 0;
}

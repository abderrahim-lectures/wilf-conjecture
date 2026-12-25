// Exact exhaustive verification for all nonempty 3-variable downsets of size <= 40:
// every shape with |X_1|=3 and C(X) > floor(2*sqrt(|X|)-1) admits NO injective
// linear residue map phi(i,j,k)=ai+bj+ck mod |X|.
// Exact integer arithmetic; no floating point.
// Completeness control: totals per size match MacMahon's plane-partition numbers.
// Enumeration: nested 2D partitions (slices along k).  OpenMP parallel over the
// first-slice partition (the recursion tree rooted at each partition).
#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std; using ll=long long;
ll egcd(ll a,ll b,ll&x,ll&y){if(!b){x=1;y=0;return a;} ll x1,y1; ll g=egcd(b,a%b,x1,y1); x=y1; y=x1-(a/b)*y1; return g;}
ll invmod(ll a,ll m){ll x,y; ll g=egcd(a,m,x,y); assert(g==1); x%=m; if(x<0)x+=m; return x;}
int isqrt_int(int x){int r=0;while((r+1)*(r+1)<=x)++r;return r;}
int MAXM;
using Part=vector<int>; using SliceSeq=vector<Part>;
struct Stats{ll total=0,total_n1=0,high=0,high_inj=0;};
vector<Stats> stats;
long long found_flag=0;

bool has_injection(const vector<array<int,3>>&pts,int m){
    ll Sx=0,Sy=0,Sz=0,Sxx=0,Syy=0,Szz=0,Sxy=0,Sxz=0,Syz=0;
    for(auto&p:pts){ll x=p[0],y=p[1],z=p[2];Sx+=x;Sy+=y;Sz+=z;Sxx+=x*x;Syy+=y*y;Szz+=z*z;Sxy+=x*y;Sxz+=x*z;Syz+=y*z;}
    Sx%=m;Sy%=m;Sz%=m;Sxx%=m;Syy%=m;Szz%=m;Sxy%=m;Sxz%=m;Syz%=m;
    ll T1=((ll)m*(m-1)/2)%m; ll T2=((ll)m*(m-1)*(2*m-1)/6)%m;
    ll coefs[3]={Sx,Sy,Sz}; int piv=0; ll bestg=m+1;
    for(int i=0;i<3;i++){ll g=std::gcd(coefs[i],(ll)m); if(g<bestg){bestg=g;piv=i;}}
    int idx0=piv,idx1=(piv+1)%3,idx2=(piv+2)%3;
    ll A=coefs[idx0],B=coefs[idx1],Cc=coefs[idx2];
    ll g=std::gcd(A,(ll)m), mp=m/g, invA=(mp==1)?0:invmod(A/g,mp);
    vector<unsigned char> seen(m);
    for(ll y=0;y<m;y++) for(ll z=0;z<m;z++){
        ll rhs=(T1-B*y-Cc*z)%m; if(rhs<0)rhs+=m; if(rhs%g) continue;
        ll base=(mp==1)?0:(rhs/g*invA)%mp;
        for(ll t=0;t<g;t++){
            ll x=base+t*mp; ll coeff[3];coeff[idx0]=x;coeff[idx1]=y;coeff[idx2]=z;
            ll a=coeff[0],b=coeff[1],c=coeff[2];
            if(!a||!b||!c||a==b||a==c||b==c) continue;
            if(std::gcd(std::gcd(a,b),std::gcd(c,(ll)m))!=1) continue;
            ll val=(a*a%m)*Sxx%m+(b*b%m)*Syy%m+(c*c%m)*Szz%m;
            val=(val+2*a%m*b%m*Sxy%m)%m; val=(val+2*a%m*c%m*Sxz%m)%m; val=(val+2*b%m*c%m*Syz%m)%m;
            if(val!=T2) continue;
            fill(seen.begin(),seen.end(),0); bool ok=true;
            for(auto&p:pts){ll r=(a*p[0]+b*p[1]+c*p[2])%m; if(seen[r]){ok=false;break;} seen[r]=1;}
            if(ok){ return true; }
        }
    }
    return false;
}
int count_corners(const SliceSeq&seq){
    int C=0,K=seq.size();
    for(int k=0;k<K;k++){const Part&s=seq[k]; int L=s.size();
        for(int i=0;i<L;i++){int h=s[i];int ni=(i+1<L)?s[i+1]:0;int nk=(k+1<K&&i<(int)seq[k+1].size())?seq[k+1][i]:0;if(h>ni&&h>nk)C++;}}
    return C;
}
void build_points(const SliceSeq&seq, vector<array<int,3>>&pts){
    pts.clear();
    for(int k=0;k<(int)seq.size();k++){const Part&s=seq[k];for(int i=0;i<(int)s.size();i++)for(int j=0;j<s[i];j++)pts.push_back({i,j,k});}
}
void process(const SliceSeq&seq,int m,vector<Stats>&loc){
    loc[m].total++;
    bool n1=(seq[0][0]>=2)&&(seq[0].size()>=2)&&(seq.size()>=2);
    if(!n1) return;
    loc[m].total_n1++;
    int C=count_corners(seq); int bd=isqrt_int(4*m)-1;
    if(C>bd){
        loc[m].high++;
        vector<array<int,3>> pts; build_points(seq,pts);
        if(has_injection(pts,m)){
            loc[m].high_inj++;
            #pragma omp critical
            {
                found_flag++;
                cout<<"INJ m="<<m<<" pts"; for(auto&p:pts) cout<<" "<<p[0]<<","<<p[1]<<","<<p[2]; cout<<"\n";
            }
        }
    }
}
void gen_sub_bounded(const Part& last,int rem,Part& cur,int idx,int prev,int sum, vector<Part>& out){
    int L=last.size();
    if(idx==L){Part v=cur;while(!v.empty()&&v.back()==0)v.pop_back();if(!v.empty())out.push_back(move(v));return;}
    int mx=min({last[idx],prev,rem-sum});
    for(int x=mx;x>=0;--x){cur.push_back(x);gen_sub_bounded(last,rem,cur,idx+1,x,sum+x,out);cur.pop_back();}
}
void extend(SliceSeq&seq,int tot,vector<Stats>&loc){
    process(seq,tot,loc);
    if(tot>=MAXM) return;
    int rem=MAXM-tot; const Part last=seq.back();
    vector<Part> subs; Part cur;
    gen_sub_bounded(last,rem,cur,0,last[0],0,subs);
    for(auto&sp:subs){int sz=0;for(int x:sp)sz+=x;seq.push_back(sp);extend(seq,tot+sz,loc);seq.pop_back();}
}
vector<Part> roots_by_n(int n){vector<Part> out;Part cur;function<void(int,int)> rec=[&](int rem,int maxp){if(rem==0){out.push_back(cur);return;}int mx=min(rem,maxp);for(int f=mx;f>=1;--f){cur.push_back(f);rec(rem-f,f);cur.pop_back();}};rec(n,n);return out;}
int main(int argc,char**argv){
    MAXM=atoi(argv[1]); stats.assign(MAXM+1,{});
    vector<pair<int,Part>> jobs;
    for(int n=1;n<=MAXM;n++){auto roots=roots_by_n(n);for(auto&p:roots)jobs.push_back({n,p});}
    auto t0=chrono::steady_clock::now();
    #pragma omp parallel
    {
        vector<Stats> loc(MAXM+1);
        #pragma omp for schedule(dynamic,1)
        for(long long j=0;j<(long long)jobs.size();j++){
            SliceSeq seq{jobs[j].second};
            extend(seq,jobs[j].first,loc);
        }
        #pragma omp critical
        for(int m=1;m<=MAXM;m++){stats[m].total+=loc[m].total;stats[m].total_n1+=loc[m].total_n1;stats[m].high+=loc[m].high;stats[m].high_inj+=loc[m].high_inj;}
    }
    vector<ll> mac(MAXM+1);mac[0]=1;
    for(int k=1;k<=MAXM;k++)for(int rep=0;rep<k;rep++)for(int n=k;n<=MAXM;n++)mac[n]+=mac[n-k];
    bool ok=true;
    for(int m=1;m<=MAXM;m++)if(stats[m].total!=mac[m]){cerr<<"MacMahon mismatch m="<<m<<"\n";ok=false;}
    for(int m=4;m<=MAXM;m++)if(stats[m].high_inj!=0){cerr<<"INJECTION FOUND at m="<<m<<"\n";ok=false;}
    auto t1=chrono::steady_clock::now();
    for(int m=4;m<=MAXM;m++) cout<<"m="<<m<<" n1_3="<<stats[m].total_n1<<" bound="<<isqrt_int(4*m)-1<<" high="<<stats[m].high<<" high_inj="<<stats[m].high_inj<<"\n";
    cerr<<"time_seconds="<<chrono::duration<double>(t1-t0).count()<<"\n";
    cout<<"MacMahon_ok="<<(ok?1:0)<<" total_high="<<accumulate(stats.begin(),stats.end(),0LL,[](ll a,const Stats&s){return a+s.high;})<<" total_high_inj="<<accumulate(stats.begin(),stats.end(),0LL,[](ll a,const Stats&s){return a+s.high_inj;})<<"\n";
    if(!ok || found_flag) { cout<<"CORNER BOUND CHECK FAILED\n"; return 1; }
    cout<<"ALL CORNER BOUND CHECKS m<=40 PASSED (no injective high-corner shape)\n";
    return 0;
}

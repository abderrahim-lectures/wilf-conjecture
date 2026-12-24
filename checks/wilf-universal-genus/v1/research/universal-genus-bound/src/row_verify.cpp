// Exact row-by-row verifier for q4/q5/... top-heavy signature files (plain or gzip),
// checking level/profile identities, N4 |L| formula and universal inequality
// g >= 2m-e-1. Uses zlib for .gz and integer arithmetic only.
#include <bits/stdc++.h>
#include <zlib.h>
using namespace std;
int main(int argc,char**argv){
    if(argc<4){cerr<<"usage: row_verify q L file[.gz]\n";return 2;}
    int q=atoi(argv[1]); long long L=atoll(argv[2]); string fn=argv[3];
    gzFile gz=gzopen(fn.c_str(),"rb"); if(!gz){cerr<<"open fail\n";return 2;}
    char buf[1<<20]; string line;
    long long rows=0,bad_identity=0,bad_ug=0,negW=0;
    long long min_slack=LLONG_MAX,max_slack=LLONG_MIN,min_m=LLONG_MAX,max_m=LLONG_MIN;
    long long min_e=LLONG_MAX,max_e=LLONG_MIN,min_rho=LLONG_MAX,max_rho=LLONG_MIN;
    string min_slack_line, min_m_line;
    auto process=[&](const string& line){
        vector<long long> t;
        const char* p=line.c_str();
        while(*p){while(*p==' '||*p=='\t'||*p=='\r')p++; if(!*p)break; char*e; long long v=strtoll(p,&e,10); if(e==p)break; t.push_back(v); p=e;}
        if((int)t.size()<2*q+6) return;
        long long L0=t[0];
        int idx=2*q-2;
        long long n=t[idx],D=t[idx+1],delta=t[idx+2],aq=t[idx+3],pq=t[idx+4],m=t[idx+5],e=t[idx+6],rho=t[idx+7];
        long long sumalpha=0, sump2=0, Dcalc=0, delcalc=0, Lcalc=(long long)q;
        for(int i=1;i<q;i++){ sumalpha+=t[i]; Lcalc+=(long long)(q-i)*t[i]; }
        for(int i=2;i<q;i++){ long long pi=t[q+i-2]; sump2+=pi; Dcalc+=t[i]-pi; }
        for(int i=1;i<=q-2;i++){ delcalc+=(long long)(q-1-i)*t[i]; }
        long long ncalc=t[1]+1+sump2;
        long long ecalc=ncalc+pq;
        long long mcalc=1+sumalpha+aq+pq;
        bool ok = (L0==L && Lcalc==L && n==ncalc && D==Dcalc && delta==delcalc && e==ecalc && m==mcalc && rho>=0 && rho<=m-2);
        if(!ok) bad_identity++;
        long long slack=(long long)(q-2)*m + e + 1 - rho - L;
        if(slack<0) bad_ug++;
        long long W=e*L-( (long long)q*m - rho );
        if(W<0) negW++;
        if(slack<min_slack){min_slack=slack;min_slack_line=line;}
        if(slack>max_slack)max_slack=slack;
        if(m<min_m){min_m=m;min_m_line=line;}
        if(m>max_m)max_m=m;
        if(e<min_e)min_e=e; if(e>max_e)max_e=e;
        if(rho<min_rho)min_rho=rho; if(rho>max_rho)max_rho=rho;
        rows++;
    };
    while(true){
        char* nread=gzgets(gz,buf,sizeof(buf));
        if(!nread) break;
        string chunk(buf);
        if(chunk.size() && chunk.back()=='\n'){ line+=chunk; process(line); line.clear(); }
        else line+=chunk;
    }
    if(!line.empty()){ process(line); }
    gzclose(gz);
    cout<<"rows="<<rows<<" bad_identity="<<bad_identity<<" bad_ug="<<bad_ug
        <<" negW="<<negW<<" min_slack="<<min_slack<<" max_slack="<<max_slack
        <<" m=["<<min_m<<","<<max_m<<"] e=["<<min_e<<","<<max_e<<"] rho=["<<min_rho<<","<<max_rho<<"]\n";
    cout<<"MIN_SLACK_ROW "<<min_slack_line<<"\n";
    cout<<"MIN_M_ROW "<<min_m_line<<"\n";
    return (bad_identity||bad_ug)?1:0;
}

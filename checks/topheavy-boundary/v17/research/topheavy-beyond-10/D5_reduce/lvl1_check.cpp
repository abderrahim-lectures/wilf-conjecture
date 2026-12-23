// Exact level-1 necessary-condition scan for cell (5,38) width-feasible rows.
// For each row, enumerate all subsets of size al1 from [1, rstar]; compute the
// set of residues of level exactly 2 produced by sums of two level-1 primitives
// (level formula exact: lev(p_i+p_j)=2 iff r_i+r_j+rho < m), and require its
// cardinality to equal d2=al2-p2.  Reports rows with no admissible subset.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  ifstream fin(argv[1]); string line; long long rows=0, fail=0, pass=0;
  long long fail_by_al1[10]={0};
  ofstream fout(argv[2]);
  while(getline(fin,line)){
    if(line.empty()) continue;
    stringstream ss(line); vector<int> v; int x; while(ss>>x) v.push_back(x);
    int al1=v[1], al2=v[2], al3=v[3], al4=v[4];
    int p2=v[5], p3=v[6], p4=v[7];
    int aq=v[11], pq=v[12], m=v[13], rho=v[15];
    int rstar=m-1-rho;
    int d2=al2-p2;
    rows++;
    bool ok=false;
    auto check=[&](vector<int>& rs)->bool{
      bool seen[256]={false};
      int cnt=0;
      for(int i=0;i<(int)rs.size();i++) for(int j=i;j<(int)rs.size();j++){
        int s=rs[i]+rs[j];
        if(s+rho < m){
          int r=s%m;
          if(!seen[r]){seen[r]=true;cnt++;}
        }
      }
      return cnt==d2;
    };
    if(al1==0){ ok=(d2==0); }
    else if(al1==1){ for(int a=1;a<=rstar&&!ok;a++){ vector<int> rs={a}; ok=check(rs);} }
    else if(al1==2){ for(int a=1;a<=rstar&&!ok;a++) for(int b=a+1;b<=rstar&&!ok;b++){vector<int> rs={a,b};ok=check(rs);} }
    else if(al1==3){ for(int a=1;a<=rstar&&!ok;a++) for(int b=a+1;b<=rstar&&!ok;b++) for(int c=b+1;c<=rstar&&!ok;c++){vector<int> rs={a,b,c};ok=check(rs);} }
    else { ok=false; }
    if(ok) pass++; else { fail++; fail_by_al1[al1]++; fout<<line<<"\n"; }
  }
  cout<<"rows="<<rows<<" pass="<<pass<<" fail_lvl1="<<fail;
  for(int a=0;a<5;a++) if(fail_by_al1[a]) cout<<" fail_al1_"<<a<<"="<<fail_by_al1[a];
  cout<<"\n";
}

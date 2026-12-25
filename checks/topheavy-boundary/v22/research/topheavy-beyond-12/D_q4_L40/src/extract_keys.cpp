#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  if(argc!=3){ fprintf(stderr,"usage: extract_keys sigfile outkeys\n"); return 2; }
  FILE* f=fopen(argv[1],"r");
  FILE* o=fopen(argv[2],"w");
  unordered_set<unsigned long long> seen;
  seen.reserve(200000);
  vector<array<int,6>> keys;
  int v[20];
  while(true){
    int got=0; char line[512]; if(!fgets(line,sizeof(line),f)) break;
    // parse ints fast
    char*p=line;
    while(*p){ while(*p==' '||*p=='\n') p++; if(!*p) break; int x=0; bool neg=false; if(*p=='-'){neg=true;p++;} while(*p>='0'&&*p<='9'){x=x*10+(*p-'0');p++;} v[got++]=neg?-x:x; if(got>=20) break; }
    if(got<16) continue;
    int a1=v[1],a2=v[2],a3=v[3],p2=v[4],p3=v[5],aq=v[9];
    unsigned long long code = a1; code=code*256+a2; code=code*256+a3; code=code*256+p2; code=code*256+p3; code=code*256+aq;
    if(seen.insert(code).second){ keys.push_back({a1,a2,a3,p2,p3,aq}); }
  }
  for(auto&k:keys){
    fprintf(o,"{\"alpha\":[%d,%d,%d],\"p\":[%d,%d,%d],\"aq\":%d}\n",k[0],k[1],k[2],k[0]+1,k[3],k[4],k[5]);
  }
  fclose(f); fclose(o);
  printf("distinct_keys=%zu\n",keys.size());
  return 0;
}

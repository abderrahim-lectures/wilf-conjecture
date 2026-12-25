#include <bits/stdc++.h>
using namespace std;
static unsigned long long code7(int a1,int a2,int a3,int p1,int p2,int p3,int aq){
  unsigned long long c=a1; c=c*256+a2; c=c*256+a3; c=c*256+p1; c=c*256+p2; c=c*256+p3; c=c*256+aq; return c;
}
int main(int argc,char**argv){
  if(argc!=5){ fprintf(stderr,"usage: filter_surv_fast q sigfile keyfile outfile\n"); return 2; }
  int q=atoi(argv[1]);
  FILE* ks=fopen(argv[3],"r");
  unordered_set<unsigned long long> keys; keys.reserve(200000);
  char kb[512];
  while(fgets(kb,sizeof(kb),ks)){
    int a1,a2,a3,p1,p2,p3,aq;
    char* pa=strstr(kb,"\"alpha\":[");
    if(!pa) continue;
    if(sscanf(pa,"\"alpha\":[%d,%d,%d],\"p\":[%d,%d,%d],\"aq\":%d",&a1,&a2,&a3,&p1,&p2,&p3,&aq)!=7){ fprintf(stderr,"bad key line %s\n",kb); return 2; }
    keys.insert(code7(a1,a2,a3,p1,p2,p3,aq));
  }
  fclose(ks);
  FILE* in=fopen(argv[2],"r"); FILE* out=fopen(argv[4],"w");
  long long total=0, kept=0; char line[512];
  while(fgets(line,sizeof(line),in)){
    int v[20], got=0; char*p=line;
    while(*p){ while(*p==' '||*p=='\n') p++; if(!*p) break; int x=0; bool neg=false; if(*p=='-'){neg=true;p++;} while(*p>='0'&&*p<='9'){x=x*10+(*p-'0');p++;} if(got<20) v[got++]=neg?-x:x; }
    if(got<2*q+6) continue;
    total++;
    unsigned long long c=code7(v[1],v[2],v[3],v[1]+1,v[4],v[5],v[9]);
    if(keys.count(c)){ fputs(line,out); kept++; }
  }
  fclose(in); fclose(out);
  printf("q=%d rows_total=%lld rows_kept=%lld keys=%zu\n",q,total,kept,keys.size());
  return 0;
}

// Fast exact row validator + survivor-key filter for q=4 signature lists.
// Reads signature rows from stdin; validates every q=4 identity from
// definitions; writes filtered lp_surv rows for keys in survkeys jsonl.
#include <bits/stdc++.h>
using namespace std;
struct Key128 { unsigned long long hi, lo; bool operator==(const Key128&o)const{return hi==o.hi&&lo==o.lo;} };
struct H128 { size_t operator()(const Key128&k)const{ return (size_t)(k.hi*1000003ULL ^ (k.lo*2654435761ULL)); } };
static Key128 pack7(int a,int b,int c,int d,int e,int f,int g){
  unsigned __int128 x=0;
  for(int v : {a,b,c,d,e,f,g}) x = x*4096 + (unsigned)v;
  return Key128{(unsigned long long)(x>>64), (unsigned long long)x};
}
int main(int argc,char**argv){
  if(argc!=3){ fprintf(stderr,"usage: verify_scan survkeys.jsonl out_lp_surv_tmp\n"); return 2; }
  FILE* ks=fopen(argv[1],"r");
  unordered_set<Key128,H128> surv; surv.reserve(4096);
  char kb[512];
  while(fgets(kb,sizeof(kb),ks)){
    int a1,a2,a3,p1,p2,p3,aq;
    char* pa=strstr(kb,"\"alpha\":[");
    if(!pa) continue;
    if(sscanf(pa,"\"alpha\":[%d,%d,%d],\"p\":[%d,%d,%d],\"aq\":%d",&a1,&a2,&a3,&p1,&p2,&p3,&aq)!=7){ fprintf(stderr,"bad key line\n"); return 2; }
    surv.insert(pack7(a1,a2,a3,p1,p2,p3,aq));
  }
  fclose(ks);
  FILE* out=fopen(argv[2],"w");
  char line[512];
  long long rows=0, kept=0, bad=0;
  unordered_set<Key128,H128> keys; keys.reserve(200000);
  while(fgets(line,sizeof(line),stdin)){
    long long v[20]; int got=0; char*p=line;
    while(*p){ while(*p==' '||*p=='\n') p++; if(!*p) break; long long x=0; bool neg=false; if(*p=='-'){neg=true;p++;} while(*p>='0'&&*p<='9'){x=x*10+(*p-'0');p++;} if(got<20) v[got++]=neg?-x:x; }
    if(got==0) continue;
    rows++;
    if(got!=16){ bad++; if(bad<5) fprintf(stderr,"bad len row %lld\n",rows); continue; }
    long long L0=v[0],a1=v[1],a2=v[2],a3=v[3],p2=v[4],p3=v[5],n=v[6],D=v[7],delta=v[8],aq=v[9],pq=v[10],m=v[11],e=v[12],rho=v[13],z1=v[14],z2=v[15];
    bool ok=true;
    if(z1||z2) ok=false;
    long long p1=a1+1;
    if(n!=p1+p2+p3) ok=false;
    long long H=1+a1+a2+a3;
    if(D!=H-n) ok=false;
    if(delta!=2*a1+a2) ok=false;
    if(m!=H+aq+pq) ok=false;
    if(e!=n+pq) ok=false;
    if(L0!=4+3*a1+2*a2+a3) ok=false;
    if(!(0<=rho && rho<=m-2)) ok=false;
    if(a1>m-1-rho) ok=false;
    long long c=4*m-rho;
    long long W0=n*L0-4*(m-pq)+rho;
    long long W=e*L0-c;
    if(W!=W0+pq*(L0-4)) ok=false;
    if(!ok){ bad++; if(bad<5) fprintf(stderr,"bad row %lld\n",rows); continue; }
    Key128 k=pack7(a1,a2,a3,p1,p2,p3,aq);
    keys.insert(k);
    if(surv.count(k)){ fputs(line,out); kept++; }
  }
  fclose(out);
  printf("VERIFY_SCAN rows=%lld distinct_keys=%zu rows_kept=%lld bad=%lld\n",rows,keys.size(),kept,bad);
  return bad==0 ? 0 : 1;
}

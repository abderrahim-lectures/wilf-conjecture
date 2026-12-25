#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int x,y,z; } Pt;

int main(int argc, char** argv){
    FILE* f=fopen(argv[1],"r");
    if(!f){perror("open");return 1;}
    char line[65536];
    long shapes=0, found=0;
    while(fgets(line,sizeof line,f)){
        char* toks[128]; int nt=0;
        char* tok=strtok(line," \t\r\n");
        while(tok && nt<128){ toks[nt++]=tok; tok=strtok(NULL," \t\r\n"); }
        if(nt<6) continue;
        int m=atoi(toks[0]),D=atoi(toks[1]),nc=atoi(toks[2]),nV=atoi(toks[3]),vm=atoi(toks[4]),len=atoi(toks[5]);
        Pt X[64];
        for(int i=0;i<len;i++){
            int a,b,c; sscanf(toks[6+i],"%d,%d,%d",&a,&b,&c);
            X[i]=(Pt){a,b,c};
        }
        int nd=0; int dx[4096],dy[4096],dz[4096];
        for(int i=0;i<len;i++) for(int j=i+1;j<len;j++){
            dx[nd]=X[i].x-X[j].x; dy[nd]=X[i].y-X[j].y; dz[nd]=X[i].z-X[j].z; nd++;
        }
        uint64_t full = (m==64)?~0ULL:((1ULL<<m)-1);
        static uint64_t mask[64][64];
        for(int d=0;d<m;d++) for(int R=0;R<m;R++){
            uint64_t mk=0;
            for(int c=0;c<m;c++) if(((long)d*c + R)%m==0) mk |= 1ULL<<c;
            mask[d][R]=mk;
        }
        int okany=0; int A=-1,B=-1,Cc=-1;
        // quick precompute dmods
        for(int a=0;a<m && !okany;a++) for(int b=0;b<m && !okany;b++){
            uint64_t bad=0; int ok=1;
            for(int k=0;k<nd;k++){
                int xm=((dx[k]%m)+m)%m, ym=((dy[k]%m)+m)%m, zm=((dz[k]%m)+m)%m;
                int R=( (long)xm*a + (long)ym*b ) % m;
                if(zm==0){ if(R==0){ok=0;break;} }
                else { bad |= mask[zm][R]; if(bad==full){ok=0;break;} }
            }
            if(ok){
                for(int c=0;c<m;c++) if(!(bad>>c&1)){ okany=1; A=a;B=b;Cc=c; break; }
            }
        }
        shapes++;
        if(okany){
            found++;
            printf("INJECTIVE m=%d D=%d nc=%d nV=%d vm=%d abc=(%d,%d,%d) X=",m,D,nc,nV,vm,A,B,Cc);
            for(int i=0;i<len;i++) printf("(%d,%d,%d)",X[i].x,X[i].y,X[i].z);
            printf("\n");
        }
    }
    fprintf(stderr,"checked %ld shapes, found %ld injective\n",shapes,found);
    return 0;
}

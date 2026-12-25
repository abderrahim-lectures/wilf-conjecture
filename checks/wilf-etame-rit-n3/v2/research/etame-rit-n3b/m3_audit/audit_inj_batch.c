#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
/* Batch exact injection checker for 3-variable residue maps mod m up to 63.
Input: N; then N records:
  m npts lo hi
  i j k  (npts lines)
For each record, test every modulus M in [lo,hi] for existence of (a,b,c)
injective on the point set.  Prints count of any-injective records and total
records; exit 0 if none injective, 2 if some injective.
*/
typedef struct { int m,n,lo,hi; int pts[64][3]; } Rec;

static uint64_t masks[64][64][64]; /* [M][d2][R] bitmask over c (M<=63) */

static void build_masks(int M){
    for(int d2=0; d2<M; ++d2){
        for(int R=0; R<M; ++R){
            uint64_t mk=0;
            for(int c=0;c<M;++c){
                if(((R + d2*c)%M+M)%M==0) mk |= (1ULL<<c);
            }
            masks[M][d2][R]=mk;
        }
    }
}

static int has_inj(const Rec*sh, int M){
    int n=sh->n;
    static int diffs[64*64][3]; static int nd=0; /* per call */
    nd=0;
    for(int p=0;p<n;++p) for(int q=0;q<p;++q){
        int dx=sh->pts[p][0]-sh->pts[q][0];
        int dy=sh->pts[p][1]-sh->pts[q][1];
        int dz=sh->pts[p][2]-sh->pts[q][2];
        dx%=M; if(dx<0)dx+=M; dy%=M; if(dy<0)dy+=M; dz%=M; if(dz<0)dz+=M;
        if(dx||dy||dz){
            int dup=0;
            for(int t=0;t<nd;++t) if(diffs[t][0]==dx&&diffs[t][1]==dy&&diffs[t][2]==dz){dup=1;break;}
            if(!dup){ diffs[nd][0]=dx; diffs[nd][1]=dy; diffs[nd][2]=dz; nd++; }
        }
    }
    uint64_t full = (M==64)?~0ULL:((1ULL<<M)-1);
    for(int a=0;a<M;++a){
        for(int b=0;b<M;++b){
            uint64_t bad=0; int ok=1;
            for(int t=0;t<nd;++t){
                int R=(int)(((long long)diffs[t][0]*a+(long long)diffs[t][1]*b)%M);
                int d2=diffs[t][2];
                if(d2==0){ if(R==0){ok=0;break;} }
                else {
                    bad |= masks[M][d2][R];
                    if((bad & full)==full){ok=0;break;}
                }
            }
            if(ok){
                uint64_t free = (~bad) & full;
                if(free) return 1;
            }
        }
    }
    return 0;
}

int main(void){
    int N; if(scanf("%d",&N)!=1) return 1;
    for(int M=1;M<64;++M) build_masks(M);
    int any=0;
    for(int idx=0; idx<N; ++idx){
        Rec sh; if(scanf("%d %d %d %d",&sh.m,&sh.n,&sh.lo,&sh.hi)!=4) return 1;
        for(int p=0;p<sh.n;++p) scanf("%d %d %d",&sh.pts[p][0],&sh.pts[p][1],&sh.pts[p][2]);
        int found=0;
        for(int M=sh.lo; M<=sh.hi && !found; ++M){
            if(M>=64){ fprintf(stderr,"M too big\n"); return 1; }
            if(has_inj(&sh,M)) found=1;
        }
        if(found){ any++; if(any<=5) fprintf(stderr,"INJECTIVE at record %d m=%d\n",idx,sh.m); }
    }
    printf("records=%d any_injective=%d\n",N,any);
    return any? 2:0;
}

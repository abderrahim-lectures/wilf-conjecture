#include <bits/stdc++.h>
using namespace std;
int main(){
  for(int m=21;m<=120;m+=3){
    int u=m/3, v=2*u;
    for(int rho=0;rho<m-1;rho++){
      int rstar=m-1-rho;
      vector<int> delta(m,0);
      for(int r=1;r<m;r++) delta[r]=(r>rstar);
      for(int x=1;x<u;x++){
        int cyc[3]={x,x+u,x+2*u};
        // test all values equal 0..6, Au,Av 1..6 only for locD==3 candidates quickly
        for(int Au=1;Au<=6;Au++) for(int Av=1;Av<=6;Av++){
          for(int a=0;a<=6;a++) for(int b=a;b<=6;b++) for(int c=b;c<=6;c++){
            int vals[3]={a,b,c};
            int dloc[3]={0,0,0};
            for(int i=0;i<3;i++) dloc[i]=vals[i];
            // only residues in cycle map index
            auto dval=[&](int r)->int{
              r%=m; if(r<0)r+=m;
              for(int i=0;i<3;i++) if(cyc[i]==r) return dloc[i];
              return -999999;
            };
            bool ok=true;
            for(int pos=0;pos<3&&ok;pos++){
              int j=cyc[pos], dj=dloc[pos];
              int tu=(j+u)%m; if(tu==0) continue; // residue 0 not in cycle? skip? actually source inequality to 0 ignored
              int eps_u=(j+u>=m);
              int etu=delta[u]+delta[j]-delta[tu]-eps_u;
              int dtu=dval(tu);
              if(dtu!=-999999 && dtu < dj - Au + etu){ok=false;break;}
              int tv=(j+v)%m;
              if(tv==0) continue;
              int eps_v=(j+v>=m);
              int etv=delta[v]+delta[j]-delta[tv]-eps_v;
              int dtv=dval(tv);
              if(dtv!=-999999 && dtv < dj - Av + etv){ok=false;break;}
            }
            if(!ok) continue;
            int locD=0;
            for(int pos=0;pos<3;pos++){
              int r=cyc[pos];
              int ju=(r-u+m)%m;
              int eps_u=(ju+u>=m);
              int etu=delta[u]+delta[ju]-delta[r]-eps_u;
              int rv=dval(ju);
              bool dec=false;
              if(rv!=-999999 && dloc[pos]-rv==etu-Au) dec=true;
              int jv=(r-v+2*m)%m;
              int eps_v=(jv+v>=m);
              int etv=delta[v]+delta[jv]-delta[r]-eps_v;
              int rvv=dval(jv);
              if(rvv!=-999999 && dloc[pos]-rvv==etv-Av) dec=true;
              if(dec) locD++;
            }
            if(locD==3){ printf("FOUND m=%d rho=%d x=%d Au=%d Av=%d vals=%d,%d,%d\n",m,rho,x,Au,Av,a,b,c); return 0;}
          }
        }
      }
    }
  }
  printf("none\n");
}

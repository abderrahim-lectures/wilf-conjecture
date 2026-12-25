#include <bits/stdc++.h>
using namespace std;
using i64=long long;
static inline long long invmod(long long a,long long mod){
    long long b=mod,u=1,v=0;
    while(b){ long long t=a/b; a-=t*b; swap(a,b); u-=t*v; swap(u,v); }
    u%=mod; if(u<0)u+=mod; return u;
}
struct DInfo { int dx,dy,dz,g,mod2; long long inv; };
int main(int argc,char**argv){
    if(argc<4) return 2;
    int p[3]={atoi(argv[1]),atoi(argv[2]),atoi(argv[3])};
    int m=4*p[0]*p[1]*p[2];
    vector<array<int,3>> pts; pts.reserve(m);
    for(int t=0;t<4;t++){
        int sh[3]={0,0,0}; if(t>0) sh[t-1]=p[t-1];
        for(int i=0;i<p[0];i++)for(int j=0;j<p[1];j++)for(int k=0;k<p[2];k++)
            pts.push_back({i+sh[0],j+sh[1],k+sh[2]});
    }
    long long B1=4*p[1]+2, B2=4*p[2]+2;
    auto key_of=[&](int x,int y,int z)->long long{
        long long ox=x+2*p[0], oy=y+2*p[1], oz=z+2*p[2];
        return (ox*B1+oy)*B2+oz;
    };
    unordered_set<long long> seen; seen.reserve((size_t)m*20);
    vector<DInfo> dz0,dzn;
    for(int u=0;u<m;u++) for(int v=u+1;v<m;v++){
        int x=pts[u][0]-pts[v][0], y=pts[u][1]-pts[v][1], z=pts[u][2]-pts[v][2];
        bool flip; if(x)flip=x<0; else if(y)flip=y<0; else flip=z<0;
        if(flip){x=-x;y=-y;z=-z;}
        long long key=key_of(x,y,z);
        if(!seen.insert(key).second) continue;
        if(z==0){
            int dy=y%m; if(dy<0)dy+=m; int g=std::gcd(dy,m); int mod2=m/g; long long inv=(mod2>1?invmod((dy/g)%mod2,mod2):0);
            dz0.push_back({x,y,0,g,mod2,inv});
        } else {
            int dz=z%m; if(dz<0)dz+=m; int g=std::gcd(dz,m); int mod2=m/g; long long inv=(mod2>1?invmod((dz/g)%mod2,mod2):0);
            dzn.push_back({x,y,z,g,mod2,inv});
        }
    }
    auto allowed_axis=[&](int c,int pt){ if(c%m==0)return false; for(int k=1;k<=2*pt-1;k++) if((long long)c*k%m==0)return false; return true;};
    vector<unsigned char> base_b(m),base_c(m);
    int base_c_count=0;
    for(int b=0;b<m;b++) base_b[b]=allowed_axis(b,p[1]);
    for(int c=0;c<m;c++){base_c[c]=allowed_axis(c,p[2]); if(base_c[c])base_c_count++;}
    vector<int> divs;
    for(int d=1;d*d<=m;d++) if(m%d==0){divs.push_back(d); if(d*d!=m)divs.push_back(m/d);} sort(divs.begin(),divs.end());
    long long checked_pairs=0, marked_total=0;
    vector<unsigned char> badb(m),badc(m);
    for(int a: divs){
        if(a==m || !allowed_axis(a,p[0])) continue;
        fill(badb.begin(),badb.end(),0);
        for(auto &df: dz0){
            long long R=-((long long)a*df.dx)%m; R%=m; if(R<0)R+=m;
            if(R%df.g) continue;
            if(df.mod2==1){ fill(badb.begin(),badb.end(),1); break; }
            long long b0=((R/df.g)%df.mod2)*df.inv%df.mod2;
            for(int t=0;t<df.g;t++){int bb=(int)(b0+(long long)t*df.mod2); if(bb>=m)bb-=m; badb[bb]=1;}
        }
        for(int b=0;b<m;b++) if(base_b[b]&&!badb[b]){
            checked_pairs++;
            fill(badc.begin(),badc.end(),0);
            int remaining=base_c_count;
            for(auto &df: dzn){
                long long R=-((long long)a*df.dx+(long long)b*df.dy)%m; R%=m; if(R<0)R+=m;
                if(R%df.g) continue;
                if(df.mod2==1){
                    for(int c=0;c<m;c++) if(base_c[c]&&!badc[c]){badc[c]=1;remaining--;}
                    if(remaining==0)break; continue;
                }
                long long c0=((R/df.g)%df.mod2)*df.inv%df.mod2;
                for(int t=0;t<df.g;t++){
                    int cc=(int)(c0+(long long)t*df.mod2); if(cc>=m)cc-=m;
                    if(!badc[cc]){ badc[cc]=1; if(base_c[cc]){remaining--; marked_total++;} }
                }
                if(remaining==0)break;
            }
            if(remaining>0){
                for(int c=0;c<m;c++) if(base_c[c]&&!badc[c]){
                    cout<<"FOUND "<<a<<" "<<b<<" "<<c<<" m="<<m<<" diffs="<<(dz0.size()+dzn.size())<<" pairs="<<checked_pairs<<"\n";
                    return 0;
                }
            }
        }
    }
    cout<<"NONE m="<<m<<" diffs="<<(dz0.size()+dzn.size())<<" pairs="<<checked_pairs<<"\n";
    return 1;
}

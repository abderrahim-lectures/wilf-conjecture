#include <bits/stdc++.h>
using namespace std;
struct V{int x,y,z;};
static inline long long vol(int x,int y,int z){return 1LL*(x+1)*(y+1)*(z+1);}
static inline bool leq(const V&a,const V&b){return a.x<=b.x&&a.y<=b.y&&a.z<=b.z;}
static inline bool keyless(const array<int,3>&a,const array<int,3>&b){return a<b;}
static bool contains(const vector<array<int,3>>& pts, int x,int y,int z){
    array<int,3> t{x,y,z};
    return binary_search(pts.begin(),pts.end(),t);
}
int main(int argc,char**argv){
    int N=argc>1?atoi(argv[1]):60;
    vector<V> cand;
    for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++){
        long long v=vol(a,b,c);
        if(v<=N && v>=2) cand.push_back({a,b,c});
    }
    long long total=0, full=0, evenfull=0, boxle=0, greedy_ruled=0, unresolved=0;
    for(int i=0;i<(int)cand.size();i++)for(int j=i+1;j<(int)cand.size();j++){
        V A=cand[i], B=cand[j];
        if(leq(A,B)||leq(B,A)) continue;
        long long va=vol(A.x,A.y,A.z), vb=vol(B.x,B.y,B.z);
        V AB={min(A.x,B.x),min(A.y,B.y),min(A.z,B.z)};
        long long vab=vol(AB.x,AB.y,AB.z);
        if(va+vb-vab>N) continue;
        for(int k=j+1;k<(int)cand.size();k++){
            V Cc=cand[k];
            if(leq(A,Cc)||leq(Cc,A)||leq(B,Cc)||leq(Cc,B)) continue;
            long long vc=vol(Cc.x,Cc.y,Cc.z);
            V AC={min(A.x,Cc.x),min(A.y,Cc.y),min(A.z,Cc.z)};
            V BC={min(B.x,Cc.x),min(B.y,Cc.y),min(B.z,Cc.z)};
            long long vac=vol(AC.x,AC.y,AC.z), vbc=vol(BC.x,BC.y,BC.z);
            V ABC={min(AB.x,Cc.x),min(AB.y,Cc.y),min(AB.z,Cc.z)};
            long long m=va+vb+vc-vab-vac-vbc+vol(ABC.x,ABC.y,ABC.z);
            if(m>N) continue;
            total++;
            if(max({A.x,B.x,Cc.x})<1||max({A.y,B.y,Cc.y})<1||max({A.z,B.z,Cc.z})<1) continue;
            full++;
            if(m%2) continue;
            evenfull++;
            long long th=(m-4)/2;
            long long mx=max({va-2,vb-2,vc-2});
            if(mx>th) continue; // box matching already strictly beats threshold
            boxle++;
            V W[3]={A,B,Cc};
            // build X = union of three boxes
            vector<array<int,3>> X;
            X.reserve(3*m+10);
            for(int t=0;t<3;t++){
                for(int x=0;x<=W[t].x;x++)for(int y=0;y<=W[t].y;y++)for(int z=0;z<=W[t].z;z++)
                    X.push_back({x,y,z});
            }
            sort(X.begin(),X.end()); X.erase(unique(X.begin(),X.end()),X.end());
            if((long long)X.size()!=m){ cerr<<"size mismatch\n"; return 2; }
            vector<array<int,3>> verts;
            for(auto &u:X){
                if(u[0]==0&&u[1]==0&&u[2]==0) continue;
                bool isw=false;
                for(int t=0;t<3;t++) if(u[0]==W[t].x&&u[1]==W[t].y&&u[2]==W[t].z) isw=true;
                if(!isw) verts.push_back(u);
            }
            int nv=verts.size();
            vector<char> loop(nv,0);
            int Lcnt=0;
            for(int u=0;u<nv;u++){
                if(contains(X,2*verts[u][0],2*verts[u][1],2*verts[u][2])){loop[u]=1;Lcnt++;}
            }
            vector<pair<int,int>> e2,e1;
            for(int u=0;u<nv;u++)for(int v=u+1;v<nv;v++){
                if(contains(X,verts[u][0]+verts[v][0],verts[u][1]+verts[v][1],verts[u][2]+verts[v][2])){
                    int w=(loop[u]?0:1)+(loop[v]?0:1);
                    if(w==2)e2.push_back({u,v}); else if(w==1)e1.push_back({u,v});
                }
            }
            // greedy: all weight-2 edges first, then weight-1 edges
            vector<char> used(nv,0); int val=0;
            for(auto &e:e2) if(!used[e.first]&&!used[e.second]){used[e.first]=used[e.second]=1;val+=2;}
            for(auto &e:e1) if(!used[e.first]&&!used[e.second]){used[e.first]=used[e.second]=1;val+=1;}
            int need=(int)th - Lcnt;
            if(val>need){ greedy_ruled++; continue; }
            unresolved++;
            cout<<"U "<<m<<" "<<Lcnt<<" "<<th<<" "<<val<<" "<<A.x<<" "<<A.y<<" "<<A.z<<" "<<B.x<<" "<<B.y<<" "<<B.z<<" "<<Cc.x<<" "<<Cc.y<<" "<<Cc.z<<"\n";
        }
    }
    cerr<<"STATS N="<<N<<" cand="<<cand.size()<<" total_c3="<<total<<" full="<<full<<" even="<<evenfull<<" boxle="<<boxle<<" greedy_ruled="<<greedy_ruled<<" unresolved="<<unresolved<<"\n";
    return 0;
}

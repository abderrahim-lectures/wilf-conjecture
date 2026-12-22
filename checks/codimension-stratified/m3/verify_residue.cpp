#include <bits/stdc++.h>
using namespace std;
using i128=__int128_t;
struct Rat{ i128 n,d; }; // d>0
int cmp(Rat a,Rat b){ i128 l=a.n*b.d, r=b.n*a.d; return (l>r)-(l<r); }

struct LP2D {
    int n; vector<array<long long,2>> A; vector<long long> B;
    // maximize c0 x + c1 y
    // returns status 0 infeasible, 1 opt, 2 unbounded, value in out (Rat)
    int solve(long long c0,long long c1, Rat &out){
        bool have=false; Rat best{0,1};
        for(int i=0;i<n;i++){
            for(int j=i+1;j<n;j++){
                long long a1=A[i][0],b1=A[i][1],r1=B[i];
                long long a2=A[j][0],b2=A[j][1],r2=B[j];
                long long det=a1*b2-a2*b1;
                if(det==0) continue;
                i128 xn=(i128)r1*b2-(i128)r2*b1;
                i128 yn=(i128)a1*r2-(i128)a2*r1;
                i128 den=det;
                if(den<0){den=-den;xn=-xn;yn=-yn;}
                bool ok=true;
                for(int k=0;k<n;k++){
                    i128 lhs=(i128)A[k][0]*xn+(i128)A[k][1]*yn;
                    i128 rhs=(i128)B[k]*den;
                    if(lhs>rhs){ok=false;break;}
                }
                if(!ok) continue;
                Rat val{ (i128)c0*xn+(i128)c1*yn, den };
                if(!have || cmp(val,best)>0){ best=val; have=true; }
            }
        }
        if(!have) return 0; // infeasible (pointed domain)
        // check unbounded rays
        vector<array<long long,2>> dirs={{1,0},{-1,0},{0,1},{0,-1}};
        for(int i=0;i<n;i++){
            long long a=A[i][0], b=A[i][1];
            dirs.push_back({b,-a}); dirs.push_back({-b,a});
        }
        for(auto d:dirs){
            if(d[0]==0&&d[1]==0) continue;
            bool ok=true;
            for(int k=0;k<n;k++){
                i128 lhs=(i128)A[k][0]*d[0]+(i128)A[k][1]*d[1];
                if(lhs>0){ok=false;break;}
            }
            if(ok){
                i128 obj=(i128)c0*d[0]+(i128)c1*d[1];
                if(obj>0) return 2;
            }
        }
        out=best; return 1;
    }
};

int main(int argc,char**argv){
    int D=atoi(argv[1]);
    string fname=string("cells_D")+to_string(D)+".txt";
    ifstream fin(fname);
    string line;
    int P; vector<int> Er; int DeltaE;
    if(D==4){P=6; DeltaE=3; Er={0,0,0,1,1,1};} // E4(r)
    else if(D==5){P=1; DeltaE=1; Er={-3};} // E5(Q)=Q-3 linear lower target
    else if(D==6){P=12; DeltaE=12; int f[12]={-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2}; Er.resize(12); for(int r=0;r<12;r++) Er[r]=r+f[r];}
    else if(D==7){P=3; DeltaE=3; Er={0,0,0};}
    long long cases=0, bad=0, unbounded=0; long double maxratio=-1e30;
    while(getline(fin,line)){
        if(line.empty()) continue;
        // extract integers
        vector<long long> nums;
        long long cur=0; bool innum=false, neg=false;
        for(char ch: line){
            if(ch=='-'){ neg=true; }
            else if(isdigit(ch)){ cur=cur*10+(ch-'0'); innum=true; }
            else { if(innum){ nums.push_back(neg?-cur:cur); cur=0; innum=false; neg=false;} else neg=false; }
        }
        if(innum) nums.push_back(neg?-cur:cur);
        if((int)nums.size()!=3*D) { cerr<<"parse error "<<nums.size()<<endl; return 1; }
        vector<pair<int,int>> W(D); vector<int> e(D);
        for(int i=0;i<D;i++){ W[i]={nums[2*i],nums[2*i+1]}; }
        for(int i=0;i<D;i++){ e[i]=nums[2*D+i]; }
        long long A=0,B=0,SE=0;
        for(int i=0;i<D;i++){A+=W[i].first;B+=W[i].second;SE+=e[i];}
        for(int w0=0; w0<D; ++w0){
            int a0=W[w0].first, b0=W[w0].second, e0=e[w0];
            for(int j0=0;j0<P;j0++) for(int k0=0;k0<P;k0++){
                long long Q0=(long long)a0*j0+(long long)b0*k0+e0;
                long long r=((Q0%P)+P)%P;
                long long q1=(Q0-r)/P;
                // Q = P*(a0 x+b0 y+q1)+r ; T=a0 x+b0 y+q1
                // target DQ-E_D(Q) = (D*P-DeltaE)*T + D*r - Er[r]
                // LHS = P*(A x+B y) + A j0+B k0+SE
                // F = target - LHS >=0
                long long cx = (long long)(D*P-DeltaE)*a0 - (long long)P*A;
                long long cy = (long long)(D*P-DeltaE)*b0 - (long long)P*B;
                long long c0 = (long long)(D*P-DeltaE)*q1 + (long long)D*r - Er[r] - ((long long)A*j0+(long long)B*k0+SE);
                // Domain constraints in x,y:
                LP2D lp;
                auto add=[&](long long a,long long b,long long c){
                    long long g=std::gcd(llabs(a),llabs(b));
                    if(g>1){
                        // floor division c/g
                        long long cc;
                        if(c>=0) cc=c/g;
                        else cc=- ((-c + g -1)/g);
                        a/=g; b/=g; c=cc;
                    } else if(g==0){
                        // constant constraint 0<=c; if c<0 infeasible marker
                        if(c<0){ a=0;b=0;c=c; }
                    }
                    lp.A.push_back({a,b}); lp.B.push_back(c);
                };
                // j=P x+j0>=1 => -P x <= j0-1
                add(-P,0,j0-1);
                add(0,-P,k0-1);
                // Q = P*(a0 x+b0 y+q1)+r >= 4
                // -P a0 x -P b0 y <= P*q1 + r - 4
                add(-(long long)P*a0, -(long long)P*b0, (long long)P*q1 + r - 4);
                for(int v=0;v<D;v++){
                    int av=W[v].first,bv=W[v].second;
                    // L_v = P(av x+bv y)+ av j0+bv k0+e_v >=2
                    // -P av x -P bv y <= av j0+bv k0+e_v-2
                    add(-(long long)P*av, -(long long)P*bv, (long long)av*j0+(long long)bv*k0+e[v]-2);
                    if(v!=w0){
                        // Q-Qv = P((a0-av)x+(b0-bv)y)+(a0-av)j0+(b0-bv)k0+e0-ev >=0
                        // -P(a0-av)x -P(b0-bv)y <= (a0-av)j0+(b0-bv)k0+e0-ev
                        add(-(long long)P*(a0-av), -(long long)P*(b0-bv), (long long)(a0-av)*j0+(long long)(b0-bv)*k0+e0-e[v]);
                    }
                }
                lp.n=lp.A.size();
                // we want F>=0; maximize -F = (-cx,-cy) x + (-cy? ) y, constant -c0
                Rat val;
                int st=lp.solve(-cx,-cy,val);
                cases++;
                if(st==2){ bad++; unbounded++; continue; }
                if(st==1){
                    // max(-F)=val + (-c0) = (val.n - c0*val.d)/val.d
                    i128 num = val.n - (i128)c0*val.d; // max(-F) = num/val.d
                    long double m=(long double)num/(long double)val.d;
                    if(m>maxratio) maxratio=m;
                    if(num>0){ // exact: some vertex has F<0
                        bad++;
                        if(bad<=5) cout<<"BAD D="<<D<<" W="<<w0<<" e.g. r="<<r<<" max(-F)="<<(double)m<<"\n";
                    }
                }
            }
        }
    }
    cout<<"D="<<D<<" cases="<<cases<<" bad="<<bad<<" unbounded="<<unbounded<<" max(-F)="<<(double)maxratio<<"\n";
    if(bad>0 || unbounded>0){ cout<<"RESIDUE CHECK FAILED D="<<D<<"\n"; return 1; }
    cout<<"RESIDUE CHECK PASSED D="<<D<<"\n";
    return 0;
}

#include <bits/stdc++.h>
using namespace std;
int m,q; long long cnt=0; int x[20];
bool ok_partial(int i){
    // check inequalities involving x[1..i]
    for(int a=1;a<=i;a++) for(int b=a;b<=i;b++){
        int s=a+b;
        if(s<=i){ if(x[a]+x[b] < x[s]) return false; }
        else if(s>=m){ int k=s-m; if(k>=1 && k<=i){ if(x[a]+x[b]+1 < x[k]) return false; } }
    }
    return true;
}
void rec(int i){
    if(i==m){ if(*max_element(x+1,x+m)==q) cnt++; return; }
    for(int v=1;v<=q;v++){ x[i]=v; if(ok_partial(i)) rec(i+1); }
    x[i]=0;
}
int main(int argc,char**argv){ m=atoi(argv[1]); q=atoi(argv[2]); rec(1); cout<<"m="<<m<<" q="<<q<<" count="<<cnt<<"\n"; }

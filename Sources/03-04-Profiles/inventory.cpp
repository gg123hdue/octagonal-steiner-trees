// Exact nonnegative equilibria of signed octagonal triangulations.
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Z=long long;
using Wide=__int128_t;
struct K {
    Z a,b;
    K(Wide x=0,Wide y=0){
        constexpr Z lim=Z(1)<<55;
        assert(-lim<x&&x<lim&&-lim<y&&y<lim);
        a=Z(x);b=Z(y);
    }
    K operator-()const{return {-a,-b};}
    K operator+(K y)const{return {a+y.a,b+y.b};}
    K operator-(K y)const{return {a-y.a,b-y.b};}
    K operator*(K y)const{return {Wide(a)*y.a+Wide(2)*b*y.b,Wide(a)*y.b+Wide(b)*y.a};}
    K operator/(Z d)const{assert(a%d==0&&b%d==0);return {a/d,b/d};}
    int sign()const{
        if(a==0)return (b>0)-(b<0);
        if(b==0||((b>0)==(a>0)))return a>0?1:-1;
        bool big=Wide(a)*a>2*Wide(b)*b;
        return ((a>0)==big)?1:-1;
    }
    K conj()const{return {a,-b};}
};
const K r{0,1},o{1},q=r-o;
struct V {
    K x,y;
    V operator-()const{return {-x,-y};}
    V operator+(V b)const{return {x+b.x,y+b.y};}
    V operator-(V b)const{return {x-b.x,y-b.y};}
    V operator*(K t)const{return {x*t,y*t};}
};
K dot(V a,V b){return a.x*b.x+a.y*b.y;}
K det(V a,V b){return a.x*b.y-a.y*b.x;}
const V H[]={{o,q},{q,o},{-q,o},{-o,q},{-o,-q},{-q,-o},{q,-o},{o,-q}};
const int scale=4096;
const K inv4[]={{0,0},{2,2},{2,1},{2,2},{0,0},{-2,-2},{-2,-1},{-2,-2}};
V force(int j,K t){
    V F[]={{o,t-q},{-t,r-t},{t-o,-o}};
    for(int i=0;i<3;++i){
        if(j==3*i)return F[i];
        if(j==(3*i+4)%8)return -F[i];
    }
    abort();
}
int N=8,E=13;
struct Edge{int a,b,down,up;};
struct Op{int i,j,u,v,t,s1,s2;};
struct Shape {
    string s;
    int ix=0,ne=0;
    Edge edge[13]{};
    vector<int> inc[14];
    Op op[13][6]{};
    int count;
    void dfs(int a,int b,int up){
        int down=a;
        if(a+1<b){
            down=8+ix;
            assert(ix<N-2);
            int k=s[ix++]-'0';
            assert(a<k&&k<b);
            dfs(a,k,down);dfs(k,b,down);
        }
        inc[down].push_back(ne);inc[up].push_back(ne);
        edge[ne++]={a,b,down,up};
    }
    int other(int i,int u){return edge[i].down+edge[i].up-u;}
    void visit(int t,int prev,int root){
        if(t<8)return;
        int a=-1,b=-1;
        for(int i:inc[t])if(i!=prev){
            if(a<0)a=i;else b=i;
            visit(other(i,t),i,root);
        }
        assert(a>=0&&b>=0&&count<6);
        op[root][count++]={a,b,other(a,t),other(b,t),t,edge[a].up==t?1:-1,edge[b].up==t?1:-1};
    }
    Shape(string v):s(v){
        dfs(0,N-1,N-1);assert(ne==E&&ix==N-2);
        for(int root=0;root<E;++root){
            count=0;
            visit(edge[root].down,root,root);
            visit(edge[root].up,root,root);
            assert(count==N-2);
        }
    }
    int choose(const int *h,bool exterior){
        for(int j=E-1;j>=0;--j){
            if(exterior&&edge[j].up>=8&&edge[j].down>=8)continue;
            bool ok=true;
            for(int u=0;u<N-2;u++){auto &v=op[j][u];if((h[v.i]-h[v.j])%4==0){ok=false;break;}}
            if(ok)return j;
        }
        return -1;
    }
    K solve(const int *h,const string &d,int root,int t,K *c){
        V P[14];
        V total;
        for(int i=0;i<N;++i){
            total=total+force(d[i]-'0',t)*scale;
            P[i]=total;
        }
        assert(!total.x.sign()&&!total.y.sign());
        for(int ix=0;ix<N-2;ix++){
            auto v=op[root][ix];
            V f=H[h[v.i]],g=H[h[v.j]];
            K a=inv4[(h[v.j]-h[v.i]+8)%8];
            V w=P[v.u]-P[v.v];
            K b=det(w,g)*a/4;
            K t0=det(w,f)*a/4;
            c[v.i]=b*v.s1;c[v.j]=t0*v.s2;
            P[v.t]=P[v.u]-f*b;
            V w0=P[v.v]-g*t0-P[v.t];
            assert(!w0.x.sign()&&!w0.y.sign());
        }
        V d0=P[edge[root].down]-P[edge[root].up],f=H[h[root]];
        c[root]=d0.x*(f.x.a==1&&f.x.b==0?o:f.x.a==-1&&f.x.b==0?-o:f.x.b>0?o+r:-(o+r));
        return det(d0,f);
    }
};
struct Ratio{
    K x; Z d;
    Ratio(K t,Z b):x(b<0?-t:t),d(abs(b)){
        assert(b!=0);
        Z g=gcd(d,gcd(x.a,x.b));
        x=x/g;d/=g;
    }
};
ostream&operator<<(ostream&f,Ratio x){return f<<x.x.a<<' '<<x.x.b<<' '<<x.d;}
struct Count{
    long long all=0,sing=0,flat=0,miss=0,nonpos=0,yes=0,inside=0;
    void report(string w){cerr<<w<<' '<<all<<' '<<sing<<' '<<flat<<' '<<miss<<' '<<nonpos<<' '<<yes<<' '<<inside<<'\n';}
};
#ifndef NO_ENUM_MAIN
int main(int argc,char**argv){
    assert(argc==4);N=atoi(argv[3]);assert(N>=3&&N<=8);E=2*N-3;
    ifstream in(argv[1]);ofstream out(argv[2]);assert(in&&out);
    map<string,Shape> shapes;
    string word,s,hstr;Count c;
    while(in>>word>>s>>hstr){
        assert((int)word.size()==N&&(int)s.size()==N-2&&(int)hstr.size()==E);
        c.all++;
        auto &T=shapes.try_emplace(s,s).first->second;
        int h[13];
        for(int i=0;i<E;++i){h[i]=hstr[i]-'0';assert(h[i]>=0&&h[i]<8);}
        int root=T.choose(h,true);bool inner=root<0;
        if(inner)root=T.choose(h,false);
        if(root<0){c.sing++;continue;}
        K a[13],b[13];
        K m=T.solve(h,word,root,0,a);
        K n=T.solve(h,word,root,1,b);
        K v=m-n;
        if(!v.sign()){c.flat++;continue;}
        Ratio t(m*v.conj(),(v*v.conj()).a);
        if((t.x-(o-q)*t.d).sign()<0||(q*2*t.d-t.x).sign()<0){c.miss++;continue;}
        bool ok=true;K val[13];
        for(int i=0;i<E;++i){
            val[i]=a[i]*t.d+(b[i]-a[i])*t.x;
            if(val[i].sign()<0){ok=false;break;}
        }
        if(!ok){c.nonpos++;continue;}
        assert(t.d<=1000000);
        V leaf[8];
        for(int i=0;i<E;++i){
            auto e=T.edge[i];
            leaf[e.a]=leaf[e.a]+H[h[i]]*val[i];
            leaf[e.b]=leaf[e.b]-H[h[i]]*val[i];
        }
        for(int i=0;i<N;++i){
            V u=force(word[i]-'0',0),v=force(word[i]-'0',1);
            V diff=leaf[i]-(u*t.d+(v-u)*t.x)*scale;
            assert(!diff.x.sign()&&!diff.y.sign());
        }
        c.yes++;if(inner)c.inside++;
        out<<word<<' '<<s<<' '<<hstr<<' '<<root<<' '<<t;
        for(int i=0;i<E;++i)out<<' '<<10*T.edge[i].a+T.edge[i].b<<' '<<Ratio(val[i],t.d*scale);
        out<<'\n';
    }
    assert(in.eof());out.flush();assert(out);
    c.report("ALL");
    cerr<<"Shapes "<<shapes.size()<<'\n';
    return 0;
}
#endif

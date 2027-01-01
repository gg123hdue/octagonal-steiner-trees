// Generate a finite candidate set for positive-external laws on exactly seven MSTs.
// Compile with g++ -std=c++17 -O3 -ftrapv -fsanitize=undefined -fsanitize-undefined-trap-on-error.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <array>
#include <type_traits>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <fstream>
#include <cstdlib>
#include <numeric>
using namespace std;
using I=long long;
using W=__int128_t;

// a+b sqrt(2). All products are formed at twice the storage width.
struct Q {
    I a,b;
    Q(W x=0,W y=0){
        constexpr W lim=W(1)<<57;
        if(!(-lim<x && x<lim && -lim<y && y<lim)){
            cerr<<"Overflow in pair "<<(double)x<<" "<<(double)y<<"\n";abort();
        }
        a=(I)x;b=(I)y;
    }
    Q operator-() const {return {-a,-b};}
    Q operator+(Q t)const{return {a+t.a,b+t.b};}
    Q operator-(Q t)const{return {a-t.a,b-t.b};}
    Q operator*(Q t)const{return {W(a)*t.a+2*W(b)*t.b,W(a)*t.b+W(b)*t.a};}
    Q operator/(Q t)const {
        W den=W(t.a)*t.a-2*W(t.b)*t.b;
        W x=W(a)*t.a-2*W(b)*t.b, y=W(b)*t.a-W(a)*t.b;
        assert(den&&x%den==0&&y%den==0);
        return {x/den,y/den};
    }
    bool operator==(Q v)const{return a==v.a && b==v.b;}
    bool nz()const{return a||b;}
    int sign()const{
        if(W(a)*a>2*W(b)*b)return a>0?1:-1;
        return (b>0)-(b<0);
    }
};
ostream&operator<<(ostream&f,Q t){return f<<"("<<t.a<<","<<t.b<<")";}
const Q r(0,1),q=r-1,o(1);

template<int N> struct Vec {
    Q x[N]{};
    Vec(){}
    Vec(Q a,Q b=0){x[0]=a;x[1]=b;}
    Q operator[](int i)const{return x[i];}
    Q& operator[](int i){return x[i];}
    Vec operator+(const Vec&v)const{
        Vec w;
        for(int i=0;i<N;i++)w[i]=x[i]+v[i];
        return w;
    }
    Vec operator-(const Vec&v)const{
        Vec w;
        for(int i=0;i<N;i++)w[i]=x[i]-v[i];
        return w;
    }
    Vec operator*(Q a)const{
        Vec w;for(int i=0;i<N;i++)w[i]=x[i]*a;
        return w;
    }
    bool operator==(const Vec&v)const{return (*this-v).zero();}
    bool zero()const{for(auto a:x)if(a.nz())return false;return true;}
};
template<int N> ostream&operator<<(ostream&f,Vec<N>a){
    for(auto t:a.x)f<<t<<" ";
    return f;
}
using V=Vec<5>; using P=Vec<3>; using L=Vec<2>;
const V H(0,20),S(Q(6,-2)),D(Q(3,-1),q*5),
 J(10,-q*10),K(10,q*10),B0(Q(5,5),-q*5),R(5,5),U=J-S,F=K-S;

// Solve f=g=0 for two pivot variables and homogenize with positive det.
struct Plane {
    int a,b,c,d;
    Q mn[5][5],den;
    bool init(V f,V g){
        a=0;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
            auto w=f[i]*g[j]-f[j]*g[i];
            mn[i][j]=w;mn[j][i]=-w;
            if(i&&w.nz()){a=i;b=j;}
        }
        if(!a){
            for(int i=1;i<=4;i++)if(mn[0][i].nz())return false;
            cerr<<"always "<<f<<" "<<g<<"\n";abort();
        }
        c=0;
        for(int i=1;i<5;i++)if(i!=a&&i!=b){if(!c)c=i;else d=i;}
        if(mn[a][b].sign()<0)swap(a,b);
        den=mn[a][b];
        return true;
    }
    P operator()(V v)const{
        auto phi=[&](int i){return den*v[i]-mn[i][b]*v[a]-mn[a][i]*v[b];};
        P h;
        h[0]=phi(0);h[1]=phi(c);h[2]=phi(d);
        return h;
    }
};
// The two-by-two minors here are divisible by the positive determinant
// used by Plane. Every division is verified by exact remainder tests.
struct Line {
    P p;
    int a,b;
    Q den;
    Line(){}
    Line(P s,Q d){
        a=s[1].nz()?1:2;b=3-a;p=s;den=d;
        assert(p[a].nz());
        if(p[a].sign()<0)p=s*(-1);
    }
    L operator()(P v)const{
        return L((p[a]*v[0]-p[0]*v[a])/den,(p[a]*v[b]-p[b]*v[a])/den);
    }
    Q scale()const{return p[a];}
};
// Affine inequalities c+b*t >= 0 or > 0 on a single line.
// Only the strongest lower and upper endpoint are needed.
struct Limits {
    L lo,hi;
    bool il=false,ih=false,slo=false,shi=false;
    bool inside(L v,bool strict)const{
        if(!v[1].nz())return v[0].sign()>=strict;
        if(v[1].sign()>0){
            return !ih||(v[1]*hi[0]-hi[1]*v[0]).sign()>=(shi||strict);
        }
        return !il||(lo[1]*v[0]-v[1]*lo[0]).sign()>=(slo||strict);
    }
    bool add(L v,bool strict){
        if(!inside(v,strict))return false;
        if(v[1].sign()>0){
            if(!il){lo=v;il=true;slo=strict;return true;}
            auto cmp=(v[1]*lo[0]-lo[1]*v[0]).sign();
            if(cmp>0||(!cmp&&strict)){lo=v;slo=strict;}
        } else if(v[1].sign()<0){
            if(!ih){hi=v;ih=true;shi=strict;return true;}
            auto cmp=(v[1]*hi[0]-hi[1]*v[0]).sign();
            if(cmp<0||(!cmp&&strict)){hi=v;shi=strict;}
        }
        return true;
    }
    bool on(L v)const{return inside(v,false)&&inside(v*(-1),false);}
};
// Eliminate the last free parameter by opposing the slopes of
// inequalities. This keeps strictness if either inequality is strict.
struct Poly {
    P h[9];
    bool feasible()const{
        int p[9],m[9],np=0,nm=0;
        Limits l;
        for(int i=0;i<9;i++){
            auto s=h[i][2].sign();
            if(s>0)p[np++]=i;
            else if(s<0)m[nm++]=i;
            else if(!l.add(L(h[i][0],h[i][1]),i<7))return false;
        }
        for(int i=0;i<np;i++)for(int j=0;j<nm;j++){
            P a=h[p[i]],b=h[m[j]];
            L v(a[2]*b[0]-b[2]*a[0],a[2]*b[1]-b[2]*a[1]);
            if(!l.add(v,p[i]<7||m[j]<7))return false;
        }
        return true;
    }
};
template<int N> struct Model {
    Vec<N> m[7],e[20],s[128],C;
    void sums(){
        for(int i=0;i<7;i++)for(int j=0;j<(1<<i);++j)s[j+(1<<i)]=s[j]+m[i];
    }
};
long long masks=0,bases=0,allplanes=0,planes=0,lines=0,qlines=0,hits=0,points=0,covers=0,alive=0,flat=0,flat2=0;
ofstream out;
long long families=0,exceptional=0,generic=0;
const int hi[20]={0,0,1,1,2,2,3,3,4,2,2,6,6,7,7,8,8,9,4,0};
const int hj[20]={1,2,2,3,3,4,4,5,5,6,7,7,8,8,9,9,10,10,7,6};
struct Case {
    int group[4],Omask,Imask,Jmask,Kmask,xmask,ymask;
    V m[7],s[128];
    Model<3> Pm;
    Poly G;
    Q det;
    // The last six edges already have fixed atom subsets. Test the other
    // edges by possible and forced membership. The procedure only needs to
    // reject impossible candidates. Counting is done separately.
    template<class T> bool viable(const T*mass,const T*price){
        int fixed[20],possible[20],exact[]={Omask,Imask,Jmask,Kmask,xmask,ymask};
        for(int e=0;e<20;e++){
            if(e>=14){
                assert(mass[exact[e-14]]==price[e]);
                fixed[e]=possible[e]=exact[e-14];
                continue;
            }
            fixed[e]=127;possible[e]=0;
            for(int i=0;i<128;++i)if(mass[i]==price[e]){
                fixed[e]&=i;possible[e]|=i;
            }
            if(!possible[e])return false;
        }
        if constexpr(is_same_v<T,Q>)covers++;
        else generic++;
        bool change=true;
        while(change){
            change=false;
            for(int bit=1;bit<128;bit*=2){
                int nf=0,np=0;
                int p[11],f[11]; iota(p,p+11,0);iota(f,f+11,0);
                for(int e=0;e<20;e++) {
                    if(fixed[e]&bit){
                        nf++;
                        int a=f[hi[e]],b=f[hj[e]];
                        if(a==b)return false;
                        replace(f,f+11,a,b);
                    }
                    if(possible[e]&bit){
                        np++;
                        int a=p[hi[e]],b=p[hj[e]];
                        replace(p,p+11,a,b);
                    }
                }
                for(int i=1;i<11;i++)if(p[i]!=p[0])return false;
                for(int e=0;e<14;e++)if(!(fixed[e]&bit)&&(possible[e]&bit)){
                    bool need=np==10,forbid=nf==10||f[hi[e]]==f[hj[e]];
                    if(!need&&!forbid)continue;
                    if(need&&forbid)return false;
                    int a=127,b=0;
                    for(int i=0;i<128;i++){
                        if(((i&bit)!=0)!=need||(i&fixed[e])!=fixed[e]||(i|possible[e])!=possible[e])continue;
                        if(mass[i]==price[e]){a&=i;b|=i;}
                    }
                    if(!b)return false;
                    fixed[e]=a;possible[e]=b;change=true;
                }
            }
        }
        return true;
    }

    void check(const Model<2>&A,L E){
        if(E[1].sign()<0)E=E*(-1);
        auto val=[&](L u){return u[0]*E[1]-u[1]*E[0];};
        Q w[128],price[20];
        Q den=val(A.C);
        assert(den.sign()>0);
        for(int i=0;i<7;++i){
            Q t=val(A.m[i]);assert(t.sign()>0);
            for(int k=0;k<(1<<i);k++)w[k+(1<<i)]=w[k]+t;
        }
        assert(w[127]==den*Q(14,2));
        points++;
        for(int e:{0,6,2,3,12,1,4,5,7,8,9,10,11,13,14,15,16,17,18,19}){
            Q p=val(A.e[e]);price[e]=p;
            if(e<=6||e==12)if(find(w,w+128,p)==w+128)return;
        }
        if(!viable(w,price))return;
        alive++;
        out<<den<<" "<<price[18]<<" "<<price[19];
        for(int i=0;i<7;i++)out<<" "<<w[1<<i];
        out<<"\n";
    }
    // Left block deficit. Each external appearance contributes a unit
    // to one block or the other, both totals being strictly positive.
    template<int N> static vector<Vec<N>> def(const Model<N>&A,int xmask,int ymask){
        vector<Vec<N>> v;
        auto need=A.e[18]+A.e[19]*Q(2,-1);
        for(int i=xmask;;i=(i-1)&xmask){
            for(int j=ymask;;j=(j-1)&ymask){
                if(i+j>0&&(i!=xmask||j!=ymask))v.push_back((A.s[i]+A.s[j])*2-need);
                if(!j)break;
            }
            if(!i)break;
        }
        return v;
    }
    // If a pressure has no representation identically on this line,
    // only its isolated intersections with subset sums can survive.
    void scan(P p,bool deficitfirst){
        lines++;
        Line B(p,det);
        Limits lim;
        for(int i=0;i<9;i++)if(!lim.add(B(G.h[i]),i<7))return;
        qlines++;
        Model<2>A;
        for(int i=0;i<7;i++)A.m[i]=B(Pm.m[i]);
        A.sums();
        for(int e=0;e<20;e++)A.e[e]=B(Pm.e[e]);
        A.C=B(Pm.C);
        assert(A.C[0].sign()>0&&!A.C[1].nz());
        if(!deficitfirst){
            auto D=def(A,xmask,ymask);
            if(none_of(D.begin(),D.end(),[](L t){return t.zero();})){
                for(auto t:D)if(t[1].nz()&&lim.on(t))check(A,t);
                return;
            }
        }
        for(int e:{0,6,2,3,12,1,4,5}){
            if(find_if(A.s,A.s+128,[&](L t){return (t-A.e[e]).zero();})!=A.s+128)continue;
            for(int i=0;i<128;i++){
                L v=A.e[e]-A.s[i];
                hits++;
                if(v[1].nz()&&lim.on(v))check(A,v);
            }
            return;
        }
        flat++;
        // Generic points of a fully covered line have precisely the
        // identically valid memberships. Test those and every exceptional
        // point at which an additional (nonfixed) membership can arise.
        if(viable(A.s,A.e))families++;
        for(int e:{0,6,2,3,12,1,4,5,7,8,14,15}){
            for(int i=0;i<128;i++){
                L v=A.e[e]-A.s[i];
                if(v[1].nz()&&lim.on(v)){exceptional++;check(A,v);}
            }
        }
    }
    // Project each seven-mass case onto the two-dimensional solution
    // of the equations for edge 79 and for h=x-r*y.
    void xy(int i,int j){
        masks++; xmask=i;ymask=j;
        Plane B;
        if(!B.init(s[Omask]-R,s[i]-s[j]*r-H))return;
        allplanes++;
        det=B.den;
        for(int k=0;k<7;k++)G.h[k]=B(m[k]);
        P X=B(s[i]),Y=B(s[j]);
        G.h[7]=P(B.den*Q(8,4))-X*q-Y*Q(-2,3);
        G.h[8]=P(B.den*Q(12,-4))-X*Q(1,1)-Y*Q(2,-1);
        if(!G.feasible())return;
        planes++;
        for(int k=0;k<7;k++)Pm.m[k]=G.h[k];
        Pm.sums();
        Pm.C=P(B.den);
        auto ux=B(V(0,r*10))+Y;
        auto*price=Pm.e;
        price[0]=B(K)+Y*r;price[1]=B(J)-Y; price[2]=B(B0)-Y;
        price[3]=B(R)+Y;price[4]=B(K)-X;price[5]=B(R)-ux;
        price[6]=B(B0)+ux;price[7]=B(J);price[8]=B(K);
        price[9]=price[4];price[10]=price[1];price[11]=price[6];
        price[12]=price[5]+Y;price[13]=price[8];price[14]=B(R);
        price[15]=B(B0);price[16]=price[7];price[17]=price[8];
        price[18]=X;price[19]=Y;
        auto D=def(Pm,xmask,ymask);
        if(none_of(D.begin(),D.end(),[](P p){return p.zero();})){
            for(auto p:D)if(p[1].nz()||p[2].nz())scan(p,true);
            return;
        }
        for(int e:{0,6,2,3,12,1,4,5}){
            if(find_if(Pm.s,Pm.s+128,[&](P t){return (t-Pm.e[e]).zero();})!=Pm.s+128)continue;
            for(int k=0;k<128;k++){
                P v=Pm.e[e]-Pm.s[k];if(v[1].nz()||v[2].nz())scan(v,false);
            }
            return;
        }
        flat2++;
    }
    void run(){
        bases++;
        for(int i=0;i<7;i++)for(int k=0;k<(1<<i);k++)s[k+(1<<i)]=s[k]+m[i];
        assert((s[127]-V(Q(14,2))).zero());
        for(int i=0;i<128;++i){
            if((i&group[0])==group[0]||(i&group[2])==group[2]||(i&group[3])==group[3])continue;
            for(int j=0;j<128;++j)if(i||j)xy(i,j);
        }
    }
    static int mask(int n){return (1<<n)-1;}
    // Class sizes S,D,C,F and number nb of atoms of type J in D.
    // Within each other class put the atoms using 79 first.
    void fill(int a,int b,int c,int d,int nb){
        int k=0,y=0;
        auto block=[&](int n,V z,int i){
            group[i]=mask(n)<<k;
            for(int j=1;j<n;++j){
                V base; base[2+(y++)]=1;
                m[k]=base;
                z=z-m[k++];
            }
            m[k++]=z;
        };
        block(a,S,0);block(b,D,1);
        V B;
        for(int i=0;i<nb;i++)B=B+m[a+i];
        block(c,U-B,2);block(d,F-D+B,3);
        assert(k==7&&y==3);
        Jmask=group[0]|(mask(nb)<<a)|group[2];
        Kmask=group[0]|(group[1]^(mask(nb)<<a))|group[3];
        Imask=group[2]|group[3];
        for(int i=0;i<=a;i++)for(int j=0;j<c;j++)for(int l=0;l<d;l++){
            if(!i&&!j&&!l)continue;
            Omask=mask(i)|group[1]|(mask(j)<<(a+b))|(mask(l)<<(a+b+c));
            run();
        }
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    out.open(argv[1]);
    assert(out);
    for(int a=1;a<=4;a++)for(int b=1;b<=5-a;b++)for(int c=1;c<=6-a-b;c++)
        for(int nb=0;nb<=b;nb++)Case{}.fill(a,b,c,7-a-b-c,nb);
    out.close();
    assert(out);
    assert(bases==289 && masks==1332447 && allplanes==1330862 && planes==198161);
    assert(lines==5805060 && qlines==1451990 && !flat2);
    assert(flat==3026 && generic==flat && !families && exceptional==311360);
    assert(points==8518016 && covers==835466 && alive==29168);
    cout<<"PASS possible planes and lines "<<planes<<" "<<qlines<<"\n"
        <<"Lines needing exceptional point tests "<<flat<<"\n"
        <<"Points, subset hits, retained "<<points<<" "<<covers<<" "<<alive<<"\n";
}

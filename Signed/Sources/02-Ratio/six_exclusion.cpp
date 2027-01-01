// Exclude positive external pressure on up to six terminal MSTs.
// All masks refer to positive atoms, possibly repeated. The first two
// coordinates of a pressure equation are its constant and h coefficients.
// Compile with g++ -std=c++17 -O3 -ftrapv -fsanitize=undefined -fsanitize-undefined-trap-on-error.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
using I=long long;
using W=__int128_t;

// a+b sqrt(2). All products are formed at twice the storage width.
struct Q {
    I a,b;
    Q(W x=0,W y=0){
        constexpr W lim=W(1)<<57;
        assert(-lim<x && x<lim && -lim<y && y<lim);
        a=(I)x;b=(I)y;
    }
    Q operator-() const {return {-a,-b};}
    Q operator+(Q t)const{return {a+t.a,b+t.b};}
    Q operator-(Q t)const{return {a-t.a,b-t.b};}
    Q operator*(Q t)const{return {W(a)*t.a+2*W(b)*t.b,W(a)*t.b+W(b)*t.a};}
    bool operator==(Q v)const{return a==v.a && b==v.b;}
    bool nz()const{return a||b;}
    int sign()const{
        if(W(a)*a>2*W(b)*b)return a>0?1:-1;
        return (b>0)-(b<0);
    }
};
ostream&operator<<(ostream&f,Q t){return f<<"("<<t.a<<","<<t.b<<")";}
const Q r(0,1),q=r-1,o(1);

// Affine rows in 1,h,t,v. Pressures and masses multiplied by 20.
struct Row {
    Q x[4];
    Row(Q a=0,Q b=0,Q c=0,Q d=0):x{a,b,c,d}{}
    Q operator[](int i)const{return x[i];}
    Row operator+(const Row&v)const{
        return {x[0]+v[0],x[1]+v[1],x[2]+v[2],x[3]+v[3]};
    }
    Row operator-(const Row&v)const{
        return {x[0]-v[0],x[1]-v[1],x[2]-v[2],x[3]-v[3]};
    }
    Row operator*(Q a)const{
        return {x[0]*a,x[1]*a,x[2]*a,x[3]*a};
    }
    Q at(const Row&v)const{return x[0]*v[0]+x[1]*v[1]+x[2]*v[2]+x[3]*v[3];}
    bool zero()const{return !x[0].nz()&&!x[1].nz()&&!x[2].nz()&&!x[3].nz();}
};
ostream&operator<<(ostream&f,Row t){return f<<"["<<t[0]<<","<<t[1]<<","<<t[2]<<","<<t[3]<<"]";}
const Row H(0,20),S(Q(6,-2)),D(Q(3,-1),q*5),
 J(10,-q*10),K(10,q*10),P(Q(5,5),-q*5),R(5,5),U=J-S,V=K-S;
const Row T(0,0,1),Z(0,0,0,1);

struct Pair {
    Row f,g;
    Q minors[4][4]{};
    bool rank2=false, bad=false;
    Pair(Row a,Row b):f(a),g(b){
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++) {
            auto w=f[i]*g[j]-f[j]*g[i];
            minors[i][j]=w;
            if(i==0)bad|=w.nz();else rank2|=w.nz();
        }
        if(rank2)bad=false;
    }
    Q det(int i,int j,int k,Row a)const{
        return minors[i][j]*a[k]-minors[i][k]*a[j]+minors[j][k]*a[i];
    }
    Row point(Row z)const{
        return {det(1,2,3,z),-det(0,2,3,z),det(0,1,3,z),-det(0,1,2,z)};
    }
};

long long templates=0,basecases=0,rank2=0,inc=0,tried=0,points=0,feasible=0,survive=0,lines=0;
long long reject[24]{},survive3=0,survive2=0,linefeas=0,freeline=0;
// On the line a+t*v the six masses are strictly positive and the
// two rank inequalities weak. Opposite slopes give lower-upper tests.
bool consistent(const Pair&B,vector<Row> I){
    Row a,v;
    for(int i=1;i<=3;++i){
        Row e;e.x[i]=1;
        a=B.point(e);
        if(!a[0].nz())continue;
        v=B.point(e-Row(1))-a;
        if(a[0].sign()<0)a=a*(-1);
        break;
    }
    assert(a[0].sign()>0);
    vector<Q> c,s;
    for(auto h:I){c.push_back(h.at(a));s.push_back(h.at(v));}
    for(int i=0;i<(int)c.size();++i){
        if(!s[i].nz() && c[i].sign()<(i<6))return false;
        if(s[i].sign()>0)for(int j=0;j<(int)c.size();++j)if(s[j].sign()<0)
            if((s[i]*c[j]-s[j]*c[i]).sign()<(i<6||j<6))return false;
    }
    return true;
}
struct Case {
    Row m[6],sum[64],X,Y,price[20];
    int group[4],Omask,Imask,Jmask,Kmask,xmask,ymask;
    void screen(Row point){
        tried++;
        if(!point[0].nz())return;
        points++;
        if(point[0].sign()<0)point=point*(-1);
        auto x=X.at(point),y=Y.at(point);
        if(x.sign()<0||y.sign()<0||(!x.nz()&&!y.nz()))return;
        if((q*x+Q(-2,3)*y-Q(8,4)*point[0]).sign()>0)return;
        if((Q(1,1)*x+Q(2,-1)*y-Q(12,-4)*point[0]).sign()>0)return;
        Q w[6];
        for(int i=0;i<6;++i){
            w[i]=m[i].at(point);if(w[i].sign()<=0)return;
        }
        feasible++;
        Q L[64];
        for(int i=0;i<6;i++)for(int j=0;j<(1<<i);j++)L[j+(1<<i)]=L[j]+w[i];
        assert(L[63]==Q(14,2)*point[0]);
        for(int e:{0,6,2,3,1,4,5,12,7,8,14,15}){
            Q t=price[e].at(point);
            if(find(L,L+64,t)==L+64){reject[e]++;return;}
        }
        survive++;
        // In each atom assign every external edge to one missing
        // internal edge of one of its blocks. Demand the left total.
        bool deficit=false;
        auto need=x+Q(2,-1)*y;
        for(int i=xmask;;i=(i-1)&xmask){
            for(int j=ymask;;j=(j-1)&ymask){
                if((L[i]+L[j])*2==need)deficit=true;
                if(!j)break;
            }
            if(!i)break;
        }
        if(!deficit)return;
        survive2++;
        // First nine edges in block one, next nine in block two,
        // each in the table order; then the two external pairs.
        int fixed[20],possible[20];
        const int ei[20]={0,0,1,1,2,2,3,3,4,2,2,6,6,7,7,8,8,9,4,0};
        const int ej[20]={1,2,2,3,3,4,4,5,5,6,7,7,8,8,9,9,10,10,7,6};
        for(int e=0;e<20;e++){
            Q t=price[e].at(point);
            fixed[e]=63;possible[e]=0;
            for(int i=0;i<64;i++)if(L[i]==t){
                fixed[e]&=i;possible[e]|=i;
            }
        }
        int exact[]={Omask,Imask,Jmask,Kmask,xmask,ymask};
        for(int e=14;e<20;++e){
            assert(L[exact[e-14]]==price[e].at(point));
            fixed[e]=possible[e]=exact[e-14];
        }
        // If exactly ten edges can still occur in a tree, require all ten.
        for(int pass=0;pass<6;pass++)for(int bit=1;bit<64;bit*=2){
            int count=0;
            for(int e=0;e<20;e++)if(possible[e]&bit)count++;
            if(count<10)return;
            if(count==10)for(int e=0;e<20;e++)if(possible[e]&bit){
                int all=63,any=0;
                for(int i=0;i<64;i++){
                    if(!(i&bit)||(i&fixed[e])!=fixed[e]||(i|possible[e])!=possible[e])continue;
                    if(L[i]==price[e].at(point)){all&=i;any|=i;}
                }
                if(!any)return;
                fixed[e]=all;
                possible[e]=any;
            }
        }
        // Forced edges form a forest. Possible edges span.
        for(int bit=1;bit<64;bit*=2){
            int f[11],p[11];
            iota(f,f+11,0);iota(p,p+11,0);
            for(int e=0;e<20;e++){
                auto a=f[ei[e]],b=f[ej[e]],u=p[ei[e]],v=p[ej[e]];
                if(fixed[e]&bit){
                    if(a==b)return;
                    replace(f,f+11,a,b);
                }
                if(possible[e]&bit)replace(p,p+11,u,v);
            }
            for(int k=1;k<11;k++)if(p[k]!=p[0])return;
        }
        survive3++;
    }
    void solve2(const Pair&B) {
        rank2++;
        vector<Row>I(m,m+6);
        I.push_back(Row(Q(8,4))-X*q-Y*Q(-2,3));
        I.push_back(Row(Q(12,-4))-X*Q(1,1)-Y*Q(2,-1));
        if(!consistent(B,I))return;
        linefeas++;
        // If no subset gives an identity, this edge cuts the line
        // to the points of intersection with its subset equations.
        for(int e:{0,6,2,3,1,4,5,12,7,8,14,15}){
            Row p[64];
            int n=0;
            bool forced=false;
            for(int i=0;i<64;++i) {
                Row v=B.point(price[e]-sum[i]);
                if(v[0].nz())p[n++]=v;
                else if(v.zero()){forced=true;break;}
            }
            if(forced)continue;
            for(int i=0;i<n;++i)screen(p[i]);
            return;
        }
        lines++;

        bool free=false;
        auto need=X+Y*Q(2,-1);
        for(int i=xmask;;i=(i-1)&xmask){
            for(int j=ymask;;j=(j-1)&ymask){
                auto v=B.point((sum[i]+sum[j])*2-need);
                if(v.zero())free=true;
                if(v[0].nz())screen(v);
                if(!j)break;
            }
            if(!i)break;
        }
        if(free)freeline++;
    }
    void solveXY(int i,int j){
        basecases++; xmask=i;ymask=j;
        X=sum[i];Y=sum[j];
        // Use J=(1-qh)/2 and K=(1+qh)/2. Since x-r*y=h,
        // u*x=(r/2)*h+y, so no denominator is needed.
        Row ux=Row(0,r*10)+Y;
        price[0]=K+Y*r;price[1]=J-Y; price[2]=P-Y;
        price[3]=R+Y;price[4]=K-X;price[5]=R-ux;
        price[6]=P+ux;price[7]=J;price[8]=K;
        price[9]=K-X;price[10]=J-Y;price[11]=P+ux;
        price[12]=R-ux+Y;price[13]=K;price[14]=R;
        price[15]=P;price[16]=J;price[17]=K;
        price[18]=X;price[19]=Y;
        Row f=sum[Omask]-R,g=X-Y*r-H;
        assert(f[1].nz()||f[2].nz()||f[3].nz());
        Pair B(f,g);
        if(B.bad){inc++;return;}
        assert(B.rank2);
        solve2(B);
    }
    void run(){
        templates++;
        for(int i=0;i<6;i++)for(int j=0;j<(1<<i);j++)sum[j+(1<<i)]=sum[j]+m[i];
        assert((sum[63]-Row(Q(14,2))).zero());
        for(int i=0;i<64;++i){
            if((i&group[0])==group[0]||(i&group[2])==group[2]||(i&group[3])==group[3])continue;
            for(int j=0;j<64;++j)if(i||j)solveXY(i,j);
        }
    }
    static int mask(int n){return (1<<n)-1;}
    // Class sizes for S,D,C,F. Within the second class the first
    // nb use the J edge; within each other class an initial segment
    // uses edge 79. All these orderings can be imposed simultaneously.
    void fill(int a,int b,int c,int d,int nb){
        int k=0,y=0;
        auto block=[&](int n,Row z,int i){
            group[i]=mask(n)<<k;
            for(int j=1;j<n;++j) {
                m[k]=y++?Z:T;
                z=z-m[k++];
            }
            m[k++]=z;
        };
        block(a,S,0); block(b,D,1);
        Row B;
        for(int i=0;i<nb;i++)B=B+m[a+i];
        block(c,U-B,2);block(d,V-D+B,3);
        assert(k==6&&y==2);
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
int main(){
    for(int a=1;a<=3;a++)for(int b=1;b<=4-a;b++)for(int c=1;c<=5-a-b;c++)
    for(int nb=0;nb<=b;nb++)Case{}.fill(a,b,c,6-a-b-c,nb);
    assert(templates==88 && basecases==82856 && inc==735 && rank2==82121);
    assert(linefeas==9804 && lines==5 && freeline==0);
    assert(points==561219 && feasible==44263 && survive==2044);
    assert(survive2==153 && survive3==0);
    cout<<"PASS 88 patterns, 82856 mask pairs, 9804 feasible lines.\n"
        <<"Intersections, positive, subset sums, block totals, viable trees: "
        <<points<<" "<<feasible<<" "<<survive<<" "<<survive2<<" "<<survive3<<"\n";
}

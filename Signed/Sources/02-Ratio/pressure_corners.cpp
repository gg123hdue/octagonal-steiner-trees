// Fixed eight-tree search over the upper corners of the pressure domain.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=long long;
using W=__int128;
#ifdef NDEBUG
#error Assertions required
#endif
struct Q {
 I a=0,b=0;
 Q operator+(Q t)const{return {a+t.a,b+t.b};}
 Q operator-(Q t)const{return {a-t.a,b-t.b};}
 Q operator*(I d)const{return {a*d,b*d};}
 Q operator/(I d)const{assert(d&&!(a%d)&&!(b%d));return {a/d,b/d};}
 bool operator==(Q t)const{return a==t.a&&b==t.b;}
 int sign()const{
   constexpr I limit=I(1)<<60;
   assert(-limit<a&&a<limit&&-limit<b&&b<limit);
   if(W(a)*a>2*W(b)*b)return a>0?1:-1;
   return (b>0)-(b<0);
 }
 bool operator<(Q t)const{return (*this-t).sign()<0;}
};
// Units of 1/140. Entries 0..19 are the edge masses.
// Entries 20..24 are S,D,U,V and the first-block deficit.
const Q Y[]={{98,14},{54,-10},{17,22},{47,11},{66,-6},{27,-5},{37,38},{74,6},{66,-6},{66,-6},{54,-10},{37,38},{47,11},{66,-6},{27,-5},{37,38},{74,6},{66,-6},{0,0},{20,16},{42,-14},{19,-10},{32,20},{24,8},{4,6}};
const Q C[]={{98,14},{18,15},{-8,40},{58,4},{122,-50},{-6,16},{56,28},{52,20},{88,-20},{122,-50},{18,15},{56,28},{28,21},{88,-20},{24,-1},{26,45},{52,20},{88,-20},{-34,30},{34,5},{42,-14},{30,-17},{10,34},{46,-6},{12,3}};
const Q *f;
constexpr int N=8, M=1<<N, K=N-4;
struct V {
 Q c;
 I a[K]{};
 V operator+(const V&b)const{
   V v; v.c=c+b.c;
   for(int k=0;k<K;k++)v.a[k]=a[k]+b.a[k];
   return v;
 }
 V operator-(const V&b)const{
   V v; v.c=c-b.c;
   for(int k=0;k<K;k++)v.a[k]=a[k]-b.a[k];
   return v;
 }
};
// Positivity of the atom masses on a line. Bounds are open.
struct Interval {
 bool l=false,h=false;
 I lv,hv;
 Q lc,hc;
 bool add(Q t,I v){
   if(!v)return t.sign()>0;
   if(v>0){
      if(!l||(t*lv-lc*v).sign()<0){l=true;lc=t;lv=v;}
   }else{
      if(!h||(t*hv-hc*v).sign()>0){h=true;hc=t;hv=v;}
   }
   return !l||!h||(hc*lv-lc*hv).sign()>0;
 }
};
// A mass is (c+a.t)/den, where c has two integer coordinates and
// a has integer coefficients on the k remaining free variables.
// Adding an equation uses exact fraction-free elimination.
struct Space {
 int k=K;
 I den=1;
 V m[N];
 V sub(int mask)const{
   V t;
   while(mask){int j=__builtin_ctz(mask);t=t+m[j];mask&=mask-1;}
   return t;
 }
 bool viable()const{
   if(k>=3)return true;
   Interval J;
   for(int i=0;i<N;i++){
     V a=m[i];
     if(k<2||a.a[1]==0){
       if(!J.add(a.c,k?a.a[0]:0))return false;
     }else if(a.a[1]>0){
       for(int j=0;j<N;j++)if(m[j].a[1]<0){
         V b=m[j];
         if(!J.add(b.c*a.a[1]-a.c*b.a[1],b.a[0]*a.a[1]-a.a[0]*b.a[1]))return false;
       }
     }
   }
   return true;
 }
 // 0 impossible, 1 identity, 2 fresh equation.
 int restrictby(V v,Q target,Space&next)const{
   v.c=v.c-target*den;
   int j=k-1;
   while(j>=0&&!v.a[j])j--;
   if(j<0)return v.c==Q{}?1:0;
   if(v.a[j]<0)v=V{}-v;
   next.k=k-1;next.den=v.a[j];
   for(int i=0;i<N;i++){
      const V &x=m[i];
      V &y=next.m[i];
      y.c=(x.c*v.a[j]-v.c*x.a[j])/den;
      if(k==1&&y.c.sign()<=0)return 0;
      for(int l=0;l<k-1;l++){
         const int h=l==j?k-1:l;
         I raw=x.a[h]*v.a[j]-v.a[h]*x.a[j];
         assert(raw%den==0);
         y.a[l]=raw/den;
      }
   }
   return k==1||next.viable()?2:0;
 }
};
long long patterns=0,xstage=0,ystage=0,defstage=0,tested=0,matched=0,flat=0;
set<array<I,1+2*N>> unique_sets;
struct Search {
 int groups[4],fixed[6];
 void point(const Space &G){
   tested++;
   Q sums[M];
   for(int i=0;i<N;i++)for(int j=0;j<(1<<i);j++)sums[(1<<i)+j]=sums[j]+G.m[i].c;
   assert(sums[M-1]==(Q{98,14}*G.den));
   for(int e=0;e<6;e++)assert(sums[fixed[e]]==f[e+14]*G.den);
   for(int e:{1,2,3,4,5,6,12})
     if(find(sums,sums+M,f[e]*G.den)==sums+M)return;
   matched++;
   array<Q,N> z;
   I d=G.den;
   for(int j=0;j<N;j++){
     z[j]=G.m[j].c;
     d=gcd(gcd(d,z[j].a),z[j].b);
   }
   sort(z.begin(),z.end());
   array<I,1+2*N> key;
   key[0]=G.den/d;
   for(int j=0;j<N;j++){
     key[1+2*j]=z[j].a/d;key[2+2*j]=z[j].b/d;
   }
   unique_sets.insert(key);
 }
 // If all contacts have identity representations, at least one
 // selected membership must still be nonidentical, or the masses could
 // vary to a boundary point supported by at most seven trees.
 void cuts(const Space&G){
   if(!G.k){point(G);return;}
   V sums[M];
   for(int i=0;i<N;i++)for(int j=0;j<(1<<i);j++)sums[(1<<i)+j]=sums[j]+G.m[i];
   int chosen=-1;
   for(int e:{1,2,3,4,5,6,12,7,8}){
     bool ident=false;
     for(int mask=1;mask<M-1;mask++){
        V a=sums[mask];
        if(!(a.c==f[e]*G.den))continue;
        int k=0;while(k<G.k&&!a.a[k])k++;
        if(k==G.k){ident=true;break;}
     }
     if(!ident){chosen=e;break;}
   }
   if(chosen<0)flat++;
   for(int e:{1,2,3,4,5,6,12,7,8}){
     if(chosen>=0&&chosen!=e)continue;
     for(int mask=1;mask<M-1;mask++){
       Space A;
       if(G.restrictby(sums[mask],f[e],A)==2)cuts(A);
     }
   }
 }
 void deficit(const Space&G,int x,int y){
   ystage++;
   if(!G.k){cuts(G);return;}
   for(int i=x;;i=(i-1)&x){
     V a=G.sub(i);
     for(int j=y;;j=(j-1)&y){
       Space D;
       int s=G.restrictby(a+G.sub(j),f[24],D);
       if(s==1){defstage++;cuts(G);return;}
       if(s==2){defstage++;cuts(D);}
       if(!j)break;
     }
     if(!i)break;
   }
 }
 void try_y(const Space&G,int x){
   xstage++;
   for(int i=1;i<M-1;i++){
     // The class of JP has mass U-b >= U-D > y here.
     if((i&groups[2])==groups[2])continue;
     Space A;
     int s=G.restrictby(G.sub(i),f[19],A);
     if(s){fixed[5]=i;deficit(s==1?G:A,x,i);}
   }
 }
 void try_x(const Space&G){
   patterns++;
   if(f==Y){fixed[4]=0;try_y(G,0);return;}
   for(int i=1;i<M-1;i++){
     if((i&groups[0])==groups[0]||(i&groups[2])==groups[2]||(i&groups[3])==groups[3])continue;
     Space A;
     int s=G.restrictby(G.sub(i),f[18],A);
     if(s){fixed[4]=i;try_y(s==1?G:A,i);}
   }
 }
 // Four classes JK, J-or-K only, JP and KP, of sizes a,b,c,d.
 // In the second class the first j atoms take J. In the other
 // classes users of 79 form a prefix.
 void pattern(int a,int b,int c,int j){
    int d=N-a-b-c;
    Space G;
    int n=0,h=0;
    auto mask=[](int n){return (1<<n)-1;};
    auto block=[&](int l,int group,V total){
       groups[group]=mask(l)<<n;
       for(int i=1;i<l;i++){
          G.m[n].a[h++]=1;
          total=total-G.m[n++];
       }
       G.m[n++]=total;
    };
    block(a,0,V{f[20]});
    block(b,1,V{f[21]});
    int partial=mask(j)<<a;
    V B=G.sub(partial);
    block(c,2,V{f[22]}-B);
    block(d,3,V{f[23]-f[21]}+B);
    assert(n==N&&h==K);
    fixed[1]=groups[2]|groups[3];fixed[2]=groups[0]|partial|groups[2];fixed[3]=groups[0]|(groups[1]^partial)|groups[3];
    for(int i=0;i<=a;i++)for(int l=0;l<c;l++)for(int k=0;k<d;k++){
       if(!(i||l||k))continue;
       fixed[0]=mask(i)|groups[1]|(mask(l)<<(a+b))|(mask(k)<<(a+b+c));
       Space R;
       int s=G.restrictby(G.sub(fixed[0]),f[14],R);
       assert(s!=1);
       if(s==2)try_x(R);
    }
 }
};
const int hi[20]={0,0,1,1,2,2,3,3,4,2,2,6,6,7,7,8,8,9,4,0};
const int hj[20]={1,2,2,3,3,4,4,5,5,6,7,7,8,8,9,9,10,10,7,6};

using TT=array<int,20>;
using Vec=array<int,N>;
int trees[20000],nt;
bool istree(int mask){
  int p[11];iota(p,p+11,0);
  for(int e=0;e<20;e++)if(mask>>e&1){
    int a=p[hi[e]],b=p[hj[e]];
    if(a==b)return false;
    for(int t=0;t<11;t++)if(p[t]==a)p[t]=b;
  }
  return true;
}
ofstream out;
long long atoms=0,counted=0,nodes=0,alive=0;
struct Enumerator {
  Q z[N];I den;
  vector<int> masks[20];
  void load(const array<I,1+2*N>&row){
    den=row[0];
    Q sums[M];
    for(int i=0;i<N;i++){
       z[i]={row[1+2*i],row[2+2*i]};
       for(int m=0;m<(1<<i);m++)sums[m+(1<<i)]=sums[m]+z[i];
    }
    assert(sums[M-1]==(Q{98,14}*den));
    for(int e=0;e<20;e++){
      masks[e].clear();
      for(int j=0;j<M;j++)if(sums[j]==f[e]*den)masks[e].push_back(j);
      assert(!masks[e].empty());
    }
  }
  void solution(Vec trees){
    for(int j=1;j<N;j++)if(z[j-1]==z[j]&&trees[j-1]>=trees[j])return;
    counted++;
    out<<den;
    for(int i=0;i<N;i++)out<<" "<<z[i].a<<" "<<z[i].b<<" "<<trees[i];
    out<<"\n";
  }
  // Branch only on edges with more than one remaining membership.
  void dfs(TT required,TT forbid){
     nodes++;
     int best=-1,n=-1;
     Vec last;
     for(;;){
       bool change=false;
       n=M;
       best=-1;
       for(int e=0;e<20;e++){
          if((required[e]|forbid[e])==M-1)continue;
          int andmask=M-1,ormask=0,l=0;
          for(int s:masks[e]){
             if((s&forbid[e])||(~s&required[e]))continue;
             l++; andmask&=s;ormask|=s;
          }
          if(!l)return;
          change|=(required[e]!=andmask||forbid[e]!=M-1-ormask);
          required[e]=andmask;forbid[e]=M-1-ormask;
          if(l>1&&n>l){n=l;best=e;}
       }
       // Intersect and unite every permissible completion of each
       // partially specified tree to propagate forced memberships.
       for(int i=0;i<N;i++){
          int req=0,abs=0;
          for(int e=0;e<20;e++){
             if(required[e]>>i&1)req|=1<<e;
             if(forbid[e]>>i&1)abs|=1<<e;
          }
          if(__builtin_popcount(req)>10||__builtin_popcount(abs)>10)return;
          int all=(1<<20)-1,used=0;
          if(__builtin_popcount(req)==10){
             if(!istree(req))return;
             all=used=req;
          }else if(__builtin_popcount(abs)==10){
             int t=(1<<20)-1-abs;if(!istree(t))return;all=used=t;
          }else{
             for(int t=0;t<nt;t++){
                int m=trees[t];
                if((m&req)==req&&!(m&abs)){all&=m;used|=m;}
             }
          }
          if(!used)return;
          last[i]=used;
          if(all!=req||used!=(1<<20)-1-abs){
             change=true;
             for(int e=0;e<20;e++){
               if(all>>e&1)required[e]|=1<<i;
               if(!(used>>e&1))forbid[e]|=1<<i;
             }
          }
       }
       if(!change)break;
     }
     if(best<0){
        for(int e=0;e<20;e++)if(find(masks[e].begin(),masks[e].end(),required[e])==masks[e].end())return;
        solution(last);
        return;
     }
     vector<int>cand;
     for(int t:masks[best])if(!(t&forbid[best])&&!(~t&required[best]))cand.push_back(t);
     for(int t:cand){
        required[best]=t;forbid[best]=M-1-t;
        dfs(required,forbid);
     }
  }
};

int main(int argc,char**argv){
 assert(argc==3&&(argv[1][0]=='C'||argv[1][0]=='Y'));
 f=argv[1][0]=='C'?C:Y;
 Q alpha{98,14},total{140,0},contacts{};
 for(int e=0;e<9;e++)contacts=contacts+f[e];
 assert(f[20]==total-alpha);
 assert(f[21]==alpha-f[20]-f[15]);
 assert(f[22]==f[16]-f[20]&&f[23]==f[17]-f[20]);
 assert(f[24]==alpha*5-contacts);
 assert((f[22]-f[21]-f[19]).sign()>0);
 for(int a=1;a<=N-3;a++)for(int b=1;b<=N-a-2;b++)for(int c=1;c<=N-a-b-1;c++)
    for(int j=0;j<=b;j++)Search{}.pattern(a,b,c,j);
 // Edge 01 is certain at both corners. There are two edges of the
 // first triangle 345 in every tree at C, and no external 47 at Y.
 for(int t=1;t<1<<20;t+=2)if(__builtin_popcount(t)==10&&istree(t)){
   if(f==Y && (t>>18&1))continue;
   if(f==C && __builtin_popcount(t&(7<<6))!=2)continue;
   assert(nt<20000);
   trees[nt++]=t;
 }
 out.open(argv[2]);assert(out);
 Enumerator e;
 for(const auto&row:unique_sets){
    atoms++;
    auto c=counted;
    e.load(row);
    e.dfs({},{});
    alive+=c!=counted;
 }
 out.close();
 assert(out);
 assert(patterns==666);
 if(f==C){
   assert(nt==4905&&flat==0&&tested==3718802&&matched==63544);
   assert(atoms==4897&&alive==31&&counted==101);
 }else{
   assert(nt==3741&&flat==2663&&tested==3119770&&matched==1456916);
   assert(atoms==105124&&alive==107&&counted==1482);
 }
 cout<<"PASS corner "<<argv[1][0]<<". "<<atoms<<" mass candidates, "
     <<alive<<" realizable, "<<counted<<" labelled laws.\n";
}

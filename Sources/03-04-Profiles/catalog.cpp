#define NO_ENUM_MAIN
#include "inventory.cpp"
#undef NO_ENUM_MAIN
using Row=array<K,7>;
using Part=array<int,8>;
struct Test {
    Row v;
    array<Z,7> den;
    bool leq(const Row &x,Z d)const{
        for(int i=0;i<N-1;i++)if((x[i]*den[i]-v[i]*d).sign()<0)return false;
        return true;
    }
};
bool leq(const Row &x,const Row &y,int pos){
    for(int i=pos;i<N-1;++i)if((x[i]-y[i]).sign()>0)return false;
    return true;
}
struct State{
    vector<int> child;
    int pos,mask;
    vector<Row> table;
    K crossing;
    void collect(const Row &x){
        for(auto &v:table)if(leq(v,x,pos+1))return;
        int k=0;
        for(int i=0;i<(int)table.size();i++)if(!leq(x,table[i],pos+1)){
            if(k!=i)table[k]=table[i];
            k++;
        }
        table.resize(k);table.push_back(x);
        table.back()[pos]=crossing;
    }
};
struct Model{
    Shape shape;
    map<Part,int> ids;
    vector<State> states;
    int root;
    int build(Part p,int pos){
        auto it=ids.find(p);if(it!=ids.end())return it->second;
        State v;
        v.pos=pos;v.mask=0;
        bool seen[8][8]={};
        for(int i=0;i<E;++i){
            auto e=shape.edge[i];
            int a=p[e.a],b=p[e.b];
            if(a==b)continue;
            v.mask|=1<<i;
            if(a>b)swap(a,b);
            if(seen[a][b])continue;
            seen[a][b]=true;
            Part q=p;
            for(int &j:q)if(j==b)j=a;
            v.child.push_back(build(q,pos+1));
        }
        int t=states.size();states.push_back(move(v));ids[p]=t;
        return t;
    }
    Model(string s):shape(s){
        Part p{};
        for(int i=0;i<N;++i)p[i]=i;
        root=build(p,0);assert(root==(int)states.size()-1);
        states[0].table.push_back({});
    }
    void evaluate(K *c){
        for(int j=1;j<=root;++j){
            auto &state=states[j];state.crossing=0;state.table.clear();
            for(int m=state.mask;m;m&=m-1)state.crossing=state.crossing+c[__builtin_ctz(m)];
            for(int k:state.child)for(auto &row:states[k].table)state.collect(row);
            assert(!state.table.empty());
        }
    }
};
int main(int argc,char**argv){
    assert(argc==5);N=atoi(argv[4]);assert(N>=3&&N<=8);E=2*N-3;
    ifstream in(argv[1]),pool(argv[2]);ofstream out(argv[3]);assert(in&&out&&pool);
    vector<Test> tests;
    int cnt;pool>>cnt;assert(cnt>=1&&cnt<=96);
    for(int i=0;i<cnt;++i){
        Test q{};
        for(int j=0;j<N-1;j++)pool>>q.v[j].a>>q.v[j].b>>q.den[j];
        assert(pool);
        for(int j=0;j<N-1;j++){
            q.v[j]=K(q.v[j].a,q.v[j].b);
            assert(0<q.den[j]&&q.den[j]<=68&&abs(q.v[j].a)<=174&&abs(q.v[j].b)<=174);
        }
        tests.push_back(q);
    }
    string w,s,h;int id;
    K t;Z td;
    map<string,Model> models;
    int n=0,l=0,hit=0;
    while(in>>w>>s>>h>>id>>t.a>>t.b>>td){
        t=K(t.a,t.b);
        assert(0<td&&td<=1000000);
        auto &M=models.try_emplace(s,s).first->second;
        K c[13];Z D=1,d[13];
        for(int j=0;j<E;++j){
            int e;in>>e>>c[j].a>>c[j].b>>d[j];
            assert(in&&d[j]>0);
            c[j]=K(c[j].a,c[j].b);
            assert(c[j].sign()>=0);
            auto &t0=M.shape.edge[j];
            assert(e==10*t0.a+t0.b);
            assert(d[j]<=1000000000&&D<=1000000000);
            D=lcm(D,d[j]);assert(D<=1000000000);
        }
        for(int j=0;j<E;++j)c[j]=c[j]*(D/d[j]);
        if(N==8&&w=="00236447"&&s=="651243"&&h=="5772132071032")continue;
        M.evaluate(c);
        for(auto &row:M.states[M.root].table){
            ++l;
            bool ok=false;
            for(auto &z:tests)if(z.leq(row,D)){ok=true;break;}
            if(ok){++hit;continue;}
            out<<w<<' '<<s<<' '<<h;
            for(int i=0;i<N-1;i++)out<<' '<<Ratio(row[i],D);
            out<<'\n';
        }
        if(++n%10000==0)cerr<<"Progress "<<n<<" graphs "<<l<<" lines "<<hit<<" automatic\n";
    }
    assert(in.eof());out.flush();assert(out);
    cerr<<"DONE "<<n<<" graphs "<<l<<" lines "<<hit<<" automatic "<<l-hit<<" pending\n";
}

// Sample the actual Grid::deriv calls, before the small-centre cutoff.
#include "q.hpp"
#include <fstream>
#include <map>
struct Grid;
static const Grid *test_stream;
static void observe(bool,int,int,int,int,int,I,I,I,I,I);
#define BASE_NO_MAIN
#define WITH_Q
#define DERIV_TEST
#include "base.cpp"

static int strip_id,cell_id,pending;
static bool want[2][4][4][6][13][13];
static void integer(I x){
    char s[40];int n=0;
    putchar(' ');if(x<0)putchar('-');
    U y=magi(x);
    do{s[n++]='0'+y%10;y/=10;}while(y);
    while(n)putchar(s[--n]);
}
static void observe(bool f,int a,int b,int k,int i,int j,I x,I r,I v,I ix,I it){
    bool &selected=want[f][a][b][k][i][j];
    if(!selected)return;
    selected=false;--pending;
    printf("%d %d %d %d %d %d %d %d",strip_id,cell_id,int(f),a,b,k,i,j);
    for(I y:{x,r,v,ix,it})integer(y);
    P term;term.put(plane*k,x);term.r=r;
    for(bool derivative:{false,true}){
        P z=restrictp(term,derivative);
        integer(z.v.empty()?0:z.v.front().c);integer(z.r);
    }
    putchar('\n');
}
int main(int argc,char**argv){
    fpg_main();
    assert(argc==2&&fesetround(FE_UPWARD)==0);
    ifstream queries(argv[1]);
    map<pair<int,int>,vector<array<int,6>>> jobs;
    int e,l;
    while(queries>>e>>l){
        array<int,6> q;
        for(int &u:q)assert(queries>>u);
        jobs[{e,l}].push_back(q);
    }
    assert(queries.eof()&&!jobs.empty());
    assert(read1<int>()==0&&read1<int>()==174);
    read_header();
    for(strip_id=0;strip_id<174;strip_id++){
        Strip s(strip_id);
        for(cell_id=0;cell_id<s.n;cell_id++){
            auto job=jobs.find({strip_id,cell_id});
            if(job==jobs.end()){
                // The table dictionary continues across unselected spans.
                for(int m=0;m<13;m++){
                    read1<int>();int z=read1<int>();
                    if(z==-1)tables.push_back(matrix());
                    else assert(0<=z&&z<int(tables.size()));
                }
                continue;
            }
            for(auto [f,a,b,k,i,j]:job->second){
                assert(unsigned(f)<2&&unsigned(a)<4&&unsigned(b)<4&&a+b<=(f?1:3));
                assert(unsigned(k)<6&&a<=i&&i<=12&&b<=j&&j<=12);
                bool &flag=want[f][a][b][k][i][j];
                assert(!flag);flag=true;++pending;
            }
            Cell sample(s,cell_id);
            assert(pending==0);jobs.erase(job);
        }
    }
    assert(jobs.empty()&&read1<int>()==174123&&getchar()==EOF);
    fpg_check();
}

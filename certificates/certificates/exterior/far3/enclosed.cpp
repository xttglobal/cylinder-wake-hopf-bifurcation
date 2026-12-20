// Rebuild either archived engine with only basic arithmetic and sqrt.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <ctime>
#include <cfenv>
#include <type_traits>
#include "enclosed.h"
#define sin elementary::esin
#define cos elementary::ecos
#define exp elementary::eexp
#define log elementary::elog
#define log1p elementary::elog1p
#define pow elementary::epow
#define hypot elementary::ehypot
#define main unused_sweep_main
#ifdef NEAR
#include "near3.cpp"
#else
#include "far3.cpp"
#endif
#undef main
#undef sin
#undef cos
#undef exp
#undef log
#undef log1p
#undef pow
#undef hypot

// One target per line, with row caps in units 1/10000. Retain just
// eval2 and the source subdivision. No dependence on archived values.
int main(int argc,char** argv) {
  if(argc!=3 || std::fegetround()!=FE_TONEAREST)return 2;
  loadH(argv[1]);setenv("K2TAB",argv[2],1);loadK();
  if(fetestexcept(FX))return 3;
  int id=0,failed=0;
  char prev[32]="";
  char ln[1024];
  while(fgets(ln,sizeof ln,stdin)) {
    char t[32];int k,off;long n0;double r,R,a,b,tau;
    if(sscanf(ln,"%31s%lf%lf%d%lf%lf%ld%lf%n",t,&r,&R,&k,&a,&b,&n0,&tau,&off)!=8)return 4;
    const bool ring=!strcmp(t,"ring");
#ifdef NEAR
    if(*t!='n'&&!ring)return 5;
    B4=3;
#elif defined(RECUT)
    if(*t!='q'&&*t!='e')return 5;
    PAO=*t=='q'?1e-5:.005;NZC=2e6;
#else
    if(*t!='o'&&*t!='d')return 5;
    PAO=(!strcmp(t,"o5p")||!strcmp(t,"o7lo"))?.001:.005;NZC=2e6;
#endif
    BOTH=ring || *t=='n' || *t=='d';
    int nk=BOTH?10:5,cap[10];
    for(int i=0;i<nk;i++){
      int plus=0;
      if(sscanf(ln+off,"%d%n",cap+i,&plus)!=1 || cap[i]<1)return 6;
      off+=plus;
    }
    if(ln[off]!='\n'||!(0<tau&&a<b&&r<R))return 7;
    if(strcmp(prev,t)){strcpy(prev,t);for(double &v:RW)v=1;}
    long total=0;
    auto visit=[&](auto self,double r,double R,double a,double b,double tau,int depth)->bool {
      long calls=0;
      bool radial=depth%2;
      for(double factor:{1.,.57,.23}){
        Ev2 e=eval2(r,R,k,a,b,tau*factor);
        calls+=e.n;total+=e.n;
        if(!e.ok || NR!=(BOTH?12:6))break;
        bool pass=true;
        for(int i=0;i<nk;i++)if(!(e.row[i]>=0 && e.row[i]*10000.00000001<cap[i]))pass=false;
        radial=e.e3>=e.e4;
        if(!pass)continue;
        printf("V %d %s %a %a %d %a %a %ld %a",id,t,r,R,k,a,b,calls,tau*factor);
        for(int i=0;i<nk;i++)printf(" %a",e.row[i]);
        puts("");
        double sm=1e300,sl[10];
        for(int i=0;i<nk;i++){
          sl[i]=max(.01,(ring?.28:i<5?(*t=='e'?.01:*t=='q'?.15:.77):.92)-e.ce[i]);
          sm=min(sm,sl[i]);
        }
        for(int i=0;i<NR;i++)RW[i]=max(.02,sm/sl[(i%6==5?2:i%6)+i/6*5]);
        return true;
      }
      if(depth>=9 || total>8000000)return false;
      double m=radial?mid(r,R):mid(a,b);
      printf("S %d %d %a %ld\n",id,radial?0:1,m,calls);
      if(radial)return self(self,r,m,a,b,tau*.65,depth+1) && self(self,m,R,a,b,tau*.65,depth+1);
      return self(self,r,R,a,m,tau*.65,depth+1) && self(self,r,R,m,b,tau*.65,depth+1);
    };
    if(!visit(visit,r,R,a,b,tau,0)){failed++;printf("MISS %d %s %ld\n",id,t,total);for(double &v:RW)v=1;}
    ++id;fflush(stdout);
  }
  printf("END %d targets %d missed CPU %.4f\n",id,failed,double(clock())/CLOCKS_PER_SEC);
  return failed||id==0;
}

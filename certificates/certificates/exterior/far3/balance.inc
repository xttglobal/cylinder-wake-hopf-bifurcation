// At every angle compare the true first band to the smooth expression
// averaged with a common radial density proportional to d^(-3/5).
static int Ncell;
static bool diff(const Job&J,double a,double b,I costs[12]){
  constexpr int kind=3;
  const bool strip=true,ind=false,isz=false;
  Cell C={R1,R1+J.w,1,a,b};
  Pt o,w;I th,q;Cell B;
  geo(C,J.X,kind,o,w,th,q,B);
  if(w.m.lo<=1e-12)return false;
  /* common */
  D f[24];
  common((D*)0,C,J.X,o,w,th,q,B,CD,f);
  for(int i=0;i<NR;i++){
    I slope=mk(0,max(0.,f[i].d.hi[0]));
    I reg=mk(max(0.,f[i].v.lo),f[i].v.hi);
    I sing=mk(max(0.,f[i+12].v.lo),f[i+12].v.hi);
    costs[i]=(0.216*wd(J.w/R1,J.w/R1))*slope-.00031*reg-.00068*sing;
  }
  Ncell++;
  return true;
}
static int effort;
static void quad(const Job&J,double a,double b,I sum[12],int level){
  I c[12];
  auto cut=[&](){
    if(level>60)abort();
    double m=mid(a,b);quad(J,a,m,sum,level+1);quad(J,m,b,sum,level+1);
  };
  if(!diff(J,a,b,c))return cut();
  bool split=false;
  for(int i=0;i<NR;i++)if(c[i].hi>0)split=true;
  if(split && level<effort)return cut();
  I h=wd(b-a,b-a);
  for(int i=0;i<NR;i++){
    if(b>PI || a< -PI)c[i].hi=max(0.,c[i].hi);
    sum[i]=sum[i]+c[i]*h;
  }
}
int main(int argc,char** argv){
  if(argc!=3||std::fegetround()!=FE_TONEAREST)return 1;
  loadH(argv[1]);setenv("K2TAB",argv[2],1);loadK();
  UNIT=target(1,1,1,0,0,false);CD=mkC<D>(UNIT.K);
  if(fetestexcept(FX))return 2;
  char ln[1024];int id=0,bad=0;
  while(fgets(ln,sizeof ln,stdin)){
    feclearexcept(FX);
    char t[32];int k;double r,R,a,b;
    if(sscanf(ln,"%31s%lf%lf%d%lf%lf",t,&r,&R,&k,&a,&b)!=6)return 3;
    Job J;
    J.X=target(r,R,k,a,b,false);ROT=r<3300;
    J.w=(R1+min(.0499999999,(R-R1)/64))-R1;
    if(!(r>R1+J.w&&r<R&&a<b&&J.w>0&&J.w<.05))return 5;
    NR=r<R2?12:6;Ncell=0;
    I sum[12];
    for(effort=0;effort<=5;effort++){
      for(int i=0;i<NR;i++)sum[i]=I0;
      double t=0;
      for(double n=ROT?.15*(r-R1)/R:.001;;n=1.6*n){
        n=min(PIU,n);
        quad(J,t,n,sum,0);quad(J,-n,-t,sum,0);
        if(n>=PIU)break;
        t=n;
      }
      bool ok=true;
      for(int i=0;i<NR;i++)if(!(sum[i].hi<=1e-3))ok=false;
      if(ok)break;
    }
    FPG_USE(sum);if(fetestexcept(FX))return 4;
    printf("B %d %d %d",id++,Ncell,effort);
    for(int i=0;i<NR;i++)printf(" %a",sum[i].hi);
    puts("");fflush(stdout);
    if(effort==6)bad++;
  }
  printf("END %d targets %d above-threshold CPU %.4f\n",id,bad,double(clock())/CLOCKS_PER_SEC);
}

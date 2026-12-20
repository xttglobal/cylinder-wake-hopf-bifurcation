// Boundary data away from the central charts. Build with -ffp-contract=off.
#define OFF_NO_DRIVER
#include "offwake.cpp"
void tail(){
    Bound x;
    for(int i=0;i<nrad;i++)for(int j=0;j<nang;j++){
        double r=rs[i+1],area=(r-rs[i]+4e-12*r)*(r+rs[i])*(ts[j+1]-ts[j]+3e-12)*up;
        Mass m;m.add(datum(i,j),area,r*up);
        double v=pow(min(1.,r/1600*up),120);
        x.pot(m,v,v);
    }
    double y=x.val()[0]*1.0001+1e-30;
    fprintf(stderr,"high moments %.9g control 250 %s\n",y,y>250?"rejected":"passed");
    assert(y>250&&y<276);
}
Four raw(double R,double a,double b){
    Sector t(R,R,a,b);
    Bound w,p;
    far(t,w,p,20,nullptr,nullptr);
    auto v=w.val(),u=lift(t);
    for(int k=0;k<4;k++)v[k]=1.0001*(v[k]+u[k])+1e-25;
    return v;
}
void orbit(double r,double x){
    assert(r>=1660&&r<=1.e6&&x>0&&x<.05);
    double s=sqrt(KL*r);int n=0;
    for(double a=x;a<PIU;){
        double b=min(PIU,a*(a*s<12?1.03:a*s<30?1.06:1.09));
        Four v=raw(r,a,b);
        printf("CAP %.17g %.17g %.17g",r,a,b);
        for(double u:v){assert(isfinite(u)&&u>0);printf(" %.17g",u);}
        puts("");n++;a=b;
    }
    fprintf(stderr,"orbit %g caps %d cpu %.2f\n",r,n,double(clock())/CLOCKS_PER_SEC);
}
int main(int argc,char**argv){
    consts();btab();initrows();init(argv[1]);
    cPot=cEpot=0;makemasses();tail();
    assert(argc>=4&&argc%2==0);
    for(int i=2;i<argc;i+=2)orbit(atof(argv[i]),atof(argv[i+1])/137);
    rusage u;getrusage(RUSAGE_SELF,&u);
    fprintf(stderr,"peak KiB %ld\n",u.ru_maxrss);
    arithmetic_check();
    puts("END OK");
}

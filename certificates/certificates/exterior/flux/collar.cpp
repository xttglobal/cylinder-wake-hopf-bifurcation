// Direct derivative estimates in the collar and on its lateral edge.
#define OFF_NO_DRIVER
#define THIN
#include "offwake.cpp"
int row;
#ifdef ENERGY_TWO
constexpr double threshold=24.25;
#else
constexpr double threshold=20;
#endif
bool direct(double p,double q,double a,double b,int level=0){
    Sector t(p,q,a,b);
    auto v=calc(t);
    work++;
    if(v[row]<=threshold){
        done++;mx=max(mx,v[row]);return true;
    }
    if(level>=26){
        printf("FAIL k%d d %.14g %.14g angle*137 %.9g %.9g price %.9g\n",row,p-1600,q-1600,a*137,b*137,v[row]);
        return false;
    }
    double dr=(q-p)/max(dstart,q-1600);
    if(dr>(b-a)*137){
        double m=(p+q)/2;assert(p<m&&m<q);
        return direct(p,m,a,b,level+1)&&direct(m,q,a,b,level+1);
    }
    double m=(a+b)/2;assert(a<m&&m<b);
    return direct(p,q,a,m,level+1)&&direct(p,q,m,b,level+1);
}
int main(int argc,char**argv){
    consts();btab();initrows();init(argv[1]);cPot=cEpot=0;makemasses();
    assert(argc>=7&&(argc-2)%5==0);
    int nok=0;
    for(int i=2;i<argc;i+=5){
        row=atoi(argv[i]);assert(row>=0&&row<4);
        double p=atof(argv[i+1]),q=atof(argv[i+2]),a=atof(argv[i+3]),b=atof(argv[i+4]);
        assert(p>=0&&q>p&&a>=0&&b>a&&q<=100);
        double l=1600+p,h=1600+q;
        if(p==0)assert(q==dstart);
        else assert(l>=1600+dstart);
        mx=0;work=done=0;
        bool ok=direct(l,h,max(0.,a/137-1e-12),b/137+1e-12);
        if(!ok)nok++;
        printf("k %d [%.17g,%.17g] angle [%.10g,%.10g] %s max %.9g leaves %ld tests %ld CPU %.3f\n",row,l,h,a,b,ok?"OK":"FAIL",mx,done,work,double(clock())/CLOCKS_PER_SEC);fflush(stdout);
    }
    rusage u;getrusage(RUSAGE_SELF,&u);
    arithmetic_check();
    printf("END %s peak KiB %ld\n",nok?"NOT-OK":"OK",u.ru_maxrss);return !!nok;
}

#define BASE_NO_MAIN
#include "base.cpp"
#include "far.hpp"
int main(){
    fpg_main();
    assert(fesetround(FE_UPWARD)==0);
    volatile double a=1,b=0x1p-70;assert(a+b>1&&-a-b==-1);
    int start=read1<int>(),stop=read1<int>();read_header();make_bern();
    Far total;Change ch,bch;
    for(int e=start;e<stop;e++){
        double t=now();Strip s(e);Far far;Change change;
        if(start==111)far.goal=5.75e-9;
        for(int l=0;l<s.n;l++){
            Cell c(s,l);change.addcell(c);
            if(s.rh.hi()>=1600)far.addcell(c,c.residual());
        }
        auto &x=e<167?ch:bch;x.v=max(x.v,change.v);x.tail=max(x.tail,change.tail);x.p=max(x.p,change.p);
        total.m=max(total.m,far.m);total.ma=max(total.ma,far.ma);total.dm=max(total.dm,far.dm);
        printf("e%d n%d r%.7g m%.8g ma%.8g derivative%.8g change%.8g tail%.8g time%.3g\n",e,s.n,s.rl.lo(),far.m,far.ma,far.dm,change.v,change.tail,now()-t);fflush(stdout);
    }
    assert(read1<int>()==174123&&getchar()==EOF);
    printf("m %.12g ma %.12g derivative %.12g change %.12g tail %.12g blend %.8g stream %.8g\n",total.m,total.ma,total.dm,ch.v,ch.tail,bch.v,bch.p);
    if(start<=111&&stop==174){
        assert(ex(A(xnodes[111])).hi()<=1600);
        assert(total.m<(A(1)/100000000).lo()&&total.ma<(A(235)/power(10,11)).lo()&&total.dm<(A(1028)/power(10,10)).lo());
        fpg_check();
        puts("FINITE RESIDUAL PASS before blending");
    }
    if(start==111&&stop==174){
        assert(total.m<(A(6578)/power(10,12)).lo());
        fpg_check();
        puts("SHARP SPLINE PASS");
    }
    if(start==0&&stop==174){
        assert(ch.v<(A(32)/100).lo()&&ch.tail<(A(25)/1000000).lo());
        fpg_check();
        puts("SPLINE CHANGE PASS before blending");
    }
    rusage ru;getrusage(RUSAGE_SELF,&ru);printf("cpu %.3g peak %ld KiB\n",now(),ru.ru_maxrss);
}

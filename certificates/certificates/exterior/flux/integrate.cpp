// Values in the central wake, integrating along horizontal segments.
#define BAND_NO_DRIVER
#include "interpolate.cpp"
#include <set>
struct Strip {
    Band slope,base;
    vector<double> d;
    double limit,pair_limit;
    double worst=0,at=0,at_y=0;
    int k;
    long tests=0,fail=0;
    void init(int row,double b,double g,double spacing){
        k=row;limit=b;pair_limit=g;
        slope.init(2,g);base.init(k,b);
        set<double> cuts={0,.00015,.0025,.0051,.02,.05,.15,1,5,20,60};
        for(auto& c:base.c){assert(c.d<=60);cuts.insert(c.d);}
        for(auto& c:slope.c)if(c.d<60)cuts.insert(c.d);
        for(double x=.00015;x<60;x*=spacing)cuts.insert(x);
        d.assign(cuts.begin(),cuts.end());
        assert(d.size()<=10000);
    }
    double change(int i,double y,double Y,const Sector& t){
        double l=d[i],h=d[i+1];
        // From the weighted longitudinal estimate, using beta >= .23.
        double L=LH*t.sh;
        double m=1.002*pair_limit/.23*5.2205*1.1/pow(1601,1.5)
                  *max(1.,40*L/900/sqrt(max(1.,l)))/sqrt(1+LL*t.sl);
        if(!l)return up*m*C60*pow(h,.4)/.4;
        double r=m*hp(l);
        auto& a=slope.c;
        if(l>=a.front().d&&h<=a.back().d){
            int idx=upper_bound(a.begin(),a.end(),l,[](double x,const Circle& c){return x<c.d;})-a.begin()-1;
            assert(a[idx].d<=l&&h<=a[idx+1].d);
            r=min(r,1.002*slope.estimate(idx,l,h,y,Y,0));
        }
        return r*(h-l)*up;
    }
    void check(double y,double Y){
        int n=d.size()-1;
        vector<double> add(n),fac(n),v(n+1,1e100);
        for(auto& c:base.c){
            int j=lower_bound(d.begin(),d.end(),c.d)-d.begin();
            assert(d[j]==c.d);v[j]=c.cost(y,Y);
        }
        for(int i=0;i<n;i++){
            double l=d[i],h=d[i+1];
            Sector t(max(1600.,1600+l-1e-11),1600+h+1e-11,
                max(0.,asin(y/(1600+h))-2e-12),asin(Y/(1600+l))+2e-12);
            fac[i]=1.0001*beta(t)[k]/weights(t)[k];
            add[i]=change(i,y,Y,t);
            v[i+1]=min(v[i+1],v[i]+add[i]);
        }
        for(int i=n;i>0;--i)v[i-1]=min(v[i-1],v[i]+add[i-1]);
        double peak=0,loc=0;
        for(int i=0;i<n;i++){
            double q=fac[i]*(min(v[i],v[i+1])+add[i]);
            assert(q>0&&isfinite(q));
            tests++;if(q>limit)fail++;
            if(q>peak){peak=q;loc=d[i];}
        }
        if(peak>limit)printf("bad value k%d y %.9g %.9g q0 %.8g d %.10g max %.9g\n",k,y,Y,Y*137/1600,loc,peak);
        if(peak>worst){worst=peak;at=loc;at_y=y;}
    }
    bool run(double step){
        for(double y=0;y<60.6;y+=step)check(y,min(60.6,y+step));
        printf("%s k%d y [0,60.6] d [0,60] max %.10g at y %.7g d %.9g limit %.9g pair %.9g tests %ld failed %ld cpu %.3f\n",
               fail?"FAIL":"PASS",k,worst,at_y,at,limit,pair_limit,tests,fail,double(clock())/CLOCKS_PER_SEC);
        return !fail;
    }
};
int main(int argc,char**argv){
    assert(argc==7);
    consts();btab();initrows();
    double b=atof(argv[3]),g=atof(argv[4]),step=atof(argv[5]),spacing=atof(argv[6]);
    assert(.1<=step&&step<=10&&1.002<spacing&&spacing<1.2&&b>0&&g>0);
    bool pass=true;
    for(int k=0;k<2;k++){
        charts.clear();readcharts(argv[1+k]);
        Strip t;t.init(k,b,g,spacing);
        if(!t.run(step))pass=false;
    }
    arithmetic_check();
    puts(pass?"END OK":"END NOT-OK");return !pass;
}

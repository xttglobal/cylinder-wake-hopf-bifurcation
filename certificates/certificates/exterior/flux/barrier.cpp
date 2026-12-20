// Validate each proposed supersolution with its own starting circle and
// full coverage out to the stated upper radius. Compile without contraction.
#define OFF_NO_DRIVER
#include "offwake.cpp"
#include "prices.h"
struct Cap{double R,l,h;Four v;};
vector<Cap> caps;
void loadcaps(const char* path){
    ifstream in(path);string tag;
    while(in>>tag&&tag=="CAP"){
        Cap c;in>>c.R>>c.l>>c.h;
        for(double& u:c.v){in>>u;assert(in&&u>0&&u<1000);}
        assert(1660<=c.R&&c.R<=1e6&&c.l>0&&c.h>c.l&&c.h<=PIU);
        caps.push_back(c);
    }
    assert(tag=="END"&&in>>tag&&tag=="OK");
}
struct Term{
    double type,x,y,c;
    double value(const Sector& t,double R,bool lower)const{
        if(type==0)return c;
        if(type==1){
            double z=(lower?LH*t.sh:LL*t.sl)/y;
            return c*pow(1+z,-x);
        }
        double a=t.xl-x-2.e-12*t.q,b=t.xh-x+2.e-12*t.q;
        double m=max({0.,a,-b}),M=max(abs(a),abs(b));
        double v=0;
        for(double shift:{y,-y}){
            double l=t.yl-shift-2.e-12*t.q,h=t.yh-shift+2.e-12*t.q;
            double z=max({0.,l,-h}),Z=max(abs(l),abs(h));
            double D=lower?hypot(M,Z):max(12.,hypot(m,z));
            double e=lower?(hypot(a,Z)-a)+1.e-12*t.q:max(0.,(hypot(b,z)-b)-1.e-12*t.q);
            if(lower&&e>12)continue;
            v+=pow((R-x)/D,.499)*exp(-(lower?KH:KL)*min(e,12.));
        }
        return c*v;
    }
};
struct Barrier{
    double R,T,qtop;
    int k;
    vector<Term> coeff;
    double val(const Sector& t,bool lower)const{
        double u=0;
        for(auto c:coeff)u+=c.value(t,R,lower);
        return u*(lower?dn:up);
    }
    double P(double r)const{
        double x=1600/r,s=0,v=1;
        for(int j=0;j<120;j++){
            s+=price[j]*v*(k<2?1.:j+1.);v*=x;
        }
        s+=276*v/(1-x)*(k<2?1.:(121-120*x)/(1-x));
        return s*.0068/(k<2?r:r*r)*up;
    }
    long leaves=0;
    double peak=0,initialpeak=0;
    bool edge(double a,double b,double cost,const Chart* chart,int level=0){
        double y=chart?chart->price(a,b):cost;
        double f=val(Sector(R,R,a,b),true);
        if(y<=f){initialpeak=max(initialpeak,y/f);leaves++;return true;}
        if(level>=18){
            printf("EDGE FAIL r %g k %d angle %.13g q %.9g cost %.9g v %.9g ratio %.9g\n",R,k,a,a*sqrt(KL*R),y,f,y/f);return false;
        }
        double v=.5*(a+b);assert(v>a&&v<b);
        return edge(a,v,cost,chart,level+1)&&edge(v,b,cost,chart,level+1);
    }
    bool circle(){
        double x=0;
        for(;;){
            const Chart* next=nullptr;
            for(auto& t:charts)if(t.k==k&&t.d==R-1600&&t.l<=x&&t.r>x&&(!next||t.r>next->r))next=&t;
            if(!next)break;
            if(!edge(x,next->r,0,next))return false;
            x=next->r;
        }
        for(auto& c:caps)if(c.R==R&&c.h>x){
            if(c.l>x){printf("gap %.17g %.17g\n",x,c.l);return false;}
            if(!edge(x,c.h,c.v[k],nullptr))return false;
            x=c.h;
        }
        assert(x==PIU);
        return true;
    }
    // At large radii a direct estimate on the sides is cheaper than
    // propagating the coarse cap from 6400. Match along q=4.45.
    void wings(double p,double q,double a,double b,int level=0){
        if(b<=a)return;
        Sector t(p,q,a,b);
        auto v=calc(t);
        if(v[3]<=20){leaves++;peak=max(peak,v[3]);return;}
        if(level>=30){
            printf("WING FAIL %.10g %.10g q %.9g %.10g\n",p,q,a*sqrt(p*KL),v[3]);
            throw 1;
        }
        if(log(q/p)>sqrt(p*KL)*(b-a)*.35){
            double m=sqrt(p*q);
            wings(p,m,a,b,level+1);wings(m,q,a,b,level+1);
        }else{
            double m=(a+b)*.5;
            wings(p,q,a,m,level+1);wings(p,q,m,b,level+1);
        }
    }
    bool cover(double p,double q,double a,double b,int depth=0){
        Sector t(p,q,a,b);
        double D=weights(t)[k],B=beta(t)[k],W=val(t,false),u=P(p);
        double h=1.0001*B*(W+u)/D;
        if(h<=20){leaves++;peak=max(peak,h);return true;}
        if(depth>=40){
            printf("FAIL %g %g k %d r %.10g angle %.10g q %.8g W %.6g P %.6g price %.7g\n",R,T,k,p,a,a*sqrt(KL*p),W*B/D,u*B/D,h);return false;
        }
        if( (q-p)/max(60.,p-1600)>(b-a)*sqrt(KL*p)*.65 ){
            double m=.5*(p+q);assert(m>p&&m<q);
            return cover(p,m,a,b,depth+1)&&cover(m,q,a,b,depth+1);
        }
        double m=.5*(a+b);assert(m>a&&m<b);
        return cover(p,q,a,m,depth+1)&&cover(p,q,m,b,depth+1);
    }
    bool run(){
        if(!circle())return false;
        for(size_t j=0;j+1<size(rr);j++){
            double a=max(R,rr[j]),b=min(T,rr[j+1]);
            if(a>=b)continue;
            if(R==6400&&k==3&&a>=10000){
                for(double x=a;x<b;){
                    double y=min(b,x*1.045),start=4.45/sqrt(KL*x);
                    if(!cover(x,y,0.,start+1.e-12))return false;
                    try{wings(x,y,start-1.e-12,initial(rr[j])+1.e-12);}
                    catch(int){return false;}
                    x=y;
                }
            }else if(!cover(a,b,0.,initial(rr[j])+1.e-12))return false;
        }
        printf("COVER %.12g %.12g k %d edge %.8g region %.8g leaves %ld\n",R,T,k,initialpeak,peak,leaves);
        return true;
    }
};
int main(int argc,char**argv){
    assert(argc==5);
    consts();btab();initrows();init(argv[4]);cPot=cEpot=0;makemasses();readcharts(argv[1]);loadcaps(argv[2]);
    ifstream pr("prices.txt");for(double& p:price){int j;pr>>j;assert(pr&&j>0&&j<1.e6);p=j*.1;}
    string s;ifstream f(argv[3]);
    int passed=0,failed=0;
    while(f>>s){
        Barrier z;int n;
        f>>z.R>>z.T>>z.k>>z.qtop>>n;
        assert(f&&s=="BEGIN"&&z.R>=1660&&z.R<z.T&&z.T<=300000&&z.k>=0&&z.k<4&&0<n&&n<500);
        for(int i=0;i<n;i++){
            Term t;f>>t.type>>t.x>>t.y>>t.c;
            assert(f&&t.c>=0&&t.c<1e6);
            if(t.type==1)assert(t.x>=0&&t.x<=1&&t.y>=1&&t.y<=1e6);
            else if(t.type==2)assert(hypot(t.x,t.y)<z.R-13);
            else assert(t.type==0);
            z.coeff.push_back(t);
        }
        if(z.run())passed++;else failed++;
    }
    arithmetic_check();
    printf("END %s %d passed %d failed cpu %.3f\n",passed&&!failed?"OK":"NOT-OK",passed,failed,double(clock())/CLOCKS_PER_SEC);
    return !passed||failed;
}

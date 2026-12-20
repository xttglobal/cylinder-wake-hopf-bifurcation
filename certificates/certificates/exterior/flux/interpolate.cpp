// Sector in the horizontal coordinate. Read BOUND logs for the full tensor.
#define OFF_NO_DRIVER
#include "offwake.cpp"
#include "prices.h"
#include <map>
using namespace std;
struct Circle{
    double d;
    vector<Chart> arcs;
    double cost(double ymin,double ymax)const{
        double lo=max(0.,asin(ymin/(1600+d))-2.e-12),hi=asin(ymax/(1600+d))+2.e-12;
        double x=lo,v=0;
        while(x<hi){
            const Chart* next=nullptr;
            for(auto& u:arcs)if(u.l<=x&&x<u.r&&(!next||next->r<u.r))next=&u;
            if(!next)return 1e100;
            v=max(v,next->price(x,min(next->r,hi)));
            x=next->r;
        }
        return v;
    }
};
struct Nodes{
    vector<int> j;
    vector<double> K;
    Nodes(vector<int> u,const vector<Circle>& c):j(u){
        assert(u.size()>=2&&u.size()<=40);
        for(int i:u){
            double k=1;
            for(int l:u)if(i!=l){
                double x=c[i].d,y=c[l].d;
                double w=abs(log(x/y))-1.6e-6*abs(x-y)-1.e-12;
                assert(w>1.e-6);
                k/=tanh(.6*w);
            }
            K.push_back(k*up);
        }
    }
};
struct Band{
    int k;
    vector<Circle> c;
    vector<vector<Nodes>> plans;
    double allowed=20;
    long tests=0,leaves=0,fails=0;
    double worst=0,rem=0;
    void init(int row,double bound){
        k=row;allowed=bound;map<double,vector<Chart>> m;
        for(auto& v:charts)if(v.k==k){assert(v.d<=400);m[v.d].push_back(v);}
        for(auto& u:m)c.push_back({u.first,u.second});
        int n=c.size();assert(n>1);
        plans.resize(n-1);
        for(int i=0;i<n-1;i++){
            auto add=[&](vector<int> a){
                vector<int> u;
                for(int l:a){
                    if(i>=l)u.push_back(i-l);
                    if(i+1+l<n)u.push_back(i+1+l);
                }
                plans[i].emplace_back(u,c);
            };
            add({0,2,4,7,9,11,12});
            add({0,2,4,6,8,10,12,14,16});
            add({0,1,3,5,7,9,11,13,15});
            add({0,1,3,5,6,8,10,11,13,15});
            add({0,1,2,4,5,7,8,10,11,13,15});
            add({0,1,2,3,4,5,7,8,9,10,11,13,15});
            add({0,2,5,8,10,12,14,16});
            for(int t=3;t<=17;t++){
                vector<int> a;for(int j=0;j<t;j++)a.push_back(j);
                add(a);
            }
        }
    }
    double H(double x,double a)const{
        double U[]={9000,1000,130,1000},V[]={0,75,7.3,75},C[]={1,.30,18,35},D[]={.5,1,1.5,1};
        const double sig=5*PI/12;
        auto term=[&](double b,double c){
            if(c==0)return 0.;
            if(abs(a-b)>1.19)return 1.e100;
            return c*pow(x,-b)/cos(sig*(a-b));
        };
        return up*C[k]*min(term(D[k],54000),term(0,U[k])+term(.5,V[k]));
    }
    double estimate(int idx,double l,double h,double y,double Y,double goal){
        const int n=c.size();
        vector<double> w(n),f(n),price(n,-1);
        int p=max(0,idx-16),q=min(n,idx+18);
        double mid=sqrt(l*h);
        for(int i=p;i<q;i++){
            double t=log(c[i].d/mid),a=.5*log(h/l);
            w[i]=tanh(.6*(abs(t)+a+1.e-12))*up;
            double v=max(0.,abs(t)-a-1.6e-6*max(abs(c[i].d-h),abs(c[i].d-l))-1.e-12);
            double z=exp(-1.2*v);
            f[i]=4*z/sqr(1+z)*up;
        }
        double best=1e100;
        for(double alpha:{.60,.9,.3,0.,1.08,1.5}){
            if(alpha>1.19&&k==0)continue;
            double r=H(l,alpha);
            vector<double> mul(n);
            for(int i=p;i<q;i++){
                double ratio=c[i].d/l;
                if(ratio<1)ratio*=exp(1.6e-6*(l-c[i].d));
                mul[i]=pow(ratio,alpha)*f[i];
            }
            for(auto& plan:plans[idx]){
                double B=1;
                for(int i:plan.j)B*=w[i];
                double v=r;
                if(v*B>=best)continue;
                for(int j=0;j<int(plan.j.size());j++){
                    int i=plan.j[j];
                    if(price[i]<0)price[i]=c[i].cost(y,Y);
                    if(price[i]>=1e90){v=1e200;break;}
                    v+=plan.K[j]*(price[i]*mul[i]/w[i]);
                    if(v*B>=best)break;
                }
                best=min(best,v*B*up);
                if(best<=goal)return best;
            }
        }
        return best;
    }
    bool tile(int idx,double l,double h,double a,double b,int dep=0){
        // d itself is a real variable in [l,h]. Enclose the two sums for Sector.
        Sector t(1600+l-1.e-11,1600+h+1.e-11,a,b);
        assert(l>=.0001&&h<=61&&a>=0&&b<=.0475&&t.yh<=80);
        double W=weights(t)[k],B=beta(t)[k],factor=B/W*1.0001;
        double v=estimate(idx,l,h,max(0.,t.yl),t.yh,allowed/factor)*factor;
        tests++;
        if(v<=allowed){leaves++;worst=max(worst,v);return true;}
        if(dep>=29){
            if(fails++<8)printf("FAIL k%d d %.10g %.10g a %.7g %.7g price %.9g\n",k,l,h,a*137,b*137,v);
            return false;
        }
        if(log(h/l)*36>(b-a)*137){
            double m=sqrt(l*h);assert(l<m&&m<h);
            return tile(idx,l,m,a,b,dep+1)&&tile(idx,m,h,a,b,dep+1);
        }
        double m=(a+b)*.5;assert(a<m&&m<b);
        return tile(idx,l,h,a,m,dep+1)&&tile(idx,l,h,m,b,dep+1);
    }
    bool run(double x,double y,double a,double b){
        assert(x<y&&a>=0&&a<b&&c.front().d<=x&&c.back().d>=y);
        bool ok=true;
        for(int i=0;i+1<int(c.size());i++){
            double l=max(x,c[i].d),h=min(y,c[i+1].d);
            if(l>=h)continue;
            if(!tile(i,l,h,max(0.,a/137-1.e-12),b/137+1.e-12)){
                printf("bad gap k%d i %d d %.9g %.9g\n",k,i,l,h);
                ok=false;
            }
        }
        printf("%s k %d d [%.17g,%.17g] width [%.7g,%.7g] max %.9g limit %.9g tests %ld leaves %ld cpu %.2f\n",ok?"PASS":"FAIL",k,x,y,a,b,worst,allowed,tests,leaves,double(clock())/CLOCKS_PER_SEC);fflush(stdout);
        return ok;
    }
};
#ifndef BAND_NO_DRIVER
int main(int argc,char**argv){
    assert(argc>=8&&(argc-2)%6==0);
    consts();btab();initrows();readcharts(argv[1]);
    int bad=0;
    for(int i=2;i<argc;i+=6){
        Band t;t.init(atoi(argv[i]),atof(argv[i+5]));
        if(!t.run(atof(argv[i+1]),atof(argv[i+2]),atof(argv[i+3]),atof(argv[i+4])))bad++;
    }
    arithmetic_check();
    puts(bad?"END NOT-OK":"END OK");return bad!=0;
}
#endif

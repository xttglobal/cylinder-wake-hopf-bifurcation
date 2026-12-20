// Off-axis estimates in harmonic.md. Use -ffp-contract=off, asserts enabled.
#define INC_NO_DRIVER
#include "incidents.cpp"
#include <sys/resource.h>
#include "taper.h"
using Four=array<double,4>;
struct Dens {
    double w,g,h,k;
    void include(Dens x){w=max(w,x.w);g=max(g,x.g);h=max(h,x.h);k=max(k,x.k);}
};
struct Mass {
    double w2=0,g=0,g2=0,h=0,k=0,h2=0,k2=0;
    void add(Dens x,double v,double r){
        w2+=v*sqr(x.w);g+=v*x.g;g2+=v*sqr(r*x.g);
        h+=v*x.h;k+=v*x.k;h2+=v*sqr(r*x.h);k2+=v*sqr(r*x.k);
    }
};
struct Bin:Sector {
    Mass m;
    Bin(double r,double s,double a,double b):Sector(r,s,a,b){}
};
vector<Bin> bins;
vector<double> rs,ts;
int nrad,nang;
vector<Dens> data0;
Dens& datum(int i,int j){return data0[i*nang+j];}
double price[120];
void init(const char *fn){
    ifstream pr("prices.txt");for(double& p:price){int j;pr>>j;assert(pr&&j>0);p=j*.1;}
    ifstream f(fn,ios::binary);auto read=[&](double* p,int n){f.read((char*)p,n*sizeof(double));assert(f);};
    double sz[2];read(sz,2);nrad=sz[0];nang=sz[1];assert(nrad==215&&nang==679);
    rs.resize(nrad+1);ts.resize(nang+1);read(rs.data(),nrad+1);read(ts.data(),nang+1);
    assert(rs.front()==1&&rs.back()==1600&&ts.front()==0&&ts.back()>=PI-1e-14);
    data0.resize(nrad*nang);
    for(int i=0;i<nrad;i++){
        assert(rs[i+1]>rs[i]);
        for(int j=0;j<nang;j++){
            assert(ts[j+1]>ts[j]);Four a;read(a.data(),4);
            for(double v:a)assert(v>0&&v<7000);
            double r=rs[i]*dn;
            datum(i,j)={a[0]/r,a[1]/sqr(r),a[2]/sqr(r),a[3]/sqr(r)};
        }
    }
    assert(f.peek()==EOF);
    for(int i=0;i<nrad;){
        int k=i+1;
        while(k<nrad&&rs[k+1]<rs[i]*(rs[i]<200?1.35:rs[i]<1000?1.07:1.003))k++;
        for(int j=0;j<nang;){
            int l=j+1;double span=rs[i]<30?.15:max(.1/sqrt(KL*rs[i]),min(.0025,ts[j]*.06));
            while(l<nang&&ts[l+1]<ts[j]+span)l++;
            double r=rs[i]*(1-1e-12),s=min(1600.,rs[k]*(1+1e-12));
            Bin z(r,s,ts[j]-1e-12,ts[l]+1e-12);
            for(int u=i;u<k;u++)for(int v=j;v<l;v++){
                double a=(rs[u+1]-rs[u]+4e-12*rs[u+1])*(rs[u+1]+rs[u])*.5*(ts[v+1]-ts[v]+3e-12)*up;
                z.m.add(datum(u,v),a,rs[u+1]*up);
            }
            Bin y(r,s,-z.b,-z.a);y.m=z.m;bins.push_back(z);bins.push_back(y);
            j=l;
        }
        i=k;
    }
}
Dens local(const Sector& t,I X,I Y,double& R,double floor=1){
    double pad=5.e-12*t.q;
    double l=t.xl-X.hi-pad,h=t.xh-X.lo+pad;
    double a=max({0.,t.yl-Y.hi-pad,Y.lo-t.yh-pad}),b=max(abs(t.yh-Y.lo),abs(t.yl-Y.hi))+pad;
    double r=hypot(max({0.,l,-h}),a)*dn;
    R=min(1600.,hypot(max(abs(l),abs(h)),b)*up);
    if(r>1600||R<floor)return {};
    r=max(r,floor*dn);
    double p=max(0.,atan2(h>=0?a:b,h)-1e-10);
    double q=min(PIU,atan2(l>=0?b:a,l)+1e-10);
    int j0=max(0,int(lower_bound(ts.begin(),ts.end(),p)-ts.begin())-1);
    int j1=min(nang,int(upper_bound(ts.begin(),ts.end(),q)-ts.begin()));
    Dens d={};
    int i0=max(0,int(lower_bound(rs.begin(),rs.end(),r)-rs.begin())-1);
    for(int i=i0;i<nrad&&rs[i]<=R*up;i++)
        for(int j=j0;j<j1;j++)d.include(datum(i,j));
    assert(d.g>0);return d;
}
struct Bound{
    Four w={},u={},v={};
    void add(int i,const Mass& m,double e,double f,double z){
        w[i]+=m.w2*sqr(z);u[i]+=min(m.g*z,m.h*e+m.k*f);
        v[i]+=min(m.g2*sqr(z),sqr(sqrt(m.h2)*e+sqrt(m.k2)*f));
    }
    void add(const Kernel& a,const Mass& m){
        Row z=Kernel(a).rows();
        add(0,m,a.e,a.f,z[0]);add(1,m,a.f,a.g,z[1]);
        add(2,m,hypot(a.l,a.m),hypot(a.m,a.n),z[2]);
        add(3,m,a.h,a.l,z[3]);
    }
    void pot(const Mass& m,double g,double h){
        for(int i=0;i<4;i++){
            double y=i<2?g:h;w[i]+=m.w2*sqr(y);u[i]+=m.g*y;v[i]+=m.g2*sqr(y);
        }
    }
    Four val()const{
        Four a;
        for(int i=0;i<4;i++)a[i]=2.4*LH*(sqrt(w[i])+min({3*u[i]+1e-8*sqrt(v[i]),2.03*u[i]+.00057*sqrt(v[i]),1.72*u[i]+.01534*sqrt(v[i]),1.82*u[i]+.00485*sqrt(v[i])}));
        return a;
    }
};
// D>=1, wake alone. Drop the potential constants in Ebar and L14.
Kernel wake(double lo,double tau){
    assert(lo>=.5);return Kernel(lo,tau,0);
}
void pot(Bound& b,const Sector& t,double r,double D,const Mass& m){
    double z=min(1.,r/t.p*up),z40=pow(z,40),y=t.q/D;
    double v=z40*z40*sqr(min(1.,(1+pow(z,21))*y/21));
    double a=z40*sqr(min(1.,(1+pow(z,11))*y/11));
    double h=min(a*(2+a),1+7260*sqr(D/t.p)); // see note for the use of a distance lower bound
    b.pot(m,.0068*v/D,.0068*h/sqr(D));
}
#include "displacement.h"
void far(const Sector& t,Bound& w,Bound& p,double L,Taper* a,Taper* b){
    Bound inner,outer,disp;
    bool alt=t.q<8300;
    double floor=400;
    if(alt){
        for(auto& z:zones)if(z.h>=(t.p-1600)*dn&&z.l<=(t.q+1600)*up){
            double R;
            for(I y:{z.Y,{-z.Y.hi,-z.Y.lo}}){
                Dens m=local(t,z.X,y,R,floor);
                if(m.w>0)z.k.apply(disp,m,R);
            }
        }
    }
    for(auto& z:bins){
        double d=distance(t,z);
        double lo=max(1.,d),tau=tau_lo(t,z,lo);
        if(tau<210)(z.p<floor?inner:outer).add(wake(lo,tau),z.m);
        lo=max(L,d);
        if(a&&b)p.pot(z.m,a->value(t,z,lo),b->value(t,z,lo));
        else if(z.q/t.p>1e-3)pot(p,t,z.q,lo,z.m);
        else pot(p,t,.001*t.p,lo,z.m);
    }
    for(int i=0;i<4;i++){
        w.w[i]=inner.w[i]+(alt?min(outer.w[i],disp.w[i]):outer.w[i]);
        w.u[i]=inner.u[i]+(alt?min(outer.u[i],disp.u[i]):outer.u[i]);
        w.v[i]=inner.v[i]+(alt?min(outer.v[i],disp.v[i]):outer.v[i]);
    }
}
void inner(const Sector& t,Bound& w,Bound& p,double L,double step,Taper* v,Taper* h0){
    double d=max(1.,(t.p-1600)*dn);
    for(double a=d;a<L;){
        double b=min(L,a*(1+step)),R;
        Dens y=local(t,{-b,b},{-b,b},R);
        Mass m;m.add(y,PI*(b-a)*(b+a)*up,R);
        if(v&&h0)p.pot(m,.0068*(1/a+v->C/t.p),.0068*(1/sqr(a)+h0->C/sqr(t.p)));else pot(p,t,R,a,m);
        a=b;
    }
}
Four lift(const Sector& t){
    double R=t.p-2,ir=1/R,b=sqrt(ir);
    double x=pos(sqrt(KL*t.sl)-2*sqrt(KH/(2*R))-1.e-10);
    Kernel k=wake(R*dn,2*x*x*dn);Row Y=k.rows();
    double e=hpmax(x,0),h=hpmax(x,1),v=hpmax(x,2);
    double B=v+.245*h+.016*e,C=.416*h+.052*e,CC=sqr(.416)*v+2*.416*.052*h+sqr(.052)*e;
    double aa=.031*(11.75*CC+1.03*e);
    double c=.031*(1.02*B+2.60*e);
    double dd=.031*(2.04*B+2.10*e);
    double f=.031*(23.6*C+2.1*b*e);
    double q=1.415*b/.05;
    Four J={hypot(hypot(k.l,k.m),Y[3]),hypot(hypot(k.m,k.n),Y[4]),q*ir*b*sqrt(aa*aa+2*c*c+dd*dd),q*ir*hypot(f,b*aa)};
    Four result;
    for(int i=0;i<4;i++){
        double H=14.91*Y[i]+46*J[i],L=3.54*Y[i]+14*J[i];
        result[i]=2.4*(H+LH*(2.11*L+1.11*.8*H))+1e-60;
    }
    return result;
}
Four prefix(const Sector& t){
    double a=0,b=0,z=1;
    for(int i=0;i<120;i++){a+=z*price[i];b+=(i+1)*z*price[i];z*=1600/t.p;}
    a*=.0068/t.p;b*=.0068/sqr(t.p);
    return {a,a,b,b};
}
Four calc(const Sector& t,bool verbose=false){
    Bound w,p;
    double L=20;
    bool use=t.b<.134&&t.q<1750;
#ifdef THIN
    if(t.a<3.8/137)use=false;
#endif
    Taper* x=nullptr,*y=nullptr;
    if(use){
        x=new Taper(t,20,2,0);y=new Taper(t,15,2,t.p<1610?35:5);
    }
    far(t,w,p,L,x,y);inner(t,w,p,L,.12,x,y);
    singular(t,w,.0068/t.p*(use?x->C:120),.0068/sqr(t.p)*(use?y->C:7260));
    Row den=weights(t),be=beta(t);
    Four a=prefix(t),b=lift(t),c=w.val(),d=p.val(),v;
    if(use){
        a={x->B,x->B,y->B,y->B};
        delete x;delete y;
    }
    for(int i=0;i<4;i++){
        double g=be[i]/den[i]*1.0001;
#ifdef ENERGY_TWO
        // The harmonic prefix keeps its original price. Lift, wake and
        // rational remainder are all zero-trial bounds linear in energy.
        v[i]=(a[i]+.833334*(b[i]+c[i]+d[i])+1e-25)*g;
#else
        v[i]=(a[i]+b[i]+c[i]+d[i]+1e-25)*g;
#endif
        if(verbose)printf(" k%d %.6g  poly %.5g lift %.5g wake %.5g (w %.4g u %.4g) pot %.5g (w %.4g u %.4g) beta %.4g den %.4g\n",i,v[i],g*a[i],g*b[i],g*c[i],2.4*LH*g*sqrt(w.w[i]),2.4*LH*g*w.u[i],g*d[i],2.4*LH*g*sqrt(p.w[i]),2.4*LH*g*p.u[i],be[i],den[i]);
    }
    return v;
}
#include "exterior.inc"
#ifndef OFF_NO_DRIVER
int main(int argc,char**argv){
    consts();btab();initrows();init(argv[1]);
    cPot=cEpot=0;makemasses();
    printf("bins %zu\n",bins.size());
    if(argc>=5&&string(argv[2])=="cover")return exterior(argc,argv);
    for(int i=2;i+3<argc;i+=4){
        double a=atof(argv[i]),b=atof(argv[i+1]),q=atof(argv[i+2]),z=atof(argv[i+3]);
        printf("d %.6g %.6g q %.6g %.6g\n",a,b,q,z);
        calc(Sector(1600+a,1600+b,q/sqrt(KH*(1600+b)),min(PIU,z/sqrt(KL*(1600+a)))),true);
    }
    rusage u;getrusage(RUSAGE_SELF,&u);
    printf("seconds %.3g peak KiB %ld\n",double(clock())/CLOCKS_PER_SEC,u.ru_maxrss);
}
#endif

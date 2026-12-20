// Incident observation inequalities of feedback.md. Compile with
// -O3 -ffp-contract=off. Physical wake along the positive horizontal axis.
#define main gradient_main
#define Cell TargetD4
#include "../tpc/d4c.cpp"
#undef Cell
#undef main
#include <array>
#include <fstream>
#include <cassert>
#include <sstream>
using Row=array<double,5>;
using Table=array<Row,3>;
constexpr double up=1.0000001,dn=.9999999;
double sqr(double x){return x*x;}
double pos(double x){return max(0.,x);}
struct Sector{
    double p,q,a,b,xl,xh,yl,yh,sl,sh;
    Sector(double r,double R,double l,double h):p(r),q(R),a(l-1e-13),b(h+1e-13){
        I d{a,b},x=mk(p,q)*icos(d),y=mk(p,q)*isin(d),s=mk(2*p,2*q)*isin2h(d);
        xl=x.lo-1e-13*q;xh=x.hi+1e-13*q;
        yl=y.lo-1e-13*q;yh=y.hi+1e-13*q;
        sl=max(0.,s.lo-1e-13*q);sh=s.hi+1e-13*q;
    }
};
struct Cell:Sector{
    double area,f[2][3];
    Cell(double p,double q,double a,double b,const double* z):Sector(p,q,a,b){
        area=(q-p)*q*(b-a+3e-13)*up;
        for(int i=0;i<2;i++)for(int j=0;j<3;j++)f[i][j]=z[3*i+j];
    }
};
vector<Cell> src;
double Ac[3],gc0[3];
void load(const char* fn){
    ifstream in(fn,ios::binary);auto read=[&](double* a,int n){in.read((char*)a,n*sizeof(double));assert(in);};
    double sz[2];read(sz,2);int n=sz[0],m=sz[1];assert(10<n&&n<2000&&10<m&&m<2000);
    vector<double>x(n+1),t(m+1);read(x.data(),n+1);read(t.data(),m+1);
    assert(x[0]==2&&x[n]==1600&&t[0]==0&&t[m]>=PI);
    for(int i=0;i<n;i++)for(int j=0;j<m;j++){
        double z[6];read(z,6);for(double a:z)assert(a>0&&a<1e5);
        assert(x[i]<x[i+1]&&t[j]<t[j+1]);
        src.emplace_back(x[i],x[i+1],t[j],t[j+1],z);
        src.emplace_back(x[i],x[i+1],-t[j+1],-t[j],z);
    }
    read(Ac,3);read(gc0,3);
    for(int i=0;i<3;i++)assert(Ac[i]>0&&gc0[i]>0);
    assert(in.peek()==EOF);
}
// Average upper bound for 1/R using the radial gap and a centered
// interval in angle. Valid for arbitrary target sectors. Area is charged
// with q dp dtheta. Width is widened again at the edges.
double invavg(const Sector& t,const Sector& u){
    double gap=max(0.,t.p-u.q),d=u.q-u.p;
    double delta=max(abs(t.a-u.b),abs(t.b-u.a));
    double sigma=sqrt(t.p*u.p)*max(.63661,1-sqr(delta)/24)*dn;
    double v=.5*sigma*(u.b-u.a-4e-14);assert(v>0);
    // integral_0^d asinh(v/z) dz / (d*v)
    double n=(asinh(v/d)/v+asinh(d/v)/d)*up;
    return gap>0?min(n,asinh(v/gap)/v*up):n;
}
struct Kernel{
    double e,f,g,l,m,n,h;
    // e,f,g the value matrix. l,m,n the first derivative matrix,
    // h the transverse derivative of E11.
    Kernel(double R,double tau,double invR){
        if(R<.5){
            double s=sqrt(invR);
            e=g=.0584*s+.0068*invR;f=.0292*s+.0068*invR;
            l=m=n=h=.601*invR;
            return;
        }
        EV v=Ebar(R,tau);KV k=L14(R,psib(tau));
        e=v.e11;f=v.e12;g=v.e22;
        l=k.A;m=k.B1;n=k.C;h=k.B2;
    }
    Row rows(){
        return {hypot(e,f),hypot(f,g),sqrt(l*l+2*m*m+n*n),hypot(h,l),hypot(l,m)};
    }
};
double distance(const Sector& t,const Sector& u){
    double a=t.a-u.b,b=t.b-u.a;
    double gap=max(0.,min(max(a,-b),2*PI-max(abs(a),abs(b)))-1e-13);
    return sqrt(sqr(t.p-u.q)+4*t.p*u.p*sqr(sin(gap*.5)))*dn;
}
double tau_lo(const Sector& t,const Sector& u,double lo){
    double x=t.xh-u.xl,y=max({0.,u.yl-t.yh,t.yl-u.yh});
    double s=max({0.,t.sl-u.sh,lo-x});
    if(y>0){
        double D=hypot(max(abs(x),abs(t.xl-u.xh)),max(abs(t.yh-u.yl),abs(u.yh-t.yl)))*up;
        s=max(s,y*y/(D+max(0.,x)));
    }
    return LL*dn*max(0.,s-2.e-13*(t.q+u.q));
}
double nearScale=.22;
long visits=0;
void accumulate(const Sector& t,const Cell& u,Table &v,double P2[3],int depth=0){
    double lo=distance(t,u),s=tau_lo(t,u,lo);
    double iv=lo<.5?min(lo>0?1/lo:1.e80,invavg(t,u)):0;
    Kernel k(lo,s,iv);
    if(lo<18){
        visits++;
        double r=u.q-u.p,z=u.q*(u.b-u.a),h=max(nearScale*max(.001,lo),.4*max(t.q-t.p,t.q*(t.b-t.a)));
        if(depth<15&&max(r,z)>h){
            auto go=[&](double p,double q,double a,double b){
                double z[6];for(int j=0;j<6;j++)z[j]=u.f[j/3][j%3];Cell c(p,q,a,b,z);accumulate(t,c,v,P2,depth+1);
            };
            if(r>z){double m=(u.p+u.q)/2;go(u.p,m,u.a,u.b);go(m,u.q,u.a,u.b);}
            else {double m=(u.a+u.b)/2;go(u.p,u.q,u.a,m);go(u.p,u.q,m,u.b);}
            return;
        }
        if(lo>1.e-4){
            double xl=t.xl-u.xh,xh=t.xh-u.xl;
            double yl=t.yl-u.yh,yh=t.yh-u.yl;
            double hi=hypot(max(abs(xl),abs(xh)),max(abs(yl),abs(yh)))*up;
            double a=max({0.,yl,-yh}),b=max(abs(yl),abs(yh));
            double angle0=max(0.,atan2(xh>=0?a:b,xh)-1e-10);
            double angle1=min(PIU,atan2(xl>=0?b:a,xl)+1e-10);
            AD A=angd(angle0,angle1);
            double tl=lo*KL*dn,th=hi*KH*up;
            PV p=pval(A,tl,th);
            double den=4*PI*lo*dn;
            k.e=min(k.e,p.e11/(4*PI)*up);k.f=min(k.f,p.e2/(4*PI)*up);k.g=min(k.g,p.e22/(4*PI)*up);
            k.l=min(k.l,p.A/den);k.n=min(k.n,p.C/den);k.h=min(k.h,p.B2/den);
            k.m=min(k.m,p.B1/den);
            double pl,ph,vl,vh,ql,qh;
            if(btl(tl,th,pl,ph,vl,vh,ql,qh)){
                I E=wl(exp(-min(300.,th*A.bh)),exp(-min(300.,tl*A.bl)));
                if(th*A.bh>=300.)E.lo=0;
                I D=(E*mk(vl,vh)-mk(1,1))*wl(1/th,1/tl);
                I B1=E*(mk(A.bl,A.bh)*mk(pl,ph)+mk(ql,qh))+mk(2*A.cl,2*A.ch)*D;
                k.m=min(k.m,(A.sa*max(abs(B1.lo),abs(B1.hi))+1e-11)/den);
            }
        }
    }
    for(int j=0;j<3;j++){
        double p=u.f[0][j]*u.area,q=u.f[1][j]*u.area;
        auto& a=v[j];
        a[0]+=k.e*p+k.f*q;a[1]+=k.f*p+k.g*q;
        a[2]+=k.l*p+k.m*q;P2[j]+=k.m*p+k.n*q;
        a[3]+=k.h*p+k.l*q;a[4]+=k.l*p+k.m*q;
    }
}
double hpmax(double t,int j){
    double h=max(t,sqrt(double(j)));
    return pow(h,j)*exp(-min(h*h/2,300.))*up;
}
// sup |phi| and sup |grad phi|_F on the lift disc
void wall(const Sector& t,Row& Y,Row& J){
    double R=t.p-2,ir=1/R,b=sqrt(ir);
    double x=pos(sqrt(KL*t.sl)-2*sqrt(KH/(2*R))-1.e-10);
    Kernel k(R*dn,2*x*x*dn,0);Y=k.rows();
    double e=hpmax(x,0),h=hpmax(x,1),v=hpmax(x,2);
    double B=v+.245*h+.016*e,C=.416*h+.052*e,CC=sqr(.416)*v+2*.416*.052*h+sqr(.052)*e;
    double a=.031*(11.75*CC+1.03*e)+.007*b;
    double c=.031*(1.02*B+2.60*e)+.014*b;
    double d=.031*(2.04*B+2.10*e)+.007*b;
    double f=.031*(23.6*C+2.1*b*e)+.014*ir;
    double q=1.415*b/.05;
    J[0]=hypot(hypot(k.l,k.m),Y[3]);
    J[1]=hypot(hypot(k.m,k.n),Y[4]);
    J[2]=q*ir*b*sqrt(a*a+2*c*c+d*d);
    J[3]=q*ir*hypot(f,b*a);
    J[4]=q*ir*b*hypot(a,c);
}
Table obs(const Sector& t,Table *wprice=nullptr){
    Table v={};double p[3]={};for(const auto& u:src)accumulate(t,u,v,p);
    Row Y,J;wall(t,Y,J);
    for(int j=0;j<3;j++){
        v[j][2]=hypot(v[j][2],p[j]);
        double a=Ac[j],g=gc0[j],U=5.31*a+14*g,H=14.91*a+46*g;
        for(int k=0;k<5;k++){
            double V=5.31*Y[k]+14*J[k],L=3.54*Y[k]+14*J[k],D=14.91*Y[k]+46*J[k];
            double w=H*D+LH*(H*L+1.11*(H*V+U*D+4*PI*(a+2*g)*Y[k]));
            v[j][k]+=w;if(wprice)(*wprice)[j][k]=w;
        }
    }
    return v;
}
Row weights(const Sector& t){
    double h[5];hk(t.q-1600,t.sl*LL,h);Row out;
    for(int k=0;k<5;k++)out[k]=max(1.,min(t.p,RE)/R2)*AL[k]*h[k]*pow(1+t.q,-AA[k])*pow(1+LH*t.sh,-BB[k])*dn;
    return out;
}
void test(double a,double b,double q,double z){
    Sector t(1600+a,1600+b,q/sqrt(KH*(1600+b)),z/sqrt(KL*(1600+a)));
    Table w;Table v=obs(t,&w);
    Row d=weights(t);
    printf("d=[%.8g,%.8g] q=[%.6g,%.6g]\n",a,b,q,z);
    for(int j=0;j<3;j++){
        for(int i=0;i<5;i++)printf(" %7.4f",v[j][i]/d[i]);
        printf(" wall");
        for(int i=0;i<5;i++)printf(" %.4f",w[j][i]/d[i]);puts("");
    }
}
#include "sweep.inc"
int main(int argc,char**argv){
    assert(argc>=5);consts();btab();load(argv[1]);
    if(string(argv[2])=="cover")return cover(argc,argv);
    for(int i=2;i+3<argc;i+=4)test(atof(argv[i]),atof(argv[i+1]),atof(argv[i+2]),atof(argv[i+3]));
    printf("near %ld seconds %.3f\n",visits,double(clock())/CLOCKS_PER_SEC);
}

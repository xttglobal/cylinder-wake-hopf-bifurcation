// Polynomial-in-angle witness for the Cartesian longitudinal derivative.
// Reuse the one-point code for the scalar quadrature axes and the flux basis.
#include "witness.cpp"
#include <array>
namespace moving {
#include "angular.h"
#ifdef WAKE
#include "convex.h"
#else
constexpr int parts=1;
inline double sq(T v){double s=v.hi();return s*s;}
inline void squares(double* acc,int j,double wt,const T& v){acc[j]+=wt*sq(v);}
#endif
template<int m> T dotp(const T* a,const I* b){
    T z;for(int i=0;i<m;i++)z=z+b[i]*a[i];return z;
}
struct FlowPt {
    T ang[9],C,S;
    void init(I c,I s,const Rotation& g,I y,const I* bounds,double alpha,double half){
        C=c*g.c-s*g.s;S=s*g.c+c*g.s;
        T X(I(alpha)+y-bounds[0]);
        X.a[1]=half;X=(2*inv(bounds[1]-bounds[0]))*X-1.;
        ang[0]=T(1);ang[1]=X;
        for(int k=2;k<9;k++)ang[k]=2.*(X*ang[k-1])-ang[k-2];
    }
    T val(const I* f)const{return dotp<9>(ang,f);}
};
void point(const Axis& X,const Axis& Y,I r,I ir,I c,I s,int row,bool inner,bool wall,bool fluid,
           const double* K,I dest,I scale,const Rotation& G,const T& baseE,const FlowPt& W,
#ifdef WAKE
           const double* line,
#endif
           const I g[5][9],const T v[3][4],const Stress S[2][N],double* acc){
    T q=dotp<4>(v[1],Y.H[0]),t=dotp<4>(v[0],Y.H[1]);
    T qq=dotp<4>(v[2],Y.H[0]),qt=dotp<4>(v[1],Y.H[1]),tt=dotp<4>(v[0],Y.H[2]);
    T z0=ir*(c*t+s*q),z1=ir*(s*t-c*q);
    T a=ir*(c*qt+s*qq)-z0,b=ir*(c*tt-s*t+c*q+s*qt);
    T d=ir*(s*qt-c*qq)-z1,e=ir*(s*tt+c*t+s*qt);
    double w=X.wt.hi()*Y.wt.hi();
#ifndef WAKE
    I rel=lambda/LHmid;
    a=rel*a;b=rel*b;d=rel*d;e=rel*e;
#endif
    squares(acc,0,w,a);squares(acc,0,w,b);squares(acc,0,w,d);squares(acc,0,w,e);
    z0=lambda*z0;z1=lambda*z1;
    T p0,p1;
    if(inner){
        I x=r*c,y=r*s;
        KernelT o(dest-x,-y,G,K,row,wall);
        auto rot=[&](T *v,int i){return scale*(i?G.c*v[1]-G.s*v[0]:G.c*v[0]+G.s*v[1]);};
        p0=rot(o.v,0);p1=rot(o.v,1);
        if(wall){
            I u=r-1.,j=2.-r;
            I chi=j*j*j*(1.+3*u+6*u*u),cp=-30*u*u*j*j,cpp=60*u*j*(u-j);
#ifdef WAKE
            T ps;
            for(int t=0;t<6;t++){
                I h(line[t],line[t+6]),wt(line[t+12],line[t+18]);
                KernelT l(dest-h*x,-h*y,G,K,row,false);
                ps=ps+wt*(y*rot(l.v,0)-x*rot(l.v,1));
            }
            ps.pad(1.e-15*scale.hi());
#else
            T ps=(o.psi-baseE)*scale;
#endif
            T l0=chi*p0+cp*s*ps,l1=chi*p1-cp*c*ps;
            T px=y*p0-x*p1,py=x*p0+y*p1;
            T hx=r*W.C,hy=r*W.S;
            T v0=rot(o.dx,0),v1=rot(o.dy,0),u0=rot(o.dx,1),u1=rot(o.dy,1);
            a=a+r*cp*p0-chi*(hx*v0+hy*v1)+s*(r*cpp*ps+cp*px);
            b=b+chi*(hy*v0-hx*v1)+cp*(c*ps+s*py);
            d=d+r*cp*p1-chi*(hx*u0+hy*u1)-c*(r*cpp*ps+cp*px);
            e=e+chi*(hy*u0-hx*u1)+cp*(s*ps-c*py);
#ifdef WAKE
            z0=z0+lambda*l0;z1=z1+lambda*l1;
#else
            z0=z0+LHmid*l0;z1=z1+LHmid*l1;
#endif
        }
#ifdef WAKE
        p0=lambda*p0;p1=lambda*p1;
#else
        p0=LHmid*p0;p1=LHmid*p1;
#endif
    }
#ifdef WAKE
    squares(acc,4,w,a);squares(acc,4,w,b);squares(acc,4,w,d);squares(acc,4,w,e);
#endif
    T f0,f1;
    a=a+r*(W.C*z0);b=b-r*(W.S*z0);
    d=d+r*(W.C*z1);e=e-r*(W.S*z1);
    if(fluid){
        p0=p0-z0;p1=p1-z1;
        squares(acc,3,w,p0);squares(acc,3,w,p1);
        I h=X.x;
        T P=W.val(g[0])+(2*h-1.)*ir*W.S;
        T U=W.val(g[1])-(1.+2*h)*ir*W.C;
        T PP=W.val(g[2])+(3.-2*h)*ir*W.S;
        T PT=W.val(g[3])+(2*h-1.)*ir*W.C;
        T TT=W.val(g[4])+(1.+2*h)*ir*W.S;
        T A=PT-U,B=TT+P,C=P-PP;
        T pr=c*p0+s*p1,pt=c*p1-s*p0;
        T fr=A*pr+C*pt,ft=B*pr-A*pt;
        f0=c*fr-s*ft;f1=s*fr+c*ft;
        a=a-U*p0;b=b+P*p0;d=d-U*p1;e=e+P*p1;
    }
    auto add=[&](int j,T& x,T& y,T& f){
        T rx,ry,rd;
        for(int k=0;k<N;k++){
            I u,v,g;S[j][k].at(Y,u,v,g);
            rx.a[k]=u.c;ry.a[k]=v.c;rd.a[k]=g.c;
            rx.r+=u.r;ry.r+=v.r;rd.r+=g.r;
        }
        rx.pad(0);ry.pad(0);rd.pad(0);
        x=x+rx;y=y+ry;f=f-rd;
    };
    add(0,a,b,f0);add(1,d,e,f1);
    squares(acc,1,.5*w,c*a-s*b-s*d-c*e);squares(acc,1,w,s*a+c*b);squares(acc,1,w,c*d-s*e);
    squares(acc,2,w,f0);squares(acc,2,w,f1);
#ifndef WAKE
    acc[4]+=w*(f0.r*f0.r+f1.r*f1.r);
#endif
}
extern "C" void angular(int n,int count,const double* tab,const double* rule,int row,
                          const I* boxes,const int* map,const double* dofs,const double* poly,
                          const double* flow,double* out,const double* cfg){
    I dest=I(1600)+I(cfg[2]),scale=inv(I(cfg[3]));
    Rotation G(cfg[0],cfg[1]);
#ifdef WAKE
    T baseE;
#else
    T baseE=KernelT(dest,I(0),G,tab,row,true).psi;
#endif
#ifdef WAKE
    int ny=int(cfg[28]);const double* yrule=rule+4*n;
#else
    int ny=n;const double* yrule=rule;
#endif
    assert(std::fegetround()==FE_TONEAREST);
    std::feclearexcept(FE_ALL_EXCEPT);
    for(int k=0;k<count;k++,boxes+=12,map+=5,out+=5*parts){
        const double* co=dofs+34*N*map[0];const double* p=poly+128*N*map[0];const double* w=flow+405*map[1];
        bool inner=map[2],wall=map[3],fluid=map[4];
        I dx=boxes[1]-boxes[0],dy=boxes[3]-boxes[2];
        vector<Axis> X(n),Y(ny);
        vector<I> c(ny),s(ny);
        vector<FlowPt> ar(ny);
        auto fill=[](Axis& a,const I* b,const double* rule,int i,int n){
            I u(rule[i],rule[i+n]),wt(rule[i+2*n],rule[i+3*n]);
            a.fill(b[8]+(b[9]-b[8])*u,wt,b[0],b[1]-b[0],b[4],b[5]-b[4]);
        };
        for(int i=0;i<n;i++)fill(X[i],boxes,rule,i,n);
        for(int i=0;i<ny;i++){
            fill(Y[i],boxes+2,yrule,i,ny);cs(Y[i].x,c[i],s[i]);
            ar[i].init(c[i],s[i],G,Y[i].x,boxes+6,cfg[0],cfg[1]);
        }
        double cc[N][34],pp[N][128];
        for(int i=0;i<N;i++){
            for(int l=0;l<34;l++)cc[i][l]=co[l*N+i];
            for(int l=0;l<128;l++)pp[i][l]=p[l*N+i];
        }
        for(int i=0;i<n;i++){
            const auto& a=X[i];I r=expi(a.x),ir=inv(r);
            I g[5][9];T v[3][4];Stress S[2][N];
            if(fluid)for(int l=0;l<5;l++)for(int h=0;h<9;h++)for(int j=0;j<9;j++)
                g[l][j]=g[l][j]+I(w[l*81+h*9+j])*a.cheb[h];
            for(int l=0;l<3;l++)for(int h=0;h<4;h++)for(int j=0;j<4;j++)
                v[l][j]=v[l][j]+model(co+(4*h+j)*N)*a.H[l][h];
            for(int l=0;l<2;l++)for(int j=0;j<N;j++)S[l][j].start(a,dx,dy,cc[j]+16+9*l,pp[j]+64*l);
            for(int j=0;j<ny;j++)
                point(a,Y[j],r,ir,c[j],s[j],row,inner,wall,fluid,tab,dest,scale,G,baseE,ar[j],
#ifdef WAKE
                      cfg+4,
#endif
                      g,v,S,out);
        }
        for(int j=0;j<5*parts;j++)out[j]=(out[j]+1.e-230)*1.000000001;
    }
    assert(!std::fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
}
}

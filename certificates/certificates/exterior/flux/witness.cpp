// Evaluate the fixed polynomial witness, normalized first derivative rows.
#include "elementary.h"
#include <cfenv>
#include <vector>
using namespace std;
struct Axis{
    I x,wt,u,cheb[9],leg[9],anti[8],H[3][4],B[2][3];
    void fill(I coord,I w,I a,I h,I aa,I hh){
        x=coord;wt=w;u=(x-a)/h;
        I C=2*((x-aa)/hh)-1;
        cheb[0]=1;cheb[1]=C;
        for(int j=2;j<=8;++j)cheb[j]=2*C*cheb[j-1]-cheb[j-2];
        I v=2*u-1;
        leg[0]=1;leg[1]=v;
        for(int j=2;j<=8;++j)leg[j]=frac(1,j)*((2*j-1)*v*leg[j-1]-(j-1)*leg[j-2]);
        for(int j=1;j<=7;++j)anti[j]=frac(1,4*j+2)*(leg[j+1]-leg[j-1]);
        I ih=inv(h),g=1-u;
        H[0][0]=g*g*(1+2*u);H[0][1]=u*g*g*h;H[0][2]=u*u*(1+2*g);H[0][3]=-u*u*g*h;
        H[1][0]=-6*u*g*ih;H[1][1]=g*(1-3*u);H[1][2]=-H[1][0];H[1][3]=u*(3*u-2);
        H[2][0]=6*v*ih*ih;H[2][1]=(6*u-4)*ih;H[2][2]=-H[2][0];H[2][3]=(6*u-2)*ih;
        B[0][0]=g*(1-2*u);B[0][1]=4*u*g;B[0][2]=u*v;
        B[1][0]=(4*u-3)*ih;B[1][1]=-4*v*ih;B[1][2]=(4*u-1)*ih;
    }
};
template<int n> inline I dot(const I* a,const I* b){I v;for(int j=0;j<n;j++)v=v+a[j]*b[j];return v;}
struct Stress{
    I H[2][3],J[4],div[8],fx[8],fy[8];
    void start(const Axis& a,I dx,I dy,const double* co,const double* p){
        constexpr int id[5][2]={{0,1},{1,0},{1,1},{1,2},{2,1}};
        for(int j=0;j<2;j++)for(int k=0;k<5;k++){
            int h=id[k][1];
            H[j][h]=H[j][h]+co[k]*a.B[j][id[k][0]];
        }
        for(int j=0;j<4;j++)J[j]=co[j+5];
        I iv=inv(dx),it=inv(dy);
        div[0]=(J[1]-J[0]+J[3]-J[2])*iv*it;
        fx[0]=((1-a.u)*J[0]+a.u*J[1])*it;
        J[2]=J[2]*iv;J[3]=J[3]*iv;
        for(int i=0;i<8;i++)for(int j=0;j<8;j++){
            if(i+j==0)continue;
            double c=p[i*8+j];I v=c*a.leg[i];
            div[j]=div[j]+v;
            if(j==0||(i!=0&&dx.c<=dy.c))fx[j]=fx[j]+c*a.anti[i]*dx;
            else fy[j]=fy[j]+v*dy;
        }
    }
    void at(const Axis& y,I& r,I& t,I& d)const{
        r=dot<3>(H[0],y.B[1])+dot<8>(fx,y.leg);
        t=-dot<3>(H[1],y.B[0])+dot<8>(fy,y.anti)+(1-y.u)*J[2]+y.u*J[3];
        d=dot<8>(div,y.leg);
    }
};
inline double sq(I a){return a.hi()*a.hi();}
const I target=frac(16003,10),scale=frac(1000000000000.,1282120944);
void point(const Axis& X,const Axis& Y,I r,I ir,I c,I s,int row,bool inner,bool wall,bool fluid,
           const double* K,I baseE,const I g[5][9],const I v[3][4],const Stress* S,double* acc){
    I q=dot<4>(v[1],Y.H[0]),t=dot<4>(v[0],Y.H[1]);
    I qq=dot<4>(v[2],Y.H[0]),qt=dot<4>(v[1],Y.H[1]),tt=dot<4>(v[0],Y.H[2]);
    I z0=ir*(c*t+s*q),z1=ir*(s*t-c*q);
    I a=ir*(c*qt+s*qq)-z0,b=ir*(c*tt-s*t+c*q+s*qt);
    I d=ir*(s*qt-c*qq)-z1,e=ir*(s*tt+c*t+s*q-c*qt);
    double w=X.wt.hi()*Y.wt.hi();
    acc[0]+=w*(sq(a)+sq(b)+sq(d)+sq(e));
    I p0,p1;
    if(inner){
        I x=r*c,y=r*s;
#ifdef POWER_TEST
        const I scale(1);
        Ker o=power_test(x,y,row,wall);
#else
        Ker o=kernel(target-x,-y,K,row,wall);
#endif
        p0=o.p.a*scale;p1=o.p.b*scale;
        if(wall){
            I u=r-1,j=2-r;
            I chi=j*j*j*(1+3*u+6*u*u),cp=-30*u*u*j*j,cpp=60*u*j*(u-j);
            I ps=(o.stream-baseE)*scale;
            I l0=chi*p0+cp*s*ps,l1=chi*p1-cp*c*ps;
            I px=y*p0-x*p1,py=x*p0+y*p1;
            a=a+r*cp*p0-chi*scale*(x*o.dx.a+y*o.dy.a)+s*(r*cpp*ps+cp*px);
            b=b+chi*scale*(y*o.dx.a-x*o.dy.a)+cp*(c*ps+s*py);
            d=d+r*cp*p1-chi*scale*(x*o.dx.b+y*o.dy.b)-c*(r*cpp*ps+cp*px);
            e=e+chi*scale*(y*o.dx.b-x*o.dy.b)+cp*(s*ps-c*py);
            z0=z0+l0;z1=z1+l1;
        }
    }
    I f0,f1;
    a=a+lambda*r*c*z0;b=b-lambda*r*s*z0;
    d=d+lambda*r*c*z1;e=e-lambda*r*s*z1;
    if(fluid){
        p0=p0-z0;p1=p1-z1;
        acc[3]+=w*(sq(p0)+sq(p1));
        I y=X.x;
        I P=dot<9>(g[0],Y.cheb)+(2*y-1)*ir*s;
        I T=dot<9>(g[1],Y.cheb)-(1+2*y)*ir*c;
        I PP=dot<9>(g[2],Y.cheb)+(3-2*y)*ir*s;
        I PT=dot<9>(g[3],Y.cheb)+(2*y-1)*ir*c;
        I TT=dot<9>(g[4],Y.cheb)+(1+2*y)*ir*s;
        I A=PT-T,B=TT+P,C=P-PP;
        I pr=c*p0+s*p1,pt=c*p1-s*p0;
        I fr=A*pr+C*pt,ft=B*pr-A*pt;
        f0=lambda*(c*fr-s*ft);f1=lambda*(s*fr+c*ft);
        a=a-lambda*T*p0;b=b+lambda*P*p0;
        d=d-lambda*T*p1;e=e+lambda*P*p1;
    }
    I rx,ry,rd,sx,sy,sd;S[0].at(Y,rx,ry,rd);S[1].at(Y,sx,sy,sd);
    a=a+rx;b=b+ry;d=d+sx;e=e+sy;
    acc[1]+=w*(.5*sq(c*a-s*b-s*d-c*e)+sq(s*a+c*b)+sq(c*d-s*e));
    acc[2]+=w*(sq(f0-rd)+sq(f1-sd));
}
// knot endpoints for trial, flow polynomial, quadrature subrectangle (x0,x1,y0,y1).
extern "C" void integrate(int n,int count,const double* tab,const double* rule,int row,
                          const I* boxes,const int* map,const double* dofs,const double* poly,
                          const double* flow,double* out){
    assert(sizeof(I)==2*sizeof(double));
#ifdef POWER_TEST
    I baseE(0);
#else
    I baseE=kernel(target,0,tab,row,true).stream;
#endif
    assert(std::fegetround()==FE_TONEAREST);
    std::feclearexcept(FE_ALL_EXCEPT);
    for(int k=0;k<count;k++,boxes+=12,map+=5,out+=4){
        const double* co=dofs+34*map[0];const double* p=poly+128*map[0];const double* w=flow+405*map[1];
        bool inner=map[2],wall=map[3],fluid=map[4];
        I dx=boxes[1]-boxes[0],dy=boxes[3]-boxes[2];
        vector<Axis> X(n),Y(n);
        vector<I> c(n),s(n);
        for(int i=0;i<n;i++){
            I u(rule[i],rule[i+n]),wt(rule[i+2*n],rule[i+3*n]);
            auto fill=[&](Axis& a,const I* b){
                a.fill(b[8]+(b[9]-b[8])*u,wt,b[0],b[1]-b[0],b[4],b[5]-b[4]);
            };
            fill(X[i],boxes);fill(Y[i],boxes+2);cs(Y[i].x,c[i],s[i]);
        }
        for(int i=0;i<n;i++){
            const auto& a=X[i];I r=expi(a.x),ir=inv(r);
            I g[5][9],v[3][4];Stress S[2];
            if(fluid)for(int l=0;l<5;l++)for(int h=0;h<9;h++)for(int j=0;j<9;j++)
                g[l][j]=g[l][j]+w[l*81+h*9+j]*a.cheb[h];
            for(int l=0;l<3;l++)for(int h=0;h<4;h++)for(int j=0;j<4;j++)
                v[l][j]=v[l][j]+co[4*h+j]*a.H[l][h];
            for(int l=0;l<2;l++)S[l].start(a,dx,dy,co+16+9*l,p+64*l);
            for(int j=0;j<n;j++)
                point(a,Y[j],r,ir,c[j],s[j],row,inner,wall,fluid,tab,baseE,g,v,S,out);
        }
        for(int j=0;j<4;j++)out[j]=(out[j]+1.e-230)*1.000000001;
    }
    assert(!std::fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
}

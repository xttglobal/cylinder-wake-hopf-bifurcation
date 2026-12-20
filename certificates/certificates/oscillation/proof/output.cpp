#include "fe.hh"
constexpr int N=20;
using Basis=Tab<8,N>;
struct B {
    I v,x,xx;
    B operator+(B b) const{return {v+b.v,x+b.x,xx+b.xx};}
    B operator-(B b) const{return {v-b.v,x-b.x,xx-b.xx};}
};
extern "C" int spline(int n,const I* knots,const I* sub,const long* ix,const double* q,Basis* T){
    Round control;
    for(int i=0;i<n;i++)for(int j=0;j<N;j++){
        I x=sub[i]+(sub[i+1]-sub[i])*q[j];
        B y[8]{};y[0].v=1.;
        for(int d=1;d<=7;d++){
            B c{};
            for(int a=0;a<d;a++){
                int k=ix[i]+8-d+a;
                I h=knots[k+d]-knots[k];
                assert(h.l<0);
                I inv(-1./h.h,1./(-h.l)),z=(x-knots[k])*inv;
                B r=y[a],p{r.v*z,r.x*z+r.v*inv,r.xx*z+r.x*inv*2.};
                y[a]=c+(r-p);
                c=p;
            }
            y[d]=c;
        }
        for(int k=0;k<8;k++){
            I r[]={y[k].v,y[k].x,y[k].xx};
            for(int b=0;b<3;b++){
                Ball a=enclose(r[b]);
                T[i].a[b][k].m[j]=a.m;T[i].a[b][k].r[j]=a.r;
            }
        }
    }
    return n;
}
struct Lift {I h[2][3][N];};
struct Angular {Ball a[2][3];};
extern "C" int output(int nt,const Basis* x,const Basis* t,const Basis* mx,const Basis* mt,
                      const double* w,const double* ir,const I* s,const I* area,const Complex* p,
                      const Complex* z,const double* mean,const I* grev,const Angular* f,double* out){
    Round control;
    Lift u{};
    for(int a=0;a<2;a++)for(int d=0;d<3;d++)for(int r=0;r<8;r++)for(int q=0;q<N;q++){
        auto& b=mx->a[d][r];
        u.h[a][d][q]+=I(b.r[q]-b.m[q],b.m[q]+b.r[q])*grev[8*a+r];
    }
    for(int k=0;k<nt;k++,p+=192,z+=192,mean+=64){
        Deriv<N> P,Z,M; C A[64];
        auto fixed=[&](const Complex* v,Deriv<N>& d){
            for(int i=0;i<64;i++)A[i]=C(v[i])+(C(v[64+i])+C(v[128+i])*(*s))*(*s);
            d.set(*x,t[k],A,1);
        };
        fixed(p,P);fixed(z,Z);
        for(int i=0;i<64;i++)A[i]={I(mean[i]),I{}};
        M.set(*mx,mt[k],A,2);
        double core[4]{},err[4]{};
        for(int i=0;i<N;i++){
            I g[3]{};double e[3]{};
            // Enclose the angular trace by a constant and an error. Bound
            // each squared error by the number of terms times their sum of squares.
            for(int a=0;a<2;a++){
                auto term=[&](int j,int dx,int dt,int m){
                    I v=u.h[a][dx][i];
                    Ball c=f[k].a[a][dt];
                    g[j]+=v*c.m;
                    e[j]+=m*v.sq().h*c.r*c.r;
                };
                term(0,1,0,2);term(1,0,1,2);term(2,0,2,4);term(2,2,0,4);
            }
            for(int j=0;j<N;j++){
                int l=i*N+j;
                double wt=w[i]*w[j]*ir[i]*ir[i],b=P.f2(l,false)*wt,d=Z.f2(l,false)*wt,c=d*ir[i]*ir[i];
                double m=(M.x[l].x+g[0]).sq().h+(M.t[l].x+g[1]).sq().h;
                double h=(M.lap(l).x+g[2]).sq().h;
                core[3]+=wt*m*m;
                double em=e[0]+e[1];err[3]+=wt*em*em;
                core[0]+=b*m;core[1]+=d*m;core[2]+=c*h;
                err[0]+=b*(e[0]+e[1]);err[1]+=d*(e[0]+e[1]);err[2]+=c*e[2];
            }
        }
        double w4=std::sqrt(std::sqrt(core[3]))+std::sqrt(std::sqrt(err[3]));
        out[3]+=2.*w4*w4*w4*w4*area[k].h*qfactor*1.00000002;
        for(int j=0;j<3;j++){
            double v=std::sqrt(core[j])+std::sqrt(err[j]);
            out[j]+=v*v*area[k].h*qfactor*1.00000002;
        }
    }
    return nt;
}

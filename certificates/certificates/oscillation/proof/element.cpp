#include "field.hh"
#include <vector>
constexpr int N=18,Q=N*N;
struct Shape {
    const Row<N>* p;
    int m,i;
    I operator()(int d,int row)const{
        const auto& a=p[d*m+row];
        return I(a.r[i]-a.m[i],a.r[i]+a.m[i]);
    }
};
struct Writer{
    int i;
    I w;
    Complex* x;
    double* delta;
    void save(int row,int index,I a){
        Ball b=enclose(a*w);
        x[(3*row+index)*Q+i]={b.m,0.};
        delta[row]+=b.r*b.r;
    }
};
static double sq(double x){return x*x;}
extern "C" int prepare(int p,int stat,int mx,int mt,int nr,
    const Row<N>* hx,const Row<N>* ht,const Row<N>* sx,const Row<N>* st,
    const double* A,const double* t,const Row<N>* lg,const I* norm,const double* ww,
    const I* param,const double* rows,Complex* X,Complex* V,double* diag){
    Round control;
    I k=param[0],kp=param[1],ko=param[2],a=param[3],vm=param[4],area=param[5];
    int q=p+1,m=stat?0:q*q,d=p*p,n=m+2*d+nr;
    assert(4<=p && p<=7 && 0<=mx && mx<=7 && 0<=mt && mt<=7 && n<=320);
    I f[9][Q];
    for(int j:{0,1,2,5,6,7,8})field<N>(lg,A+121*j,f[j]);
    std::vector<double> err(n+m),verr(m),tail(n);
    for(int h=0;h<Q;h++){
        int i=h/N,j=h%N;
        I w=area*ww[i]*ww[j];
        Writer x{h,sqrtI(w),X,err.data()},v{h,x.w,V,verr.data()};
        Shape b{hx,q,i},c{ht,q,j},u{sx,p,i},z{st,p,j};
        for(int r=0;r<m;r++){
            int l=r/q,g=r%q;
            I dx=b(1,l)*c(0,g),dt=b(0,l)*c(1,g),lap=b(2,l)*c(0,g)+b(0,l)*c(2,g);
            I L=f[5][h]*lap;
            x.save(r,0,L);
            x.save(r,1,kp*(f[1][h]*lap+f[2][h]*dt));
            x.save(r,2,-kp*(f[0][h]*lap+f[2][h]*dx));
            x.save(n+r,1,-ko*dx);
            x.save(n+r,2,-ko*dt);
            v.save(r,0,a*L);
            v.save(r,1,vm*dx);
            v.save(r,2,vm*dt);
            tail[r]+=w.h*((1.+a.sq().h)*sq(t[5]*lap.mag())+
                     2*kp.sq().h*((sq(t[0])+sq(t[1]))*lap.sq().h+
                                  sq(t[2])*(dx.sq().h+dt.sq().h)));
        }
        for(int r=0;r<d;r++){
            int l=r/p,g=r%p;
            I h0=u(0,l)*z(0,g),dx=k*u(1,l)*z(0,g),dt=k*u(0,l)*z(1,g);
            x.save(m+r,0,f[6][h]*h0);
            x.save(m+r,1,dx);x.save(m+r,2,dt);
            x.save(m+d+r,1,-dt);x.save(m+d+r,2,dx);
            tail[m+r]+=w.h*sq(t[6]*h0.mag());
        }
        for(int r=0;r<nr;r++){
            I y{},z{};
            int d=(mx+1)*(mt+1);
            for(int u=0;u<=mx;u++)for(int v=0;v<=mt;v++){
                I l=norm[u*N+i]*norm[v*N+j];
                int id=(u*(mt+1)+v)*nr+r;
                y+=l*rows[id];z+=l*rows[id+d*nr];
            }
            int row=n-nr+r;
            x.save(row,1,-k*(y*f[7][h]-z*f[8][h]));
            x.save(row,2,-k*(y*f[8][h]+z*f[7][h]));
            tail[row]+=w.h*k.sq().h*(y.sq().h+z.sq().h)*(sq(t[7])+sq(t[8]));
        }
    }
    for(int i=0;i<n;i++){
        if(i<m)err[i]+=err[n+i]+verr[i];
        diag[i]=n*5001.*qfactor*sq(std::sqrt(err[i])+std::sqrt(tail[i]));
        assert(diag[i]>=0. && diag[i]<1e60);
    }
    return n;
}
extern "C" int assemble_real(int n,int m,const Complex* G,const Complex* V,const double* diag,Complex* out){
    Round control;
    std::vector<double> w(n),s(n);
    int l=n+m;
    for(int i=0;i<n;i++){
        I d=I(G[i*(l+1)].x)+I(diag[i]);
        if(i<m)d+=I(G[(n+i)*(l+1)].x)+I(V[i*(m+1)].x);
        out[i*(n+1)]={d.h,0.};
        w[i]=1/std::sqrt(std::clamp(d.h,1e-60,1e60));
    }
    for(int i=1;i<n;i++)for(int j=0;j<i;j++){
        I a=I(G[i*l+j].x),b=I(0.);
        if(i<m){
            a+=I(G[(n+i)*l+n+j].x)+I(V[i*m+j].x);
            b+=I(G[(n+i)*l+j].x);
        }
        if(j<m)b=b-I(G[(n+j)*l+i].x);
        Ball x=enclose(a),y=enclose(b);
        out[i*n+j]={x.m,y.m};
        s[i]+=(x.r+y.r)*w[j];s[j]+=(x.r+y.r)*w[i];
    }
    for(int i=0;i<n;i++){
        double& a=out[i*(n+1)].x;
        a+=s[i]/w[i];
        assert(0.<=a && a<1e80);
    }
    return n;
}

#include "fe.hh"
using J=Complex;
void fixed(C* a,const J* z,I s){
    for(int i=0;i<64;i++)a[i]=C(z[i])+(C(z[64+i])+C(z[128+i])*s)*s;
}
extern "C" int compression(int nx,int nt,const Tab<8,8>* x,const Tab<8,8>* t,
 const I* hx,const I* ht,const double* ir,const double* w,const I* s,
 const J* p,const J* y,double* out){
    Round check;
    int cells=0;
    for(int i=0;i<nx;i++){
        auto a=out+8*i;
        for(int j=0;j<nt;j++,cells++){
            C b[64]; Deriv<8> u;
            I area=hx[i]*ht[j];
            for(int k=0;k<5;k++){
                if(k==3) fixed(b,p,*s);
                else for(int r=0;r<64;r++)
                    b[r]=k==4?C(p[r]):C(p[64*k+r])-C(y[64*k+r]);
                u.set(x[i],t[j],b,k==3?3:k==4?1:2);
                I mass{}; double cost=0;
                for(int r=0;r<64;r++){
                    I m=u.x[r].norm()+u.t[r].norm();
                    double v=0;
                    if(k<3) v=ir[i]*ir[i]*u.lap(r).n2()+.035*m.h;
                    if(k==3) v=ir[i]*ir[i]*u.f2(r,true);
                    mass+=(m*w[r/8])*w[r%8]; cost+=v*w[r/8]*w[r%8];
                }
                if(k<3) a[k]+=area.h*cost*qfactor;
                if(k==3){a[3]+=area.h*cost*qfactor; a[4]+=area.h*mass.h*qfactor;}
                if(k==4){
                    mass=area*mass;
                    a[5]+=mass.l; a[6]+=mass.h;
                }
            }
            p+=192;y+=192;
        }
    }
    return cells;
}
extern "C" int moments(int nx,int nt,const Tab<8,15>* x,const Tab<8,15>* t,
 const I* hx,const I* ht,const double* ir,const double* w,const I* s,
 const J* p,const J* z,const J* h,const J* d,double* out){
    Round check;
    int cells=0;
    for(int i=0;i<nx;i++)for(int j=0;j<nt;j++,cells++){
        Deriv<15> P,Z,H,D;
        C a[64];
        fixed(a,p,*s); P.set(x[i],t[j],a,2);
        fixed(a,z,*s); Z.set(x[i],t[j],a,1);
        for(int k=0;k<64;k++)a[k]=C(h[k]);
        H.set(x[i],t[j],a,2);
        for(int k=0;k<64;k++)a[k]=C(d[k]);
        D.set(x[i],t[j],a,1);
        double v[8]{},m=ir[i]*ir[i];
        for(int r=0;r<225;r++){
            double wt=w[r/15]*w[r%15];
            double u=P.f2(r,false),y=Z.f2(r,false),g=H.f2(r,false),a=D.f2(r,false);
            double f[]={u*u,y*y,g*g,g*u,g*y,m*H.lap(r).n2()*y,u*a,m*P.lap(r).n2()*a};
            for(int k=0;k<8;k++)v[k]+=wt*f[k];
        }
        for(int k=0;k<8;k++)out[k]+=hx[i].h*ht[j].h*qfactor*m*.5*v[k];
        p+=192;z+=192;h+=64;d+=64;
    }
    return cells;
}
extern "C" int distance(int nx,int nt,const Tab<8,8>* x,const Tab<8,8>* t,
 const Tab<8,8>* y,const Tab<8,8>* q,const I* hx,const I* ht,const double* ir,
 const double* w,const I* s,const J* scale,const J* p,const J* z,double* out){
    Round check;
    int cells=0;
    for(int i=0;i<nx;i++)for(int j=0;j<nt;j++,cells++){
        Deriv<8> P,Z; C a[64];
        fixed(a,p,*s);P.set(x[i],t[j],a,2);
        fixed(a,z,*s);Z.set(y[i],q[j],a,2);
        double v=0;
        auto err=[&](C u,C v){return (u-v*C(*scale)).n2();};
        for(int r=0;r<64;r++){
            double m=err(P.x[r],Z.x[r])+err(P.t[r],Z.t[r]);
            double l=err(P.lap(r),Z.lap(r));
            v+=w[r/8]*w[r%8]*(.035*m+ir[i]*ir[i]*l);
        }
        *out+=hx[i].h*ht[j].h*qfactor*v;
        p+=192;z+=192;
    }
    return cells;
}
extern "C" int changes(int nx,int nt,int adj,const Tab<8,17>* x,const Tab<8,17>* t,
 const Tab<10,17>* y,const Tab<10,17>* q,const I* hx,const I* ht,const double* ir,
 const double* w,const I* s,const J* scale,const J* p,const J* z,const J* u,const J* v,double* out){
    Round check;
    int cells=0;
    for(int i=0;i<nx;i++)for(int j=0;j<nt;j++,cells++){
        Deriv<17> P,Z,A; C a[100]{};
        fixed(a,p,*s);P.set(x[i],t[j],a,adj?3:1);
        fixed(a,z,*s);Z.set(x[i],t[j],a,adj?1:3);
        double f[289],wt[289],area=hx[i].h*ht[j].h*qfactor,b=0;
        for(int r=0;r<289;r++){
            f[r]=Z.f2(r,!adj); wt[r]=w[r/17]*w[r%17];
            b+=wt[r]*f[r];
        }
        for(int k=0;k<3;k++){
            for(int r=0;r<100;r++)a[r]=k==0?C(u[r]):C{};
            for(int r=0;r<64;r++){
                int l=(r/8)*10+(r%8);
                if(k==0)a[l]+=(C(v[r])+C(v[128+r])*(*s))*(*s);
                else a[l]=C(v[(k-1)*64+r]);
            }
            A.set(y[i],q[j],a,adj?3:1);
            double g=0,h=0;
            for(int r=0;r<289;r++){
                auto err=[&](C u,C v){return (u-v*C(*scale)).n2();};
                double val=k?A.f2(r,adj):
                    (adj?err(P.e(r),A.e(r))+err(P.g(r),A.g(r)):
                         err(P.x[r],A.x[r])+err(P.t[r],A.t[r]));
                g+=wt[r]*val; h+=wt[r]*val*f[r];
            }
            out[6*i+k]+=ir[i]*area*std::sqrt(g*b);
            out[6*i+3+k]+=ir[i]*ir[i]*ir[i]*ir[i]*area*h;
        }
        p+=192;z+=192;u+=100;v+=192;
    }
    return cells;
}
extern "C" int schur(int n,const double* m,const double* table,const double* diag,
                    const long* range,double* out){
    Round check;
    constexpr int end=1476;
    for(int i=0;i<n;i++){
        int lo=range[2*i],hi=range[2*i+1];
        assert(0<=lo && lo<hi && hi<=end);
        for(int j=0;j<end;j++){
            int a=max(lo-j-1,j-hi),b=2*(end-1)-hi-j-1;
            double val=double(min(hi,j+1))/200.+(a>0?table[a]:diag[i])+(b>0?table[b]:diag[i]);
            out[j]+=val*m[i];
        }
    }
    return n;
}

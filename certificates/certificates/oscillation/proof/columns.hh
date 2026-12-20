// Directed evaluation and L2 bounds for residual rows.
#pragma once
#include "field.hh"
#include <memory>
#include <vector>
struct Size {
    I square;
    double error;
    void add(I a,double b){square+=a;error+=b;}
};
struct Error {
    double e[3];
    void add(Error a,double w=1.){for(int i=0;i<3;i++)e[i]+=w*a.e[i];}
    double norm()const{return std::sqrt(e[0]*e[0]+e[1]*e[1]+e[2]*e[2]);}
};
struct Weight {double sup,mass,velocity;};
template<int N>
struct Grid {
    static constexpr int n=N*N;
    I w[n],s[n],f[12][n];
    const double* t;
    const Row<N>* proj;
    Grid(const double* weights,I a,const Row<N>* lg,const double* A,const double* T,
         const Row<N>* L):t(T),proj(L){
        for(int i=0;i<n;i++){
            w[i]=a*weights[i/N]*weights[i%N];
            s[i]=sqrtI(w[i]);
        }
        for(int j=0;j<12;j++)field<N>(lg,A+121*j,f[j]);
    }
    // Upper bounds for physical weights. The caller applies 1/r for dual.
    Weight weights(const Deriv<N>& d,bool adj,const double* a)const{
        I u[n];
        double m=0.,v=0.,z=0.;
        for(int i=0;i<n;i++){
            I y=d.x[i].norm()+d.t[i].norm();
            u[i]=adj?d.e(i).norm()+d.g(i).norm():y;
            v+=w[i].h*y.h;
            m+=w[i].h*u[i].h;
            z+=a[i/N]*a[i%N]*u[i].h*u[i].h;
        }
        // Project squared magnitude onto P14 tensor P14 (not its square).
        Row<N> tmp[15];
        for(int j=0;j<15;j++){
            Dot<N> p{};
            for(int i=0;i<N;i++){
                Row<N> b;
                for(int k=0;k<N;k++){
                    Ball x=enclose(u[i*N+k]);
                    b.m[k]=x.m;b.r[k]=x.r;
                }
                p.add(proj[j].m[i],proj[j].r[i],b);
            }
            p.save(tmp[j]);
        }
        double top=0.;
        for(int i=0;i<15;i++)for(int j=0;j<15;j++){
            const Row<N>& b=tmp[i];
            const Row<N>& p=proj[j];
            double h=0.,l=0.,r=0.;
            for(int k=0;k<N;k++){
                h=fma(p.m[k],b.m[k],h); l=fma(-p.m[k],b.m[k],l);
                r+=p.r[k]*(abs(b.m[k])+b.r[k])+b.r[k]*abs(p.m[k]);
            }
            top+=max(h,l)+r;
        }
        top+=2.26e-10*std::sqrt(z);
        return Weight{std::sqrt(top),std::sqrt(qfactor*m),std::sqrt(qfactor*v)};
    }
};
template<int N>
struct Stream {
    static constexpr int n=N*N;
    Deriv<N> d;
    C h[n],hx[n],ht[n],gx[n],gt[n];
    double l2[4];
    template<int S>
    void read(const Tab<S,N>& x,const Tab<S,N>& t,const Tab<S-1,N>& u,const Tab<S-1,N>& v,
              const C* a,const Grid<N>& f,bool stress,bool adj){
        d.set(x,t,a,adj?3:2);
        if(stress){
            Poly<S-1,N> h0(u,v,a+S*S,2),g(u,v,a+S*S+(S-1)*(S-1),2);
            h0.diff(0,0,h);h0.diff(1,0,hx);h0.diff(0,1,ht);
            g.diff(1,0,gx);g.diff(0,1,gt);
        }
        double m[4]{};
        for(int i=0;i<n;i++){
            double w=f.w[i].h;
            m[0]+=d.x[i].n2()*w; m[1]+=d.t[i].n2()*w;
            m[2]+=d.lap(i).n2()*w;
            if(stress)m[3]+=h[i].n2()*w;
        }
        for(int i=0;i<4;i++)l2[i]=std::sqrt(qfactor*m[i]);
    }
    Error drift(const double* t,double l,double w,bool adj)const{
        const auto& b=l2;
        return adj?Error{l*(t[6]*b[0]+t[5]*b[1]),w*t[4]*b[1],w*t[4]*b[0]}
                  :Error{0.,w*(t[3]*b[2]+t[4]*b[1]),w*(t[2]*b[2]+t[4]*b[0])};
    }
};
template<int N> struct Central {
    static constexpr int k=3*N*N;
    double r[k],i[k];
};
template<int N>
struct Column {
    static constexpr int n=N*N;
    C x[3][n];
    Error tail;
    void record(const Grid<N>& f,Size& out,Central<N>* midpoint=nullptr)const{
        I s{};
        double err=0.;
        for(int j=0;j<3;j++)for(int i=0;i<n;i++){
            C z=x[j][i]*f.s[i];
            Ball a=enclose(z.x),b=enclose(z.y);
            if(midpoint){midpoint->r[j*n+i]=a.m;midpoint->i[j*n+i]=b.m;}
            s+=I(a.m).sq()+I(b.m).sq();
            err+=a.r*a.r+b.r*b.r;
        }
        double e=tail.norm()+std::sqrt(qfactor*err);
        out.add(s,e*e);
    }
};
// Dot of two central sample vectors, conjugating the second vector.
template<int N> C dot(const Central<N>& a,const Central<N>& b){
    constexpr int w=8;
    double x[w]{},y[w]{},r[w]{},s[w]{};
    auto add=[&](int k,int i){
        x[i]=fma(a.r[k],b.r[k],fma(a.i[k],b.i[k],x[i]));
        y[i]=fma(-a.r[k],b.r[k],fma(-a.i[k],b.i[k],y[i]));
        r[i]=fma(a.i[k],b.r[k],fma(-a.r[k],b.i[k],r[i]));
        s[i]=fma(-a.i[k],b.r[k],fma(a.r[k],b.i[k],s[i]));
    };
    int k=0;
    for(;k+w<=a.k;k+=w){
        #pragma omp simd
        for(int i=0;i<w;i++)add(k+i,i);
    }
    for(;k<a.k;k++)add(k,0);
    C a0{};
    for(int i=0;i<w;i++)a0+=C{I(y[i],x[i]),I(s[i],r[i])};
    return a0;
}

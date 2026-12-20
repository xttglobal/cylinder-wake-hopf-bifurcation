#pragma once
#include "fe.hh"
template<int N,int D=11>
void field(const Row<N>* tab,const double* a,I* out){
    Row<N> b[D];
    for(int i=0;i<D;i++){
        Dot<N> u{};
        for(int j=0;j<D;j++)u.add(a[D*i+j],0.,tab[j]);
        u.save(b[i]);
    }
    for(int i=0;i<N;i++){
        Dot<N> u{};
        for(int j=0;j<D;j++)u.add(tab[j].m[i],tab[j].r[i],b[j]);
        for(int j=0;j<N;j++)out[i*N+j]=I(u.l[j]+u.r[j],u.h[j]+u.r[j]);
    }
}
I sqrtI(I x){
    assert(x.l<0.);
    double h=std::sqrt(x.h);
    double d=std::sqrt(-x.l);
    double low=std::nextafter(d,0.);
    assert(fma(low,low,x.l)<=0.);
    return I(-low,h);
}

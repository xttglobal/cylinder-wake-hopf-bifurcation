// Positive majorants for the two free exterior streams. See Section 15.
// Positive sums use FE_UPWARD. Isolate lower operands and signed factors.
#include "meanpoly.h"
#include <cstdlib>
using D=long double;
D sqr(D x){return x*x;}
D rad(D x){return sqrtpoint(x).up();}
D lower(B x){return -(x.e-x.m);}
D lowerroot(D x){D a=lower(sqrtpoint(x)); assert(a>0); return a;}
D positive(D x){assert(x>=0);return max(0.L,lower(B(x,x*0x1p-61L)));}
D cap(D x){assert(x>=0);return x*(1+0x1p-60L);}
D gauss(D z){
    assert(z>=0);
    if(z>170){D x=1/z;return 1.01e-54L*sqr(sqr(sqr(x)));}
    return ex(-B(z)).up();
}
struct Amp { D a,b,c,f,h,i,R; };
constexpr Amp primal={.00018568L,.5927L,1.823L,.05269L,.00938L,.00311L,1280};
#ifdef IMAGINARY
constexpr Amp dual={.00003588L,.001174L,.01011L,.00001069L,.000004744L,.000001747L,1600};
#else
constexpr Amp dual={.00000881L,.0002441L,.000328L,.000000954L,.000000624L,.000000382L,1600};
#endif
// r |velocity| and r^2 |grad| (operator norm) for all potential terms
pair<D,D> potential(Amp c,D r){
    D t=c.R/r;
    c.a=cap(c.a);c.b=cap(c.b);c.f=cap(c.f);c.h=cap(c.h);c.i=cap(c.i);
    return {c.a+(c.b+t*(2*c.f+t*(3*c.h+4*t*c.i)))/r,
            c.a+(2*c.b+t*(6*c.f+t*(12*c.h+20*t*c.i)))/r};
}
struct Wake {D X,T,XX,XT,TT;};
// Upper bounds for |X|, l|T|, |XX|, l|XT|, l^2|TT|, l=1/sqrt(r).
Wake wake(Amp c,D r,D yl,D yh){
    assert(0<=yl && yl<=yh);
    D e=gauss(max(0.L,lower(B(yl)*yl))),z=yh*yh,t=cap(2.424L),d=cap(c.c)/r;
    c.a=cap(c.a);
    D w=e*d*yh, dw=e*d*max((1-2*B(yl)*yl).up(),(1-2*B(yh)*yh).up());
    D f=cap(3.545L)*c.a*e+dw;
    D v=e*yh*(cap(7.09L)*c.a+d*max((4*B(yl)*yl-6).up(),(4*B(yh)*yh-6).up()));
    return {yh*f/2+w,t*f,z*v/4+yh*(f/4+dw)+w,
        t*((f+yh*v)/2+dw),t*t*v+yh*f/4/r};
}
using Prices=array<D,5>;
Prices mprice(D r){
    auto [a,b]=potential(primal,r);
    D h=rad(1/r),g=rad(cap(47.01L));
    Prices p={a*g,a/positive(.5085L),b*g/positive(5.2205L),b*g*g/positive(6.4201L),b*g/positive(5.8808L)},v={};
    // y>=12 by the tail estimate in the note.
    for(int i=0;i<1200;i++){
        D y=D(i+1)/100;
        auto [x,t,xx,xt,tt]=wake(primal,r,max(0.L,lower(B(i)/100)),y);
        D s=2*y/positive(4.84L),w=rad(1+2*y*y);
        D q=tt+x/r,d=(x+xx)*h,k=xt+t,dx=k+d+s*q;
        Prices a={(t+h*x)*w,(s*t+x)/positive(.5085L),dx*w/positive(5.2205L),
               (2*k*h+q+h*d)*w*w/positive(6.4201L),dx*w/positive(5.8808L)};
        for(int i=0;i<5;i++)v[i]=max(v[i],a[i]);
    }
    for(int i=0;i<5;i++)v[i]=(v[i]+p[i])*1.002L+1e-15L;
    return v;
}
const D low=positive(23.44L),high=cap(23.49L);
struct Angular {D angle,s0,s1,c0,c1;};
vector<Angular> angles(){
    vector<Angular> a;
    // Coordinate here is the angle from the closer axis, divided by pi.
    for(D t=0;t<.5L;){
        D u=min(.5L,max(1e-13L,1.045L*t));
        auto l=sn(pi*(t/2)),r=sn(pi*(u/2));
        auto p=cs(pi*(u/2)),q=cs(pi*(t/2));
        a.push_back({(u-t)*pi.up(),max(0.L,lower(l)),r.up(),lower(p),q.up()});t=u;
    }
    return a;
}
struct Both {D volume,boundary;};
Both step(D r,D R,const vector<Angular>& a,bool top){
    D G=max(1.L,min(R,5e6L)/6400),C1=cap(r>=1710?1.2L:7.2L);
    D h=rad(1/r),C=cap(2.0001L)*rad(1/lower(16*B(3.14158L)*low*r));
    D harmonic=1/lower(2*B(3.14158L)*low*r),P=lowerroot(lower(B(low)*r)),Q=rad(high*R);
    auto [pot,grad]=potential(dual,r);
    D vol=0,bd=0;
    for(auto t:a){
        D v=max(0.L,lower(B(P)*(top?t.c0:t.s0))),u=Q*(top?t.c1:t.s1);
        D v2=max(0.L,lower(B(v)*v)),L=2*v2,H0=r>=121601?1.L:max(1.L,5*min(1.L,2*u*u/900));
        D w0=h*rad(1/lower(1+B(L))),w1=1/r;
        D V=G*rad(sqr(H0*w0)+sqr(C1*cap(.5085L)*w1));
        D W=cap(33.1L)*(C*gauss(v2)+harmonic)+cap(1.1L)*cap(33.1L)*cap(33.1L)*h*rad(sqr(cap(.002836L)*w0)+sqr(cap(.000545L)*w1))
            +10/r/r+(R>6400?cap(.02L):0)*rad(w0*w0+sqr(cap(.5085L)*w1))+cap(3.12e-7L)*V;
        auto [x,y,xx,xy,yy]=wake(dual,r,max(0.L,lower(B(P)*(top?t.s0:t.c0))),Q*(top?t.s1:t.c1));
        D sr=rad(R);
        D vel=pot+x+y*sr+1e-20L;
        D strain=2*grad+2*sr*(xy+y)+yy*R+2*x+xx+1e-20L;
        D z=2*high*t.angle*V*W;
        vol+=z*strain;bd+=z*vel;
    }
    return {vol*(R-r)/r,bd};
}
#ifndef ENDPOINTS
int main(int argc,char** argv){
    fpg_main();
    for(D r:{1600.L,6400.L}){
        auto p=mprice(r);
        printf("r %.0Lf through infinity:",r);
        for(auto x:p)printf(" %.9Lg",x);
        printf("\n");
    }
    auto a=angles();D val=0;
    for(bool top:{false,true}){
        D total=0,bd=0;
        for(D r=1600;r<1e20L;){
            D R=min(1e20L,r*1.045L);
            auto q=step(r,R,a,top);
            if(r==1600)bd=q.boundary;
            total+=q.volume;r=R;
        }
        printf("half %d volume %.10Lg boundary %.10Lg\n",int(top),total,bd);
        val+=(total+bd);
    }
    D upper=val*1.000001L+1e-15L;
    printf("transport %.12Lg\n",upper);
    fpg_check();
    if(argc>1)return upper<strtold(argv[1],nullptr)?0:1;
}
#endif

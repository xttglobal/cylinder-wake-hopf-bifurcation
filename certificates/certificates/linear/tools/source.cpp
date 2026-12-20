// Source side of Section 12 (K). See Section 11. No flow file involved.
// A polar sum on z outside R1 bounds y(0), the derivative on the lift, and
// the change from y(0) on sectors inside R1. All integrals over both halves.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <ctime>
using namespace std;
using D=double;
// Floating-point guard for the programs that test the status flags of each
// accepted result themselves. A NaN reaching max or min raises the invalid
// flag, so that the flag test at the end of main rejects the result. These max and
// min take precedence over std::max and std::min for double arguments.
// FPG_USE(x) makes x computed before the flag test that follows it.
#ifndef FPG_RAISE
#define FPG_RAISE
#include <cfenv>
#include <initializer_list>
#define FPG_USE(x) __asm__ __volatile__("" : : "m"(x) : "memory")
static inline void fpg_nan(double a,double b){if(a!=a||b!=b)std::feraiseexcept(FE_INVALID);}
static inline double max(double a,double b){fpg_nan(a,b);return a<b?b:a;}
static inline double min(double a,double b){fpg_nan(a,b);return b<a?b:a;}
static inline double max(std::initializer_list<double> l){double m=*l.begin();for(double x:l){fpg_nan(m,x);if(m<x)m=x;}return m;}
static inline double min(std::initializer_list<double> l){double m=*l.begin();for(double x:l){fpg_nan(m,x);if(x<m)m=x;}return m;}
#endif
constexpr D pi=3.14159265358979323846, piu=3.1415926535897936;
#ifndef CUT
#define CUT 1600
#endif
static_assert(CUT==1600 || CUT==1800);
#ifdef GRADIENT
constexpr bool derivatives=true;
#else
constexpr bool derivatives=false;
#endif
constexpr D R=CUT,R2=6400.,Re=5e6,kl=11.719999999,kh=11.745000001;
#include "special.h"
constexpr D fac=1.000000001, saf=1.000001, tiny=1e-100;
D sq(D x){return x*x;}
D pos(D x){return max(0.,x);}
struct I{D a,b;};
I inflate(D a,D b){return {a-8e-14*abs(a),b+8e-14*abs(b)};}
I wide(D a,D b){return {a-8e-14,b+8e-14};}
I decaybound(I q,I t){
  D l=q.b>300?0.:expt(-q.b)/sqrt(32*pi*t.b);
  D h=expt(-min(q.a,300.))/sqrt(32*pi*t.a);
  return {l/fac,h*fac};
}
I operator+(I x,I y){return inflate(x.a+y.a,x.b+y.b);}
I operator-(I x,I y){return inflate(x.a-y.b,x.b-y.a);}
I operator*(I x,I y){
  D l=x.a*y.a,m=x.b*y.a,n=x.a*y.b,o=x.b*y.b;
  return inflate(min({l,m,n,o}),max({l,m,n,o}));}
I operator*(D x,I y){return I{x,x}*y;}
D mag(I x){return max(abs(x.a),abs(x.b));}
I cs(D a,D b){return wide(cosine(b),cosine(a));}
I sn(D a,D b){
  D x=sine(a),y=sine(b);
  return wide(min(x,y),a<=1.57079632680&&b>=1.57079632679?1.:max(x,y));}
D sine2(D a){return sq(halfsin(a*.5));}
struct Pair {D x,y;};
#ifdef BOX_RETURN
struct Split {D axial,x,y;};
#endif
#ifdef RETURN_PROFILE
#include "return_rows.h"
static_assert(CUT==1800);
#ifdef BOX_RETURN
void apply_caps(D r,D h,D a,D b,D eta[5]);
#endif
// Apply the certified row factors for the annular term B y_1 only.
void reduce_rows(D r,D h,D a,D b,D eta[5]){
  D l=a*sqrt(kl*r)/fac,u=b*sqrt(kh*h)*fac;
  r/=fac;h*=fac;
  assert(u<angles[size(angles)-1]);
  int p[5]={};
  auto i=max(0,int(lower_bound(begin(radii),end(radii),r)-begin(radii))-1);
  auto j=max(0,int(lower_bound(begin(angles),end(angles),l)-begin(angles))-1);
  for(;i+1<int(size(radii))&&radii[i]<=h;i++)
    for(int t=j;t+1<int(size(angles))&&angles[t]<=u;t++)
      for(int k=0;k<5;k++)p[k]=max(p[k],prices[i][t][k]);
  for(int k=0;k<5;k++){
    assert(0<p[k]&&p[k]<=920);
    eta[k]*=p[k]*.001*fac;
  }
}
#endif
// Each component bounds the physical force, including lambda and G.
// In the first radial interval the returned density is wrt d^(-.6) dd.
Pair density(D d,D e,D a,D b
#ifdef BOX_RETURN
    ,Split *split=nullptr
#endif
){
  const D r=(R+d)/fac,t=kl*r;
  I c=cs(a,b),s=sn(a,b),one{1,1},tt{t,kh*(R+e)*fac};
  I q=tt*inflate(2*sine2(a),2*sine2(b));
  I C=decaybound(q,tt);
  I U=C*I{1-.126/t,1},V=C*I{1,1+.376/t},J=I{.5-.38/t,.5}*C;
  I Z=V-inflate(1/(4*pi*tt.b),1/(4*pi*t));
  I H=one-(2*c)*c;
  I u=(one+c)*q*U+H*Z,v=s*(q*U+J-(2*c)*Z);
  I g=s*(I{0,0}-(one+c)*tt*U-J-(2*c)*Z);
  D E[5]={mag(U+c*Z),mag(s*Z),norm2(mag(u),mag(v))/r,mag(g)/r,mag(u)/r};
  D x=1/(1+r),y=1/(1+2*q.a),sxy=sqrt(x)*sqrt(y);
  D weight[5]={sxy,x,x*sxy,x*y,x*sxy};
  const D al[5]={1,.5085,5.2205,6.4201,5.8808},k[5]={.002836,.000545,.004296,.027554,.004296};
  // The envelope is always anchored at 1600. Only P is used at CUT=1800.
#ifdef RETURN_PROFILE
  const D orig=R+d;
#endif
  d+=R-1600.;
  D m=min(1.,2*q.b/900),ex=expt(-min(d/20000,300.)),j=max(d,1.);
  D f=d==0?13.2579:d<=.05?80*power(d/.05,-.6):d<=1?4.5*power(d,logarithm(4.5/80)/logarithm(20.)):max(1.,4.5*power(d,logarithm(1/4.5)/logarithm(80.)));
  D h=f*max(1.,40*m/sqrt(j));
  D w[5],eta[5],hh[5]={max(1.,5*m*ex),d==0?7.2:1.2*max(1.,min(6.,4*power(d,-.3))),1.1*h,
    max(h,2500*m*power(j,-.3)*ex*(d==0?1.:max(1.,power(d,-.6)))),1.1*h};
  for(int i=0;i<5;i++){
    D W=weight[i];
    w[i]=33.1*E[i]+1.1*sq(33.1)*k[i]*W/sqrt(r)+(i<2?7/sq(r):14/(r*sq(r)))+(e>R2-R?.02*al[i]*W:0);
    eta[i]=hh[i]*al[i]*W*max(1.,min(R+e,Re)/R2);
  }
#ifdef RETURN_PROFILE
  if(e<=R2-R)reduce_rows(orig,R+e,a,b,eta);
#ifdef BOX_RETURN
  if(e<=R2-R)apply_caps(orig,R+e,a,b,eta);
#endif
#endif
  D mult=2*kh*fac;
#ifdef BOX_RETURN
  if(split && e<=R2-R){
    *split={mult*(w[0]*eta[2]+w[2]*eta[0]),mult*(w[1]*eta[3]+w[3]*eta[1]),
            mult*(w[1]*eta[4]+w[4]*eta[1])};
  }
#endif
  return {mult*(w[0]*eta[2]+w[1]*eta[3]+w[2]*eta[0]+w[3]*eta[1]),
          mult*(w[0]*eta[2]+w[1]*eta[4]+w[2]*eta[0]+w[4]*eta[1])};
}
struct Three {
 D x[3]={0,0,0};
 void add(D f,D g,int j){inc(x[0],f*g);inc(x[1],f);if(j)inc(x[2],f);}
 void print(){for(auto a:x)printf(" %.17g",a*saf);}
};
struct Source{
  D d,e,a,b,sl,sh,m,g,back,zlo,zm,damp,ratio;
  int outer;
#ifdef BOX_RETURN
  D gauss;
#endif
};
vector<Source> src;
Three A1,A2,grad;
long long cells;
void make(D d,D e,D a,D b,int nr,int na){
  D r=R+d,h=R+e,ml=0,m1=0,m2=0,mx=0,mp=0,p1=0,p2=0,px=0;
#ifdef BOX_RETURN
  D row=0,prow=0,common=0,pcommon=0;
#endif
  for(int i=0;i<nr;i++){
    D l=i==0?d:d+(e-d)*i/nr,u=i+1==nr?e:d+(e-d)*(i+1)/nr;
    D area=l==0&&R==1600?(R+u)*power(u,.4)/.4:(u-l)*(R+u);
    D top=0,g=min(1.,cubehalf((R+u)/R2));
    for(int j=0;j<na;j++){
      D x=j==0?a:a+(b-a)*j/na,y=j+1==na?b:a+(b-a)*(j+1)/na;
#ifdef BOX_RETURN
      Split z{};
      Pair v=density(l,u,x,y,&z);
      if(u>R2-R)z={0.,v.x,v.y};
      v={z.x,z.y};
      D total=z.axial+norm2(z.x,z.y);
#else
      Pair v=density(l,u,x,y);
      D total=norm2(v.x,v.y);
#endif
      cells++;
      assert(d<=l && l<u && u<=e && a<=x && x<=y && y<=b);
      D t=area*(y-x);
      top=max(top,total);inc(ml,t*total);inc(m1,t*v.x);inc(m2,t*v.y);
      inc(mp,g*t*total);inc(p1,g*t*v.x);inc(p2,g*t*v.y);
#ifdef BOX_RETURN
      inc(common,t*z.axial);inc(pcommon,g*t*z.axial);
#endif
    }
    inc(mx,area*(b-a)*top);inc(px,g*area*(b-a)*top);
#ifdef BOX_RETURN
    row=max(row,(R+u)*top);
    prow=max(prow,g*(R+u)*top);
#endif
  }
  I c=cs(a,b),s=sn(a,b);
  D g=mp/ml;int outer=e>Re-R;
  D p=1/(4*pi*kl*r),C=.0584/sqrt(r)+p;
  D Q=max(0.,1+c.a),back=expt(-min(300.,kl*r*Q/fac))*C;
  A1.add(2*(p*(mag(c)*m1+mag(s)*m2)+back*ml),0,outer);
  A2.add(2*(p*(mag(s)*m1+mag(c)*m2)+back*ml),0,outer);
  inc(A1.x[0],2*(p*(mag(c)*p1+mag(s)*p2)+back*mp));
  inc(A2.x[0],2*(p*(mag(s)*p1+mag(c)*p2)+back*mp));
#ifdef BOX_RETURN
  A1.add(2*p*common,0,outer); A2.add(2*p*common,0,outer);
  inc(A1.x[0],2*p*pcommon); inc(A2.x[0],2*p*pcommon);
#endif
  D L=pos(s.a*r-2),dec=kl*max(pos(r*Q-4-1e-12*r),L*L/(2*(h+2)));
  grad.add(2*ml*(1/(4*pi*kl*sq(r-2))+.19/(r-2)*expt(-min(300.,dec/(2*fac)))),g,outer);
  D zlo=(I{r/fac,h*fac}*c).a;
  D damp=c.a>=0?max(0.,1-mag(s)):0;
  src.push_back({d,e,a,b,s.a,s.b,ml,g,back,zlo,r*Q/fac,damp,max(mx/ml,px/mp)*fac,outer});
#ifdef BOX_RETURN
  // For fixed target y, integrate exp(-k*(y-z2)^2/(2*(h+q)))
  // in the source coordinate with the larger transverse variation.
  D cost=INFINITY;
  if(h<=1.1e5){
    if(s.a>1e-8)cost=max(row/ml,prow/mp)*(b-a)/s.a;
    D co=max(c.a,-c.b);
    if(co>1e-8)cost=min(cost,src.back().ratio/((b-a)*r*co));
  }
  src.back().gauss=cost*fac;
#endif
}
vector<D> polar(D base,D ratio,D cap){
  vector<D> v{0};
  while(v.back()<piu/2)v.push_back(min(piu/2.,v.back()+min(cap,base+v.back()*ratio)));
  for(int j=int(v.size())-2;j>=0;--j)if(piu-v[j]>v.back())v.push_back(piu-v[j]);
  assert(v.back()==piu);
  return v;
}
void sources(int fine){
  vector<D>D0={0,1e-7,.05,1.,80.,1600.,R2-R,1.2e5,Re-R,1e40};
  for(size_t l=1;l<D0.size();l++)for(D d=D0[l-1];d<D0[l];){
    D e=d==0?D0[l]:min(D0[l],d*(d<2e4?1.18:d<1e8?1.28:1.50));
    auto v=polar(max(1e-15,min(.00012,.021/sqrt(kl*(R+d)))),.08,.075);
    for(size_t k=1;k<v.size();k++)
      make(d,e,v[k-1],v[k],d==0?1:fine,fine);
    d=e;
  }
}
struct Tile{D p,q,a,b,xhi,ylo,yhi,dc;};
Tile tile(D p,D q,D a,D b){
  I y=I{p,q}*sn(a,b);
  return {p,q,a,b,(I{p,q}*cs(a,b)).b,y.a,y.b,max(0.,1+cs(a,b).b)};
}
// Bound the average of |x-z|^(-1) on the source rectangle, with the
// extra weight d^(-.6) in the first layer. Angular rearrangement for
// small gaps. The first layer is kept undivided for its radial integral.
D inverse(D u,D k,D gap,D h,bool first){
  D v=h*k;
  if(!first){
    if(gap>0)return (arcsinh((v+k*gap)/u)-arcsinh(k*gap/u)+1e-11)*fac/v;
    return (2*arcsinh(v/(2*u))+1e-11)/v;
  }
  return (gap>0?arcsinh(v/1e-7)+2.50000000001:2*(arcsinh(v/(2e-7))+2.50000000001))/v;
}
// In gradient mode the two accumulators hold the full derivative
// and the axial derivative. Here inv bounds the mean of 1/D and
// d is a pointwise lower bound on D on the same source rectangle.
void addgrad(Three &all,Three &axial,const Source &z,D inv,D d,D lo,D mass){
  D f=.601,x=f;
  if(d>0){
    D t=kl*d/fac;
    D a=(2+.375/t)*.09974*expt(-min(300.,kl*lo/(2*fac)));
    D p=1/(4*pi*t);
    f=min(f,p+a*(.858+1/sqrt(t)));
    x=min(f,p+a*1.214/sqrt(t));
  }
  all.add(mass*inv*f,z.g,z.outer);
  axial.add(mass*inv*x,z.g,z.outer);
}
void bound(Tile t,Three &pressure,Three &wake,D &gp){
  for(const auto &z:src){
    D r=R+z.d,h=R+z.e;
    if(r>1e5){
      D L=pos(z.sl*r-t.q),low=max(pos(z.zm-2*t.q-1e-12*r),sq(L)/(2*(h+t.q)));
      if(derivatives){
        addgrad(pressure,wake,z,1/(r-t.q),r-t.q,low,2*z.m);
        continue;
      }
      D m=2*z.m*t.q;
      pressure.add(m/(4*pi*kl*r*(r-t.q)),z.g,z.outer);
      D g=.19/(r-t.q)*expt(-min(300.,kl*low/(2*fac)));
      if(R==1600)wake.add(m*.19/(r-t.q)*expt(-min(300.,kl*low/(2*fac))),z.g,z.outer);
      else wake.add(m*g,z.g,z.outer);
      if(R==1800 && t.q<=1600)
        inc(gp,2*z.m*z.g*(1/(4*pi*kl*sq(r-t.q))+g));
      continue;
    }
    D u=z.d+(R-t.q),len=z.b-z.a;
    for(int sign:{1,-1}){
      D a=sign>0?z.a:-z.b,b=sign>0?z.b:-z.a;
      D gap=pos(max({a-t.b,t.a-b,0.}));
      gap=pos(min(gap,2*pi-max(abs(a-t.b),abs(t.a-b))-1e-13))/fac;
      D ss=2*sinlow(gap*.5)/fac,rc=sqrt(u*u+r*t.q*ss*ss)/fac;
      D rw=sqrt(u*u+r*t.p*ss*ss)/fac;
      D P=rc>0?1/rc:INFINITY,W=rw>0?1/rw:INFINITY;
      if(u<r*len && gap<2*len && t.p>0){
        D c;
        // sin(d/2)/(d/2) decreases on [0,pi]. For a target sector
        // possibly wider than this arc, use the largest possible gap.
        c=max(.63661,1-sq(gap+len+(t.b-t.a))/24);
        if(a-t.b < -pi+1e-13 || b-t.a > pi-1e-13){c=.63661;gap=0;}
        P=min(P,z.ratio*inverse(u,c/fac*sqrt(r*t.q),gap,len,z.d==0));
        W=min(W,z.ratio*inverse(u,c/fac*sqrt(r*t.p),gap,len,z.d==0));
      }
      assert(isfinite(P+W));
      D price=t.q/(4*pi*kl*r)*P;
      D dy=sign==1?max(z.sl*r-t.yhi,t.ylo-z.sh*h):max(t.ylo+z.sl*r,-z.sh*h-t.yhi);
      D lo=max({rw*z.damp,rw+z.zlo-t.xhi-1e-12*h,
                z.zm-t.q*t.dc-1e-12*h,sq(pos(dy-1e-12*h))/(2*(h+t.q)),0.});
      if(derivatives){
        addgrad(pressure,wake,z,W,rw,lo,z.m);
        continue;
      }
      if(R==1800 && t.q<=1600){
        assert(rw>199);
        inc(gp,z.m*z.g*(1/(4*pi*kl*sq(rw))+.19/rw*expt(-min(300.,kl*lo/(2*fac)))));
      }
      D U=expt(-min(300.,kl*lo/fac))*(.0584*sqrt(W)+W/(4*pi*kl));
#ifdef BOX_RETURN
      if(rw>1. && U>1e-60){
        D angle=min(2.,max(abs(a-t.b),abs(b-t.a)));
        D diam=min(h+t.q,norm2(h-t.p,sqrt(h*t.q)*angle))*fac;
        D sg=z.gauss*sqrt(2*piu*diam/kl);
        U=min(U,sg*(.0584/sqrt(rw)+1/(4*pi*kl*rw)));
      }
#endif
      // For downstream sources t(U+V)<=2/(4pi), so the two
      // singular terms may be bounded together by 1/(4pi t).
      D direct=.0292*sqrt(W)+.15916;
      if(z.damp>=.75)direct=min(direct,W/(4*pi*kl));
      D val=min(price+U,direct+1/(4*pi*kl*r));
      pressure.add(z.m*min(price,val),z.g,z.outer);
      wake.add(z.m*(pos(val-price)+z.back),z.g,z.outer);
    }
  }
}
#ifdef BOX_RETURN
#include "boxreturn.h"
#endif
int main(int argc,char**argv){
  assert(fegetround()==FE_TONEAREST && feclearexcept(FE_ALL_EXCEPT)==0);
#ifdef BOX_RETURN
  boxreturn();
#endif
  int fine=argc>1?atoi(argv[1]):3;
  assert(fine>=1 && fine<=30);
  sources(fine);
  if(!derivatives && R==1600)printf("# layers %zu cells %lld fine %d\n",src.size(),cells,fine);
  else printf("# %slayers %zu cells %lld fine %d cut %d\n",derivatives?"gradient ":"",src.size(),cells,fine,CUT);
  printf("center");A1.print();A2.print();grad.print();puts("");fflush(stdout);
  auto v=polar(.00007,.095,.14);
  vector<D> rho{2,50,250,500,800,1050,1250,1400,1500,1550,1580,1590,1596,1599};
  if(derivatives && R==1600)
    for(int j=1;j<=13;++j)rho.push_back(1600.-ldexp(1.,-j));
  rho.push_back(1600);
  if(R==1800)rho.insert(rho.end(),{1650,1700,1750,1780,1790,1796,1799,1800});
  rho.push_back(R);
  for(size_t l=1;l<rho.size();l++){
    if(argc>2 && l!=rho.size()-1)continue;
    if(l==rho.size()-1)v=polar(.000025,.028,.09);
    for(size_t i=1;i<v.size();i++){
      Three P,W;D gp=0;
      bound(tile(rho[l-1],rho[l],v[i-1],v[i]),P,W,gp);
      printf("%s %.17g %.17g %.17g %.17g",derivatives?"grad":"tile",rho[l-1],rho[l],v[i-1],v[i]);
      P.print();W.print();
      if(!derivatives && R==1800 && rho[l]<=1600)printf(" %.17g",gp*saf);
      puts("");
    }
    fflush(stdout);
  }
  assert(!fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID|FE_UNDERFLOW));
  printf("# elapsed %.3f\n",double(clock())/CLOCKS_PER_SEC);
}

// Elementary enclosures for source.cpp, used by the source integrals of
// Section 11 of the paper. All arguments are binary64 points.
// Arithmetic is strict binary64 with contraction disabled.
#include <cfenv>
#include <limits>
static_assert(numeric_limits<D>::is_iec559 && numeric_limits<D>::digits==53);
D norm2(D x,D y){return sqrt(x*x+y*y);}
D cubehalf(D x){return x*sqrt(x);}
D halfsin(D x){
  assert(0<=x&&x<=piu/2);
  D a=x*x,w=1.;
  for(int k=27;k>1;k-=2)w=1-a*w/(k*(k-1));
  return x*w;
}
D sine(D x){
  assert(0<=x&&x<=piu);
  return halfsin(x>piu/2?max(0.,pi-x):x);
}
D cosine(D x){
  assert(0<=x&&x<=piu);
  return x>pi/2?-halfsin(min(piu/2,x-pi/2)):halfsin(pi/2-x);
}
D series_exp(D x){
  assert(-301<=x&&x<=16);
  x*=1./512;
  D w=1.;
  for(int k=17;k>0;k--)w=1+x*w/k;
  for(int j=0;j<9;j++)w*=w;
  return w;
}
D expt(D x){
  static const D cutoff=series_exp(-300.);
  return x==-300.?cutoff:series_exp(x);
}
// The alternating partial sum stopping at degree eleven is a lower bound.
D sinlow(D x){
  assert(0<=x && x<=piu/2);
  D y=x*x;
  return x*(1-y*(1./6-y*(1./120-y*(1./5040-y*(1./362880-y/39916800)))));
}
D logarithm(D x){
  assert(1e-10<=x && x<=2e40);
  int n;D a=frexp(x,&n)*2;
  D z=(a-1)/(a+1),y=z*z,w=1./39;
  for(int k=37;k>0;k-=2)w=1./k+y*w;
  return 2*z*w+(n-1)*.69314718055994530942;
}
D power(D x,D p){return expt(p*logarithm(x));}
D arcsinh(D x){return logarithm(x+sqrt(1+x*x));}
D angle(D x,D y){
  assert(0<=x&&x<=192 && 1700<=y&&y<=6400);
  D z=x/y,t=z*z,w=1./25;
  for(int k=23;k>0;k-=2)w=1./k-t*w;
  return z*w;
}
// Round a running nonnegative upper sum out on every addition.
void inc(D &s,D x){s=(s+x)*1.000000000000001;}

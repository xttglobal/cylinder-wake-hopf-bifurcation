// Extra rows and the convergent small-argument expansion for the wake test.
inline I logsmall(I t){
    int p;std::frexp(t.c,&p);
    assert(p>=-30 && p<=2);
    I m=std::ldexp(1.,1-p)*t,x=(m-1.)/(m+1.);
    assert(x.hi()<.334);
    I s(0),q=x*x;
    for(int j=39;j>0;j-=2)s=s*q+frac(2,j);
    return widen(x*s,2.e-20)+(p-1)*I(.6931471805599453094,5.e-17);
}
inline void wake_scaled(I t,const double* tab,I& a,I& b){
    if(t.c>=2.)return scaled(t,tab,a,b);
    assert(t.lo()>1.e-7 && t.hi()<=2.01);
    I z=logsmall(.5*t)+I(.5772156649015328606,1.e-16);
    I h,u(1),v=-z,w(1);
    for(int i=1;i<=19;i++){
        u=u*(t*t)*frac(1,4*i*i);h=h+frac(1,i);
        v=v+u*(h-z);w=w+u*(1.-2*i*(h-z));
    }
    a=expi(t)*widen(v,1.e-30);b=expi(t)*widen(w,1.e-30)/t;
}
template<class V> inline void wake_row(int j,const V& a,const V& c,
        const V& b,const V& d,const V& ir,V& p,V& q){
    if(j==2||j==3)return longitudinal(j-2,a,c,b,d,ir,p,q);
#ifdef EXP_PART
    V W=d,K=b+W;
#else
    V W=d-(fac/KHmid)*ir,K=b+W;
#endif
    if(j==0){p=b+a*K;q=c*K;}
    else if(j==1){p=c*K;q=(1.-a)*b-a*W;}
    else{
        assert(j==4);
        p=-(1.)*(c*(KHmid*((1.-(0.-a))*b+d)+2.*a*K*ir));
        q=0.-(KHmid*(c*c*b)+(1.-2.*(a*a))*K*ir);
    }
}

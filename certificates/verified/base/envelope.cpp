#define BASE_NO_MAIN
#include "base.cpp"
#include "far.hpp"
static P trim(const P&x,I eps=I(1)<<44,int lim=15,int kp=7){
    P y;y.r=x.r;
    for(auto t:x.v){
        if(magi(t.c)<eps || (t.j&63)>=lim || ((t.j>>6)&63)>=lim || t.j/plane>=kp)
            y.r=add(y.r,magi(t.c));
        else y.put(t.j,t.c);
    }
    return y;
}
static P over(const P&x,int k){
    P y;y.r=x.r/k+1;
    for(auto t:x.v){y.put(t.j,t.c/k);y.r=add(y.r,1);}
    return y;
}
static P wakeexp(const P&x){
    P u;I c=0;
    for(auto t:x.v)if(t.j==0)c=t.c;else u.put(t.j,t.c);
    I v=add(u.n,x.r);
    if(add(c,v)<-40*unit){P z;z.r=I(1)<<47;return z;}
    A norm=exact(v),y=ex(exact(c));
    assert(norm.hi()<26);
    u.r=x.r;u=trim(u,I(1)<<52);
    P p(y),w=p;
    A rem=y;
    for(int j=1;j<=100;j++){
        rem=rem*norm/j;
        if(j>2*norm.hi()&&rem.hi()<1.e-16){
            w.r=add(w.r,magi(quant(2*rem))+1);
            return w;
        }
        p=trim(over(p*u,j),I(1)<<43);
        w=w+p;
    }
    abort();
}
P one=P::whole(1),iv,sv,ff,ll,fac;
static P par(int k){
    A lc=23.465,r=A(250000000)/power(10,10)+1/power(10,11);
    A a=k==-1?1/lc:sqroot(pi()/lc);
    P v;
    for(int j=0;j<10;j++){
        v.put(plane*j,quant(a));v.r++;
        a=a*(A(-1)/(k==-1?1:2)-j)*r/lc/(j+1);
    }
    v.r=add(v.r,2*magi(quant(a))+2);v.finish();return v;
}
static array<P,5> geom(const Cell&c){
    auto &S=c.S,&C=c.C,&M=c.s.M,&X=c.s.Xi;
    P t=c.pt-(M+2*X*M)*C,x=c.px+(2*X*M-M)*S;
    P a=c.pxt+(2*X*M-M)*C-t,b=c.pxx+(3*M-2*X*M)*S-x,d=c.ptt+(M+2*X*M)*S+x;
    P sc=S*C,ss=S*S,cc=C*C;
    return {C*t+S*x,S*t-C*x,(cc-ss)*a+sc*(b-d),2*sc*a+ss*b+cc*d,2*sc*a-cc*b-ss*d};
}
struct Envelope{
    const Strip &s;
    P scale,inv,T,R,ti;
    A root,base[4],ir,ih;
    Envelope(const Strip&s):s(s){
        scale=analytic(s.x,s.hx,stride,1,2);inv=analytic(s.x,s.hx,stride,-1,2);
        T=over(ll*s.E,2);R=s.E*fac;ti=2*iv*s.M;
        root=sqroot(s.rl/(1+s.rl));ir=1/s.rh;ih=sqroot(ir);
        for(int k=0;k<4;k++)base[k]=ec(k)*power(root,k==0?1:k==2?3:2);
    }
    double run(const Cell&c,int &row){
        auto w=geom(c);
        auto &C=c.C,&S=c.S;
        P h=T*(one-C),G=over(one,4)+over(h,2);
        P a=trim(wakeexp(-h)*sv*inv,I(1)<<36);
        P u=ti*ti;
        auto approx=[&](P p,int b){
            I rem=up(up(up(ti.bound(),ti.bound()),ti.bound()),a.bound());
            p.r=add(p.r,scaleI(rem,b)/100+1);return trim(p,I(1)<<38);
        };
        P k0=approx(a*(one-over(ti,8)+over(9*u,128)),8);
        P k1=approx(a*(one+over(3*ti,8)-over(15*u,128)),11);
        P dq=approx(a*(over(ti,2)-over(24*u,128)),19);
        P D=k1-ti,z=2*C*D;
        array<P,5> E={R*(k0+C*D),R*S*D,R*(T*(k0*S*S)+(one-2*C*C)*D),
                       -(R*S)*(T*(k1+C*k0)+z),-(R*S)*(T*((C-one)*k0-dq)+z)};
        P v[5];
        for(int i=0;i<5;i++)v[i]=trim(restrictp(w[i])-ff*E[i],I(1)<<47);
        A glow=1+2*vmin*s.rl*power(sn((c.t-c.ht)/2),2),g=sqroot(glow);
        double worst=0;
        auto test=[&](int k,const P&x,const A&d,bool square){
            const double b=d.lo();assert(b>0);
            double q=bound(x,.986*b,6)/b;
            if(square)q=sqrt(q);
            assert(isfinite(q));
            if(q>worst){worst=q;row=k;}
        };
        test(0,v[0]*v[0]*G,power(base[0]+7*g*ir,2)/4,true);
        test(1,v[1]*scale,base[1]+7*ih,false);
        test(2,(v[2]*v[2]+v[4]*v[4])*G,power(base[2]+14*g*ir,2)/4,true);
        test(3,v[3]*inv*G,(base[3]+14*glow*ir*ih)/4,false);
        return worst;
    }
    static I scaleI(I a,int k){return ::scale(a,k);}
};
int main(){
    fpg_main();
    assert(fesetround(FE_UPWARD)==0);
    volatile double a=1,b=0x1p-70;assert(a+b>1&&-a-b==-1);
    int start=read1<int>(),stop=read1<int>();read_header();make_bern();
    sv=par(-2);iv=par(-1);ff=restrictp(F);ll=restrictp(lam);fac=P(1/(4*pi()));
    assert(ub(ff.bound())<Fmax.lo());
    double best=0,join=0;
    for(int e=start;e<stop;e++){
        double t=now();Strip s(e);Envelope env(s);
        int lmax=-1,kmax=-1;double high=0;
        for(int l=0;l<s.n;l++){
            Cell c(s,l);
            int k=0;double z=env.run(c,k);
            if(z>high){lmax=l;kmax=k;high=z;}
            if(z>=1)fprintf(stderr,"failed e%d l%d k%d z%.8g\n",e,l,k,z);
        }
        best=max(best,high);if(e>=167)join=max(join,high);
        printf("e%d n%d r%.7g env%.10g l%d k%d time%.4g\n",e,s.n,s.rl.lo(),high,lmax,kmax,now()-t);fflush(stdout);
    }
    assert(read1<int>()==174123&&getchar()==EOF);
    printf("maximum %.12g join %.12g F %.12g\n",best,join,ub(ff.bound()));
    if(start==111&&stop==174){
        assert(ex(A(xnodes[111])).hi()<=1600);assert(best<1);
        fpg_check();
        puts("FINITE ENVELOPE PASS before blending");
    }else puts("ENVELOPE SAMPLE");
    rusage ru;getrusage(RUSAGE_SELF,&ru);printf("cpu %.3g peak %ld KiB\n",now(),ru.ru_maxrss);
}

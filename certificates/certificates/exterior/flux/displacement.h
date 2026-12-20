// Integrate in displacement polar coordinates near the pole. For larger D,
// also use displacement sectors with precomputed kernel masses, taking the
// better of both coverings on the same part of the source.
constexpr double dstart=1./1024;
struct KMass{
    Four w={},g={};
    void add(Kernel k,double area,double extra0=0,double extra1=0){
        Row r=k.rows();
        for(int i=0;i<4;i++){
            double z=r[i]+(i<2?extra0:extra1);
            w[i]+=area*sqr(z);g[i]+=area*z;
        }
    }
    void apply(Bound& b,Dens a,double R)const{
        for(int i=0;i<4;i++){
            b.w[i]+=w[i]*sqr(a.w);b.u[i]+=g[i]*a.g;b.v[i]+=w[i]*sqr(a.g*R);
        }
    }
};
struct Ring{
    double l,h;
    KMass k;
};
vector<Ring> nearpole;
struct Zone{
    double l,h;
    I X,Y;
    KMass k;
};
vector<Zone> zones;
double mag(I v){return max(abs(v.lo),abs(v.hi));}
Kernel signedwake(double l,double h,double a,double b){
    AD m=angd(a,b);I s=mk(m.sl,m.sh),c=mk(-m.ch,-m.cl),o=mk(m.bl,m.bh);
    I T=wl(KL*l,KH*h),r=wl(1/h,1/l);
    I k=mk(KL,KH),one={1,1},two={2,2};
    I E=wl(exp(-min(300.,T.hi*o.hi)),exp(-min(300.,T.lo*o.lo)));
    if(T.hi*o.hi>=300)E.lo=0;
    I v=wl(.09973557010035/sqrt(T.hi),.09973557010037/sqrt(T.lo))*E;
    I B=v*mk(1-.12500001/T.lo,1);
    I Q=v*wl(.5/T.hi,.5/T.lo)*mk(1-.37500001/T.lo,1);
    I H=B+Q,L=(one-two*mk(m.c2l,m.c2h))*H*r;
    Kernel K=wake(l,LL*l*m.bl*dn);
    K.e=min(K.e,mag(B+c*H));K.f=min(K.f,mag(s*H));K.g=min(K.g,mag(o*B-c*Q));
    K.l=min(K.l,mag(k*s*s*B+L));K.n=min(K.n,mag(k*(o*o*B-two*c*Q)-L));
    K.m=min(K.m,mag(s*(k*(o*B+Q)-two*c*H*r)));
    K.h=min(K.h,mag(s*(k*((one+c)*B+Q)+two*c*H*r)));
    return K;
}
void makemasses(){
    for(double a=dstart;a<1;){
        double b=min(1.,a*1.04);
        Ring z{a,b,{}};
        for(double f=0;f<PIU;){
            double g=min(PIU,f+.024);
            PV p=pval(angd(f,g),a*KL*dn,b*KH*up);
            Kernel k(1,0,0);
            double iw=up/(4*PI),id=iw/a;
            k.e=p.e11*iw;k.f=p.e2*iw;k.g=p.e22*iw;
            k.l=p.A*id;k.m=p.B1*id;k.n=p.C*id;k.h=p.B2*id;
            z.k.add(k,(b-a)*(b+a)*(g-f)*up);
            f=g;
        }
        nearpole.push_back(z);a=b;
    }
    for(double a=1;a<10000;){
        double b=a*1.12;
        for(double f=0;f<PIU;){
            double h=min(PIU,f+max(.8/sqrt(KL*a),.18*f));
            if(LL*a*2*isin2h({f,h}).lo*dn>=210)break;
            Zone z{a,b,mk(a,b)*icos({f,h}),mk(a,b)*isin({f,h}),{}};
            for(int i=0;i<4;i++)for(int j=0;j<8;j++){
                double l=a+(b-a)*(i/4.),u=a+(b-a)*((i+1)/4.);
                double q=f+(h-f)*(j/8.),t=f+(h-f)*((j+1)/8.);
                z.k.add(signedwake(l,u,q,t),.5*(u-l)*(u+l)*(t-q)*up);
            }
            zones.push_back(z);f=h;
        }
        a=b;
    }
}
#ifdef THIN
// Full angular integral of the squared gradient after removing 1/D.
double small_gradient(int i){
    double v=0;
    for(double a=0;a<PIU;){
        double b=min(PIU,a+.024);
        PV p=pval(angd(a,b),0,KH*dstart*up);
        double z=i==2?sqr(p.A)+2*sqr(p.B1)+sqr(p.C):sqr(p.A)+sqr(p.B2);
        v+=2*(b-a)*z/sqr(4*PI);
        a=b;
    }
    return v*up;
}
#endif
void singular(const Sector& t,Bound& w,double value,double der){
    double d=(t.p-1600)*dn;
    if(d>=1)return;
    double R;
    Dens x=local(t,{-1,1},{-1,1},R);
    KMass m;
    if(d<dstart){
        assert(t.q-1600>=dstart);
        assert(t.q-1600<=dstart||t.p-1600>=dstart);
        // Below dstart, D* derivative prices multiplied by (d/dstart)^.6.
        // Value <= 1-log D, derivatives <= 1.21/D.
        double y=1-log(dstart);
        for(int i=0;i<4;i++){
            m.w[i]=i<2?PI*sqr(dstart)*(y*y+y+.5):2*PI*sqr(1.21)*.31;
#ifdef THIN
            if(i>=2)m.w[i]=small_gradient(i)*.31;
#endif
            m.g[i]=i<2?PI*sqr(dstart)*(y+.5):2*PI*1.21*dstart;
        }
    }
    for(auto& z:nearpole)if(z.h>=d)
        for(int i=0;i<4;i++){m.w[i]+=z.k.w[i];m.g[i]+=z.k.g[i];}
    // Combine with the polynomial on this ball by the triangle inequality.
    for(int i=0;i<4;i++){
        double u=i<2?value:der;
        m.w[i]=sqr(sqrt(m.w[i])+sqrt(PI)*u);
        m.g[i]+=PI*u;
    }
    m.apply(w,x,R);
}

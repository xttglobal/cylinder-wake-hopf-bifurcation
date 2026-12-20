// Signed residual of the free primal continuation on the inner collar.
#define ENDPOINTS
#include "mean.cpp"
struct Polar{P x,t,p,q,b;};
Polar continuation(const vector<double>& c,const Axis& x,const Axis& t){
    P o=constant(1),ir=elem(x,3),D=ir,X,T=constant(c[0]),XX,XT,TT;
    for(int n=1;n<=4;n++){
        P amp=D*c[n+(n>1)],h=amp*trig(t,t.m*n,t.h*n,false),
          ht=amp*trig(t,t.m*n,t.h*n,true)*n;
        X=X-h*n;T=T+ht;XX=XX+h*(n*n);XT=XT-ht*n;TT=TT-h*(n*n);
        D=(D*ir)*1280;
    }
    // Gaussian wake. In this part of the collar the cutoff is 1.
    B cc=root(pi)*2*c[0];
    Axis half=x;half.m=x.m*.5;half.h=x.h*.5;
    P a=elem(half,2)*root(lam);
    P y=a*trig(t,t.m*.5,t.h*.5,false),yt=a*trig(t,t.m*.5,t.h*.5,true)*.5;
    if(-((y-constant(y[0][0])).up()-y[0][0])<8){
        assert(t.r.up()<1);
        P z=y*y,d=ir*c[2],e;
        int k=1;
        while((z-constant(z[0][0])).up()>k*.98)k*=2;
        assert(k<=16);
        e=expneg(z*inv(k));
        for(;k>1;k/=2)e=e*e;
        P q=d*(o-z*2)-constant(cc);
        X=X+y*e*(d*(-(o*.5)-z)-constant(cc*.5));
        T=T+yt*e*q;
        XX=XX+y*e*(d*(z*z+o*.25)+(z-o*.5)*(cc*.5));
        XT=XT+yt*e*(d*(z*z*2-z*2-o*.5)+(z*2-o)*(cc*.5));
        TT=TT+y*e*((constant(2*cc)+d*(z*4-o*6))*yt*yt-q*.25);
    }else{
        X=wide(X,1e-15L);T=wide(T,1e-15L);XX=wide(XX,1e-15L);
        XT=wide(XT,1e-15L);TT=wide(TT,1e-15L);
    }
    return {X,T,XT-T,TT+X,X-XX};
}
pair<P,P> residual(const vector<double>& c,const Row& row,int j,const Axis& t){
    const Axis& x=row.x;
    P ir=elem(x,3),u=line(x),st=elem(t,0),ct=elem(t,1);
    Tile z,dz;
    row.steady(j,t,z,dz);
    auto d=[&](int i,int j){return wide(z.field(x,t,i,j),dz.field(x,t,i,j).up());};
    P X=d(1,0)+ir*(u*2-constant(1))*st;
    P T=d(0,1)-ir*(u*2+constant(1))*ct;
    P XX=d(2,0)+ir*(constant(3)-u*2)*st;
    P TT=d(0,2)+ir*(u*2+constant(1))*st;
    P XT=d(1,1)+ir*(u*2-constant(1))*ct;
    Polar m=continuation(c,x,t);
    P p=XT-T,q=TT+X,b=X-XX;
    P R=m.p*T-m.q*X+p*m.t-q*m.x,S=m.b*T+m.p*X+b*m.t+p*m.x;
    Set mt=herm(row.s.mt,row.tag(j,1),t);
    for(int i=0;i<2;i++){
        auto a=row.mode(j,t,i,mt);
        P w=(a.field(x,t,2)+a.field(x,t,0,2))*.5;
        R=R-w*a.field(x,t,1);S=S-w*a.field(x,t,0,1);
    }
    return {restrict_to((R*ct-S*st)*ir*lam,x,t),restrict_to((R*st+S*ct)*ir*lam,x,t)};
}
int main(){
    fpg_main();
    Input s;
    assert(s.adj && s.n==61);
    auto c=arr<double>(6);
    B rw,primitive2,mean;
    for(int i=0;i<s.n;i++){
        Row row(s);
        assert(row.ring==8);
        vector<P> a,b;
        P am,bm,as,bs;
        int n=row.t.size()-1;
        B dx=2*row.x.w,w=2*(1+row.x.r);
        for(int j=0;j<n;j++){
            Axis t=row.angle(j);B dt=t.w*2;
            auto [u,v]=residual(c,row,j,t);
            rw=rw+2*dx*dt*w*w*(sq(u)+sq(v));
            am=am+avet(u)*dt;
            a.push_back(u);b.push_back(primitive(v,t.w,bs));
            bm=bm+avet(b.back())*dt;
        }
        am=am*inv(pi);bm=bm*inv(pi);
        mean=mean+sqrtpoint((sq(am)*row.x.r*dx*dx*(2*pi)).up());
        for(int j=0;j<n;j++){
            Axis t=row.angle(j);
            P h=primitive(a[j]-am,t.w,as);
            primitive2=primitive2+4*dx*t.w*(sq(h)+sq(b[j]-bm));
        }
    }
    assert(getchar()==EOF);
    printf("signed %d %.12Lg %.12Lg %.12Lg\n",s.n,sqrtpoint(rw.up()).up()*1.000001L,
           sqrtpoint(primitive2.up()).up()*1.000001L,mean.up()*1.000001L);
    fpg_check();
    fprintf(stderr,"%.2f cpu s\n",double(clock())/CLOCKS_PER_SEC);
}

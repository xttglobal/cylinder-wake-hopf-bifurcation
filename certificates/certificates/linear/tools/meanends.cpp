// Additional wall, collar and mode tail estimates for Section 15.
#define ENDPOINTS
#include "mean.cpp"
#include "meanext.cpp"
D hyp(D x,D y){return rad(x*x+y*y);}
void wall(const Input& s){
    B total;
    for(int i=0;i<s.n;i++){
        Row r(s);
        assert(r.ring<2&&!r.lift);
        auto& x=r.x;P ir=elem(x,4);
        for(int j=0;j<int(r.t.size())-1;j++){
            Axis t=r.angle(j);
            auto b=bs(s.bt,r.tag(j,0),s.p,t);
            auto m=r.trial(j,t,0,b),g=r.trial(j,t,1,b);
            auto d=[&](int a,int b){return m.field(x,t,a+2,b)+m.field(x,t,a,b+2);};
            auto u=[&](P y){return sq(restrict_to(y,x,t));};
            P k=d(0,0),fx=ir*(d(1,0)-k*2)-g.field(x,t,1,0);
            P ft=ir*d(0,1)-g.field(x,t,0,1);
            P f=ir*k-g.field(x,t);
            B w=ex(x.r)*(1+x.r);
            B q=u(fx)+u(ft);
            if(r.ring==1)q=2*(q+16*u(f));
            total=total+w*w*q*8*x.w*t.w;
        }
    }
    printf("wall %.12Lg\n",2*rad(total.up())*1.000001L+1e-30L);
}
struct Flux {D vel,curl,strain;};
Flux modeflux(const Input& s,int l,int k,int key,const Axis& x,const Axis& t){
    auto xm=herm(s.mx,l,x),tm=herm(s.mt,k,t);
    D a=0,b=0,c=0;
    for(int u=key;u<key+2;u++){
        Tile z=Row::modecell(s,l,k,u,xm,tm);
        auto d=[&](int i,int j){return z.field(x,t,i,j);};
        P X=d(1,0),T=d(0,1),XX=d(2,0),TT=d(0,2),XT=d(1,1);
        a+=sqr(X.up())+sqr(T.up());
        b+=sqr((XX+TT).up());
        c+=sqr(2*(XT-T).up())+sqr((TT+X*2-XX).up());
    }
    return {rad(a),rad(b),rad(c)};
}
void tails(const Input& s){
    D source=0,value=0,jcost=0,edge=0;
    int count=0;
    for(int i=0;i<int(s.mx.size())-1;i++){
        B left=s.mx[i],right=s.mx[i+1];
        if(right.m<s.join.m-1e-10L)continue;
        assert(abs((right-s.join).m)>1e-10L && abs((left-s.join).m)>1e-10L);
        bool first=left.m<s.join.m;
        Axis x(first?s.join:left,right);
        D r=lower(ex(x.l)),R=ex(x.r).up();
        D V=max(1.L,min(R,5.e6L)/6400)*cap(5.01L)/lowerroot(r);
        for(int k=0;k<int(s.mt.size())-1;k++){
            Axis t(s.mt[k],s.mt[k+1]);
            auto p=modeflux(s,i,k,0,x,t),z=modeflux(s,i,k,2,x,t);
            D L=1+2*high*R*sqr(sn(t.r*.5).up());
            D f=.5L*p.curl*p.vel;
            D ds=4*t.w.up(),vol=ds*2*x.w.up();
            source=max(source,f*L/(16*lowerroot(r)));
            value+=vol*high*f*cap(.0001L)/r/lowerroot(r);
            jcost+=vol*2*V*p.vel*z.strain/r;
            if(first)edge+=ds*2*V*p.vel*z.vel/r;
            count++;
        }
    }
    printf("tails %d source %.12Lg value %.12Lg j %.12Lg edge %.12Lg\n",count,
        source*1.00001L+1e-40L,value*1.00001L+1e-40L,
        jcost*1.00001L+1e-40L,edge*1.00001L+1e-40L);
}
void collar(const Input& s){
    D weighted=0,primitive=0,mean=0,curl=0,vel=0,L4=0;
    for(int i=0;i<s.n;i++){
        Row row(s);
        assert(row.ring==8&&row.lift);
        auto& x=row.x;
        D r=lower(ex(x.l)),R=ex(x.r).up(),dx=2*x.w.up();
        auto [v,g]=potential(primal,r);
        D h=rad(r),H=rad(R),force=0;
        P ir=elem(x,3),u=line(x);
        for(int j=0;j<int(row.t.size())-1;j++){
            Axis t=row.angle(j);
            P st=elem(t,0),ct=elem(t,1);
            Tile z,dz;
            row.steady(j,t,z,dz);
            auto d=[&](int i,int j){return wide(z.field(x,t,i,j),dz.field(x,t,i,j).up());};
            P X=d(1,0)+ir*(u*2-constant(1))*st;
            P T=d(0,1)-ir*(u*2+constant(1))*ct;
            P XX=d(2,0)+ir*(constant(3)-u*2)*st;
            P TT=d(0,2)+ir*(u*2+constant(1))*st;
            P XT=d(1,1)+ir*(u*2-constant(1))*ct;
            // Polar velocity and each of the two Cartesian directional derivatives.
            P p=XT-T,q=TT+X,b=X-XX;
            D w1=(T*ct+X*st).up(),w2=(T*st-X*ct).up();
            D d1=hyp((ct*p-st*q).up(),(ct*b+st*p).up());
            D d2=hyp((st*p+ct*q).up(),(st*b-ct*p).up());
            B lo=sn(t.l*.5);
            auto [a,y,aa,ay,yy]=wake(primal,r,max(0.L,lower(B(lowerroot(lower(B(low)*r)))*max(0.L,lower(lo)))),
                                               rad(high*R)*sn(t.r*.5).up());
            D m1=v+a+H*y,m2=v+a+H*y*st.up();
            D l=H*(ay+y),n=R*yy+a,o=a+aa;
            D b1=g+l+o+st.up()*n,b2=g+l+n+o;
            auto m=modeflux(s,row.l,row.tag(j,1),0,x,t);
            D F=high*(w1*b1+w2*b2+m1*d1+m2*d2+.5L*m.curl*m.vel)/r+1e-25L;
            D dt=2*t.w.up(),vol=2*dx*dt,vm=m1/r;
            force+=dt*F;
            weighted+=vol*sqr(2*(1+x.r.up())*F);
            curl+=vol*sqr((aa+R*yy+1e-20L)/r);
            vel+=vol*sqr(vm);
            L4+=vol*sqr(sqr(m1)/r);
        }
        mean+=rad(2/3.14159L)*dx*rad(x.r.up())*force;
        primitive+=2*pi.up()/3*dx*force*force;
    }
    printf("collar rho_w %.12Lg primitive %.12Lg mean %.12Lg curl %.12Lg vel %.12Lg L4sq %.12Lg\n",
        rad(weighted)*1.00001L,rad(primitive)*1.00001L,mean*1.00001L,
        rad(curl)*1.00001L,rad(vel)*1.00001L,rad(L4)*1.00001L);
}
int main(){
    fpg_main();
    Input s;
    assert(s.n==(s.adj?61:65));
    if(s.adj){tails(s);collar(s);}
    else wall(s);
    assert(getchar()==EOF);
    fpg_check();
    fprintf(stderr,"%.2f cpu s\n",double(clock())/CLOCKS_PER_SEC);
}

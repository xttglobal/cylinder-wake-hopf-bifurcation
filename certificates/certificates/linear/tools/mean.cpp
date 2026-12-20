// Pair of independent weak-error calculations. See Section 15.
#include "meanpoly.h"
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <map>
#include <tuple>
template<class T> T read1(){
    T x;assert(fread(&x,sizeof(x),1,stdin)==1);return x;
}
template<class T> vector<T> arr(int n){
    vector<T>a(n);assert(int(fread(a.data(),sizeof(T),n,stdin))==n);return a;
}
int num(){return read1<int>();}
vector<B> knots(B scale=1){
    auto y=arr<double>(num());vector<B>a;
    for(double v:y)a.push_back(scale*v);
    return a;
}
void clampknots(vector<B>&v,int p){
    B l=v.front(),r=v.back();v.insert(v.begin(),p,l);v.insert(v.end(),p,r);
}
struct Strow {
    vector<B> k;
    vector<L> y;
};
struct Input {
    bool adj,imag,drag;
    int n=0,j0=0,p=0,nt=0,nm=0;
    vector<B> sx,bx,bt,mx,mt;
    vector<Strow> rows;
    vector<double> coef;
    vector<int64_t> data;
    vector<int8_t> powers;
    B join;
    vector<B> c0,c1,wall;
    Input(){
        int code=num();adj=code!=0;imag=code==2;p=adj?6:7;join=lg(adj?1600:1280);
        drag=code==3;
        assert(0<=code&&code<=3);
        sx=knots();
        rows.resize(sx.size()-13);
        for(auto& r:rows){
            r.k=knots(pi/11);r.y=arr<L>(6*(r.k.size()-13));
        }
        bx=knots();bt=knots(pi/pi0);bx.back()=join;
        clampknots(bx,p);clampknots(bt,p);
        nt=bt.size()-p-1;
        int nx=bx.size()-p-1;
        coef=arr<double>(nx*3*nt+6);
        for(int i=0;i<nx;i++){
            B z=0;
            for(int j=1;j<=p;j++)z=z+bx[i+j];
            if(drag){
                B t=z/p,u=1-t;
                wall.push_back(i<2?1+t:t.m<1?(1+4*t)*u*u*u:B(0));
            }
            z=z/p-join;
            // coefficients of the extension can be chosen freely except
            // at the last two nodes. Use the indicated midpoint cutoff.
            B h=z.m<=-1?B(0):(1+z)*(1+z)*(1-2*z);
            if(i>=nx-2)h=1;
            c0.push_back(h);c1.push_back(z*h);
        }
        mx=knots();mt=knots(pi/pi0);
        nm=(6*(mx.size()-1)+2)*(6*(mt.size()-1)+2);
        data=arr<int64_t>(12*nm);powers=arr<int8_t>(nm);
        n=num();j0=num();
    }
};
struct Tile {
    B c[N][N];
    P field(const Axis& x,const Axis& t,int a=0,int b=0)const{
        P y;B v=1;
        for(int i=0;i<a;i++)v=v*x.ih;
        for(int i=0;i<b;i++)v=v*t.ih;
        for(int i=a;i<N;i++)for(int j=b;j<N;j++){
            int q=1;
            for(int m=0;m<a;m++)q*=i-m;
            for(int m=0;m<b;m++)q*=j-m;
            y.put(i-a,j-b,c[i][j]*v*q);
        }
        y.finish();return y;
    }
    void add(const U& x,const U& t,int nx,int nt){
        for(int i=0;i<=nx;i++)for(int j=0;j<=nt;j++)c[i][j]=c[i][j]+x[i]*t[j];
    }
};
U combine(const Set& z,const B* v,int p){
    U y;
    for(int j=0;j<=p;j++)for(int i=0;i<=p;i++)y[i]=y[i]+z[j][i]*v[j];
    return y;
}
struct Row {
    const Input& s;
    int idx,ring,j,k,l,lift,final;
    Axis x;
    vector<double> t;
    vector<int> tags;
    int stride;
    Set xu,xb,xm;
    U h0,h1,wall;
    static Axis xx(const Input& s,bool final){
        B a=read1<double>(),b=read1<double>();
        if(s.adj){
            static const B cut=lg(1280);
            if(abs(a.m-cut.m)<1e-12L)a=cut;
            if(abs(b.m-cut.m)<1e-12L)b=cut;
        }
        return Axis(a,final?s.join:b);
    }
    Row(const Input& d):s(d),idx(num()),ring(num()),j(num()),k(num()),l(num()),
            lift(num()),final(num()),x(xx(d,final)),t(arr<double>(num())){
        stride=lift&&!s.adj?28:15;
        tags=arr<int>(stride*(t.size()-1));
        xu=bs(s.sx,j,12,x);xb=bs(s.bx,k,s.p,x);xm=herm(s.mx,l,x);
        h0=combine(xb,&s.c0[k],s.p);h1=combine(xb,&s.c1[k],s.p);
        if(s.drag)wall=combine(xb,&s.wall[k],s.p);
        if(!lift)for(int i=0;i<=s.p;i++)assert(s.c0[k+i].m==0);
    }
    Axis angle(int i)const{
        auto at=[&](int l){return pi*B(t[l],1.2e-16*t[l]+1e-40L);};
        return Axis(at(i),at(i+1));
    }
    int tag(int i,int h)const{return tags[stride*i+h];}
    Tile trial(int i,const Axis& a,int key,const Set& y)const{
        Tile z;
        for(int m=0;m<=s.p;m++){
            B v[N];
            for(int n=0;n<=s.p;n++)v[n]=s.coef[(3*(k+m)+key)*s.nt+tag(i,0)+n];
            z.add(xb[m],combine(y,v,s.p),s.p,s.p);
        }
        return z;
    }
    static Tile modecell(const Input& s,int l,int k,int key,const Set& xm,const Set& y){
        Tile z;
        static const B u=(lc-B(23.465))/B(.04,1e-17L),scale=inv(root(2));
        constexpr int map[]={0,1,6,7,2,3,4,5};
        for(int m=0;m<8;m++){
            B v[N];
            for(int n=0;n<8;n++){
                int b=(6*l+map[m])*(6*(s.mt.size()-1)+2)+6*k+map[n];
                auto d=[&](int r){return B(ldexpl(L(s.data[((key/2*3+r)*2+key%2)*s.nm+b]),s.powers[b]));};
                v[n]=(d(0)+u*(d(1)+u*d(2)))*scale;
            }
            z.add(xm[m],combine(y,v,7),7,7);
        }
        return z;
    }
    Tile mode(int i,const Axis& a,int key,const Set& y)const{
        return modecell(s,l,tag(i,1),key,xm,y);
    }
    // Separate the lambda dependence before taking physical derivatives.
    // The return values are the centre and a bound on the scaled derivative.
    void steady(int i,const Axis& a,Tile& z,Tile& dz,bool atjoin=false)const{
        int b=atjoin?s.j0:j;
        Set X;
        if(atjoin)X=bs(s.sx,b,12,Axis(s.join,s.join));
        const Set& rx=atjoin?X:xu;
        using Key=tuple<int,int,double,double>;
        static map<Key,pair<U,U>> cache;
        if(!atjoin)while(!cache.empty() && get<0>(cache.begin()->first)<b)cache.erase(cache.begin());
        for(int m=0;m<13;m++){
            const auto& r=s.rows[b+m];
            int g=tag(i,2+m+(atjoin?13:0));
            auto [it,fresh]=cache.try_emplace(make_tuple(b+m,g,t[i],t[i+1]));
            auto& [w,q]=it->second;
            if(fresh){
            Set T=bs(r.k,g,12,a);
            B v[13],d[13];
            // Evaluate the six coefficients in T first. Separate the
            // linear and higher terms only after this transformation.
            U u[6];
            for(int h=0;h<6;h++){
                for(int n=0;n<13;n++)v[n]=r.y[h*(r.k.size()-13)+g+n];
                u[h]=combine(T,v,12);
            }
            w=u[5];
            B tau=lc-23.465;
            for(int h=4;h>=0;h--){
                q=q*(lam-23.465)+w;
                w=w*tau+u[h];
            }
            }
            z.add(rx[m],w,12,12);
            dz.add(rx[m],q*B(lam.e),12,12);
        }
    }
};
P constant(B a){P p;p.put(0,0,a);p.finish();return p;}
P wide(P a,L e){a.e+=e;a.finish();return a;}
P line(const Axis& x,bool angle=false){
    P a=constant(x.m);a.put(!angle,angle,x.h);a.finish();return a;
}
P trig(const Axis& t,B m,B d,bool cosine){
    B sn0=sn(m),cs0=cs(m),b=1;P h;
    for(int i=0;i<N;i++){
        h.put(0,i,(cosine?cs0:sn0)*b);
        B q=sn0;sn0=cs0;cs0=-q;
        b=b*d/(i+1);
    }
    h.e+=b.up();h.finish();return h;
}
struct A {P v,d,dd;};
A operator+(const A& a,const A& b){return {a.v+b.v,a.d+b.d,a.dd+b.dd};}
A operator-(const A& a){return {-a.v,-a.d,-a.dd};}
A operator-(const A& a,const A& b){return a+(-b);}
A operator*(const A& a,B b){return {a.v*b,a.d*b,a.dd*b};}
A operator*(const A& a,const A& b){
    return {a.v*b.v,a.v*b.d+a.d*b.v,a.dd*b.v+a.v*b.dd+a.d*b.d*2};
}
A con(B b){return {constant(b),P(),P()};}
A sine(const Axis& t,int n,bool co=false){
    P v=trig(t,t.m*n,t.h*n,co);
    return {v,trig(t,t.m*n,t.h*n,!co)*(co?-n:n),v*(-n*n)};
}
P anti0(const P& a,B h){
    P v;
    for(int j=0;j<N-1;j++)v.put(0,j+1,h*a[0][j]/(j+1));
    v.e+=h.up()*(a.e+abs(a[0][N-1])/N);v.finish();return v;
}
P expneg(const P& z){
    B u=z[0][0];
    P v=constant(u)-z;
    L b=v.up();assert(b<1.2L);
    P a=constant(1);B err=4;
    for(int i=20;i>0;i--){a=constant(1)+(v*a)*inv(i);err=err*b/i;}
    return wide(a,err.up()*b/21)*ex(-u);
}
struct Trace { A h,hx,g,k; };
P origin(P q){
    for(int i=1;i<N;i++)for(int j=0;j<N;j++)q[i][j]=0;
    return q;
}
Trace trace(const Row& row,int cell,const Axis& t){
    const auto& s=row.s;
    B R=s.adj?1600:1280,ir=inv(R),sg=s.adj?-1:1;
    const double *c=&s.coef[s.coef.size()-6];
    A T{line(t,true),constant(1),P()};
    if(s.adj)T=con(pi)-T;
    A H=(T-con(pi))*(sg*c[0]),X=con(0),g=con(0),k=con(0);
    A st=sine(t,1),ct=sine(t,1,true);
    if(s.adj){g=st*(-lam*ir*c[0]);k=ct*(lam*ir*c[0]);}
    for(int n=1;n<=4;n++){
        B b=ir*c[n+(n>1)];
        A v=sine(t,n)*b;
        H=H+v;X=X-v*n;
        if(s.adj){
            g=g-sine(t,n+1)*(n*b*lam*ir);
            k=k+sine(t,n+1,true)*(n*b*lam*ir);
        }
    }
    A Y,W;
    B b=root(lam*R),m=(s.adj?pi-t.m:t.m)*.5,d=t.h*(sg*.5);
    B y0=b*sn(m);
    A F=con(0),D=con(0),G=con(0);
    if(-(y0.e-y0.m+b.up()*d.up())<9){
        assert(m.up()+d.up()<.75L);
        P y=trig(t,m,d,false)*b;
        Y={y,trig(t,m,d,true)*(b*sg*.5),y*(-.25)};
        A z=Y*Y;
        P w=expneg(z.v);
        W={w,-(w*z.d),w*(z.d*z.d-z.dd)};
        // Uncut complementary error function around the wake. The
        // smooth cutoff is identically one throughout these cells.
        B er=erfcball(y0);
        B cc=root(pi)*2;
        P q=w*Y.d*(-cc);
        A e{constant(pi*er)+anti0(q,t.h),q,(W.d*Y.d+w*Y.dd)*(-cc)};
        A yw=Y*W;
        B v=sg*c[0],u=c[2]*ir;
        F=e*v+yw*u;
        D=yw*(-v*cc*.5)+yw*(con(-.5)-z)*u;
        G=yw*(v*cc*lam*ir*.5)+yw*(z*2+(z*4-con(6))*(lam*R*.25))*(u*ir*ir);
    }else{
        // Uniform tail allowance also covers the derivatives on the cut.
        P z=wide(P(),1e-18);F=D=G=A{z,z,z};
    }
    H=H+F;X=X+D;
    if(!s.adj){
        g=G;
        A Ft{F.d,F.dd,P()},Ht{H.d,H.dd,P()};
        Axis ax(s.join,s.join);Tile z,dz;
        row.steady(cell,t,z,dz,true);
        auto deriv=[&](int i,int j){
            P w=origin(z.field(ax,t,i,j));
            return wide(w,origin(dz.field(ax,t,i,j)).up());
        };
        B L=s.join;
        A wt{deriv(0,1),deriv(0,2),P()},wx{deriv(1,0),deriv(1,1),P()};
        wt=wt-ct*((1+2*L)*ir);wx=wx+st*((2*L-1)*ir);
        k=(Ft*ct+D*st)*(lam*ir)+(wt*Ht+wx*X)*(lam*ir*ir);
    }
    return {H,X,g,k};
}
P radial(U y,const Axis& x,int d){
    for(int m=0;m<d;m++){
        for(int i=0;i<N-1;i++)y[i]=y[i+1]*x.ih*(i+1);
        y[N-1]=0;
    }
    return tensor(y,U(B(1)));
}
#ifdef BOTH_MEANS
#include "meanext.cpp"
struct Norm {
    D p2=0,p4=0,ps=0,cs=0,cw=0,pw=0,hp=0,st=0,w4=0,sw=0,wc=0,weighted=0;
    void print(int j) const{
        printf("%d",j);
        for(D d:{rad(p2),rad(rad(p4)),ps,cs,cw,pw,rad(hp),rad(st),rad(rad(w4)),sw,rad(wc),weighted}){
            assert(isfinite(d)&&d>=0);
            printf(" %.12Le",d*1.000001L+1e-60L);
        }
        puts("");
    }
};

static Norm out[10];
#endif
struct Field { P x,t,l,g,gx,gt,kx,kt,xt,diff; };
Field field(const Row& row,int i,const Axis& a){
    const auto& s=row.s;
    auto& x=row.x;
    Set bt=bs(s.bt,row.tag(i,0),s.p,a);
    auto m=row.trial(i,a,0,bt),g=row.trial(i,a,1,bt),k=row.trial(i,a,2,bt);
    Field h{m.field(x,a,1),m.field(x,a,0,1),m.field(x,a,2)+m.field(x,a,0,2),
        g.field(x,a),g.field(x,a,1),g.field(x,a,0,1),k.field(x,a,1),k.field(x,a,0,1)};
    if(s.drag){
        P w=radial(row.wall,x,0),u=radial(row.wall,x,1),v=radial(row.wall,x,2);
        P st=elem(a,0),ct=elem(a,1);
        h.x=h.x+u*st;h.t=h.t+w*ct;h.l=h.l+(v-w)*st;
    }
#ifdef BOTH_MEANS
    if(true){
#else
    if(s.drag){
#endif
        h.xt=m.field(x,a,1,1);
        if(s.drag)h.xt=h.xt+radial(row.wall,x,1)*elem(a,1);
        h.diff=m.field(x,a,0,2)-m.field(x,a,2);
        if(s.drag)h.diff=h.diff-(radial(row.wall,x,0)+radial(row.wall,x,2))*elem(a,0);
    }
    if(row.lift){
        Trace f=trace(row,i,a);
        P c=radial(row.h0,x,0),u=radial(row.h0,x,1),v=radial(row.h0,x,2);
        P d=radial(row.h1,x,0),b=radial(row.h1,x,1),e=radial(row.h1,x,2);
        h.x=h.x+u*f.h.v+b*f.hx.v;
        h.t=h.t+c*f.h.d+d*f.hx.d;
        h.l=h.l+v*f.h.v+e*f.hx.v+c*f.h.dd+d*f.hx.dd;
#ifdef BOTH_MEANS
        {
#else
        if(s.drag){
#endif
            h.xt=h.xt+u*f.h.d+b*f.hx.d;
            h.diff=h.diff+c*f.h.dd+d*f.hx.dd-v*f.h.v-e*f.hx.v;
        }
        h.g=h.g+c*f.g.v;h.gx=h.gx+u*f.g.v;h.gt=h.gt+c*f.g.d;
        h.kx=h.kx+u*f.k.v;h.kt=h.kt+c*f.k.d;
    }
    return h;
}
struct Out {
    // r F, Cartesian r^2 f, curl of trial times r, flat velocity,
    // |velocity|^2 r, and integrand of f(H) or j(M).
    P F,a,b,c,u,v,w;
    B val,hp,strain;
};
struct Mode { P x,t,l; };
Out eval(const Row& row,int i,const Axis& t){
    auto& x=row.x;
    P st=elem(t,0),ct=elem(t,1),r=elem(x,2),ir=elem(x,3),ir2=elem(x,4),xx=line(x);
    Field h=field(row,i,t);
    Tile z,dz;row.steady(i,t,z,dz);
    auto val=[&](int a,int b){
        return wide(z.field(x,t,a,b),dz.field(x,t,a,b).up());
    };
    P tx=val(1,0)+(r+ir*(xx*2-constant(1)))*st;
    P tt=val(0,1)+(r-ir*(xx*2+constant(1)))*ct;
    P W=ir2*(val(2,0)+val(0,2)+ir*st*4);
    Set mt=herm(row.s.mt,row.tag(i,1),t);
    auto mode=[&](int k){
        Tile a=row.mode(i,t,k,mt);
        return Mode{a.field(x,t,1),a.field(x,t,0,1),a.field(x,t,2)+a.field(x,t,0,2)};
    };
    Mode p=mode(0),q=mode(1);
#ifdef BOTH_MEANS
    {
        auto& o=out[row.ring];
        D ri=ex(-x.l).up(),vol=8*x.w.up()*t.w.up();
        D v=sqr(p.x.up())+sqr(p.t.up())+sqr(q.x.up())+sqr(q.t.up());
        D c=sqr(p.l.up())+sqr(q.l.up());
        o.p2+=vol*v;o.p4+=vol*v*v*ri*ri;
        o.ps=max(o.ps,rad(v)*ri);o.cs=max(o.cs,rad(c)*ri*ri);
        o.cw=max(o.cw,rad(c)*ri*(1+x.r.up()));o.pw=max(o.pw,rad(v)*(1+x.r.up()));
        D strain=sqr(2*(h.xt-h.t).up())+sqr((h.diff+h.x*2).up());
        o.hp+=vol*v*strain*sqr(ri*ri);o.st+=vol*strain*sqr(ri);
        D g=sqr((val(1,0)+ir*(xx*2-constant(1))*st).up())
             +sqr((val(0,1)-ir*(xx*2+constant(1))*ct).up());
        o.w4+=vol*g*g*ri*ri;o.sw=max(o.sw,rad(g)*ri);
        D omega=(val(2,0)+val(0,2)+ir*st*4).up()*ri;
        o.wc+=vol*sqr(omega);o.weighted=max(o.weighted,omega*(1+x.r.up()));
    }
#endif
    P fx=ir2*(p.l*p.t+q.l*q.t)*(lam*.5);
    P ft=ir2*(p.l*p.x+q.l*q.x)*(-lam*.5);
    bool adj=row.s.adj;
    auto restrict=[&](const P& a){return restrict_to(a,x,t);};
    // phase = (1336003 - i 66265)/hypot(1336003,66265).
    static const B b=66265/B(1336003),iv=inv(root(1+b*b));
    P j0,j1,j2;
    if(!row.s.drag){
        Mode e=mode(2),f=mode(3);
        auto phase=[&](const P& a,const P& b0,const P& c,const P& d){
            if(row.s.imag)return ((b0-a*b)*c-(a+b0*b)*d)*iv;
            return ((a+b0*b)*c+(b0-a*b)*d)*iv;
        };
        j0=ir2*(phase(p.t,q.t,e.x,f.x)-phase(p.x,q.x,e.t,f.t));
        j1=-(ir2*phase(p.l,q.l,e.t,f.t));j2=ir2*phase(p.l,q.l,e.x,f.x);
    }
    B price=adj?-(dot(restrict(fx),restrict(h.x))+dot(restrict(ft),restrict(h.t))):
        dot(restrict(j0),restrict(h.l))+dot(restrict(j1),restrict(h.x))+dot(restrict(j2),restrict(h.t));
    P F,A,D;
    if(adj){
        F=ir2*(h.l+(tt*h.x-tx*h.t)*lam)-j0-h.g;
        A=-(W*h.t*lam)-j1-h.gx-h.kt;
        D=W*h.x*lam-j2-h.gt+h.kx;
    }else{
        P V=ir2*h.l;
        F=V-h.g;
        A=(tt*V+W*h.t)*lam+fx-h.gx-h.kt;
        D=-(tx*V+W*h.x)*lam+ft-h.gt+h.kx;
    }
    P a=r*(st*A+ct*D),b0=r*(st*D-ct*A);
    B hp,strain;
    if(row.s.drag){
        auto square=[](const P& y){B z=y.up();return z*z;};
        B s=square((h.xt-h.t)*2)+square(h.diff+h.x*2),d=ir2.up();
        strain=s*d;
        hp=strain*d*(square(p.x)+square(p.t)+square(q.x)+square(q.t));
    }
    return Out{restrict(F*r),restrict(a),restrict(b0),restrict(h.l*ir),
        restrict(h.x*ir),restrict(h.t*ir),restrict((h.x*h.x+h.t*h.t)*ir),price,hp,strain};
}
struct Tot {
    B F,force,primitive,mean,curl,vel,L4,value,rad,radF;
    void print(int i){
        printf("%d",i);
        for(B v:{F,force,primitive,mean,curl,vel,L4,value,rad,radF}){
            assert(isfinite(v.m)&&isfinite(v.e)&&v.e>=0);
            printf(" %.15Le %.7Le",v.m,v.e);
        }
        printf("\n");
    }
};
void check(const Row& row,Tot& s){
    vector<P> a,b;
    P am,bm,as,bs;
    int n=row.t.size()-1;
    B xw=row.x.w*2;
    for(int i=0;i<n;i++){
        Axis t=row.angle(i);B dt=t.w*2;
        Out z=eval(row,i,t);
        B vol=xw*dt*2;
        s.F=s.F+vol*sq(z.F);
        s.force=s.force+vol*(sq(z.a)+sq(z.b));
        s.curl=s.curl+vol*sq(z.c);
        s.vel=s.vel+vol*(sq(z.u)+sq(z.v));
        s.L4=s.L4+vol*sq(z.w);
        s.value=s.value+vol*z.val;
        if(row.s.drag){
            s.rad=s.rad+vol*z.hp;
            s.radF=s.radF+vol*z.strain;
        }else{
            s.rad=s.rad+vol*(B(z.a.e)*z.a.e+B(z.b.e)*z.b.e);
            s.radF=s.radF+vol*B(z.F.e)*z.F.e;
        }
        am=am+avet(z.a)*dt;
        a.push_back(z.a);
        b.push_back(primitive(z.b,t.w,bs));
        bm=bm+avet(b.back())*dt;
    }
    am=am*inv(pi);bm=bm*inv(pi);
    B v=sq(am)*xw;
    // normalized integral of sqrt(x)|am|, Cauchy in x on this row
    B p=v*row.x.r*xw*(2*pi);
    B price=sqrtpoint(p.up());
    s.mean=s.mean+price;
    for(int i=0;i<n;i++){
        Axis t=row.angle(i);
        P y=primitive(a[i]-am,t.w,as);
        s.primitive=s.primitive+4*xw*t.w*(sq(y)+sq(b[i]-bm));
    }
}
#ifndef ENDPOINTS
int main(){
    fpg_main();
    Input s;
    Tot out[9];
    printf("adj %d count %d\n",s.drag?3:s.imag?2:s.adj,s.n);
    int cells=0;
    for(int u=0;u<s.n;u++){
        Row r(s);
        assert((s.n!=(s.adj?669:542)||r.idx==u)&&r.ring>=0&&r.ring<9);
        check(r,out[r.ring]);cells+=r.t.size()-1;
        if(u%25==0)fprintf(stderr,"%d rows, %d cells, %.2f cpu s\n",u+1,cells,double(clock())/CLOCKS_PER_SEC);
    }
    assert(getchar()==EOF && !ferror(stdin));
    if(s.n==(s.adj?669:542))assert(cells==(s.adj?269576:215004));
    for(int i=0;i<9;i++)out[i].print(i);
    fpg_check();
    fprintf(stderr,"%d cells, %.2f cpu s\n",cells,double(clock())/CLOCKS_PER_SEC);
}
#endif

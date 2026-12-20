#define BASE_NO_MAIN
#define WITH_Q
#include "base.cpp"
#include "far.hpp"
#include "packet.hpp"
using Jet7=array<P,7>;
using Lim=array<double,7>;
static Dict X(const Dict&p,const Dict&d,const P&v,int extra=0){
    Dict a;
    for(auto&[key,u]:p){
        auto [j,k]=key;
        a[key]=a[key]+(d.at(key)*v-(j+extra)*u)*pc(1,2);
        if(k)a[{j,k-1}]=a[{j,k-1}]+k*u;
    }
    return a;
}
struct Jets {
    array<Dict,7> a;
    Jets(Packet&pk,Profiles&p){
        a[0]=p.W[0];a[1]=X(p.W[0],p.W[1],p.v);
        auto y=X(p.W[1],p.W[2],p.v,-1);
        a[3]=X(a[1],y,p.v);
        for(auto&[key,v]:p.W[1]){
            a[2][key]=v*pk.b;
            a[4][key]=p.W[2].at(key)*pk.b*pk.b;
            a[5][key]=y.at(key)*pk.b;
            a[6][key]=p.Q[0].at(key);
        }
    }
    Lim lim(){
        Lim l={};
        for(int i=0;i<7;i++){
            A u;
            for(auto&[key,v]:a[i])u=u+mag(v)*power(14,key.second)/power(400,key.first);
            l[i]=(u*(i==2||i==5?A(710):i==4?A(710*710):i==6?A(1)/400:A(1))).hi();
        }
        return l;
    }
};
static P substitute(const P&p,const P&v){
    assert(v.bound()<=unit);
    array<P,N> rows;
    int n=0;
    for(auto t:p.v){int j=t.j&63;rows[j].put(t.j-j,t.c);n=max(n,j);}
    P x;
    for(int j=n;j>=0;j--)x=sparsify(x*v+rows[j],21);
    x.r=add(x.r,p.r);return x;
}
struct Complex {P x,y;};
static Complex operator*(const Complex&a,const Complex&b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
static Complex operator+(const Complex&a,const Complex&b){return {a.x+b.x,a.y+b.y};}
static Complex operator*(const Complex&a,const P&b){return {a.x*b,a.y*b};}
static P angle(const Cell&c){
    P t;t.put(0,quant(c.t));t.put(1,quant(c.ht));t.r=2;t.finish();return t;
}
struct Weights {
    P tp[12],l[4];
    map<int,Jet7> cache;
    Weights(const Strip&s){
        for(int j=-2;j<=9;j++)tp[j+2]=analytic(s.x,s.hx,stride,-j,2);
        for(int j=0;j<=3;j++)l[j]=powp(s.Xi,j);
    }
    Jet7 harmonic(const Cell&c,Packet&pk){
        P m=angle(c)-P(pi());
        Complex z{c.s.Xi,m};
        Complex h[3];
        for(int j=0;j<=6;j++){
            Complex e;
            if(j==0)e={P(),pc(1)};
            else{
                e={analytic(c.t*j/2,c.ht*j/2,1,11),-analytic(c.t*j/2,c.ht*j/2,1,10)};
                if(j%2==0)e={-e.y,e.x};
            }
            Complex a[3];
            for(int k=max(1,j/2);k>=0;k--){
                for(int i=2;i>0;i--)a[i]=a[i]*z+a[i-1]*pc(i);
                a[0]=a[0]*z;
                if(pk.pot.count({j,k}))a[0].x=a[0].x+pk.pot.at({j,k});
            }
            a[2]=a[2]+a[1]*pc(-j)+a[0]*pc(j*j,4);
            a[1]=a[1]+a[0]*pc(-j,2);
            e=e*tp[j+2];
            for(int i=0;i<3;i++)h[i]=h[i]+e*a[i];
        }
        return {h[0].x,h[1].x,-h[1].y,h[2].x,-h[2].x,-h[2].y,P()};
    }
    Jet7 packet(Jets&j,int mid,const P&V){
        if(!cache.count(mid)){
            Jet7 v;
            for(int i=0;i<7;i++){
                int shift=i==2||i==5?-1:i==4?-2:i==6?1:0;
                for(auto&[key,p]:j.a[i]){
                    int k=key.first+shift+2;
                    assert(k>=0&&k<12);
                    v[i]=v[i]+p*(tp[k]*l[key.second]);
                }
            }
            cache[mid]=move(v);
        }
        Jet7 a;
        for(int i=0;i<7;i++)a[i]=substitute(cache.at(mid)[i],V);
        return a;
    }
};
static Jet7 spline(const Cell&c){
    auto&s=c.s;auto m=s.M,u=2*s.Xi*m,a=m+u,b=u-m,d=3*m-u;
    return {c.p-a*c.S,c.px+b*c.S,c.pt-a*c.C,c.pxx+d*c.S,c.ptt+a*c.S,c.pxt+b*c.C,c.q};
}
struct Blend {
    double A1,B,C,lo,hi,dm=0,de=0;
    int worst=-1;
    Blend(const Strip&s){
        A xa=xnodes[167],xb=xnodes[174],h=xb-xa;
        assert(h.lo()>.1);
        A z=min(min(.5,((s.x+s.hx-xa)/h).hi()),((xb-s.x+s.hx)/h).hi());
        A w=min(z.hi(),((3-sqroot(3))/6).hi());
        A1=(30*z*z*(1-z)*(1-z)/h).hi();
        B=(60*w*(1-w)*(1-2*w)/(h*h)).hi();
        if(w.hi()>.21)B=(10/sqroot(3)/(h*h)).hi();
        C=(60/power(h,3)).hi();
        lo=s.rl.lo();hi=s.rh.hi();assert(lo>=179000&&hi<500000);
    }
    void add(const Cell&c,const Jet7&S,const Lim&d){
        auto [a,x,y,b,g,h,q]=d;
        double r=(1/power(lo,2)).hi();
        double delta=(b+g)*r;
        double Z=mag(c.s.M2*(c.pxx+c.ptt)+4*c.s.M3*c.S)+delta;
        double X=mag(S[1])+x,T=mag(S[2])+y;
        double E=(2*A1*x+B*a)*r;
        double Ex=(2*A1*b+3*B*x+C*a)*r+2*E;
        double Et=(2*A1*h+B*y)*r;
        double sn=mag(c.S),cs=mag(c.C),L=23.5161;
        double u=A1*q+.25*L*delta*x+L*Z*A1*a+L*E*(X+A1*a)+Et;
        double v=.25*L*delta*y+L*E*T+Ex+A1*delta;
        auto den=lower(c);
        double m=max((cs*u+sn*v)/den[0],(sn*u+cs*v+L*E*hi)/den[1]);
        assert(isfinite(m));if(m>dm){dm=m;worst=c.l;}
        auto sq=[](double x){return x*x;};
        de=max(de,sqrt(2*sq(A1*y)+sq(2*A1*x+(A1+B)*a)+sq(A1*a))/(A(6)/10000).lo());
    }
};
int main(int argc,char**argv){
    fpg_main();
    assert(fesetround(FE_UPWARD)==0);
    int start=read1<int>(),stop=read1<int>();assert(start==167&&stop==174);read_header();Packet pk;make_bern();
    map<int,Jets> pack;
    Lim lim={};
    for(int i=48;i<72;i++){
        Profiles p(pk,A(2*i+1)/16,A(1)/16,false);
        auto d=Jets(pk,p).lim();for(int j=0;j<7;j++)lim[j]=max(lim[j],d[j]);
    }
    double m=0,der=0,env=0;
    for(int e=start;e<stop;e++){
        Strip s(e);Blend b(s);Weights w(s);Far f;
        for(int l=0;l<s.n;l++){
            Cell c(s,l);f.addcell(c,c.residual());
            Jet7 H=w.harmonic(c,pk),S=spline(c);Lim d={};
            double vmin=((c.t-c.ht)*sqroot(s.rl)*12/5).lo();
            if(vmin<6){
                int mid=int((c.t*ex(s.x/2)*96/5).hi()+.5);
                auto V=4*(angle(c)*w.tp[1]*pk.b-pc(mid,8));
                if(V.bound()>unit){fprintf(stderr,"V %.8g e%d l%d mid%d\n",mag(V),e,l,mid);abort();}
                if(!pack.count(mid)){
                    Profiles p(pk,A(mid)/8,A(1)/4,false);
                    pack.emplace(mid,Jets(pk,p));
                }
                auto a=w.packet(pack.at(mid),mid,V);
                for(int j=0;j<7;j++)d[j]=mag(H[j]-S[j]+a[j]);
            }else for(int j=0;j<7;j++)d[j]=mag(H[j]-S[j])+(vmin<9?lim[j]:0)+1.01e-21;
            b.add(c,S,d);
        }
        m=max(m,max(f.m,1.103e-9)+b.dm);der=max(der,max(f.dm,6.22e-10)+40*b.dm);env=max(env,b.de);
        printf("e%d n%d worst%d extra %.12g env %.9g total %.12g derivative %.12g cpu %.3f\n",e,s.n,b.worst,b.dm,b.de,m,der,now());fflush(stdout);
        if(argc>1)return 0;
    }
    assert(read1<int>()==174123&&getchar()==EOF);
    fpg_check();assert(m<7.63e-9&&der<7.104e-8&&env<6e-6);puts("BLEND PASS");
    rusage ru;getrusage(RUSAGE_SELF,&ru);printf("centres %zu peak %ld KiB\n",pack.size(),ru.ru_maxrss);
}

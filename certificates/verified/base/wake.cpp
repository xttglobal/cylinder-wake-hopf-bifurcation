#define BASE_NO_MAIN
#include "base.cpp"
#include "far.hpp"
#include "packet.hpp"
static A T,LR;
struct S {
    Dict d;
    double rem=0;
    S(){}
    explicit S(const P&p,double r=0):rem(r){d[{0,0}]=p;}
    explicit S(const Dict&u){
        for(auto&[key,p]:u)d[key]=p*P(power(T,key.first)*power(LR,key.second));
    }
    double norm()const{double z=rem;for(auto&[k,p]:d)z+=mag(p);return z;}
    void inc(Key key,const P&p){d[key]=d[key]+p;}
    S operator+(const S&b)const{S a=*this;for(auto&[k,p]:b.d)a.inc(k,p);a.rem+=b.rem;return a;}
    S operator-()const{S a=*this;for(auto&[k,p]:a.d)p=-p;return a;}
    S operator-(const S&b)const{return *this+(-b);}
    S operator*(const P&p)const{
        S a;for(auto&[k,v]:d)a.d[k]=v*p;a.rem=rem*mag(p);return a;
    }
    S operator*(const S&b)const{
        S a;a.rem=rem*b.norm()+b.rem*norm();
        for(auto&[k,v]:d)for(auto&[l,w]:b.d){
            int i=k.first+l.first,h=k.second+l.second;
            assert(h<=i);
            if(i>7)a.rem+=mag(v)*mag(w);else a.inc({i,h},v*w);
        }
        return a;
    }
    S shift(int n)const{
        S a;A z=n>=0?power(T,n):1/power(T,-n);P f(z);
        for(auto&[k,v]:d){assert(k.first+n>=0);a.d[{k.first+n,k.second}]=v*f;}
        a.rem=rem*z.hi();return a;
    }
    S x(const S&dv,const P&v,int extra=0)const{
        assert(rem==0&&dv.rem==0&&d.size()==dv.d.size());
        S a;
        for(auto&[key,u]:d){
            auto [j,k]=key;
            a.inc(key,(dv.d.at(key)*v-(j+extra)*u)*pc(1,2));
            if(k)a.inc({j,k-1},k*u*P(1/LR));
        }
        return a;
    }
    double parts(int n,bool deriv=false)const{
        double z=rem;
        for(auto&[key,p]:d){
            auto [j,k]=key;
            if(n==1&&j==1)assert(k==0);
            if(j<n||(j==n&&k)){assert(mag(p)<1e-6);continue;}
            assert(k<=j);
            z+=deriv?mag(restrictp(p,true)):mag(p);
        }
        return z/power(T,n).lo();
    }
};
struct Angular {
    S hx,ht,hxx,hxt,s,cm;
    Angular(Packet&pk,const P&v){
        P h[10],V=v*pk.bi;h[0]=pc(1);
        for(int i=1;i<=9;i++)h[i]=h[i-1]*V*pc(1,i);
        A tm=mag(V)*T;
        Dict co,si;
        for(int i=1;i<=9;i++)(i%2?si:co)[{i-i%2,0}]=(i/2%2?-1:1)*h[i];
        cm=S(co);s=S(si);cm.rem=(power(tm,10)/3628800).hi();s.rem=cm.rem/T.lo();
        for(int der=1;der<=2;der++){
            Dict dx,dt;A rem;
            for(int j=1;j<=6;j++){
                int d=j/2;
                array<array<P,2>,5>a;
                for(int m=0;m<=d;m++){
                    auto&u=pk.pot.at({j,m});
                    for(int k=0;k<=m;k++){
                        int phase=(4+(j%2==0)-(m-k))%4;
                        auto &w=a[k][phase%2];
                        w=w+P(power(T,j)*power(pi(),m-k)*comb(m,k)*(phase>=2?-1:1))*u;
                    }
                    A z=LR+pi()+1,l=A(j)/2;
                    A M=der==1?l+m/z:l*l+2*m*l/z+(m*(m-1))/(z*z);
                    rem=rem+mag(u)*power(T,j)*ex(l)*M*power(z,m)*power(tm,10)/(1-tm);
                }
                if(der==2)for(int k=0;k<=d;k++)for(int i=0;i<2;i++)
                    a[k][i]=(k+1)*a[k+1][i]-pc(j,2)*a[k][i];
                for(int i=0;i<=9;i++)for(int k=0;k<=d;k++){
                    P x=(k+1)*a[k+1][0]-pc(j,2)*a[k][0],y=(k+1)*a[k+1][1]-pc(j,2)*a[k][1];
                    Key key{j+i,k};
                    dx[key]=dx[key]+x*h[i]*P(power(T,i)*power(LR,k));dt[key]=dt[key]-y*h[i]*P(power(T,i)*power(LR,k));
                    a[k]={-y,x};
                }
            }
            S &x=der==1?hx:hxx,&t=der==1?ht:hxt;
            x.d=move(dx);t.d=move(dt);x.rem=t.rem=rem.hi();
        }
    }
};
struct Check {
    double res=0,dr=0,env[4]={};
    double du=0,dp=0;
    void run(Packet&pk,Profiles&p,int R,bool envelope){
        T=1/sqroot(R);LR=loga(R);
        S d(p.W[1]),g(p.W[2]),h(p.W[3]);
        auto &v=p.v,&B=pk.b;
        auto x=S(p.W[0]).x(d,v),y=d.x(g,v,-1),z=g.x(h,v,-2),a=x.x(y,v),b=y.x(z,v,-1);
        S Z=g*(B*B)+a.shift(2),Zy=h*(B*B)+b.shift(2),Zx=Z.x(Zy,v,2);
        Angular o(pk,p.v);
        auto &s=o.s,&cm=o.cm,&hx=o.hx,&ht=o.ht,&hxx=o.hxx,&hxt=o.hxt;
        S q(p.Q[0]),dq(p.Q[1]),dj(p.J[1]);
        S u=(q.x(dq,v,1)-Z*(s+(hx+x).shift(1))*lam-Zy*B).shift(1);
        S w=dj*B+(Zx-a*lam).shift(2)-Z*(cm+(d*B).shift(1)+(ht-S(pk.pot.at({0,1}))).shift(2))*lam;
        A G=1+A(204)/100*power(mag(v),2),r=1+1/A(R);
        double den=(vmin*(A(R)/6400)*ec(0)*52205/10000/(r*r*G)).lo();
        res=max(res,(u.parts(3)+w.parts(3))/den);
        dr=max(dr,40*(u.parts(3,true)+w.parts(3,true))/den);
        if(!envelope)return;
        A vu,pu;
        for(auto&[key,t]:p.W[0]){
            auto [j,k]=key;if(j<2)continue;
            A g=power(T,j)*power(LR,k),m=mag(t),dv=mag(p.W[1].at(key));
            pu=pu+g*m;
            vu=vu+g*(T*T*((A(j)/2+k)*m+mag(v)*dv/2)+T*12/5*dv);
        }
        for(auto&[key,t]:pk.pot){
            auto [j,k]=key;if(j<2)continue;
            A m=power(T,j)*power(LR+pi(),k)*mag(t);
            pu=pu+m;vu=vu+m*T*T*(j+2*k);
        }
        du=max(du,vu.hi());dp=max(dp,pu.hi());
        S c=S(pc(1))+cm;
        S pt=d*B+ht.shift(1),px=x+hx;
        S f=y*B+hxt.shift(1)-pt,D=a+hxx-px,E=g*(B*B)+(px-hxx).shift(2);
        S C=c*c-s.shift(1)*s.shift(1);
        S U[]={c*pt+(s*px).shift(2),s*pt-c*px,C*f+s*c*(D.shift(2)-E),
             (s*c*f*pc(2)).shift(2)+(s*s*D).shift(4)+c*c*E,s*c*f*pc(2)-c*c*D-s*s*E};
        A gap=vmaxp/48*power(A(mag(v))*5/12,4)*T*T;
        assert(gap.hi()<.002);
        P ga=p.G*halfpow(-1)*P(sqroot(pi())),il=2*pk.il;
        double um=mag(il)*(T*T).hi(); assert(um<1e-5);
        S ZZ(ga,mag(ga)*gap.hi()*1.0031);
        S K0=ZZ*S(pc(1),um*.1261),M=ZZ*S(pc(1),um*.3761),delta=ZZ*S(il*pc(1,2),um*mag(il)*.1881);
        S t2=cm.shift(-2);
        S e[]={K0+c*M,s*M,s*s*K0*(lam*pc(1,2))-C*M,-(s*((M+c*K0)*(lam*pc(1,2))+(c*M*pc(2)).shift(2))),
            -(s*((t2*K0-delta)*(lam*pc(1,2))+c*M*pc(2)))};
        double raw[5];P weight=F*P(1/(4*pi()));
        for(int i=0;i<5;i++){
            S diff=U[i]-e[i]*weight;
            raw[i]=(i==4?diff.shift(1):diff).parts(1);
        }
        A val[]={raw[0]*sqroot(G),raw[1],sqroot((power(raw[2],2)+power(raw[4],2))*G),raw[3]*G};
        for(int i=0;i<4;i++)env[i]=max(env[i],(val[i]*power(sqroot(r),i==3?2:i+1)/ec(i)).hi());
    }
};
#include "beyond.hpp"
int main(int argc,char**argv){
    fpg_main();
    assert(fesetround(FE_UPWARD)==0);int a=read1<int>(),b=read1<int>();assert(a==167&&b==174);
    read_header();Packet pk;assert(getchar()==EOF);
    beyond(pk);
    int n=argc>1?atoi(argv[1]):72; Check p,q;
    for(int i=0;i<n;i++){
        Profiles profiles(pk,A(2*i+1)/16,A(1)/16,true);
        p.run(pk,profiles,179000,true);q.run(pk,profiles,5000000,false);
        if(n<10||i==n-1)printf("charts %d R179000 %.12g %.12g env %.9g %.9g %.9g %.9g R5000000 %.12g %.12g cpu %.3f\n",i+1,p.res,p.dr,p.env[0],p.env[1],p.env[2],p.env[3],q.res,q.dr,now());
    }
    if(n==72){
        assert(p.res<1.102e-9&&p.dr<6.21e-10&&q.res<7e-14&&q.dr<1.43e-14);
        for(double x:p.env)assert(x<.975);
        A price=A(24)*(A(8)/1000*100/146+(A(p.du)+1/power(10,20))*100);
        A stream=A(24)*(A(4)*100/146+(A(p.dp)+1/power(10,20))*100);
        A w=A(xnodes[174])-xnodes[167];
        A total=price+A(1565)/1000000+15*(stream+A(276)/1000)/(8*w*179000);
        printf("higher velocity %.9g stream %.9g prices %.12g %.12g total %.12g\n",p.du,p.dp,price.hi(),stream.hi(),total.hi());
        assert(total.hi()<.32);
        fpg_check();
        puts("INFINITE CHARTS PASS");
    }
}

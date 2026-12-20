// Remainders zero on the positive axis at the boundary point of the disc.
extern double price[120];
struct ComplexBox{
    I x,y;
    ComplexBox(I a,I b):x(a),y(b){}
    ComplexBox(double a=0):x({a,a}),y({0,0}){}
    double norm()const{return hypot(max(abs(x.lo),abs(x.hi)),max(abs(y.lo),abs(y.hi)))*up;}
    double low()const{return hypot(max({0.,x.lo,-x.hi}),max({0.,y.lo,-y.hi}))*dn;}
};
using CB=ComplexBox;
CB operator+(CB a,CB b){return {a.x+b.x,a.y+b.y};}
CB operator-(CB a,CB b){return {a.x-b.x,a.y-b.y};}
CB operator*(CB a,CB b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
CB inv(CB a){
    double l=a.low(),h=a.norm();assert(l>0);
    I s=wl(1/sqr(h),1/sqr(l));return {s*a.x,s*mk(-a.y.hi,-a.y.lo)};
}
struct Taper{
    int j,k,e,p;
    double B=0,C=0,H=0,scale=0;
    // z=conj(y)/1600, delta=conj(x)/1600.  y in the source disc.
    Taper(const Sector& t,int J,int K,int E):j(J),k(K),e(E),p(120-j*k-e){
        assert(p>=55&&j>0&&k==2);
        double a=t.a*j-1e-14,b=t.b*j+1e-14;assert(b<3.14);
        I r=wl(pow(t.p/1600,j)*dn,pow(t.q/1600,j)*up);
        CB u{icos(mk(a,b))*r,isin(mk(-b,-a))*r},iv=inv(1-u);
        CB g=e?inv(CB(e))*(p-2*j*u*iv):0;
        scale=sqr(1/(1-u).low())*up;
        H=g.norm();assert(scale<1e6&&H<1e6);
        CB L=iv*iv;
        CB v[3]={L,(-2)*u*L,u*u*L};
        for(int m=0;m<120;m++){
            CB c=e?m+1:1;
            for(int i=0;i<3;i++){
                int h=m-p-i*j;
                if(h<0)continue;
                // Coefficient [Z^h] of (1 + g(1-Z^e))/(1-Z)^2.
                CB z=e?h+1+min(h+1,e)*g:1;
                c=c-v[i]*z;
            }
            double a=c.norm()*pow(1600/t.p,m);
            C+=a;B+=a*price[m];
        }
        B*=.0068/t.p*(e?1/t.p:1);
    }
    double value(const Sector& t,const Sector& s,double D)const{
        double x=pow(s.q/1600,j),y=pow(s.p/1600,j);
        double theta=min(PI,max(abs(s.a),abs(s.b))*j);
        double l=sqr(1-y+1e-12)+4*x*sqr(sin(.5*theta));
        double a=pow(s.q/t.p,p)*scale*l;
        if(e)return .0068*min(a*(1+H*min(2.,e*D/t.p)),1+C*sqr(D/t.p))/sqr(D);
        return .0068*min(a,1+C*D/t.p)/D;
    }
};

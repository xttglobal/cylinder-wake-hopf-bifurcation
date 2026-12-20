// Local power enclosures and validation of arbitrary Legendre surrogates.
#include "fe.hh"
using LD=long double;
static_assert(std::numeric_limits<LD>::digits==64 && sizeof(LD)==16);
constexpr int n=14,p=13,d=11;
struct Basis { I w[p][p]; }; // spline function, power
struct Poly2 {
    I c[n][n]{};
    double e=0;
    int x=1,t=1;
    double norm()const{
        double a=0;
        for(int i=0;i<x;i++) for(int j=0;j<t;j++)a+=c[i][j].mag();
        return a;
    }
    Poly2 operator+(const Poly2& b)const{
        Poly2 r=*this;
        r.x=max(x,b.x);r.t=max(t,b.t);
        for(int i=0;i<b.x;i++)for(int j=0;j<b.t;j++)r.c[i][j]+=b.c[i][j];
        r.e+=b.e;return r;
    }
    Poly2 operator*(I a)const{
        Poly2 r=*this;
        for(int i=0;i<x;i++)for(int j=0;j<t;j++)r.c[i][j]=c[i][j]*a;
        r.e*=a.mag();return r;
    }
    Poly2 operator-(const Poly2& b)const{return *this+b*I(-1.);}
    Poly2 operator*(const Poly2& b)const{
        Poly2 r;
        r.x=min(n,x+b.x-1);r.t=min(n,t+b.t-1);
        r.e=e*(b.norm()+b.e)+b.e*norm();
        for(int i=0;i<x;i++)for(int j=0;j<t;j++)if(c[i][j].mag()!=0){
            for(int k=0;k<b.x;k++)for(int l=0;l<b.t;l++){
                I q=c[i][j]*b.c[k][l];
                if(i+k>=n||j+l>=n) r.e+=q.mag();
                else r.c[i+k][j+l]+=q;
            }
        }
        return r;
    }
};
struct Series{
    I c[n]; I e;
    Poly2 poly(bool angular)const{
        Poly2 a;
        for(int j=0;j<n;j++)a.c[angular?0:j][angular?j:0]=c[j];
        (angular?a.t:a.x)=n;a.e=e.h;return a;
    }
};
struct Field{
    double c[n][n],e;
    void set(const Poly2& a){
        e=a.e;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            Ball u=enclose(a.c[i][j]);c[i][j]=u.m;e+=u.r;
        }
    }
};
struct Spl {
    I c[p][p]{};
    Spl(const Basis& X,const Basis* T,const long* map,const LD* a){
        const LD anchor=a[(p*p-1)/2];
        auto diff=[](LD u,LD v){return I(double(v-u),double(u-v));};
        for(int i=0;i<p;i++){
            const LD* b=a+i*p;
            auto& B=T[map[i]];
            I z[p]{};
            for(int j=0;j<p;j++){
                I h=diff(b[j],b[p/2]);
                for(int k=0;k<p;k++)z[k]+=h*B.w[j][k];
            }
            z[0]+=diff(b[p/2],anchor);
            for(int k=0;k<p;k++)for(int l=0;l<p;l++)c[k][l]+=X.w[i][k]*z[l];
        }
    }
    Poly2 der(int dx,int dt,I hx,I ht,I par)const{
        Poly2 r;
        r.x=p-dx;r.t=p-dt;
        for(int i=dx;i<p;i++)for(int j=dt;j<p;j++){
            I a=par;
            for(int k=0;k<dx;k++)a=a*(i-k)*hx;
            for(int k=0;k<dt;k++)a=a*(j-k)*ht;
            r.c[i-dx][j-dt]=c[i][j]*a;
        }
        return r;
    }
};
extern "C" int power(int m,int mode,const Basis* X,const Basis* T,const long* map,
 const LD* u,const I* hx,const I* ht,const Series* expx,const Series* trig,
 const I* param,Field* o){
    Round control;
    Poly2 E=expx[0].poly(false),M=expx[1].poly(false),M2=expx[2].poly(false);
    Poly2 t=expx[3].poly(false)*M*I(2);
    for(int h=0;h<m;h++,trig+=4,map+=p){
        Poly2 S=trig[0].poly(true),C=trig[1].poly(true);
        for(int k=0;k<1+mode;k++,u+=p*p){
            Spl b(*X,T,map,u);
            auto der=[&](int a,int c){return b.der(a,c,*hx,ht[h],k?*param:I(1));};
            auto px=der(1,0),pt=der(0,1),xx=der(2,0),tt=der(0,2),L=xx+tt;
            auto q2=tt-xx+px*I(2);
            if(!k){
                px=px+(E-M+t)*S;pt=pt+(E-M-t)*C;L=L+M*S*I(4);
            }
            if(mode){
                if(!k){(o++)->set(M);(o++)->set(E);}
                for(auto a:{px*M2,pt*M2,L*M2,px*M,pt*M})(o++)->set(a);
            }else{
                auto q1=der(1,1)-der(0,1)+t*C*I(2);
                q2=q2+(t-M)*S*I(4);
                auto sn=trig[2].poly(true),cs=trig[3].poly(true);
                for(auto a:{px*M2,pt*M2,L*M2,q1*M2,q2*M2,M,E,M*S,M*C,
                            E*E,px*px+pt*pt,L,q1*cs-q2*sn*I(.5),q1*sn+q2*cs*I(.5)})
                    (o++)->set(a);
            }
        }
    }
    return m;
}
extern "C" int uniform(int nx,int nt,const Series* expx,const Series* trig,Field* o){
    Round control;
    for(int i=0;i<nx;i++,expx+=4)for(int j=0;j<nt;j++,o+=12){
        auto M=expx[1].poly(false),E=expx[0].poly(false);
        auto S=trig[4*j].poly(true),C=trig[4*j+1].poly(true);
        o[0].set(M);o[1].set(E);o[2].set(M*S);o[3].set(M*C);o[5].set(S);o[6].set(C);
    }
    return nx*nt;
}
// In local coordinates u+hZ, use powers for the spline, Legendre for the trial.
// All maps have rows indexed by input and columns by output.
struct Map {Row<n> P[n],V[d];};
template<int l> void transform(const Row<n>* X,const Row<n>* T,const double* a,Row<n>* o){
    Row<n> b[l];
    for(int i=0;i<l;i++){
        Dot<n> s{};
        for(int j=0;j<l;j++)s.add(a[l*i+j],0.,T[j]);
        s.save(b[i]);
    }
    for(int i=0;i<n;i++){
        Dot<n> s{};
        for(int j=0;j<l;j++)s.add(X[j].m[i],X[j].r[i],b[j]);
        s.save(o[i]);
    }
}
extern "C" int verify(int m,int f,const Map* X,const Map* T,const Field* b,
 const double* a,double* errors){
    Round control;
    for(int h=0;h<m;h++)for(int k=0;k<f;k++,b++,a+=d*d,errors++){
        Row<n> r[n],s[n];
        transform<n>(X->P,T[h].P,b->c[0],r);
        transform<d>(X->V,T[h].V,a,s);
        double u=b->e;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            u+=r[i].r[j]+s[i].r[j]+max(r[i].m[j]-s[i].m[j],s[i].m[j]-r[i].m[j]);
        *errors=u;
    }
    return m;
}

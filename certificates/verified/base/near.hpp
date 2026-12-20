// All SSE2 arithmetic in this file uses rounding toward +infinity.
// An interval is represented by the upper endpoints of -x and x.
#pragma once
struct Pos {
    double l,h;
    Pos(const A&a):l(a.lo()),h(a.hi()){assert(l>=0);}
};
struct D {
    double m=0,p=0;
    static D fix(I x){
        U u=magi(x);
        double a=double(W(u>>96))*0x1p-8,b=double(W(u>>48)&0xffffffffffffULL)*0x1p-56;
        double c=double(W(u)&0xffffffffffffULL)*0x1p-104;
        double h=(a+b)+c,l=(-a-b)-c;
        return x<0?D{h,l}:D{l,h};
    }
    D operator*(const Pos&z)const{return {m*(m>=0?z.h:z.l),p*(p>=0?z.h:z.l)};}
    D operator/(int n)const{return {m/n,p/n};}
    D operator-()const{return {p,m};}
    D&operator+=(const D&b){m+=b.m;p+=b.p;return *this;}
    D operator+(const D&b)const{return {m+b.m,p+b.p};}
    D operator-(const D&b)const{return {m+b.p,p+b.m};}
    double norm2()const{double t=max(m,p);return t*t;}
};
constexpr int L=24;
using Block=array<array<D,L+1>,L>;
static vector<Pos> leg[L];
static void make_leg(){
    A x[L];x[0]=1;
    for(int j=0;j<L;j++){
        for(int i=j;i>=0;i-=2)leg[j].emplace_back(x[i]);
        A y[L];
        for(int i=j;i>=0;i-=2){
            if(i+1<L)y[i+1]=y[i+1]+x[i]*(i+1)/(2*i+1);
            if(i)y[i-1]=y[i-1]+x[i]*i/(2*i+1);
        }
        for(int i=0;i<L;i++)x[i]=y[i];
    }
}
struct Measures{
    double mean=0,gsq=0,wsq=0;
    void report(int d,bool full)const{
        double m=d?40:1;
        double rho=m*sqrt(mean*mean+gsq),rw=m*sqrt(wsq);
        assert(isfinite(rho)&&isfinite(rw));
        if(full){
            auto cap=[](int n){return (A(n)/power(A(10),12)).lo();};
            assert(rho<cap(d?387:616)&&rw<cap(d?5170:4260));
        }
        printf("%s mean %.10g primitive %.10g rho %.12g weighted %.12g\n",d?"derivative":"value",m*mean,m*sqrt(gsq),rho,rw);
    }
};
Measures total[2];
struct Near{
    vector<Pos> ht,dt;
    vector<array<P,2>> f;
    void append(const Cell&c,array<P,2>&&g){
        ht.emplace_back(c.ht);dt.emplace_back(2*c.ht/pi());f.push_back(move(g));
    }
    void run(const Strip&s){
        assert(int(f.size())==s.n);
        const double hx=s.hx.hi(),x=xnodes[s.e+1],r=s.rh.hi();
        vector<Block> a(s.n);
        double mean[2]={},g[2]={},w[2]={};
        for(int comp=0;comp<2;comp++){
            double err=0,norm[2]={},gn[2]={};
            // Keep a sparse list by parameter degree. Charge the others uniformly.
            vector<array<vector<Term>,12>> active(s.n);
            for(int l=0;l<s.n;l++){
                const P &u=f[l][comp];
                I rem=u.r;
                for(auto t:u.v){
                    int k=t.j/plane,i=(t.j>>6)&63,j=t.j&63;assert(k<12);
                    if(i>=L||j>=L||magi(t.c)<(I(1)<<26))rem=add(rem,magi(t.c));
                    else active[l][k].push_back(t);
                }
                double v=ub(rem);err+=v*v*ht[l].h;
            }
            err=sqrt(4*hx*err);
            for(int k=0;k<12;k++){
                array<D,L> avg{},running{},offset{};
                double sq=0,gr=0,mm=0;
                for(int l=0;l<s.n;l++){
                    auto &u=a[l];u={};
                    if(active[l][k].empty())continue;
                    Block temp{};
                    int mx=0,my=0;
                    for(auto t:active[l][k]){
                        int i=(t.j>>6)&63,j=t.j&63;
                        mx=max(mx,i);my=max(my,j);
                        D v=D::fix(t.c);
                        for(int q=j;q>=0;q-=2)temp[i][q]+=v*leg[j][(j-q)/2];
                    }
                    for(int i=0;i<=mx;i++)for(int j=0;j<=my;j++){
                        D v=temp[i][j];if(v.m==0&&v.p==0)continue;
                        for(int p=i;p>=0;p-=2)u[p][j]+=v*leg[i][(i-p)/2];
                    }
                    for(int i=0;i<=mx;i++){
                        if(!comp)avg[i]+=u[i][0]*dt[l];
                        double z=0;
                        for(int j=0;j<=my;j++)z+=u[i][j].norm2()/(2*j+1);
                        sq+=z*ht[l].h/(2*i+1);
                    }
                }
                for(int i=0;i<L;i++)mm+=avg[i].norm2()/(2*i+1);
                for(int l=0;l<s.n;l++)for(int i=0;i<L;i++){
                    auto &row=a[l][i];row[0]=row[0]-avg[i];
                    D c=row[0]*ht[l];
                    D left=running[i];running[i]+=c+c;
                    array<D,L+1> v{};v[0]=left+c;v[1]=c;
                    for(int j=1;j<L;j++){
                        D b=(row[j]/(2*j+1))*ht[l];
                        v[j+1]+=b;v[j-1]+=-b;
                    }
                    if(comp)offset[i]+=v[0]*dt[l];
                    row=v;
                }
                for(int l=0;l<s.n;l++)for(int i=0;i<L;i++){
                    auto &row=a[l][i];
                    double z=(row[0]-offset[i]).norm2();
                    for(int j=1;j<=L;j++)z+=row[j].norm2()/(2*j+1);
                    gr+=z*ht[l].h/(2*i+1);
                }
                for(int d=0;d<2;d++){
                    double beta=(d?k:1)*0x1p0/(1<<k);
                    if(!comp)mean[d]+=beta*sqrt(2*hx*mm);
                    norm[d]+=beta*sqrt(4*hx*sq);gn[d]+=beta*sqrt(4*hx*gr);
                }
            }
            for(int d=0;d<2;d++){
                if(!comp)mean[d]+=err/sqroot(pi()).lo();
                double v=norm[d]+err,h=gn[d]+err;
                w[d]+=v*v;g[d]+=h*h;
            }
        }
        for(int d=0;d<2;d++){
            double m=r*sqrt(4*pi().hi()*hx*x)*mean[d],u=2*r*(1+x);
            total[d].mean+=m;total[d].gsq+=2*r*r*g[d];total[d].wsq+=2*u*u*w[d];
        }
    }
};

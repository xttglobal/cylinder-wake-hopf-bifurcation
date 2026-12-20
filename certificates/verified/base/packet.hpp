#pragma once
#include <map>
#include <flint/arb_mat.h>
#include <flint/arb_hypgeom.h>
using Key=pair<int,int>;
using Jet=array<P,4>;
static A hdisc(){return A(2)*A(250000000)/power(10,10)+2/power(10,11);}
static A dyadic(){
    A z;W v=read1<W>();int e=read1<int>(),s=read1<int>();
    assert(e<=0&&e>=-1000&&(s==0||s==1));
    arb_set_ui(z.a,v);arb_mul_2exp_si(z.a,z.a,e);return s?-z:z;
}
static P pc(int a,int b=1){return b==1?P::whole(a):P(A(a)/b);}
static P powp(P a,int n){P b=pc(1);for(int i=0;i<n;i++)b=b*a;return b;}
static P sparsify(const P&x,int minbit=25,int cap=32){
    P a;a.r=x.r;
    for(auto t:x.v){
        if(magi(t.c)<(I(1)<<minbit)||(t.j&63)>=cap||((t.j>>6)&63)>=cap)a.r=add(a.r,magi(t.c));
        else a.put(t.j,t.c);
    }
    return a;
}
static P halfpow(int n){
    A c=23.465,d=hdisc()/c,a=n==1?sqroot(c):n==-1?1/sqroot(c):1/c;
    assert(n==1||n==-1||n==-2);
    P t;
    for(int k=0;k<15;k++){
        t.put(k*plane,quant(a));a=a*d*(n-2*k)/(2*k+2);
    }
    t.r=add(17,scale(magi(quant(a)),2));t.finish();return t;
}
static P integv(const P&a,int dim){
    P r;r.r=a.r;
    for(auto t:a.v){
        int n=dim==1?(t.j&63)+1:t.j/plane+1;
        if(n>=(dim==1?N:K))r.r=add(r.r,magi(t.c)/n+1);
        else{r.put(t.j+dim,t.c/n);r.r=add(r.r,1);}
    }
    r.finish();return r;
}
static P e0(const P&x){
    P u;I c=0;
    for(auto t:x.v)if(t.j==0)c=t.c;else u.put(t.j,t.c);
    u.r=x.r;u=sparsify(u,17);
    A v=exact(u.bound()),b=ex(exact(c));
    assert(v.hi()<11);
    P p(b),w=p;
    for(int j=1;j<=110;j++){
        b=b*v/j;
        if(j>2*v.hi()&&b.hi()<1.e-25){
            w.r=add(w.r,magi(quant(2*b))+1);
            return sparsify(w,16);
        }
        p=sparsify(p*u*pc(1,j),15);
        w=w+p;
    }
    abort();
}
static Jet gauss(const P&v,const P&c){
    auto g=e0(-c*v*v),d=-2*c*v,h=g*d,k=h*d-2*c*g;
    return {g,h,k,k*d-4*c*h};
}
static Jet erfcjet(const A&mid,const A&step,const Jet&g,const P&z,int a){
    P mult=P(-2/sqroot(pi()))*z;
    P dv=mult*g[0],du=dv*P(mid*hdisc()/2)*halfpow(-2);
    P t;t.r=du.r;for(auto w:du.v)if((w.j&63)==0)t.put(w.j,w.c);
    A y=mid*sqroot(A(a)*23.465)*5/24,s;
    arb_hypgeom_erfc(s.a,y.a,prec);
    return {P(s)+integv(dv,1)*P(step)+integv(t,plane),dv,mult*g[1],mult*g[2]};
}
static Jet times(const Jet&a,const Jet&b,int n=4){
    static const int C[4][4]={{1},{1,1},{1,2,1},{1,3,3,1}};
    Jet z;
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)z[i]=z[i]+C[i][j]*(a[j]*b[i-j]);
    return z;
}
static int comb(int m,int k){return k==0||m==k?1:m;}
struct Packet {
    static constexpr int deg=95,blocks=24;
    arb_mat_t coeff;
    map<Key,P> pot,end;
    map<Key,int> windex,jindex;
    map<Key,array<P,2>> correction;
    P slope,il,rl,b,bi;
    vector<A> data;
    Packet(){
        A hb=dyadic();assert(hb.lo()>.025&&hb.hi()<.025001);
        for(int i=0;i<7*2295;i++)data.push_back(dyadic());
        auto get=[&](int k,int i){return data[2295*k+i]*power(hdisc()/hb,k);};
        auto par=[&](int i){
            P p;
            for(int k=0;k<=6;k++){p.put(k*plane,quant(get(k,i)));p.r++;}
            p.finish();return p;
        };
        slope=par(0);assert(slope.bound()<unit);
        il=halfpow(-2);rl=halfpow(1);b=pc(12,5);bi=pc(5,12);
        pot[{0,1}]=F*il*P(1/(2*pi()));
        pot[{1,0}]=-F*F*il*halfpow(-1)*P(1/(4*sqroot(2*pi())));
        int col=1,block=0;
        for(int j=2;j<=6;j++)for(int k=0;k<=j/2;k++){
            auto&v=pot[{j,k}];v=par(col++);assert(ub(v.bound())<1e6);
            if(j!=2||k!=1)windex[{j,k}]=block++;
        }
        for(int j=3;j<=6;j++)for(int k=0;k<=j/2;k++)if(j!=3||k!=1)jindex[{j,k}]=block++;
        assert(col==15&&block==blocks);
        arb_mat_init(coeff,blocks*7,deg);
        for(int i=0;i<blocks;i++)for(int k=0;k<7;k++)for(int j=0;j<deg;j++)
            arb_set(arb_mat_entry(coeff,i*7+k,j),get(k,col+i*deg+j).a);
        for(auto&[jk,u]:pot){
            auto [j,m]=jk;
            for(int k=0;k<=m;k++)if((m-k)%2==1-j%2)
                end[{j,k}]=end[{j,k}]+u*P(power(pi(),m-k)*comb(m,k)*(((m-k)/2)%2?-1:1));
        }
        for(int j=2;j<=8;j++)for(int k=0;k<=(j<=6?j:j-2)/2;k++){
            if(j==2&&k==1)continue;
            int i=j-2;
            P c0=-end[{j,k}],c2=(i*i*end[{i,k}]*pc(1,4)-i*(k+1)*end[{i,k+1}]
                +(k+1)*(k+2)*end[{i,k+2}])*bi*bi;
            if(j<=6){
                int l=windex.at({j,k});
                P t,u;
                for(int h=0;h<7;h++){
                    A val,dd;
                    for(int n=0;n<deg;n++){
                        A x;arb_set(x.a,arb_mat_entry(coeff,l*7+h,n));
                        if(n%2)x=-x;
                        val=val+x;dd=dd+x*(n*n)*(n*n-1)*4/243;
                    }
                    t.put(h*plane,quant(val));u.put(h*plane,quant(dd));t.r++;u.r++;
                }
                t.finish();u.finish();c0=c0-t;c2=c2-u;
            }
            correction[{j,k}]={c0,c2};
        }
    }
    ~Packet(){arb_mat_clear(coeff);}
    vector<Jet> convert(A mid,A h,bool full){
        arb_mat_t T,H;
        arb_mat_init(T,deg,deg);arb_mat_init(H,blocks*7,deg);
        auto at=[&](int i,int j){return arb_mat_entry(T,i,j);};
        A z=mid*2/9-1,d=h*2/9;
        arb_one(at(0,0));arb_set(at(1,0),z.a);arb_set(at(1,1),d.a);
        for(int i=2;i<deg;i++)for(int j=0;j<=i;j++){
            arb_mul(at(i,j),at(i-1,j),z.a,290);
            if(j)arb_addmul(at(i,j),at(i-1,j-1),d.a,290);
            arb_mul_2exp_si(at(i,j),at(i,j),1);
            arb_sub(at(i,j),at(i,j),at(i-2,j),290);
        }
        // Classical product: the block product of FLINT 3.6 multiplies uninitialised
        // doubles for rows and columns of zero radius and discards them, which raises
        // the invalid and overflow flags that the programs test before PASS.
        arb_mat_mul_classical(H,coeff,T,prec);
        vector<Jet> out(blocks);
        for(int l=0;l<blocks;l++)for(int k=0;k<7;k++)for(int i=0;i<deg;i++){
            A a;arb_set(a.a,arb_mat_entry(H,7*l+k,i));
            for(int j=0;j<=i&&j<(l<13?(full?4:3):(full?2:1));j++){
                P &p=out[l][j];
                I x=quant(a);
                if(i-j<N&&magi(x)>256){p.put(k*plane+i-j,x);p.r++;}
                else p.r=add(p.r,magi(x)+1);
                a=a*(i-j)/h;
            }
        }
        for(auto &j:out)for(auto&p:j)p.finish();
        arb_mat_clear(T);arb_mat_clear(H);
        return out;
    }
};
using Dict=map<Key,P>;
static double mag(const P&x){return ub(x.bound());}
struct Profiles {
    P v,G;
    Dict W[4],J[2],Q[2];
    Profiles(Packet&pk,A mid,A h,bool full){
        v.put(0,quant(mid));v.put(1,quant(h));v.r=2;v.finish();
        auto one=pc(1),c=lam*pc(25,576),z=pk.rl*pc(5,24);
        auto g=gauss(v,c),g2=gauss(v,2*c);
        G=g[0];
        auto ec=erfcjet(mid,h,g,z,1),ec2=erfcjet(mid,h,g2,z*P(sqroot(2)),2);
        Jet err,V={v,one,P(),P()},chi={one,P(),P(),P()};
        for(int i=0;i<4;i++)err[i]=-ec[i];
        err[0]=one+err[0];
        auto w1=times(g,err),w21=times(V,g);
        for(int i=0;i<4;i++){
            W[i][{0,0}]=-F*pk.il*pc(1,2)*ec[i];
            W[i][{1,0}]=-pk.pot.at({1,0})*(ec2[i]+w1[i]*P(1/sqroot(2)));
            W[i][{2,1}]=pk.slope*z*w21[i];
        }
        if(mid.hi()>=7){
            assert((mid-h).lo()>=7&&(mid+h).hi()<=9);
            P x=(v-pc(7))*pc(1,2),y=one-x;
            chi={y*y*y*(one+3*x+6*x*x),-15*x*x*y*y,-15*x*y*(one-2*x),pc(-15,2)*(one-6*x+6*x*x)};
        }else assert((mid+h).hi()<=7);
        auto a=pk.convert(mid,h,full);
        Jet e=gauss(v,one),l2=times(times(V,V),e);
        for(auto&[key,f]:pk.correction){
            Jet w;if(pk.windex.count(key))w=a.at(pk.windex.at(key));
            for(int i=0;i<(full?4:3);i++)w[i]=w[i]+f[0]*(e[i]+l2[i])+pc(1,2)*f[1]*l2[i];
            w=times(w,chi,full?4:3);
            for(int i=0;i<(full?4:3);i++)W[i][key]=w[i];
        }
        for(auto&[key,k]:pk.jindex){
            auto j=times(a.at(k),chi,2);
            for(int i=0;i<(full?2:1);i++)J[i][key]=j[i];
        }
        for(auto key:vector<Key>{{0,0},{1,0},{2,1}}){
            auto r=key.first==0?pc(1,2):one;
            auto u=W[1].at(key);if(key.first==1)u=u-pk.pot.at({0,1})*pk.bi;
            auto j=Key{key.first+1,key.second};
            auto b=lam*pk.b*pk.b*r;
            J[0][j]=b*W[1].at({0,0})*u;
            J[1][j]=b*(W[2].at({0,0})*u+W[1].at({0,0})*W[2].at(key));
        }
        for(int i=0;i<(full?2:1);i++)for(auto&[key,u]:W[i+1])Q[i][key]=lam*pk.b*u+J[i][key];
    }
};

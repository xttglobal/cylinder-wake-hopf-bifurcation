#include "columns.hh"
constexpr int N=25,M=N*N;
using Field=Column<N>;
struct Params {
    I k,r,freq,l,h,w,s,lin,twice;
};
static void sources(Field& B,Field& L,const Deriv<N>& p,const Deriv<N>& z,const Grid<N>& f,
                    const Params& v,const I* e){
    double b[3]{},c[3]{};
    for(int i=0;i<M;i++){
        C x=p.x[i],y=p.t[i],a=z.x[i],g=z.t[i],lap=p.lap(i);
        C u[]={C{},-lap*y*v.w*.25,lap*x*v.w*.25};
        C t[]={(y*a-x*g)*v.h,-lap*g*v.w,lap*a*v.w};
        for(int j=0;j<3;j++){
            I g=j?e[i/N]:f.f[0][i];
            B.x[j][i]=u[j]*g;L.x[j][i]=t[j]*g;
            b[j]+=u[j].n2()*f.w[i].h;
            c[j]+=t[j].n2()*f.w[i].h;
        }
    }
    for(int j=0;j<3;j++){
        double r=j?e[N].h:f.t[0];
        B.tail.e[j]=r*std::sqrt(qfactor*b[j]);
        L.tail.e[j]=r*std::sqrt(qfactor*c[j]);
    }
}
static void pencil(bool adj,bool inside,const Stream<N>& u,const Grid<N>& f,const Params& v,
                   Field& V,Field* R,const Field& rhs){
    I a=adj?I(1.):v.l;
    for(int j=0;j<3;j++)for(int i=0;i<M;i++){
        R[0].x[j][i]=rhs.x[j][i]*a;
        if(!adj)R[1].x[j][i]=rhs.x[j][i];
    }
    R[0].tail.add(rhs.tail,a.h);
    if(!adj)R[1].tail.add(rhs.tail);
    if(!inside)return;
    const auto& d=u.d;
    C nu{I(0.),adj?-v.freq:v.freq};
    for(int i=0;i<M;i++){
        C x=d.x[i],t=d.t[i],lap=d.lap(i);
        V.x[0][i]=lap*f.f[0][i];
        V.x[1][i]=x*v.k;
        V.x[2][i]=t*v.k;
        R[0].x[0][i]+=-(V.x[0][i]+u.h[i]*f.f[1][i]);
        R[0].x[1][i]+=-(u.hx[i]-u.gt[i]+x*nu)*v.r;
        R[0].x[2][i]+=-(u.ht[i]+u.gx[i]+t*nu)*v.r;
        for(int o:{0,5}){
            C A[3]{};
            if(adj){
                A[0]=x*f.f[o+6][i]-t*f.f[o+5][i];
                A[1]=-t*f.f[o+4][i]*v.r;
                A[2]=x*f.f[o+4][i]*v.r;
            }else{
                A[1]=(lap*f.f[o+3][i]+t*f.f[o+4][i])*v.r;
                A[2]=-(lap*f.f[o+2][i]+x*f.f[o+4][i])*v.r;
            }
            for(int j=0;j<3;j++){
                R[0].x[j][i]+=-A[j]*(o?v.l*v.s:v.l);
                R[1].x[j][i]+=-A[j]*(o?v.lin:I(1.));
                if(o)R[2].x[j][i]+=-A[j]*v.twice;
            }
        }
    }
    V.tail.e[0]=u.l2[2]*f.t[0];
    R[0].tail.e[0]+=V.tail.e[0]+u.l2[3]*f.t[1];
    for(int o:{0,5}){
        Error t=u.drift(f.t+o,1.,v.r.h,adj);
        R[0].tail.add(t,(o?v.l*v.s:v.l).mag());
        R[1].tail.add(t,o?v.lin.mag():1.);
        if(o)R[2].tail.add(t,v.twice.h);
    }
}
extern "C" int harmonic(int nt,int inside,const Tab<8,N>* x,const Tab<8,N>* y,
    const Tab<7,N>* sx,const Tab<7,N>* sy,const Row<N>* leg,const Row<N>* L,const double* w,
    const I* area,const double* A,const double* T,const Params* v,const I* exponential,
    const Complex* P,const Complex* Z,const Complex* H,const Complex* D,Size* out,Weight* metrics,C* pair){
    Round control;
    auto col=std::make_unique<Field[]>(10);
    auto mid=std::make_unique<Central<N>[]>(10);
    auto u=std::make_unique<Stream<N>>();
    const int left[]={0,2,4,5,6,0,0,0},right[]={3,1,1,1,1,7,8,9};
    for(int j=0;j<nt;j++){
        Grid<N> f(w,area[j],leg,A+j*12*121,T+j*12,L);
        std::fill_n(col.get(),10,Field{});
        Deriv<N> p,z;
        for(int k=0;k<2;k++){
            C a[64];
            const auto* ptr=(k?Z:P)+192*j;
            for(int r=0;r<64;r++)a[r]=C(ptr[r])+(C(ptr[r+64])+C(ptr[r+128])*v->s)*v->s;
            (k?z:p).set(*x,y[j],a,k?1:2);
        }
        sources(col[2],col[3],p,z,f,*v,exponential);
        for(int k=0;k<2;k++){
            if(inside){
                C a[162];
                for(int r=0;r<162;r++)a[r]=C((k?D:H)[j*162+r]);
                u->read(*x,y[j],*sx,sy[j],a,f,true,k);
                metrics[j*2+k]=f.weights(u->d,k,w);
            }
            pencil(k,inside,*u,f,*v,col[k],&col[4+3*k],col[2+k]);
        }
        for(int i=0;i<10;i++)col[i].record(f,out[i],mid.get()+i);
        for(int i=0;i<8;i++)pair[i]+=dot(mid[left[i]],mid[right[i]]);
    }
    return nt;
}

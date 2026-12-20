#include "columns.hh"
struct Pencil {
    I l,k,r,eta,shift;
    C a,b;
};
template<int N,int S>
void one(const Grid<N>& f,const Stream<N>& d,bool adj,const Pencil& z,
         Column<N>* out,int j,bool change){
    static const int linear[]={1,3,4,6,7,8},time[]={2,4,5,7,8,9},quad[]={3,6,7,10,11,12};
    const double* t=f.t;
    I c=z.l*z.r;
    C a=adj?z.a.conj():z.a,b=adj?z.b.conj():z.b;
    int l=linear[j],m=time[j],q=quad[j],v=13+j;
    const auto& p=d.d;
    auto u=d.l2;
    double terr=t[0]*u[2];
    out[v].tail.e[0]+=terr;
    if(!change){
        out[j].tail.e[0]+=terr+t[1]*u[3];
        out[j].tail.add(d.drift(t,z.l.h,c.h,adj));
    }
    if(S==8||change){
        out[l].tail.e[0]+=z.eta.mag()*terr;
        out[l].tail.add(d.drift(t+5,z.l.h,c.h,adj));
    }
    if(S==8)out[q].tail.e[0]+=z.eta.sq().h*terr;
    for(int i=0;i<N*N;i++){
        C dx=p.x[i],dt=p.t[i],lap=p.lap(i),L=lap*f.f[0][i];
        out[v].x[0][i]=L;out[v].x[1][i]=dx*z.k;out[v].x[2][i]=dt*z.k;
        auto drift=[&](int j,int h){
            if(adj){
                out[j].x[0][i]+=(dx*f.f[h+6][i]-dt*f.f[h+5][i])*z.l;
                out[j].x[1][i]+=-(dt*f.f[h+4][i])*c;
                out[j].x[2][i]+=dx*f.f[h+4][i]*c;
            }else{
                out[j].x[1][i]+=(lap*f.f[h+3][i]+dt*f.f[h+4][i])*c;
                out[j].x[2][i]+=-(lap*f.f[h+2][i]+dx*f.f[h+4][i])*c;
            }
        };
        if(!change){
            out[j].x[0][i]+=L+d.h[i]*f.f[1][i];
            out[j].x[1][i]+=(d.hx[i]-d.gt[i]+dx*a)*z.r;
            out[j].x[2][i]+=(d.ht[i]+d.gx[i]+dt*a)*z.r;
            drift(j,0);
        }
        if(S==8||change){
            out[l].x[0][i]+=L*z.eta;
            out[l].x[1][i]+=dx*b*z.r;out[l].x[2][i]+=dt*b*z.r;
            drift(l,5);
        }
        if(S==8){
            out[m].x[1][i]+=dx*z.shift;out[m].x[2][i]+=dt*z.shift;
            out[q].x[0][i]+=L*z.eta.sq();
        }
    }
}
template<int S,int N>
int test(int ne,int side,
         const Tab<S,N>* x,const Tab<S,N>* t,const Tab<S-1,N>* u,const Tab<S-1,N>* v,
         const Row<N>* lg,const Row<N>* L,const double* w,const I* area,const double* A,const double* T,
         const Pencil* z,const Complex* X,const Complex* Y,Size* out,Weight* metrics,C* pair){
    Round control;
    constexpr int q=S*S+2*(S-1)*(S-1);
    bool joint=side<0;
    auto col=std::make_unique<Column<N>[]>(19);
    auto mid=std::make_unique<Central<N>[]>(joint?38:1);
    auto d=std::make_unique<Stream<N>>();
    for(int j=0;j<ne;j++){
        Grid<N> f(w,area[j],lg,A+j*12*121,T+j*12,L);
        for(int k=0;k<(joint||S==10?2:1);k++){
            bool adj=joint?k:side;
            bool change=S==10&&k;
            int nc=S==10?1:6;
            std::fill_n(col.get(),19,Column<N>{});
            for(int i=0;i<nc;i++){
                C a[q];
                for(int r=0;r<q;r++){
                    int id=(j*nc+i)*q+r;
                    C p=X[id];
                    a[r]=!k?p:change?p-C(Y[id]):C(Y[id]);
                }
                d->read(*x,t[j],*u,v[j],a,f,!change,adj&&S==8);
                one<N,S>(f,*d,adj,*z,col.get(),i,change);
                auto& g=metrics[(j*(joint||S==10?2:1)+k)*nc+i];
                if(S==8)g=f.weights(d->d,adj,w);
                else g.velocity=std::sqrt(d->l2[0]*d->l2[0]+d->l2[1]*d->l2[1]);
            }
            for(int i=0;i<19;i++)if(S==8||i==13||i==k)
                col[i].record(f,out[k*19+i],joint?mid.get()+k*19+i:nullptr);
        }
        if(joint)for(int k=0;k<2;k++)for(int i=0;i<13;i++)for(int r=0;r<6;r++)
            pair[(k*13+i)*6+r]+=dot(mid[k*19+i],mid[(1-k)*19+13+r]);
    }
    return ne;
}
extern "C" int jet(int ne,int side,int p,const void**);
#define API(name,n,m) extern "C" int name(int ne,int side, \
    const Tab<m,n>* x,const Tab<m,n>* t,const Tab<m-1,n>* u,const Tab<m-1,n>* v, \
    const Row<n>* lg,const Row<n>* L,const double* w,const I* area,const double* A,const double* T, \
    const Pencil* z,const Complex* X,const Complex* Y,Size* out,Weight* metrics,C* pair){ \
    return test<m,n>(ne,side,x,t,u,v,lg,L,w,area,A,T,z,X,Y,out,metrics,pair); }
API(columns,18,8)
API(patch,20,10)

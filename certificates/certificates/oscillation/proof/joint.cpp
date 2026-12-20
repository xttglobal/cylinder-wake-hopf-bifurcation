// Upper forms by directed products. X is arbitrary, including BLAS output.
#include "fe.hh"
#include <vector>
#include <complex>
using Z=std::complex<double>;
using V=std::vector<double>;
using M=std::vector<Z>;
using P=const int*;
using S=const char*;
extern "C" {
void zpotrf_(S,P,Z*,P,int*);
void ztrsm_(S,S,S,S,P,P,const Z*,const Z*,P,Z*,P);
}
static const Z one(1,0),zero(0,0);
static double mag(Z a){return abs(a.real())+abs(a.imag());}
static double weight(double x){
    return 1/std::sqrt(std::clamp(abs(x),1e-60,1e60));
}
static bool check(int n,int k){
    return 0<n && n<=8192 && 0<k && k<=8192 && fegetround()==FE_TONEAREST;
}
#ifdef __AVX512F__
constexpr int W=8,MR=6,NR=4;
using Vec=__m512d;
#define fm _mm512_fmadd_pd
#define bc _mm512_set1_pd
#define wt _mm512_storeu_pd
#define rd _mm512_loadu_pd
#else
constexpr int W=4,MR=4,NR=3;
using Vec=__m256d;
#define fm _mm256_fmadd_pd
#define bc _mm256_set1_pd
#define wt _mm256_storeu_pd
#define rd _mm256_loadu_pd
#endif
constexpr int B=NR*W,KA=160;
template<bool neg>
static void mult(int k,int start,int m,int ld,const double* a,const double* b,double* o){
    // m is padded to MR. The inner length is bounded by KA.
    for(int i=start;i<m;i+=MR){
        Vec v[MR][NR];
        for(int r=0;r<MR;r++)for(int j=0;j<NR;j++)v[r][j]=rd(o+B*(i+r)+W*j);
        for(int h=0;h<k;h++){
            Vec u[NR];
            for(int j=0;j<NR;j++)u[j]=rd(b+h*B+W*j);
            for(int r=0;r<MR;r++){
                double x=a[(i+r)*ld+h];
                Vec d=bc(neg?-x:x);
                for(int j=0;j<NR;j++)v[r][j]=fm(d,u[j],v[r][j]);
            }
        }
        for(int r=0;r<MR;r++)for(int j=0;j<NR;j++)wt(o+B*(i+r)+W*j,v[r][j]);
    }
}
struct Trip {
    V h,l,r;
    Trip(int m):h(m),l(m),r(m){}
    void pack(const Trip& a,int ld,int j0,int nj,int t,int nt){
        for(int z=0;z<nt;z++)for(int j=0;j<nj;j++){
            int o=z*B+j,i=(j0+j)*ld+t+z;
            h[o]=a.h[i];r[o]=a.r[i];l[o]=a.l[i];
        }
    }
};
struct Sum{
    V p,h,l;
    explicit Sum(int m):p(m),h(m),l(m){}
    void clear(){for(V* v:{&p,&h,&l})std::fill(v->begin(),v->end(),0.);}
    void mul(int len,int start,int m,int ld,int off,const Trip& a,const Trip& b){
        // HH* is exact by the row grid and the integer dot count.
        mult<false>(len,start,m,ld,a.h.data()+off,b.h.data(),p.data());
        mult<false>(len,start,m,ld,a.l.data()+off,b.r.data(),h.data());
        mult<false>(len,start,m,ld,a.r.data()+off,b.l.data(),h.data());
        mult<true>(len,start,m,ld,a.l.data()+off,b.r.data(),l.data());
        mult<true>(len,start,m,ld,a.r.data()+off,b.l.data(),l.data());
    }
    I get(int j,bool neg,double x)const{
        I gap=neg?I(x)-I(p[j]):I(p[j]);
        I u(l[j],h[j]);
        return gap+(neg?-u:u)*.5;
    }
};
// For an all-real X only the real half of the dot is needed.
static int compare(int n,int k,const Z* X,const Z* A,int p,Z* out,double* want,bool real=false){
    if(!check(n,k))return -1;
    Round ctrl;
    int m=n-p,nn=(n+MR-1)/MR*MR,ld=real?k:2*k;
    Trip a(nn*ld),b(KA*B),im(real?0:nn*ld);
    V w(n),q(n),s(ld),u(ld),dl(n*ld);
    for(int i=0;i<n;i++){
        double mx=1e-80,v=0;
        for(int j=i*k;j<(i+1)*k;j++){
            double r=mag(X[j]);
            if(!(r<1e70) || (real && X[j].imag()!=0.))return -2;
            mx=max(mx,r);v+=r*r;
        }
        w[i]=weight(A?A[i*n+i].real():v);
        int e=0; std::frexp(mx,&e);
        double h=std::ldexp(1.,e-18);
        for(int j=0;j<ld;j++){
            int l=i*ld+j;
            double x=(j<k?X[i*k+j].real():X[i*k+j-k].imag());
            double y=std::trunc(x/h)*h;
            a.h[l]=y;
            a.r[l]=x-y;
            a.l[l]=x+y;
            dl[l]=(x+y)+((-x)-y);
            if(!real){
                int t=i*ld+(j<k?j+k:j-k);
                double d=(j<k?-1.:1.);
                im.h[t]=a.h[l]*d;im.r[t]=a.r[l]*d;im.l[t]=a.l[l]*d;
            }
            // Combine both components to cover complex absolute values.
            int t=j%k;
            s[t]+=dl[l]*w[i];u[t]+=abs(a.r[l])*w[i];
        }
    }
    for(int i=0;i<n;i++){
        double d=0.;
        for(int j=0;j<ld;j++){
            int l=i*ld+j;
            d+=s[j%k]*abs(a.r[l])+u[j%k]*dl[l];
        }
        q[i]=d*.5;
    }
    Sum val(nn*B),imag(real?0:nn*B);
    for(int j0=0;j0<n;j0+=B){
        int nj=min(n-j0,B),start=j0/MR*MR;
        val.clear();imag.clear();
        for(int t=0;t<ld;t+=KA){
            int len=min(KA,ld-t);
            b.pack(a,ld,j0,nj,t,len);
            val.mul(len,start,nn,ld,t,a,b);
            if(!real)imag.mul(len,start,nn,ld,t,im,b);
        }
        for(int i=j0;i<n;i++)for(int j=j0;j<=min(i,j0+nj-1);j++){
            int ix=i*B+j-j0;
            Z x=A?A[i*n+j]:zero;
            I re=val.get(ix,A,x.real()),ri=real?I(0.):imag.get(ix,A,x.imag());
            double err=0;
            if(i==j){
                if(i<p)want[i]=re.h;
                else out[(i-p)*(m+1)]=re.h;
            }else if(j<p)err=re.mag()+ri.mag();
            else{
                Ball x=enclose(re),y=enclose(ri);
                out[(i-p)*m+j-p]=Z(x.m,y.m);
                err=x.r+y.r;
            }
            q[i]+=err*w[j];
            if(i!=j)q[j]+=err*w[i];
        }
    }
    int fails=0;
    for(int i=0;i<n;i++){
        double d=q[i]/w[i];
        if(!(d<1e180))return -4;
        if(i<p){
            want[i]+=d;
            if(!(want[i]<=0.))fails++;
        }else{
            Z& z=out[(i-p)*(m+1)];
            z=z.real()+d;
        }
    }
    return fails;
}
extern "C" int gram(int n,int k,const Z* X,Z* out){
    return compare(n,k,X,nullptr,0,out,nullptr);
}
extern "C" int realgram(int n,int k,const Z* X,Z* out){
    return compare(n,k,X,nullptr,0,out,nullptr,true);
}
// X = [L;W] is just a choice of trial factor. Correctness does not rely on
// a bound for the BLAS solve or Cholesky. Its invertible first k rows let
// us set X* y = 0 for each given tail of y.
extern "C" int condense(int n,int k,const Z* A,Z* out,double* report){
    if(!check(n,k)||k>n)return -1;
    int m=n-k;
    M X(n*k);
    V pad(k),want(k);
    for(int i=0;i<k;i++){
        double v=A[i*(n+1)].real();
        if(!(v>=0 && v<1e140))return -5;
        pad[i]=v*1.5e-14+1e-110;
    }
    for(int pass=0;pass<10;pass++){
        for(int i=0;i<n;i++){
            int j=std::min(i+1,k);
            std::copy_n(A+i*n,j,X.data()+i*k);
            if(i<k){
                X[i*(k+1)]+=pad[i];
                std::fill(X.data()+i*k+j,X.data()+(i+1)*k,zero);
            }
        }
        int info;
        zpotrf_("U",&k,X.data(),&k,&info);
        if(info!=0){
            for(double& u:pad)u*=8;
            continue;
        }
        for(int i=0;i<k;i++)if(!(X[i*(k+1)].real()>0))return -6;
        if(m)ztrsm_("L","U","C","N",&k,&m,&one,X.data(),&k,X.data()+k*k,&k);
        for(int i=0;i<k;i++)std::fill(X.begin()+i*k+i+1,X.begin()+(i+1)*k,zero);
        int status=compare(n,k,X.data(),A,k,out,want.data());
        if(status<=0){
            report[0]=pass;
            report[1]=0;
            for(int i=0;i<k;i++)report[1]=max(report[1],pad[i]/(1e-90+A[i*(n+1)].real()));
            return status;
        }
        for(int i=0;i<k;i++)if(want[i]>-pad[i]*.25)
            pad[i]=max(4*pad[i],2*(pad[i]+want[i]));
    }
    return -7;
}

extern "C" int assemble(int n,int l,const int* x,const Z* A,int r,const int* y,const Z* B,Z* out){
    if(!check(n,l)||r<0||r>8192)return -1;
    Round control;
    std::fill_n(out,n*n,zero);
    V w(n),d(n);
    for(int h=0;h<2;h++){
        const int* ind=h?y:x;
        int m=h?r:l;
        const Z* a=h?B:A;
        for(int i=0;i<m;i++)if(ind[i]>=0){
            if(ind[i]>=n)return -2;
            w[ind[i]]+=abs(a[i*(m+1)].real());
        }
    }
    for(double& t:w)t=weight(t);
    for(int h=0;h<2;h++){
        const int* ind=h?y:x;
        int m=h?r:l;
        const Z* a=h?B:A;
        for(int i=0;i<m;i++)if(ind[i]>=0)for(int j=0;j<=i;j++)if(ind[j]>=0){
            int u=ind[i],v=ind[j];
            Z z=a[i*m+j];
            if(u<v){std::swap(u,v);z=std::conj(z);}
            Z& b=out[u*n+v];
            if(u==v)b=b.real()+(i==j?1.:2.)*z.real();
            else if(b==zero)b=z;
            else{
                Ball s=enclose(I(b.real())+I(z.real())),t=enclose(I(b.imag())+I(z.imag()));
                b=Z(s.m,t.m);
                d[u]+=w[v]*(s.r+t.r);d[v]+=w[u]*(s.r+t.r);
            }
        }
    }
    for(int i=0;i<n;i++){
        Z& z=out[i*(n+1)];
        z=z.real()+d[i]/w[i];
        if(!(z.real()<1e180))return -3;
    }
    return 0;
}
// Verify U+G-vv* <= top I. G is a proved upper Gram for the trial L.
extern "C" int finish(int n,const Z* U,const Z* G,const Z* v,double* top){
    Round control;
    for(int i=0;i<n;i++){
        double s=0.;
        for(int j=0;j<n;j++){
            int k=max(i,j)*n+min(i,j);
            Z x=v[max(i,j)],y=v[min(i,j)];
            I a=I(U[k].real())+I(G[k].real())-(I(x.real())*y.real()+I(x.imag())*y.imag());
            I b=I(U[k].imag())+I(G[k].imag())-(I(x.imag())*y.real()-I(x.real())*y.imag());
            s+=(i==j?a.h:a.mag()+b.mag());
        }
        top[i]=s;
    }
    return n;
}

// Upper comparisons for complex Hermitian forms. Use the lower triangle in
// row-major order. Compile without contraction, reassociation or fast math.
#include <algorithm>
#include <cmath>
#include <cfloat>
#include <complex>
#include <limits>
#include <vector>
#include <cfenv>
static_assert(LDBL_MANT_DIG==64 && DBL_MANT_DIG==53);
using Z=std::complex<double>;
using LD=long double;
using V=std::vector<double>;
using M=std::vector<Z>;
using I=const int*;
using C=const char*;
extern "C" {
void zgemm_(C,C,I,I,I,const Z*,const Z*,I,const Z*,I,const Z*,Z*,I);
void zherk_(C,C,I,I,const double*,const Z*,I,const double*,Z*,I);
void zpotrf_(C,I,Z*,I,int*);
void ztrsm_(C,C,C,C,I,I,const Z*,const Z*,I,Z*,I);
}
static double mag(Z x){return std::abs(x.real())+std::abs(x.imag());}
static const Z one(1,0),zero(0,0);
static double weight(double x){
    return 1/std::sqrt(std::clamp(std::abs(x),1e-60,1e60));
}
static bool check(int n,int k){
    return 0<n && n<=8192 && 0<k && k<=8192 && fegetround()==FE_TONEAREST;
}
// Bound A +/- XX* above by eliminating the first p variables. For p>0
// the leading rows after the subtraction must be nonpositive by domination.
// The remainder receives only the diagonal charges below. All weights are
// arbitrary positive numbers. Input A=nullptr denotes zero.
static int compare(int n,int k,const Z* X,const Z* A,int p,Z* out,double* want){
    if(!check(n,k))return -1;
    int m=n-p;
    M H(n*k),R(n*k),P(n*n),T(n*n);
    V w(n),q(n),a(k),b(k);
    const double plus=1.,nil=0.;
    for(int i=0;i<n;i++){
        double u=0,v=0;
        for(int j=i*k;j<(i+1)*k;j++){
            double r=mag(X[j]);
            if(!(r<1e70))return -2;
            u=std::max(u,r); v+=r*r;
        }
        w[i]=weight(A?A[i*n+i].real():v);
        // For each row H is a Gaussian integer times a power of two.
        // Both integer components have absolute value <= 2^18.
        int e=0; std::frexp(std::max(u,1e-80),&e);
        double h=std::ldexp(1.,e-18);
        for(int j=0;j<k;j++){
            int l=i*k+j;
            H[l]=Z(std::nearbyint(X[l].real()/h)*h,std::nearbyint(X[l].imag()/h)*h);
            R[l]=X[l]-H[l];
            a[j]+=w[i]*mag(R[l]);
            b[j]+=w[i]*(mag(H[l])+mag(X[l]));
        }
    }
    zherk_("U","C",&n,&k,&plus,H.data(),&k,&nil,P.data(),&n);
    for(int i=0;i<n;i++){
        double t=0;
        for(int j=0;j<k;j++){
            int l=i*k+j;
            t+=a[j]*(mag(H[l])+mag(X[l]))+b[j]*mag(R[l]);
            H[l]=(X[l]+H[l])*.5;
        }
        q[i]=t*((k+4)*1.2e-15);
    }
    zgemm_("C","N",&n,&n,&k,&one,H.data(),&k,R.data(),&k,&zero,T.data(),&n);
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        int l=i*n+j;
        Z x=A?A[l]:zero,y=P[l],f=T[l],g=T[j*n+i];
        LD r=(LD)y.real()+f.real()+g.real(),s=(LD)y.imag()+f.imag()-g.imag();
        Z z=A?Z((LD)x.real()-r,(LD)x.imag()-s):Z(r,s);
        double err=2e-16*mag(z)+5e-19*(mag(x)+mag(y)+mag(f)+mag(g));
        if(!(err<1e150))return -3;
        if(i==j){
            if(i<p)want[i]=z.real();
            else out[(i-p)*(m+1)]=z.real();
        }else if(j<p)err+=mag(z);
        else out[(i-p)*m+j-p]=z;
        q[i]+=err*w[j];
        if(i!=j)q[j]+=err*w[i];
    }
    int fails=0;
    for(int i=0;i<n;i++){
        double d=q[i]/w[i]*1.00000001+1e-205;
        if(!(d<1e180))return -4;
        if(i<p){
            // Strictly require the floating diagonal below minus the charge.
            if(!(want[i]<-d))fails++;
            want[i]+=d;
        }else{
            Z& z=out[(i-p)*(m+1)];
            z=std::nextafter(z.real()+d,INFINITY);
        }
    }
    return fails;
}

extern "C" int gram(int n,int k,const Z* X,Z* out){
    return compare(n,k,X,nullptr,0,out,nullptr);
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
        int status=compare(n,k,X.data(),A,k,out,want.data());
        if(status<=0){
            report[0]=pass;
            report[1]=0;
            for(int i=0;i<k;i++)report[1]=std::max(report[1],pad[i]/(1e-90+A[i*(n+1)].real()));
            return status;
        }
        for(int i=0;i<k;i++)if(want[i]>-pad[i]*.25)
            pad[i]=std::max(4*pad[i],2*(pad[i]+want[i]));
    }
    return -7;
}

// Scatter two lower triangles, treating repeated indices as identification.
// The input triangles have positive diagonal. For a leaf the second one is
// empty. A negative map entry is an imposed zero.
extern "C" int assemble(int n,int l,const int* x,const Z* A,int r,const int* y,const Z* B,Z* out){
    if(!check(n,l)||r>8192)return -1;
    std::fill_n(out,n*n,zero);
    V w(n),d(n);
    int maxhits=0;
    std::vector<int> hits(n,0);
    for(int h=0;h<2;h++){
        const int* ind=h?y:x;
        int m=h?r:l;
        const Z* a=h?B:A;
        for(int i=0;i<m;i++)if(ind[i]>=0){
            if(ind[i]>=n)return -2;
            w[ind[i]]+=std::abs(a[i*(m+1)].real());
            maxhits=std::max(maxhits,++hits[ind[i]]);
        }
    }
    if(maxhits>4)return -8;
    for(double& t:w)t=weight(t);
    for(int h=0;h<2;h++){
        const int* ind=h?y:x;
        int m=h?r:l;
        const Z* a=h?B:A;
        for(int i=0;i<m;i++)if(ind[i]>=0)
            for(int j=0;j<=i;j++)if(ind[j]>=0){
                int u=ind[i],v=ind[j];
                Z z=a[i*m+j];
                if(u==v && i!=j)z=2*z.real();
                if(u>=v)out[u*n+v]+=z;
                else out[v*n+u]+=std::conj(z);
                d[u]+=w[v]*mag(z);
                if(u!=v)d[v]+=w[u]*mag(z);
            }
    }
    // At most one occurrence in each child on internal nodes. A leaf has
    // at most four copies of a vertex and no more than sixteen summands.
    double gamma=r?1.4e-16:2.1e-15;
    if(r && maxhits>2)return -8;
    for(int i=0;i<n;i++){
        Z& z=out[i*(n+1)];
        double loss=d[i]/w[i]*gamma+1e-205;
        if(!(loss<1e180))return -3;
        z=std::nextafter(z.real()+loss,INFINITY);
    }
    return 0;
}

// One cell and one parameter order at a time. Discarded terms are
// charged in l^1. No contraction, reassociation or flush-to-zero.
#include <algorithm>
#include <cmath>
#include <cfloat>
#include <vector>

// Floating-point guard. fpg_main() or fpg_start() clears the status flags;
// fpg_check() rejects the run, exit status 70, if invalid, overflow or division
// by zero was raised since. Call it after the accepted values have been computed
// (printed, compared or passed to FPG_USE) and before the verdict. Buffered output
// is discarded on rejection. The max and min below take precedence over std::max
// and std::min for floating arguments and reject a NaN.
#ifndef FPG_GUARD
#define FPG_GUARD
#include <cfenv>
#include <cstdio>
#include <cstdlib>
[[noreturn]] static void fpg_fail(const char*w){fprintf(stderr,"FLOATING-POINT GUARD: %s\n",w);fflush(stderr);_Exit(70);}
static inline void fpg_start(){if(feclearexcept(FE_ALL_EXCEPT))fpg_fail("flags not cleared");}
static inline void fpg_main(){static char buf[1<<22];if(setvbuf(stdout,buf,_IOFBF,sizeof buf))fpg_fail("no buffer");fpg_start();}
static inline void fpg_check(){int f=fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO);if(f)fpg_fail(f&FE_INVALID?"invalid operation":f&FE_OVERFLOW?"overflow":"division by zero");}
#define FPG_USE(x) __asm__ __volatile__("" : : "m"(x) : "memory")
static inline double max(double a,double b){if(a!=a||b!=b)fpg_fail("NaN in max");return a<b?b:a;}
static inline double min(double a,double b){if(a!=a||b!=b)fpg_fail("NaN in min");return b<a?b:a;}
static inline long double max(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in max");return a<b?b:a;}
static inline long double min(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in min");return b<a?b:a;}
#endif
using Real = long double;
static_assert(LDBL_MANT_DIG == 64 && LDBL_MIN_EXP == -16381);
struct Entry { int i, j; Real x; };
struct Data {
    std::vector<Entry> terms;
    Real norm=0, small=0;
    void set(const Real* a, int m, int n) {
        for (int k=0;k<m*n;k++) norm+=std::abs(a[k]);
        Real tol=norm*1e-25L;
        for (int i=0;i<m;i++) for (int j=0;j<n;j++) {
            Real x=a[i*n+j];
            if (std::abs(x)>tol) terms.push_back({i,j,x});
            else small+=std::abs(x);
        }
        std::sort(terms.begin(),terms.end(),[](Entry a, Entry b){return std::abs(a.x)>std::abs(b.x);});
    }
};
extern "C" void polyprod(int nc, int ak, int ax, int ay, const Real* a,
                         int bk, int bx, int by, const Real* b,
                         int ck, int cx, int cy, Real* c, double* err) {
    fpg_start();
    for (int h=0;h<nc;h++) {
        std::vector<Data> A(ak), B(bk);
        for (int k=0;k<ak;k++) A[k].set(a+(h*ak+k)*ax*ay,ax,ay);
        for (int k=0;k<bk;k++) B[k].set(b+(h*bk+k)*bx*by,bx,by);
        Real loss=0;
        for (int j=0;j<ak;j++) for (int k=0;k<bk;k++) {
            const Data &u=A[j], &v=B[k];
            const Real size=u.norm*v.norm;
            if (j+k>=ck) {loss+=size; continue;}
            Real* out=c+((h*ck+j+k)*cx)*cy;
            loss+=u.small*v.norm+u.norm*v.small;
            const Real tiny=size*1e-27L;
            for (const Entry &p:u.terms) {
                int left=v.terms.size();
                for (const Entry &q:v.terms) {
                    Real x=p.x*q.x;
                    if (std::abs(x)<tiny) {loss+=left*tiny; break;}
                    int i=p.i+q.i, l=p.j+q.j;
                    if (i<cx && l<cy) out[i*cy+l]+=x;
                    else loss+=std::abs(x);
                    --left;
                }
            }
            // A fixed output coefficient receives at most min(ax,bx) *
            // min(ay,by) terms per parameter pair. Terms of distinct sizes
            // are rounded at most once per accumulation into that coefficient.
            loss+=size*(2+std::min(ak,bk)*std::min(ax,bx)*std::min(ay,by))*0x1p-63L;
        }
        err[h]=double(loss*1.00000001L)+1e-290;
    }
    fpg_check();
}

// An approximant to exp(d), d affine in the parameter. No error estimate
// is needed here: the calling code encloses the Euler equation defect.
extern "C" void exppoly(int nc, int dx, int dy, const Real* d, int nk, int nx, int ny, Real* p) {
    fpg_start();
    for(int c=0;c<nc;c++,p+=nk*nx*ny,d+=2*dx*dy) {
        p[0]=std::exp(d[0]);
        for (int i=1;i<nx;i++) {
            Real s=0;
            for(int h=1;h<=i && h<dx;h++) s+=h*d[h*dy]*p[(i-h)*ny];
            p[i*ny]=s/i;
        }
        for(int j=1;j<ny;j++) for(int i=0;i<nx;i++) {
            Real s=0;
            for(int h=0;h<=i && h<dx;h++) for(int k=1;k<=j && k<dy;k++)
                s+=k*d[h*dy+k]*p[(i-h)*ny+j-k];
            p[i*ny+j]=s/j;
        }
        for(int k=1;k<nk;k++) for(int i=0;i<nx;i++) for(int j=0;j<ny;j++) {
            Real s=0;
            for(int h=0;h<=i && h<dx;h++) for(int t=0;t<=j && t<dy;t++)
                s+=d[(dx+h)*dy+t]*p[((k-1)*nx+i-h)*ny+j-t];
            p[(k*nx+i)*ny+j]=s/k;
        }
    }
    fpg_check();
}

// Substitute V = a(X) + b(X)T in w(V,X), by Horner. Absolute errors
// remain bounded by their sum provided ||a||_1 + ||b||_1 <= 1.
extern "C" void polycompose(int nc, int nk, int nv, int nx, int n,
                            const Real* w, const Real* ab, Real* out, double* err) {
    fpg_start();
    const int nn=n*n;
    std::vector<Real> tmp(nn);
    for (int c=0;c<nc;c++,ab+=2*n) {
        Real norm=0,loss=0;
        for(int h=0;h<nk;h++,out+=nn,w+=nv*nx) {
            Real *p=out,*q=tmp.data();
            for(int j=nv-1;j>=0;j--) {
                std::fill(q,q+nn,0);
                for(int k=0;k<std::min(n,nv-1-j);k++)
                    for(int i=0;i<n;i++) {
                        Real v=p[i*n+k];
                        if (!v) continue;
                        for(int t=0;t<n;t++) {
                            Real a=v*ab[t],b=v*ab[t+n];
                            if (i+t<n) {
                                q[(i+t)*n+k]+=a;
                                if(k+1<n) q[(i+t)*n+k+1]+=b;
                                else loss+=std::abs(b);
                            } else loss+=std::abs(a)+std::abs(b);
                        }
                    }
                for(int i=0;i<nx;i++) {
                    Real u=w[j*nx+i];
                    q[i*n]+=u;
                    norm+=std::abs(u);
                }
                std::swap(p,q);
            }
            if (p!=out) std::copy_n(p,nn,out);
        }
        err[c]=double((loss+norm*(2*n+4)*nv*0x1p-63L)*1.00000001L)+1e-290;
    }
    fpg_check();
}

/* 32-bit-integer names of the hot BLAS / LAPACK routines, forwarded to OpenBLAS with 64-bit integers; LD_PRELOAD it for numpy, scipy and CHOLMOD.
   gcc -O2 -shared -fPIC tools/shim.c -o runs/shim.so -ldl */
#define _GNU_SOURCE
#include <stdint.h>
#include <dlfcn.h>
typedef int64_t L; typedef const int *I; typedef const char *C; typedef const void *V;
#include <glob.h>
#include <stdio.h>
#include <stdlib.h>
/* the ILP64 OpenBLAS: $SHIM_OPENBLAS, else /usr/lib/libopenblas64_.so (Arch, names unsuffixed), else the newest Julia artifact (names with suffix 64_) */
static void *lib(void){const char *e=getenv("SHIM_OPENBLAS"); void *h=0; int f=RTLD_NOW|RTLD_LOCAL|RTLD_DEEPBIND; if(e) h=dlopen(e,f); if(!h) h=dlopen("/usr/lib/libopenblas64_.so",f);
  if(!h){glob_t g; char p[512]; snprintf(p,sizeof p,"%s/.julia/artifacts/*/lib/libopenblas64_.so",getenv("HOME")?getenv("HOME"):""); if(!glob(p,0,0,&g)) for(size_t i=g.gl_pathc;i-- && !h;) h=dlopen(g.gl_pathv[i],f);}
  if(!h){fprintf(stderr,"shim: no ILP64 OpenBLAS\n"); abort();} return h;}
static void *sym(const char *n){static void *h; if(!h) h=lib(); void *s=dlsym(h,n); if(!s){char m[64]; snprintf(m,sizeof m,"%s64_",n); s=dlsym(h,m);} if(!s){fprintf(stderr,"shim: no %s\n",n); abort();} return s;}
#define FN(n) static void (*f)(); if(!f) f=(void(*)())sym(#n);
#define GEMM(n) void n##gemm_(C a,C b,I m,I k,I l,V al,V A,I la,V B,I lb,V be,void*X,I lc){FN(n##gemm_) L M=*m,K=*k,N=*l,p=*la,q=*lb,r=*lc; ((void(*)(C,C,L*,L*,L*,V,V,L*,V,L*,V,void*,L*))f)(a,b,&M,&K,&N,al,A,&p,B,&q,be,X,&r);}
#define TRI(n,g) void n##g##_(C s,C u,C t,C d,I m,I k,V al,V A,I la,void*B,I lb){FN(n##g##_) L M=*m,K=*k,p=*la,q=*lb; ((void(*)(C,C,C,C,L*,L*,V,V,L*,void*,L*))f)(s,u,t,d,&M,&K,al,A,&p,B,&q);}
#define RK(g) void g##_(C u,C t,I m,I k,V al,V A,I la,V be,void*X,I lc){FN(g##_) L M=*m,K=*k,p=*la,q=*lc; ((void(*)(C,C,L*,L*,V,V,L*,V,void*,L*))f)(u,t,&M,&K,al,A,&p,be,X,&q);}
#define GEMV(n) void n##gemv_(C t,I m,I k,V al,V A,I la,V x,I ix,V be,void*y,I iy){FN(n##gemv_) L M=*m,K=*k,p=*la,q=*ix,r=*iy; ((void(*)(C,L*,L*,V,V,L*,V,L*,V,void*,L*))f)(t,&M,&K,al,A,&p,x,&q,be,y,&r);}
#define TRSV(n) void n##trsv_(C u,C t,C d,I m,V A,I la,void*x,I ix){FN(n##trsv_) L M=*m,p=*la,q=*ix; ((void(*)(C,C,C,L*,V,L*,void*,L*))f)(u,t,d,&M,A,&p,x,&q);}
#define POTRF(n) void n##potrf_(C u,I m,void*A,I la,int*info){FN(n##potrf_) L M=*m,p=*la,i=0; ((void(*)(C,L*,void*,L*,L*))f)(u,&M,A,&p,&i); *info=(int)i;}
#define ALL(n) GEMM(n) TRI(n,trsm) TRI(n,trmm) GEMV(n) TRSV(n) POTRF(n)
ALL(d) ALL(z) RK(dsyrk) RK(zsyrk) RK(zherk)

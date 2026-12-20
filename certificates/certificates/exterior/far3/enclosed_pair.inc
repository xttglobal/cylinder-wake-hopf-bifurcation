// Represent each vector as two halves on machines without AVX-512.
typedef double v4 __attribute__((vector_size(32)));
struct v8{
    v4 a,b;
    double operator[](int i)const{return i<4?a[i]:b[i-4];}
};
static inline v8 operator+(v8 x,v8 y){return {x.a+y.a,x.b+y.b};}
static inline v8 operator-(v8 x,v8 y){return {x.a-y.a,x.b-y.b};}
static inline v8 operator-(v8 x){return {-x.a,-x.b};}
static inline v8 operator*(double x,v8 y){return {x*y.a,x*y.b};}
static inline v8 operator*(v8 x,double y){return {x.a*y,x.b*y};}
typedef long m4 __attribute__((vector_size(32)));
static inline void vnan(v8 x,v8 y){m4 m=(x.a!=x.a)|(x.b!=x.b)|(y.a!=y.a)|(y.b!=y.b);long s=0;for(int i=0;i<4;i++)s|=m[i];if(s)feraiseexcept(FE_INVALID);} // a NaN is rejected by the flag test
static inline v8 vmin(v8 x,v8 y){vnan(x,y);return {x.a<y.a?x.a:y.a,x.b<y.b?x.b:y.b};}
static inline v8 vmax(v8 x,v8 y){vnan(x,y);return {x.a>y.a?x.a:y.a,x.b>y.b?x.b:y.b};}
static inline v8 vabs(v8 x){return {x.a>0?x.a:-x.a,x.b>0?x.b:-x.b};}

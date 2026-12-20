// Optional refinement on y_1, invoked before the polar source sum.
// Physical Cartesian coordinates. Arrays include only y >= 0.
namespace arm {
constexpr int x0=1700, x1=6200, x2=6400, y1=128,y2=192, dx=100,dy=2;
constexpr int nx=(x1-x0)/dx,ny=y1/dy,mx=(x2-x0)/dx,my=y2/dy;
static_assert(x0+dx*nx==x1 && x0+dx*mx==x2 && dy*ny==y1 && dy*my==y2);
using Vec=array<D,5>;
struct K {D e,f,g,a,b,c,d;};
Vec cap[nx][ny], ext[nx][ny];
Pair mass[mx][my], peak[mx+1][2*my+1];
K stencil[nx+mx][ny+my];
int phase=-1,ix,iy;
void reduce(D r,D h,D a,D b,D eta[5]){
  if(phase<0)return;
  Vec v{};
  if(!phase){
    if(ix>=nx || iy>=ny)return;
    v=cap[ix][iy];
  }else{
    if(r>x1+25 || a>.08)return;
    I X=inflate(r,h)*cs(a,b),Y=inflate(r,h)*sn(a,b);
    X.a-=1e-7;X.b+=1e-7;Y.a-=1e-7;Y.b+=1e-7;
    if(X.a<x0 || X.b>=x1 || Y.b>=y1)return;
    int p=(X.a-x0)/dx,q=(X.b-x0)/dx;
    int l=max(0,int(Y.a/dy)),u=Y.b/dy;
    assert(p>=0&&q<nx&&p<=q&&l<=u&&u<ny);
    for(int i=p;i<=q;i++)for(int j=l;j<=u;j++)
      for(int k=0;k<5;k++)v[k]=max(v[k],cap[i][j][k]);
  }
  D g=cubehalf(h/R2);
  for(int k=0;k<5;k++)eta[k]=min(eta[k],v[k]*fac/g);
}
// K0 and t K1 at small argument, with absolute error <1e-10.
Pair small(D t){
  assert(.002<=t && t<=2);
  D L=logarithm(t*.5)+.57721566490153286, x=sq(t*.5),w=1.,H=0.,u=-L,v=1.;
  for(int k=1;k<=20;k++){
    H+=1./k;w*=x/(k*k);u+=w*(H-L);v-=2*k*w*(H-L)-w;
  }
  return {u,v};
}
void kernel(K &k,D l,D h,D a,D b,int sign){
  D dl=norm2(l,a)/fac,dh=norm2(h,b)*fac;
  if(dl==0){
    D v=pi*.5*(.0292*cubehalf(dh)/1.5+.15916*sq(dh)*.5),z=.601*pi*.5*dh;
    inc(k.e,v);inc(k.f,v);inc(k.g,v);inc(k.a,z);inc(k.b,z);inc(k.c,z);inc(k.d,z);
    return;
  }
  I co=inflate(l/norm2(l,b),h/norm2(h,a)),s=inflate(a/norm2(h,a),b/norm2(l,b));
  I c=sign*co,one{1,1},t=inflate(kl*dl,kh*dh),it=inflate(1/t.b,1/t.a);
  I u=sign<0?one+co:s*s*inflate(1/(1+co.b),1/(1+co.a));
  I q=t*u;
  I C=decaybound(q,t);
  I U,V,J,Z;
  I p=(1/(4*pi))*it;
  if(t.b<2){
    Pair m=small(t.a),n=small(t.b);I tc=t*c;
    I B{expt(tc.a)/(4*pi*fac),expt(tc.b)*fac/(4*pi)};
    U=I{n.x-1e-10,m.x+1e-10}*B;
    I tV=I{n.y-1e-10,m.y+1e-10}*B;
    V=tV*it;J=tV-t*U;Z=(tV-inflate(1/(4*pi),1/(4*pi)))*it;
  }else{
    U=C*I{max(0.,1-.126/t.a),1};V=C*I{1,1+.376/t.a};
    J=C*I{max(0.,.5-.38/t.a),.5};Z=V-p;
  }
  I H=one-(2*c)*c;
  I A=(one+c)*q*U+H*Z,B=s*(q*U+J-(2*c)*Z);
  I G=s*(I{0,0}-(one+c)*t*U-J-(2*c)*Z);
  I D2=u*q*U-(2*c+one)*u*U+c*(C*I{-.126,.76}*it)-H*(J*it-p);
  D area=(h-l)*(b-a),w=area/dl;
  D vel=.0292/sqrt(dl)+.15916;
  inc(k.e,area*min(vel,mag(U+c*Z)));inc(k.f,area*min(vel,mag(s*Z)));
  inc(k.g,area*min({vel,mag(U-c*Z),mag(u*U-c*(J*it-p))}));
  inc(k.a,w*min(.601,mag(A)));inc(k.b,w*min(.601,mag(B)));inc(k.c,w*min(.601,mag(G)));
  inc(k.d,w*min({.601,mag(D2),mag(2*(q*U-c*J)-A)}));
}
vector<D> knots(int n,int step){
  vector<D> z{0.,.00025};
  for(int k=1;k<=n;k++)while(z.back()<k*step)
    z.push_back(min(D(k*step),z.back()*1.012));
  return z;
}
void compute_stencil(){
  auto y=knots(ny+my,dy);
  for(int sign:{-1,1}){
    auto x=knots(sign>0?nx:mx,dx);
    for(size_t i=1;i<x.size();i++)for(size_t j=1;j<y.size();j++){
      int m=x[i-1]/dx,n=y[j-1]/dy;
      assert(m*dx<=x[i-1]&&x[i]<=(m+1)*dx&&n*dy<=y[j-1]&&y[j]<=(n+1)*dy);
      kernel(stencil[sign>0?mx+m:mx-1-m][n],x[i-1],x[i],y[j-1],y[j],sign);
    }
    fprintf(stderr,"# kernel %d %zu rectangles\n",sign,(x.size()-1)*(y.size()-1));
  }
}
// Sources outside the central rectangle. For each coarse target use
// the norm of E, the axial and the full directional derivative bounds.
struct Group {int i,j; D l,h,a,b; Vec v{};};
void outside(){
  constexpr int sx=5,sy=24/dy;
  vector<Group> group;
  for(int i=0;i<nx;i+=sx)for(int j=0;j<ny;j+=sy)
    group.push_back({i,j,D(x0+dx*i),D(min(x1,x0+dx*(i+sx))),D(j*dy),D(min(y1,dy*(j+sy)))});
  long long count=0;
  for(D d=0;d<1e40;){
    D e=min(d<R2-R?R2-R:d<Re-R?Re-R:1e40,d+(R+d)*(d<1e5?.044:.27));
    D r=(R+d)/fac,h=(R+e)*fac;
    auto v=polar(max(1e-16,min(.00021,.08/sqrt(kl*r))),.14,.13);
    for(size_t k=1;k<v.size();k++){
      D a=v[k-1],b=v[k];I X=I{r,h}*cs(a,b),Y=I{r,h}*sn(a,b);
      if(e<=R2-R && X.a>=x0 && Y.b<=y2)continue;
      auto f=density(d,e,a,b);
      D M=(e-d)*h*(b-a)*norm2(f.x,f.y)*min(1.,cubehalf(h/R2));
      count++;
      for(auto &g:group){
        D dxmin=max({0.,X.a-g.h,g.l-X.b});
        D dymin=max({0.,Y.a-g.b,g.a-Y.b});
        D D0=max(norm2(dxmin,dymin),r-norm2(g.h,g.b)*fac)/fac;
        assert(D0>1.);
        D t=kl*D0/fac;
        D ux=g.h-X.a+(h+g.h)*1e-12;
        D delta=max({0.,D0-ux,sq(dymin)/(2*(h+norm2(g.h,g.b)))})/fac;
        D H=expt(-min(300.,kl*delta*.5)),p=1/(4*pi*t);
        D B=.09974*(2+.375/t)*H;
        D E=p+(.0584/sqrt(D0)+p)*H*H;
        D A=(p+1.214*B/sqrt(t))/D0,G=(p+(.858+1/sqrt(t))*B)/D0;
        inc(g.v[0],2*M*E);inc(g.v[2],2*M*A);inc(g.v[3],2*M*G);
      }
    }
    d=e;
  }
  for(auto &g:group){
    for(D &x:g.v)x=x*saf+1e-12;
    g.v[1]=g.v[0];g.v[4]=g.v[2];
    for(int i=g.i;i<min(nx,g.i+sx);i++)for(int j=g.j;j<min(ny,g.j+sy);j++)
      ext[i][j]=g.v;
  }
  fprintf(stderr,"# external %lld groups %zu\n",count,group.size());
}
void update(){
  for(ix=0;ix<mx;ix++)for(iy=0;iy<my;iy++){
    D l=x0+ix*dx,h=l+dx,a=iy*dy,b=a+dy;
    D r=max(R,norm2(l,a)/fac),u=min(R2,norm2(h,b)*fac);
    Pair f{};
    if(u>r){
      f=density(r-R,u-R,angle(a,h)/fac,angle(b,l)*fac);
      D g=cubehalf(u/R2)*saf;
      f.x*=g;f.y*=g;
    }
    mass[ix][iy]=f;
  }
  for(int i=0;i<=mx;i++)for(int j=-my;j<=my;j++){
    Pair f{};
    for(int l=i-1;l<=i;l++)for(int m=j-1;m<=j;m++){
      int n=m<0?-m-1:m;
      if(l<0||l>=mx||n>=my)continue;
      auto g=mass[l][n];f.x=max(f.x,g.x);f.y=max(f.y,g.y);
    }
    peak[i][j+my]=f;
  }
  for(int i=0;i<nx;i++)for(int j=0;j<ny;j++){
    D a=0,b=0,c=0,d=0,e=0;
    for(int l=0;l<=mx;l++)for(int m=-my;m<=my;m++){
      int n=j-m;
      auto k=stencil[mx+i-l][n<0?-1-n:n];
      auto f=peak[l][my+m];
      inc(a,k.e*f.x+k.f*f.y);inc(b,k.f*f.x+k.g*f.y);
      inc(c,k.a*f.x+k.b*f.y);inc(d,k.b*f.x+k.d*f.y);
      inc(e,k.c*f.x+k.a*f.y);
    }
    Vec v{a,b,norm2(c,d),e,c};
    for(int k=0;k<5;k++)
      cap[i][j][k]=min(cap[i][j][k],saf*(v[k]+ext[i][j][k]));
  }
}
}
void apply_caps(D r,D h,D a,D b,D eta[5]){arm::reduce(r,h,a,b,eta);}
void boxreturn(){
  using namespace arm;
  compute_stencil();outside();
  for(auto &v:cap)for(auto &w:v)w.fill(INFINITY);
  phase=0;
  for(int step=1;step<=24;step++){
    update();
    if(step==1||step%4==0){
      fprintf(stderr,"# step %d",step);
      for(auto v:{cap[1][0],cap[15][0],cap[nx-1][0]}){fprintf(stderr," /");for(D w:v)fprintf(stderr," %.4g",w);}
      fprintf(stderr,"\n");fflush(stderr);
    }
  }
  phase=1;
}

// Row bounds for the free stream in 1600..6400, keeping the signed wake.
#define ENDPOINTS
#include "meanext.cpp"
void rows(const vector<double>& c,B r,B y,Prices& top){
    B lambda(23.465L,.02501L),a=root(lambda*r),s=y/a,C=root(1-s*s);
    B st=2*s*C,ct=1-2*s*s,yt=a*C*.5,z=y*y,ir=inv(r);
    B cc=root(pi)*2*c[0],d=ir*c[2],e=ex(-B(z.m))*ex(B(0,z.e));
    B f=d*(1-2*z)-cc;
    B X=y*e*(d*(-.5-z)-cc*.5);
    B T=yt*e*f+c[0];
    B XX=y*e*(d*(z*z+.25)+(z-.5)*(cc*.5));
    B XT=yt*e*(d*(2*z*z-2*z-.5)+(2*z-1)*(cc*.5));
    B TT=y*e*((2*cc+d*(4*z-6))*yt*yt-f*.25);
    B S=st,H=ct,V=ir;
    for(int n=1;n<=4;n++){
        B b=V*c[n+(n>1)],h=b*S,ht=n*b*H;
        X=X-n*h;T=T+ht;XX=XX+n*n*h;XT=XT-n*ht;TT=TT-n*n*h;
        B prev=S;
        S=ct*S+st*H;H=ct*H-st*prev;V=1280*ir*V;
    }
    B p=XT-T,q=TT+X,b=X-XX;
    B v1=T*ct+X*st,v2=T*st-X*ct;
    B du=p*ct-q*st,dv=b*ct+p*st,dy=(p*st+q*ct)*ct-(b*st-p*ct)*st;
    B R=1+r,w=root(1+2*z),sr=root(R);
    D dx=rad(sqr(du.up())+sqr(dv.up()));
    Prices q0={(v1*ir*sr*w).up(),(v2*ir*R).up()/positive(1.2L*.5085L),
          (ir*ir*R*sr*w).up()*dx/positive(1.1L*5.2205L),(dy*ir*ir*R*w*w).up()/positive(6.4201L),
          (ir*ir*R*sr*w).up()*dx/positive(1.1L*5.8808L)};
    for(int i=0;i<5;i++)top[i]=max(top[i],q0[i]);
}
int main(int argc,char** argv){
    fpg_main();
    vector<double> c(6);
    assert(fread(c.data(),sizeof(double),6,stdin)==6);
    assert(c[0]>0&&c[0]<=primal.a&&abs(c[1])<=primal.b&&abs(c[2])<=primal.c&&
           abs(c[3])<=primal.f&&abs(c[4])<=primal.h&&abs(c[5])<=primal.i);
    Prices top={};
    for(int i=0;i<96;i++)
        for(int k=0;k<450;k++)rows(c,B(1625+50*i,25),B(.01L+.02L*k,.010000001L),top);
    auto [a,b]=potential(primal,1600);
    D g=rad(cap(47.01L));
    Prices outer={a*g/positive(3.9L),a/positive(.5085L*1.2L),b*g/positive(1.1L*5.2205L),
                 b*cap(47.2L)/positive(150*6.4201L),b*g/positive(1.1L*5.8808L)};
    // For the first and fourth prices see Section 15, angular split.
    D upper=0;
    for(int i=0;i<5;i++){
        D v=max(top[i],outer[i]*1.002L+1e-13L)*1.000001L;
        printf("row %d inner %.12Lg outer %.12Lg upper %.12Lg\n",i,top[i],outer[i],v);
        upper=max(upper,v);
    }
    FPG_USE(upper);
    fpg_check();
    if(argc>1)return upper<strtold(argv[1],nullptr)?0:1;
}

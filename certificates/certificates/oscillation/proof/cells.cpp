#include "field.hh"
#include <vector>
constexpr int n=18,d=11,D=d*d;
struct Params{
    I k0,k1,k2,l;
    I iso(I e,I v,I h,double sg)const{return k0*e+k1*v+k2*h*sg;}
};
extern "C" int cellmax(int ne,const Row<d>* B,const double* a,const double* t,
                     const Params* p,double* data){
    Round control;
    for(int el=0;el<ne;el++,data+=3,t+=14,a+=14*D){
        I b[5][D];
        for(int j=0;j<5;j++)field<d>(B,a+(9+j)*D,b[j]);
        double sg=(a[11*D]>=0?1:-1),q=0.,w=-1e300;
        for(int k=0;k<D;k++){
            q=max(q,(b[2][k]*(-sg)).h);
            I z=p->iso(b[0][k],b[1][k],b[2][k],sg);
            w=max(w,z.h+p->l.h*std::sqrt((b[3][k].sq()+b[4][k].sq()).h));
        }
        double s=p->k0.mag()*t[9]+p->k1.h*t[10]+p->k2.h*(t[11]+2*q)
                +p->l.h*std::sqrt(t[12]*t[12]+t[13]*t[13]);
        data[0]=sg; data[1]=s; data[2]=s+w;
    }
    return ne;
}
extern "C" int moments(int ne,int mx,int mt,const Params* p,const Row<n>* leg,const I* lg,
    const double* w,const long* idx,const double* A,const double* data,
    const I* cell,const I* area,const I* param,I* mat,double* price){
    Round control;
    int r=(1+mx)*(1+mt),m=2*r;
    assert(r<=64 && mx>=0 && mt>=0);
    I inv=param[0],ob=param[1],zb=param[2],ib=param[3];
    double theta=0.;
    std::vector<I> S(m*m); I t{};
    for(int el=0;el<ne;el++){
        int id=idx[el];
        const double* v=A+id*14*D;
        double sg=data[id*3],s=data[id*3+1];
        I f[5][n*n];
        for(int j=0;j<5;j++)field<n>(leg,v+(9+j)*D,f[j]);
        I v0[64];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int k=i*n+j;
            I o=p->iso(f[0][k],f[1][k],f[2][k],sg)+I(s);
            I x=-p->l*f[3][k],y=-p->l*f[4][k];
            I a=o-ob,b=x-zb,c=y-ib;
            I g=o+(a.sq()+b.sq()+c.sq())*inv;
            I u=x+a*b*inv*2.,v=y+a*c*inv*2.;
            double rad=a.mag()+std::sqrt((b.sq()+c.sq()).h);
            theta=max(theta,o.mag()+std::sqrt((x.sq()+y.sq()).h)+inv.h*rad*rad);
            I h=cell[id]*w[i]*w[j];
            for(int z=0;z<=mx;z++)for(int l=0;l<=mt;l++)
                v0[z*(mt+1)+l]=lg[z*n+i]*lg[l*n+j];
            I gu=(g+u)*h,gl=(g-u)*h,gv=v*h;
            for(int z=0;z<r;z++)for(int j=0;j<r;j++){
                I val=v0[z]*v0[j];
                S[z*m+j]+=gu*val;
                S[z*m+r+j]+=gv*val;
                S[(z+r)*m+j]+=gv*val;
                S[(z+r)*m+r+j]+=gl*val;
            }
        }
    }
    // supplied area[1] is its reciprocal.
    for(int j=0;j<m*m;j++)mat[j]=S[j]*area[1];
    *price=theta*1.01e-12;
    return ne;
}
extern "C" int verifyrows(int m,int r,const I* area,const I* mat,const double* Y,
    const double* Z,double* loss){
    Round control;
    double price=0.;
    for(int i=0;i<m;i++){
        double q=0;
        for(int j=0;j<m;j++){
            I y{},z{};
            for(int k=0;k<r;k++)y+=I(Y[i*r+k])*Y[j*r+k];
            for(int k=0;k<m-r;k++)z+=I(Z[i*(m-r)+k])*Z[j*(m-r)+k];
            q+=(mat[i*m+j]+z-y*area[0]).mag();
        }
        price=max(price,q);
    }
    *loss=price;
    return m;
}

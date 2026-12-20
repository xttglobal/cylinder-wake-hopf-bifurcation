// Product norms used in the output perturbation of the mean.
#define ENDPOINTS
#include "mean.cpp"

int main(){
    Input s;
    assert(!s.adj);
    B mp,mz,cz;
    int cells=0;
    for(int u=0;u<s.n;u++){
        Row row(s);
        auto& x=row.x;
        P ir=elem(x,3);
        for(int i=0;i+1<int(row.t.size());i++){
            Axis t=row.angle(i);
            Set mt=herm(s.mt,row.tag(i,1),t);
            auto square=[](const P& z){return z*z;};
            auto res=[&](const P& z){return restrict_to(z,x,t);};
            auto mode=[&](int k){
                Tile a=row.mode(i,t,k,mt);
                return square(a.field(x,t,1))+square(a.field(x,t,0,1));
            };
            Field h=field(row,i,t);
            P p=res(ir*(mode(0)+mode(1))),z=res(ir*(mode(2)+mode(3)));
            P m=res(ir*(square(h.x)+square(h.t))),c=res(ir*square(ir*h.l));
            B vol=8*x.w*t.w;
            mp=mp+vol*dot(m,p);
            mz=mz+vol*dot(m,z);
            cz=cz+vol*dot(c,z);
            cells++;
        }
    }
    assert(getchar()==EOF);
    printf("cells %d cpu %.2f\n",cells,double(clock())/CLOCKS_PER_SEC);
    for(B a:{mp,mz,cz}){
        assert(isfinite(a.m)&&isfinite(a.e)&&a.e>=0);
        printf("%.16Le %.12Le upper %.12Le\n",a.m,a.e,sqrtpoint(a.up()).up());
    }
}

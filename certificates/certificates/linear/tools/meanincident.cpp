// Norms in the localized and incident mode comparison, Section 15
#define ENDPOINTS
#define BOTH_MEANS
#include "mean.cpp"
void cell(const Input& s,int l,int k,const Axis& x,const Axis& t,Norm& o,
          const Row* row=nullptr,int j=0){
    D ir=ex(-x.l).up(),vol=8*x.w.up()*t.w.up();
    Set xm=herm(s.mx,l,x),tm=herm(s.mt,k,t);
    D v=0,c=0;
    for(int u:{0,1}){
        Tile a=Row::modecell(s,l,k,u,xm,tm);
        v+=sqr(a.field(x,t,1).up())+sqr(a.field(x,t,0,1).up());
        c+=sqr((a.field(x,t,2)+a.field(x,t,0,2)).up());
    }
    o.p2+=vol*v;o.p4+=vol*v*v*ir*ir;
    o.ps=max(o.ps,rad(v)*ir);o.cs=max(o.cs,rad(c)*ir*ir);
    o.cw=max(o.cw,rad(c)*ir*(1+x.r.up()));o.pw=max(o.pw,rad(v)*(1+x.r.up()));
}

int main(){
    fpg_main();
    Input s;assert(s.adj);
    Tot sums[9];
    int n=0,m=0;
    for(int i=0;i<s.n;i++){
        Row r(s);assert((s.n!=669||r.idx==i)&&r.ring>=0&&r.ring<9);
        check(r,sums[r.ring]);n+=r.t.size()-1;
        if(i%25==0)fprintf(stderr,"%d rows, %d cells, %.2f cpu s\n",i+1,n,double(clock())/CLOCKS_PER_SEC);
    }
    assert(getchar()==EOF && !ferror(stdin));
    if(s.n==669)assert(n==269576);
    for(int i=0;i<int(s.mx.size())-1;i++){
        B left=s.mx[i],right=s.mx[i+1];
        if(right.m<s.join.m-1e-10L)continue;
        assert(abs((right-s.join).m)>1e-10L && abs((left-s.join).m)>1e-10L);
        Axis x(left.m<s.join.m?s.join:left,right);
        for(int j=0;j<int(s.mt.size())-1;j++){
            cell(s,i,j,x,Axis(s.mt[j],s.mt[j+1]),out[9]);
            m++;
        }
    }
    assert(m==3577);
    printf("adj %d count %d\n",s.imag?2:1,s.n);
    for(int i=0;i<9;i++)sums[i].print(i);
    printf("incident %d rows %d cells %d tail %d\n",s.imag?2:1,s.n,n,m);
    for(int j=0;j<10;j++)out[j].print(j);
    fpg_check();
    fprintf(stderr,"%d cells %.2f cpu s\n",n+m,double(clock())/CLOCKS_PER_SEC);
}

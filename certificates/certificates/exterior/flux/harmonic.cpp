// Power test e_i (conj(z)/1600)^m. Use displacement derivatives
// (the negatives of source derivatives), as in witness.cpp.
#include "elementary.h"
Pair cmul(Pair x,Pair y){return {x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a};}
Ker power_test(I x,I y,int row,bool wall){
    int m=row/2;
    Pair a={x/1600,-y/1600},p=row%2?Pair{0,1}:Pair{1,0};
    for(int i=m;i;i>>=1){if(i&1)p=cmul(p,a);a=cmul(a,a);}
    Ker k={p};
    if(wall){
        k.stream=(y*p.a-x*p.b)/(m+1);
        I f=(-m)*inv(x*x+y*y);
        k.dx=cmul(p,{f*x,f*y});
        k.dy={k.dx.b,-k.dx.a};
    }
    return k;
}
#define POWER_TEST
#include "witness.cpp"

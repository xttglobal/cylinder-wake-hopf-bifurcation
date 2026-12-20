// Estimate of the non-Gaussian part at v>=9, and the analytic tail tests.
static void beyond(Packet&pk){
    A R=179000,t=1/sqroot(R),z=loga(R)+pi();
    auto m=[&](int j,int k){return A(mag(pk.pot.at({j,k})));};
    A B=m(1,0),a=m(2,0),b=m(2,1);
    auto pos=[](A x){return A(max(0.,x.hi()));};
    A u=t*(pos(a+(z+1)*b-7)+2*b/ex(1));
    A d=t*(pos(2*a+(2*z+3)*b-14)+4*b/ex(1));
    for(auto &[key,p]:pk.pot){
        auto [j,k]=key;if(j<3)continue;
        A y=mag(p)*power(t,j-1)*power(z,k),l=A(j)/2;
        u=u+y*(l+k/z);
        d=d+y*(l*l+l+(2*l+1)*k/z+k*(k-1)/(z*z));
    }
    A g=t*t+2*vmaxp;
    double vmax=0;
    for(int i=0;i<192;i++){
        A theta=(2*i+1)*pi()/384;
        A V=min(2.,(1-cs(theta)+pi()/384).hi());
        A C=min(1.,(absup(cs(theta*5/2))+5*pi()/768).hi());
        vmax=max(vmax,((t*t+vmaxp*V)*(3*B*C/4+d)).hi());
    }
    A lhs[]={sqroot(g)*(B/2+u),B/2+u,sqroot(g)*(3*B/4+d),vmax};
    printf("angular tail");
    for(int i=0;i<4;i++){
        double x=((lhs[i]+1/power(10,7))*power(sqroot(1+1/R),i==3?2:i+1)/ec(i)).hi();
        printf(" %.10g",x);assert(x<1);
    }
    puts("");
    A Y=A(9072)/1000;
    A r=100000,D=vmin*(r/6400)*ec(0)*52205/10000/(power(1+1/r,2)*(1+A(204)/100*Y*Y));
    A E=ex(-Y*Y);
    A residual=power(10,17)*power(Y,7)*E/D;
    A env=power(10,12)*power(Y,10)*ex(-A(996)/1000*Y*Y);
    A join=(2000*Y*power(1+1800*Y+6*Y*Y+200,2)+power(10,6)*Y*Y)*E;
    Y=sqroot(r)/2;
    A end=power(10,50)*power(Y,40)*ex(-2*Y*Y/5);
    printf("tail estimates residual %.12g envelope %.12g join %.12g large angle %.12g\n",residual.hi(),env.hi(),join.hi(),end.hi());
    assert((residual*power(10,10)).hi()<1&&(env*power(10,7)).hi()<1&&(join*power(10,21)).hi()<1&&(end*power(10,10)).hi()<1);
}

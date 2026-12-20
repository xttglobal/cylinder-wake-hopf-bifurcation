// 137*angle at small radii, a scaled angle at larger radii.
// The endpoints below are part of the certificate.
const double rr[]={1600,1600+dstart,1600.05,1600.4,1601,1602,1605,1610,1625,
                    1640,1680,1750,1800,2000,2600,4000,6400,10000,20000,50000,
                    100000,200000,300000,500000,1e6,1e7,1e8,1e9};
double initial(double p){
    if(p<1625)return 6.5/137;
    if(p<1800)return 5./137;
    if(p<300000)return 5./sqrt(KL*p);
    return 0;
}
Four peaks={};
bool tile(double p,double q,double a,double b,int dep){
    if(stop&&work>=stop){cut++;return false;}
    Sector t(p,q,a,b);
    Four v=calc(t);
    int k=0;
    for(int i=0;i<4;i++){
        assert(isfinite(v[i])&&v[i]>0);
        if(v[i]>v[k])k=i;
    }
    work++;
    if(v[k]<=20){
        for(int i=0;i<4;i++)peaks[i]=max(peaks[i],v[i]);
        mx=max(mx,v[k]);done++;
        if(done%1000==0){printf("passed %ld tests %ld max %.8g at radius %.10g angle %.8g cpu %.1f\n",done,work,mx,p,a,double(clock())/CLOCKS_PER_SEC);fflush(stdout);}
        return true;
    }
    if(dep>=32){
        bad++;
        printf("FAIL %.14g %.14g angle %.12g %.12g Q %.10g value %.8g row %d\n",p,q,a,b,a*sqrt(KL*p),v[k],k);
        calc(t,true);fflush(stdout);
        return false;
    }
    double d=q-1600;
    double nr=(q-p)/max(k<2?20.:.02,d),na=(b-a)*sqrt(KH*q)/max(.6,.2*a*sqrt(KL*p));
    if(na<nr){
        double m=(p+q)/2;assert(p<m&&m<q);
        return tile(p,m,a,b,dep+1)&&tile(m,q,a,b,dep+1);
    }
    double m=(a+b)/2;assert(a<m&&m<b);
    return tile(p,q,a,m,dep+1)&&tile(p,q,m,b,dep+1);
}
int exterior(int argc,char**argv){
    int lo=atoi(argv[3]),hi=atoi(argv[4]);assert(lo>=0 && hi>lo && hi<int(size(rr)));
    if(argc>5)stop=atol(argv[5]);
    Sector t(1605,1605,7./137,7./137);
    double c=calc(t)[2];
    printf("CONTROL d=5 angle 7/137 row 2 value %.8g against 5\n",c);
    assert(c>5);puts("CONTROL NOT-OK as required");
    for(int i=lo;i<hi;i++){
        double r=rr[i],R=rr[i+1],a=initial(r);
        printf("shell %d [%.17g,%.17g] angle from %.17g cpu %.3f\n",i,r,R,a,double(clock())/CLOCKS_PER_SEC);fflush(stdout);
        while(a<PIU){
            double b=min(PIU,a+max(1./sqrt(KL*r),.45*a));
            assert(a<b);
            tile(r,R,a,b,0);
            if(bad>=3||cut)break;
            a=b;
        }
        if(bad>=3||cut)break;
    }
    printf("peaks");for(double x:peaks)printf(" %.9g",x);puts("");
    rusage u;getrusage(RUSAGE_SELF,&u);
    FPG_USE(mx);arithmetic_check();
    printf("END %s shells %d to %d tests %ld leaves %ld bad %d max %.9g cpu %.2f peak KiB %ld\n",cut?"PARTIAL":bad?"NOT-OK":"OK",lo,hi,work,done,bad,mx,double(clock())/CLOCKS_PER_SEC,u.ru_maxrss);
    return (bad||cut)?1:0;
}

struct Profile {double p,q,a,b;Row m;};
vector<Profile> lines;
double number(const string &s){
    size_t j=s.find('/');
    return stod(s)/(j==string::npos?1.:stod(s.substr(j+1)));
}
void initrows(){
    ifstream in("../runs/local_rows.txt");string s;
    while(getline(in,s)){
        if(s.substr(0,2)!="q ")continue;
        istringstream line(s);
        string k,p,q;Profile a;
        line>>k>>p>>q>>a.a>>a.b;
        for(double &u:a.m){line>>u;assert(0<u&&u<=770);}
        assert(line);
        a.p=number(p);a.q=number(q);lines.push_back(a);
    }
    assert(lines.size()==180);
}
Row beta(const Sector& t){
    double l=max(t.a,0.)*sqrt(t.p*KL)*dn,h=t.b*sqrt(t.q*KH)*up;
    Row a={};
    for(const auto& p:lines)
        if(t.q>=p.p*dn&&t.p<=p.q*up&&l<=p.b&&h>=p.a)
            for(int i=0;i<5;i++)a[i]=max(a[i],p.m[i]);
    for(double &v:a){assert(v>0);v=230./(1000.-v)*up;}
    return a;
}
double mx=0;long done=0,work=0;int bad=0,cut=0;
long stop=0;Row peak[3]={};
bool sweep(double p,double q,double a,double b,int dep){
    if(stop&&work>=stop){cut++;return true;}
    Sector t(p,q,a,b);
    Table v=obs(t);Row den=weights(t),be=beta(t);
    double top=0;int cl=0,kk=0;
    for(int j=0;j<3;j++)for(int k=0;k<5;k++){
        double u=v[j][k]*be[k]/den[k]*1.00005;
        assert(isfinite(u)&&u>0);
        if(u>top){top=u;cl=j;kk=k;}
        v[j][k]=u;
    }
    work++;
    if(top<=1.){
        for(int j=0;j<3;j++)for(int k=0;k<5;k++)peak[j][k]=max(peak[j][k],v[j][k]);
        mx=max(mx,top);done++;
        if(done%500==0){printf("passed %ld tests %ld max %.8g at radius %.10g angle %.8g cpu %.1f\n",done,work,mx,p,a,double(clock())/CLOCKS_PER_SEC);fflush(stdout);}
        return true;
    }
    if(dep>=28){
        bad++;
        if(bad<10){printf("FAIL %.14g %.14g angle %.12g %.12g value %.8g class %d row %d\n",p,q,a,b,top,cl,kk);fflush(stdout);}
        return false;
    }
    double r=q-1600.,d=q-p,ang=(b-a)*sqrt(KH*q);
    double nr=d/(r<100?max(.005,r):r),na=ang/max(1.,a*sqrt(KL*p));
    if(cl==1&&r<20)na=ang/(.012*sqrt(r+.005)+.002);
    else if(r<20&&kk==2)na=ang/.3;
    if((cl==1&&r<20?nr*4:nr)>na){
        double m=(p+q)/2;assert(p<m&&m<q);
        return sweep(p,m,a,b,dep+1)&&sweep(m,q,a,b,dep+1);
    }
    double m=(a+b)/2;assert(a<m&&m<b);
    return sweep(p,q,a,m,dep+1)&&sweep(p,q,m,b,dep+1);
}
int cover(int argc,char**argv){
    initrows();
    // Endpoints are exact binary64 throughout. The outer tail is analytic.
    vector<double> rr={1600,1600.02,1600.05,1600.15,1600.4,1601,1603,1610,1640,1680,1850,2600,4000,6400,20000,1e5,1e6,1e8,1e9};
    int lo=atoi(argv[3]),hi=atoi(argv[4]);assert(lo>=0 && hi>lo && hi<int(rr.size()));
    if(argc>5)stop=atol(argv[5]);
    // Same row test at a prescribed target under a reduced threshold.
    Sector t(1601,1601,.00365,.00365);
    double c=obs(t)[1][2]*beta(t)[2]/weights(t)[2]*1.00005;
    printf("CONTROL class 0 row 2 radius 1601 angle .00365 ratio %.8g to goal .1\n",9*c);
    assert(c>1./9);
    puts("CONTROL NOT-OK as required");
    bool pass=true;
    for(int i=lo;i<hi;i++){
        double r=rr[i],R=rr[i+1];
        printf("shell %d [%.17g,%.17g] cpu %.3f\n",i,r,R,double(clock())/CLOCKS_PER_SEC);fflush(stdout);
        double a=0;
        while(a<PIU){
            double b=min(PIU,a+max(.45/sqrt(KL*r),.5*a));
            assert(a<b);
            if(!sweep(r,R,a,b,0))pass=false;
            if(bad>8||cut)break;
            a=b;
        }
        if(bad>8||cut)break;
    }
    for(auto& row:peak){printf("peaks");for(double x:row)printf(" %.9g",x);puts("");}
    FPG_USE(mx);arithmetic_check();
    printf("END %s shells %d to %d tests %ld leaves %ld bad %d max %.9g cpu %.2f\n",cut?"PARTIAL":pass?"OK":"NOT-OK",lo,hi,work,done,bad,mx,double(clock())/CLOCKS_PER_SEC);
    return (!pass||cut)?1:0;
}

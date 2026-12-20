// Charts for a single kernel type. Radius = 1600+d, prices in physical units.
struct Chart{
    double a,h,d,l,r;
    int k;
    double C[6];
    double price(double x,double y)const{
        assert(x>=l&&y<=r&&x<=y);
        double u=min(1.,max(0.,.5+(.5*(x+y)-a)/h*.5)),s=0.,m=0.;
        double v[6];for(int j=0;j<6;j++){
            v[j]=C[j];m=max(m,C[j]);if(j)s=max(s,abs(C[j]-C[j-1]));
        }
        for(int i=5;i>0;i--)for(int j=0;j<i;j++)v[j]=(1.-u)*v[j]+u*v[j+1];
        return min(m,v[0]+5*s*((y-x)/h*.25+1e-10))*up;
    }
};
vector<Chart> charts;
void readcharts(const char* name){
    ifstream f(name);assert(f);
    string line;
    while(getline(f,line)){
        if(line.substr(0,6)!="BOUND ")continue;
        istringstream s(line);
        string z;
        Chart u;s>>z>>u.a>>u.h>>u.d>>u.k;
        assert(s&&u.a>=0&&u.h>=1.e-5&&u.a+u.h<.05&&u.d>=.0001&&u.d<=300000&&u.k>=0&&u.k<4);
        for(double &v:u.C){s>>v;assert(s&&v>0&&v<1.e4);}
        u.l=max(0.,u.a-u.h+2.e-13);u.r=u.a+u.h-2.e-13;
        assert(u.l<u.r);
        charts.push_back(u);
    }
    assert(!charts.empty());
}

// The denominator is independent of the parameter disc used in the numerator.
static A lowabs(const A&x){return max(max(0.,x.lo()),(-x).lo());}
static A absup(const A&x){return max(x.hi(),(-x).hi());}
const int al[]={10000,5085,52205,64201,58808},kw[]={2836,545,4296,27554,4296};
static const A vmin=A(2344)/100,vmaxp=A(2349)/100,Fmax=A(331)/10;
static A ec(int k){return A(11)/10*Fmax*Fmax*kw[k]/1000000;}
static array<double,2> lower(const Cell&c){
    A a=c.t-c.ht,b=c.t+c.ht;
    A C=interval(cs(b),cs(a)),S=interval(sn(a),sn(b));
    if((a-pi()/2).lo()<=0&&(b-pi()/2).hi()>=0)S=interval(S,1);
    auto &l=c.s.rl,&r=c.s.rh;
    A q=2*vmaxp*r*power(sn(b/2),2);
    A t1=l*vmin/2,t2=r*vmaxp/2;
    A e=interval(ex(-q/2),ex(-vmin*l*power(sn(a/2),2)));
    A it=interval(1/t2,1/t1),sc=interval(sqroot(pi()/(2*t2)),sqroot(pi()/(2*t1)))*e;
    A u=interval(0,15)*power(it,2)/128;
    A k0=sc*(1-it/8+u),k1=sc*(1+3*it/8-u),d=k1-it;
    A w=1/(4*pi()),h=interval(vmin,vmaxp)*w/2;
    A E[]={w*(-k0-C*d),w*S*d,h*(k0*S*S+(1-2*C*C)*d*it),
        h*S*(k1+C*(k0+2*d*it)),h*S*(-k1+C*(k0+2*d*it)),h*(-k0*S*S+(1-2*S*S)*d*it)};
    A o[5],v[6],s=sqroot((1+r)*(1+q));
    A W[]={1/s,1/(1+r),1/(s*(1+r)),1/((1+r)*(1+q)),1/(s*(1+r))};
    for(int k=0;k<5;k++)o[k]=A(al[k])/10000*W[k];
    for(int i=0;i<6;i++){
        int k=i==4?2:i==5?4:i;
        v[i]=Fmax*lowabs(E[i])+ec(k)*W[k]/sqroot(r)+(k<2?7/power(r,2):14/power(r,3));
    }
    A g=vmin*l*max(1.,(l/6400).lo());assert(r.hi()<5000000);
    array<double,2> z;
    for(int i=0;i<2;i++){
        z[i]=(g*(v[0]*o[2]+v[1]*o[3+i]+v[2+2*i]*o[0]+v[3+2*i]*o[1])).lo();
        assert(z[i]>0);
    }
    return z;
}
inline D operator*(D x,D y){
    if(y.p>=0&&y.m<=0)return {x.m*(x.m>0?y.p:-y.m),x.p*(x.p>0?y.p:-y.m)};
    if(y.m>=0&&y.p<=0)return (-x)*(-y);
    return {max(x.m*y.p,x.p*y.m),max(x.p*y.p,x.m*y.m)};
}
constexpr int DB=20;
using Line=array<D,DB+1>;
using Net=array<Line,DB+1>;
static Net bern;
static void make_bern(){
    // Polar form of the power j with i right and n-i left arguments.
    for(int i=0;i<=DB;i++){
        int64_t x[DB+1]={1};
        for(int h=0;h<DB;h++)for(int j=h+1;j;j--)x[j]+=(h<i?1:-1)*x[j-1];
        int64_t b=1;
        for(int j=0;j<=DB;j++){
            bern[j][i]=D{-double(x[j]),double(x[j])}/int(b);
            if(j<DB)b=b*(DB-j)/(j+1);
        }
    }
}
static double bound(const P&p,double cap,int depth=4){
    double raw=ub(p.bound());
    if(raw<=cap)return raw;
    vector<Net> a(K),t(K);int n=0;
    I err=p.r;
    for(auto w:p.v){
        int i=(w.j>>6)&63,j=w.j&63,k=w.j/plane;
        if(i>DB||j>DB){err=add(err,magi(w.c));continue;}
        D u=D::fix(w.c);n=max(n,k+1);
        for(int l=0;l<=DB;l++)t[k][i][l]+=u*bern[j][l];
    }
    for(int k=0;k<n;k++)for(int i=0;i<=DB;i++)for(int j=0;j<=DB;j++){
        D u=t[k][i][j];if(!u.p&&!u.m)continue;
        for(int l=0;l<=DB;l++)a[k][l][j]+=u*bern[i][l];
    }
    double rem=ub(err);
    auto visit=[&](auto&self,vector<Net>&a,int d)->double{
        double z=0;
        for(int i=0;i<=DB;i++)for(int j=0;j<=DB;j++){
            double v=rem;
            for(int k=0;k<n;k++){D x=a[k][i][j];v+=max(x.p,x.m);}
            z=max(z,v);
        }
        if(z<=cap||d==depth||rem>cap)return z;
        vector<Net> b(n);
        for(int k=0;k<n;k++)for(int i=0;i<=DB;i++){
            Line c;
            for(int j=0;j<=DB;j++)c[j]=(d&1)?a[k][i][j]:a[k][j][i];
            for(int j=0;j<=DB;j++){
                ((d&1)?a[k][i][j]:a[k][j][i])=c[0];
                ((d&1)?b[k][i][DB-j]:b[k][DB-j][i])=c[DB-j];
                for(int h=0;h<DB-j;h++)c[h]=(c[h]+c[h+1])/2;
            }
        }
        return min(z,max(self(self,a,d+1),self(self,b,d+1)));
    };
    return min(raw,visit(visit,a,0));
}
struct Change{
    double v=0,tail=0,p=0;
    void addcell(const Cell&c){
        double x[6]={},y[6]={},z[6]={};
        for(auto w:c.px.v)x[w.j/plane]+=ub(magi(w.c));
        for(auto w:c.pt.v)y[w.j/plane]+=ub(magi(w.c));
        for(auto w:c.p.v)z[w.j/plane]+=ub(magi(w.c));
        double r=c.s.rl.lo(),t=470.,a=470*(ub(c.px.r)+ub(c.pt.r)),b=a,h=470*ub(c.p.r);
        for(int k=1;k<6;k++){
            double n=sqrt(x[k]*x[k]+y[k]*y[k]);
            a+=t*n;if(k>1)b+=t*n;h+=t*z[k];t=t*4/5;
        }
        v=max(v,a/r);tail=max(tail,b/r/25);p=max(p,h);
    }
};
struct Far{
    double m=0,ma=0,dm=0,goal=7.e-9;
    void addcell(const Cell&c,const array<P,2>&f){
        auto den=lower(c);
        bool ann=c.s.rl.lo()<=6400;
        for(int i=0;i<2;i++){
            for(int d=0;d<2;d++){
                auto z=restrictp(f[i],d);double b=den[i]/(d?40.:1.);
                double cap=(d?1.00e-7:ann?2.3e-9:goal);
                double v=bound(z,cap*b)/den[i]*(d?40:1);
                assert(isfinite(v));
                if(v>(d?1.028e-7:ann?2.35e-9:1.e-8))
                    fprintf(stderr,"e%d l%d i%d d%d value %.6g den %.6g err %.6g raw %.6g\n",c.s.e,c.l,i,d,v,den[i],ub(z.r)/b,ub(z.n)/b);
                if(d)dm=max(dm,v);
                else {m=max(m,v);if(ann)ma=max(ma,v);}
            }
        }
    }
};

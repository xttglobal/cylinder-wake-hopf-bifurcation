#include "q.hpp"
using Coeff=array<I,6>;
using Matrix=array<array<I,13>,13>;
constexpr I U0=I(1)<<116;
struct Row {vector<double> angles;vector<Coeff> values[2];};
Row rows[186];
double xnodes[175];
P lam,F;
void read_header(){
    lam.put(0,quant(A(read1<double>())));lam.r=1;
    lam.put(plane,read1<I>()>>12);lam.r++;lam.finish();
    readn(xnodes,175);
    auto g=read1<Coeff>();
    for(int k=0;k<6;k++){F.put(plane*k,g[k]>>12);F.r++;}
    F.finish();assert(ub(F.bound())<33.1);
    for(int i=0;i<186;i++){
        Row &row=rows[i];int n=read1<int>();
        assert(n>=12&&n<=1024);
        row.angles.resize(n+1);readn(row.angles.data(),n+1);
        for(int f=0;f<2;f++){
            auto &v=row.values[f];
            int d=n+12;v.resize(d);if(i<2&&!f)continue;
            int count=0;
            for(int j=0;j<d;j++){
                int m=j<12?11-j:j>=d-12?2*d-13-j:j;
                if(m<j)continue;
                v[j]=read1<Coeff>();count++;
                for(int k=0;k<6;k++){
                    assert(magi(v[j][k])<=23*U0);
                    if(m!=j)v[m][k]=f?v[j][k]:-v[j][k];
                }
            }
            assert(count==n);
        }
    }
}
Matrix matrix(){
    Matrix a=read1<Matrix>();
    for(auto&u:a)for(I x:u)assert(magi(x)<=2*U0);
    return a;
}
vector<Matrix> tables;
struct Strip{
    int e,n;
    Matrix X;
    vector<double> angles;
    A x,hx,rl,rh;
    P E,M,M2,M3,Xi;
    I ix;
    Strip(int e):e(e),X(matrix()),n(0){
        n=read1<int>();assert(0<n&&n<=1024);
        angles.resize(n+1);readn(angles.data(),n+1);
        vector<double> ref;
        for(int i=e;i<=e+12;i++)ref.insert(ref.end(),rows[i].angles.begin(),rows[i].angles.end());
        sort(ref.begin(),ref.end());ref.erase(unique(ref.begin(),ref.end()),ref.end());
        assert(ref==angles);
        A l=xnodes[e],h=xnodes[e+1];
        x=(l+h)/2;hx=(h-l)/2;
        rl=ex(l);rh=ex(h);ix=quant(1/hx);
        E=analytic(x,hx,stride,1);M=analytic(x,hx,stride,-1);
        M2=analytic(x,hx,stride,-2);M3=analytic(x,hx,stride,-3);
        Xi.put(0,quant(x));Xi.put(stride,quant(hx));Xi.r=2;Xi.finish();
    }
};
struct Grid{
    I v[6][13][13];
    P deriv(int a,int b,I ix,I it) const{
        assert(a>=0&&b>=0&&a+b<=3);
        P p;
        for(int k=0;k<6;k++)for(int i=a;i<=12;i++)for(int j=b;j<=12;j++){
            I x=v[k][i][j],r=4;int order=0;
            auto diff=[&](int n,I inv){
                // Bound the inherited error before centre truncation, in
                // the old units. The two terms include the cross product.
                I carry=add(up(r,add(inv,1)),up(magi(x),1));
                if(++order==3){
                    x=scale(mul<124>(x,inv),n);
                    constexpr I S=I(1)<<20;
                    carry=add(carry/S,carry%S!=0);
                }else x=scale(mul(x,inv),n);
                // One additional unit at the destination precision for
                // truncating x*inv, then the exact exponent multiplier.
                r=scale(add(1,carry),n);
            };
            for(int d=0;d<a;d++)diff(i-d,ix);
            for(int d=0;d<b;d++)diff(j-d,it);
#ifdef DERIV_TEST
            observe(this!=test_stream,a,b,k,i,j,x,r,v[k][i][j],ix,it);
#endif
            p.r=add(p.r,r);
            if(magi(x)<=1024)p.r=add(p.r,magi(x));else p.put(plane*k+stride*(i-a)+j-b,x);
        }
        p.finish();return p;
    }
};
struct Cell{
    const Strip &s;
    int l;
    A t,ht;
    P S,C,p,px,pt,pxx,ptt,pxt,Lx,Lt,qx,qt;
#ifdef WITH_Q
    P q;
#endif
    Cell(const Strip&s,int l):s(s),l(l){
        A a=s.angles[l],b=s.angles[l+1];t=(a+b)*pi()/22;ht=(b-a)*pi()/22;
        S=analytic(t,ht,1,10);C=analytic(t,ht,1,11);
        I it=quant(1/ht);
        int ix[13],idx[13];
        for(int i=0;i<13;i++){
            ix[i]=read1<int>();
            auto &r=rows[s.e+i];
            assert(ix[i]>=0&&ix[i]+1<int(r.angles.size()));
            assert(r.angles[ix[i]]<=s.angles[l]&&r.angles[ix[i]+1]>=s.angles[l+1]);
            int z=read1<int>();if(z==-1){z=tables.size();tables.push_back(matrix());}
            assert(z>=0&&z<int(tables.size()));idx[i]=z;
        }
        Grid g[2];
#ifdef DERIV_TEST
        test_stream=&g[0];
#endif
        for(int f=0;f<2;f++){
            I m[13][13][6]={};
            for(int i=0;i<13;i++){
                auto &T=tables[idx[i]];
                auto v=rows[s.e+i].values[f].data()+ix[i];
                for(int j=0;j<13;j++)for(int h=0;h<13;h++)for(int k=0;k<6;k++)
                    m[i][j][k]=add(m[i][j][k],mul<116>(T[j][h],v[h][k]));
            }
            for(int i=0;i<13;i++)for(int j=0;j<13;j++)for(int k=0;k<6;k++)
                assert(magi(m[i][j][k])<=64*U0);
            for(int i=0;i<13;i++)for(int j=0;j<13;j++)for(int k=0;k<6;k++){
                I x=0;
                for(int h=0;h<13;h++)x=add(x,mul<116>(s.X[i][h],m[h][j][k]));
                g[f].v[k][i][j]=x>>12;
            }
        }
        auto d=[&](int x,int t){return g[0].deriv(x,t,s.ix,it);};
        p=d(0,0);px=d(1,0);pt=d(0,1);pxx=d(2,0);ptt=d(0,2);pxt=d(1,1);
        Lx=d(3,0)+d(1,2);Lt=d(0,3)+d(2,1);
        qx=g[1].deriv(1,0,s.ix,it);qt=g[1].deriv(0,1,s.ix,it);
#ifdef WITH_Q
        q=g[1].deriv(0,0,s.ix,it);
#endif
    }
    array<P,2> residual()const{
        auto &M2=s.M2;P v=4*s.M3*S,L=pxx+ptt,z=M2*L+v;
        P big=(1<<20)*M2;P zx=big*Lx-2*(M2*L)-3*v,zt=big*Lt+4*s.M3*C;
        P t=2*s.Xi*s.M,w=s.E-s.M;
        P a=px+(w+t)*S,b=pt+(w-t)*C,zl=lam*z;
        P f1=qx-zt-zl*a,f2=qt+zx-zl*b;
        return {f1*C-f2*S,f1*S+f2*C};
    }
};
#include "near.hpp"
static double now(){return double(clock())/CLOCKS_PER_SEC;}
#ifndef BASE_NO_MAIN
int main(){
    fpg_main();
    assert(fesetround(FE_UPWARD)==0);
    volatile double a=1,b=0x1p-70;
    assert(a+b>1&&-a-b==-1);
    int start=read1<int>(),stop=read1<int>();read_header();make_leg();
    for(int e=start;e<stop;e++){
        double t=now();Strip s(e);Near near;double err=0,amp=0;size_t terms=0;
        for(int l=0;l<s.n;l++){
            Cell c(s,l);auto f=c.residual();
            for(auto &p:f){err=max(err,ub(p.r));amp=max(amp,ub(p.n));terms+=p.v.size();}
            if(s.rl.lo()<=1600)near.append(c,move(f));
        }
        if(!near.f.empty())near.run(s);
        printf("e%d n%d r%.6g err %.3g amp %.3g terms %zu time %.4g\n",e,s.n,s.rl.lo(),err,amp,terms,now()-t);fflush(stdout);
    }
    assert(read1<int>()==174123&&getchar()==EOF);
    bool full=start==0&&stop>=112&&ex(A(xnodes[112])).lo()>1600;
    for(int d=0;d<2;d++)total[d].report(d,full);
    fpg_check();
    puts(full?"INNER COMPLETE PASS":"INNER SAMPLE");
    rusage ru;getrusage(RUSAGE_SELF,&ru);
    printf("cpu %.3g peak %ld KiB\n",now(),ru.ru_maxrss);
}
#endif

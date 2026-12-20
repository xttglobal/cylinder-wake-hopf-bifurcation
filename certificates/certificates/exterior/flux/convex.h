// Fixed convex combination on the whole chart. For a given t the same
// six nonnegative Bernstein weights work at every node and on every cell.
static_assert(N==6);
constexpr int parts=6;
inline void squares(double* acc, int j,double wt,const T& v){
    // Coefficient i of t^j on t=2u-1 is the hypergeometric mean
    // of a product of j signs drawn without replacement from i plus.
    double q[6];
    q[0]=v.a[0]+v.a[2]+v.a[4];q[1]=v.a[1]+v.a[3]+v.a[5];
    q[2]=v.a[0]+.2*v.a[2]-.6*v.a[4];q[3]=.6*v.a[1]-.2*v.a[3]-v.a[5];
    q[4]=v.a[0]-.2*v.a[2]+.2*v.a[4];q[5]=.2*v.a[1]-.2*v.a[3]+v.a[5];
    double eps=v.r+3.e-15*v.sum()+1.e-287;
    for(int i=0;i<3;i++){
        double l=std::abs(q[2*i]-q[2*i+1])+eps,h=std::abs(q[2*i]+q[2*i+1])+eps;
        acc[i*5+j]+=wt*l*l;acc[(5-i)*5+j]+=wt*h*h;
    }
}

"""Small-argument scaled Bessel tables certified by convergent power series.
Centers are dyadic. Large arguments are handled in the evaluator.
"""
import gmpy2 as mp
import numpy as np
from ball import gauss
def scaled_table(n=15):
    Q=mp.mpq
    out=[]
    for power in range(1,5):
        for i in range(64):
            c=Q(129+2*i,2**(7-power))
            with mp.local_context(mp.context(),precision=384):
                Z=Q(mp.log(c/2))+Q(mp.const_euler())
                E=Q(mp.exp(c))
            # Rational central values.  Radius at most 1e-65 at the
            # constant terms, then propagated directly by the recurrence.
            term=Q(1);H=Q(0);a=-Z;d=-1/c
            for k in range(1,121):
                H+=Q(1,k);term*=c*c/(4*k*k)
                a+=term*(H-Z);d+=term*(2*k*(H-Z)-1)/c
            A=[E*a];B=[-E*d];R=[Q(1,10**65)]
            for j in range(n):
                A.append(c*(A[j]-B[j])/(j+1))
                B.append((c*(B[j]-A[j])-sum((-1)**(j-i)*B[i] for i in range(j+1)))/(j+1))
                R.append((2*c*R[j]+sum(R))/(j+1))
            def row(values):
                centers=[float(v) for v in values]
                assert all(abs(Q(t)-v)+r<Q(1,10**15) for t,v,r in zip(centers,values,R))
                return centers
            out.append([row(A),row(B)])
    return np.array(out)
def rules(n):
    x,w,_=gauss(n)
    def tab(z):
        m=z.m.astype(float)
        return np.array([m,1.00001*(np.abs(m-z.m).astype(float)+z.r)+1.e-30])
    return np.array([tab(x),tab(w)])
if __name__=='__main__':
    import sys
    n=int(sys.argv[1]);table=scaled_table()
    np.savez(sys.argv[2],bessel=table,gauss=rules(n))
    print(n,table.shape,np.max(abs(table)))

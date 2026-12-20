"""A row-wise rotated gradient to subtract from the constant lift stress.

Each potential is a vector in the moving polar frame. Radial Bernstein
coefficient number five is zero at r=2. Coefficients are multiples of 1/16
and are arbitrary witnesses. Their choice needs no approximation claim.
"""
from math import comb
import numpy as np
import gmpy2
import ball as bl
from ball import B,LD
from strip import hull

K0=[[[0, -105, 167, 10, -4, -3], [47, -112, 48, 30, 1, -3]],
 [[0, -102, 205, 5, -6, -2], [42, -111, 90, 29, -4, -2]],
 [[0, -95, 220, 66, -1, -8], [231, -213, -177, 159, 50, -3]],
 [[0, -37, -11, 3, 2, 2], [56, 58, 40, -117, -16, 18]],
 [[0, -2, 7, -14, -11, -1], [-12, 8, 62, -16, -18, -6]]]
K1=[[[-81, -105, -205, -2, 6, 2], [0, 111, 105, 28, -2, -2]],
 [[-116, -102, -242, 3, 7, 2], [0, 109, 127, 29, -4, -1]],
 [[-201, -91, -268, -58, 6, 8], [0, 221, -50, 159, 33, -6]],
 [[5, -40, -10, -8, -4, 0], [0, -64, 38, -76, 1, 16]],
 [[7, -2, -2, 14, 8, 0], [0, -8, 32, -24, -15, -3]]]

def correction(x,lo,hi):
    angle=hull(lo,hi)
    freq=np.arange(6,dtype=LD)
    t=angle[None,:]*freq[:,None]
    s=bl.fun(gmpy2.sin,t,1)
    c=bl.fun(gmpy2.cos,t,1)
    logr=hull(x[:-1],x[1:])
    invr=bl.expb(-logr)
    u=bl.expb(logr)-LD(1)
    v=LD(1)-u
    def bern(n):
        out=[]
        for i in range(n+1):
            a=B(LD(comb(n,i)))
            for j in range(n):a=a*(u if j<i else v)
            out.append(a)
        return bl.stack(out,1)
    T=bern(5)[:,:5]*invr[:,None]
    S=bern(4)*LD(5)
    for k,K in enumerate((K0,K1)):
        a,b=np.array(K,dtype=LD).transpose(1,0,2)/LD(16)
        d=lambda x:B(np.diff(np.vstack((x,np.zeros(6,LD))),axis=0))
        if k==0:
            rr=B(a*freq-b)@c
            tr=B(a-b*freq)@s
            rt=d(a)@s
            tt=d(b)@c
        else:
            rr=B(-a*freq-b)@s
            tr=B(a+b*freq)@c
            rt=d(a)@c
            tt=d(b)@s
        yield (T@rr+S@tt,-(S@rt),T@tr)

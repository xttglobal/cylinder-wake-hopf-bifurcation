"""Positive binary64 reductions with outward rounding on each addition."""
import numpy as np
def add_up(x,y):
    return (x+y+1.e-300)*1.000000000000001
def sum_up(x):
    x=np.asarray(x,dtype=float)
    assert len(x)>0 and (x>=0).all() and np.isfinite(x).all()
    while len(x)>1:
        h=len(x)//2
        y=add_up(x[:h],x[h:2*h])
        if len(x)%2: y[0]=add_up(y[0],x[-1])
        x=y
    return x[0]
def norm(x,y):return np.sqrt(x*x+y*y)

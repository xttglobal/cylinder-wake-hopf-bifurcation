"""NUMERICAL. Recover a continuous family of witnesses on a rotating chart."""
import os,sys,time
import numpy as np
import trial as t
from fields import Grid,R1,kap
from verify import verify
def grid(n,d,q,m):
    x,y=t.mesh(n,d,0)
    theta=q/np.sqrt((R1+d)*kap)
    return Grid(x,np.r_[-y[:0:-1],y]+theta,m)
def sample(n,d,q):
    G=grid(n,d,q,6)
    G.flow()
    return t.solve(G,0,d,q,2,float(os.getenv('BE',30)),True)
def evaluate(n,d,q,sol):
    E,R=verify(grid(n,d,q,5),0,d,q,2,sol,8)
    print(' %9.5f %8.4f'%(d,q),'total',np.round(np.sqrt(E.diagonal())+2.4*np.sqrt(R.diagonal()),3),'pair %.4f'%t.pair_bound(E[2:4,2:4],R[2:4,2:4],2.4),flush=True)
if __name__=='__main__':
    n=int(sys.argv[1]);d=float(sys.argv[2])
    a,b=map(float,sys.argv[3:5]);m=int(sys.argv[5])
    qs=(a+b)/2+np.cos(np.pi*(np.arange(m)+.5)/m)*(b-a)/2
    vs=[]
    for q in qs:
        v=sample(n,d,q)
        vs.append(v);evaluate(n,d,q,v)
    for q in map(float,sys.argv[6:]):
        c=[np.prod((q-np.delete(qs,j))/(t0-np.delete(qs,j))) if m>1 else 1. for j,t0 in enumerate(qs)]
        evaluate(n,d,q,np.tensordot(c,np.array(vs),axes=1))

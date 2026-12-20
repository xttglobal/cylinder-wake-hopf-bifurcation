"""Trials for the potentials shared between target sectors."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fields import Grid,R1
from trial import mesh
from scan import Family
from bundle import primitive
from powers import evaluate
import numpy as np,sys,time,resource,os
def data(g,row,m):
    nx=(g.r[:,0]<1600).sum();nl=(g.r[:,0]<2).sum()
    r=g.r[:nx];c,s=g.C,g.S
    b=(r[...,None]/1600)**m*np.exp(-1j*g.y[:,None]*m)
    if row:b=1j*b
    a=np.stack([b.real,b.imag])
    t=np.stack([s,-c]);n=np.stack([c,s])
    r=g.r[:nl];z=r-1
    chi=(1-z)**3*(1+3*z+6*z*z)
    cp=-30*z*z*(1-z)**2;cpp=60*z*(1-z)*(2*z-1)
    u=a[:,:nl];T=t[:,None,:,None];N=n[:,None,:,None]
    psi=r[...,None]*(T*u).sum(0)/(m+1)
    L=chi[...,None]*u+cp[...,None]*T*psi
    X=chi[...,None]*u*m+(r*cp)[...,None]*u+T*psi*((r*cpp)[...,None]+cp[...,None]*(m+1))
    Y=chi[...,None]*np.stack([u[1],-u[0]])*m+cp[...,None]*(N*psi+T*r[...,None]*(N*u).sum(0))
    a[:,:nl]-=L
    return (m,a,L,(X[0],Y[0],X[1],Y[1]))
def proposal(g,g9,F,row,m):
    a=data(g,row,m)
    v,e,h=F.columns(a)
    print('trial',row,m,'price',(np.sqrt(e.diagonal())+2.4*np.sqrt(abs(h.diagonal()))).round(3),flush=True)
    u=-evaluate(g9,v)
    a=data(g9,row,m)[1]
    u[:,:a.shape[1]]+=a
    D=np.einsum('ijxy,ixyk->jxyk',np.asarray(g9.f).reshape(2,2,len(g9.x),len(g9.y)),u)
    return primitive(g9,v,D)
def simple(n):
    x,y=mesh(n,1,0)
    # No moving edge. Keep the wake resolution and thin near-wall sectors.
    r=np.log(1600);b=np.log(6400)
    x=np.unique(np.r_[x[(abs(x-r)>.001)|(x==r)],r-.001,r+.001])
    y=np.unique(np.r_[y[(y==0)|(y>=.0002)],.0002])
    return x,y

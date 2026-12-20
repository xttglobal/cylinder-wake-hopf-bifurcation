"""Paired stress test for the second harmonic. See Section 15."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
from fractions import Fraction as Q
import hashlib
import math
import resource
import time
from types import SimpleNamespace

import numpy as np

import cert2
import fem
import jetcheck
import major
import meshcert
import response2
import shared
import twomesh
from localize import lc, H0, modulus
from pairing import lam, s0, G
from sharpcheck import BASE

KAP = response2.KAP
omega = Q('8.55605483')
eps = 1e-12
up = Q('1.0000001')


class Poly:
    """Exact polynomial represented by samples with pointwise error."""
    def __init__(self, value, error):
        self.v = value
        self.e = error

    def __add__(self, other):
        return Poly(self.v+other.v,self.e+other.e+eps*(abs(self.v)+abs(other.v)))

    def __mul__(self, other):
        a,b = self.v, other.v
        return Poly(a*b, self.e*(abs(b)+other.e)+other.e*abs(a)+eps*abs(a)*abs(b))


class Samples(jetcheck.Eval):
    def __init__(self, F, A, R):
        self.F,self.A,self.R = F,A,R
        assert A.shape == (12,F.nx,F.nt,11,11) and R.shape == A.shape[:3]
        assert np.max(abs(A)) < 1e9 and np.max(R) < 1e7 and np.min(R) >= 0
        self.n = n = 25
        z,w,self.qerr = cert2.quad(n)
        assert self.qerr < 1e-10 and w.min() > .005
        self.w = np.sqrt(w[:,None]*w)
        self.P = major.legt(z,14)
        self.L = (self.P*w[:,None]*(2*np.arange(15)+1)).T
        p,q = cert2.shapes(7)
        self.b = major.shape(p,z,3)
        self.c = major.shape(q,z,2)
        self.k = math.sqrt(KAP)
        self.lam = float(lam)
        self.fields = []

    def strip(self, i):
        super().strip(i)
        self.fields = [(u, s, r+eps*s+1e-150)
                       for u,s,r in zip(self.f,self.s,self.R[:,i])]
        # Degree-ten Taylor approximant to exp(-2x). The stored samples
        # are evaluations of the squared surrogate for exp(-x).
        a,s,t = self.fields[0]
        assert self.F.hx[i] < .11
        self.fields.append((a*a, 2*s*s, 4*t*(s+t)+eps*s*s))
        return self

    def poly(self, c, k=0, mag=None):
        b = c.reshape(self.F.nt,8-k,8-k)
        m = abs(b) if mag is None else mag
        x,t = self.x[k],self.t[k]
        def get(i,j):
            u,v = x[:,i].swapaxes(-1,-2),t[:,j]
            return Poly(u@b@v,eps*(abs(u)@m@abs(v))+1e-150)
        return get

    def norm(self,v):
        return np.sqrt(np.sum(abs(self.W[0]*v)**2,axis=(-1,-2)))

    def row(self, terms):
        y,e = 0.,np.zeros(self.F.nt)
        for w,j,f in terms:
            if j is None:
                y = y+w*f.v
                e = e+abs(w)*self.norm(f.e+eps*abs(f.v))
            else:
                a,s,tau = self.fields[j]
                y = y+w*a*f.v
                e = e+abs(w)*(s*self.norm(f.e)+tau*self.norm(abs(f.v)+f.e))
        return self.W[0]*y,e

    def features(self, rows):
        y,e = zip(*(self.row(r) for r in rows))
        return np.stack(y).ravel(),np.linalg.norm(e)

    def sources(self,p,z):
        # b/λ and l in the order of the stress components.
        x,y = p(1,0),p(0,1)
        a,b = z(1,0),z(0,1)
        lp = p(2,0)+p(0,2)
        h = 1/math.sqrt(2)
        w = h/self.k
        return ([[],[(-w/4,12,lp*y)],[(w/4,12,lp*x)]],
                [[(h,0,y*a),(-h,0,x*b)],[(-w,12,lp*b)],[(w,12,lp*a)]])

    def trial(self, u, adj):
        c = u[self.gm]
        d,h,g = self.poly(c[:,:64]),self.poly(c[:,64:113],1),self.poly(c[:,113:],1)
        dx,dt = d(1,0),d(0,1)
        xx,xt,tt = d(2,0),d(1,1),d(0,2)
        lap = xx+tt
        k = self.k
        nu = (-2j if adj else 2j)*float(omega)
        V = [[(1,0,lap)],[(k,None,dx)],[(k,None,dt)]]
        A = [[(1,0,lap),(1,1,h(0,0))],
             [(1/k,None,h(1,0)),(-1/k,None,g(0,1)),(nu/k,None,dx)],
             [(1/k,None,h(0,1)),(1/k,None,g(1,0)),(nu/k,None,dt)]]
        def drift(j):
            if adj:
                return [[(1,j+6,dx),(-1,j+5,dt)],[(-1/k,j+4,dt)],[(1/k,j+4,dx)]]
            return [[],[(1/k,j+3,lap),(1/k,j+4,dt)],
                    [(-1/k,j+2,lap),(-1/k,j+4,dx)]]
        if adj:
            pair = [(2*(xt.v-dt.v),2*self.norm(xt.e+dt.e+eps*(abs(xt.v)+abs(dt.v)))),
                    (tt.v-xx.v+2*dx.v,self.norm(tt.e+xx.e+2*dx.e+
                        eps*(abs(tt.v)+abs(xx.v)+2*abs(dx.v))))]
        else:
            pair = [(dx.v,self.norm(dx.e)),(dt.v,self.norm(dt.e))]
        # q=25 has minimal weight above .005. Double the error argument.
        sp,m = self.weights([(v[None],2*e[None]) for v,e in pair],adj)
        return self.features(V), A, drift(0), drift(5), sp[0], m[0]

    def pencil(self, rhs, u, adj):
        # Coefficients in λ−λ*. No change of ω here.
        V,A,U,W,sp,m = self.trial(u,adj)
        l,s,r = self.lam,float(s0),1/float(H0)
        def combine(*terms):
            return self.features([[(w*c,j,f) for w,L in terms for c,j,f in L[i]]
                                  for i in range(3)])
        R = [combine((1 if adj else l,rhs),(-1,A),(-l,U),(-l*s,W)),
             combine((0 if adj else 1,rhs),(-1,U),(-s-l*r,W)),
             combine((-r,W))]
        return V, R, sp, m


def evaluate(base,primal,adjoint,sample=False):
    start = time.monotonic()
    with open(base,'rb') as z:
        assert hashlib.sha256(z.read()).hexdigest() == BASE
    C = shared.check(base)
    bx,bt,(p,pa) = twomesh.fixed(False)
    _,_,(z,za) = twomesh.fixed(True)
    edge = 300
    f = SimpleNamespace(nx=edge,nt=len(bt)-1,par='o',p=7)
    fem.Fem.number(f)
    def trial(path, adj):
        with np.load(path) as data:
            assert np.array_equal(data['bx'],bx[:edge+1])
            assert np.array_equal(data['bt'],bt)
            assert data['p']==7 and data['adj']==adj and data['kap']==KAP
            x = data['x']
        assert x.dtype == np.complex128 and x.shape == (f.N+1,)
        assert x[-1]==0 and abs(x).max()<1e10
        return x,hashlib.sha256(x.tobytes()).hexdigest()
    x,ph = trial(primal,False)
    y,dh = trial(adjoint,True)
    print('trials',ph,dh)
    assert bx[edge]<7 and Q(KAP)>Q('.373')**2
    f.nx = len(bx)-1
    f.bx,f.bt,f.hx,f.ht = bx,bt,np.diff(bx),np.diff(bt)
    assert (f.nx,f.nt)==(536,49)
    els = [0,40,100,edge-1,edge,f.nx-1] if sample else None
    A,R = meshcert.surrogates(C,bx,bt,mode=True,els=els)
    E = Samples(f,A,R)
    print('mesh',time.monotonic()-start)
    n2,e2 = np.zeros((2,10))
    mass = np.zeros(2)
    inn = np.zeros(3)
    pairs = [(0,3),(2,1)]+[(4+j,1) for j in range(3)]+[(0,7+j) for j in range(3)]
    J = np.zeros(len(pairs),complex)
    for i in (els if sample else range(f.nx)):
        E.strip(i)
        b,l = E.sources(E.poly(p[i],mag=pa[i]),E.poly(z[i],mag=za[i]))
        B,L = E.features(b),E.features(l)
        if i<edge:
            h,r,sp,m = E.pencil(b,x,False)
            d,q,s,n = E.pencil(l,y,True)
            for j,(u,_) in enumerate((h,d)):
                mass[j] += np.linalg.norm(u.reshape(3,-1)[1:])**2
            c = .5*f.hx[i]*E.xmax
            inn[0] += c*sp.max()**2
            inn[1] += c*s.max()**2
            inn[2] += np.sqrt(c)*np.linalg.norm(np.minimum(sp*n,s*m))
        else:
            zero = (np.zeros_like(B[0]),0.)
            h = d = zero
            r = [(E.lam*B[0],E.lam*(B[1]+eps*np.linalg.norm(B[0]))),B,zero]
            q = [L,zero,zero]
        fields = [h,d,B,L,*r,*q]
        for j,(v,err) in enumerate(fields):
            n2[j] += np.linalg.norm(v)**2
            e2[j] += err**2
        for j,(u,v) in enumerate(pairs):
            J[j] += np.vdot(fields[v][0],fields[u][0])
    inn[:2] = np.sqrt(inn[:2])
    data = dict(n=np.sqrt(n2),e=np.sqrt(e2),mass=np.sqrt(mass),inn=inn,J=J,
                pairs=pairs,ph=ph,dh=dh)
    for k in ('n','e','mass','inn','J'):
        print(k,data[k])
    print('peak GiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20,
          'seconds',time.monotonic()-start)
    if not sample:
        return data


def bounds(data, control=False):
    import pairing
    dl = max(lam-Q('23.463916'),Q('23.464021')-lam)
    dw = max(omega-Q('8.556028'),Q('8.556081')-omega)
    assert abs(s0)+dl/H0 < pairing.S
    k = Q('.373')
    assert Q(KAP)>k*k
    rates = [1,dl,dl**2]
    floor = Q('1e-120')
    def positive(v):
        q = Q(float(v))
        assert 0 <= q < 1000
        return up*q+floor
    n,e = [[positive(x) for x in data[s]] for s in ('n','e')]
    a = [x+y for x,y in zip(n,e)]
    h,d = a[:2]
    mh,md = [(positive(x)+e[i])/k for i,x in enumerate(data['mass'])]
    th,td,mix = map(positive,data['inn'])
    G1 = Q('23.49')*G
    G2 = Q('1.0011')*Q('.000025')*(pairing.S*H0/Q('.04'))**2
    rh = sum(x*y for x,y in zip(a[4:7],rates))+2*dw*mh/k+G1*th+G2*mh
    rd = sum(x*y for x,y in zip(a[7:10],rates))+(2*dw*md+G1*td+G2*d)/k
    print('V',float(h),float(d),'mass',float(mh),float(md))
    print('residual',float(rh),float(rd))
    assert np.array_equal(data['pairs'],[(0,3),(2,1),(4,1),(5,1),(6,1),(0,7),(0,8),(0,9)])
    charges = [up*(n[i]*e[j]+e[i]*(n[j]+e[j])+Q('1e-8')*n[i]*n[j])+floor
               for i,j in data['pairs']]
    def dot(terms):
        v = data['J']
        x,y = [sum(w*Q(float(getattr(v[j],c))) for w,j in terms) for c in ('real','imag')]
        r = sum(abs(w)*charges[j] for w,j in terms)
        return x,y,r
    left = [dot([(1,0),(1,2)]),dot([(1,3)]),dot([(1,4)])]
    right = [dot([(-lam if control else lam,1),(1,5)]),dot([(1,1),(1,6)]),dot([(1,7)])]
    for j,((x,y,r),(u,v,s)) in enumerate(zip(left,right)):
        gap = pairing.norm(x-u,y-v)
        print('order',j,float(x),float(y),'gap',float(gap),'tolerance',float(r+s))
        if control:
            assert j==0 and gap>Q('3.48e-7')>r+s
            return
        assert gap < r+s
    x,y,r = left[0]
    r += sum(t*(pairing.norm(u,v)+s) for t,(u,v,s) in zip(rates[1:],left[1:]))
    r += 2*dw*mh*md+G1*mix+G2*mh*d
    err = Q('1.0011')/Q('.0733')*rh*rd
    print('pencil error',float(r),'quadratic',float(err),'total',float(r+err))
    c,f = Q('-5.024e-8'),Q('-1.67052e-7')
    radius = Q('3.922e-9')
    assert pairing.norm(x-c,y-f)+r+err < radius
    assert rh<Q('3.613e-5') and rd<Q('6.472e-6')
    assert h<Q('.040986') and d<Q('.001249')
    assert mh<Q('.034541') and md<Q('.000389')
    a,b = pairing.D0
    mag = pairing.norm(a,b)
    assert -Q('5.846e-8')*(mag-Q('1e-25')) < c*a+f*b < -Q('5.845e-8')*mag
    print('centre, rotated centre, radius',float(c),float(f),float((c*a+f*b)/mag),float(radius))
    return x,y,r+err,rh,rd


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('base',nargs='?')
    p.add_argument('primal',nargs='?')
    p.add_argument('adjoint',nargs='?')
    p.add_argument('--sample',action='store_true')
    p.add_argument('--out',default='runs/doubleC_data.npz')
    args = p.parse_args()
    if args.base is None:
        with np.load(args.out) as data:
            bounds(data)
            bounds(data,True)
    else:
        data = evaluate(args.base,args.primal,args.adjoint,args.sample)
        if data is not None:
            np.savez(args.out,**data)
            bounds(data)
            bounds(data,True)

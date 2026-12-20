"""Outward comparison of the two weak residuals. See Section 15."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from math import isqrt
import argparse
from pathlib import Path

def root(x):
    assert x>=0
    return Q(isqrt(int(x*10**72))+1,10**36)

def hypot(x,y):
    return root(x*x+y*y)

def load(log,adj,bad=False):
    n=1 if bad else (669 if adj else 542)
    lines=Path(log).read_text().splitlines()
    i=lines.index(f'adj {int(adj)} count {n}')+1
    out=[]
    value=err=0
    for j in range(9):
        row=lines[i+j].split()
        assert int(row[0])==j and len(row)==21
        m=list(map(Q,row[1::2]))
        e=[Q(a)*Q('1.0000002')+abs(b)*Q('2e-15')+Q('1e-200') for a,b in zip(row[2::2],m)]
        assert min(e)>0
        value+=m[7]
        err+=e[7]
        out.append([a+b for a,b in zip(m,e)])
    assert out[0][0]<Q('1e-5' if adj==3 else '1e-10'), 'wall-sector curl residual'
    return out,value,err

def norm(a,i):
    return root(sum(t[i] for t in a))

def dual(a,local):
    return norm(a,0)*(root(2) if local else 1)+hypot(norm(a,2),sum(t[3] for t in a))

def endpoints(log):
    lines=Path(log).read_text().splitlines()
    def one(prefix):
        a=[l.split() for l in lines if l.startswith(prefix)]
        assert len(a)==1
        return a[0]
    assert Q(one('transport ')[1])<Q('2.969e-8')
    for r,cap in [('1600','.01330'),('6400','.00492')]:
        a=one('r '+r)
        assert len(a)==9 and max(map(Q,a[4:]))<Q(cap)
    assert Q(one('wall ')[1])<Q('.000014')
    a=one('tails ')
    assert int(a[1])==3577 and len(a)==10
    for x,y in zip(a[3::2],('5.5e-5','3e-16','2.81e-12','2e-13')):
        assert Q(x)<Q(y)
    a=one('collar ')
    assert len(a)==13
    for x,y in zip(a[2::2],('.762','.006','.00420','.00110','6.48e-6','8.89e-7')):
        assert Q(x)<Q(y)

def solve(primal,adjoint,ends,limit,imag=None,ring=None):
    endpoints(ends)
    b,_,_=load(primal,False)
    h,val,err=load(adjoint,2 if imag else 1)
    if imag:
        price=[l.split() for l in Path(imag).read_text().splitlines() if l.startswith('transport ')]
        assert len(price)==1 and Q(price[0][1])<Q('1.251e-7')
    lam,k,ma,m,theta=map(Q,('23.49','1.631','.0134','.0051','.000142'))
    if ring:
        rows=Path(ring).read_text().splitlines()
        assert len(rows)==6
        for i,line in enumerate(rows[:5]):
            z=line.split()
            assert z[:2]==['row',str(i)] and 0<Q(z[7])<Q('.00528')
        line=rows[5].split()
        assert line[:2]==['signed','61'] and len(line)==5
        for price,maximal in zip(line[2:],('.1443','.00067799','.00047093')):
            assert 0<Q(price)<Q(maximal)
        ma=Q('.00534')
    g=Q('4.2e-9')
    assert 2*Q('3.12e-7')/Q('.0044')<theta
    assert (1+theta)*Q('.00528' if ring else '.01330')+Q('.000056')<ma
    assert Q('.00492')+Q('.000056')<m
    # Collar. Cauchy on the two disjoint supports for the weighted price.
    rho=dual(b,False)+hypot(Q('.006'),Q('.00420'))
    rw=Q('.762')**2
    if ring:
        rho=norm(b,0)+hypot(hypot(norm(b,2),Q('.00067799')),sum(t[3] for t in b)+Q('.00047093'))
        rw=Q('.1443')**2
    oc=Q('.18')*Q('.000014')
    r=[1,3,4,10,30,100,300,700,1280]
    for i in range(8):
        R=Q(r[i+1])+Q('.00001')
        # Upper bound for 1+log(r_max) and for 1+log(r_max+delta)
        # by summing terms of exp(y-1), all positive.
        y=Q(['2.1','2.4','3.31','4.41','5.61','6.71','7.56','8.16'][i])
        def checkexp(y,r):
            z=1
            for j in range(50,0,-1):
                z=1+z*(y-1)/j
            assert z>r
        checkexp(y,R)
        rw+=4*y*y*b[i][1]
        if i:
            d=Q('.99999')*min(r[i]-2,1600-r[i+1],Q('.6')*r[i+1])
            assert R+d<1600 and r[i]-Q('.00001')>=d+2
            checkexp(y+Q('.48'),R+d)
            fac=4/d+root(4/d**2+2*lam/d) if ring else 10/d+root(3*lam/d)
            oc+=Q('.36')*fac*(R+d)*(y+Q('.48'))*root(b[i][0])
    rw=root(rw)
    # Collar squared curl, velocity and fourth power of L4.
    b[8][4:7]=[Q(a)**2 for a in ('.00110','6.48e-6','8.89e-7')]
    # Integrate the divergence of (m.grad)m on r<1600.
    nc=norm(b,4)
    nm=root(nc**2+Q('6.284')*1600*Q('.00036')*Q('.00006'))
    L4m,L4h=root(norm(b,6)),root(norm(h,6))
    print('rho rw oc grad L4m L4h',*map(float,(rho,rw,oc,nm,L4m,L4h)))
    q=Q('.77')
    C=1/(1-q*(1+theta))
    assert C>0
    E,M=Q('.050'),Q('4.40')
    if ring: E,M=Q('.019'),Q('1.85')
    P=M+m
    A=C*(ma+theta*M)
    B=Q('.00169')*P+Q('.06252')*A+rho+2*lam*k*k*1600*g*(E+nm)
    En=2*B+Q('.00085')*P+Q('.02842')*A
    Mn=C*(Q('24.25')*B+Q('.03')*P+Q('.9')*A+q*ma+Q('.18')*rw+oc
          +2*lam*k*40*Q('805.6')*g*(E+nm))
    print('E M images',float(En),float(Mn))
    assert En<E and Mn<M
    # m and the error v in the dual residual.
    trial=sum(root(a[0]*z[4])+root(a[1]*z[5]) for a,z in zip(h,b))
    residual=dual(h,True)*E
    steady=lam*((nc+root(2)*E)*k*40+root(2)*(L4m+k*40*E))*g*L4h
    transport=Q('1.251e-7' if imag else '2.969e-8')
    exterior=(transport+Q('3.01e-12'))*(M+Q('.01330'))+Q('1.21e-15' if imag else '3.1e-16')
    print('trial residual steady exterior',*map(float,(trial,residual,steady,exterior)))
    centre=Q('-6.2822e-6' if imag else '1.74215e-6')
    bound=abs(val-centre)+err+trial+residual+steady+exterior
    print('f(H) midpoint radius, scalar error',float(val),float(err),float(bound))
    if ring:
        assert L4m<Q('.04793') and L4h<Q('.000265')
        assert dual(h,True)<Q('5.174e-5' if imag else '2.527e-6')
        print('dual residual per energy',float(dual(h,True)))
        assert rho<Q('.003290') and rw<Q('.19373') and oc<Q('.10585') and nm<Q('.14381')
        assert bound<Q('1.354697e-6' if imag else '1.19703e-7')
        assert En<Q('.018439913') and Mn<Q('1.827681')
    assert bound<Q(limit)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('primal')
    p.add_argument('adjoint')
    p.add_argument('ends')
    p.add_argument('--ring')
    p.add_argument('--limit')
    p.add_argument('--imag',help='transport log with -DIMAGINARY')
    p.add_argument('--damage',choices=['primal','adjoint'])
    args=p.parse_args()
    assert __debug__
    if args.damage:
        a=args.damage=='adjoint'
        load(args.adjoint if a else args.primal,2 if args.imag and a else a,True)
    if args.ring and not args.limit:args.limit="1.36e-6" if args.imag else "1.2e-7"
    limit=args.limit or ('3.3e-6' if args.imag else '2.8e-7')
    solve(args.primal,args.adjoint,args.ends,limit,args.imag,args.ring)

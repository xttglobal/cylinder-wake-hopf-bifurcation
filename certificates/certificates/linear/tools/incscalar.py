"""Rational prices of the changed mean solve, Section 15."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
from math import factorial
from pathlib import Path
from fractions import Fraction as Q
from meanscalar import root,hypot

lam=Q('23.49')
lo=Q('23.44')
g=Q('4.2e-9')
k=Q('1.631')*40
q=Q('.77')
theta=Q('.000142')
DR=Q('.36')
D4=Q('805.6')
rt=root(2)
def say(tag,*values):
    print(tag,*('%.9g'%float(x) for x in values))

def load(log,code):
    rows=Path(log).read_text().splitlines()
    i=rows.index(f'incident {code} rows 669 cells 269576 tail 3577')
    vals=[]
    for j in range(10):
        r=rows[i+1+j].split()
        assert int(r[0])==j and len(r) in (12,13)
        vals.append([Q(x) for x in r[1:]])
        assert min(vals[-1])>0
    return vals

def norm(b,j):return root(sum(x[j]**2 for x in b))
def largest(b,j):return max(x[j] for x in b)

def incident(b):
    # Omitted part of the multiplier on t <= T, Section 15.
    def cube(x):
        assert x>0
        a,c=0,10**25
        while c-a>1:
            mid=(a+c)//2
            if Q(mid,10**24)**3>x: c=mid
            else: a=mid
        u=Q(c,10**24)
        assert u**3>x
        return u
    P=Q('3.141593')
    n=1599
    price=Q('.0021')+Q('.26')*(
        Q('.230')*cube(2*P/n)+Q('3.42')*cube(4*P*root(1/(2*lo*n))/(3*n))+
        Q('1.94')*cube(root(P**3/(Q('1.5')*lo))*4/(3*lo*n)+root(P**3/(3*lo))/n))
    assert price<Q('.06903')<Q('.08')
    say('omitted multiplier price',price)
    v,w,L,H,J=map(Q,('.052','.00016','.040','1.01','.255'))
    r=Q('.1461')
    assert r*r*2*lo>1
    A,B,C=map(Q,('1.62','1.6','4.4'))
    pi=Q('3.14159')
    h=6
    assert root(11*A*A/(4*(Q('8.58'))))+Q('.08')<H and Q('8.58')**2<pi*lo
    low=A*r*root(Q(h,80))
    j=low*(1+rt/h)+B*r*root(Q(2,40*h))+2*v/lo+C*root(Q(1,40*h))/lo
    s=Q('5.59')
    assert sum(s**i/factorial(i) for i in range(30))>Q(1600,h)
    j+=r*hypot(A*root((Q('.25')+s)/(pi*40)),v)+Q('.08')
    assert j<J
    t=v+w
    u=2*w+lam*H
    kap=2*v+lam*Q('.26')*L+2*w*t+lam*(v*J+w*H)+u*t*t/(1-t)
    assert kap<Q('.732')
    # d3 >= ||delta||_3, d24sq >= ||delta||_{12/5}^2
    d3=Q('.000071' if tight else '.000128')
    d24sq=Q('1.32e-8' if tight else '4.25e-8')
    assert d3**3>=d*d4**2 and d24sq**3>=d**4*d4**2
    p2=norm(b[8:],0)
    p4=root(root(sum(x[1]**4 for x in b[8:])))
    S12=lam*rt/2*(p2*d3+d24sq/2)
    S2=lam*rt/2*(p4*d4+d4*d4/2)
    f=Q('.26')*S12
    e=S2/lo
    a1=(f+u*e/(1-t))/(1-kap)
    a2=(e+t*a1)/(1-t)
    A=hypot(a1,a2)
    # Trace-free symmetric Fourier rows, pressure as well
    G=S2*rt/2+lam*hypot(v,w)*A
    say('kappa, S6/5 S2 A G',kap,S12,S2,A,G)
    amax,gmax=map(Q,("2.5e-7","3.2e-7") if tight else ("7e-7","9e-7"))
    assert A<amax and G<gmax
    if tight:
        G0test=S2*rt/2+lam*hypot(v,w)*amax
        say('G with A0',G0test)
        assert G0test<Q('3.19474e-7')<=gmax
    return amax,gmax

def box(b,A,G,weighted):
    C=Q('4.75')*A
    F=G+Q('16.4')*A
    # Dual energy. Use the norm of one row of the symmetric trace-free stress.
    p=largest(b[:8],2)
    sw=largest(b[:9],9)
    ag=G+F
    v4=root((A+C)*ag*Q('.565'))
    rho=lam/2*p*d+F+lam*C+lam*(sw*(A+C)+Q('.053')*A+k*g*v4)
    say('dual rho, lift L2 grad',rho,C,F)
    # Compact mode stress. On the first eight sectors take a volume term.
    left=[1,3,4,10,30,100,300,700,1280]
    y=list(map(Q,['2.1','2.4','3.31','4.41','5.61','6.71','7.56','8.16','8.38']))
    eps=Q('.00001')
    oc=DR*lam/2*(largest(b[:8],4)*d+largest(b[:8],5)*a+2*y[7]*b[7][2]*d)
    fac=[]
    for i in range(7,8):
        R=left[i+1]+eps
        h=Q('.99999')*min(left[i]-2,1600-left[i+1],Q('.6')*left[i+1])
        assert R+h<1600 and left[i]-eps>=h+2
        L=(R+h)*(y[i]+Q('.48'))
        fac.append(DR*L*(6/h+root(4/h**2+2*lam/h))*b[i][2])
    oc+=rt*lam/2*d*norm([[x] for x in fac],0)
    say('compact cross observation',oc)
    # Commutator of the stream cutoff with free Oseen, wall contribution
    reg=Q('1.875')*(2*G+G+G+lam*A)+(8+2*lam)*A+12*A+(68+6*lam)*2*A
    oc+=DR*Q('3.4')*reg+D4*lam/2*d4*a
    # True disturbance times a-c, and reflected W times a.
    aa=root(Q('.565')*A*G)
    weight=max(b[i][9]*(left[i+1]+eps)*y[i] for i in range(8))
    weight=max(weight,b[8][9]*1600*y[8])
    term=DR*(weight*G+Q('3.4')*sw*F)
    term+=DR*weighted*(A+C)
    term+=D4*g*(k*ag+rt*v4)
    term+=DR*1600*y[8]*Q('.053')*G+D4*2*aa
    oc+=lam*term
    say('observation total',oc)
    c=1/(1-q*(1+theta))
    def image(E,M):
        r=c*theta*M
        z=Q('.00169')*M+Q('.06252')*r+rho+2*lam*k*k*g*E
        e=2*z+Q('.00085')*M+Q('.02842')*r
        m=c*(Q('24.25')*z+Q('.03')*M+Q('.9')*r+oc+2*lam*k*D4*g*E)
        return e,m
    E,M,total=map(Q,('.00259','.44','.0026') if tight else ('.0059','1','.006'))
    x,y=image(E,M)
    say('image E M, box E M, total E',x,y,E,M,E+ag)
    assert x<E and y<M
    if tight:
        assert rho<Q('.00029624') and oc<Q('.04231')
        assert x<Q('.002500') and y<Q('.35432')
    assert E+ag<total
    return total,M

def price(b,imag,A,G,E,M):
    p=norm(b[:9],6)
    h=norm(b[:9],7)
    # exterior H bounds below are common to both phases
    fixed=lam/2*(p*d+h*d4*d4/2+Q('.01')/1600*(b[9][0]*d+d*d/2))
    dual,transport=map(Q,('5.174e-5','1.26e-7') if imag else ('2.527e-6','3e-8'))
    steady=lam*g*Q('.000265')*2*rt*k*E
    outer=(transport+Q('3.01e-12'))*M
    trace=root(2*A*G)
    # fixed output in the exterior and the incident transport
    out_inc=2*b[9][2]*(Q('5.8e-6')*A+Q('.00003157')*trace)
    out_inc+=lam*Q('.053')*(Q('.01')*A+2*Q('.00001')*101*trace)
    val=fixed+dual*E+steady+outer+out_inc+Q('1e-15')
    say('scalar fixed, dual, outer, incident, total',fixed,dual*E,outer,out_inc,val)
    return val

def compare(real,imag,weighted):
    A,G=incident(real)
    E,M=box(real,A,G,weighted)
    x=price(real,False,A,G,E,M)
    y=price(imag,True,A,G,E,M)
    H=hypot(G,Q('.186')*A)
    if tight:
        assert x*10**6<Q('.04125') and y*10**6<Q('.20818')
        re,im,h,mE,mS,mH,target=map(Q,('.042','.21','4e-7','16.41','.00628','.00821','.9809'))
    else:
        re,im,h,mE,mS,mH,target=map(Q,('.09','.48','1e-6','26.28','.01542','.27','.6104'))
    assert x*10**6<re and y*10**6<im and H<h
    if args.limit is not None:
        assert x<args.limit
    ans=re+Q('.006057')*im+mE*E+mS*Q('.35')*M+mH*h
    say('H, test in millionths, threshold',H,ans,target)
    assert ans<target

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('real')
    parser.add_argument('imag')
    parser.add_argument('--curl',help='additional run with the weighted curl column')
    parser.add_argument('--tight',action='store_true')
    parser.add_argument('--limit',type=Q)
    parser.add_argument('--curl-limit',default='35',type=Q)
    args=parser.parse_args()
    assert __debug__
    tight=args.tight
    a=Q('.00003467' if tight else '.00006261')
    d=a/Q('.186')
    d4=a*root(root(1/(Q('12.56')*Q('.186')**2)))
    say('primal norm',a)
    b=load(args.real,1)
    m=load(args.imag,2)
    # The two phases share the physical P and w on the same mesh.
    z=load(args.curl,2 if 'incident 2 rows' in Path(args.curl).read_text() else 1) if args.curl else b
    assert all(len(row)==12 for row in z)
    for t in (b,m):
        for u,v in zip(t,z):
            for j in (0,1,2,3,4,5,8,9,10):
                assert u[j]<v[j]*Q('1.0001') and v[j]<u[j]*Q('1.0001')
    omega=largest(z[:9],11)
    say('weighted steady curl',omega)
    assert omega<args.curl_limit<=35
    compare(b,m,args.curl_limit)

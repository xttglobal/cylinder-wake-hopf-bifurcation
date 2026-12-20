"""Inputs and exact common refinements for the mean-response check."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import argparse, hashlib, subprocess, sys
from pathlib import Path

import numpy as np

from flowb import Flow

FILES = {
    'drag':'1f89ee31089ab32c1b57683e947603ee5afd7655154024c53895c809498b640a',
    'modeC':'540e9737d11c9743e15540cca56e291115b92ed560d20332fd6721be849fb973',
    'base_spline':'262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4',
    'mean':'d5f1f3da9894ff26fd1d07f651ec8a3f4b99d5953c4d98eaee4f4f9635ca9125',
    'mean_imag':'da40ed6804908366c01a4f7b2f7c9504ae6e59a8db98725d584f9f668cd82f47',
    'mean_adj':'4a6ba8d2330013a40652107c85859b79629616efed86a057f89eee58e1bd847a'
}

def pinned(name):
    f = Path('data', name+'.npz')
    assert hashlib.sha256(f.read_bytes()).hexdigest() == FILES[name]
    return f

def pack(adj, out, start, step, damage=False, ends=False, imag=False, collar=False, drag=False,limit=None):
    def array(a, dtype='d'):
        out.write(np.ascontiguousarray(a, dtype).tobytes())
    def ints(*a):
        array(a,'i4')
    def vec(a):
        ints(len(a))
        array(a)
    def mesh(z):
        x,t = z['bx'],z['bt']
        for b in x,t:
            assert b.dtype == np.float64 and b[0]==0 and (np.diff(b)>0).all()
        assert t[-1]==np.pi
        vec(x)
        vec(t)
        return x,t
    st = Flow(pinned('base_spline'))
    assert st.p==12 and st.lam==23.465 and st.nth==11 and len(st.u)==6
    assert not imag or adj
    assert not drag or (adj and not (imag or ends or collar))
    ints(3 if drag else 2 if imag else int(adj))
    vec(st.tx)
    for i in range(st.nx):
        vec(st.K[st.lev[i]])
        array([c[i] for c in st.u],np.longdouble)
    z = np.load(pinned('drag' if drag else 'mean_imag' if imag else 'mean_adj' if adj else 'mean'))
    bx,bt = mesh(z)
    assert int(z['p'])==(6 if adj else 7) and z['adj']==adj
    p = int(z['p'])
    a = z['coef']
    assert a.dtype==np.float64 and np.isfinite(a).all()
    c = a[:-6].reshape(len(bx)+p-1,3,len(bt)+p-1)
    assert not any(v.any() for v in (c[:2,0], c[-2:,0], c[-1,1:], c[:,:2,[0,-1]]))
    if not drag:
        caps=('.00003588 .001174 .01011 .00001069 .000004744 .000001747' if imag else
              '.00000881 .0002441 .000328 .000000954 .000000624 .000000382' if adj else
              '.00018568 .5927 1.823 .05269 .00938 .00311')
        assert all(abs(Q(v))<Q(c) for v,c in zip(a[-6:],caps.split()))
    if damage:
        c[3,0,3]+=1.
    array(a)
    mode = np.load(pinned('modeC'))
    mx,mt = mesh(mode)
    assert (len(mx),len(mt))==(537,50)
    assert mode['data'].shape==(2,3,2,3218,296) and mode['data'].dtype==np.int64
    assert mode['powers'].shape==(3218,296) and mode['powers'].dtype==np.int8
    assert mode['data'].min()>-2**51 and mode['data'].max()<2**51
    array(mode['data'],'i8')
    array(mode['powers'],'i1')
    # The terminal trial and the observation circle are exactly log(1280)
    # or log(1600). Only the last trial knot is moved.
    R = 1600 if adj else 1280
    assert abs(np.log(R)-bx[-1])<2e-15
    assert min(abs(np.r_[st.bx,mx,bx[:-1]]-bx[-1]))>1e-10
    # x sector cuts also used for local Cauchy estimates
    ring = np.log([1.,3.,4.,10.,30.,100.,300.,700.,1280.,1600.])
    assert abs(ring[-1 if adj else -2]-bx[-1])<2e-15
    ring[-1 if adj else -2]=bx[-1]
    if adj:
        assert min(abs(np.r_[st.bx,mx,bx]-ring[-2]))>1e-10
    # The first 81 terms at 0 <= x < 8. Bound the positive tail
    # by twice its first term. Allow a join shift only inside this test.
    for r,t in zip([1,3,4,10,30,100,300,700,1280,1600],ring):
        x=Q(t)
        assert 0<=x<8
        y=term=Q(1)
        for k in range(1,81):
            term=term*x/k
            y+=term
        assert r-Q('1e-11')<y and y+2*term*x/81<r+Q('1e-11')
    cuts = np.unique(np.r_[st.bx,bx,mx,ring])
    cuts = cuts[cuts<=bx[-1]]
    def ix(t,x):
        return np.searchsorted(t, x, side='right')-1
    assert len(cuts)-1==(669 if adj else 542)
    assert all(0<=ix(b,x)<len(b)-1 and b[ix(b,x)]<=x<y<=b[ix(b,x)+1]
               for x,y in zip(cuts,cuts[1:]) for b in (st.bx,bx,mx,ring))
    for join in (ring[8:10] if adj else ring[8:9]):
        assert all(t==join or abs(Q(t)-Q(join))>Q('1e-10') for t in cuts)
    j0=ix(st.bx,bx[-1])
    # Encode angles as rational multiples of pi. Include extra cuts for
    # the narrow Gaussian traces. Map each of these angles to binary64
    # for transmission with the rounding radius added by the reader.
    pi0=Q(np.pi)
    tms=[[Q(b)/11 for b in t] for t in st.ms]
    other=[[Q(b)/pi0 for b in t] for t in (bt,mt)]
    points = {Q(0),Q(1),Q(1,2)}
    for denominator, count in [(4096,180)]:
        for i in range(count+1):
            points.add(1-Q(i,denominator) if adj else Q(i,denominator))
    if ends and adj:
        points.update(Q(i,4096) for i in range(181))
    import bisect
    cache={}
    def angles(j, lift):
        key=(tuple(st.lev[j:j+13]),lift)
        if key in cache:
            return cache[key]
        levels = list(st.lev[j:j+13])
        if lift and not adj:
            levels+=list(st.lev[j0:j0+13])
        lists=other+[tms[k] for k in levels]
        union=set().union(*lists)
        if lift: union.update(points)
        breaks=sorted(union)
        assert breaks[0]==0 and breaks[-1]==1
        tags=np.array([[bisect.bisect_right(b,t)-1 for t in breaks[:-1]] for b in lists],dtype='i4')
        for b,idx in zip(lists,tags):
            assert all(0<=k<len(b)-1 and b[k]<=x<y<=b[k+1]
                       for k,x,y in zip(idx.tolist(),breaks,breaks[1:]))
        encoded=np.array(breaks,float)
        assert all(abs(Q(v)-x)<=Q('1.18e-16')*Q(v)+Q('1e-41') for x,v in zip(breaks,encoded))
        cache[key]=(encoded,tags.T)
        return cache[key]
    parts=list(range(start,len(cuts)-1,step))
    if ends:
        parts=[i for i in parts if (cuts[i]>=ring[8] if adj else cuts[i]<ring[2])]
    if limit is not None: parts=parts[:limit]
    ints(len(parts),j0)
    if collar:
        assert ends and adj and not imag and not damage
        array(np.load(pinned('mean'))['coef'][-6:])
    total=0
    for i in parts:
        x=cuts[i]
        j=ix(st.bx,x)
        lift = bool(cuts[i+1]>bx[-1]-2)
        t,tags=angles(j,lift)
        ints(i,ix(ring,x),j,ix(bx,x),ix(mx,x),int(lift),int(i+2==len(cuts)))
        array(cuts[i:i+2])
        vec(t)
        array(tags,'i4')
        total+=len(t)-1
    if start==0 and step==1 and limit is None and ends:
        assert (len(parts),total)==((61,39857) if adj else (65,16891))
    if start==0 and step==1 and limit is None and not ends:
        assert total==(269576 if adj else 215004)
    print(len(parts),'of',len(cuts)-1,'radial intervals,',total,'cells',file=sys.stderr)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--adj',action='store_true')
    parser.add_argument('--drag',action='store_true')
    parser.add_argument('--imag',action='store_true')
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--step',type=int,default=1)
    parser.add_argument('--damage',action='store_true')
    parser.add_argument('--ends',action='store_true')
    parser.add_argument('--collar',action='store_true')
    parser.add_argument('--exe')
    parser.add_argument('--limit',type=int)
    args=parser.parse_args()
    assert __debug__ and args.start>=0 and args.step>0
    args.adj |= args.imag or args.drag
    if args.exe:
        with subprocess.Popen([args.exe],stdin=subprocess.PIPE) as proc:
            pack(args.adj,proc.stdin,args.start,args.step,args.damage,args.ends,args.imag,args.collar,args.drag,args.limit)
            proc.stdin.close()
            assert proc.wait()==0
    else:
        with open('/dev/null','wb') as w:
            pack(args.adj,w,args.start,args.step,args.damage,args.ends,args.imag,args.collar,args.drag,args.limit)

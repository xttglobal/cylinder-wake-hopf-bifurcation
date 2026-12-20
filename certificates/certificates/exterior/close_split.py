"""Exact test for A9, including the full two-variable iteration in X and M.
The numerical inequalities are conditional on the sources in split_I.txt.
Usage: python3 -I close_split.py split_I.txt
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as F
import sys

KEYS=set('X M b_obs b_s b m m_a rho rho_w q_f q_a kappa_a D_star T_s T D1 T0 D0 D4 DR t_P t_0 lam C4 R1 sigma GRe'.split())

def read(path):
    c,opens={},[]
    for line in open(path):
        fields=line.split('#')[0].split()
        if not fields:continue
        key,s,status=fields[:3]
        assert key not in c and status in ('CERT','CHOSEN','OPEN')
        if status=='OPEN':opens.append(key)
        c[key]=F(s)
    assert set(c)==KEYS and min(c.values())>0
    assert c['b_obs']==2<=c['b_s']<=c['b'] and c['T_s']<=c['T']
    assert c['R1']==40**2 and c['GRe']==F('937.5')
    assert c['q_f']==F('.77') and c['q_a']<1
    return c,opens

def test(c,verbose=False):
    X,M,b,bs,q,D=(c[k] for k in ('X','M','b','b_s','q_f','D_star'))
    H=c['lam']*c['C4']**2*c['R1']
    K=c['lam']*c['C4']*40*c['D4']
    # Stokes and wrong-data controls are obstructions for every candidate.
    if q>=1:return 'far'
    if 4*bs**2*H*c['rho']>1:return 'data'
    theta=2*M/c['kappa_a']
    if q*(1+theta)>=1:return 'feedback'
    C=1/(1-q*(1+theta))
    P=M+c['m']
    A=C*(c['m_a']+M*M/c['kappa_a'])
    E=X+c['t_P']*P+c['t_0']*A
    B=c['T_s']*P+c['T0']*A+c['rho']+H*E**2
    X1=bs*B
    M1=C*(D*B+c['D1']*P+c['D0']*A+q*c['m']+c['DR']*c['rho_w']+K*E**2)
    # Differences use the full T with the proved symmetric energy E.
    e=c['t_P']+c['t_0']*C*theta
    u=2*H*E
    v=c['T']+c['T0']*C*theta+u*e
    j11,j12=b*u,b*v
    j21=C*(D*u+2*K*E)
    j22=C*(D*v+c['D1']+c['D0']*C*theta+2*K*E*e)
    det=(1-j11)*(1-j22)-j12*j21
    slack=2*M*c['GRe']
    velocity=F('.35')*M
    if verbose:
        for name in ('theta','C','P','A','E','B','X1','M1','j11','j12','j21','j22','det','slack','velocity'):
            print(name,format(float(locals()[name]),'.12g'))
    if X1>=X or M1>=M:return 'image'
    if max(j11,j22)>=1 or det<=0:return 'matrix'
    if slack>=c['sigma']:return 'slack'
    if E>=F('1.437e-8') or velocity>F('3.045e-7'):return 'S1'
    if verbose:
        # Decimal bounds quoted in A9 and A13. Test the rational entries
        # themselves before the displayed approximations are used.
        assert X1<F('1.308e-8') and M1<F('8.662e-7')
        assert det>F('.00368' if q==F('.77') else '.00367')
        assert all(0<=x<F(y) for x,y in zip((j11,j12,j21,j22),
                         ('.006892','.019321','.457515','.987395')))
        norm=max(j11+50*j12,j21/50+j22)
        assert norm<F('.997')
        print('weighted norm below .997',float(norm))
    return 'pass'

if __name__=='__main__':
    assert __debug__ and len(sys.argv)==2
    c,opens=read(sys.argv[1])
    result=test(c,True)
    if result!='pass':sys.exit('FAIL '+result)
    for key,new,expected in [('q_f','1','far'),('rho','.001','data'),('m_a','1e-8','image'),('D_star','25.2','image')]:
        result=test({**c,key:F(new)})
        print('REJECT',key,new,result)
        assert result!='pass' and result==expected
    print('OPEN',opens)
    print('PASS EXACT INEQUALITIES')

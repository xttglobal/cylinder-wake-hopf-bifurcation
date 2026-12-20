"""Both node tables, proved by integer inequalities. See REPLAY.md."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from hashlib import sha256
from math import isqrt
from pathlib import Path
from struct import unpack
import sys

P = 1 << 224
Q = 1 << 20
COUNT = 36 * 256 + 1
START = 18 * 256                     # 64
BASE = Path('.')


def node(i):
    return (256 + i % 256) << (i // 256)  # Q*t


def atan(q):
    w, v, j, total = q, 1, 0, 0
    while w <= P:
        total += v * (P // (w * (2*j + 1)))
        w *= q*q
        v = -v
        j += 1
    return total, j+1


def circle():
    a, da = atan(5)
    b, db = atan(239)
    x, e = 16*a-4*b, 16*da+4*db
    return x-e, x+e


PI = circle()


def large(p, nu, degree):
    # Enclose exp(t) K_nu(t) by consecutive partial sums.
    assert p >= 64*Q and p % (Q//4) == 0
    t = p // (Q//4)  # four times the argument
    n = d = s = 1
    for j in range(1, degree+1):
        v = 2*t*j
        n *= 4*nu*nu-(2*j-1)**2
        d *= v
        z = s*v
        s = z+n
    a = isqrt(2*PI[0]*P // t)
    b = isqrt(2*PI[1]*P // t)+1
    assert min(s,z) > 0
    lo, hi = a*min(s,z)//d, b*max(s,z)//d + 1
    assert 0 < hi-lo < P >> 150
    return lo


def step(p, r, a, b):
    # Taylor from t=p/Q to r/Q, initial values (a/P,b/P).
    assert p % (p-r) == 0
    N = p // (p-r)
    assert 256 <= N <= 512 and p <= 64*Q
    assert max(abs(a),abs(b)) < P << 16
    x, y, u, d = a, b, b, 1
    for j in range(1, 45):
        f = j*Q*N
        v = p*(b-a)
        a, b = v, Q*u-v
        u = b+j*Q*u
        x, y, d = x*f+a, y*f+b, d*f
    return x//d, y//d


def scaled(bits):
    """Exact value of a positive normal binary64, in units of 1/P."""
    e, m = divmod(bits, 1 << 52)
    assert 0 < e < 2047
    return ((1 << 52)+m) << (e-1023-52+224)


def matches(bits, lo, hi):
    v = scaled(bits)
    return scaled(bits-1)+v < 2*lo <= 2*hi < scaled(bits+1)+v


def boxes(p, a, b, error):
    yield a-error, a+error
    yield b-error, b+error
    yield b-a-2*error, b-a+2*error
    # k2 = sqrt(t) t ((1+2t)(H1-H0) - (H0+H1)/2)
    z = (2*Q+4*p)*(b-a)-Q*(a+b)
    dz = (6*Q+8*p)*error
    h = isqrt(p*P*P//Q)
    den = 2*Q*Q*P
    assert z > dz
    yield h*p*(z-dz)//den, (h+1)*p*(z+dz)//den + 1


def table(path, n):
    buf = Path(path).read_bytes()
    print(Path(path).name, sha256(buf).hexdigest())
    return unpack('<%dQ' % (n*COUNT), buf)


def main():
    assert __debug__, 'enable assertions'
    h = table(sys.argv[1] if len(sys.argv)>1 else BASE/'htab.bin', 3)
    k = table(sys.argv[2] if len(sys.argv)>2 else BASE/'k2tab.bin', 1)
    deg = int(sys.argv[3]) if len(sys.argv)>3 else 80
    checks = 0
    for i in reversed(range(COUNT)):
        p = node(i)
        if i >= START:
            a, b = (large(p, j, deg) for j in range(2))
            err = P >> 150
        else:
            a, b = step(node(i+1), p, a, b)
            err = P >> 130
        data = (*h[3*i:3*i+3], k[i])
        for j,(lo,hi) in enumerate(boxes(p,a,b,err)):
            if not matches(data[j],lo,hi):
                raise ArithmeticError(('miss',i,j,p,lo,hi))
            if matches(data[j]-1,lo,hi) or matches(data[j]+1,lo,hi):
                raise ArithmeticError(('control accepted',i,j))
            checks += 1
    print('degree',deg,'nodes',COUNT,'checked',checks,'adjacent controls rejected',checks*2)
    print('PASS')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run without -O')
    main()

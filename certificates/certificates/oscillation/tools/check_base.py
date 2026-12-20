"""Check the velocity spline and exterior words (x87 long double)."""

from hashlib import sha256
from io import BytesIO
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError('Enable assertions')
lean = Path(__file__).resolve().parents[3] / 'lean'
source = Path(__file__).resolve().parents[1] / "runs/base_spline.npz"
archive = source.read_bytes()
assert sha256(archive).hexdigest() == (
    "262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4")
assert np.dtype(np.longdouble).str == "<f16" and np.finfo(np.longdouble).nmant == 63
assert np.longdouble(".02500000001").as_integer_ratio() == (3689348816217649849, 2**67)
out = lean / "Karman/data"



def dyadic(x):
    n, d = x.as_integer_ratio()
    e = d.bit_length() - 1
    assert d == 2**e and e < 4096 and abs(n) < 2**64
    return f"{int(n < 0)}{e:03x}{abs(n):016x}"


def check(name, rows, encode=dyadic):
    data = "".join(" ".join(map(encode, row)) + "\n" for row in rows).encode("ascii")
    path = out / f"base{name}.hex"
    assert path.read_bytes() == data
    print(path.name, "SHA-256", sha256(data).hexdigest())


with np.load(BytesIO(archive), allow_pickle=False) as z:
    c, data, bx, levels = z["C"], z["data"], z["bx"], z["lev"]
    assert z["lam"] == z["lc"] and z["lc"].item().as_integer_ratio() == (6604810328515543, 2**48)
    assert z["p"] == 12 and z["nth"] == 11 and z["blend"] == 167
    assert len(bx) == 175 and len(levels) == 186 and c.shape == (6, 47313)
    assert data.shape == (7, 2295) and np.array_equal(c[:, -5:], z["globals"])
    # Each level with n spans has n+12 basis functions. The two groups
    # of 12 reflected functions give six pairs each, leaving n columns.
    knots, offsets, rows = list(bx), {}, []
    spline = [c[:, -5]]  # F is the only global used directly
    pos = 0
    for i, level in enumerate(levels):
        t = z[f"m{level}"]
        n = len(t) - 1
        assert n >= 12 and t[0] == 0 and t[-1] == 11 and np.all(np.diff(t) > 0)
        if i >= 2:
            if level not in offsets:
                offsets[level] = len(knots)
                knots.extend(t)
            rows.append((n, offsets[level], len(spline)))
            spline.extend(c[:, pos:pos+n].T)
            pos += n
        pos += n  # skip even pressure block
    assert pos == c.shape[1] - 5 and max(map(max, rows)) < 2**16
    check("Rows", rows, lambda i: f"{i:04x}")
    check("Knots", ((x,) for x in knots))
    check("Spline", spline)
    # wakestore.unpack orders slope, 14 potentials, 13 W profiles, then J.
    check("Exterior", data[:, :1 + 14 + 13 * 95].T)

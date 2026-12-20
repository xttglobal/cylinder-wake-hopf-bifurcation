"""Check the two binary64 residual tables and their weights."""

from hashlib import sha256
from io import BytesIO
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError('Enable assertions')
source = Path(__file__).resolve().parents[1] / "runs/jetC_data.npz"
archive = source.read_bytes()
assert sha256(archive).hexdigest() == (
    "b483ffd583befe97a9b829c54270ecc1a815d3a02b815731ced479b6e3294d6c")


def dyadic(x):
    n, d = x.as_integer_ratio()
    e = d.bit_length() - 1
    assert d == 2**e and e < 4096 and abs(n) < 2**64
    return f"{int(n < 0)}{e:03x}{abs(n):016x}"


rows = []
with np.load(BytesIO(archive), allow_pickle=False) as z:
    for name, shape in [("weights", (9,)), ("rr", (2, 13)), ("dr", (2, 13)),
                        ("vv", (2, 6)), ("dv", (2, 6))]:
        a = z[name]
        assert a.shape == shape and a.dtype == np.float64
        rows.extend(np.atleast_2d(a))
    for name in ("P", "B"):
        a = z[name]
        assert a.shape == (13, 6) and a.dtype == np.complex128
        for row in a:
            rows.append([x for w in row for x in (w.real, w.imag)])

data = "".join(" ".join(map(dyadic, row)) + "\n" for row in rows).encode("ascii")
assert len(data) == 397 * 21
assert (Path(__file__).resolve().parents[1] / "data/jet.hex").read_bytes() == data
print("jet.hex SHA-256", sha256(data).hexdigest())

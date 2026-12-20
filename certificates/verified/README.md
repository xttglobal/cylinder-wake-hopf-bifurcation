# Enclosures for Theorem A

Work from the folder `certificates` of the repository (called the
root below). The paper states each computation, the exact quantity
tested and its verification. The paper and the older numerical
reports fix notation and data.

## Replaying the records

Use Python 3.11 or later, with assertions, NumPy, SciPy, gmpy2,
CVXOPT and the linear and oscillation dependencies listed below.
Use the exact release arrays under `certificates/` and also the
trial inputs in `certificates/oscillation/proof/inputs.sha256`.
They include untracked files. A source checkout alone lacks these
inputs. See the [oscillation guide](../certificates/oscillation/proof/REPLAY.md)
for their origin. No solver cache from a previous run is a trial
input. The release SHA256SUMS also names historical scripts and
material outside this checkout.

The 46 untracked arrays occupy 1,441,912,386 bytes. In a fresh
checkout set `RELEASE` to a directory holding the release arrays
and `TRIALS` to the producer's `runs` directory. Run

```sh
python3 -I -B verified/inputs.py --release "$RELEASE" --trials "$TRIALS"
```

The program makes independent copies and checks all digests before
linking any new destination. It refuses to replace an existing file.
When the arrays are present, check them directly with

```sh
python3 -I -B verified/inputs.py >verified/inputs.log
```

The sixteen entries in `REPORTS.sha256` all match this input set.
`REGENERATE.sha256` lists the thirty arrays written by the trial
producer. All but `sep2C_cell.npz` and `sep2C_coef.npz`, which no
verified program reads, are in the trial manifest. The directed rotation proof builds its own matrices.

For the combined check use these two commands. Require a successful
exit and the last line of each saved log. A missing index or an
unsealed verifier means the record set is incomplete.

```sh
set -eu
python3 -I -B verified/verify.py >verified/verify.log
python3 -I -B verified/controls.py >verified/controls.log
```

Start with the verifier and index from the same revision. The
verifier pins `PINS.sha256` and checks the digest of the record
checker before loading it. It stages only listed files in a fresh
directory, linking the large input arrays and checking their bytes
there. This keeps unlisted caches and compiled libraries out of
the replay. The index covers the producer sources,
their fixed inputs, retained reports, compressed archives and
comparison scripts. The verifier, the index itself and the two
outputs above are bound directly by the revision. Only the array
entries under `certificates/` in the release manifest are imposed
as current release data. The additional oscillator manifest includes
the compact trials and the two mode-change logs. The common flow,
candidate, mode and mean data must agree between families.

The index lists every file of the root apart from the four items
bound directly by the verifier, and the external arrays.

The checker reads the completed records, reconstructs the six exterior
covers, and repeats the coefficient test described below. It redoes
the rational comparisons for the lift, the fixed point, the mean,
the rotation and the response. It collects all
137 chart workers in a temporary directory, reassembles the three
price tables and uses the hashes of the regenerated aggregates in
the rectangle test. The off-axis binary was checked when produced.
Here its unique digest from that run must recur in both its consumers.
The raw binary is unnecessary for this step. Likewise the transcript
of the five mesh cache comparisons is retained. The checker repeats
the trial and separation comparisons that use the archived records
and rebuilds the directed trace calculation with only the pinned
trial inputs exposed in its scratch directory. All scalar output
must agree with the end of the full mesh run. The paper gives the
order in which the numerical implications enter the theorem.

The second command tests failure on disabled assertions in the
environment, an altered index, a changed inertia count, a missing
completion line in a paired chart, and changes to the codimension
or leaf count at the first harmonic. It also rebuilds the coefficient
test after restoring the previous third derivative charge in a copy
of `base.cpp`. The control requires the rational comparison itself
to reject the coefficient in strip 72, span 9. These tests exercise
the collector, rotation reader and differentiation code directly.
The separate traversal controls in `certificates/oscillation/proof/control.txt`
test both sides independently with the other side retained.

The following earlier command produced `core.log` during assembly.
It covers a subset of the record checks.

```sh
PYTHONPATH=verified python3 -B -c 'import records as r; r.base(); r.linear(); r.spatial(); r.trial_data(); r.scalars()' >verified/core.log
```

## Narrow comparisons

The complete check repeats [the margin calculations](margins.py)
using the rational maxima from the replayed serial lift, the directed
trace kernel, the double trial and the enclosed moments and products.
To reproduce [their log](margins.log) on its own, after completing
the oscillation records, start in the root and run

```sh
cd certificates/oscillation
bash proof/build.sh modes
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONPATH=tools:proof python3 -B ../../verified/margins.py >../../verified/margins.log
```

The price for the double trial includes moving to the stated
complex centre. This costs less than `4.82157e-13` and leaves
more than `1.1037e-12`. The eight moments printed by
`modes.products` are upper endpoints. Each is emitted as a Python
float and recovered by its round-trip representation. The test of
the larger cap `1.16097e-7` in the producer itself precedes any
use of the printed endpoints to quantify the margin.

## Producing fresh records

Use a separate copy. Record both the command exit and the complete
output before replacing a record. Some generators write their own
logs. A successful worker exit with an explicit failed comparison,
a partial traversal or a sample is insufficient. Reconstructing
individual records may change timestamps, measured resources,
proposal choices and hashes of temporary data. Check the actual
enclosures and coverage from each fresh run. Do not transplant a
final line from a different computation. The static hash check is
for the archived run only.

The base checks use GCC with binary64 arithmetic, gradual underflow,
x86 extended inputs with 64 significand bits, FLINT/Arb, MPFR and
GMP on x86-64 Linux. Run each of the following commands separately.
See Sections 3 and 9 and Appendix A of the paper for the strip
ranges, packet, arithmetic and blending arguments. The earlier
`blend-trial.log` is a timing record without a final verdict.
All base logs in the parent directory predate the repair. The
current records are in `verified/base/repaired/`. The replay drops
blank lines and any `=== ` launch headers. Its strip
check compares each pair of indices and counts to the mesh, in order.
It also rebuilds the coefficient test from source. The test compares
the actual integer pairs before the cutoff with a separate rational
spline reconstruction on the six reported examples and three more
cells per strip. Each additional cell covers all spatial orders, both
fields and all six parameter degrees used by the producers.

```sh
mkdir -p verified/base/repaired
bash verified/base/derivcheck.sh >verified/base/repaired/derivcheck.log
bash verified/base/run.sh 0 112 >verified/base/repaired/inner.log
bash verified/base/outer.sh 0 174 >verified/base/repaired/outer.log
bash verified/base/outer.sh 111 174 >verified/base/repaired/sharp.log
python3 -B verified/base/sharp.py >verified/base/repaired/sharp.txt
bash verified/base/envelope.sh 111 174 >verified/base/repaired/envelope.log
bash verified/base/wake.sh >verified/base/repaired/wake.log
bash verified/base/blend.sh >verified/base/repaired/blend.log
python3 -B verified/disc.py >verified/disc.log
```

Follow these guides from the directory indicated by each one.

* [The linear forms, source tables, transport and return](../certificates/linear/VERIFIED.md)
  give both negative counts, the source and lift inputs and the
  tightened comparisons on the return rectangles. The replay matches
  all three source tables across the two consumers, reconstructs the
  return header from the parent covers and checks the digest of the
  decompressed stencil against both its producer and its consumer.
* [Exterior kernels](../certificates/exterior/far3/checks/replay.txt)
  include the two node tables, parent and child coverage, the strip
  and the analytic tail. The [serial guide](../certificates/exterior/serial/replay.txt)
  covers the lift, with the same source data.
* [Observations](../certificates/exterior/flux/proof/REPLAY.md)
  include the incident and off-axis calculations, direct rectangles,
  harmonic and chart computations. Run `verify_flux.py` with the
  freshly generated binary tables still present.
* [Oscillation](../certificates/oscillation/proof/REPLAY.md) includes
  trial grids, separation, quadrature, jet, patches, mean changes,
  second harmonic and output products. The mode change reader also
  checks the two pinned producer reports as a format test. The
  enclosures in `proof/change-U.txt` and `proof/change-Z.txt` give
  the numerical caps independently.

Run the mean checks in `certificates/linear`. For each long producer
the command shown is one separate run. Collect standard
output and errors together for each full run. Stop on failure. See
Section 15 of the paper for the two refinements,
exterior and omitted terms.

```sh
bash runs/verified/mean-full.sh primal >runs/verified/mean-primal.log 2>&1
bash runs/verified/mean-full.sh real >runs/verified/mean-real.log 2>&1
bash runs/verified/mean-full.sh imag >runs/verified/mean-imag.log 2>&1
bash runs/verified/mean-extra.sh transport >runs/verified/mean-transport.txt
bash runs/verified/mean-extra.sh imaginary >runs/verified/mean-imaginary.txt
bash runs/verified/mean-extra.sh ends >runs/verified/mean-ends.txt
bash runs/verified/mean-extra.sh ring >runs/verified/mean-ring.txt
python3 -B runs/verified/mean-gate.py >runs/verified/mean-gate.txt
```

Finally from the root, after all the corresponding producers pass,
run the scalar implications. Sections 6 and 7 of the paper
give their definitions, including the parameter centre, endpoint
changes and unrounded rational divisions.

```sh
bash verified/scalars.sh >verified/scalars.log
(cd certificates/oscillation && bash proof/build.sh modes && PYTHONPATH=tools:proof OPENBLAS_NUM_THREADS=1 python3 -B proof/chain.py)
python3 -B verified/side.py >verified/side.log
```

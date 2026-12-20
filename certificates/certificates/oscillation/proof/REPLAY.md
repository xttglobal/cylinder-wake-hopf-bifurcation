# Oscillation enclosures

Run in `certificates/oscillation` on a copy. The scripts update
`proof/*.txt` and write temporary arrays and libraries under `runs`.
The mathematical argument is in Sections 6, 7, 14 and 15 of the paper.
Its archived comparison reports remain as provenance.

Use the release inputs pinned by `../../SHA256SUMS` and the 28 trial
arrays in `proof/inputs.sha256` from the original producer run or an
identical reconstruction. They are in the data deposit. The two older separation archives are
unneeded. A different trial requires fresh input comparisons. A hash
alone does not give a bound. The input manifest also pins the compact
data, the two old change records used by the traversal tests, and the
copy of the sharp U grid.

The environment here is x86-64 Linux, GCC with C++20, AVX2 and FMA,
binary64 and x87 extended input, Python 3.11 or later with NumPy,
SciPy, gmpy2, CVXOPT and the release imports, and LAPACK / BLAS.
The joint check loads `/usr/lib/libopenblas64_.so` through `tools/blas.py`.
Enable assertions throughout. Each build uses its own CPU's features.
Times, peak memory, candidate digits and digests of regenerated
candidate fields may vary. Require successful complete runs on the
same inputs through the final gate. Partial strip arguments are timing
tests only. Run the individual commands below one at a time.

## Fixed trials, changes and products

```sh
set -eu
sha256sum -c proof/inputs.sha256
bash proof/control.sh > proof/control.txt
bash proof/build.sh modes output
bash proof/modes.sh compression products > proof/fixed.txt
bash proof/modes.sh distance-U distance-Z > proof/distance.txt
bash proof/modes.sh changes-U > proof/change-U.txt
bash proof/modes.sh changes-Z > proof/change-Z.txt
bash proof/output.sh > proof/output.txt
```

## Spline fields

The source cache is common to all three mode meshes. The `0` asks
for all strips. The independent option `bash base-verified.sh M`
omits the cache, recomputing the same source as it goes.

```sh
bash proof/build.sh base
bash proof/source.sh > proof/source.txt
bash proof/base.sh jet 0 cached > proof/base-jet.txt
bash proof/base.sh U 0 cached > proof/base-U.txt
bash proof/base.sh Z 0 cached > proof/base-Z.txt
bash proof/base.sh sep1 > proof/base-sep1.txt
bash proof/base.sh sep2 > proof/base-sep2.txt
```

## Jet, sharp trial, patch and second harmonic

```sh
bash proof/build.sh jet double
bash proof/jet.sh jet > proof/test-jet.txt
bash proof/jet.sh U > proof/test-U.txt
bash proof/jet.sh Z > proof/test-Z.txt
bash proof/jet.sh patchU > proof/test-patchU.txt
bash proof/jet.sh patchZ > proof/test-patchZ.txt
bash proof/double.sh > proof/test-double.txt
```

## Separation

For each entry below run `bash sep-verified.sh K PARITY P` for
both `e` and `o`. It builds the joint verifier and writes
`proof/sep-KPARITY.txt`. These runs depend only on the two sep
meshes, the fixed wake and the supplied code. For the first even case, from this directory:

```sh
bash sep-verified.sh 1 e 7
```

| K | P |
| -- | -- |
| 1 through 3 | 7 |
| 4 | 6 |
| 5 through 11 | 5 |
| 12 | 7 |

To repeat the exploratory timing tests separately, build with
`bash proof/jointbuild.sh cells element`, then use
`bash proof/sep-time.sh > proof/sep-time.txt` and
`bash proof/sep.sh 4 e 4 > proof/p4-test.txt` and
`bash proof/sep.sh 4 e 5 > proof/p5-test.txt`.
These two degrees at 4 do not settle the comparison.

## Completion

```sh
bash proof/chain.sh > proof/chain.txt
bash proof/final.sh > proof/final.txt
```

The final command checks input hashes and completion, mesh counts,
trace compatibility, off-mesh and spectral estimates, then repeats
the scalar propagation. The scalar-only log is an implication of
the mesh comparisons. Shared analytic and numerical inputs are
identified in the verification note.

For staged runs, `bash sep-series.sh PARITY full`
shares the build across 2, 3 and 12. `bash sep-series.sh PARITY reduced`
shares it across 5 through 11, also including 4 for odd parity.
Together these replace 21 of the individual commands above, with
the same log paths. For the remaining three use 1 even and odd,
and 4 even, as above.

Two optional intermediate logs are `proof/rotation-4e.txt` and
`proof/gate-trials.txt`. These check the isolated 4-even calculation
and the completed trial checks before the other separation runs.

```sh
export PYTHONPATH=tools:proof PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python3 proof/rotate.py 4e > proof/rotation-4e.txt
python3 proof/gate.py fixed trials > proof/gate-trials.txt
```

For K >= 2 the separation runs read `runs/base_spline.npz`,
`runs/v-sep2-0.npz`, `runs/v-sep2-64.npz` and `runs/v-sep2-128.npz`.

The lazy import
in `tools/flow.py` keeps the proposal-only QR dependency out of the
joint checker, which links LAPACK itself.

For the first even case and the higher harmonics separately, in bash run

```sh
export PYTHONPATH=tools:proof PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python3 proof/rotate.py 1e > proof/rotation-1e.txt
python3 proof/rotate.py {2..12}{e,o} > proof/rotation-2-12.txt
```

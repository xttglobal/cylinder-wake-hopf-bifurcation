# Replay of the linear bounds

Run from `certificates/linear`. The proofs are in Sections 4, 5,
10 and 11 of the paper.
This list covers the energy estimate, transport, incident sources
and sharpened return. The mean estimate has a separate replay.

Use x86-64 Linux, binary64, 64-bit significand `long double`,
round-to-nearest with gradual underflow, GCC and G++ with C++17,
and Python 3 with NumPy, SciPy, gmpy2 and mpmath. Leave assertions
enabled. The wrapper selects one thread and the Python drivers
compile the C and C++ kernels. The three untracked arrays in `data/`
are `st_g12b.npz`, `extended.npz` and `base_spline.npz`. Their
pins in the original `../../SHA256SUMS` can be checked separately
from the scripts that have changed since that manifest was made.

```sh
(cd ../.. && grep -E '  certificates/linear/data/(st_g12b|extended|base_spline)\.npz$' SHA256SUMS | sha256sum -c)
```

## Full checks

Each row below lists the arguments `NAME` for `bash verified.sh NAME`
in replay order. The log for each is `runs/verified/NAME.txt`,
except `s` and `a`, whose logs are `even.txt` and `odd.txt`.
For `stencil`, the generation log is `stencil.txt` and the check
against the compressed file is `stencil-replay.txt`.

| Comparison | NAME |
|---|---|
| Archive, branch, strip | `branch` |
| Even and odd energy lower bounds | `s`, `a` |
| Elementary constants and polar majorants | `constants`, `source10`, `source1800`, `grad1600` |
| Dual estimates and incident fields | `dual1600`, `dual1800`, `bulk1600`, `bulk1800`, `gradient`, `lift_grad` |
| Real parameter and independent parameters | `variation`, `transport` |
| Spatial cover, polar updates, mixed terms, final norms | `returnrows`, `stencil`, `collar`, `boxes` |

The three polar checks compare every entry of `runs/source10.txt`,
`runs/source1800.txt` and `runs/grad1600.txt` against new enclosures.
The remaining source checks use the same pinned tables. The return
checks use `../exterior/far3` and the stored `runs/verified/return-input.zip`.
They check `data/verified_rows.h` and `runs/verified/boxes-rows.gz`
without regenerating the archive of spatial records.
The remaining spatial premises of the return estimate are specified
in Section 11 of the paper.

The two complete energy checks are long: about 62 and 70 minutes on
one core, with peaks of about 1.0 and 1.2 GB. From this directory,
with the arrays in place, the replay commands are

```sh
bash verified.sh s >runs/verified/even-replay.txt
bash verified.sh a >runs/verified/odd-replay.txt
```

Use fresh output paths so that the archived records are kept.

## Negative controls

Each of `s` and `a` first rejects a corrupted local comparison.
Each of the three polar checks exhibits a violation under a five
percent reduction. The return cover must fail with one patch omitted.
The following commands must end in `REJECTED` with exit status 1.
Their logs have the suffix `-control.txt` in `runs/verified/`.

```sh
bash verified.sh dual1600 control
bash verified.sh bulk1800 control
bash verified.sh gradient control
bash verified.sh lift_grad control
bash verified.sh variation --control
bash verified.sh transport --sample --control
bash verified.sh collar control
```

`bash verified.sh boxescontrol` checks the rejection in a subprocess
and must itself succeed, as in `runs/verified/boxescontrol.txt`.
The interpreter guard rejects `PYTHONOPTIMIZE=1 bash verified.sh constants`
with exit status 1 and the diagnostic in `runs/verified/constants-control.txt`.

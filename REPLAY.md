# Replaying the computations

Each section below refers to a numbered computation of the [paper](paper/paper.pdf). It names the verified program, its inputs, the command, the record of the full run and the decisive lines of that record. Paths are relative to [`certificates/`](certificates/) unless they start with `certificates/certificates`, which is written `certificates/…` below and also lies under `certificates/`. The guides inside the families give the remaining commands and options:
[linear](certificates/certificates/linear/VERIFIED.md),
[exterior kernels](certificates/certificates/exterior/far3/checks/replay.txt),
[lift](certificates/certificates/exterior/serial/replay.txt),
[observations](certificates/certificates/exterior/flux/proof/REPLAY.md),
[oscillation](certificates/certificates/oscillation/proof/REPLAY.md) and
[steady residuals](certificates/verified/README.md).

## Check the distribution

```bash
set -euo pipefail
sha256sum -c --quiet SHA256SUMS
cd certificates
sha256sum -c --quiet verified/PINS.sha256   # after adding the arrays, see below
```

The outer manifest [SHA256SUMS](SHA256SUMS) covers `paper/`, `certificates/`, the Lean project `lean/`, its record `VERIFY.md` and the cell files `data/` it reads, this guide, [the array list](data-arrays.sha256), [the layout of the field](DATA.md), [the archive script](make-data-archive.sh) and [LICENSE](LICENSE). It omits itself, README.md and CITATION.cff, which acquire the paper DOI on publication. The index [`verified/PINS.sha256`](certificates/verified/PINS.sha256) lists every file of `certificates/` except the verifier, the index, the two replay logs and the historical records in `certificates/historical/`, together with the 46 arrays. The verifier [`verified/verify.py`](certificates/verified/verify.py) holds the SHA-256 of the index as a constant and refuses to start on any other index.

## The input arrays

The programs read 46 arrays (1,441,912,386 bytes) that are too large for this repository. They are in a separate data deposit ([doi:10.5281/zenodo.25445345](https://doi.org/10.5281/zenodo.25445345)). Extract its archive in `certificates/` with `tar -xf ARCHIVE -C certificates`. [`make-data-archive.sh`](make-data-archive.sh) builds that archive: `bash make-data-archive.sh DIR [OUT]` checks every array under `DIR` against [`data-arrays.sha256`](data-arrays.sha256), writes a tar file with sorted members, fixed owner, mode and time, then reads the archive back and compares every member hash with the list. Paths are relative to `certificates/`.

| SHA-256 | Array |
|---|---|
| `52147b7246940a77dd4c26eb6566efb11202a08056f83eb929c4eef7175fe2c3` | `certificates/exterior/flux/flow.npz` |
| `0b33e16fe6e46a65aeb591b29f3431a89eb477fb89eeac8e11145c1cd8d20e18` | `certificates/exterior/flux/jet.npz` |
| `262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4` | `certificates/linear/data/base_spline.npz` |
| `c3925c3491571b8de107027275a006fa903e2cd6c2b7ba86657ea849b41455bf` | `certificates/linear/data/extended.npz` |
| `d5f1f3da9894ff26fd1d07f651ec8a3f4b99d5953c4d98eaee4f4f9635ca9125` | `certificates/linear/data/mean.npz` |
| `4a6ba8d2330013a40652107c85859b79629616efed86a057f89eee58e1bd847a` | `certificates/linear/data/mean_adj.npz` |
| `da40ed6804908366c01a4f7b2f7c9504ae6e59a8db98725d584f9f668cd82f47` | `certificates/linear/data/mean_imag.npz` |
| `540e9737d11c9743e15540cca56e291115b92ed560d20332fd6721be849fb973` | `certificates/linear/data/modeC.npz` |
| `52147b7246940a77dd4c26eb6566efb11202a08056f83eb929c4eef7175fe2c3` | `certificates/linear/data/st_g12b.npz` |
| `262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4` | `certificates/oscillation/runs/base_spline.npz` |
| `34cc3b6bec199d18cf591f68f9cfb78393e51337f4fc5eb3a253d80e318c7d71` | `certificates/oscillation/runs/d2C.npz` |
| `9849a4fa00ed7538b2182648d59bebea30a7270724e3495d2720a499570c14a2` | `certificates/oscillation/runs/doubleC_data.npz` |
| `5c3dfa2e5c022095e79616e4dd1f13a174c5ee0e2e7e1fad86e7746637d8b071` | `certificates/oscillation/runs/h2C.npz` |
| `b483ffd583befe97a9b829c54270ecc1a815d3a02b815731ced479b6e3294d6c` | `certificates/oscillation/runs/jetC_data.npz` |
| `9b2296e9fafb9abfc1e7f62fc5a804b000df4524a9b3e4eb045335bf6ff29280` | `certificates/oscillation/runs/jetCu_00.npz` |
| `c9b47d44b219fb66849e05936d063ab2d3471e9667305cfa3a547220823e5263` | `certificates/oscillation/runs/jetCu_01.npz` |
| `ddd6b0ab91c4eb0b6c7461eafba4167e4c40491ef6de49e06834f31534f12d8d` | `certificates/oscillation/runs/jetCu_02.npz` |
| `16856c194dffd8e86fc571eb5f3f7c467edd240a495cd52c38abbcb986d68419` | `certificates/oscillation/runs/jetCu_10.npz` |
| `73154c454b13f8ee2ef2919063fada6169456722354f4edf5f10a079222d17d6` | `certificates/oscillation/runs/jetCu_11.npz` |
| `e67fd5f3dff9e4043c766ba38d068e6d3079320ed8526a41a0d44fcd6baad46f` | `certificates/oscillation/runs/jetCu_20.npz` |
| `d1aeaaa98678475eec9502554a7f39f36338416d1152763bbb716594f512b6ff` | `certificates/oscillation/runs/jetCz_00.npz` |
| `6494297a83acc7758dabfce9b310a920b486e7f63473a4c9591703bc1f61c037` | `certificates/oscillation/runs/jetCz_01.npz` |
| `c59605c4eb8a21a88bbaf95a29bdf72f290f8f7b1327d73e12d29a15a26c24c4` | `certificates/oscillation/runs/jetCz_02.npz` |
| `ec1a9cd0982a402efa5b76c48c8b7f6908dc402a06bfa2a1d84fef1d7c49ac56` | `certificates/oscillation/runs/jetCz_10.npz` |
| `9180a08d7b6f28c96d7d17dc706a693747a0d526cbdd7dfd018189c24353243f` | `certificates/oscillation/runs/jetCz_11.npz` |
| `ec0bd96d951cc0f18984da5e8328cf265ec36b2b62e3da4d636ee4844e9cef9b` | `certificates/oscillation/runs/jetCz_20.npz` |
| `d5f1f3da9894ff26fd1d07f651ec8a3f4b99d5953c4d98eaee4f4f9635ca9125` | `certificates/oscillation/runs/mean.npz` |
| `540e9737d11c9743e15540cca56e291115b92ed560d20332fd6721be849fb973` | `certificates/oscillation/runs/modeC.npz` |
| `4a2df4a43ad0289942446e49a2f5819f0185f0798a289f117097166a5a50888f` | `certificates/oscillation/runs/patchU.npz` |
| `56c6bef2dd716a701af86bb018ac6e8b0ecb7ee930381177997b49ffacb66697` | `certificates/oscillation/runs/patchU_data.npz` |
| `613574272962ccf2cafb23a42d6c17d8cccd223de035cfc13fe263a11ca4160d` | `certificates/oscillation/runs/patchZ.npz` |
| `ea9d971f9326600f4b6ece4ec9d23f24311b18ed92d79680d49ae37141b9a052` | `certificates/oscillation/runs/patchZ_data.npz` |
| `8ffb7268041eabaef0eefbf1c59dcc9140d9b82b5db181d5e3bda5cd05ab803e` | `certificates/oscillation/runs/sharpU_00.npz` |
| `ab32b83a3de747a03028ff2ace7e642e705966df967dc636899e24eeb77685fc` | `certificates/oscillation/runs/sharpU_01.npz` |
| `0d98d74eac83d6e0f32e1bd1aaad6863478294edd082da5641858dc0eb881b52` | `certificates/oscillation/runs/sharpU_02.npz` |
| `32db07202ed158a8289d6898f01a906eaaf667d3f24051a84e406868c3ad5419` | `certificates/oscillation/runs/sharpU_10.npz` |
| `11eaf99ba6e974bb207109d93dedaf82e3e31eedbf119b18c3ae45bc2e113d4b` | `certificates/oscillation/runs/sharpU_11.npz` |
| `4ec08324fd4ea6ab14fdad6484acb7b134bfb5e6c93a219db4425a695372095e` | `certificates/oscillation/runs/sharpU_20.npz` |
| `8a079272789ad6d7a46e4e30d9b2df0d19d25f3aec19a455fe1c2bfa32866d16` | `certificates/oscillation/runs/sharpU_data.npz` |
| `b0d944bc699eca950d4bb0424eaecb5f5ab2ecfd14a47a2c256c69d0751fad04` | `certificates/oscillation/runs/sharpZ_00.npz` |
| `c902d45fc11b33d2cf9673216c156107ee3bcfdc0913b8b5d7b6541279858a87` | `certificates/oscillation/runs/sharpZ_01.npz` |
| `31101990b69195e31bfbcd84244fa7d337f4f7b9b9a5514a90a203bc3881164a` | `certificates/oscillation/runs/sharpZ_02.npz` |
| `af23c55824486b90f3f9a1d0984f190a4bdf8f0762e4bdb9164044135d728abc` | `certificates/oscillation/runs/sharpZ_10.npz` |
| `f87580bbacbf95a89514716d905a1b62f9df07f08fc4f82759302953cac99bfc` | `certificates/oscillation/runs/sharpZ_11.npz` |
| `426c2152d99b43ff2eae2c40f9fe4716878dbf395ad1ab17703afd2517b438c0` | `certificates/oscillation/runs/sharpZ_20.npz` |
| `21a9ec3c83c25198749d68c191489ffddb83be853594169be70848573d4f8d93` | `certificates/oscillation/runs/sharpZ_data.npz` |

`base_spline.npz` holds the coefficients of the approximate field C of Section 3, read by the base programs and `verified/disc.py`; [DATA.md](DATA.md) gives its layout. Some arrays are stored under two paths with equal digests, once for each family that reads them: `base_spline.npz`, `mean.npz`, `modeC.npz`, and `certificates/exterior/flux/flow.npz` with `certificates/linear/data/st_g12b.npz`. The other arrays hold the trial modes, the mean trials and the cell data of the oscillatory tests. All of them are outputs of floating-point calculations. Every bound that uses them is enclosed by a verified program, and their bytes enter only through the digests above.

## Environment

x86-64 Linux; GCC with C++20, AVX2 and FMA; clang++ for the strip kernel; Python 3.11 or later with assertions enabled, NumPy, SciPy, mpmath, gmpy2 and CVXOPT; FLINT/Arb, MPFR and GMP; OpenBLAS with 64-bit integers (`/usr/lib/libopenblas64_.so`) for the oscillation checks. Use IEEE binary64 with gradual underflow, no fast math and no contraction outside the programs that set their own rounding mode. Appendix A of the paper states the rounding model of each kind of program. Run `export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1` before every command below.

## Joint replay

The joint replay rereads all records, rebuilds the six exterior covers, repeats the exact coefficient test of the base programs and redoes every rational comparison. The controls must each be rejected. Both take about a minute in total.

```bash
cd certificates
python3 -I -B verified/inputs.py | cmp - verified/inputs.log
python3 -I -B verified/verify.py | cmp - verified/verify.log
python3 -I -B verified/controls.py | cmp - verified/controls.log
```

Decisive lines: `Verified 904 files including 20 release arrays and 41 oscillation inputs` and `PASS Theorem A numerical records and scalar implications` in [`verified/verify.log`](certificates/verified/verify.log); `Rejected prior derivative charge at strip 72 span 9 by rational comparison` and `PASS assertion, manifest, count, chart, codimension, leaf and derivative controls` in [`verified/controls.log`](certificates/verified/controls.log).

## Computation 3.1 · Residual of the approximate field

Programs: `verified/base/{run.sh,outer.sh,envelope.sh,wake.sh,blend.sh}` (integer fixed point with the one-step rounding lemma for derivatives, upward-rounded norms), `verified/base/derivcheck.sh` (exact derivative enclosures), `verified/base/sharp.py` (exact rationals). Input: `certificates/oscillation/runs/base_spline.npz`. From `certificates/`:

```bash
bash verified/base/derivcheck.sh >verified/base/repaired/derivcheck.log
bash verified/base/run.sh 0 112 >verified/base/repaired/inner.log
bash verified/base/outer.sh 0 174 >verified/base/repaired/outer.log
bash verified/base/outer.sh 111 174 >verified/base/repaired/sharp.log
python3 -B verified/base/sharp.py >verified/base/repaired/sharp.txt
bash verified/base/envelope.sh 111 174 >verified/base/repaired/envelope.log
bash verified/base/wake.sh >verified/base/repaired/wake.log
bash verified/base/blend.sh >verified/base/repaired/blend.log
```

Records in [`verified/base/repaired/`](certificates/verified/base/repaired/); decisive lines:

- `inner.log`: `value mean … rho 6.14772934406e-10 weighted 4.23778996229e-09`, `derivative … rho 2.12282541642e-10 weighted 1.5425966834e-09`, `INNER COMPLETE PASS`.
- `outer.log`: `FINITE RESIDUAL PASS before blending`, `SPLINE CHANGE PASS before blending`; `sharp.log`: `SHARP SPLINE PASS`.
- `sharp.txt`: `Force < 33.01365`, `Full change < .304937, nonlinear change on trial supports < .0000143496`, `EXACT PASS`.
- `envelope.log`: `maximum 0.987321449087 join 0.972854347621 F 33.0136487183`, `FINITE ENVELOPE PASS before blending`.
- `wake.log`: `charts 72`, `INFINITE CHARTS PASS`.
- `blend.log`: `total 7.62910526782e-09 derivative 7.10309584581e-08`, `BLEND PASS`.
- `derivcheck.log`: `Enclosed 40722 coefficients and 81444 parameter restrictions`, `PASS exact derivative enclosures`.

The logs directly in `verified/base/` are earlier runs before a correction of the third-derivative charge; the control in `verified/controls.py` shows that the earlier charge is rejected. `blend-trial.log` is a timing run without a verdict. Neither enters the proof.

## Computation 3.2 · Oseen convolution bounds

Programs in `certificates/exterior/far3` (outward-rounded binary64 with the programs' own elementary functions; exact rational cover sweep), `certificates/exterior/strip_direct.sh` and `strip_ratios.py`, `certificates/exterior/tail/tail_exact.py` (exact rationals). Input: the field above and the kernel tables `htab.bin`, `k2tab.bin`. From `certificates/exterior/far3`:

```bash
python3 -B enclosed_cells.py
python3 -B balance_check.py
python3 -B enclosed_check.py restricted checks/restricted.zip
python3 -B enclosed_check.py checks/restricted.zip checks/spatial.zip
(cd .. && sh strip_direct.sh clang++ far3/checks/strip && python3 -B strip_ratios.py)
(cd ../tail && python3 -B tail_exact.py)
```

The logs of the 203 members of record are in `checks/spatial.zip` (189) and `checks/restricted.zip` (14). Each member is one process on one core, about fourteen core-hours in all; the [kernel guide](certificates/certificates/exterior/far3/checks/replay.txt) gives the command for each member. From fresh member logs in a folder `MEMBERS` of `far3`, `bash checks.sh MEMBERS` in `certificates/exterior` regenerates every check record of this computation and of the lift in Computation 4.3; it needs clang++ for the strip kernel. Decisive lines: `targets 24972` and `END OK` in `checks/spatial-check.log`, with the six covers of 149, 15,621, 4,216, 581, 966 and 5,105 leaves and their slacks; `RESTRICTED SOURCES ONLY OK` in `checks/restricted-check.log`; `degree 80 nodes 9217 checked 36868` and `PASS` in `checks/tables.log`; `strip ratios OK` in `checks/strip-ratios.log`; `control .14 rejected` after the five outer regions below .15 in `certificates/exterior/tail/runs/tail-exact.log`. The direct replay of one member, `checks/direct.log`, ends `refine4-0.log 16 V records match exactly in 355209 calls`.

## Computation 4.1 · Energy estimate by negative squares

Program: `certificates/linear/verified.sh` (ball arithmetic and the signed elimination of Appendix A.4). Input: `certificates/linear/data/st_g12b.npz`, `extended.npz`, `base_spline.npz`. From `certificates/linear` (28 and 35 minutes on one core, peaks 0.9 and 1.0 GB):

```bash
bash verified.sh s >runs/verified/even-replay.txt
bash verified.sh a >runs/verified/odd-replay.txt
```

Records `runs/verified/even.txt` and `odd.txt`; decisive lines `dim W 76504`, `PASS s R 6400.0 b 2 on E` and `dim W 82794`, `PASS a R 6400.0 b 2 on E`.

## Computation 4.3 · Incident fields and observations

Programs: `certificates/linear/verified.sh` with the names `constants`, `source10`, `source1800`, `grad1600`, `dual1600`, `dual1800`, `bulk1600`, `bulk1800`, `gradient`, `lift_grad` (directed binary64); `certificates/exterior/flux` (`proof/incident.sh`, `proof/off.sh`, `wall_disc.py`, `jet_tube.py`, `proof/harmonic.sh`, `verify_flux.py`); `certificates/exterior/serial/verify.py`. Inputs: the field, `certificates/exterior/flux/flow.npz` and `jet.npz`. Commands: `bash verified.sh NAME` in `certificates/linear` for each name; the [observation guide](certificates/certificates/exterior/flux/proof/REPLAY.md) in `certificates/exterior/flux`; `python3 -B verify.py checks/serial.log.gz` in `certificates/exterior/serial`.

Decisive lines: `all entries dominated, .95 control rejected` and `PASS corrected tables` in `certificates/linear/runs/verified/source10.txt`, `source1800.txt`, `grad1600.txt`; `PASS` in the other seven records of the same folder; `END OK shells 0 to 18 tests 4253 leaves 2304 bad 0 max 0.998600098` in `certificates/exterior/flux/proof/incident-18.txt`; `endpoint .00216` and `LINKS OK` in `proof/links.txt`; `END OK` in `proof/wall.txt`, `proof/jet.txt` and `proof/harmonic.txt` (each followed by a rejected control); `serial PASS` in `certificates/exterior/serial/checks/serial-check.log`.

## Computation 4.4 · The two estimates close

Programs: `certificates/exterior/close_split.py` and `close_interval.py` (exact rationals, input `split_I.txt`), `certificates/linear/verified.sh` with `returnrows`, `stencil`, `collar`, `boxes`. Commands, in `certificates/exterior`:

```bash
python3 -I -B close_split.py split_I.txt      # ends: PASS EXACT INEQUALITIES
python3 -I -B close_interval.py split_I.txt   # ends: PASS EXACT INEQUALITIES ON I
```

and `bash verified.sh NAME` in `certificates/linear`. These two exact checks take seconds and have no stored record; their last lines are shown. Records `certificates/linear/runs/verified/boxes.txt` (`localized [0.003113163183268 0.001638432287852]`, `PASS return`), `returnrows.txt`, `stencil.txt`, `stencil-replay.txt`, `collar.txt` (each `PASS`).

## Computations 5.1 and 5.2 · Speed of the steady branch

Programs: the base programs above for the four bounds on the parameter derivative of the residual; `certificates/linear/verified.sh variation` and `transport` (directed binary64); `verified/disc.py` (exact rationals) for the complex majorants. Commands: `bash verified.sh variation` and `bash verified.sh transport` in `certificates/linear`; `python3 -B verified/disc.py | cmp - verified/disc.log` in `certificates/`.

Decisive lines: `derivative … rho 2.12282541642e-10 weighted 1.5425966834e-09` in `inner.log` and `derivative 7.10309584581e-08` in `blend.log` (above); `R 6400 volume, circle, global, local 11.602351200528963 3.111322130052515 17.82499546063399` and `PASS` in `certificates/linear/runs/verified/variation.txt`; `all far [4.15675801 8.16700423 6.22598484 6.54760392 5.52683615]` and `PASS` in `transport.txt`; `below 10^30, fraction <= 0.021601512001`, `below 10^37, fraction <= 0.234072000001`, `positive and frozen outer fractions 0.069120000000 0.100000000000` in `verified/disc.log`.

## Computations 6.1 and 14.1 · Separation of the remaining spectrum

Program: `certificates/oscillation/proof/joint.cpp` through `sep-verified.sh` (directed binary64, errors charged to the diagonal). Inputs: the field, `certificates/oscillation/runs/base_spline.npz` and the separation meshes listed in `proof/inputs.sha256`. The separation runs and the crossing below read the cached spline fields and the compiled libraries under `runs/`, which a clean copy does not contain. Build them first, in `certificates/oscillation` (about three minutes on one core):

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
sha256sum -c proof/inputs.sha256
bash proof/build.sh base
bash proof/source.sh >proof/source.txt
for m in jet U Z; do bash proof/base.sh $m 0 cached >proof/base-$m.txt; done
for m in sep1 sep2; do bash proof/base.sh $m >proof/base-$m.txt; done
bash proof/build.sh modes output
```

Then, for each harmonic K and parity:

```bash
bash sep-verified.sh K PARITY P    # P = 7 for K = 1..3 and 12, 6 for K = 4, 5 for K = 5..11
```

Records `proof/sep-KPARITY.txt` for K = 1, …, 12 and both parities; decisive lines of the form `COMPLETE 1 e 7 q 1 upper 0.1605245068819127`, `COMPLETE 1 o 7 q 0 upper 0.21919184687211443` and, for the second harmonic, `COMPLETE 2 e 7 q 0 upper 0.16771492652765632` and `COMPLETE 2 o 7 q 0 upper 0.1671067359438307`.

The cells of these records charge the remainder of the polynomial projection with the projection Poincaré constants of Section 14.1 (`fem.Cells.MUP` in `tools/fem.py`, used by `proof/cells.py`). `python3 -B proof/projpoinc.py` in `certificates/oscillation` proves them in exact rational arithmetic in about a second and ends with `projection Poincare constants certified for m = 0 .. 8`; `python3 -B proof/projpoinc.py control` must fail to prove the bound slightly above each zero. `proof/rotate.py` repeats both for m = 1, …, 4 at the head of `proof/rotation-1e.txt` and `proof/rotation-2-12.txt` (`Poincare projection 2 80.762914 certified, control fails`). The second-harmonic constants of Computation 14.1 use `sharp.txt` above (`.304937`, `.0000143496`).

## Computations 6.2, 6.3 and 6.4 · The crossing

Programs in `certificates/oscillation/proof`: `jet.sh` and `double.sh` (directed binary64 with MPFR elementary functions; Gauss rules with Gram errors checked exactly), `modes.sh` (fixed modes, distances and changes), `chain.py` and `final.sh` (exact rationals). Inputs: the `jetC*`, `sharpU*`, `sharpZ*`, `patchU*`, `patchZ*`, `doubleC_data` and `modeC` arrays. Run the prerequisite block of Computation 6.1 first. In `certificates/oscillation`:

```bash
sha256sum -c proof/inputs.sha256
bash proof/build.sh jet double
bash proof/jet.sh jet >proof/test-jet.txt
bash proof/jet.sh U >proof/test-U.txt
bash proof/jet.sh Z >proof/test-Z.txt
bash proof/jet.sh patchU >proof/test-patchU.txt
bash proof/jet.sh patchZ >proof/test-patchZ.txt
bash proof/double.sh >proof/test-double.txt
bash proof/build.sh modes output
bash proof/modes.sh compression products >proof/fixed.txt
bash proof/modes.sh distance-U distance-Z >proof/distance.txt
bash proof/modes.sh changes-U >proof/change-U.txt
bash proof/modes.sh changes-Z >proof/change-Z.txt
bash proof/chain.sh >proof/chain.txt
bash proof/final.sh >proof/final.txt
```

Decisive lines: `COMPLETE jet 536 49 26264`, `COMPLETE U 766 51 39066`, `COMPLETE Z 652 55 35860`, `COMPLETE patchU 766 51 39066`, `COMPLETE patchZ 652 55 35860`, `COMPLETE double 536 49 26264` in the `test-*.txt` records; `PASS products` in `fixed.txt`; `PASS distance-Z` in `distance.txt`; `PASS changes-U` and `PASS changes-Z` in the change records; `PASS exact scalar consequences` in `chain.txt` and `final.txt`. In Section 6 of the paper, the first test of the derivative of the reference (bounds .000334 and .00920) is `eleventh` in `tools/refine.py`, and the sharper test, which uses (speed) itself, is in `tools/tight.py`; both are called from `proof/chain.py`. The bound .000042 on the change of the pairing per unit parameter and the slope Re μ′ > .007 are checked by `local` in `tools/closing.py`, also called from `proof/chain.py`, with the coarser bounds .0004 and .15, which (speed) implies as well. The traversal controls `bash proof/control.sh` must reproduce `proof/control.txt`, in which every altered input is rejected.

## Computation 7.1 · Side, frequency and energy

Programs: `certificates/linear/runs/verified/mean-full.sh` and `mean-extra.sh` (directed binary64), `mean-gate.py` (exact rationals); `certificates/oscillation/proof/output.sh`; `verified/scalars.sh` and `verified/side.py` (exact rationals). Inputs: `certificates/linear/data/mean.npz`, `mean_adj.npz`, `mean_imag.npz`, `modeC.npz`. In `certificates/linear`:

```bash
bash runs/verified/mean-full.sh primal >runs/verified/mean-primal.log 2>&1
bash runs/verified/mean-full.sh real >runs/verified/mean-real.log 2>&1
bash runs/verified/mean-full.sh imag >runs/verified/mean-imag.log 2>&1
for x in transport imaginary ends ring; do bash runs/verified/mean-extra.sh $x >runs/verified/mean-$x.txt; done
python3 -B runs/verified/mean-gate.py >runs/verified/mean-gate.txt
```

then `bash proof/output.sh >proof/output.txt` in `certificates/oscillation`, and in `certificates/`

```bash
bash verified/scalars.sh >verified/scalars.log
python3 -B verified/side.py | cmp - verified/side.log
```

Decisive lines: `PASS fixed and incident mean, both phases, including traversal controls` in `mean-gate.txt`; `COMPLETE 535 116 62060` in `output.txt`; `PASS, degree 12 at binary endpoints and 10 for dilation rejected` in `verified/scalars.log`; in `verified/side.log` the strict intervals `Re F_sigma .0015649494 .0043420920`, `lambda_sigma .0158556 .0453862` and `energy slope 17.8762 51.3997`.

## Floating-point programs

Floating-point solvers produced the arrays above, the trial modes and the subdivision trees, bases and preconditioners that the verified programs read. Each such output is checked a posteriori by a verified program, so these producers supply no part of the proof. They are kept where a verified check reads their output, because the index binds the tree as one record. Earlier short checks that no verified program reads (`check.sh` and its logs), the pilot, initial and coarse runs that preceded the records, and an unused reader of the scalar hand-off were removed for this release.

## Records of this release

Every record that the joint replay reads was regenerated for this release with the shipped programs, after the floating-point checks of Appendix A were added to every compiled program that accepts a result. Such a program clears the floating-point status flags when it starts and tests invalid operation, overflow and division by zero before it prints an accepting line; if one was raised it stops with a nonzero exit status and without that line. Every running maximum and minimum rejects a NaN or passes it on to that test. All full runs were repeated: the base programs, the 203 kernel members (about fourteen core-hours) and their checks, the energy counts, the 137 observation charts (about twelve core-hours) and their joins, the separation runs and the crossing, the mean traversals and every shorter record.

The flag test stopped one run. In the base program of the infinite charts, the block product of ball matrices of FLINT 3.6 multiplies uninitialised doubles in the rows and columns of zero radius and then discards them, which raises the invalid and overflow flags. No accepted value depended on them. `verified/base/packet.hpp` now uses FLINT's classical product, and the rerun gave the same output apart from timing.

The released versions are kept unchanged in [`certificates/historical/`](certificates/historical/), at the same paths, with a register of both digests. No program reads them. No verdict changed. Apart from timings, memory, temporary folder names and the digests of changed files, the regenerated records differ from them as follows.

- The 203 kernel members reproduce every V record exactly. The compiler line differs where a member was built with the other compiler. The cover check now reports "targets missed by the subdivision search" and "members run on a prefix of their targets 0", where it reported "missed while steering" and 22 interrupted members: the members that cover only a prefix of their targets were run with `TARGETS` set, so they stop by themselves at the same place instead of being stopped from outside.
- In five of the 137 observation charts (35, 48, 67, 111 and 112) and in the files that collect them (`proof/long_a.txt`, `prices_a.txt`, `central_a.log` and `harmonic-timing.txt` in `certificates/exterior/flux`), some low digits of floating-point proposals differ. They depend on the floating-point library of the machine. Every bound built from a proposal is enclosed and checked again.
- In `certificates/linear/runs/verified/variation-control.txt` the last digit of one printed number of the control differs; the control is rejected in both.
- The released mean traversal logs began with a start that failed because an array was missing, followed by the complete run. The new logs hold the complete run only.
- `certificates/exterior/tail/runs/tail_phi_800.txt` no longer has a line of numerical sizing that an earlier version of the program printed.
- `certificates/oscillation/proof/final.txt` and `verified/disc.log` name the base array `base_spline.npz`.
- The released cell files and separation records charged the projection remainder on cells of degree two and more with the constants M(m) of `tools/poinc.py`, which exceed the projection constants for m ≥ 2. The cells for k = 1, 2, 3 were recomputed with the certified constants of Section 14.1, with the same partition and degrees, and the six separation runs repeated. The uppers for k = 2 rose to .167714927 (even) and .167106736 (odd), below the target .195179111; those for k = 1 and 3 are unchanged in the digits printed in the paper. `proof/projpoinc.py` is new; `proof/rotate.py` checks the constants at the head of each rotation record, and one new control in `verified/controls.py` replaces a projection constant by the larger M(2) and must be rejected.

The return input `certificates/linear/runs/verified/return-input.zip` packs the logs of spatial members 27 to 55, as the released archive did; `tools/verified_rows.py --snapshot` rebuilds `data/verified_rows.h` from them byte for byte.

The transcriptions in [RECORDS.md](certificates/RECORDS.md) and the earlier runs directly in `verified/base/` were not rerun. No program of the replay reads them. In them, lines starting `=== ` that record how a run was launched were removed, and the absolute working directory in paths was replaced by `.`. Two comments in `certificates/exterior/far3/far3.cpp` and `near3.cpp` still carry a date, because the member logs record the digests of these sources. The hashing salt in `certificates/oscillation/tools/shared.py` keeps an earlier label, because the digest stored inside `base_spline.npz` depends on it.

## Short replay of this release

On a fresh copy of `certificates/`, with the arrays linked from the release data, the following ran on one core in under two minutes. `sha256sum -c` passed for `verified/PINS.sha256` and `SHA256SUMS`. The outputs of `verified/inputs.py`, `verify.py`, `controls.py`, `disc.py`, `side.py`, `verified/scalars.sh` and `verified/base/derivcheck.sh` are identical to their records. So are those of `balance_check.py`, `certificates/exterior/serial/verify.py`, `tail_exact.py`, `tail_phi.py 800`, `bash verified.sh returnrows` and `mean-gate.py`. `enclosed_check.py` (both forms) and the direct replay of one member differ from their records only in the line giving seconds and peak memory and, for the direct replay, in the compiler line, since that copy had clang++. `close_split.py` and `close_interval.py` end in `PASS EXACT INEQUALITIES` and `PASS EXACT INEQUALITIES ON I`. The full runs are described in the sections above. This short replay was run before the cells and separation records for k = 1, 2, 3 were recomputed with the projection constants of Section 14.1. On a fresh copy of the final `certificates/`, with the arrays linked, `sha256sum -c` passed for both lists, and the outputs of `verified/verify.py` (38 seconds on one core), `inputs.py`, `disc.py` and `side.py` are identical to their records; `rotate.poincare()` reproduces the first four lines of `proof/rotation-1e.txt`, and `proof/projpoinc.py control` fails as it must. `verified/controls.py` was run on the recomputed records before they were copied into this release (record `verified/controls.log`), not on this copy.

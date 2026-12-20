# A Hopf bifurcation in the wake of a circular cylinder

For the two-dimensional Navier–Stokes equations outside a disc, with a uniform stream at infinity and no slip on the disc, the paper proves that there is a real analytic branch of reflection-symmetric steady solutions for diameter Reynolds numbers from 46.88 to 46.98. A simple conjugate pair of eigenvalues of the linearisation crosses the imaginary axis exactly once on 46.9216 ≤ Re_D ≤ 46.9342, at a diameter Reynolds number between 46.9279214 and 46.9279524 with Strouhal number between 0.11607050 and 0.11607069. Galdi's conditions for a Hopf bifurcation hold there, in the form stated in the paper, which carries out the bifurcation reduction itself. Near the crossing, time-periodic solutions exist exactly on the side of higher Reynolds number, are unique up to time translation, and their frequency and Strouhal number increase with the Reynolds number. The proof is computer-assisted. Lean checks that Theorem A follows from two published theorems, the certified computations, checks of stored data and analytic steps proved in the paper; see [Formal verification](#formal-verification). It claims nothing about stability, and nothing about whether this is the first or the only instability of the steady branch.

Paper: ([doi:10.5281/zenodo.25445417](https://doi.org/10.5281/zenodo.25445417))

## Contents

- [Lean project](lean/) and [verification record](VERIFY.md), with the [cell and mesh files](data/cells/) that it reads when compiled
- [Paper](paper/paper.pdf) and [self-contained LaTeX source](paper/paper.tex)
- [Replay guide](REPLAY.md), organised by computation number: for each computation of the paper the verified program, its inputs, the command, the record of the full run and its decisive lines; also how every record of this release was regenerated, and the short replay
- [Programs, records and the smaller inputs](certificates/): the steady residual programs and the joint replay in [`certificates/verified`](certificates/verified/), the energy, source and mean computations in [`linear`](certificates/certificates/linear/), the Oseen kernel and observation computations in [`exterior`](certificates/certificates/exterior/), and the spectral and response computations in [`oscillation`](certificates/certificates/oscillation/)
- [Historical records](certificates/historical/): the versions of the first release that the regenerated records replace, kept for provenance
- [SHA-256 digests of the 46 input arrays](data-arrays.sha256), [the layout of the approximate field](DATA.md) and [the script that builds the archive of the arrays](make-data-archive.sh)
- [SHA-256 manifest](SHA256SUMS) of the files listed in it, excluding itself, README.md and CITATION.cff

The 46 input arrays (1.44 GB) are not in this repository. They are in a separate data deposit ([doi:10.5281/zenodo.25445345](https://doi.org/10.5281/zenodo.25445345)). Extract its archive in `certificates/` before replaying. From a clean copy run `sha256sum -c --quiet SHA256SUMS`, then follow [REPLAY.md](REPLAY.md). The joint replay of all records takes about a minute; the full runs take many core-hours and are described per computation.

## Formal verification

[`Karman.Wake.cylinder_wake_rem24`](lean/Karman/ConcreteWakeRem24.lean) proves [`Karman.Wake.CylinderWake`](lean/Karman/Statement.lean), the statement of Theorem A for the objects defined in Lean: the exterior domain, the spaces of Section 2, Galdi's conditions, the steady branch, the eigenvalue crossing and the periodic family, with every number of Theorem A. It also states the crossing derivatives and λ_σ, ω_σ for the normalisation by p of Section 7. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The [verification record](VERIFY.md) gives the commands, the pins, the source digest and what was run. Run Lake commands in `lean/`.

Lean checks that Theorem A follows from two published theorems, the certified computations, six facts of the stored data and the analytic steps listed below. The analytic steps are proved in the paper and are hypotheses of the Lean theorem; Lean does not check their proofs. The conclusion does not mention the hypotheses, so the theorem says something about the flow only through the truth of its hypotheses for the intended objects: for (a) and (b) this is the content of the cited theorems and of the runs in this repository, for (c) that of the sections named, and (d) is checked by Lean's evaluator rather than its kernel.

### (a) Published theorems

| Hypothesis | Statement | Reference |
|---|---|---|
| `galdi` | The spectrum of the exterior Oseen operator is countable, consists of eigenvalues of finite multiplicity and accumulates only at 0. | G. P. Galdi, Arch. Ration. Mech. Anal. 222 (2016), Prop. 3.3 |
| `periodFredholm` | The periodic operator ω∂_τ − L₀ is Fredholm of index zero. | Galdi (2016), Lemma 3.5 |

### (b) Certified computations

Each is the comparison that a program asserts on stored data, stated in Lean for the exact quantities. Folders are relative to `certificates/certificates` (`oscillation`) and `certificates` (`verified`).

| Hypotheses | Statement | Folder | Paper |
|---|---|---|---|
| `hChain`, `hJet` | jet chain and trial-field tests | `oscillation/proof` | Computation 6.2 |
| `h34`, `h5`, `hMove` | weights of the moving trial fields | `oscillation/proof` | Computation 6.3 |
| `hCell`, `hMassCell` | kernel cell sums; mass of the compressed polynomial | `oscillation/proof` | Computation 6.4, Section 7 |
| `hMesh`, `hJoin`, `hChart`, `hBX` | change of the base with the parameter, and after its linear term | `verified/base` | Computation 14.1 |
| `h1`, `hSo1`, `hCs`, `hSes`, `hSos`, `hC12`, `hSe`, `hSo` | cell and separation records for k = 1, …, 12 | `oscillation/proof` | Computation 6.1 |
| `hStrip` | signed envelope of the base on the spline | `verified/base` | Computation 3.1 |
| `hP` | projection Poincaré constants, degrees 2–7 | `oscillation/proof` (`projpoinc.py`) | Section 14.1, A.5 |

### (c) Analytic steps proved in the paper

| Hypothesis | Step | Proved in |
|---|---|---|
| `image`, `difference` | steady fixed point: image and contraction | Sections 3, 4 |
| `lift` | agreement of the two estimates at the fixed point | Section 4.5 |
| `kernel` | steady chart, index and identification | Section 4.6 |
| `hReg₂` | regularity and bound of the steady correction | Sections 4.6, 5 |
| `steadyDeriv`, `speedDeriv` | parameter derivatives of the steady correction | Sections 5, 6.3 |
| `blocksD` | null lift and data of the reflection-even block | Sections 2, 6 |
| `patch` | corrected modes at the zero | Sections 6.3, 14.4 |
| `means` | mean responses with fixed and changed force and output | Sections 7, 15.2–15.5 |
| `second` | second-harmonic response | Sections 7, 15.1 |
| `reduction` | phase coordinates and Fourier data of the reduction | Sections 2.3, 7 |
| `hOuter` | ‖DU‖ ≤ 4.5·10⁻⁴ and \|U\|² ≤ 1.1 for the base velocity at r ≥ e^{ξ₁₆₇} ≈ 1.797·10⁵ (ξ₁₆₇ the 167th log-radius knot of the spline mesh), off finitely many circles and lines | Sections 9.3, 14.1 |

### (d) Data facts

| Hypotheses | Statement | Checked by |
|---|---|---|
| `hFW`, `hSW` | digit facts (flux and slope words) of the stored spline file | `#guard` |
| `hDs`, `hRs` | record and row facts of the cell and mesh files for k = 2, …, 11 | `#guard` |
| `hD12`, `hR12` | record and row facts of the cell and mesh files for k = 12 | `#guard` |

The files are fixed by their SHA-256 digests. These facts are decidable, and they are checked by `#guard` when the files are compiled, that is by Lean's evaluator, not by the kernel.

The remaining arguments are data: the stored trial and compressed archives, fixed by their SHA-256 digests, and abstract objects pinned by the hypotheses.

### Results and Lean names

| Result | Lean name (in `lean/Karman/Statement.lean` unless stated) |
|---|---|
| Theorem A | `Karman.Wake.cylinder_wake_rem24` (`lean/Karman/ConcreteWakeRem24.lean`), conclusion `CylinderWake` |
| Intervals I, J | `I`, `J` |
| (i) steady branch, (H1′), decay | `SteadyBranch`, `Steady`, `H1`, `UniformDecay` |
| (i) bounds on g | `WakeBounds`, `correction` |
| (ii) simple pair, single crossing, λ₀, ω₀, Re_D | `Crossing`, `Simple` |
| (ii) (H2′), (H3′) | `H2`, `Resolvent` |
| (ii), (iii) periodic family, side, uniqueness, monotonicity, derivatives | `Family`, `Periodic`, `Translate` |
| St, Re_D, K_osc | `St`, `ReD`, `K` |

## Licence

The code, including the Lean project, is licensed under [Apache-2.0](LICENSE). The paper in `paper/`, including its source, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Five Lean files adapt lemmas of [OpenAI mathematics code](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) under Apache-2.0: [CompactOverlap](lean/Karman/CompactOverlap.lean), [FourierUnique](lean/Karman/FourierUnique.lean), [RotationFredholm](lean/Karman/RotationFredholm.lean), [SymMass](lean/Karman/SymMass.lean) and [TestLinear](lean/Karman/TestLinear.lean) name the original files by their paths under `lean/` of that repository. Mathlib and the libraries the programs use retain their own licences.

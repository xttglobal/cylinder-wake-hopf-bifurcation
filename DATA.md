# Layout of the approximate field

The approximate field C of Section 3 of the paper is stored in `certificates/oscillation/runs/base_spline.npz` of the data deposit, with a second copy at `certificates/linear/data/base_spline.npz`. Its SHA-256 digest is in [data-arrays.sha256](data-arrays.sha256). Paths are relative to `certificates/`, as in [REPLAY.md](REPLAY.md). All numbers are binary64 and are used as exact binary numbers.

## Inner spline

- The stream and the Bernoulli variable are tensor splines of degree 12 in ξ = log r and θ.
- `bx` holds the simple radial breaks; each end has multiplicity 13.
- For radial row `i` the angular mesh is `m<lev[i]>`, in units of 11θ/π, with twelve extra reflected knots beyond each end.
- The six rows of `C` multiply powers 0, …, 5 of h_λ = λ − λ_c about the stored centre.
- Within each row, take `i` in increasing order, the stream first (omit `i` = 0, 1), then the Bernoulli variable.
- With N angular functions numbered from zero, visit `j` in increasing order. Consume one coefficient per orbit under j ↔ 11 − j in the first twelve indices and j ↔ 2N − 13 − j in the last twelve, and copy it to the partner with the sign of the extension (odd for the stream, even for the Bernoulli variable). Other orbits are singletons.
- The last five entries of each row are F_wake, A_2, D_2, A_4, D_4 in the same power convention. The paper writes F = F_wake(h_λ).

## Outer wake terms

The seven rows of `data` multiply increasing powers of h_λ/H_b, with H_b the stored number .02500000001. Each row holds, in order:

- s_f;
- the coefficients of A_j in lexicographic order (j, k), 2 ≤ j ≤ 6, 0 ≤ k ≤ ⌊j/2⌋;
- blocks of 95 Chebyshev coefficients, in increasing order, for T_n(2v/9 − 1): first W_jk in the same order except (2, 1), then (J_b)_jk from j = 3 on, except (3, 1).

The outer rows are read by `unpack` in `certificates/oscillation/tools/wakestore.py`. The base programs of Computation 3.1 and `verified/disc.py` read the whole array.

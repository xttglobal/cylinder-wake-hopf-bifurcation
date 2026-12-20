import Karman.Hermite1D

/-! # The one-dimensional C⁰ basis of degree 6 on a knot vector

The auxiliary fields `H`, `Q` of the karman programs are tensor sums of one-dimensional C⁰ functions
(`notes/lean/trial-layer-spec.md`, Part D; programs: fb00dd7 `rigour/certificates/oscillation/tools/fem.py`,
`local1` and `Fem.number`, and `cert2.py`, `shapes`, both with `p = 7`). This module is the one-dimensional
layer, for a knot vector `t : ℕ → ℝ` with `t 0 < t 1 < … < t n`, built from the machinery of
`Karman.Hermite1D` (`hev`, `piece`, `twoCell`, `knotGen`, `LipOn`).

* Reference shapes on `[0,1]`: `shape0 0 = 1 − s`, `shape0 1 = s`, `shape0 (n+2) = 4 s(1−s) P_n(2s−1)`,
  `n = 0..4` (`P_n(2s−1) = legS n s`, the shifted Legendre polynomial of `Hermite1D`); no `h`-scaling. Each is
  Horner evaluation of the integer list `coef0 α` (the program's `c0`).
* Global functions: `hatFn t n i` (knot `i`: `s` on cell `i−1`, `1 − s` on cell `i`), `bub0Fn t i m` (cell `i`,
  shape `m + 2`, `m = 0..4`), and `basis0 t n k` indexed by the program's 1-D dof number: `6 i` is the value dof
  of knot `i`, `6 i + 1 + m` bubble `m` of cell `i`. The local dofs of cell `i` are
  `local0 i α = 6 i + (0, 6, 1, 2, 3, 4, 5)[α]` (the program's `one(n, 1, 5)`).
* Proved: Lipschitz bounds with the explicit constant `lip0 t a` (on `Icc (t 0) (t n)` for every dof `a ≤ 6n`,
  on `Ici (t 0)` for `a < 6n`), values at the knots, vanishing left and right of the support, vanishing on a
  cell off its seven local dofs, the cell representation `basis0 t n (local0 i α) = shape0 α ((x − t i)/h_i)`,
  and the reindexing of a sum over all dofs to the local dofs of a cell.
-/

noncomputable section
namespace Karman.C0Basis1D
open Set
open Karman.Hermite1D

/-! ## Reference shapes -/

/-- The bubble `4 s(1−s) P_n(2s−1)`. -/
def bubble0 (n : ℕ) (s : ℝ) : ℝ := 4 * s * (1 - s) * legS n s

/-- The seven reference shapes `shape0 α`, `α = 0..6` (zero for `α ≥ 7`, never used). -/
def shape0 : ℕ → ℝ → ℝ
  | 0 => fun s => 1 - s
  | 1 => fun s => s
  | 2 => bubble0 0
  | 3 => bubble0 1
  | 4 => bubble0 2
  | 5 => bubble0 3
  | 6 => bubble0 4
  | _ => fun _ => 0

/-- Integer coefficient lists of the shapes, lowest degree first (the program's `c0` for `p = 7`). -/
def coef0 : ℕ → List ℝ
  | 0 => [1, -1]
  | 1 => [0, 1]
  | 2 => [0, 4, -4]
  | 3 => [0, -4, 12, -8]
  | 4 => [0, 4, -28, 48, -24]
  | 5 => [0, -4, 52, -168, 200, -80]
  | 6 => [0, 4, -84, 440, -920, 840, -280]
  | _ => []

theorem legS_four (s : ℝ) : legS 4 s = 70 * s ^ 4 - 140 * s ^ 3 + 90 * s ^ 2 - 20 * s + 1 := by
  simp [legS, Finset.sum_range_succ, Nat.choose]; ring

theorem shape0_eq_hev (α : ℕ) (s : ℝ) : shape0 α s = hev (coef0 α) s := by
  obtain ⟨l0, l1, l2, l3⟩ := legS_explicit s
  have l4 := legS_four s
  match α with
  | 0 => simp only [shape0, coef0, hev]; ring
  | 1 => simp only [shape0, coef0, hev]; ring
  | 2 => simp only [shape0, coef0, hev, bubble0, l0]; ring
  | 3 => simp only [shape0, coef0, hev, bubble0, l1]; ring
  | 4 => simp only [shape0, coef0, hev, bubble0, l2]; ring
  | 5 => simp only [shape0, coef0, hev, bubble0, l3]; ring
  | 6 => simp only [shape0, coef0, hev, bubble0, l4]; ring
  | _ + 7 => rfl

/-- Values of the shapes at `0` and `1`. -/
theorem coef0_table :
    hev (coef0 0) 0 = 1 ∧ hev (coef0 0) 1 = 0 ∧ hev (coef0 1) 0 = 0 ∧ hev (coef0 1) 1 = 1 := by
  norm_num [coef0, hev]

theorem bub0_table (m : ℕ) (hm : m < 5) : hev (coef0 (m + 2)) 0 = 0 ∧ hev (coef0 (m + 2)) 1 = 0 := by
  interval_cases m <;> norm_num [coef0, hev]

theorem sumAbs_nonneg (l : List ℝ) : 0 ≤ sumAbs l := by
  induction l with
  | nil => simp [sumAbs]
  | cons c cs ih => simp only [sumAbs]; positivity

/-! ## The global functions -/

section Global
variable (t : ℕ → ℝ)

/-- Shape `α` placed on cell `j` (a polynomial on ℝ; only its values on the cell are used). -/
def cellFn0 (j α : ℕ) : ℝ → ℝ := piece (t j) (hk t j) 1 (coef0 α)

/-- Lipschitz constant of `cellFn0 t j α` on cell `j`: `|1/h| · Σ|coefficients of the derivative|`. -/
def cellLip0 (j α : ℕ) : ℝ := |1 / hk t j| * sumAbs (dco (coef0 α))

/-- Hat function of knot `i`: shape `1` (`s`) on cell `i − 1`, shape `0` (`1 − s`) on cell `i`. -/
def hatFn (n i : ℕ) : ℝ → ℝ := knotGen t (cellFn0 t) n i 1 0

/-- Bubble `m` (`m = 0..4`, shape `m + 2`) of cell `i`. -/
def bub0Fn (i m : ℕ) : ℝ → ℝ :=
  twoCell (t i) (t i) (t (i + 1)) (cellFn0 t i (m + 2)) (cellFn0 t i (m + 2))

/-- Global basis function of 1-D dof `k`: `6 q` the hat of knot `q`, `6 q + 1 + m` bubble `m` of cell `q`. -/
def basis0 (n k : ℕ) : ℝ → ℝ :=
  if k % 6 = 0 then hatFn t n (k / 6) else bub0Fn t (k / 6) (k % 6 - 1)

/-- The explicit Lipschitz constant of `basis0 t n a`. -/
def lip0 (a : ℕ) : ℝ :=
  if a % 6 = 0 then max (cellLip0 t (a / 6 - 1) 1) (cellLip0 t (a / 6) 0)
  else cellLip0 t (a / 6) (a % 6 + 1)

/-- Local offsets `(0, 6, 1, 2, 3, 4, 5)[α]`. -/
def off0 : ℕ → ℕ
  | 0 => 0 | 1 => 6 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | _ => 0

/-- Dof number of local shape `α` on cell `i`. -/
def local0 (i α : ℕ) : ℕ := 6 * i + off0 α

theorem cellLip0_nonneg (j α : ℕ) : 0 ≤ cellLip0 t j α :=
  mul_nonneg (abs_nonneg _) (sumAbs_nonneg _)

theorem lip0_nonneg (a : ℕ) : 0 ≤ lip0 t a := by
  unfold lip0
  split_ifs
  · exact (cellLip0_nonneg t _ _).trans (le_max_left _ _)
  · exact cellLip0_nonneg t _ _

theorem cellFn0_left (j α : ℕ) : cellFn0 t j α (t j) = hev (coef0 α) 0 := by
  simp [cellFn0, piece]

theorem cellFn0_right {j : ℕ} (α : ℕ) (h : t j < t (j + 1)) :
    cellFn0 t j α (t (j + 1)) = hev (coef0 α) 1 := by
  simp only [cellFn0, piece, one_mul]
  rw [show (t (j + 1) - t j) / hk t j = 1 from div_self (sub_pos.mpr h).ne']

theorem cellFn0_lip {j : ℕ} (α : ℕ) (h : t j < t (j + 1)) :
    LipOn (cellLip0 t j α) (cellFn0 t j α) (Icc (t j) (t (j + 1))) :=
  lipOn_piece (a := t j) (b := t (j + 1)) 1 (coef0 α) h

theorem cellFn0_eq_shape0 (j α : ℕ) (x : ℝ) :
    cellFn0 t j α x = shape0 α ((x - t j) / hk t j) := by
  simp [cellFn0, piece, shape0_eq_hev]

theorem basis0_hat (n q : ℕ) : basis0 t n (6 * q) = hatFn t n q := by
  simp [basis0, show 6 * q % 6 = 0 by omega, show 6 * q / 6 = q by omega]

theorem basis0_bub (n q m : ℕ) (hm : m < 5) : basis0 t n (6 * q + (m + 1)) = bub0Fn t q m := by
  simp [basis0, show (6 * q + (m + 1)) % 6 = m + 1 by omega, show (6 * q + (m + 1)) / 6 = q by omega]

theorem lip0_hat (q : ℕ) : lip0 t (6 * q) = max (cellLip0 t (q - 1) 1) (cellLip0 t q 0) := by
  simp [lip0, show 6 * q % 6 = 0 by omega, show 6 * q / 6 = q by omega]

theorem lip0_bub (q m : ℕ) (hm : m < 5) : lip0 t (6 * q + (m + 1)) = cellLip0 t q (m + 2) := by
  simp [lip0, show (6 * q + (m + 1)) % 6 = m + 1 by omega, show (6 * q + (m + 1)) / 6 = q by omega]

theorem basis0_cases (n a : ℕ) :
    (∃ q, a = 6 * q ∧ basis0 t n a = hatFn t n q ∧ lip0 t a = max (cellLip0 t (q - 1) 1) (cellLip0 t q 0)) ∨
    ∃ q m, m < 5 ∧ a = 6 * q + (m + 1) ∧ basis0 t n a = bub0Fn t q m ∧ lip0 t a = cellLip0 t q (m + 2) := by
  by_cases h : a % 6 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, a = 6 * q := ⟨a / 6, by omega⟩
    exact Or.inl ⟨q, rfl, basis0_hat t n q, lip0_hat t q⟩
  · obtain ⟨q, m, hm, rfl⟩ : ∃ q m, m < 5 ∧ a = 6 * q + (m + 1) := ⟨a / 6, a % 6 - 1, by omega, by omega⟩
    exact Or.inr ⟨q, m, hm, rfl, basis0_bub t n q m hm, lip0_bub t q m hm⟩

variable {t} {n : ℕ} (ht : ∀ j < n, t j < t (j + 1))
include ht

/-! ## Lipschitz bounds -/

theorem hat_mid_lip {i : ℕ} (hi : 0 < i) (hin : i < n) :
    LipOn (max (cellLip0 t (i - 1) 1) (cellLip0 t i 0)) (hatFn t n i) univ := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h0 := ht j (by omega)
  have h1 := ht (j + 1) hin
  rw [hatFn, knotGen_mid t _ 1 0 hin]
  simp only [Nat.add_sub_cancel]
  obtain ⟨a0, a1, c0, c1⟩ := coef0_table
  exact twoCell_lip_univ ((cellLip0_nonneg t j 1).trans (le_max_left _ _)) h0.le h1.le
    ((cellFn0_lip t 1 h0).mono_K (le_max_left _ _)) ((cellFn0_lip t 0 h1).mono_K (le_max_right _ _))
    (by rw [cellFn0_left, c0]) (by rw [cellFn0_right t 1 h0, cellFn0_left, c1, a0])
    (by rw [cellFn0_right t 0 h1, a1])

theorem hat_zero_lip (hn : 0 < n) : LipOn (cellLip0 t 0 0) (hatFn t n 0) (Ici (t 0)) := by
  have h0 := ht 0 hn
  rw [hatFn, knotGen_zero]
  have L := cellFn0_lip t 0 h0
  exact twoCell_lip_Ici (cellLip0_nonneg t 0 0) le_rfl h0.le (L.mono_set (Icc_subset_Icc le_rfl h0.le)) L rfl
    (by rw [cellFn0_right t 0 h0, coef0_table.2.1])

theorem hat_last_lip (hn : 0 < n) : LipOn (cellLip0 t (n - 1) 1) (hatFn t n n) (Iic (t n)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h0 := ht j (by omega)
  rw [hatFn, knotGen_last]
  simp only [Nat.add_sub_cancel]
  exact twoCell_lip_Iic (cellLip0_nonneg t j 1) h0.le (cellFn0_lip t 1 h0)
    (by rw [cellFn0_left, coef0_table.2.2.1])

theorem bub0_lip {i m : ℕ} (hm : m < 5) (hi : i < n) :
    LipOn (cellLip0 t i (m + 2)) (bub0Fn t i m) univ := by
  have h := ht i hi
  have L := cellFn0_lip t (m + 2) h
  obtain ⟨b0, b1⟩ := bub0_table m hm
  exact twoCell_lip_univ (cellLip0_nonneg t i _) le_rfl h.le (L.mono_set (Icc_subset_Icc le_rfl h.le)) L
    (by rw [cellFn0_left, b0]) rfl (by rw [cellFn0_right t _ h, b1])

/-- Every dof other than the hat of the last knot: Lipschitz on `[t 0, ∞)`. -/
theorem basis0_lip_Ici (hn : 0 < n) {a : ℕ} (ha : a < 6 * n) :
    LipOn (lip0 t a) (basis0 t n a) (Ici (t 0)) := by
  rcases basis0_cases t n a with ⟨q, rfl, e, el⟩ | ⟨q, m, hm, rfl, e, el⟩ <;> rw [e, el]
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact (hat_zero_lip ht hn).mono_K (le_max_right _ _)
    · exact (hat_mid_lip ht hq (by omega)).mono_set (subset_univ _)
  · exact (bub0_lip ht hm (by omega)).mono_set (subset_univ _)

/-- Every dof: Lipschitz on `[t 0, t n]`. -/
theorem basis0_lip_Icc (hn : 0 < n) {a : ℕ} (ha : a ≤ 6 * n) :
    LipOn (lip0 t a) (basis0 t n a) (Icc (t 0) (t n)) := by
  rcases basis0_cases t n a with ⟨q, rfl, e, el⟩ | ⟨q, m, hm, rfl, e, el⟩ <;> rw [e, el]
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ((hat_zero_lip ht hn).mono_K (le_max_right _ _)).mono_set Icc_subset_Ici_self
    rcases (show q = n ∨ q < n by omega) with rfl | hqn
    · exact ((hat_last_lip ht hn).mono_K (le_max_left _ _)).mono_set Icc_subset_Iic_self
    · exact (hat_mid_lip ht hq hqn).mono_set (subset_univ _)
  · exact (bub0_lip ht hm (by omega)).mono_set (subset_univ _)

/-! ## Values at the knots and supports -/

theorem hat_at_knot (hn : 0 < n) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    hatFn t n i (t k) = if k = i then 1 else 0 := by
  obtain ⟨a0, a1, c0, c1⟩ := coef0_table
  unfold hatFn
  exact knotGen_at_knot (cellFn0 t) ht hn hi hk (fun j _ => by rw [cellFn0_left, c0])
    (fun j hj => by rw [cellFn0_right t 0 (ht j hj), a1]) (fun j _ => by rw [cellFn0_left, a0])
    (fun j hj => by rw [cellFn0_right t 1 (ht j hj), c1])

theorem bub0_at_knot {i k m : ℕ} (hm : m < 5) (hi : i < n) (hk : k ≤ n) : bub0Fn t i m (t k) = 0 := by
  obtain ⟨b0, b1⟩ := bub0_table m hm
  have h := (ht i hi).le
  rcases (show k ≤ i ∨ i + 1 ≤ k by omega) with hki | hki
  · exact twoCell_of_le_a le_rfl (by rw [cellFn0_left, b0]) (t_mono ht hki hi.le)
  · exact twoCell_of_ge_c le_rfl h rfl (by rw [cellFn0_right t _ (ht i hi), b1]) (t_mono ht hki hk)

/-- A basis function other than the hat of knot `k` vanishes at knot `k`. -/
theorem basis0_at_knot (hn : 0 < n) {a k : ℕ} (ha : a ≤ 6 * n) (hk : k ≤ n) (hak : a ≠ 6 * k) :
    basis0 t n a (t k) = 0 := by
  rcases basis0_cases t n a with ⟨q, rfl, e, -⟩ | ⟨q, m, hm, rfl, e, -⟩ <;> rw [e]
  · rw [hat_at_knot ht hn (by omega) hk]; exact if_neg (by omega)
  · exact bub0_at_knot ht hm (by omega) hk

/-- Vanishing to the left of knot `k` when the support starts at or after knot `k`. -/
theorem basis0_zero_left (hn : 0 < n) {a k : ℕ} (ha : a ≤ 6 * n) (hk : k ≤ n) (hak : 6 * k + 1 ≤ a)
    {x : ℝ} (hx : x ≤ t k) : basis0 t n a x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · rcases basis0_cases t n a with ⟨q, rfl, e, -⟩ | ⟨q, m, hm, rfl, e, -⟩ <;> rw [e]
    · exact knotGen_support (cellFn0 t) ht hn (by omega)
        (Or.inl (hx.trans_le (t_mono ht (by omega) (by omega))))
    · exact twoCell_of_lt (hx.trans_le (t_mono ht (by omega) (by omega)))
  · rw [hx]; exact basis0_at_knot ht hn ha hk (by omega)

/-- Vanishing to the right of knot `k` when the support ends at or before knot `k`. -/
theorem basis0_zero_right (hn : 0 < n) {a k : ℕ} (hk : k ≤ n) (hak : a < 6 * k) {x : ℝ}
    (hx : t k ≤ x) : basis0 t n a x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · rcases basis0_cases t n a with ⟨q, rfl, e, -⟩ | ⟨q, m, hm, rfl, e, -⟩ <;> rw [e]
    · exact knotGen_support (cellFn0 t) ht hn (by omega)
        (Or.inr ((t_mono ht (by omega) hk).trans_lt hx))
    · exact twoCell_of_gt (ht q (by omega)).le ((t_mono ht (by omega) hk).trans_lt hx)
  · rw [← hx]; exact basis0_at_knot ht hn (by omega) hk (by omega)

/-- Off the seven local dofs of cell `i`, a basis function vanishes on cell `i`. -/
theorem basis0_off_cell (hn : 0 < n) {a i : ℕ} (ha : a ≤ 6 * n) (hi : i < n)
    (hoff : a < 6 * i ∨ 6 * i + 7 ≤ a) {x : ℝ} (hx : x ∈ Icc (t i) (t (i + 1))) : basis0 t n a x = 0 := by
  rcases hoff with h | h
  · exact basis0_zero_right ht hn hi.le h hx.1
  · exact basis0_zero_left ht hn ha (by omega) (by omega) hx.2

/-! ## The cell representation -/

omit ht in
theorem twoCell_same_on_cell {a c x : ℝ} {P : ℝ → ℝ} (hx : x ∈ Icc a c) : twoCell a a c P P x = P x := by
  by_cases h : x ≤ a
  · exact twoCell_of_mem_left hx.1 h
  · exact twoCell_of_mem_right le_rfl rfl (not_le.mp h).le hx.2

/-- On cell `i`, the basis function of local dof `α` is the reference shape `α` (program: `local1`, `c0`). -/
theorem basis0_local {i α : ℕ} (hi : i < n) (hα : α < 7) {x : ℝ} (hx : x ∈ Icc (t i) (t (i + 1))) :
    basis0 t n (local0 i α) x = shape0 α ((x - t i) / hk t i) := by
  obtain ⟨a0, a1, c0, c1⟩ := coef0_table
  have hF : ∀ j, j + 1 < n → cellFn0 t j 1 (t (j + 1)) = cellFn0 t (j + 1) 0 (t (j + 1)) := fun j h => by
    rw [cellFn0_right t 1 (ht j (by omega)), cellFn0_left, c1, a0]
  rw [← cellFn0_eq_shape0]
  interval_cases α
  · rw [show local0 i 0 = 6 * i from rfl, basis0_hat]
    exact knotGen_on_right (cellFn0 t) ht hF hi hx
  · rw [show local0 i 1 = 6 * (i + 1) by show 6 * i + 6 = 6 * (i + 1); ring, basis0_hat]
    exact knotGen_on_left (cellFn0 t) hi hx
  · rw [show local0 i 2 = 6 * i + (0 + 1) from rfl, basis0_bub t n i 0 (by norm_num)]
    exact twoCell_same_on_cell hx
  · rw [show local0 i 3 = 6 * i + (1 + 1) from rfl, basis0_bub t n i 1 (by norm_num)]
    exact twoCell_same_on_cell hx
  · rw [show local0 i 4 = 6 * i + (2 + 1) from rfl, basis0_bub t n i 2 (by norm_num)]
    exact twoCell_same_on_cell hx
  · rw [show local0 i 5 = 6 * i + (3 + 1) from rfl, basis0_bub t n i 3 (by norm_num)]
    exact twoCell_same_on_cell hx
  · rw [show local0 i 6 = 6 * i + (4 + 1) from rfl, basis0_bub t n i 4 (by norm_num)]
    exact twoCell_same_on_cell hx

end Global

/-- Reindexing a sum over all dofs to the seven local dofs of cell `i`. -/
theorem sum_local0 {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N i : ℕ} (hN : 6 * i + 7 ≤ N)
    (hz : ∀ a < N, (a < 6 * i ∨ 6 * i + 7 ≤ a) → f a = 0) :
    ∑ a ∈ Finset.range N, f a = ∑ α ∈ Finset.range 7, f (local0 i α) := by
  have h1 : ∑ a ∈ Finset.range N, f a = ∑ a ∈ Finset.Ico (6 * i) (6 * i + 7), f a := by
    symm
    refine Finset.sum_subset (fun a ha => ?_) (fun a ha hna => ?_)
    · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
    · simp only [Finset.mem_Ico, Finset.mem_range, not_and_or, not_le, not_lt] at ha hna
      exact hz a ha (by omega)
  rw [h1, Finset.sum_Ico_eq_sum_range, show 6 * i + 7 - 6 * i = 7 by omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, local0, off0]
  abel

/-! ## Controls -/

/-- Must fail: the hat shapes in the wrong order (`1 − s` on the left cell) do not vanish at the left end. -/
theorem coef0_swapped_fails : hev (coef0 0) 0 ≠ 0 := by norm_num [coef0, hev]

/-- The hypotheses are satisfiable: integer knots, `n = 2`, the hat of the middle knot is 1-Lipschitz-type. -/
example : LipOn (max (cellLip0 (fun j : ℕ => (j : ℝ)) 0 1) (cellLip0 (fun j : ℕ => (j : ℝ)) 1 0))
    (hatFn (fun j : ℕ => (j : ℝ)) 2 1) univ :=
  hat_mid_lip (fun j _ => by simp) (by norm_num) (by norm_num)

end Karman.C0Basis1D

#print axioms Karman.C0Basis1D.basis0_lip_Icc
#print axioms Karman.C0Basis1D.basis0_lip_Ici
#print axioms Karman.C0Basis1D.basis0_local
#print axioms Karman.C0Basis1D.basis0_off_cell
#print axioms Karman.C0Basis1D.sum_local0

import Mathlib

/-! # The one-dimensional C¹ Hermite basis of degree 7 on a knot vector

The trial streams of the karman programs are tensor sums `ψ = Σ c_{ab} Φ_a(ξ) Θ_b(θ)` of one-dimensional
basis functions (`notes/lean/trial-stream-spec.md`, §§2–3, 5). This module is the one-dimensional layer, for an
arbitrary knot vector `t : ℕ → ℝ` with `t 0 < t 1 < … < t n` (hypothesis `∀ j < n, t j < t (j + 1)`).

* Reference shapes `shape α`, `α = 0..7`, on `[0,1]` (spec §2): cubic Hermite `phi0..phi3` and bubbles
  `16 s²(1−s)² P_m(2s−1)`, `P_m(2s−1) = Σ_k (−1)^{m+k} C(m,k) C(m+k,k) s^k`; scaled shapes `shapeH α h`
  (`α ∈ {1,3}` multiplied by `h`). Each equals Horner evaluation of an integer coefficient list `coef α`.
* Global functions: `valFn t n i` and `slopeFn t n i` (knot `i`), `bubFn t i m` (cell `i`, `m = 0..3`), their
  derivatives `valFnD`, `slopeFnD`, `bubFnD`, and `basisFn t n k` indexed by the dof number `k` of spec §3
  (`localDof i α = 6 i + (0,1,6,7,2,3,4,5)[α]`).
* Proved: (a) C¹ on ℝ for every interior knot function and every bubble (`HasDerivAt` everywhere and
  `ContDiff ℝ 1`); for the end knots `0` and `n`, one-sided derivatives on `Ici (t 0)` resp. `Iic (t n)`;
  (b) the derivative is Lipschitz with explicit constant `cellLip` (on ℝ, resp. on `Ici (t 0)`, `Iic (t n)`);
  (c) the function and its derivative vanish off `[t (i-1), t (min (i+1) n)]` (bubbles: off `[t i, t (i+1)]`);
  (d) values and derivatives at the knots; and on each cell `basisFn t n (localDof i α)` is the scaled shape.

Designs compared for the gluing (one line each):
(i) rejected: define each function by a case split on the cell containing `x` and prove differentiability at
every knot by a separate left/right limit argument per family — seven point classes times six families;
(ii) adopted: every function is `twoCell a b c P Q = stepLt a 0 (step b P (step c Q 0))`, a composition of
two-way steps, and one lemma (`step_hasDerivAt`: a step between two everywhere-differentiable functions whose
values and derivatives agree at the junction is differentiable everywhere) is applied three times; Lipschitz
bounds glue the same way through the junction points (`LipOn.union`).
-/

noncomputable section
namespace Karman.Hermite1D
open Set Filter Topology

/-! ## Polynomials as coefficient lists -/

/-- Horner evaluation: `hev [c₀, c₁, …, c_d] s = c₀ + c₁ s + … + c_d s^d`. -/
def hev : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, s => c + s * hev cs s

/-- Coefficientwise sum of two lists. -/
def addL : List ℝ → List ℝ → List ℝ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addL as bs

theorem hev_addL (p q : List ℝ) (s : ℝ) : hev (addL p q) s = hev p s + hev q s := by
  induction p generalizing q with
  | nil => simp [addL, hev]
  | cons a as ih =>
    cases q with
    | nil => simp [addL, hev]
    | cons b bs => simp only [addL, hev, ih]; ring

/-- Coefficient list of the derivative (`(c + s q)' = q + s q'`). -/
def dco : List ℝ → List ℝ
  | [] => []
  | _ :: cs => addL cs (0 :: dco cs)

theorem hasDerivAt_hev (cs : List ℝ) (x : ℝ) :
    HasDerivAt (fun s => hev cs s) (hev (dco cs) x) x := by
  induction cs with
  | nil => simpa [hev, dco] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    have h := ((hasDerivAt_id' x).mul ih).const_add c
    have e : hev (dco (c :: cs)) x = 1 * hev cs x + x * hev (dco cs) x := by
      simp only [dco, hev_addL, hev]; ring
    rw [e]
    exact h

/-- Sum of the absolute values of the coefficients. -/
def sumAbs : List ℝ → ℝ
  | [] => 0
  | c :: cs => |c| + sumAbs cs

theorem abs_hev_le (cs : List ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |hev cs s| ≤ sumAbs cs := by
  induction cs with
  | nil => simp [hev, sumAbs]
  | cons c cs ih =>
    simp only [hev, sumAbs]
    calc |c + s * hev cs s| ≤ |c| + |s * hev cs s| := abs_add_le _ _
      _ = |c| + |s| * |hev cs s| := by rw [abs_mul]
      _ ≤ |c| + 1 * sumAbs cs := by
          have hs : |s| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
          have := mul_le_mul hs ih (abs_nonneg _) zero_le_one
          linarith
      _ = |c| + sumAbs cs := by ring

/-! ## Reference shapes (spec §2) -/

def phi0 (s : ℝ) : ℝ := 1 - 3 * s ^ 2 + 2 * s ^ 3
def phi1 (s : ℝ) : ℝ := s - 2 * s ^ 2 + s ^ 3
def phi2 (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3
def phi3 (s : ℝ) : ℝ := -s ^ 2 + s ^ 3

/-- The shifted Legendre polynomial `P_m(2s−1) = Σ_k (−1)^{m+k} C(m,k) C(m+k,k) s^k`. -/
def legS (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + k) * (m.choose k : ℝ) * ((m + k).choose k : ℝ) * s ^ k

/-- The bubble `16 s²(1−s)² P_m(2s−1)`. -/
def bubble (m : ℕ) (s : ℝ) : ℝ := 16 * s ^ 2 * (1 - s) ^ 2 * legS m s

/-- The eight reference shapes, `shape α` for `α = 0..7` (zero for `α ≥ 8`, never used). -/
def shape : ℕ → ℝ → ℝ
  | 0 => phi0
  | 1 => phi1
  | 2 => phi2
  | 3 => phi3
  | 4 => bubble 0
  | 5 => bubble 1
  | 6 => bubble 2
  | 7 => bubble 3
  | _ => fun _ => 0

/-- Integer coefficient lists of the shapes, lowest degree first. -/
def coef : ℕ → List ℝ
  | 0 => [1, 0, -3, 2]
  | 1 => [0, 1, -2, 1]
  | 2 => [0, 0, 3, -2]
  | 3 => [0, 0, -1, 1]
  | 4 => [0, 0, 16, -32, 16]
  | 5 => [0, 0, -16, 64, -80, 32]
  | 6 => [0, 0, 16, -128, 304, -288, 96]
  | 7 => [0, 0, -16, 224, -880, 1472, -1120, 320]
  | _ => []

theorem legS_explicit (s : ℝ) :
    legS 0 s = 1 ∧ legS 1 s = 2 * s - 1 ∧ legS 2 s = 6 * s ^ 2 - 6 * s + 1 ∧
      legS 3 s = 20 * s ^ 3 - 30 * s ^ 2 + 12 * s - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [legS, Finset.sum_range_succ, Nat.choose] <;> ring

theorem shape_eq_hev (α : ℕ) (s : ℝ) : shape α s = hev (coef α) s := by
  obtain ⟨l0, l1, l2, l3⟩ := legS_explicit s
  match α with
  | 0 => simp only [shape, coef, hev, phi0]; ring
  | 1 => simp only [shape, coef, hev, phi1]; ring
  | 2 => simp only [shape, coef, hev, phi2]; ring
  | 3 => simp only [shape, coef, hev, phi3]; ring
  | 4 => simp only [shape, coef, hev, bubble, l0]; ring
  | 5 => simp only [shape, coef, hev, bubble, l1]; ring
  | 6 => simp only [shape, coef, hev, bubble, l2]; ring
  | 7 => simp only [shape, coef, hev, bubble, l3]; ring
  | _ + 8 => rfl

/-- The multiplier of shape `α` on a cell of length `h`: `h` for the slope shapes `α ∈ {1,3}`, else `1`. -/
def mult (α : ℕ) (h : ℝ) : ℝ := if α = 1 ∨ α = 3 then h else 1

/-- Scaled shape on a cell of length `h` (spec §2). -/
def shapeH (α : ℕ) (h s : ℝ) : ℝ := mult α h * shape α s

/-- Hermite table of the reference shapes: values and derivatives at `0` and `1`. -/
theorem coef_table :
    (hev (coef 0) 0 = 1 ∧ hev (dco (coef 0)) 0 = 0 ∧ hev (coef 0) 1 = 0 ∧ hev (dco (coef 0)) 1 = 0) ∧
    (hev (coef 1) 0 = 0 ∧ hev (dco (coef 1)) 0 = 1 ∧ hev (coef 1) 1 = 0 ∧ hev (dco (coef 1)) 1 = 0) ∧
    (hev (coef 2) 0 = 0 ∧ hev (dco (coef 2)) 0 = 0 ∧ hev (coef 2) 1 = 1 ∧ hev (dco (coef 2)) 1 = 0) ∧
    (hev (coef 3) 0 = 0 ∧ hev (dco (coef 3)) 0 = 0 ∧ hev (coef 3) 1 = 0 ∧ hev (dco (coef 3)) 1 = 1) := by
  norm_num [coef, hev, dco, addL]

theorem bubble_table (m : ℕ) (hm : m < 4) :
    hev (coef (m + 4)) 0 = 0 ∧ hev (dco (coef (m + 4))) 0 = 0 ∧
      hev (coef (m + 4)) 1 = 0 ∧ hev (dco (coef (m + 4))) 1 = 0 := by
  interval_cases m <;> norm_num [coef, hev, dco, addL]

/-! ## A shape placed on a cell -/

/-- `piece a h m cs x = m · p((x − a)/h)`, `p` the polynomial with coefficients `cs`. -/
def piece (a h m : ℝ) (cs : List ℝ) (x : ℝ) : ℝ := m * hev cs ((x - a) / h)

theorem hasDerivAt_piece (a h m : ℝ) (cs : List ℝ) (x : ℝ) :
    HasDerivAt (piece a h m cs) (piece a h (m / h) (dco cs) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - a) / h) (1 / h) x :=
    ((hasDerivAt_id' x).sub_const a).div_const h
  have h2 := ((hasDerivAt_hev cs ((x - a) / h)).comp x h1).const_mul m
  have e : piece a h (m / h) (dco cs) x = m * (hev (dco cs) ((x - a) / h) * (1 / h)) := by
    unfold piece; ring
  rw [e]
  exact h2

/-- `|f x − f y| ≤ K |x − y|` on `S`. -/
def LipOn (K : ℝ) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * |x - y|

theorem lipOn_piece {a b : ℝ} (m : ℝ) (cs : List ℝ) (hab : a < b) :
    LipOn (|m / (b - a)| * sumAbs (dco cs)) (piece a (b - a) m cs) (Icc a b) := by
  intro x hx y hy
  have hh : 0 < b - a := sub_pos.mpr hab
  have key := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := piece a (b - a) m cs) (f' := piece a (b - a) (m / (b - a)) (dco cs))
    (C := |m / (b - a)| * sumAbs (dco cs))
    (fun z _ => (hasDerivAt_piece a (b - a) m cs z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      unfold piece
      rw [abs_mul]
      gcongr
      apply abs_hev_le
      · exact div_nonneg (by linarith [hz.1]) hh.le
      · rw [div_le_one hh]; linarith [hz.2]) hy hx
  simpa [Real.norm_eq_abs] using key

theorem LipOn.mono_K {K K' : ℝ} {f : ℝ → ℝ} {S : Set ℝ} (h : LipOn K f S) (hK : K ≤ K') :
    LipOn K' f S := fun x hx y hy =>
  (h x hx y hy).trans (mul_le_mul_of_nonneg_right hK (abs_nonneg _))

theorem LipOn.mono_set {K : ℝ} {f : ℝ → ℝ} {S T : Set ℝ} (h : LipOn K f T) (hST : S ⊆ T) :
    LipOn K f S := fun x hx y hy => h x (hST hx) y (hST hy)

theorem LipOn.congr {K : ℝ} {f g : ℝ → ℝ} {S : Set ℝ} (h : LipOn K g S) (e : ∀ x ∈ S, f x = g x) :
    LipOn K f S := fun x hx y hy => by rw [e x hx, e y hy]; exact h x hx y hy

theorem lipOn_zero {K : ℝ} (hK : 0 ≤ K) (S : Set ℝ) : LipOn K (fun _ => 0) S :=
  fun _ _ _ _ => by simpa using mul_nonneg hK (abs_nonneg _)

/-- Gluing Lipschitz bounds through a common point `m` with `S ≤ m ≤ T`. -/
theorem LipOn.union {K m : ℝ} {f : ℝ → ℝ} {S T : Set ℝ} (hS : LipOn K f S) (hT : LipOn K f T)
    (hSm : ∀ x ∈ S, x ≤ m) (hTm : ∀ x ∈ T, m ≤ x) (hmS : m ∈ S) (hmT : m ∈ T) :
    LipOn K f (S ∪ T) := by
  have cross : ∀ x ∈ S, ∀ y ∈ T, |f x - f y| ≤ K * |x - y| := by
    intro x hx y hy
    have h1 := hS x hx m hmS
    have h2 := hT m hmT y hy
    have hxm := hSm x hx
    have hmy := hTm y hy
    calc |f x - f y| ≤ |f x - f m| + |f m - f y| := abs_sub_le _ _ _
      _ ≤ K * |x - m| + K * |m - y| := add_le_add h1 h2
      _ = K * |x - y| := by
          rw [abs_of_nonpos (show x - m ≤ 0 by linarith), abs_of_nonpos (show m - y ≤ 0 by linarith),
            abs_of_nonpos (show x - y ≤ 0 by linarith)]
          ring
  intro x hx y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hS x hx y hy
  · exact cross x hx y hy
  · rw [abs_sub_comm, abs_sub_comm x]; exact cross y hy x hx
  · exact hT x hx y hy

theorem LipOn.lipschitzWith {K : ℝ} {f : ℝ → ℝ} (h : LipOn K f univ) :
    LipschitzWith (Real.toNNReal K) f :=
  LipschitzWith.of_dist_le' fun x y => by
    simpa [Real.dist_eq] using h x (mem_univ _) y (mem_univ _)

/-! ## Steps and two-cell functions -/

/-- `step c g k = g` on `x ≤ c`, `k` on `x > c`. -/
def step (c : ℝ) (g k : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ c then g x else k x

/-- `stepLt c g k = g` on `x < c`, `k` on `x ≥ c`. -/
def stepLt (c : ℝ) (g k : ℝ → ℝ) (x : ℝ) : ℝ := if x < c then g x else k x

theorem hasDerivAt_glue {F g k : ℝ → ℝ} {c d : ℝ} (hg : HasDerivAt g d c) (hk : HasDerivAt k d c)
    (hl : ∀ x ≤ c, F x = g x) (hr : ∀ x, c ≤ x → F x = k x) : HasDerivAt F d c := by
  have h1 : HasDerivWithinAt F d (Iic c) c :=
    hg.hasDerivWithinAt.congr (fun x hx => hl x hx) (hl c le_rfl)
  have h2 : HasDerivWithinAt F d (Ici c) c :=
    hk.hasDerivWithinAt.congr (fun x hx => hr x hx) (hr c le_rfl)
  have h3 := h1.union h2
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  exact h3

theorem step_hasDerivAt {c : ℝ} {g k g' k' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hk : ∀ x, HasDerivAt k (k' x) x) (h0 : g c = k c) (h1 : g' c = k' c) (x : ℝ) :
    HasDerivAt (step c g k) (step c g' k' x) x := by
  rcases lt_trichotomy x c with hx | hx | hx
  · have e : step c g k =ᶠ[𝓝 x] g := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [step, (show y < c from hy).le]
    rw [show step c g' k' x = g' x by simp [step, hx.le]]
    exact (hg x).congr_of_eventuallyEq e
  · subst hx
    rw [show step x g' k' x = g' x by simp [step]]
    refine hasDerivAt_glue (hg x) (by rw [h1]; exact hk x) (fun y hy => by simp [step, hy])
      (fun y hy => ?_)
    rcases hy.lt_or_eq with hy | hy
    · simp [step, not_le.mpr hy]
    · subst hy; simp [step, h0]
  · have e : step c g k =ᶠ[𝓝 x] k := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [step, not_le.mpr (show c < y from hy)]
    rw [show step c g' k' x = k' x by simp [step, not_le.mpr hx]]
    exact (hk x).congr_of_eventuallyEq e

theorem stepLt_eq {c : ℝ} {g k : ℝ → ℝ} (h : g c = k c) : stepLt c g k = step c g k := by
  funext x
  unfold stepLt step
  rcases lt_trichotomy x c with hx | hx | hx
  · simp [hx, hx.le]
  · subst hx; simp [h]
  · simp [not_lt.mpr hx.le, not_le.mpr hx]

/-- `twoCell a b c P Q` is `0` on `x < a`, `P` on `[a, b]`, `Q` on `(b, c]`, `0` on `x > c`. -/
def twoCell (a b c : ℝ) (P Q : ℝ → ℝ) : ℝ → ℝ :=
  stepLt a (fun _ => 0) (step b P (step c Q (fun _ => 0)))

theorem twoCell_apply (a b c : ℝ) (P Q : ℝ → ℝ) (x : ℝ) :
    twoCell a b c P Q x = if x < a then 0 else if x ≤ b then P x else if x ≤ c then Q x else 0 := rfl

theorem twoCell_of_lt {a b c x : ℝ} {P Q : ℝ → ℝ} (hx : x < a) : twoCell a b c P Q x = 0 := by
  simp [twoCell_apply, hx]

theorem twoCell_of_gt {a b c x : ℝ} {P Q : ℝ → ℝ} (hbc : b ≤ c) (hx : c < x) :
    twoCell a b c P Q x = 0 := by
  have h1 : ¬ x ≤ b := by intro h; linarith
  have h2 : ¬ x ≤ c := not_le.mpr hx
  by_cases h : x < a <;> simp [twoCell_apply, h, h1, h2]

theorem twoCell_of_mem_left {a b c x : ℝ} {P Q : ℝ → ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    twoCell a b c P Q x = P x := by
  simp [twoCell_apply, not_lt.mpr h1, h2]

theorem twoCell_of_mem_right {a b c x : ℝ} {P Q : ℝ → ℝ} (hab : a ≤ b) (hb : P b = Q b)
    (h1 : b ≤ x) (h2 : x ≤ c) : twoCell a b c P Q x = Q x := by
  rcases h1.lt_or_eq with h1 | h1
  · simp [twoCell_apply, not_lt.mpr (hab.trans h1.le), not_le.mpr h1, h2]
  · subst h1; simp [twoCell_apply, not_lt.mpr hab, hb]

theorem twoCell_of_le_a {a b c x : ℝ} {P Q : ℝ → ℝ} (hab : a ≤ b) (hPa : P a = 0) (hx : x ≤ a) :
    twoCell a b c P Q x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · exact twoCell_of_lt hx
  · subst hx; rw [twoCell_of_mem_left le_rfl hab, hPa]

theorem twoCell_of_ge_c {a b c x : ℝ} {P Q : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hb : P b = Q b)
    (hQc : Q c = 0) (hx : c ≤ x) : twoCell a b c P Q x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · exact twoCell_of_gt hbc hx
  · subst hx; rw [twoCell_of_mem_right hab hb hbc le_rfl, hQc]

theorem twoCell_hasDerivAt {a b c : ℝ} {P Q P' Q' : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hP : ∀ x, HasDerivAt P (P' x) x) (hQ : ∀ x, HasDerivAt Q (Q' x) x)
    (hPa : P a = 0) (hPa' : P' a = 0) (hb : P b = Q b) (hb' : P' b = Q' b)
    (hQc : Q c = 0) (hQc' : Q' c = 0) (x : ℝ) :
    HasDerivAt (twoCell a b c P Q) (twoCell a b c P' Q' x) x := by
  have hz : ∀ x, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x 0
  have h3 := step_hasDerivAt (c := c) hQ hz hQc hQc'
  have h2 := step_hasDerivAt (c := b) hP h3 (by simp [step, hbc, hb]) (by simp [step, hbc, hb'])
  have h1 := step_hasDerivAt (c := a) hz h2 (by simp [step, hab, hPa]) (by simp [step, hab, hPa'])
  have e1 : stepLt a (fun _ => 0) (step b P (step c Q fun _ => 0)) =
      step a (fun _ => 0) (step b P (step c Q fun _ => 0)) := stepLt_eq (by simp [step, hab, hPa])
  have e2 : stepLt a (fun _ => 0) (step b P' (step c Q' fun _ => 0)) =
      step a (fun _ => 0) (step b P' (step c Q' fun _ => 0)) := stepLt_eq (by simp [step, hab, hPa'])
  unfold twoCell
  rw [e1, e2]
  exact h1 x

/-- One-sided version on `Ici a`: no matching condition at `a`. -/
theorem twoCell_hasDerivWithinAt_Ici {a b c : ℝ} {P Q P' Q' : ℝ → ℝ} (hbc : b ≤ c)
    (hP : ∀ x, HasDerivAt P (P' x) x) (hQ : ∀ x, HasDerivAt Q (Q' x) x)
    (hb : P b = Q b) (hb' : P' b = Q' b) (hQc : Q c = 0) (hQc' : Q' c = 0) {x : ℝ} (hx : a ≤ x) :
    HasDerivWithinAt (twoCell a b c P Q) (twoCell a b c P' Q' x) (Ici a) x := by
  have hz : ∀ x, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x 0
  have h3 := step_hasDerivAt (c := c) hQ hz hQc hQc'
  have h2 := step_hasDerivAt (c := b) hP h3 (by simp [step, hbc, hb]) (by simp [step, hbc, hb'])
  have e : ∀ y ∈ Ici a, twoCell a b c P Q y = step b P (step c Q (fun _ => 0)) y := fun y hy => by
    simp [twoCell, stepLt, not_lt.mpr (show a ≤ y from hy)]
  rw [show twoCell a b c P' Q' x = step b P' (step c Q' (fun _ => 0)) x by
    simp [twoCell, stepLt, not_lt.mpr hx]]
  exact (h2 x).hasDerivWithinAt.congr e (e x hx)

/-- One-sided version on `Iic b`: no matching condition at `b` or `c`. -/
theorem twoCell_hasDerivWithinAt_Iic {a b c : ℝ} {P Q P' Q' : ℝ → ℝ} (hab : a ≤ b)
    (hP : ∀ x, HasDerivAt P (P' x) x) (hPa : P a = 0) (hPa' : P' a = 0) {x : ℝ} (hx : x ≤ b) :
    HasDerivWithinAt (twoCell a b c P Q) (twoCell a b c P' Q' x) (Iic b) x := by
  have hz : ∀ x, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x 0
  have h1 := step_hasDerivAt (c := a) hz hP (by simp [hPa]) (by simp [hPa'])
  have e : ∀ y ∈ Iic b, twoCell a b c P Q y = step a (fun _ => 0) P y := fun y hy => by
    have hy' : y ≤ b := hy
    rw [twoCell_apply]
    rcases lt_trichotomy y a with h | h | h
    · simp [step, h, h.le]
    · subst h; simp [step, hPa, hy']
    · simp [step, not_lt.mpr h.le, not_le.mpr h, hy']
  have e' : twoCell a b c P' Q' x = step a (fun _ => 0) P' x := by
    rw [twoCell_apply]
    rcases lt_trichotomy x a with h | h | h
    · simp [step, h, h.le]
    · subst h; simp [step, hPa', hx]
    · simp [step, not_lt.mpr h.le, not_le.mpr h, hx]
  rw [e']
  exact (h1 x).hasDerivWithinAt.congr e (e x hx)

theorem twoCell_lip_Ici {a b c K : ℝ} {P Q : ℝ → ℝ} (hK : 0 ≤ K) (hab : a ≤ b) (hbc : b ≤ c)
    (hP : LipOn K P (Icc a b)) (hQ : LipOn K Q (Icc b c)) (hb : P b = Q b) (hQc : Q c = 0) :
    LipOn K (twoCell a b c P Q) (Ici a) := by
  have L1 : LipOn K (twoCell a b c P Q) (Icc a b) :=
    hP.congr fun x hx => twoCell_of_mem_left hx.1 hx.2
  have L2 : LipOn K (twoCell a b c P Q) (Icc b c) :=
    hQ.congr fun x hx => twoCell_of_mem_right hab hb hx.1 hx.2
  have L3 : LipOn K (twoCell a b c P Q) (Ici c) :=
    (lipOn_zero hK _).congr fun x hx => twoCell_of_ge_c hab hbc hb hQc hx
  have L12 := L1.union L2 (m := b) (fun x hx => hx.2) (fun x hx => hx.1) ⟨hab, le_rfl⟩ ⟨le_rfl, hbc⟩
  have L123 := L12.union L3 (m := c)
    (fun x hx => by rcases hx with hx | hx; exacts [hx.2.trans hbc, hx.2])
    (fun x hx => hx) (Or.inr ⟨hbc, le_rfl⟩) (mem_Ici.mpr le_rfl)
  refine L123.mono_set fun x hx => ?_
  have hx : a ≤ x := hx
  by_cases h1 : x ≤ b
  · exact Or.inl (Or.inl ⟨hx, h1⟩)
  · by_cases h2 : x ≤ c
    · exact Or.inl (Or.inr ⟨(not_le.mp h1).le, h2⟩)
    · exact Or.inr (not_le.mp h2).le

theorem twoCell_lip_univ {a b c K : ℝ} {P Q : ℝ → ℝ} (hK : 0 ≤ K) (hab : a ≤ b) (hbc : b ≤ c)
    (hP : LipOn K P (Icc a b)) (hQ : LipOn K Q (Icc b c)) (hPa : P a = 0) (hb : P b = Q b)
    (hQc : Q c = 0) : LipOn K (twoCell a b c P Q) univ := by
  have L0 : LipOn K (twoCell a b c P Q) (Iic a) :=
    (lipOn_zero hK _).congr fun x hx => twoCell_of_le_a hab hPa hx
  have L := L0.union (twoCell_lip_Ici hK hab hbc hP hQ hb hQc) (m := a) (fun x hx => hx)
    (fun x hx => hx) (mem_Iic.mpr le_rfl) (mem_Ici.mpr le_rfl)
  rw [Iic_union_Ici] at L
  exact L

theorem twoCell_lip_Iic {a b c K : ℝ} {P Q : ℝ → ℝ} (hK : 0 ≤ K) (hab : a ≤ b)
    (hP : LipOn K P (Icc a b)) (hPa : P a = 0) : LipOn K (twoCell a b c P Q) (Iic b) := by
  have L0 : LipOn K (twoCell a b c P Q) (Iic a) :=
    (lipOn_zero hK _).congr fun x hx => twoCell_of_le_a hab hPa hx
  have L1 : LipOn K (twoCell a b c P Q) (Icc a b) :=
    hP.congr fun x hx => twoCell_of_mem_left hx.1 hx.2
  have L := L0.union L1 (m := a) (fun x hx => hx) (fun x hx => hx.1) (mem_Iic.mpr le_rfl)
    ⟨le_rfl, hab⟩
  refine L.mono_set fun x hx => ?_
  by_cases h : x ≤ a
  · exact Or.inl h
  · exact Or.inr ⟨(not_le.mp h).le, hx⟩

/-! ## The global functions on a knot vector -/

section Global
variable (t : ℕ → ℝ)

/-- Length of cell `j = [t j, t (j+1)]`. -/
def hk (j : ℕ) : ℝ := t (j + 1) - t j

/-- The scaled shape `α` placed on cell `j`, as a function on ℝ (a polynomial; only its values on the cell
are used). -/
def cellFn (j α : ℕ) : ℝ → ℝ := piece (t j) (hk t j) (mult α (hk t j)) (coef α)

/-- Its derivative. -/
def cellFnD (j α : ℕ) : ℝ → ℝ := piece (t j) (hk t j) (mult α (hk t j) / hk t j) (dco (coef α))

/-- Lipschitz constant of `cellFnD t j α` on cell `j`:
`|mult α h / h / h| · Σ|coefficients of the second derivative of shape α|`, `h = hk t j`. -/
def cellLip (j α : ℕ) : ℝ := |mult α (hk t j) / hk t j / hk t j| * sumAbs (dco (dco (coef α)))

theorem cellFn_hasDerivAt (j α : ℕ) (x : ℝ) : HasDerivAt (cellFn t j α) (cellFnD t j α x) x :=
  hasDerivAt_piece _ _ _ _ x

theorem cellLip_nonneg (j α : ℕ) : 0 ≤ cellLip t j α := by
  unfold cellLip
  refine mul_nonneg (abs_nonneg _) ?_
  generalize dco (dco (coef α)) = l
  induction l with
  | nil => simp [sumAbs]
  | cons c cs ih => simp only [sumAbs]; positivity

theorem cellFnD_lip {j : ℕ} (α : ℕ) (h : t j < t (j + 1)) :
    LipOn (cellLip t j α) (cellFnD t j α) (Icc (t j) (t (j + 1))) :=
  lipOn_piece (a := t j) (b := t (j + 1)) (mult α (hk t j) / hk t j) (dco (coef α)) h

theorem cellFn_left (j α : ℕ) : cellFn t j α (t j) = mult α (hk t j) * hev (coef α) 0 := by
  simp [cellFn, piece]

theorem cellFnD_left (j α : ℕ) :
    cellFnD t j α (t j) = mult α (hk t j) / hk t j * hev (dco (coef α)) 0 := by
  simp [cellFnD, piece]

theorem cellFn_right {j : ℕ} (α : ℕ) (h : t j < t (j + 1)) :
    cellFn t j α (t (j + 1)) = mult α (hk t j) * hev (coef α) 1 := by
  simp only [cellFn, piece]
  rw [show (t (j + 1) - t j) / hk t j = 1 from div_self (sub_pos.mpr h).ne']

theorem cellFnD_right {j : ℕ} (α : ℕ) (h : t j < t (j + 1)) :
    cellFnD t j α (t (j + 1)) = mult α (hk t j) / hk t j * hev (dco (coef α)) 1 := by
  simp only [cellFnD, piece]
  rw [show (t (j + 1) - t j) / hk t j = 1 from div_self (sub_pos.mpr h).ne']

/-- The knot function of knot `i` built from a family `F j α` of cell functions: on cell `i−1` the shape
`l`, on cell `i` the shape `r`; knot `0` has only its right cell, knot `n` only its left cell. -/
def knotGen (F : ℕ → ℕ → ℝ → ℝ) (n i l r : ℕ) : ℝ → ℝ :=
  if i = 0 then twoCell (t 0) (t 0) (t (0 + 1)) (F 0 r) (F 0 r)
  else if i = n then twoCell (t (i - 1)) (t i) (t i) (F (i - 1) l) (F (i - 1) l)
  else twoCell (t (i - 1)) (t i) (t (i + 1)) (F (i - 1) l) (F i r)

/-- Value function of knot `i` (shape `φ₂` on the left cell, `φ₀` on the right cell). -/
def valFn (n i : ℕ) : ℝ → ℝ := knotGen t (cellFn t) n i 2 0
/-- Slope function of knot `i` (`h φ₃` on the left cell, `h φ₁` on the right cell). -/
def slopeFn (n i : ℕ) : ℝ → ℝ := knotGen t (cellFn t) n i 3 1
def valFnD (n i : ℕ) : ℝ → ℝ := knotGen t (cellFnD t) n i 2 0
def slopeFnD (n i : ℕ) : ℝ → ℝ := knotGen t (cellFnD t) n i 3 1

/-- Bubble `m` (`m = 0..3`, shape `4 + m`) of cell `i`. -/
def bubFn (i m : ℕ) : ℝ → ℝ := twoCell (t i) (t i) (t (i + 1)) (cellFn t i (m + 4)) (cellFn t i (m + 4))
def bubFnD (i m : ℕ) : ℝ → ℝ :=
  twoCell (t i) (t i) (t (i + 1)) (cellFnD t i (m + 4)) (cellFnD t i (m + 4))

theorem knotGen_zero (F : ℕ → ℕ → ℝ → ℝ) (n l r : ℕ) :
    knotGen t F n 0 l r = twoCell (t 0) (t 0) (t (0 + 1)) (F 0 r) (F 0 r) := by
  rw [knotGen, if_pos rfl]

theorem knotGen_last (F : ℕ → ℕ → ℝ → ℝ) (j l r : ℕ) :
    knotGen t F (j + 1) (j + 1) l r = twoCell (t j) (t (j + 1)) (t (j + 1)) (F j l) (F j l) := by
  simp [knotGen]

theorem knotGen_mid (F : ℕ → ℕ → ℝ → ℝ) {n j : ℕ} (l r : ℕ) (h : j + 1 < n) :
    knotGen t F n (j + 1) l r =
      twoCell (t j) (t (j + 1)) (t (j + 1 + 1)) (F j l) (F (j + 1) r) := by
  simp [knotGen, show j + 1 ≠ n by omega]

/-- The reference-shape conditions that make shapes `l` (left cell) and `r` (right cell) glue to a C¹
function vanishing with its derivative at the outer ends. -/
structure Pair (l r : ℕ) : Prop where
  l0 : hev (coef l) 0 = 0
  l0' : hev (dco (coef l)) 0 = 0
  r1 : hev (coef r) 1 = 0
  r1' : hev (dco (coef r)) 1 = 0
  mid : ∀ h h' : ℝ, h ≠ 0 → h' ≠ 0 → mult l h * hev (coef l) 1 = mult r h' * hev (coef r) 0
  mid' : ∀ h h' : ℝ, h ≠ 0 → h' ≠ 0 →
    mult l h / h * hev (dco (coef l)) 1 = mult r h' / h' * hev (dco (coef r)) 0

theorem pair_val : Pair 2 0 := by
  obtain ⟨⟨a0, a1, a2, a3⟩, -, ⟨c0, c1, c2, c3⟩, -⟩ := coef_table
  refine ⟨c0, c1, a2, a3, fun h h' _ _ => ?_, fun h h' _ _ => ?_⟩
  · simp [mult, c2, a0]
  · simp [mult, c3, a1]

theorem pair_slope : Pair 3 1 := by
  obtain ⟨-, ⟨b0, b1, b2, b3⟩, -, ⟨d0, d1, d2, d3⟩⟩ := coef_table
  refine ⟨d0, d1, b2, b3, fun h h' _ _ => ?_, fun h h' hh hh' => ?_⟩
  · simp [mult, d2, b0]
  · simp [mult, d3, b1, div_self hh, div_self hh']

variable {t}

theorem t_mono {n : ℕ} (ht : ∀ j < n, t j < t (j + 1)) {i k : ℕ} (hik : i ≤ k) (hkn : k ≤ n) :
    t i ≤ t k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (ht k (by omega)).le

/-- The six matching conditions of `twoCell (t j) (t (j+1)) (t (j+2))` for the interior knot `j + 1`. -/
theorem pair_conditions {n j : ℕ} {l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (h : j + 1 < n) :
    cellFn t j l (t j) = 0 ∧ cellFnD t j l (t j) = 0 ∧
    cellFn t j l (t (j + 1)) = cellFn t (j + 1) r (t (j + 1)) ∧
    cellFnD t j l (t (j + 1)) = cellFnD t (j + 1) r (t (j + 1)) ∧
    cellFn t (j + 1) r (t (j + 1 + 1)) = 0 ∧ cellFnD t (j + 1) r (t (j + 1 + 1)) = 0 := by
  have h0 := ht j (by omega)
  have h1 := ht (j + 1) h
  have n0 : hk t j ≠ 0 := (sub_pos.mpr h0).ne'
  have n1 : hk t (j + 1) ≠ 0 := (sub_pos.mpr h1).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cellFn_left, hp.l0, mul_zero]
  · rw [cellFnD_left, hp.l0', mul_zero]
  · rw [cellFn_right t l h0, cellFn_left, hp.mid _ _ n0 n1]
  · rw [cellFnD_right t l h0, cellFnD_left, hp.mid' _ _ n0 n1]
  · rw [cellFn_right t r h1, hp.r1, mul_zero]
  · rw [cellFnD_right t r h1, hp.r1', mul_zero]

/-! ### (a) C¹ and (b) Lipschitz derivative: interior knots -/

theorem knot_mid_hasDerivAt {n i l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (hi : 0 < i) (hin : i < n) (x : ℝ) :
    HasDerivAt (knotGen t (cellFn t) n i l r) (knotGen t (cellFnD t) n i l r x) x := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pair_conditions hp ht hin
  rw [knotGen_mid t _ l r hin, knotGen_mid t _ l r hin]
  exact twoCell_hasDerivAt (ht j (by omega)).le (ht (j + 1) hin).le (cellFn_hasDerivAt t j l)
    (cellFn_hasDerivAt t (j + 1) r) c1 c2 c3 c4 c5 c6 x

theorem knot_mid_lip {n i l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (hi : 0 < i) (hin : i < n) (x y : ℝ) :
    |knotGen t (cellFnD t) n i l r x - knotGen t (cellFnD t) n i l r y| ≤
      max (cellLip t (i - 1) l) (cellLip t i r) * |x - y| := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨-, c2, -, c4, -, c6⟩ := pair_conditions hp ht hin
  rw [knotGen_mid t _ l r hin]
  simp only [Nat.add_sub_cancel]
  have hK : 0 ≤ max (cellLip t j l) (cellLip t (j + 1) r) := (cellLip_nonneg t j l).trans (le_max_left _ _)
  exact twoCell_lip_univ hK (ht j (by omega)).le (ht (j + 1) hin).le
    ((cellFnD_lip t l (ht j (by omega))).mono_K (le_max_left _ _))
    ((cellFnD_lip t r (ht (j + 1) hin)).mono_K (le_max_right _ _)) c2 c4 c6 x (mem_univ _) y
    (mem_univ _)

theorem contDiff_of_lip {f f' : ℝ → ℝ} {K : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hl : ∀ x y, |f' x - f' y| ≤ K * |x - y|) : ContDiff ℝ 1 f := by
  have e : deriv f = f' := funext fun x => (hd x).deriv
  rw [contDiff_one_iff_deriv, e]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  exact (LipOn.lipschitzWith (K := K) (fun x _ y _ => hl x y)).continuous

theorem knot_mid_contDiff {n i l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (hi : 0 < i) (hin : i < n) : ContDiff ℝ 1 (knotGen t (cellFn t) n i l r) :=
  contDiff_of_lip (knot_mid_hasDerivAt hp ht hi hin) (knot_mid_lip hp ht hi hin)

/-! ### End knots: one-sided -/

theorem knot_zero_hasDerivWithinAt {n l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (hn : 0 < n) {x : ℝ} (hx : t 0 ≤ x) :
    HasDerivWithinAt (knotGen t (cellFn t) n 0 l r) (knotGen t (cellFnD t) n 0 l r x)
      (Ici (t 0)) x := by
  have h0 := ht 0 hn
  rw [knotGen_zero, knotGen_zero]
  refine twoCell_hasDerivWithinAt_Ici h0.le (cellFn_hasDerivAt t 0 r) (cellFn_hasDerivAt t 0 r)
    rfl rfl ?_ ?_ hx
  · rw [cellFn_right t r h0, hp.r1, mul_zero]
  · rw [cellFnD_right t r h0, hp.r1', mul_zero]

theorem knot_zero_lip {n l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (hn : 0 < n) : LipOn (cellLip t 0 r) (knotGen t (cellFnD t) n 0 l r) (Ici (t 0)) := by
  have h0 := ht 0 hn
  rw [knotGen_zero]
  have L := cellFnD_lip t r h0
  exact twoCell_lip_Ici (cellLip_nonneg t 0 r) le_rfl h0.le
    (L.mono_set (Icc_subset_Icc le_rfl h0.le)) L rfl (by rw [cellFnD_right t r h0, hp.r1', mul_zero])

theorem knot_last_hasDerivWithinAt {n l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (hn : 0 < n) {x : ℝ} (hx : x ≤ t n) :
    HasDerivWithinAt (knotGen t (cellFn t) n n l r) (knotGen t (cellFnD t) n n l r x)
      (Iic (t n)) x := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h0 := ht j (by omega)
  rw [knotGen_last, knotGen_last]
  exact twoCell_hasDerivWithinAt_Iic h0.le (cellFn_hasDerivAt t j l)
    (by rw [cellFn_left, hp.l0, mul_zero]) (by rw [cellFnD_left, hp.l0', mul_zero]) hx

theorem knot_last_lip {n l r : ℕ} (hp : Pair l r) (ht : ∀ j < n, t j < t (j + 1))
    (hn : 0 < n) : LipOn (cellLip t (n - 1) l) (knotGen t (cellFnD t) n n l r) (Iic (t n)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h0 := ht j (by omega)
  rw [knotGen_last]
  simp only [Nat.add_sub_cancel]
  exact twoCell_lip_Iic (cellLip_nonneg t j l) h0.le (cellFnD_lip t l h0)
    (by rw [cellFnD_left, hp.l0', mul_zero])

/-! ### Bubbles -/

theorem bub_conditions {n i m : ℕ} (hm : m < 4) (ht : ∀ j < n, t j < t (j + 1)) (hi : i < n) :
    cellFn t i (m + 4) (t i) = 0 ∧ cellFnD t i (m + 4) (t i) = 0 ∧
    cellFn t i (m + 4) (t (i + 1)) = 0 ∧ cellFnD t i (m + 4) (t (i + 1)) = 0 := by
  obtain ⟨b0, b0', b1, b1'⟩ := bubble_table m hm
  have h := ht i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cellFn_left, b0, mul_zero]
  · rw [cellFnD_left, b0', mul_zero]
  · rw [cellFn_right t _ h, b1, mul_zero]
  · rw [cellFnD_right t _ h, b1', mul_zero]

theorem bub_hasDerivAt {n i m : ℕ} (hm : m < 4) (ht : ∀ j < n, t j < t (j + 1)) (hi : i < n)
    (x : ℝ) : HasDerivAt (bubFn t i m) (bubFnD t i m x) x := by
  obtain ⟨c1, c2, c3, c4⟩ := bub_conditions hm ht hi
  exact twoCell_hasDerivAt le_rfl (ht i hi).le (cellFn_hasDerivAt t i _) (cellFn_hasDerivAt t i _)
    c1 c2 rfl rfl c3 c4 x

theorem bub_lip {n i m : ℕ} (hm : m < 4) (ht : ∀ j < n, t j < t (j + 1)) (hi : i < n) (x y : ℝ) :
    |bubFnD t i m x - bubFnD t i m y| ≤ cellLip t i (m + 4) * |x - y| := by
  obtain ⟨-, c2, -, c4⟩ := bub_conditions hm ht hi
  have h := ht i hi
  have L := cellFnD_lip t (m + 4) h
  exact twoCell_lip_univ (cellLip_nonneg t i _) le_rfl h.le
    (L.mono_set (Icc_subset_Icc le_rfl h.le)) L c2 rfl c4 x (mem_univ _) y (mem_univ _)

theorem bub_contDiff {n i m : ℕ} (hm : m < 4) (ht : ∀ j < n, t j < t (j + 1)) (hi : i < n) :
    ContDiff ℝ 1 (bubFn t i m) :=
  contDiff_of_lip (bub_hasDerivAt hm ht hi) (bub_lip hm ht hi)

/-! ### (c) Support -/

theorem knotGen_support (F : ℕ → ℕ → ℝ → ℝ) {n i l r : ℕ} (ht : ∀ j < n, t j < t (j + 1))
    (hn : 0 < n) (hin : i ≤ n) {x : ℝ} (hx : x < t (i - 1) ∨ t (min (i + 1) n) < x) :
    knotGen t F n i l r x = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [knotGen_zero]
    rw [show min (0 + 1) n = 1 by omega, Nat.zero_sub] at hx
    rcases hx with hx | hx
    · exact twoCell_of_lt hx
    · exact twoCell_of_gt (ht 0 hn).le hx
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hx
  rcases (show j + 1 = n ∨ j + 1 < n by omega) with hjn | hjn
  · subst hjn
    rw [knotGen_last]
    rw [show min (j + 1 + 1) (j + 1) = j + 1 by omega] at hx
    rcases hx with hx | hx
    · exact twoCell_of_lt hx
    · exact twoCell_of_gt le_rfl hx
  · rw [knotGen_mid t F l r hjn]
    rw [show min (j + 1 + 1) n = j + 1 + 1 by omega] at hx
    rcases hx with hx | hx
    · exact twoCell_of_lt hx
    · exact twoCell_of_gt (ht (j + 1) hjn).le hx

theorem bub_support {i m : ℕ} (hti : t i ≤ t (i + 1)) {x : ℝ} (hx : x < t i ∨ t (i + 1) < x) :
    bubFn t i m x = 0 ∧ bubFnD t i m x = 0 := by
  rcases hx with hx | hx
  · exact ⟨twoCell_of_lt hx, twoCell_of_lt hx⟩
  · exact ⟨twoCell_of_gt hti hx, twoCell_of_gt hti hx⟩

/-! ### (d) Values at the knots -/

theorem knotGen_at_knot (F : ℕ → ℕ → ℝ → ℝ) {n i k l r : ℕ} {v : ℝ}
    (ht : ∀ j < n, t j < t (j + 1)) (hn : 0 < n) (hi : i ≤ n) (hkn : k ≤ n)
    (hl0 : ∀ j < n, F j l (t j) = 0) (hr1 : ∀ j < n, F j r (t (j + 1)) = 0)
    (hvr : ∀ j < n, F j r (t j) = v) (hvl : ∀ j < n, F j l (t (j + 1)) = v) :
    knotGen t F n i l r (t k) = if k = i then v else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [knotGen_zero]
    by_cases hk0 : k = 0
    · subst hk0; rw [twoCell_of_mem_left le_rfl le_rfl, hvr 0 hn]; simp
    · rw [if_neg hk0]
      exact twoCell_of_ge_c le_rfl (ht 0 hn).le rfl (hr1 0 hn) (t_mono ht (by omega) hkn)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj := ht j (by omega)
  rcases (show j + 1 = n ∨ j + 1 < n by omega) with hjn | hjn
  · subst hjn
    rw [knotGen_last]
    by_cases hkj : k = j + 1
    · subst hkj; rw [twoCell_of_mem_left hj.le le_rfl, hvl j (by omega)]; simp
    · rw [if_neg hkj]
      exact twoCell_of_le_a hj.le (hl0 j (by omega)) (t_mono ht (by omega) (by omega))
  · rw [knotGen_mid t F l r hjn]
    by_cases hkj : k = j + 1
    · subst hkj; rw [twoCell_of_mem_left hj.le le_rfl, hvl j (by omega)]; simp
    · rw [if_neg hkj]
      rcases (show k ≤ j ∨ j + 1 + 1 ≤ k by omega) with hkj' | hkj'
      · exact twoCell_of_le_a hj.le (hl0 j (by omega)) (t_mono ht hkj' (by omega))
      · exact twoCell_of_ge_c hj.le (ht (j + 1) hjn).le
          (by rw [hvl j (by omega), hvr (j + 1) hjn]) (hr1 (j + 1) hjn) (t_mono ht hkj' hkn)

theorem mult_table (h : ℝ) : mult 0 h = 1 ∧ mult 1 h = h ∧ mult 2 h = 1 ∧ mult 3 h = h := by
  simp [mult]

theorem valFn_at_knot {n i k : ℕ} (ht : ∀ j < n, t j < t (j + 1)) (hn : 0 < n) (hi : i ≤ n)
    (hkn : k ≤ n) : valFn t n i (t k) = (if k = i then 1 else 0) ∧ valFnD t n i (t k) = 0 := by
  obtain ⟨⟨a0, a1, a2, a3⟩, -, ⟨c0, c1, c2, c3⟩, -⟩ := coef_table
  constructor
  · refine knotGen_at_knot (cellFn t) ht hn hi hkn (fun j _ => ?_) (fun j hj => ?_) (fun j _ => ?_)
      (fun j hj => ?_)
    · rw [cellFn_left, c0, mul_zero]
    · rw [cellFn_right t 0 (ht j hj), a2, mul_zero]
    · rw [cellFn_left, a0, (mult_table _).1, mul_one]
    · rw [cellFn_right t 2 (ht j hj), c2, (mult_table _).2.2.1, mul_one]
  · have := knotGen_at_knot (cellFnD t) (l := 2) (r := 0) (v := 0) ht hn hi hkn (fun j _ => ?_)
      (fun j hj => ?_) (fun j _ => ?_) (fun j hj => ?_)
    · simpa [valFnD] using this
    · rw [cellFnD_left, c1, mul_zero]
    · rw [cellFnD_right t 0 (ht j hj), a3, mul_zero]
    · rw [cellFnD_left, a1, mul_zero]
    · rw [cellFnD_right t 2 (ht j hj), c3, mul_zero]

theorem slopeFn_at_knot {n i k : ℕ} (ht : ∀ j < n, t j < t (j + 1)) (hn : 0 < n) (hi : i ≤ n)
    (hkn : k ≤ n) : slopeFn t n i (t k) = 0 ∧ slopeFnD t n i (t k) = (if k = i then 1 else 0) := by
  obtain ⟨-, ⟨b0, b1, b2, b3⟩, -, ⟨d0, d1, d2, d3⟩⟩ := coef_table
  constructor
  · have := knotGen_at_knot (cellFn t) (l := 3) (r := 1) (v := 0) ht hn hi hkn (fun j _ => ?_)
      (fun j hj => ?_) (fun j _ => ?_) (fun j hj => ?_)
    · simpa [slopeFn] using this
    · rw [cellFn_left, d0, mul_zero]
    · rw [cellFn_right t 1 (ht j hj), b2, mul_zero]
    · rw [cellFn_left, b0, mul_zero]
    · rw [cellFn_right t 3 (ht j hj), d2, mul_zero]
  · refine knotGen_at_knot (cellFnD t) ht hn hi hkn (fun j _ => ?_) (fun j hj => ?_)
      (fun j hj => ?_) (fun j hj => ?_)
    · rw [cellFnD_left, d1, mul_zero]
    · rw [cellFnD_right t 1 (ht j hj), b3, mul_zero]
    · rw [cellFnD_left, b1, mul_one, (mult_table _).2.1,
        div_self (show hk t j ≠ 0 from (sub_pos.mpr (ht j hj)).ne')]
    · rw [cellFnD_right t 3 (ht j hj), d3, mul_one, (mult_table _).2.2.2,
        div_self (show hk t j ≠ 0 from (sub_pos.mpr (ht j hj)).ne')]

theorem bub_at_knot {n i k m : ℕ} (hm : m < 4) (ht : ∀ j < n, t j < t (j + 1)) (hi : i < n)
    (hkn : k ≤ n) : bubFn t i m (t k) = 0 ∧ bubFnD t i m (t k) = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := bub_conditions hm ht hi
  have h := (ht i hi).le
  rcases (show k ≤ i ∨ i + 1 ≤ k by omega) with hki | hki
  · have hx := t_mono ht hki hi.le
    exact ⟨twoCell_of_le_a le_rfl c1 hx, twoCell_of_le_a le_rfl c2 hx⟩
  · have hx := t_mono ht hki hkn
    exact ⟨twoCell_of_ge_c le_rfl h rfl c3 hx, twoCell_of_ge_c le_rfl h rfl c4 hx⟩

/-! ## The dof map (spec §3) -/

variable (t) in

/-- Global basis function of dof number `k`: `6 q` is the value function of knot `q`, `6 q + 1` its
slope function, `6 q + 2 + m` (`m = 0..3`) bubble `m` of cell `q`. -/
def basisFn (n k : ℕ) : ℝ → ℝ :=
  if k % 6 = 0 then valFn t n (k / 6)
  else if k % 6 = 1 then slopeFn t n (k / 6)
  else bubFn t (k / 6) (k % 6 - 2)

/-- Local offsets `(0, 1, 6, 7, 2, 3, 4, 5)[α]`. -/
def localOff : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 7 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5 | _ => 0

/-- Dof number of local shape `α` on cell `i`: `d(i, α) = 6 i + (0,1,6,7,2,3,4,5)[α]`. -/
def localDof (i α : ℕ) : ℕ := 6 * i + localOff α

theorem cellFn_eq_shapeH (j α : ℕ) (x : ℝ) :
    cellFn t j α x = shapeH α (hk t j) ((x - t j) / hk t j) := by
  simp [cellFn, piece, shapeH, shape_eq_hev]

theorem knotGen_on_right (F : ℕ → ℕ → ℝ → ℝ) {n i l r : ℕ} (ht : ∀ j < n, t j < t (j + 1))
    (hF : ∀ j, j + 1 < n → F j l (t (j + 1)) = F (j + 1) r (t (j + 1))) (hi : i < n) {x : ℝ}
    (hx : x ∈ Icc (t i) (t (i + 1))) : knotGen t F n i l r x = F i r x := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [knotGen_zero]
    by_cases h : x ≤ t 0
    · exact twoCell_of_mem_left hx.1 h
    · exact twoCell_of_mem_right le_rfl rfl (not_le.mp h).le hx.2
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [knotGen_mid t F l r hi]
  exact twoCell_of_mem_right (ht j (by omega)).le (hF j hi) hx.1 hx.2

theorem knotGen_on_left (F : ℕ → ℕ → ℝ → ℝ) {n i l r : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Icc (t i) (t (i + 1))) : knotGen t F n (i + 1) l r x = F i l x := by
  rcases (show i + 1 = n ∨ i + 1 < n by omega) with hin | hin
  · subst hin; rw [knotGen_last]; exact twoCell_of_mem_left hx.1 hx.2
  · rw [knotGen_mid t F l r hin]; exact twoCell_of_mem_left hx.1 hx.2

theorem bub_on_cell {i m : ℕ} {x : ℝ} (hx : x ∈ Icc (t i) (t (i + 1))) :
    bubFn t i m x = cellFn t i (m + 4) x := by
  by_cases h : x ≤ t i
  · exact twoCell_of_mem_left hx.1 h
  · exact twoCell_of_mem_right le_rfl rfl (not_le.mp h).le hx.2

theorem basisFn_val (n q : ℕ) : basisFn t n (6 * q) = valFn t n q := by
  simp [basisFn, show 6 * q % 6 = 0 by omega, show 6 * q / 6 = q by omega]

theorem basisFn_slope (n q : ℕ) : basisFn t n (6 * q + 1) = slopeFn t n q := by
  simp [basisFn, show (6 * q + 1) % 6 = 1 by omega, show (6 * q + 1) / 6 = q by omega]

theorem basisFn_bub (n q m : ℕ) (hm : m < 4) : basisFn t n (6 * q + (m + 2)) = bubFn t q m := by
  simp [basisFn, show (6 * q + (m + 2)) % 6 = m + 2 by omega,
    show (6 * q + (m + 2)) / 6 = q by omega]

/-- On cell `i`, the basis function of local dof `α` is the scaled shape `α` (spec §§2–4). -/
theorem basisFn_localDof {n i α : ℕ} (ht : ∀ j < n, t j < t (j + 1)) (hi : i < n) (hα : α < 8)
    {x : ℝ} (hx : x ∈ Icc (t i) (t (i + 1))) :
    basisFn t n (localDof i α) x = shapeH α (hk t i) ((x - t i) / hk t i) := by
  have hval : ∀ j, j + 1 < n → cellFn t j 2 (t (j + 1)) = cellFn t (j + 1) 0 (t (j + 1)) :=
    fun j h => (pair_conditions pair_val ht h).2.2.1
  have hslope : ∀ j, j + 1 < n → cellFn t j 3 (t (j + 1)) = cellFn t (j + 1) 1 (t (j + 1)) :=
    fun j h => (pair_conditions pair_slope ht h).2.2.1
  rw [← cellFn_eq_shapeH]
  interval_cases α
  · rw [show localDof i 0 = 6 * i from rfl, basisFn_val]
    exact knotGen_on_right (cellFn t) ht hval hi hx
  · rw [show localDof i 1 = 6 * i + 1 from rfl, basisFn_slope]
    exact knotGen_on_right (cellFn t) ht hslope hi hx
  · rw [show localDof i 2 = 6 * (i + 1) from by show 6 * i + 6 = 6 * (i + 1); ring, basisFn_val]
    exact knotGen_on_left (cellFn t) hi hx
  · rw [show localDof i 3 = 6 * (i + 1) + 1 from by show 6 * i + 7 = 6 * (i + 1) + 1; ring, basisFn_slope]
    exact knotGen_on_left (cellFn t) hi hx
  · rw [show localDof i 4 = 6 * i + (0 + 2) from rfl, basisFn_bub n i 0 (by norm_num)]
    exact bub_on_cell hx
  · rw [show localDof i 5 = 6 * i + (1 + 2) from rfl, basisFn_bub n i 1 (by norm_num)]
    exact bub_on_cell hx
  · rw [show localDof i 6 = 6 * i + (2 + 2) from rfl, basisFn_bub n i 2 (by norm_num)]
    exact bub_on_cell hx
  · rw [show localDof i 7 = 6 * i + (3 + 2) from rfl, basisFn_bub n i 3 (by norm_num)]
    exact bub_on_cell hx

/-! ## Controls -/

/-- Must fail: the slope shapes in the wrong order (`φ₁` on the left cell, `φ₃` on the right) do not glue,
since `φ₁'(0) = 1`. -/
theorem not_pair_swapped : ¬ Pair 1 3 := fun hp => by
  have h := hp.l0'
  norm_num [coef, hev, dco, addL] at h

/-- The hypotheses are satisfiable: integer knots `t j = j`, `n = 2`, interior knot `1`. -/
example : ContDiff ℝ 1 (valFn (fun j : ℕ => (j : ℝ)) 2 1) :=
  knot_mid_contDiff pair_val (fun j _ => by simp) (by norm_num) (by norm_num)

end Global

end Karman.Hermite1D

#print axioms Karman.Hermite1D.knot_mid_contDiff
#print axioms Karman.Hermite1D.knot_mid_lip
#print axioms Karman.Hermite1D.knot_zero_hasDerivWithinAt
#print axioms Karman.Hermite1D.knot_zero_lip
#print axioms Karman.Hermite1D.knot_last_hasDerivWithinAt
#print axioms Karman.Hermite1D.knot_last_lip
#print axioms Karman.Hermite1D.bub_contDiff
#print axioms Karman.Hermite1D.bub_lip
#print axioms Karman.Hermite1D.knotGen_support
#print axioms Karman.Hermite1D.bub_support
#print axioms Karman.Hermite1D.valFn_at_knot
#print axioms Karman.Hermite1D.slopeFn_at_knot
#print axioms Karman.Hermite1D.bub_at_knot
#print axioms Karman.Hermite1D.basisFn_localDof

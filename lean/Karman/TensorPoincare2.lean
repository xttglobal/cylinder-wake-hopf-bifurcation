import Karman.TensorPoincare1

/-! # Tensor Poincaré, part 2: the one-dimensional projection through an orthonormal family

`cip x₀ a f g = ∫_{x₀}^{x₀+a} conj f · g` for continuous `f g : ℝ → ℂ`; `pf p` is the real polynomial `p`
as a complex function. For an orthonormal family `φ` (`IsONB x₀ a n φ`):
`coef u i = cip (pf (φ i)) u`, `proj u = Σ_{i<n} coef u i · pf (φ i)`.
* `cip_pf_sub_proj`: `u - proj u` is orthogonal to each `φ k`;
* `onb_pyth`: `∫‖w + Σ gᵢ φᵢ‖² = ∫‖w‖² + Σ‖gᵢ‖²` when `w ⟂ φᵢ`;
* `bessel`: `Σ‖coef u i‖² ≤ ∫‖u‖²`;
* `isLegProj_proj`: `proj u` is the `IsLegProj` projection of `u` (degree `n - 1`).
Spec: `../notes/lean/tensor-poincare-spec.md`.
-/

noncomputable section
namespace Karman.Wake.Poinc
open Polynomial MeasureTheory Set
open scoped ComplexConjugate

/-- The complex L²(x₀, x₀ + a) inner product. -/
def cip (x₀ a : ℝ) (f g : ℝ → ℂ) : ℂ := ∫ x in x₀..x₀ + a, conj (f x) * g x

/-- A real polynomial as a complex-valued function of a real variable. -/
def pf (p : ℝ[X]) : ℝ → ℂ := fun x => ((p.eval x : ℝ) : ℂ)

lemma continuous_pf (p : ℝ[X]) : Continuous (pf p) := Complex.continuous_ofReal.comp p.continuous

lemma conj_pf (p : ℝ[X]) (x : ℝ) : conj (pf p x) = pf p x := Complex.conj_ofReal _

section cip
variable {x₀ a : ℝ}

lemma cip_intble {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun x => conj (f x) * g x) volume x₀ (x₀ + a) :=
  ((Complex.continuous_conj.comp hf).mul hg).intervalIntegrable _ _

lemma cip_add_right {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    cip x₀ a f (fun x => g x + h x) = cip x₀ a f g + cip x₀ a f h := by
  unfold cip
  rw [← intervalIntegral.integral_add (cip_intble hf hg) (cip_intble hf hh)]
  congr 1; ext x; ring

lemma cip_sub_right {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    cip x₀ a f (fun x => g x - h x) = cip x₀ a f g - cip x₀ a f h := by
  unfold cip
  rw [← intervalIntegral.integral_sub (cip_intble hf hg) (cip_intble hf hh)]
  congr 1; ext x; ring

lemma cip_conj (f g : ℝ → ℂ) : conj (cip x₀ a f g) = cip x₀ a g f := by
  unfold cip
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1; ext x; simp [mul_comm]

lemma cip_sum_right (f : ℝ → ℂ) (hf : Continuous f) (s : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℝ → ℂ)
    (hg : ∀ i, Continuous (g i)) :
    cip x₀ a f (fun x => ∑ i ∈ s, c i * g i x) = ∑ i ∈ s, c i * cip x₀ a f (g i) := by
  unfold cip
  have : ∀ x, conj (f x) * ∑ i ∈ s, c i * g i x = ∑ i ∈ s, c i * (conj (f x) * g i x) := by
    intro x; rw [Finset.mul_sum]; congr 1; ext i; ring
  simp_rw [this]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1; ext i; rw [intervalIntegral.integral_const_mul]
  · intro i _
    exact (continuous_const.mul ((Complex.continuous_conj.comp hf).mul (hg i))).intervalIntegrable _ _

lemma cip_sum_left (h : ℝ → ℂ) (hh : Continuous h) (s : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℝ → ℂ)
    (hg : ∀ i, Continuous (g i)) :
    cip x₀ a (fun x => ∑ i ∈ s, c i * g i x) h = ∑ i ∈ s, conj (c i) * cip x₀ a (g i) h := by
  rw [← cip_conj, cip_sum_right h hh s c g hg, map_sum]
  congr 1; ext i; rw [map_mul, cip_conj]

lemma cip_pf_pf (p q : ℝ[X]) : cip x₀ a (pf p) (pf q) = (pip x₀ a p q : ℂ) := by
  unfold cip pip
  rw [← intervalIntegral.integral_ofReal]
  congr 1; ext x; simp [pf]

/-- `∫‖f‖²` is the real part of `cip f f` (as a complex equality). -/
lemma cip_self (f : ℝ → ℂ) : cip x₀ a f f = ((∫ x in x₀..x₀ + a, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold cip
  rw [← intervalIntegral.integral_ofReal]
  congr 1; ext x; rw [Complex.conj_mul']; push_cast; rfl

lemma continuous_sum_pf (s : Finset ℕ) (c : ℕ → ℂ) (φ : ℕ → ℝ[X]) :
    Continuous fun x => ∑ i ∈ s, c i * pf (φ i) x :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pf _)

end cip

section proj
variable {x₀ a : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]}

/-- The Fourier coefficient of `u` against `φ i`. -/
def coef (x₀ a : ℝ) (φ : ℕ → ℝ[X]) (u : ℝ → ℂ) (i : ℕ) : ℂ := cip x₀ a (pf (φ i)) u

/-- The projection `Σ_{i<n} coef u i · φ i`. -/
def proj (x₀ a : ℝ) (n : ℕ) (φ : ℕ → ℝ[X]) (u : ℝ → ℂ) : ℝ → ℂ :=
  fun x => ∑ i ∈ Finset.range n, coef x₀ a φ u i * pf (φ i) x

lemma continuous_proj (u : ℝ → ℂ) : Continuous (proj x₀ a n φ u) := continuous_sum_pf _ _ _

/-- `cip φ_k (Σ gᵢ φᵢ) = g_k` for an orthonormal family. -/
lemma cip_pf_sum (h : IsONB x₀ a n φ) {k : ℕ} (hk : k < n) (g : ℕ → ℂ) :
    cip x₀ a (pf (φ k)) (fun x => ∑ i ∈ Finset.range n, g i * pf (φ i) x) = g k := by
  rw [cip_sum_right _ (continuous_pf _) _ _ _ fun i => continuous_pf _]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [cip_pf_pf, h.orth k hk i (Finset.mem_range.1 hi)]]
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp [hk]

lemma cip_pf_sub_proj (h : IsONB x₀ a n φ) {u : ℝ → ℂ} (hu : Continuous u) {k : ℕ} (hk : k < n) :
    cip x₀ a (pf (φ k)) (fun x => u x - proj x₀ a n φ u x) = 0 := by
  rw [cip_sub_right (continuous_pf _) hu (continuous_proj u)]
  unfold proj; rw [cip_pf_sum h hk]; unfold coef; ring

/-- Pythagoras: a function orthogonal to the family, plus a combination of the family. -/
lemma onb_pyth (h : IsONB x₀ a n φ) {w : ℝ → ℂ} (hw : Continuous w)
    (hperp : ∀ k < n, cip x₀ a (pf (φ k)) w = 0) (g : ℕ → ℂ) :
    ∫ x in x₀..x₀ + a, ‖w x + ∑ i ∈ Finset.range n, g i * pf (φ i) x‖ ^ 2
      = (∫ x in x₀..x₀ + a, ‖w x‖ ^ 2) + ∑ i ∈ Finset.range n, ‖g i‖ ^ 2 := by
  set S : ℝ → ℂ := fun x => ∑ i ∈ Finset.range n, g i * pf (φ i) x with hS
  have hSc : Continuous S := continuous_sum_pf _ _ _
  have hwS : cip x₀ a w S = 0 := by
    rw [hS, cip_sum_right _ hw _ _ _ fun i => continuous_pf _]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← cip_conj, hperp i (Finset.mem_range.1 hi), map_zero, mul_zero]
  have hSw : cip x₀ a S w = 0 := by rw [← cip_conj, hwS, map_zero]
  have hSS : cip x₀ a S S = ∑ i ∈ Finset.range n, conj (g i) * g i := by
    rw [hS, cip_sum_left _ hSc _ _ _ fun i => continuous_pf _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hS, cip_pf_sum h (Finset.mem_range.1 hi) g]
  have hexp : cip x₀ a (fun x => w x + S x) (fun x => w x + S x)
      = cip x₀ a w w + cip x₀ a S S := by
    have hwSc : Continuous fun x => w x + S x := hw.add hSc
    rw [cip_add_right hwSc hw hSc]
    rw [← cip_conj w (fun x => w x + S x), ← cip_conj S (fun x => w x + S x)]
    rw [cip_add_right hw hw hSc, cip_add_right hSc hw hSc, hwS, hSw]
    simp only [map_add, cip_conj, map_zero, add_zero, zero_add]
  rw [cip_self, cip_self, hSS] at hexp
  have : ((∑ i ∈ Finset.range n, ‖g i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ Finset.range n, conj (g i) * g i := by
    push_cast; congr 1; ext i; rw [Complex.conj_mul']
  rw [← this, ← Complex.ofReal_add] at hexp
  exact_mod_cast hexp

lemma proj_decomp (u : ℝ → ℂ) (x : ℝ) :
    u x = (u x - proj x₀ a n φ u x) + ∑ i ∈ Finset.range n, coef x₀ a φ u i * pf (φ i) x := by
  unfold proj; ring

/-- Bessel's inequality. -/
lemma bessel (h : IsONB x₀ a n φ) (ha : 0 ≤ a) {u : ℝ → ℂ} (hu : Continuous u) :
    ∑ i ∈ Finset.range n, ‖coef x₀ a φ u i‖ ^ 2 ≤ ∫ x in x₀..x₀ + a, ‖u x‖ ^ 2 := by
  have hp := onb_pyth h (w := fun x => u x - proj x₀ a n φ u x) (hu.sub (continuous_proj u))
    (fun k hk => cip_pf_sub_proj h hu hk)
    (coef x₀ a φ u)
  have he : (fun x => ‖u x - proj x₀ a n φ u x
      + ∑ i ∈ Finset.range n, coef x₀ a φ u i * pf (φ i) x‖ ^ 2) = fun x => ‖u x‖ ^ 2 := by
    ext x; rw [← proj_decomp]
  rw [he] at hp
  rw [hp]
  have : 0 ≤ ∫ x in x₀..x₀ + a, ‖u x - proj x₀ a n φ u x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  linarith

/-- The projection as a complex polynomial. -/
def projPoly (x₀ a : ℝ) (n : ℕ) (φ : ℕ → ℝ[X]) (u : ℝ → ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range n, C (coef x₀ a φ u i) * (φ i).map Complex.ofRealHom

lemma eval_map_ofReal (p : ℝ[X]) (x : ℝ) : (p.map Complex.ofRealHom).eval (x : ℂ) = pf p x := by
  rw [eval_map]; exact eval₂_hom Complex.ofRealHom x

lemma eval_projPoly (u : ℝ → ℂ) (x : ℝ) :
    (projPoly x₀ a n φ u).eval (x : ℂ) = proj x₀ a n φ u x := by
  simp only [projPoly, proj, eval_finsetSum, eval_mul, eval_C, eval_map_ofReal]

/-- A complex polynomial of degree `< n`, on `ℝ`, is a combination of the `φ i`. -/
lemma eval_poly_eq (h : IsONB x₀ a n φ) (q : ℂ[X]) (hq : q.natDegree < n) (x : ℝ) :
    q.eval (x : ℂ) = ∑ i ∈ Finset.range n,
      (∑ k ∈ Finset.range n, q.coeff k * (pip x₀ a (φ i) (X ^ k) : ℂ)) * pf (φ i) x := by
  rw [eval_eq_sum_range' hq]
  have hx : ∀ k < n, (x : ℂ) ^ k = ∑ i ∈ Finset.range n, (pip x₀ a (φ i) (X ^ k) : ℂ) * pf (φ i) x := by
    intro k hk
    have := congrArg (fun p : ℝ[X] => ((p.eval x : ℝ) : ℂ)) (h.span k hk)
    simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
    push_cast at this; simpa [pf] using this
  rw [Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.1 hk)]]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma isLegProj_proj {m : ℕ} (h : IsONB x₀ a (m + 1) φ) {u : ℝ → ℂ} (hu : Continuous u) :
    IsLegProj m x₀ a u (projPoly x₀ a (m + 1) φ u) := by
  refine ⟨?_, ?_⟩
  · unfold projPoly
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact Nat.lt_succ_iff.1 (h.deg i (Finset.mem_range.1 hi))
  · intro q hq
    change cip x₀ a (fun x => q.eval (x : ℂ)) (fun x => u x - (projPoly x₀ a (m + 1) φ u).eval (x : ℂ)) = 0
    simp_rw [eval_projPoly]
    rw [show (fun x : ℝ => q.eval (x : ℂ)) = _ from funext (eval_poly_eq h q (Nat.lt_succ_of_le hq))]
    rw [cip_sum_left (fun x => u x - proj x₀ a (m + 1) φ u x) (hu.sub (continuous_proj u)) _ _ _
      fun i => continuous_pf _]
    exact Finset.sum_eq_zero fun i hi => by rw [cip_pf_sub_proj h hu (Finset.mem_range.1 hi), mul_zero]

/-- The one-dimensional inequality through the explicit projection. -/
lemma proj_poincare {m : ℕ} {M : ℝ} (hP : ProjPoincare m M) (h : IsONB x₀ a (m + 1) φ) (ha : 0 < a)
    {u : ℝ → ℂ} (hu : Continuous u) (hL : ∃ K, LipschitzOnWith K u (Icc x₀ (x₀ + a))) :
    ∫ x in x₀..x₀ + a, ‖u x - proj x₀ a (m + 1) φ u x‖ ^ 2
      ≤ a ^ 2 / M * ∫ x in x₀..x₀ + a, ‖deriv u x‖ ^ 2 := by
  have := hP x₀ a u (projPoly x₀ a (m + 1) φ u) ha hL (isLegProj_proj h hu)
  simpa only [eval_projPoly] using this

end proj

end Karman.Wake.Poinc

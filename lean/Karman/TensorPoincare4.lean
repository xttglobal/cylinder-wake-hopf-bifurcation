import Karman.TensorPoincare3

/-! # Tensor Poincaré, part 4: the tensor projection and its fibre identities

For orthonormal families `φ` (in `x`, on `[x₀, x₀+a]`) and `ψ` (in `y`, on `[y₀, y₀+b]`) and
`v : ℝ × ℝ → ℂ`:
* `cx i y = ∫ φᵢ(x) v(x, y) dx`, `cy j x = ∫ ψⱼ(y) v(x, y) dy`, `cc i j = ∫ ψⱼ(y) cx i y dy`;
* `tP (x, y) = Σᵢ Σⱼ cc i j φᵢ(x) ψⱼ(y)` (the tensor projection);
* `gg i y = cx i y - Σⱼ cc i j ψⱼ(y)`; `rr (x, y) = v(x, y) - (Π^y v)(x, y)`.
* `decomp`: `v - tP = (v - Π^x v) + Σᵢ gg i y φᵢ(x)` on each `y`-fibre;
* `fibre_pyth`: hence `∫‖v - tP‖² dx = ∫‖v - Π^x v‖² dx + Σᵢ ‖gg i y‖²`;
* `cip_cy`: Fubini, `∫ φᵢ(x) cy j x dx = cc i j`;
* `gg_eq_coef`: `gg i y = ∫ φᵢ(x) rr(x, y) dx`.
Spec: `../notes/lean/tensor-poincare-spec.md`.
-/

noncomputable section
namespace Karman.Wake.Poinc
open Polynomial MeasureTheory Set
open scoped ComplexConjugate

section defs
variable (x₀ a y₀ b : ℝ) (n₁ n₂ : ℕ) (φ ψ : ℕ → ℝ[X]) (v : ℝ × ℝ → ℂ)

/-- The coefficient of `φ i` in the `y`-fibre of `v`. -/
def cx (i : ℕ) (y : ℝ) : ℂ := coef x₀ a φ (fun x => v (x, y)) i

/-- The coefficient of `ψ j` in the `x`-fibre of `v`. -/
def cy (j : ℕ) (x : ℝ) : ℂ := coef y₀ b ψ (fun y => v (x, y)) j

/-- The tensor coefficient `∫ ψⱼ(y) ∫ φᵢ(x) v(x, y) dx dy`. -/
def cc (i j : ℕ) : ℂ := coef y₀ b ψ (cx x₀ a φ v i) j

/-- The tensor projection. -/
def tP : ℝ × ℝ → ℂ := fun z => ∑ i ∈ Finset.range n₁, ∑ j ∈ Finset.range n₂,
  cc x₀ a y₀ b φ ψ v i j * pf (φ i) z.1 * pf (ψ j) z.2

/-- The `y`-remainder of the `i`-th coefficient. -/
def gg (i : ℕ) (y : ℝ) : ℂ :=
  cx x₀ a φ v i y - ∑ j ∈ Finset.range n₂, cc x₀ a y₀ b φ ψ v i j * pf (ψ j) y

/-- The `y`-remainder `v - Π^y v`. -/
def rr : ℝ × ℝ → ℂ := fun z => v z - proj y₀ b n₂ ψ (fun y => v (z.1, y)) z.2

end defs

section cont
variable {x₀ a y₀ b : ℝ} {n₁ n₂ : ℕ} {φ ψ : ℕ → ℝ[X]} {v : ℝ × ℝ → ℂ}

lemma continuous_cx (hv : Continuous v) (i : ℕ) : Continuous (cx x₀ a φ v i) := by
  have h : Continuous fun p : ℝ × ℝ => conj (pf (φ i) p.2) * v (p.2, p.1) :=
    (Complex.continuous_conj.comp ((continuous_pf _).comp continuous_snd)).mul
      (hv.comp (continuous_snd.prodMk continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

lemma continuous_cy (hv : Continuous v) (j : ℕ) : Continuous (cy y₀ b ψ v j) := by
  have h : Continuous fun p : ℝ × ℝ => conj (pf (ψ j) p.2) * v (p.1, p.2) :=
    (Complex.continuous_conj.comp ((continuous_pf _).comp continuous_snd)).mul
      (hv.comp (continuous_fst.prodMk continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

lemma continuous_tP : Continuous (tP x₀ a y₀ b n₁ n₂ φ ψ v) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_const.mul ((continuous_pf _).comp continuous_fst)).mul
      ((continuous_pf _).comp continuous_snd)

lemma continuous_gg (hv : Continuous v) (i : ℕ) : Continuous (gg x₀ a y₀ b n₂ φ ψ v i) :=
  (continuous_cx hv i).sub (continuous_sum_pf _ _ _)

/-- `(x, y) ↦ (Π^x v)(x, y)` is continuous. -/
lemma continuous_projx (hv : Continuous v) :
    Continuous fun z : ℝ × ℝ => proj x₀ a n₁ φ (fun x => v (x, z.2)) z.1 := by
  show Continuous fun z : ℝ × ℝ => ∑ i ∈ Finset.range n₁, cx x₀ a φ v i z.2 * pf (φ i) z.1
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_cx hv i).comp continuous_snd).mul ((continuous_pf _).comp continuous_fst)

/-- `(x, y) ↦ (Π^y v)(x, y)` is continuous. -/
lemma continuous_projy (hv : Continuous v) :
    Continuous fun z : ℝ × ℝ => proj y₀ b n₂ ψ (fun y => v (z.1, y)) z.2 := by
  show Continuous fun z : ℝ × ℝ => ∑ j ∈ Finset.range n₂, cy y₀ b ψ v j z.1 * pf (ψ j) z.2
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_cy hv j).comp continuous_fst).mul ((continuous_pf _).comp continuous_snd)

lemma continuous_rr (hv : Continuous v) : Continuous (rr y₀ b n₂ ψ v) :=
  hv.sub (continuous_projy hv)

end cont

section ident
variable {x₀ a y₀ b : ℝ} {n₁ n₂ : ℕ} {φ ψ : ℕ → ℝ[X]} {v : ℝ × ℝ → ℂ}

lemma decomp (x y : ℝ) :
    v (x, y) - tP x₀ a y₀ b n₁ n₂ φ ψ v (x, y)
      = (v (x, y) - proj x₀ a n₁ φ (fun x => v (x, y)) x)
        + ∑ i ∈ Finset.range n₁, gg x₀ a y₀ b n₂ φ ψ v i y * pf (φ i) x := by
  simp only [tP, gg, proj, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Finset.range n₁,
      (∑ j ∈ Finset.range n₂, cc x₀ a y₀ b φ ψ v i j * pf (ψ j) y) * pf (φ i) x
      = ∑ i ∈ Finset.range n₁, ∑ j ∈ Finset.range n₂,
          cc x₀ a y₀ b φ ψ v i j * pf (φ i) x * pf (ψ j) y :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]; simp only [cx]; ring

lemma fibre_pyth (hφ : IsONB x₀ a n₁ φ) (hv : Continuous v) (y : ℝ) :
    ∫ x in x₀..x₀ + a, ‖v (x, y) - tP x₀ a y₀ b n₁ n₂ φ ψ v (x, y)‖ ^ 2
      = (∫ x in x₀..x₀ + a, ‖v (x, y) - proj x₀ a n₁ φ (fun x => v (x, y)) x‖ ^ 2)
        + ∑ i ∈ Finset.range n₁, ‖gg x₀ a y₀ b n₂ φ ψ v i y‖ ^ 2 := by
  have hu : Continuous fun x => v (x, y) := hv.comp (continuous_id.prodMk continuous_const)
  simp_rw [decomp (x₀ := x₀) (a := a) (y₀ := y₀) (b := b) (n₁ := n₁) (n₂ := n₂) (φ := φ) (ψ := ψ)
    (v := v) _ y]
  exact onb_pyth hφ (w := fun x => v (x, y) - proj x₀ a n₁ φ (fun x => v (x, y)) x)
    (hu.sub (continuous_proj _)) (fun k hk => cip_pf_sub_proj hφ hu hk)
    (fun i => gg x₀ a y₀ b n₂ φ ψ v i y)

/-- Fubini: `∫ φᵢ(x) cy j x dx = cc i j`. -/
lemma cip_cy (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : Continuous v) (i j : ℕ) :
    cip x₀ a (pf (φ i)) (cy y₀ b ψ v j) = cc x₀ a y₀ b φ ψ v i j := by
  set F : ℝ × ℝ → ℂ := fun z => conj (pf (φ i) z.1) * (conj (pf (ψ j) z.2) * v z) with hF
  have hFc : Continuous F :=
    (Complex.continuous_conj.comp ((continuous_pf _).comp continuous_fst)).mul
      ((Complex.continuous_conj.comp ((continuous_pf _).comp continuous_snd)).mul hv)
  have h1 : cip x₀ a (pf (φ i)) (cy y₀ b ψ v j) = ∫ x in x₀..x₀ + a, ∫ y in y₀..y₀ + b, F (x, y) := by
    unfold cip cy coef cip
    congr 1; ext x
    rw [← intervalIntegral.integral_const_mul]
  have h2 : cc x₀ a y₀ b φ ψ v i j = ∫ y in y₀..y₀ + b, ∫ x in x₀..x₀ + a, F (x, y) := by
    unfold cc cx coef cip
    congr 1; ext y
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x
    simp only [hF]; ring
  rw [h1, h2, ← fubini_xy ha hb (intOn_rect hFc), ← fubini_yx ha hb (intOn_rect hFc)]

lemma gg_eq_coef (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : Continuous v) (i : ℕ) (y : ℝ) :
    gg x₀ a y₀ b n₂ φ ψ v i y = coef x₀ a φ (fun x => rr y₀ b n₂ ψ v (x, y)) i := by
  have hu : Continuous fun x => v (x, y) := hv.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous fun x => ∑ j ∈ Finset.range n₂, pf (ψ j) y * cy y₀ b ψ v j x :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_cy hv j)
  have hr : (fun x => rr y₀ b n₂ ψ v (x, y))
      = fun x => v (x, y) - ∑ j ∈ Finset.range n₂, pf (ψ j) y * cy y₀ b ψ v j x := by
    ext x; simp only [rr, proj]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]; rfl
  rw [coef, hr, cip_sub_right (continuous_pf _) hu hp,
    cip_sum_right _ (continuous_pf _) _ _ _ fun j => continuous_cy hv j]
  simp only [gg, cx, coef]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [cip_cy ha hb hv, mul_comm]

end ident

end Karman.Wake.Poinc

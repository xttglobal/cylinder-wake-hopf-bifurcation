import Karman.TensorPoincare4

/-! # Tensor Poincaré, part 5: the remainder inequality for a globally Lipschitz field

`core_ineq`: for `v` Lipschitz on `ℝ × ℝ` and the tensor projection `tP` built from orthonormal families,
`∫_R ‖v - tP‖² ≤ (a²/M₁) ∫_R ‖∂₁v‖² + (b²/M₂) ∫_R ‖∂₂v‖²`, from `ProjPoincare m₁ M₁`, `ProjPoincare m₂ M₂`.
Chain: Fubini; per fibre `∫‖v - tP‖² dx = ∫‖v - Π^x v‖² dx + Σ‖gᵢ(y)‖²`; the first by `ProjPoincare` on
`x`-fibres; `Σ‖gᵢ(y)‖² ≤ ∫‖v - Π^y v‖² dx` by Bessel; Fubini again; `ProjPoincare` on `y`-fibres.
Spec: `../notes/lean/tensor-poincare-spec.md`.
-/

noncomputable section
namespace Karman.Wake.Poinc
open Polynomial MeasureTheory Set
open scoped ComplexConjugate

theorem core_ineq {m₁ m₂ : ℕ} {M₁ M₂ : ℝ} (h₁ : ProjPoincare m₁ M₁) (h₂ : ProjPoincare m₂ M₂)
    {x₀ a y₀ b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ ψ : ℕ → ℝ[X]}
    (hφ : IsONB x₀ a (m₁ + 1) φ) (hψ : IsONB y₀ b (m₂ + 1) ψ) {v : ℝ × ℝ → ℂ} {K : NNReal}
    (hv : LipschitzWith K v) :
    ∫ z in rect x₀ a y₀ b, ‖v z - tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v z‖ ^ 2
      ≤ a ^ 2 / M₁ * (∫ z in rect x₀ a y₀ b, ‖fderiv ℝ v z (1, 0)‖ ^ 2)
        + b ^ 2 / M₂ * ∫ z in rect x₀ a y₀ b, ‖fderiv ℝ v z (0, 1)‖ ^ 2 := by
  have hvc := hv.continuous
  have hTc : Continuous (tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v) := continuous_tP
  -- the x-remainder and the coefficient remainders
  have hfW : Continuous fun z : ℝ × ℝ =>
      ‖v z - proj x₀ a (m₁ + 1) φ (fun x => v (x, z.2)) z.1‖ ^ 2 :=
    (hvc.sub (continuous_projx hvc)).norm.pow 2
  have hWi : IntervalIntegrable (fun y => ∫ x in x₀..x₀ + a,
      ‖v (x, y) - proj x₀ a (m₁ + 1) φ (fun x => v (x, y)) x‖ ^ 2) volume y₀ (y₀ + b) :=
    intble_yx ha.le hb.le (intOn_rect hfW)
  have hGc : Continuous fun y =>
      ∑ i ∈ Finset.range (m₁ + 1), ‖gg x₀ a y₀ b (m₂ + 1) φ ψ v i y‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_gg hvc i).norm.pow 2
  -- step 1: Fubini and Pythagoras on each fibre
  have e1 : ∫ z in rect x₀ a y₀ b, ‖v z - tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v z‖ ^ 2
      = (∫ y in y₀..y₀ + b, ∫ x in x₀..x₀ + a,
          ‖v (x, y) - proj x₀ a (m₁ + 1) φ (fun x => v (x, y)) x‖ ^ 2)
        + ∫ y in y₀..y₀ + b,
          ∑ i ∈ Finset.range (m₁ + 1), ‖gg x₀ a y₀ b (m₂ + 1) φ ψ v i y‖ ^ 2 := by
    rw [fubini_yx ha.le hb.le (intOn_rect (f := fun z =>
      ‖v z - tP x₀ a y₀ b (m₁ + 1) (m₂ + 1) φ ψ v z‖ ^ 2) ((hvc.sub hTc).norm.pow 2)),
      ← intervalIntegral.integral_add hWi (hGc.intervalIntegrable _ _)]
    congr 1; ext y; exact fibre_pyth hφ hvc y
  -- step 2: the x-remainder, fibrewise ProjPoincare
  have hD1 := integrableOn_fderiv_sq hv (1, 0) x₀ a y₀ b
  have hD2 := integrableOn_fderiv_sq hv (0, 1) x₀ a y₀ b
  have b1 : (∫ y in y₀..y₀ + b, ∫ x in x₀..x₀ + a,
      ‖v (x, y) - proj x₀ a (m₁ + 1) φ (fun x => v (x, y)) x‖ ^ 2)
      ≤ a ^ 2 / M₁ * ∫ z in rect x₀ a y₀ b, ‖fderiv ℝ v z (1, 0)‖ ^ 2 := by
    rw [fubini_yx ha.le hb.le hD1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae (by linarith) hWi
      ((intble_yx ha.le hb.le hD1).const_mul _) ?_
    filter_upwards [ae_fibre_deriv_x hv x₀ a] with y hy
    exact (proj_poincare h₁ hφ ha (u := fun x => v (x, y)) (hvc.comp (continuous_id.prodMk continuous_const))
      (lip_fibre_x hv y x₀ a)).trans_eq (by rw [hy])
  -- step 3: Bessel for the coefficient remainders
  have hRc : Continuous (rr y₀ b (m₂ + 1) ψ v) := continuous_rr hvc
  have hRi := intOn_rect (x₀ := x₀) (a := a) (y₀ := y₀) (b := b)
    (f := fun z => ‖rr y₀ b (m₂ + 1) ψ v z‖ ^ 2) (hRc.norm.pow 2)
  have b2 : (∫ y in y₀..y₀ + b,
      ∑ i ∈ Finset.range (m₁ + 1), ‖gg x₀ a y₀ b (m₂ + 1) φ ψ v i y‖ ^ 2)
      ≤ ∫ y in y₀..y₀ + b, ∫ x in x₀..x₀ + a, ‖rr y₀ b (m₂ + 1) ψ v (x, y)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) (hGc.intervalIntegrable _ _)
      (intble_yx ha.le hb.le hRi) fun y _ => ?_
    refine le_trans (le_of_eq ?_)
      (bessel hφ ha.le (u := fun x => rr y₀ b (m₂ + 1) ψ v (x, y))
        (hRc.comp (continuous_id.prodMk continuous_const)))
    exact Finset.sum_congr rfl fun i _ => by rw [gg_eq_coef ha.le hb.le hvc]
  have e3 : (∫ y in y₀..y₀ + b, ∫ x in x₀..x₀ + a, ‖rr y₀ b (m₂ + 1) ψ v (x, y)‖ ^ 2)
      = ∫ x in x₀..x₀ + a, ∫ y in y₀..y₀ + b, ‖rr y₀ b (m₂ + 1) ψ v (x, y)‖ ^ 2 := by
    rw [← fubini_yx ha.le hb.le hRi, fubini_xy ha.le hb.le hRi]
  -- step 4: the y-remainder, fibrewise ProjPoincare
  have b3 : (∫ x in x₀..x₀ + a, ∫ y in y₀..y₀ + b, ‖rr y₀ b (m₂ + 1) ψ v (x, y)‖ ^ 2)
      ≤ b ^ 2 / M₂ * ∫ z in rect x₀ a y₀ b, ‖fderiv ℝ v z (0, 1)‖ ^ 2 := by
    rw [fubini_xy ha.le hb.le hD2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae (by linarith) (intble_xy ha.le hb.le hRi)
      ((intble_xy ha.le hb.le hD2).const_mul _) ?_
    filter_upwards [ae_fibre_deriv_y hv y₀ b] with x hx
    exact (proj_poincare h₂ hψ hb (u := fun y => v (x, y)) (hvc.comp (continuous_const.prodMk continuous_id))
      (lip_fibre_y hv x y₀ b)).trans_eq (by rw [hx])
  rw [e1]
  exact add_le_add b1 ((b2.trans_eq e3).trans b3)

end Karman.Wake.Poinc

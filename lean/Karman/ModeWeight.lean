import Karman.BlockRoot
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Pairing and mass of the fitted first harmonic -/

namespace Karman.Wake

/-- Centre the old Schur equation at its zero and divide the pencil by the
frequency scale T, so that the mass column is M. The stored polynomial A
uses the same translation and scaling. The last comparison is the derivative
majorant from `../karmanhopf/tools/pairing.py`, recorded in
`../karmanhopf/sessions/astra/turn-3.log` (Pairing radius). -/
theorem jet_pairing_error {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L M : V →L[ℂ] V) (p : ℂ → V) (z : ℂ → V →L[ℂ] ℂ) (A : ℂ → ℂ) (e : ℝ)
    (hp : DifferentiableAt ℂ p 0) (hz : DifferentiableAt ℂ z 0)
    (hL : L (p 0) = 0) (hleft : ∀ x, z 0 (L x) = 0)
    (hA : DifferentiableAt ℂ A 0)
    (hd : DifferentiableOn ℂ (fun t => z t (L (p t) + t • M (p t)) - A t)
      (Metric.closedBall 0 (1 - 0.00402)))
    (hb : ∀ t ∈ Metric.sphere (0 : ℂ) (1 - 0.00402),
      ‖z t (L (p t) + t • M (p t)) - A t‖ ≤ e)
    (hc : ‖deriv A 0 - (⟨0.01336003,0.00066265⟩ : ℂ)‖ +
      e / (1 - 0.00402) < 0.000078) :
    ‖z 0 (M (p 0)) - (⟨0.01336003,0.00066265⟩ : ℂ)‖ < 0.000078 := by
  have hdif : HasDerivAt (fun t => z t (L (p t) + t • M (p t)) - A t)
      (z 0 (M (p 0)) - deriv A 0) 0 :=
    (scalar_deriv_moving L M p z hp hz hL hleft).sub hA.hasDerivAt
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    (hd.diffContOnCl_ball (Set.Subset.refl _)) hb
  rw [hdif.deriv] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv A 0) _).trans_lt ?_
  rw [add_comm]
  exact (add_le_add le_rfl he).trans_lt hc

/-- A correction perpendicular to the reference vector does not change the
projection of the old trial. Estimate the change of scale on that line. -/
private theorem mode_scale {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p p₀ P U r : V} {a : ℂ} {d f b : ℝ}
    (ha : p = a • p₀) (hproj : inner ℂ r p₀ = inner ℂ r U)
    (hr : 0.98 ≤ ‖r‖) (ht : ‖U - r‖ ≤ 0.000014)
    (hp : ‖p - P‖ ≤ d) (hu : ‖U - P‖ ≤ f)
    (hbf : d + f ≤ b * 0.979986) : ‖a - 1‖ ≤ b := by
  have hlow : ‖r‖ * 0.979986 ≤ ‖inner ℂ r U‖ := by
    have hs := norm_sub_norm_le (inner ℂ r r) (inner ℂ r U)
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, ← inner_sub_right] at hs
    have hc := (norm_inner_le_norm (𝕜 := ℂ) r (r - U))
    rw [norm_sub_rev r U] at hc
    linarith only [hs, hc, mul_le_mul_of_nonneg_left ht (norm_nonneg r),
      mul_le_mul_of_nonneg_left hr (norm_nonneg r)]
  have hdist : ‖p - U‖ ≤ d + f := by
    refine (norm_sub_le_norm_sub_add_norm_sub p P U).trans ?_
    rw [norm_sub_rev P U]
    exact add_le_add hp hu
  have hrpos : 0 < ‖r‖ := lt_of_lt_of_le (by norm_num) hr
  apply (mul_le_mul_iff_left₀ (mul_pos hrpos (by norm_num : (0:ℝ) < 0.979986))).mp
  calc
    _ ≤ ‖a - 1‖ * ‖inner ℂ r U‖ := mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    _ = ‖inner ℂ r (p - U)‖ := by
      rw [← norm_mul, inner_sub_right, ha, inner_smul_right, hproj, sub_mul, one_mul]
    _ ≤ ‖r‖ * ‖p - U‖ := norm_inner_le_norm _ _
    _ ≤ ‖r‖ * (b * 0.979986) :=
      mul_le_mul_of_nonneg_left (hdist.trans hbf) hrpos.le
    _ = _ := mul_left_comm _ _ _

private theorem mode_product {a b : ℂ} {u v : ℝ}
    (ha : ‖a - 1‖ ≤ u) (hb : ‖b - 1‖ ≤ v) :
    ‖a * b - 1‖ ≤ (u + 1) * v + u := by
  have hau : ‖a‖ ≤ u + 1 := by
    simpa only [norm_one] using
      (norm_le_norm_sub_add a 1).trans (add_le_add ha le_rfl)
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ha)
  rw [norm_mul]
  exact mul_le_mul hau hb (norm_nonneg _) ((norm_nonneg a).trans hau)

/-- Pairing and mass use the same fitted primal vector. The map `ι` sends
the energy space V to the mass space E. Here `p₀,z₀` are the old exact
null vectors, `U,W` their trials and `u,w` the reference vectors
at jet parameter t = 0. The projections agree by the complementary correction, and the two
line relations follow from simplicity. Use `jet_pairing_error` for `hpair`.

Paths below are relative to `../karmanhopf`. Reference and compressed
constant mass bounds come from `tools/jetcheck.py` and `tools/inverse.py`
in `runs/final-assembly.log`. Trial motion and compression come from
`tools/pairing.py` in `sessions/astra/turn-3.log` (Pairing radius).
The fitted radii about the fixed fields `P,Z` are the bounds from
`tools/tight.py` in `runs/final-tight.log`. The displacement from the
compressed constant term `c` to `P` uses the positive orders in
`tools/side.py`, `runs/final-side.log` (portable constant, change to fitted).
Using the fitted radii directly also bounds the two changes in projection. -/
theorem mode_weight {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ι : V →ₗ[ℂ] E) (hι : ∀ x, ‖ι x‖ ≤ ‖x‖ / 0.186)
    (p z p₀ z₀ P Z U W u w c : V)
    (hp : ‖ι c‖ ∈ Set.Ioo 1.803 1.804)
    (hc : ‖P - c‖ ≤ 0.000282 - 0.00003467)
    (hd : ‖p - P‖ ≤ 0.00003467) (hz : ‖z - Z‖ ≤ 0.00002262)
    (hU : ‖U - P‖ ≤ 0.00005562) (hW : ‖W - Z‖ ≤ 0.00004018)
    (hu : 0.98 ≤ ‖u‖) (hw : 0.98 ≤ ‖w‖)
    (htu : ‖U - u‖ ≤ 0.000014) (htw : ‖W - w‖ ≤ 0.000014)
    (hpu : inner ℂ u p₀ = inner ℂ u U) (hzw : inner ℂ w z₀ = inner ℂ w W)
    (hpl : ∃ a : ℂ, p = a • p₀) (hzl : ∃ b : ℂ, z = b • z₀)
    (hpair : ‖inner ℂ (ι z₀) (ι p₀) - (⟨0.01336003,0.00066265⟩ : ℂ)‖ ≤ 0.000078) :
    ‖inner ℂ (ι z) (ι p) / (⟨0.01336003,0.00066265⟩ : ℂ) - 1‖ < 0.00602 ∧
    ‖ι p‖ ∈ Set.Ioo (1.803 - 0.000282 / 0.186) (1.804 + 0.000282 / 0.186) := by
  constructor
  · obtain ⟨a, ha⟩ := hpl
    obtain ⟨b, hb⟩ := hzl
    have hap : ‖a - 1‖ ≤ 0.0001 := mode_scale ha hpu hu htu hd hU (by norm_num)
    have hbz : ‖b - 1‖ ≤ 0.00007 := mode_scale hb hzw hw htw hz hW (by norm_num)
    have hconj : ‖starRingEnd ℂ b - 1‖ ≤ 0.00007 := by
      rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
      exact hbz
    let D : ℂ := ⟨0.01336003,0.00066265⟩
    have hre : 0.01336003 ≤ ‖D‖ := Complex.re_le_norm D
    have hpos : 0 < ‖D‖ := lt_of_lt_of_le (by norm_num) hre
    have hrel : ‖inner ℂ (ι z₀) (ι p₀) / D - 1‖ ≤ 0.00584 := by
      rw [div_sub_one (norm_pos_iff.mp hpos), Complex.norm_div, div_le_iff₀ hpos]
      exact hpair.trans ((show (0.000078 : ℝ) ≤ 0.00584 * 0.01336003 by norm_num).trans
        (mul_le_mul_of_nonneg_left hre (by norm_num)))
    rw [ha, hb, map_smul, map_smul, inner_smul_left, inner_smul_right,
      mul_div_assoc, mul_div_assoc]
    exact (mode_product hconj (mode_product hap hrel)).trans_lt (by norm_num)
  · have hpc : ‖p - c‖ ≤ 0.000282 :=
      (norm_sub_le_norm_sub_add_norm_sub p P c).trans
        ((add_le_add hd hc).trans (by norm_num))
    have hmass : ‖ι p - ι c‖ ≤ 0.000282 / 0.186 := by
      rw [← map_sub]
      exact (hι _).trans (div_le_div_of_nonneg_right hpc (by norm_num))
    obtain ⟨hlo, hhi⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hmass)
    exact ⟨by linarith only [hlo, hp.1], by linarith only [hhi, hp.2]⟩

#print axioms jet_pairing_error
#print axioms mode_weight

end Karman.Wake

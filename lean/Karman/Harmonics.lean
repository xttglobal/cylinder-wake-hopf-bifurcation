import Karman.Statement
import Mathlib.Tactic.Linarith

/-! Harmonic exclusion from the two stream comparisons at the twelfth harmonic. -/

namespace Karman.Wake
open MeasureTheory Filter

/-- At the fixed rotation and mass weight for harmonic 12, `Ee` and `Eo` are the
squared energies of the two stream components, `Be` and `Bo` their rotated real
parts, and `Fe` and `Fo` the squared norms of the corresponding functional vectors.
Both parities use the larger of the two functional bounds in the last row of
the separation table in `karmanhopf/notes/assembly.md`, leaving a gap of 0.092992. -/
theorem rotated_pos_twelve (B : ℕ → Jet ℂ → ℝ)
    (Ee Eo Be Bo Fe Fo : Jet ℂ → ℝ)
    (henergy : ∀ v, Z v → 0 ≤ Ee v ∧ 0 ≤ Eo v)
    (hzero : ∀ v, Z v → Ee v = 0 → Eo v = 0 → v.u =ᵐ[dx] 0)
    (hsplit : ∀ v, Z v → B 12 v = Be v + Bo v)
    (he : ∀ v, Z v → 0.449890 * Ee v ≤ Be v + Fe v)
    (ho : ∀ v, Z v → 0.449890 * Eo v ≤ Bo v + Fo v)
    (hge : ∀ v, Z v → Fe v ≤ 0.356898 * Ee v)
    (hgo : ∀ v, Z v → Fo v ≤ 0.356898 * Eo v) :
    ∀ v, Z v → ¬ v.u =ᵐ[dx] 0 → 0 < B 12 v := by
  intro v hv hn
  obtain ⟨hne, hno⟩ := henergy v hv
  have hgap : 0.092992 * Ee v + 0.092992 * Eo v ≤ B 12 v := by
    rw [hsplit v hv]
    linarith only [he v hv, ho v hv, hge v hv, hgo v hv]
  by_contra! hle
  exact hn (hzero v hv (by linarith only [hgap, hle, hne, hno])
    (by linarith only [hgap, hle, hne, hno]))

/-- The finitely many low harmonics use the kernel tests in both parities.
Above them the fixed rotation gives a nonnegative mass increment. The index-zero
implication converts each kernel exclusion into a resolvent statement. -/
theorem higher_resolvent {l w : ℝ} {u : Jet ℝ}
    (B : ℕ → Jet ℂ → ℝ) (mass : Jet ℂ → ℝ)
    (hm : ∀ v, 0 ≤ mass v)
    (hform : ∀ k : ℕ, 12 ≤ k → ∀ v, Z v →
       B k v = B 12 v + (k-12 : ℝ) * mass v)
    (hpos : ∀ v, Z v → ¬ v.u =ᵐ[dx] 0 → 0 < B 12 v)
    (hdiag : ∀ k : ℕ, 12 ≤ k → ∀ v, Shifted l u (k * (w * Complex.I)) v 0 → B k v = 0)
    (hlo : ∀ k : ℕ, 2 ≤ k → k < 12 → ∀ v, Shifted l u (k * (w * Complex.I)) v 0 →
      v.u =ᵐ[dx] 0)
    (hindex : ∀ k : ℕ, 2 ≤ k →
       (∀ v, Shifted l u (k * (w * Complex.I)) v 0 → v.u =ᵐ[dx] 0) →
       Resolvent l u (k * (w * Complex.I))) :
    ∀ k : ℕ, 2 ≤ k → Resolvent l u (k * (w * Complex.I)) := by
  intro k hk
  apply hindex k hk
  rcases lt_or_ge k 12 with hlt | hge
  · exact hlo k hk hlt
  intro v hv
  by_contra hn
  have hcast : (12 : ℝ) ≤ k := by exact_mod_cast hge
  have hinc := mul_nonneg (sub_nonneg.mpr hcast) (hm v)
  have hposk : 0 < B k v := by
    rw [hform k hge v hv.1]
    exact add_pos_of_pos_of_nonneg (hpos v hv.1 hn) hinc
  exact hposk.ne' (hdiag k hge v hv)

#print axioms rotated_pos_twelve
#print axioms higher_resolvent

end Karman.Wake

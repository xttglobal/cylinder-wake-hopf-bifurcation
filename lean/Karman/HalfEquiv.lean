import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! Half-period symmetry of the normalized wake equation. -/

namespace Karman.Wake

/-- A half-period shift negates the normalized profile after transforming
the correction by `R`. The linear terms change sign and the quadratic term
is unchanged, so the transformed equation has amplitude `-x`. -/
theorem half_equiv {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (v : X) (w : ℝ) (ι : Z →L[ℝ] X) (R : Z →L[ℝ] Z) (S : X →L[ℝ] X) (U : Y →L[ℝ] Y)
    (hs : S v = -v) (hi : ∀ z, S (ι z) = -(ι (R z)))
    (ht : ∀ t y, U (T t y) = T t (S y)) (hb : ∀ y, U (B y) = B (S y))
    (hn : ∀ y, U (N y y) = N (S y) (S y)) :
    ∀ x : ℝ, ∀ z : Z, ∀ t f : ℝ,
      let p := v + ι z
      let r := v + ι (R z)
      T t p + (f - w) • B p + (x * t) • N p p = 0 →
      T t r + (f - w) • B r + (-x * t) • N r r = 0 := by
  intro x z t f p r he
  have hp : S p = -r := by
    dsimp only [p, r]
    rw [map_add, hs, hi, neg_add]
  have h := congrArg U he
  rw [map_add, map_add, map_smul, map_smul, map_zero, ht, hb, hn, hp] at h
  simpa only [map_neg, neg_apply, neg_neg, smul_neg, neg_add, neg_mul, neg_smul, neg_zero]
    using congrArg Neg.neg h

/-- An odd functional annihilates the quadratic term of an odd mode. -/
theorem half_zero {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : X →L[ℝ] X →L[ℝ] Y) (v : X) (S : X →L[ℝ] X) (U : Y →L[ℝ] Y)
    (φ : Y →L[ℝ] ℂ) (hs : S v = -v) (hn : ∀ y, U (N y y) = N (S y) (S y))
    (hφ : ∀ y, φ (U y) = -φ y) : φ (N v v) = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  simpa only [hn, hs, map_neg, neg_apply, neg_neg] using hφ (N v v)

#print axioms half_equiv
#print axioms half_zero

end Karman.Wake

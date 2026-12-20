import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Combine the mean and second harmonic responses in the projected cubic term. -/

namespace Karman.Wake

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- On the chosen subspace the forced response is uniquely the sum of the two modes. -/
theorem cubic_mix
    (T : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y) (π : Y →L[ℝ] ℂ) (l : ℝ)
    (ι : Z →L[ℝ] X) (hinj : Function.Injective (T.comp ι)) (v : X)
    (a h : Z) (fa fh : Y) (A B C H D : ℂ)
    (hf : -(l • N v v) = fa + fh) (ha : T (ι a) = fa) (hh : T (ι h) = fh)
    (hm : π (N (ι a) v + N v (ι a)) = (A + B + C) / D)
    (hs : π (N (ι h) v + N v (ι h)) = H / D) :
    ∀ r : X, r ∈ Set.range ι → T r = -(l • N v v) →
      (l : ℂ) * (A + B + C + H) / D = l • π (N r v + N v r) := by
  rintro _ ⟨z, rfl⟩ hz
  have he : z = a + h := by
    apply hinj
    change T (ι z) = T (ι (a + h))
    rw [hz, hf, map_add, map_add, ha, hh]
  let F := π.comp (N.flip v + N v)
  change F (ι a) = _ at hm
  change F (ι h) = _ at hs
  change _ = l • F (ι z)
  rw [he, map_add, map_add, hm, hs, Complex.real_smul, mul_div_assoc, add_div]

/-- If the projected product vanishes on the kernel, the coefficient is the same
for every forced response, as required by `projection_join`. -/
theorem cubic_kernel
    (T : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y) (π : Y →L[ℝ] ℂ) (l : ℝ)
    (ι : Z →L[ℝ] X) (hinj : Function.Injective (T.comp ι)) (v : X)
    (a h : Z) (fa fh : Y) (A B C H D : ℂ)
    (hf : -(l • N v v) = fa + fh) (ha : T (ι a) = fa) (hh : T (ι h) = fh)
    (hm : π (N (ι a) v + N v (ι a)) = (A + B + C) / D)
    (hs : π (N (ι h) v + N v (ι h)) = H / D)
    (hker : ∀ r : X, T r = 0 → π (N r v + N v r) = 0) :
    ∀ r : X, T r = -(l • N v v) →
      (l : ℂ) * (A + B + C + H) / D = l • π (N r v + N v r) := by
  intro r hr
  have hsum : T (ι (a + h)) = -(l • N v v) := by
    rw [map_add, map_add, ha, hh, hf]
  have hzero := hker (r - ι (a + h)) (by rw [map_sub, hr, hsum, sub_self])
  let F := π.comp (N.flip v + N v)
  change F (r - ι (a + h)) = 0 at hzero
  rw [map_sub, sub_eq_zero] at hzero
  change _ = l • F r
  rw [hzero]
  exact cubic_mix T N π l ι hinj v a h fa fh A B C H D hf ha hh hm hs
    _ ⟨a + h, rfl⟩ hsum

#print axioms cubic_mix
#print axioms cubic_kernel

end Karman.Wake

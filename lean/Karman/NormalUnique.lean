import Karman.NormalCut
import Karman.NormalReverse

/-! Local uniqueness of periodic wakes up to translation. -/

namespace Karman.Wake

open Filter
open scoped Topology

/-- Every sufficiently small periodic wake is a translate of a branch solution
with positive amplitude below the prescribed bound. -/
theorem normal_unique {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (v : X) (l w : ℝ) (ι : Z →L[ℝ] X) (q : ℝ) (b : ℝ → Flow) (rep : X → Oscillation)
    (φ ψ : EnergySpace →L[ℝ] ℝ) (r K : ℝ) (hr : 0 < r) (hk : 0 < K)
    (rev : ∀ t f u, |t-l| < r → size q w f u < r → Periodic q t f (b t).vel u →
      ∃ (x θ : ℝ) (z : Z), 0 ≤ x ∧ φ (waveform u) = x * Real.cos θ ∧
      ψ (waveform u) = x * Real.sin θ ∧
      let y := x • v + ι z
      ‖y‖ ≤ K * size q w f u ∧ y ≠ 0 ∧ Translate u (rep y) ∧
      T t y + (f - w) • B y + t • N y y = 0)
    (ht : ContinuousAt T l) (hv : T l v = 0)
    (C : ℝ) (hc : 0 < C) (hi : ∀ z, ‖z‖ ≤ C * ‖T l (ι z)‖)
    (L W : ℝ → ℝ) (Q : ℝ → X)
    (hu : ∀ᶠ y in 𝓝 ((0 : ℝ), (0 : Z), l, w),
        let p := v + ι y.2.1
        T y.2.2.1 p + (y.2.2.2 - w) • B p + (y.1 * y.2.2.1) • N p p = 0 →
        y.2.2.1 = L y.1 ∧ y.2.2.2 = W y.1 ∧ p = Q y.1) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t f u, |t-l| < η →
      size q w f u < η → Periodic q t f (b t).vel u →
      ∃ x ∈ Set.Ioo 0 ε, t = L x ∧ f = W x ∧ Translate u (rep (x • Q x)) := by
  intro ε hε
  obtain ⟨δ, hδ, hreverse⟩ := normal_reverse T B N v l w ι ht hv C hc hi L W Q hu
  obtain ⟨η, hη, hcut⟩ :=
    normal_cut T B N v l w ι q b rep φ ψ r K hr hk rev (min δ ε) (lt_min hδ hε)
  refine ⟨η, hη, ?_⟩
  intro t f u htl hs hp
  obtain ⟨ht', hf', x, θ, z, hx, hxs, _, _, hy, hne, htrans, heq⟩ := hcut t f u htl hs hp
  obtain ⟨hxδ, hxε⟩ := lt_min_iff.mp hxs
  obtain ⟨hpos, hL, hW, hQ⟩ := hreverse t f x z (lt_min_iff.mp ht').1
    (lt_min_iff.mp hf').1 hx hxδ (lt_min_iff.mp hy).1 hne heq
  exact ⟨x, ⟨hpos, hxε⟩, hL, hW, hQ ▸ htrans⟩

#print axioms normal_unique

end Karman.Wake

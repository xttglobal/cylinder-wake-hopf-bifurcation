import Karman.PhaseRep
import Karman.PhysicalEnergy

/-! # Phase normalization of the reverse representation -/

namespace Karman.Wake

/-- Rotate the lifted periodic solution into the phase slice. Equivariance
transports the equation, and the lift bounds hold at the chosen phase. -/
theorem phase_back {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℝ → X →L[ℝ] Y) (B : X →L[ℝ] Y) (N : X →L[ℝ] X →L[ℝ] Y)
    (v : X) (l w : ℝ) (ι : Z →L[ℝ] X) (q : ℝ) (b : ℝ → Flow) (rep : X → Oscillation)
    (φ ψ : EnergySpace →L[ℝ] ℝ) (r K : ℝ) (hr : 0 < r) (hk : 0 < K)
    (M : X →L[ℝ] EnergySpace) (R : ℝ → X →L[ℝ] X) (U : ℝ → Y →L[ℝ] Y)
    (hp : φ (M v) = 1) (hq : ψ (M v) = 0)
    (hz : ∀ y, φ (M y) = 0 → ψ (M y) = 0 → ∃ z, ι z = y)
    (hP : ∀ t y, φ (M (R t y)) = Real.cos t * φ (M y) + Real.sin t * ψ (M y))
    (hQ : ∀ t y, ψ (M (R t y)) = Real.cos t * ψ (M y) - Real.sin t * φ (M y))
    (hT : ∀ θ t y, U θ (T t y) = T t (R θ y)) (hB : ∀ θ y, U θ (B y) = B (R θ y))
    (hN : ∀ θ y, U θ (N y y) = N (R θ y) (R θ y))
    (back : ∀ t f u, |t-l| < r → size q w f u < r → Periodic q t f (b t).vel u →
      ∃ y, M y = waveform u ∧ T t y + (f - w) • B y + t • N y y = 0 ∧
        ∀ θ, ‖R θ y‖ ≤ K * size q w f u ∧ R θ y ≠ 0 ∧ Translate u (rep (R θ y))) :
    ∀ t f u, |t-l| < r → size q w f u < r → Periodic q t f (b t).vel u →
      ∃ (x θ : ℝ) (z : Z), 0 ≤ x ∧ φ (waveform u) = x * Real.cos θ ∧
      ψ (waveform u) = x * Real.sin θ ∧
      let y := x • v + ι z
      ‖y‖ ≤ K * size q w f u ∧ y ≠ 0 ∧ Translate u (rep y) ∧
      T t y + (f - w) • B y + t • N y y = 0 := by
  intro t f u ht hs hu
  obtain ⟨y, hM, heq, hrot⟩ := back t f u ht hs hu
  obtain ⟨x, θ, z, hx, hφ, hψ, hy⟩ :=
    phase_rep v ι (φ.comp M) (ψ.comp M) hp hq hz (fun s a => R s a) hP hQ y
  rw [← hM]
  refine ⟨x, θ, z, hx, hφ, hψ, ?_⟩
  dsimp only
  rw [← hy]
  obtain ⟨hnorm, hne, htr⟩ := hrot θ
  refine ⟨hnorm, hne, htr, ?_⟩
  have h := congrArg (U θ) heq
  rw [map_add, map_add, map_smul, map_smul, hT, hB, hN, map_zero] at h
  exact h

#print axioms phase_back

end Karman.Wake

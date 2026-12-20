import Karman.LowWire

/-! # Main's binder `low` for the frequency-k pencils, from `lowCore` and the kernel clause

With HS k := `Freq.HSK k` and U k l := `Freq.UKz z gs k l` (z the tracked eigenvalue, gs l the steady correction at l),
Main's `low` (Main.lean l. 314–342, which takes the frequency band |λ_c/l·Im z − 8.5561| < .00251 as a premise since
19 Dec 18:30 UTC; the main proof supplies it by `tracked_band`) follows from

* `lowCore St k` for 2 ≤ k ≤ 11 (one statement about the fixed operator `centreK k` each),
* the steady correction's clauses (`SteadyCmp`) at every l of the crossing interval and `BaseChangeCertified`,
* the kernel clause for these U (`hker`): a solution of the shifted equation at k·z gives a kernel vector of U k l that
  vanishes only if the velocity does (the weak identity, `KernelWeak`/`InteriorDense`).

All clauses but the kernel clause are `low_of_core` (LowWire.lean).
-/

noncomputable section
namespace Karman.Wake
namespace Freq
open MeasureTheory VK

/-- **`low` from the centre statements and the kernel clause.** The conclusion is Main's `low` with HS := `HSK`,
U := `UKz z gs`, `tracked (movingScalar realP)` := z and the steady velocity u l. -/
theorem low_discharge {St : Type} [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    (z : ℝ → ℂ) (gs : ℝ → Point → Idx → ℝ) (u : ℝ → Jet ℝ)
    (hs : ∀ l ∈ Set.Ioo 23.4639607 23.4639762, ∃ φ, SteadyCmp (gs l) φ) (hP : BaseChangeCertified)
    (hC : ∀ k : ℕ, 2 ≤ k → k < 12 → lowCore St k)
    (hker : ∀ l ∈ Set.Ioo 23.4639607 23.4639762, (z l).re = 0 → ∀ k : ℕ, 2 ≤ k → k < 12 →
      ∀ v, Shifted l (u l) (k * z l) v 0 → ∃ x, UKz z gs k l x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) :
    ∀ l ∈ Set.Ioo 23.4639607 23.4639762, (z l).re = 0 →
      |LC / l * (z l).im - 8.5561| < 0.00251 →
      ∀ k : ℕ, 2 ≤ k → k < 12 →
      let zz := z l
      let L := UKz z gs k l
      ∃ (n : ℕ) (B : HSK k →L[ℂ] HSK k) (Λ : HSK k →L[ℂ] EuclideanSpace ℂ (Fin n))
        (P : HSK k →L[ℂ] St) (g m : HSK k → ℝ) (d : ℂ) (r ω : ℝ),
        0.1868 * k ≤ r ∧ |(k : ℝ) * 8.5561 - ω| ≤ 0.000001 * k ∧
        (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / r) ∧
        (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotDelta k : ℂ) * Complex.I ∧
        (∀ w, ∃ z' : ℂ, ‖z'‖ ≤ LC*0.0000002*64.75 * ‖w‖^2 ∧
          ((5404319552844595/18014398509481984:ℝ)-rotGamma k)*‖w‖^2 ≤
            (d * (inner ℂ w (L w) + z')).re + ‖Λ w‖^2) ∧
        (∀ x y, ‖inner ℂ y ((L - B) x)‖ ≤
          |l - LC| / l * g x * g y + LC * 64.75 * 0.0000002 * ‖x‖ * ‖y‖ +
          (0.32 * |l - LC| + LC * 0.000002) * m x * g y +
            |(k : ℝ) * (LC / l * zz.im) - ω| * m x * m y) ∧
        (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
           (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
           (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → HSK k)
           (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → St),
          (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
          (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
            ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
            ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
          (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper k true) (rotUpper k false)-e : ℝ) •
              ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re)) ∧
        (∀ v, Shifted l (u l) (k * zz) v 0 → ∃ x, L x = 0 ∧ (x = 0 → v.u =ᵐ[dx] 0)) := by
  intro l hl hz hν k hk2 hk
  obtain ⟨φ, hφ⟩ := hs l hl
  obtain ⟨n, B, Λ, P, g, m, d, r, ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    low_of_core (St := St) z gs hl hz hν hφ hP hk2 hk (hC k hk2 hk)
  exact ⟨n, B, Λ, P, g, m, d, r, ω, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hker l hl hz k hk2 hk⟩

end Freq
end Karman.Wake

#print axioms Karman.Wake.Freq.low_discharge

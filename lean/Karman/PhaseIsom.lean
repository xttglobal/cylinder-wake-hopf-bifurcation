import Karman.PhaseSplitOnto
import Karman.MeanBlockOnto
import Karman.MeanCoker
import Karman.PhaseBlock

namespace Karman.Wake

/-- A surjective mean operator and injectivity on the mean subspace give a
bijective mean block. The phase block then transfers index zero to `T`. -/
theorem phase_isom {X F U V D C : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup C] [Module ℝ C]
    (T : X →ₗ[ℝ] F) (Q : U →ₗ[ℝ] V) (A : X →ₗ[ℝ] U) (B : F →ₗ[ℝ] V)
    (L : D →ₗ[ℝ] C) (hL : Function.Surjective L)
    (inj : ∀ x, T x = 0 → A x = 0 → x = 0)
    (data : ∃ (i : D →ₗ[ℝ] X) (j : C →ₗ[ℝ] F) (k : U →ₗ[ℝ] X) (n : V →ₗ[ℝ] F),
      (∀ d, A (i d) = 0) ∧ (∀ f, B f = 0 → ∃ c, j c = f) ∧
      (∀ d, T (i d) = j (L d)) ∧ (∀ u, A (k u) = u) ∧ (∀ v, B (n v) = v) ∧
      (∀ x, A x = 0 → B (T x) = 0) ∧ (∀ u, B (T (k u)) = Q u))
    (fin : FiniteDimensional ℝ (V ⧸ LinearMap.range Q))
    (eq : Module.finrank ℝ (V ⧸ LinearMap.range Q) = Module.finrank ℝ (LinearMap.ker Q)) :
    FiniteDimensional ℝ (F ⧸ LinearMap.range T) ∧
    Module.finrank ℝ (F ⧸ LinearMap.range T) = Module.finrank ℝ (LinearMap.ker T) := by
  obtain ⟨i, j, k, n, hi, hj, hdiag, hk, hn, hm, hw⟩ := data
  obtain ⟨ha, hb, comm⟩ := phase_split_onto A B T Q k n hk hn hm hw
  obtain ⟨S, hs, onto⟩ := mean_block_onto T A B i j L hm hi hj hdiag hL
  have hinj : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact inj x.val ((hs x).symm.trans (congrArg Subtype.val hx)) x.property
  obtain ⟨fs, es⟩ := mean_coker S hinj onto
  exact phase_block T Q A B ha hb comm S hs inj fs es fin eq

#print axioms phase_isom

end Karman.Wake

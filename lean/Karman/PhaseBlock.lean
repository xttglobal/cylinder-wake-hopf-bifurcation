import Karman.PhaseIndexLift

namespace Karman.Wake

/-- If the restriction to the first kernel is injective and has index zero,
its cokernel vanishes, so the quotient block determines the index. -/
theorem phase_block {X Y U V : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (T : X →ₗ[ℝ] Y) (Q : U →ₗ[ℝ] V) (A : X →ₗ[ℝ] U) (B : Y →ₗ[ℝ] V)
    (ha : Function.Surjective A) (hb : Function.Surjective B)
    (comm : ∀ x, B (T x) = Q (A x))
    (S : LinearMap.ker A →ₗ[ℝ] LinearMap.ker B)
    (hs : ∀ x : LinearMap.ker A, (S x).val = T x.val)
    (inj : ∀ x, T x = 0 → A x = 0 → x = 0)
    (fs : FiniteDimensional ℝ (LinearMap.ker B ⧸ LinearMap.range S))
    (es : Module.finrank ℝ (LinearMap.ker B ⧸ LinearMap.range S) = Module.finrank ℝ (LinearMap.ker S))
    (fin : FiniteDimensional ℝ (V ⧸ LinearMap.range Q))
    (eq : Module.finrank ℝ (V ⧸ LinearMap.range Q) = Module.finrank ℝ (LinearMap.ker Q)) :
    FiniteDimensional ℝ (Y ⧸ LinearMap.range T) ∧
    Module.finrank ℝ (Y ⧸ LinearMap.range T) = Module.finrank ℝ (LinearMap.ker T) := by
  have hker : LinearMap.ker S = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact inj x.val ((hs x).symm.trans (congrArg Subtype.val hx)) x.property
  haveI : Subsingleton (LinearMap.ker S) := Submodule.subsingleton_iff_eq_bot.mpr hker
  haveI : Subsingleton (LinearMap.ker B ⧸ LinearMap.range S) :=
    (Module.finrank_eq_zero_iff_of_free ℝ _).mp
      (es.trans (Module.finrank_eq_zero_of_subsingleton ℝ _))
  refine phase_index_lift T Q A B ha hb comm ?_ inj fin eq
  intro y hy
  have hmem : (⟨y, hy⟩ : LinearMap.ker B) ∈ LinearMap.range S := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x.val, x.property, (hs x).symm.trans (congrArg Subtype.val hx)⟩

#print axioms phase_block

end Karman.Wake

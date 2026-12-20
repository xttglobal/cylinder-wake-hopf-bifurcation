import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The least-norm candidate of a correction condition.

`Cand L u z U x`: `x` has the first coordinate of `U` (`⟪u, U - x⟫ = 0`) and `L x ∈ ℂ z`.
`canon L u z U`: the unique candidate orthogonal to every candidate direction (the least-norm
candidate) when one exists, `U` otherwise. `exists_best`: in a complete space a solvable condition
has such a candidate. `StreamPencil.corrected` is defined as `canon`. -/

noncomputable section
namespace Karman.Wake
namespace Sector

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The solvability condition of the correction: `x` has the first coordinate of `U` and `L x ∈ ℂ z`. -/
def Cand (L : E →L[ℂ] E) (u z U x : E) : Prop := inner ℂ u (U - x) = 0 ∧ ∃ c : ℂ, L x = c • z

/-- A candidate direction: `w` has first coordinate `0` and `L w ∈ ℂ z`. -/
def Dir (L : E →L[ℂ] E) (u z w : E) : Prop := inner ℂ u w = 0 ∧ ∃ c : ℂ, L w = c • z

/-- The best candidate: a candidate orthogonal to every candidate direction (the least-norm
candidate). -/
def Best (L : E →L[ℂ] E) (u z U x : E) : Prop :=
  Cand L u z U x ∧ ∀ w, Dir L u z w → inner ℂ w x = 0

/-- The canonical corrected vector: the best candidate when there is one, `U` otherwise. -/
def canon (L : E →L[ℂ] E) (u z U : E) : E := by
  classical
  exact if h : ∃ x, Best L u z U x then h.choose else U

theorem canon_spec {L : E →L[ℂ] E} {u z U : E} (h : ∃ x, Best L u z U x) :
    Best L u z U (canon L u z U) := by
  unfold canon
  rw [dif_pos h]
  exact h.choose_spec

theorem canon_of_not {L : E →L[ℂ] E} {u z U : E} (h : ¬∃ x, Best L u z U x) :
    canon L u z U = U := by
  unfold canon
  rw [dif_neg h]

theorem cand_sub_dir {L : E →L[ℂ] E} {u z U x x' : E} (hx : Cand L u z U x)
    (hx' : Cand L u z U x') : Dir L u z (x - x') := by
  obtain ⟨h1, c, hc⟩ := hx
  obtain ⟨h1', c', hc'⟩ := hx'
  rw [inner_sub_right, sub_eq_zero] at h1 h1'
  refine ⟨by rw [inner_sub_right, ← h1, ← h1', sub_self], c - c', ?_⟩
  rw [map_sub, hc, hc', sub_smul]

theorem best_unique {L : E →L[ℂ] E} {u z U x x' : E} (hx : Best L u z U x)
    (hx' : Best L u z U x') : x = x' := by
  have hw := cand_sub_dir hx.1 hx'.1
  have h0 : inner ℂ (x - x') (x - x') = 0 := by
    rw [inner_sub_right, hx.2 _ hw, hx'.2 _ hw, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem canon_eq_of_best {L : E →L[ℂ] E} {u z U x : E} (hx : Best L u z U x) :
    canon L u z U = x :=
  best_unique (canon_spec ⟨x, hx⟩) hx

/-- In a complete space a solvable condition has a best candidate: subtract from any candidate
its orthogonal projection on the closed subspace of candidate directions. -/
theorem exists_best [CompleteSpace E] {L : E →L[ℂ] E} {u z U : E} (h : ∃ x, Cand L u z U x) :
    ∃ x, Best L u z U x := by
  let K : Submodule ℂ E :=
    LinearMap.ker (innerₛₗ ℂ u) ⊓ (Submodule.span ℂ {z}).comap (L : E →ₗ[ℂ] E)
  have memK : ∀ w, w ∈ K ↔ Dir L u z w := by
    intro w
    simp only [K, Submodule.mem_inf, LinearMap.mem_ker, coe_innerₛₗ_apply, Submodule.mem_comap,
      Submodule.mem_span_singleton, ContinuousLinearMap.coe_coe, Dir]
    exact and_congr Iff.rfl (exists_congr fun c => eq_comm)
  have hK : IsClosed (K : Set E) := by
    have he : (K : Set E) = {w | inner ℂ u w = 0} ∩ L ⁻¹' (Submodule.span ℂ {z} : Set E) := by
      ext w
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, K,
        Submodule.mem_inf, LinearMap.mem_ker, coe_innerₛₗ_apply, Submodule.mem_comap,
        ContinuousLinearMap.coe_coe]
    rw [he]
    exact (isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
      ((Submodule.closed_of_finiteDimensional _).preimage L.continuous)
  haveI : CompleteSpace K := by
    haveI : IsClosed (K : Set E) := hK
    exact IsClosed.completeSpace_coe
  obtain ⟨x, h1, c, hc⟩ := h
  have hP : Dir L u z (K.starProjection x) := (memK _).1 (K.starProjection_apply_mem x)
  obtain ⟨hP1, c', hc'⟩ := hP
  refine ⟨x - K.starProjection x, ⟨?_, c - c', ?_⟩, fun w hw => ?_⟩
  · have e : U - (x - K.starProjection x) = (U - x) + K.starProjection x := by abel
    rw [e, inner_add_right, h1, hP1, add_zero]
  · rw [map_sub, hc, hc', sub_smul]
  · exact Submodule.inner_right_of_mem_orthogonal ((memK w).2 hw)
      (K.sub_starProjection_mem_orthogonal x)

end Sector
end Karman.Wake

#print axioms Karman.Wake.Sector.exists_best
#print axioms Karman.Wake.Sector.canon_eq_of_best

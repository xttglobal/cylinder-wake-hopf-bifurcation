import Karman.MatchedAxis

/-! # The four knot data facts, proved

`notes/lean/knots-literal-plan.md`. `BaseData` defines `bx`, `spans`, `angleKnot` from the literal tables of
`BaseKnotLit` (checked against the pinned files by `#guard` at elaboration); the kernel checks of `BaseKnotLit`
(`decide +kernel`) give the four facts that were BLOCKED data hypotheses.
-/

noncomputable section
namespace Karman.Wake.Base
open KnotLit

lemma chainD_get : ∀ (l : List (ℕ × ℕ)) (m : ℕ), chainD l = true → m + 1 < l.length →
    ltD (l.getD m (0, 0)) (l.getD (m + 1) (0, 0)) = true
  | a :: b :: t, 0, h, _ => by
      simp only [chainD, Bool.and_eq_true] at h
      simpa using h.1
  | a :: b :: t, m + 1, h, hm => by
      simp only [chainD, Bool.and_eq_true] at h
      have := chainD_get (b :: t) m h.2 (by simp only [List.length_cons] at hm ⊢; omega)
      simpa using this
  | [_], m, _, hm => by simp at hm
  | [], m, _, hm => by simp at hm

lemma dval_lt {a b : ℕ × ℕ} (h : ltD a b = true) : dval a < dval b := by
  simp only [ltD, Nat.blt_eq] at h
  unfold dval
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem radialKnotsData : RadialKnotsData := by
  intro m hm
  have h1 : m < 175 := by omega
  have h2 : m + 1 < 175 := by omega
  unfold bx
  rw [if_pos h1, if_pos h2]
  exact dval_lt (chainD_get _ m radial_chain (by rw [radial_length]; exact h2))

theorem wallKnotData : WallKnotData := by
  show bx 0 = 0
  unfold bx
  rw [if_pos (by norm_num), dval, KnotLit.radial_wall]
  simp

theorem axisKnotData : AxisKnotData := by
  show 1 ≤ bx 167
  unfold bx
  rw [if_pos (by norm_num), dval, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast radial_axis

theorem angularKnotsData : ∀ i, 2 ≤ i → i < 186 → AngularKnotsData i := by
  intro i h2 h186
  have hk := meshes_ok (i - 2) (by omega)
  simp only [meshOk, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨hlen, hhead⟩, hlast⟩, hchain⟩ := hk
  have hspans : spans i = (meshes.getD (i - 2) []).length - 1 := by
    unfold spans
    rw [if_pos ⟨h2, h186⟩]
  refine ⟨by omega, ?_, ?_, fun j hj => ?_⟩
  · unfold angleKnot
    rw [if_pos ⟨h2, h186, Nat.zero_le _⟩, dval, hhead]
    simp
  · unfold angleKnot
    rw [if_pos ⟨h2, h186, le_rfl⟩, hspans, dval, hlast]
    push_cast
    field_simp
  · unfold angleKnot
    rw [if_pos ⟨h2, h186, hj.le⟩, if_pos ⟨h2, h186, hj⟩]
    exact dval_lt (chainD_get _ j hchain (by omega))

end Karman.Wake.Base

#print axioms Karman.Wake.Base.radialKnotsData
#print axioms Karman.Wake.Base.angularKnotsData
#print axioms Karman.Wake.Base.wallKnotData
#print axioms Karman.Wake.Base.axisKnotData

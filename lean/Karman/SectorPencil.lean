import Karman.StreamPencil

/-! The stream pencil restricted to the −1 eigenspace of a unitary involution `R`.

* `StreamPencil.restrict`: the pencil on `odd R = {x | R x = -x}` when `R` commutes with `L`, `M`
  and reverses `u`, `z`, `U t`, `Z t`; the adjoint commutes with restriction (`adjoint_res`).
* `scalar_restrict_of_solvable`: if the primal and dual conditions of `corrected` are solvable in `E`,
  the restricted `scalar` equals the full one (the paired value does not depend on the choices).
* `scalar_restrict_of_unsolvable`: the same when neither condition is solvable.
* The mixed case (one condition solvable, the other not) is choice-dependent: `mixed_example` gives a
  pencil on `ℂ` (with `R = -1`, so the sector is everything) where every complex number is a primal
  candidate, the dual condition is unsolvable, and `scalar t = primal t`, an unspecified choice.
* The repair: `canon` picks the unique candidate orthogonal to the candidate directions (the least-norm
  candidate). `canonScalar_restrict`: the restricted `canonScalar` equals the full one at every `t`,
  unconditionally. `canonScalar_eq_scalar`: `canonScalar = scalar` wherever both conditions are
  solvable (and `canonScalar_eq_scalar_of_unsolvable` where neither is). -/

noncomputable section
namespace Karman.Wake
open ContinuousLinearMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Sector

theorem corrected_spec [CompleteSpace E] {L : E →L[ℂ] E} {u z U : E} (h : ∃ x, Cand L u z U x) :
    Cand L u z U (corrected L u z U) :=
  (canon_spec (exists_best h)).1

theorem corrected_of_not {L : E →L[ℂ] E} {u z U : E} (h : ¬∃ x, Cand L u z U x) :
    corrected L u z U = U :=
  canon_of_not fun ⟨x, hx⟩ => h ⟨x, hx.1⟩

/-- The paired value does not depend on the primal or the dual candidate. -/
theorem pair_indep [CompleteSpace E] {T T' : E →L[ℂ] E} (hT : T' = adjoint T) {u z U Z x x' y y' : E}
    (hx : Cand T u z U x) (hx' : Cand T u z U x')
    (hy : Cand T' z u Z y) (hy' : Cand T' z u Z y') :
    inner ℂ y (T x) = inner ℂ y' (T x') := by
  subst hT
  obtain ⟨hxu, -⟩ := hx
  obtain ⟨hxu', c, hc⟩ := hx'
  obtain ⟨hyz, d, hd⟩ := hy
  obtain ⟨hyz', -⟩ := hy'
  have h1 : inner ℂ y (T x) = inner ℂ y (T x') := by
    rw [← adjoint_inner_left, ← adjoint_inner_left, hd, inner_smul_left, inner_smul_left]
    rw [inner_sub_right, sub_eq_zero] at hxu hxu'
    rw [← hxu, ← hxu']
  have h2 : inner ℂ z y = inner ℂ z y' := by
    rw [inner_sub_right, sub_eq_zero] at hyz hyz'
    rw [← hyz, ← hyz']
  have h3 : inner ℂ y z = inner ℂ y' z := by
    rw [← inner_conj_symm, h2, inner_conj_symm]
  rw [h1, hc, inner_smul_right, inner_smul_right, h3]

/-! ### The sector -/

variable (R : E ≃ₗᵢ[ℂ] E)

/-- The −1 eigenspace of `R`. -/
def odd : Submodule ℂ E where
  carrier := {x | R x = -x}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    rw [map_smul, hx, smul_neg]

theorem mem_odd {x : E} : x ∈ odd R ↔ R x = -x := Iff.rfl

theorem isClosed_odd : IsClosed (odd R : Set E) := isClosed_eq R.continuous continuous_neg

instance [CompleteSpace E] : CompleteSpace (odd R) := by
  haveI : IsClosed (odd R : Set E) := isClosed_odd R
  exact IsClosed.completeSpace_coe

variable {R}

theorem inner_R_left (hR : ∀ x, R (R x) = x) (x y : E) : inner ℂ (R x) y = inner ℂ x (R y) := by
  conv_lhs => rw [← hR y]
  rw [LinearIsometryEquiv.inner_map_map]

/-- The odd part `(x − R x)/2`. -/
def po (R : E ≃ₗᵢ[ℂ] E) (x : E) : E := (2⁻¹ : ℂ) • (x - R x)

theorem po_mem (hR : ∀ x, R (R x) = x) (x : E) : po R x ∈ odd R := by
  rw [mem_odd, po, map_smul, map_sub, hR, ← smul_neg, neg_sub]

theorem po_of_odd {x : E} (hx : R x = -x) : po R x = x := by
  rw [po, hx, sub_neg_eq_add, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem inner_po (hR : ∀ x, R (R x) = x) {u : E} (hu : R u = -u) (x : E) :
    inner ℂ u (po R x) = inner ℂ u x := by
  have h : inner ℂ u (R x) = -inner ℂ u x := by
    rw [← inner_R_left hR, hu, inner_neg_left]
  rw [po, inner_smul_right, inner_sub_right, h, sub_neg_eq_add, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul]

theorem T_po {T : E →L[ℂ] E} (hT : ∀ x, R (T x) = T (R x)) {z : E}
    (hz : R z = -z) {x : E} {c : ℂ} (hc : T x = c • z) : T (po R x) = c • z := by
  have h : T (R x) = -(c • z) := by rw [← hT, hc, map_smul, hz, smul_neg]
  rw [po, map_smul, map_sub, hc, h, sub_neg_eq_add, ← two_smul ℂ (c • z), smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem cand_po (hR : ∀ x, R (R x) = x) {T : E →L[ℂ] E} (hT : ∀ x, R (T x) = T (R x)) {u z U : E}
    (hu : R u = -u) (hz : R z = -z) {x : E} (hx : Cand T u z U x) : Cand T u z U (po R x) := by
  obtain ⟨h1, c, hc⟩ := hx
  refine ⟨?_, c, T_po hT hz hc⟩
  rw [inner_sub_right, inner_po hR hu, ← inner_sub_right, h1]

/-- The restriction of an operator commuting with `R` to the sector. -/
def res (T : E →L[ℂ] E) (hT : ∀ x, R (T x) = T (R x)) : odd R →L[ℂ] odd R :=
  (T.comp (odd R).subtypeL).codRestrict (odd R) (fun x => by
    show R (T x) = -T x
    rw [hT, (mem_odd R).1 x.2, map_neg])

@[simp] theorem coe_res (T : E →L[ℂ] E) (hT : ∀ x, R (T x) = T (R x)) (x : odd R) :
    ((res T hT x : odd R) : E) = T x := rfl

theorem R_adjoint [CompleteSpace E] (hR : ∀ x, R (R x) = x) {T : E →L[ℂ] E}
    (hT : ∀ x, R (T x) = T (R x)) (x : E) : R (adjoint T x) = adjoint T (R x) := by
  refine ext_inner_right ℂ fun v => ?_
  rw [inner_R_left hR, adjoint_inner_left, adjoint_inner_left, ← hT, inner_R_left hR]

/-- The adjoint commutes with restriction to the sector. -/
theorem adjoint_res [CompleteSpace E] (hR : ∀ x, R (R x) = x) (T : E →L[ℂ] E)
    (hT : ∀ x, R (T x) = T (R x)) : adjoint (res T hT) = res (adjoint T) (R_adjoint hR hT) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_res, coe_res, adjoint_inner_left]

/-- Candidates in the sector are exactly the candidates in `E` that lie in the sector. -/
theorem cand_coe {TS : odd R →L[ℂ] odd R} {T : E →L[ℂ] E} (hT : ∀ x, (TS x : E) = T x)
    {u z U x : odd R} : Cand TS u z U x ↔ Cand T u z U x := by
  unfold Cand
  rw [Submodule.coe_inner, Submodule.coe_sub]
  refine and_congr Iff.rfl (exists_congr fun c => ?_)
  rw [Subtype.ext_iff, Submodule.coe_smul, hT]

theorem exists_cand_iff (hR : ∀ x, R (R x) = x) {TS : odd R →L[ℂ] odd R} {T : E →L[ℂ] E}
    (hTS : ∀ x, (TS x : E) = T x) (hT : ∀ x, R (T x) = T (R x)) {u z U : odd R} :
    (∃ x, Cand TS u z U x) ↔ ∃ x, Cand T u z U x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (cand_coe hTS).1 hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨po R x, po_mem hR x⟩, (cand_coe hTS).2 ?_⟩
    exact cand_po hR hT u.2 z.2 hx

/-! ### A canonical choice -/

theorem dir_coe {TS : odd R →L[ℂ] odd R} {T : E →L[ℂ] E} (hT : ∀ x, (TS x : E) = T x)
    {u z w : odd R} : Dir TS u z w ↔ Dir T u z w := by
  unfold Dir
  rw [Submodule.coe_inner]
  refine and_congr Iff.rfl (exists_congr fun c => ?_)
  rw [Subtype.ext_iff, Submodule.coe_smul, hT]

theorem inner_negR (hR : ∀ x, R (R x) = x) {u : E} (hu : R u = -u) (x : E) :
    inner ℂ u (-R x) = inner ℂ u x := by
  rw [inner_neg_right, ← inner_R_left hR, hu, inner_neg_left, neg_neg]

theorem T_negR {T : E →L[ℂ] E} (hT : ∀ x, R (T x) = T (R x)) {z : E} (hz : R z = -z) {x : E}
    {c : ℂ} (hc : T x = c • z) : T (-R x) = c • z := by
  rw [map_neg, ← hT, hc, map_smul, hz, smul_neg, neg_neg]

/-- `-R` maps best candidates to best candidates. -/
theorem best_negR (hR : ∀ x, R (R x) = x) {T : E →L[ℂ] E} (hT : ∀ x, R (T x) = T (R x))
    {u z U : E} (hu : R u = -u) (hz : R z = -z) {x : E} (hx : Best T u z U x) :
    Best T u z U (-R x) := by
  obtain ⟨⟨h1, c, hc⟩, h2⟩ := hx
  refine ⟨⟨?_, c, T_negR hT hz hc⟩, fun w hw => ?_⟩
  · rw [inner_sub_right, inner_negR hR hu, ← inner_sub_right, h1]
  · obtain ⟨hw1, d, hd⟩ := hw
    have h := h2 (-R w) ⟨by rw [inner_negR hR hu, hw1], d, T_negR hT hz hd⟩
    rw [inner_neg_left, inner_R_left hR] at h
    rw [inner_neg_right]
    exact h

theorem R_sub_po (hR : ∀ x, R (R x) = x) (w : E) : R (w - po R w) = w - po R w := by
  rw [map_sub, (mem_odd R).1 (po_mem hR w), sub_neg_eq_add]
  simp only [po]
  module

theorem inner_even_odd {e x : E} (he : R e = e) (hx : R x = -x) :
    inner ℂ e x = 0 := by
  have h : inner ℂ e x = -inner ℂ e x := by
    conv_lhs => rw [← LinearIsometryEquiv.inner_map_map R, he, hx, inner_neg_right]
  linear_combination h / 2

/-- A best candidate in the sector is a best candidate in `E`. -/
theorem best_coe (hR : ∀ x, R (R x) = x) {TS : odd R →L[ℂ] odd R} {T : E →L[ℂ] E}
    (hTS : ∀ x, (TS x : E) = T x) (hT : ∀ x, R (T x) = T (R x)) {u z U x : odd R}
    (hx : Best TS u z U x) : Best T u z U x := by
  refine ⟨(cand_coe hTS).1 hx.1, fun w hw => ?_⟩
  obtain ⟨hw1, c, hc⟩ := hw
  have ho : Dir TS u z ⟨po R w, po_mem hR w⟩ :=
    (dir_coe hTS).2 ⟨by rw [inner_po hR u.2, hw1], c, T_po hT z.2 hc⟩
  have h1 : inner ℂ (po R w) (x : E) = 0 := by
    have := hx.2 _ ho
    rwa [Submodule.coe_inner] at this
  have h2 : inner ℂ (w - po R w) (x : E) = 0 := inner_even_odd (R_sub_po hR w) x.2
  have e : w = po R w + (w - po R w) := by abel
  rw [e, inner_add_left, h1, h2, add_zero]

/-- The canonical choice commutes with restriction to the sector. -/
theorem canon_res (hR : ∀ x, R (R x) = x) {TS : odd R →L[ℂ] odd R} {T : E →L[ℂ] E}
    (hTS : ∀ x, (TS x : E) = T x) (hT : ∀ x, R (T x) = T (R x)) {u z U : odd R} :
    ((canon TS u z U : odd R) : E) = canon T u z U := by
  by_cases hE : ∃ x, Best T u z U x
  · obtain ⟨x₀, hx₀⟩ := hE
    have hmem : x₀ ∈ odd R :=
      neg_eq_iff_eq_neg.mp (best_unique (best_negR hR hT u.2 z.2 hx₀) hx₀)
    have hS : Best TS u z U ⟨x₀, hmem⟩ := by
      refine ⟨(cand_coe hTS).2 hx₀.1, fun w hw => ?_⟩
      rw [Submodule.coe_inner]
      exact hx₀.2 _ ((dir_coe hTS).1 hw)
    rw [canon_eq_of_best hS, canon_eq_of_best hx₀]
  · have hS : ¬∃ x, Best TS u z U x := fun ⟨x, hx⟩ => hE ⟨x, best_coe hR hTS hT hx⟩
    rw [canon_of_not hS, canon_of_not hE]

end Sector

/-! ### The restricted pencil -/

namespace StreamPencil
open Sector

variable {R : E ≃ₗᵢ[ℂ] E}

/-- The parity hypotheses: `R` is an involution commuting with `L` and `M` and reversing the
data vectors. -/
structure OddData (R : E ≃ₗᵢ[ℂ] E) (A : StreamPencil E) : Prop where
  invol : ∀ x, R (R x) = x
  L : ∀ x, R (A.L x) = A.L (R x)
  M : ∀ x, R (A.M x) = A.M (R x)
  u : R A.u = -A.u
  z : R A.z = -A.z
  U : ∀ t, R (A.U t) = -A.U t
  Z : ∀ t, R (A.Z t) = -A.Z t

variable {A : StreamPencil E}

/-- The pencil on the sector. -/
def restrict (A : StreamPencil E) (h : OddData R A) : StreamPencil (odd R) where
  L := res A.L h.L
  M := res A.M h.M
  u := ⟨A.u, h.u⟩
  z := ⟨A.z, h.z⟩
  U t := ⟨A.U t, h.U t⟩
  Z t := ⟨A.Z t, h.Z t⟩

/-- The adjoint of the restricted `L` (and `M`) is the restriction of the adjoint. -/
theorem adjoint_restrict [CompleteSpace E] (h : OddData R A) :
    adjoint (A.restrict h).L = res (adjoint A.L) (R_adjoint h.invol h.L) ∧
      adjoint (A.restrict h).M = res (adjoint A.M) (R_adjoint h.invol h.M) :=
  ⟨adjoint_res h.invol A.L h.L, adjoint_res h.invol A.M h.M⟩

theorem op_comm (h : OddData R A) (t : ℂ) (x : E) : R (A.op t x) = A.op t (R x) := by
  simp only [op, add_apply, smul_apply, map_add, map_smul, h.L, h.M]

theorem coe_op_restrict (h : OddData R A) (t : ℂ) (x : odd R) :
    (((A.restrict h).op t x : odd R) : E) = A.op t x := by
  simp only [op, restrict, add_apply, smul_apply, Submodule.coe_add, Submodule.coe_smul, coe_res]

/-- The operator of the dual trial. -/
def dualOp [CompleteSpace E] (A : StreamPencil E) (s : ℂ) : E →L[ℂ] E :=
  adjoint A.L + s • adjoint A.M

theorem dualOp_star [CompleteSpace E] (t : ℂ) : A.dualOp (star t) = adjoint (A.op t) := by
  simp only [dualOp, op, map_add, LinearIsometryEquiv.map_smulₛₗ, starRingEnd_apply]

theorem coe_dualOp_restrict [CompleteSpace E] (h : OddData R A) (s : ℂ) (y : odd R) :
    (((A.restrict h).dualOp s y : odd R) : E) = A.dualOp s y := by
  simp only [dualOp, restrict, adjoint_res h.invol, add_apply, smul_apply, Submodule.coe_add,
    Submodule.coe_smul, coe_res]

theorem dualOp_comm [CompleteSpace E] (h : OddData R A) (s : ℂ) (x : E) :
    R (A.dualOp s x) = A.dualOp s (R x) := by
  simp only [dualOp, add_apply, smul_apply, map_add, map_smul, R_adjoint h.invol h.L,
    R_adjoint h.invol h.M]

theorem scalar_eq [CompleteSpace E] (t : ℂ) :
    A.scalar t = inner ℂ (corrected (A.dualOp (star t)) A.z A.u (A.Z (star t)))
      (A.op t (corrected (A.op t) A.u A.z (A.U t))) := rfl

/-- The restricted scalar equals the full one wherever the primal and the dual condition of
`corrected` are both solvable in `E`. -/
theorem scalar_restrict_of_solvable [CompleteSpace E] (h : OddData R A) (t : ℂ)
    (hp : ∃ x, inner ℂ A.u (A.U t - x) = 0 ∧ ∃ c : ℂ, A.op t x = c • A.z)
    (hd : ∃ y, inner ℂ A.z (A.Z (star t) - y) = 0 ∧
      ∃ c : ℂ, (adjoint A.L + star t • adjoint A.M) y = c • A.u) :
    (A.restrict h).scalar t = A.scalar t := by
  have hp' : ∃ x, Cand (A.op t) A.u A.z (A.U t) x := hp
  have hd' : ∃ y, Cand (A.dualOp (star t)) A.z A.u (A.Z (star t)) y := hd
  have hpS : ∃ x, Cand ((A.restrict h).op t) (A.restrict h).u (A.restrict h).z
      ((A.restrict h).U t) x :=
    (exists_cand_iff h.invol (coe_op_restrict h t) (op_comm h t)).2 hp'
  have hdS : ∃ y, Cand ((A.restrict h).dualOp (star t)) (A.restrict h).z (A.restrict h).u
      ((A.restrict h).Z (star t)) y :=
    (exists_cand_iff h.invol (coe_dualOp_restrict h _) (dualOp_comm h _)).2 hd'
  have cpS := (cand_coe (coe_op_restrict h t)).1 (corrected_spec hpS)
  have cdS := (cand_coe (coe_dualOp_restrict h _)).1 (corrected_spec hdS)
  have cp := corrected_spec hp'
  have cd := corrected_spec hd'
  rw [scalar_eq, scalar_eq, Submodule.coe_inner, coe_op_restrict]
  exact pair_indep (dualOp_star t) cpS cp cdS cd

/-- The restricted scalar equals the full one wherever neither condition is solvable. -/
theorem scalar_restrict_of_unsolvable [CompleteSpace E] (h : OddData R A) (t : ℂ)
    (hp : ¬∃ x, inner ℂ A.u (A.U t - x) = 0 ∧ ∃ c : ℂ, A.op t x = c • A.z)
    (hd : ¬∃ y, inner ℂ A.z (A.Z (star t) - y) = 0 ∧
      ∃ c : ℂ, (adjoint A.L + star t • adjoint A.M) y = c • A.u) :
    (A.restrict h).scalar t = A.scalar t := by
  have hp' : ¬∃ x, Cand (A.op t) A.u A.z (A.U t) x := hp
  have hd' : ¬∃ y, Cand (A.dualOp (star t)) A.z A.u (A.Z (star t)) y := hd
  have hpS : ¬∃ x, Cand ((A.restrict h).op t) (A.restrict h).u (A.restrict h).z
      ((A.restrict h).U t) x :=
    fun e => hp' ((exists_cand_iff h.invol (coe_op_restrict h t) (op_comm h t)).1 e)
  have hdS : ¬∃ y, Cand ((A.restrict h).dualOp (star t)) (A.restrict h).z (A.restrict h).u
      ((A.restrict h).Z (star t)) y :=
    fun e => hd' ((exists_cand_iff h.invol (coe_dualOp_restrict h _) (dualOp_comm h _)).1 e)
  rw [scalar_eq, scalar_eq, corrected_of_not hpS, corrected_of_not hdS, corrected_of_not hp',
    corrected_of_not hd', Submodule.coe_inner, coe_op_restrict]
  rfl

/-- The scalar with the canonical corrected vectors. -/
def canonScalar [CompleteSpace E] (A : StreamPencil E) (t : ℂ) : ℂ :=
  inner ℂ (canon (A.dualOp (star t)) A.z A.u (A.Z (star t)))
    (A.op t (canon (A.op t) A.u A.z (A.U t)))

/-- The canonical scalar of the restricted pencil equals the full one, at every `t`. -/
theorem canonScalar_restrict [CompleteSpace E] (h : OddData R A) (t : ℂ) :
    (A.restrict h).canonScalar t = A.canonScalar t := by
  unfold canonScalar
  rw [Submodule.coe_inner, coe_op_restrict, canon_res h.invol (coe_op_restrict h t) (op_comm h t),
    canon_res h.invol (coe_dualOp_restrict h _) (dualOp_comm h _)]
  rfl

/-- `corrected` is the least-norm candidate, so `canonScalar` is `scalar`. -/
theorem canonScalar_eq [CompleteSpace E] (A : StreamPencil E) : A.canonScalar = A.scalar := rfl

/-- The primal corrected trial of the restricted pencil is the full one. -/
theorem primal_restrict (h : OddData R A) (t : ℂ) :
    (((A.restrict h).primal t : odd R) : E) = A.primal t := by
  show ((canon ((A.restrict h).op t) _ _ _ : odd R) : E) = canon (A.op t) _ _ _
  rw [canon_res h.invol (coe_op_restrict h t) (op_comm h t)]
  rfl

/-- The dual corrected trial of the restricted pencil is the full one. -/
theorem dual_restrict [CompleteSpace E] (h : OddData R A) (s : ℂ) :
    (((A.restrict h).dual s : odd R) : E) = A.dual s := by
  show ((canon ((A.restrict h).dualOp s) _ _ _ : odd R) : E) = canon (A.dualOp s) _ _ _
  rw [canon_res h.invol (coe_dualOp_restrict h s) (dualOp_comm h s)]
  rfl

/-- The restricted scalar equals the full one, at every `t`, with no hypotheses. -/
theorem scalar_restrict [CompleteSpace E] (h : OddData R A) (t : ℂ) :
    (A.restrict h).scalar t = A.scalar t :=
  canonScalar_restrict h t

/-- The canonical scalar equals `scalar` wherever both conditions are solvable. -/
theorem canonScalar_eq_scalar [CompleteSpace E] (t : ℂ)
    (hp : ∃ x, inner ℂ A.u (A.U t - x) = 0 ∧ ∃ c : ℂ, A.op t x = c • A.z)
    (hd : ∃ y, inner ℂ A.z (A.Z (star t) - y) = 0 ∧
      ∃ c : ℂ, (adjoint A.L + star t • adjoint A.M) y = c • A.u) :
    A.canonScalar t = A.scalar t := by
  have hp' : ∃ x, Cand (A.op t) A.u A.z (A.U t) x := hp
  have hd' : ∃ y, Cand (A.dualOp (star t)) A.z A.u (A.Z (star t)) y := hd
  unfold canonScalar
  rw [scalar_eq]
  exact pair_indep (dualOp_star t) (canon_spec (exists_best hp')).1 (corrected_spec hp')
    (canon_spec (exists_best hd')).1 (corrected_spec hd')

/-- The canonical scalar equals `scalar` wherever neither condition is solvable. -/
theorem canonScalar_eq_scalar_of_unsolvable [CompleteSpace E] (t : ℂ)
    (hp : ¬∃ x, inner ℂ A.u (A.U t - x) = 0 ∧ ∃ c : ℂ, A.op t x = c • A.z)
    (hd : ¬∃ y, inner ℂ A.z (A.Z (star t) - y) = 0 ∧
      ∃ c : ℂ, (adjoint A.L + star t • adjoint A.M) y = c • A.u) :
    A.canonScalar t = A.scalar t := by
  have hp' : ¬∃ x, Cand (A.op t) A.u A.z (A.U t) x := hp
  have hd' : ¬∃ y, Cand (A.dualOp (star t)) A.z A.u (A.Z (star t)) y := hd
  unfold canonScalar
  rw [scalar_eq, corrected_of_not hp', corrected_of_not hd',
    canon_of_not (fun ⟨x, hx⟩ => hp' ⟨x, hx.1⟩), canon_of_not (fun ⟨x, hx⟩ => hd' ⟨x, hx.1⟩)]

end StreamPencil

/-! ### The mixed case depends on the choice -/

namespace MixedExample
open Sector StreamPencil

/-- The pencil on `ℂ` with `L = 1`, `M = 0`, `u = 0`, `z = 1`, `U = 0`, `Z = 1`. -/
def P : StreamPencil ℂ where
  L := ContinuousLinearMap.id ℂ ℂ
  M := 0
  u := 0
  z := 1
  U := fun _ => 0
  Z := fun _ => 1

/-- `R = -1` satisfies the parity hypotheses; its sector is all of `ℂ`. -/
theorem oddData : OddData (LinearIsometryEquiv.neg ℂ) P where
  invol x := by simp
  L x := by simp [P]
  M x := by simp [P]
  u := by simp [P]
  z := by simp [P]
  U t := by simp [P]
  Z t := by simp [P]

/-- Every complex number is a primal candidate. -/
theorem every_primal (t v : ℂ) : Cand (P.op t) P.u P.z (P.U t) v :=
  ⟨by simp [P], v, by simp [P, op]⟩

/-- The dual condition is unsolvable. -/
theorem no_dual (t : ℂ) : ¬∃ y, Cand (P.dualOp (star t)) P.z P.u (P.Z (star t)) y := by
  rintro ⟨y, h1, c, h2⟩
  have hy : y = 0 := by simpa [P, dualOp, adjoint_id] using h2
  subst hy
  simp [P] at h1

/-- The scalar is the chosen primal candidate itself, which `Classical.choice` leaves unspecified. -/
theorem scalar_eq_primal (t : ℂ) : P.scalar t = P.primal t := by
  rw [scalar_eq, corrected_of_not (no_dual t)]
  show inner ℂ (P.Z (star t)) (P.op t (P.primal t)) = P.primal t
  generalize P.primal t = v
  simp [P, op, RCLike.inner_apply]

end MixedExample
end Karman.Wake

#print axioms Karman.Wake.StreamPencil.scalar_restrict_of_solvable
#print axioms Karman.Wake.StreamPencil.scalar_restrict_of_unsolvable
#print axioms Karman.Wake.StreamPencil.adjoint_restrict
#print axioms Karman.Wake.StreamPencil.canonScalar_restrict
#print axioms Karman.Wake.StreamPencil.scalar_restrict
#print axioms Karman.Wake.StreamPencil.primal_restrict
#print axioms Karman.Wake.StreamPencil.dual_restrict
#print axioms Karman.Wake.StreamPencil.canonScalar_eq_scalar
#print axioms Karman.Wake.StreamPencil.canonScalar_eq_scalar_of_unsolvable
#print axioms Karman.Wake.MixedExample.scalar_eq_primal
#print axioms Karman.Wake.MixedExample.every_primal
#print axioms Karman.Wake.MixedExample.no_dual

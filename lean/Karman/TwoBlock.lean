import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

namespace Karman.Wake

/-- The two row bounds give a common contraction factor of 0.997 for the
weighted maximum metric on a complete invariant set. -/
theorem two_block_fixed {A : Type*} [MetricSpace A] {s : Set A}
    (hs : IsComplete s) (hne : s.Nonempty) (F : A → A) (hF : Set.MapsTo F s s)
    (X M : A → A → ℝ)
    (hd : ∀ x y, dist x y = max (50 * X x y) (M x y))
    (hX : ∀ x ∈ s, ∀ y ∈ s, X (F x) (F y) ≤ 0.006892 * X x y + 0.019321 * M x y)
    (hM : ∀ x ∈ s, ∀ y ∈ s, M (F x) (F y) ≤ 0.457515 * X x y + 0.987395 * M x y) :
    ∃! x, x ∈ s ∧ F x = x := by
  let G := hF.restrict F s s
  have hc : ContractingWith ⟨0.997, by norm_num⟩ G := by
    refine ⟨show (0.997 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x) (F y) ≤ 0.997 * dist (x : A) (y : A)
    have h := max_le_iff.mp (hd x y).ge
    have hn : 0 ≤ dist (x : A) (y : A) := dist_nonneg
    rw [hd (F x) (F y)]
    apply max_le
    · linarith only [h.1, h.2, hn, hX x x.property y y.property]
    · linarith only [h.1, h.2, hn, hM x x.property y y.property]
  letI := hs.completeSpace_coe
  letI := hne.to_subtype
  let x := ContractingWith.fixedPoint G hc
  refine ⟨x, ⟨x.property, congrArg Subtype.val hc.fixedPoint_isFixedPt⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  have hgy : G ⟨y, hy⟩ = ⟨y, hy⟩ := Subtype.ext hfy
  exact congrArg Subtype.val (hc.fixedPoint_unique hgy)

/-- The same estimates on the entire complete metric space. -/
theorem two_block_affine {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
    (F : A → A) (X M : A → A → ℝ)
    (hd : ∀ x y, dist x y = max (50 * X x y) (M x y))
    (hX : ∀ x y, X (F x) (F y) ≤ 0.006892 * X x y + 0.019321 * M x y)
    (hM : ∀ x y, M (F x) (F y) ≤ 0.457515 * X x y + 0.987395 * M x y) :
    ∃! x, F x = x := by
  simpa only [Set.mem_univ, true_and] using
    two_block_fixed complete_univ Set.univ_nonempty F (Set.mapsTo_univ F Set.univ)
      X M hd (fun x _ y _ => hX x y) (fun x _ y _ => hM x y)

#print axioms two_block_fixed
#print axioms two_block_affine

end Karman.Wake

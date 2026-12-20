import Karman.CompactGlobal
import Karman.CompactFlat
import Karman.CompactStencil

/-! # Compression error in the stream energy norm

The coordinate polynomials here include the square root of the cell width,
the slope scaling and the inverse powers of the width for differentiation.
They vanish away from incident cells. The radial exponential belongs to
the two second derivatives. The gradient terms carry the mass shift.
-/

namespace Karman.Wake
open MeasureTheory

/-- The block row comparison in the energy norm. The remaining geometric
input consists of the coefficient support, the squared norms of tensor
shape terms, and assembly of the four derivative rows. -/
theorem compact_energy {Piece ι : Type} [NormedAddCommGroup Piece] [Fintype ι] [DecidableEq ι]
    (D k : ℝ) (d W : ι → ℝ) (hk : k ≤ 0.035)
    (data : ∃ (idx : Fin 536 × Fin 49 → Fin 8 × Fin 8 → ι)
        (p q x y : Fin 536 × Fin 49 → ι → Piece)
        (z h : Fin 536 → ℝ) (P : ℕ → ι → Fin 536 → Polynomial ℝ)
        (Q : ℕ → ι → Fin 49 → Polynomial ℝ),
        let s := fun c => compactStencil (idx c)
        D ^ 2 = (∑ c, (‖(∑ i ∈ s c, p c i) + (∑ i ∈ s c, q c i)‖ ^ 2 +
          k * (‖∑ i ∈ s c, x c i‖ ^ 2 + ‖∑ i ∈ s c, y c i‖ ^ 2))) ∧
        (∀ c i, p c i ≠ 0 → ∃ j, idx c j = i) ∧
        (∀ c i, q c i ≠ 0 → ∃ j, idx c j = i) ∧
        (∀ c i, x c i ≠ 0 → ∃ j, idx c j = i) ∧
        (∀ c i, y c i ≠ 0 → ∃ j, idx c j = i) ∧
        (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ h i) ∧
        (∀ l i a, (P l i a).degree < 18) ∧ (∀ l i b, (Q l i b).degree < 18) ∧
        (∀ i a b, ‖p (a,b) i‖ ^ 2 = ∫ t in Set.Icc (0:ℝ) 1, ∫ u in Set.Icc (0:ℝ) 1,
          d i ^ 2 * (Real.exp (-2*(z a + h a * t)) * (P 2 i a).eval t ^ 2) * (Q 0 i b).eval u ^ 2) ∧
        (∀ i a b, ‖q (a,b) i‖ ^ 2 = ∫ t in Set.Icc (0:ℝ) 1, ∫ u in Set.Icc (0:ℝ) 1,
          d i ^ 2 * (Real.exp (-2*(z a + h a * t)) * (P 0 i a).eval t ^ 2) * (Q 2 i b).eval u ^ 2) ∧
        (∀ i a b, ‖x (a,b) i‖ ^ 2 = ∫ t in Set.Icc (0:ℝ) 1, ∫ u in Set.Icc (0:ℝ) 1,
          d i ^ 2 * (P 1 i a).eval t ^ 2 * (Q 0 i b).eval u ^ 2) ∧
        (∀ i a b, ‖y (a,b) i‖ ^ 2 = ∫ t in Set.Icc (0:ℝ) 1, ∫ u in Set.Icc (0:ℝ) 1,
          d i ^ 2 * (P 0 i a).eval t ^ 2 * (Q 1 i b).eval u ^ 2) ∧
        (∀ i, W i = 64 * (2 * ((∑ a, 1/(1+z a/32)^64 * compactMoment (P 2 i a)) * (∑ b, compactMoment (Q 0 i b)) +
            (∑ a, 1/(1+z a/32)^64 * compactMoment (P 0 i a)) * (∑ b, compactMoment (Q 2 i b))) +
            0.035 * ((∑ a, compactMoment (P 1 i a)) * (∑ b, compactMoment (Q 0 i b)) +
            (∑ a, compactMoment (P 0 i a)) * (∑ b, compactMoment (Q 1 i b)))))) :
    D ^ 2 ≤ ∑ i, d i ^ 2 * W i := by
  obtain ⟨idx,p,q,x,y,z,h,P,Q,hD,hp,hq,hx,hy,hz,hh,hP,hQ,ep,eq,ex,ey,hw⟩ := data
  let s := fun c => compactStencil (idx c)
  rw [hD]
  simp only [hw]
  refine compact_global s p q x y k hk (fun c => compact_stencil (idx c)) ?_
    (fun i => (∑ a, 1/(1+z a/32)^64 * compactMoment (P 2 i a)) * (∑ b, compactMoment (Q 0 i b)))
    (fun i => (∑ a, 1/(1+z a/32)^64 * compactMoment (P 0 i a)) * (∑ b, compactMoment (Q 2 i b)))
    (fun i => (∑ a, compactMoment (P 1 i a)) * (∑ b, compactMoment (Q 0 i b)))
    (fun i => (∑ a, compactMoment (P 0 i a)) * (∑ b, compactMoment (Q 1 i b)))
    d ?_ ?_ ?_ ?_
  · intro c i hi
    exact ⟨compact_outside (idx c) (p c) (hp c) i hi,compact_outside (idx c) (q c) (hq c) i hi,
      compact_outside (idx c) (x c) (hx c) i hi,compact_outside (idx c) (y c) (hy c) i hi⟩
  · exact fun i => compact_radial (P 2 i) (Q 0 i) (hP 2 i) (hQ 0 i) z h hz hh (d i)
      (fun c => ‖p c i‖ ^ 2) (ep i)
  · exact fun i => compact_radial (P 0 i) (Q 2 i) (hP 0 i) (hQ 2 i) z h hz hh (d i)
      (fun c => ‖q c i‖ ^ 2) (eq i)
  · exact fun i => compact_flat (P 1 i) (Q 0 i) (hP 1 i) (hQ 0 i) (d i)
      (fun c => ‖x c i‖ ^ 2) (ex i)
  · exact fun i => compact_flat (P 0 i) (Q 1 i) (hP 0 i) (hQ 1 i) (d i)
      (fun c => ‖y c i‖ ^ 2) (ey i)

#print axioms compact_energy
end Karman.Wake

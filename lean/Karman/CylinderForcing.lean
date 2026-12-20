import Karman.ForceIntegrals
import Karman.SignedTests
import Karman.ForceCells
import Karman.ForceParts
import Karman.ForceTail
import Karman.PlaneTrace
import Karman.PlaneOut
import Karman.BinderType

namespace Karman.Wake

open Incident MeasureTheory

/-- Estimate one phase of the direct stress and both exterior pairings.
The two incident norms are the same U and V as in cylinder_incident.
The nine rings and exterior row are those in incscalar.price. -/
theorem cylinder_forcing (p : PhasePrices) (f i a g : ℝ) (δ : Point → ℝ)
    (moments : Integrable (fun t => δ t ^ 2) dx ∧ Integrable (fun t => δ t ^ 4) dx ∧
      (∫ t, δ t ^ 2 ∂dx) ≤ incD^2 ∧ (∫ t, δ t ^ 4 ∂dx) ≤ incD4^4)
    (ha : 0 ≤ a) (ha' : a ≤ 2.5e-7) (hg : g ≤ 3.2e-7)
    (data : 0 ≤ p.tailMass ∧ 0 ≤ p.tailSup ∧
      (∃ (s : Fin 9 → Set Point) (u v w : ℝ),
        (∀ j, MeasurableSet (s j)) ∧ Pairwise (Function.onFun Disjoint s) ∧ f = (23.49/2)*(u+v+w) ∧
        (binder_type% data in (force_integrals s u incD p.product δ)) ∧
        (binder_type% data in (force_integrals s v (incD4*incD4/2) p.strain (fun t => δ t^2/2))) ∧
        (binder_type% data in (force_tail w p.tailMass incD))) ∧
      ∃ t x y u v c : ℝ, i=x+y+u+v+c ∧ t^2 ≤ 2*a*g ∧
        |x| ≤ 2*p.tailSup*5.8e-6*a ∧ |y| ≤ 2*p.tailSup*0.00003157*t ∧
        |u| ≤ 23.49*0.053*0.01*a ∧ |v| ≤ 23.49*0.053*2*0.00001*101*t ∧ |c| ≤ 1e-15) :
    |f| ≤ p.fixed ∧ |i| ≤ p.incident+1e-15 := by
  obtain ⟨hm,hs,⟨S,u,v,w,hS,hdis,he,H₁,H₂,h₃⟩,t,x,y,r,s,c,hi,ht,rest⟩ := data
  obtain ⟨ha₂,ha₄,hd₂,hd₄⟩ := moments
  have hc₂ := (cell_union dx S hS hdis _ ha₂ (fun t => sq_nonneg _)).trans hd₂
  have hc₄ := (cell_union dx S hS hdis _ ha₄ (fun t => by exact Even.pow_nonneg (by decide : Even 4) _)).trans hd₄
  have h₁ := force_integrals S u incD p.product δ hc₂ H₁
  have h₂ := force_integrals S v _ p.strain (fun t => δ t^2/2)
    (cell_quad (fun j => dx.restrict (S j)) δ incD4 hc₄) H₂
  have hd : 0 ≤ incD := by unfold incD; norm_num
  have hq := force_cells v _ p.strain (div_nonneg (mul_self_nonneg _) (by norm_num : (0:ℝ) ≤ 2)) h₂
  rw [← mul_div_assoc, ← mul_assoc] at hq
  exact ⟨force_parts f _ _ p.tailMass
    ⟨u,v,w,he,force_cells u _ p.product hd h₁,hq,force_tail w p.tailMass incD hm hd h₃⟩,
    plane_out i p.tailSup hs ⟨a,t,x,y,r,s,c,hi,ha',plane_trace t a g ha ha' hg ht,rest⟩⟩

#print axioms cylinder_forcing
end Karman.Wake

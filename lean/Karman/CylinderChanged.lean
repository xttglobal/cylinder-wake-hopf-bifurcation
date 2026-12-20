import Karman.CylinderForcing
import Karman.SignedTests
import Karman.ChangedCoord
import Karman.DualCoord
import Karman.MeanRotate

namespace Karman.Wake

/-- Apply only the asserted totals of ../karmannear/tools/incscalar.py:124–151,
runs/incident.txt:31–40 (last tight block). In particular the adjoint and transport
coefficients assumed by that routine need separate physical estimates. -/
theorem cylinder_changed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ℂ) (x : X) (M : ℝ) (p q : PhasePrices) (a g₀ : ℝ) (δ : Point → ℝ)
    (moments : binder_type% moments in (cylinder_forcing p 0 0 a g₀ δ))
    (ha : 0 ≤ a) (ha' : a ≤ 2.5e-7) (hg₀ : g₀ ≤ 3.2e-7)
    (hPrices : changedPrice p 2.527e-6 3e-8 < 0.042 ∧
      changedPrice q 5.174e-5 1.26e-7 < 0.21)
    (hx : ‖x‖ ≤ 0.0026) (hM : M ≤ 0.44)
    (data : ∃ (f r g o i : ℂ) (U V : X →L[ℝ] ℝ),
      rotate B = ⟨1000000*(f.re+r.re+g.re+o.re+i.re),1000000*(f.im+r.im+g.im+o.im+i.im)⟩ ∧
      (binder_type% data in (cylinder_forcing p f.re i.re a g₀ δ)) ∧
      (binder_type% data in (cylinder_forcing q f.im i.im a g₀ δ)) ∧
      r = ⟨U x,V x⟩ ∧ ‖U‖ ≤ 2.527e-6 ∧ ‖V‖ ≤ 5.174e-5 ∧
      |g.re| ≤ 23.49*4.2e-9*0.000265*2*Real.sqrt 2*(1.631*40)*‖x‖ ∧
      |g.im| ≤ 23.49*4.2e-9*0.000265*2*Real.sqrt 2*(1.631*40)*‖x‖ ∧
      |o.re| ≤ (3e-8+3.01e-12)*M ∧ |o.im| ≤ (1.26e-7+3.01e-12)*M) :
    |(rotate B).re| ≤ 0.042 ∧ |(rotate B).im| ≤ 0.21 := by
  obtain ⟨f,r,g,o,i,U,V,he,h₁,h₂,hr,hU,hV,hg,hg',ho,ho'⟩ := data
  obtain ⟨hf,hi⟩ := cylinder_forcing p f.re i.re a g₀ δ moments ha ha' hg₀ h₁
  obtain ⟨hf',hi'⟩ := cylinder_forcing q f.im i.im a g₀ δ moments ha ha' hg₀ h₂
  obtain ⟨hd,hd'⟩ := dual_coord x U V r _ _ _ hr hU hV hx
  rw [he]
  exact ⟨changed_coord f.re r.re g.re o.re i.re p.fixed 2.527e-6 changedRate 3e-8 p.incident M
      0.042 hf hd (steady_coord _ _ (norm_nonneg _) hx hg) ho hi (by norm_num) hM hPrices.1,
    changed_coord f.im r.im g.im o.im i.im q.fixed 5.174e-5 changedRate 1.26e-7 q.incident M
      0.21 hf' hd' (steady_coord _ _ (norm_nonneg _) hx hg') ho' hi' (by norm_num) hM hPrices.2⟩

#print axioms cylinder_changed
end Karman.Wake

import Karman.SignedTests
import Karman.SignedCoord
import Karman.DualCoord
import Karman.TrialRows
import Karman.BinderType
import Karman.MeanRotate

namespace Karman.Wake

/-- Pass from the unscaled tests in ../karmannear/tools/meanscalar.py:127–138,154
(runs/mean-sharp.txt:1–4 and 9–12, ring case), to the rotated pairing.
The physical estimates on the fields, including all the ring rows, are separate. -/
theorem cylinder_signed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : ℂ) (x : X) (M n m : ℝ) (p q : PhasePrices)
    (hSigned : signedPrice p n m 3e-8 3.1e-16 1.74215e-6 < 1.2e-7 ∧
      signedPrice q n m 1.26e-7 1.21e-15 (-6.2822e-6) < 1.36e-6)
    (hx : ‖x‖ ≤ 0.019) (hM : M ≤ 1.85)
    (data : ∃ (s t r g o : ℂ) (U V : X →L[ℝ] ℝ),
      rotate A = ⟨1000000*(s.re+t.re+r.re+g.re+o.re),1000000*(s.im+t.im+r.im+g.im+o.im)⟩ ∧
      |s.re-p.mid| ≤ p.rad ∧ |s.im-q.mid| ≤ q.rad ∧
      (binder_type% data in (trial_rows t.re p.trial)) ∧
      (binder_type% data in (trial_rows t.im q.trial)) ∧
      r = ⟨U x,V x⟩ ∧ ‖U‖ ≤ p.dual ∧ ‖V‖ ≤ q.dual ∧
      0 ≤ m ∧ 0 ≤ p.fourth ∧ 0 ≤ q.fourth ∧
      |g.re| ≤ 23.49*((n+Real.sqrt 2*‖x‖)*1.631*40+Real.sqrt 2*(m+1.631*40*‖x‖))*4.2e-9*p.fourth ∧
      |g.im| ≤ 23.49*((n+Real.sqrt 2*‖x‖)*1.631*40+Real.sqrt 2*(m+1.631*40*‖x‖))*4.2e-9*q.fourth ∧
      |o.re| ≤ (3e-8+3.01e-12)*(M+0.01330)+3.1e-16 ∧
      |o.im| ≤ (1.26e-7+3.01e-12)*(M+0.01330)+1.21e-15) :
    |(rotate A).re - 1.74215| ≤ 0.12 ∧ |(rotate A).im + 6.2822| ≤ 1.36 := by
  obtain ⟨s,t,r,g,o,U,V,he,hs,hs',ht,ht',hr,hU,hV,hm,hp,hq,hg,hg',ho,ho'⟩ := data
  obtain ⟨hd,hd'⟩ := dual_coord x U V r _ _ _ hr hU hV hx
  have h₁ := signed_coord s.re t.re r.re g.re o.re p.mid p.rad p.trial p.dual
    (signedRate n m p.fourth) 3e-8 3.1e-16 M 1.74215e-6 1.2e-7 hs (trial_rows _ _ ht) hd
    (signed_steady _ _ _ _ _ (norm_nonneg _) hx hm hp hg) ho (by norm_num) hM hSigned.1
  have h₂ := signed_coord s.im t.im r.im g.im o.im q.mid q.rad q.trial q.dual
    (signedRate n m q.fourth) 1.26e-7 1.21e-15 M (-6.2822e-6) 1.36e-6 hs' (trial_rows _ _ ht') hd'
    (signed_steady _ _ _ _ _ (norm_nonneg _) hx hm hq hg') ho' (by norm_num) hM hSigned.2
  rw [he]
  rw [show (1000000:ℝ)*1.74215e-6 = 1.74215 by norm_num,
      show (1000000:ℝ)*1.2e-7 = 0.12 by norm_num] at h₁
  rw [show (1000000:ℝ)*(-6.2822e-6) = -6.2822 by norm_num, sub_neg_eq_add,
      show (1000000:ℝ)*1.36e-6 = 1.36 by norm_num] at h₂
  exact ⟨h₁,h₂⟩

#print axioms cylinder_signed
end Karman.Wake

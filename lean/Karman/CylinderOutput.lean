import Karman.MeanAngular
import Karman.OutputSum
import Karman.OutputCross
import Karman.InnerAction
import Karman.OuterAction
import Karman.PlaneAction
import Karman.TrialAction
import Karman.MeanRotateAdd
import Karman.MeanApply
import Karman.MeanRates
import Karman.MeanError
import Karman.BinderType

namespace Karman.Wake

/-- At both means use the same interior and exterior operators. The four numerical
comparisons are the tests in oscillation/tools/tight.py:126–130, short.log:535–540.
The field identities and estimates for each summand remain explicit. -/
theorem cylinder_output {Mean Inner Boundary Flux : Type} [AddCommGroup Mean] [Module ℝ Mean]
    [NormedAddCommGroup Inner] [NormedSpace ℝ Inner]
    [NormedAddCommGroup Boundary] [NormedSpace ℝ Boundary]
    [NormedAddCommGroup Flux] [NormedSpace ℝ Flux]
    (A B C : ℂ) (x y : Inner) (M N : ℝ) (a : Flux)
    (mp mz : ℝ)
    (hTail : meanTrialRate mp mz + meanInnerRate*0.019 + meanOuterRate*0.35*1.85 < 0.000000416094 ∧
      1000000*1.006057*meanInnerRate < 16.40676 ∧
      1000000*1.006057*meanOuterRate < 0.00627786 ∧ meanPlaneRate < 0.00820960)
    (hx : ‖x‖ ≤ 0.019) (hy : ‖y‖ ≤ 0.0026) (hM : M ≤ 1.85) (hN : N ≤ 0.44)
    (ha : ‖a‖ ≤ 0.0000004)
    (data : ∃ (L₀ L : Mean →ₗ[ℝ] ℂ) (M₀ δ : Mean) (R : Inner →L[ℝ] ℂ)
        (S : Boundary →L[ℝ] ℂ) (T : Flux →L[ℝ] ℂ) (v b : Boundary) (t : ℂ),
      A = L₀ M₀ ∧ B = L₀ δ ∧ C = L (M₀+δ) - A - B ∧
      L M₀ - L₀ M₀ = t + R x + S v ∧ L δ - L₀ δ = R y + S b + T a ∧
      ‖v‖ ≤ 0.35*M ∧ ‖b‖ ≤ 0.35*N ∧
      (binder_type% data in (trial_action t meanC meanH mp mz)) ∧
      (∀ u, ∃ (i j k r : ℂ) (f g d : ℝ), R u = i+j+k+r ∧ ‖i‖ ≤ meanE*‖u‖ ∧
        ‖j‖ ≤ 0.000005893*((0.470+meanC*0.1982)*‖u‖) ∧ ‖k‖ ≤ 0.000006412*(1.729*‖u‖) ∧
        ‖r‖ ≤ 0.00003467*(0.00002262*d) ∧ g^2+0.186^2*f^2 ≤ ‖u‖^2 ∧
        d^2 ≤ (7.38+2*(harmonic 10000 : ℝ))/6.28*f^2+(f^2/6.28+1600*f*g)/10001) ∧
      (∀ u, binder_type% data in (outer_action (S u) ‖u‖)) ∧
      (∀ u, binder_type% data in (plane_action (T u) ‖u‖ meanC meanZ meanP))) :
    ‖rotate C‖ ≤ 0.4161 + 16.41*0.0026 + 0.00628*0.154 + 0.00821*0.0000004 := by
  obtain ⟨L₀,L,M₀,δ,R,S,T,v,b,t,hA,hB,hC,hfixed,hchange,hv,hb,ht,hi,ho,hp⟩ := data
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hTail
  obtain ⟨hr,hs,hp'⟩ := mean_rates
  obtain ⟨hi',R',hR,hR'⟩ := mean_apply R x meanInnerRate 0.019 hr
    (fun u => by
      obtain ⟨i,j,k,r,f,g,d,he,hi',hj,hk,hr',hfg,hd⟩ := hi u
      exact inner_action (R u) ‖u‖ meanC meanE ⟨i,j,k,r,he,hi',hj,hk,
        output_cross r ‖u‖ f g d (norm_nonneg _) hr' hd (mean_angular f g ‖u‖ hfg output_sum)⟩) hx
  obtain ⟨ho',S',hS,hS'⟩ := mean_apply S v meanOuterRate (0.35*1.85) hs
    (fun u => outer_action (S u) ‖u‖ (ho u)) (hv.trans (mul_le_mul_of_nonneg_left hM (by norm_num)))
  obtain ⟨T',hT,hT'⟩ := mean_rotated_op T meanPlaneRate hp'
    (fun u => plane_action (T u) ‖u‖ meanC meanZ meanP (hp u))
  rw [hC,hA,hB]
  rw [← mul_assoc] at ho'
  refine mean_tail_split L₀ L M₀ δ R' S' T' y b a
    (rotate_tail hfixed (trial_action t meanC meanH mp mz ht) hi' ho' h₀) ?_
    (hR'.trans (h₁.le.trans (by norm_num))) hy (hS'.trans (h₂.le.trans (by norm_num)))
    (hb.trans ((mul_le_mul_of_nonneg_left hN (by norm_num)).trans (by norm_num)))
    (hT'.trans (h₃.le.trans (by norm_num))) ha
  rw [hR,hS,hT]
  exact mean_rotate_add _ _ _ _ hchange

#print axioms cylinder_output
end Karman.Wake

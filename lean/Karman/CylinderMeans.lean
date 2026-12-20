import Karman.CylinderSigned
import Karman.CylinderChanged
import Karman.CylinderOutput
import Karman.MeanError
import Karman.MeanInner
import Karman.MeanPrices
import Karman.MeanRotate
namespace Karman.Wake

/-- Apply the two mean comparisons, the response estimates and the tail decomposition. -/
theorem cylinder_means (A B C : ℂ)
    (ρ₀ rw₀ oc₀ n m ρ₁ oc₁ : ℝ) (p q : PhasePrices)
    (hSigned : signedPrice p n m 3e-8 3.1e-16 1.74215e-6 < 1.2e-7 ∧
      signedPrice q n m 1.26e-7 1.21e-15 (-6.2822e-6) < 1.36e-6)
    (hPrices : changedPrice p 2.527e-6 3e-8 < 0.042 ∧
      changedPrice q 5.174e-5 1.26e-7 < 0.21)
    (hFixed : (meanMap 0.0051 0.00534 ρ₀ rw₀ oc₀ (meanTrialGrad n) 0.019 1.85).1 < 0.019 ∧
      (meanMap 0.0051 0.00534 ρ₀ rw₀ oc₀ (meanTrialGrad n) 0.019 1.85).2 < 1.85)
    (hChanged : (meanMap 0 0 ρ₁ 0 oc₁ 0 0.00259 0.44).1 < 0.00259 ∧
      (meanMap 0 0 ρ₁ 0 oc₁ 0 0.00259 0.44).2 < 0.44)
    (mp mz : ℝ)
    (hTail : meanTrialRate mp mz + meanInnerRate*0.019 + meanOuterRate*0.35*1.85 < 0.000000416094 ∧
      1000000*1.006057*meanInnerRate < 16.40676 ∧
      1000000*1.006057*meanOuterRate < 0.00627786 ∧ meanPlaneRate < 0.00820960)
    {Inner : Type} [NormedAddCommGroup Inner] [NormedSpace ℝ Inner]
    {Mean Boundary Flux : Type} [AddCommGroup Mean] [Module ℝ Mean]
    [NormedAddCommGroup Boundary] [NormedSpace ℝ Boundary]
    [NormedAddCommGroup Flux] [NormedSpace ℝ Flux]
    (x₀ x a c : Inner) (M₀ M : ℝ) (plane : Flux)
    (means :
      let x := x₀
      let M := M₀
      ∃ P D₀ B₀ : ℝ,
        P ≤ M + 0.0051 ∧ D₀ ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (0.00534 + 0.000142*M) ∧
        B₀ ≤ 0.00169*P + 0.06252*D₀ + ρ₀ + 2*23.49*1.631^2*1600*0.0000000042*(‖x‖+(meanTrialGrad n)) ∧
        ‖x‖ ≤ 2*B₀ + 0.00085*P + 0.02842*D₀ ∧
        M ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (24.25*B₀ + 0.03*P + 0.9*D₀ +
          0.77*0.00534 + 0.18*rw₀ + oc₀ + 2*23.49*1.631*40*805.6*0.0000000042*(‖x‖+(meanTrialGrad n))) ∧
        (binder_type% data in (cylinder_signed A x M n m p q)))
    (changed :
      ∃ (D₀ B₀ U V : ℝ) (δ : Point → ℝ),
        D₀ ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (0.000142*M) ∧
        B₀ ≤ 0.00169*M + 0.06252*D₀ + ρ₁ + 2*23.49*1.631^2*1600*0.0000000042*‖x‖ ∧
        ‖x‖ ≤ 2*B₀ + 0.00085*M + 0.02842*D₀ ∧
        M ≤ 1 / (1 - 0.77 * (1 + 0.000142)) * (24.25*B₀ + 0.03*M + 0.9*D₀ +
          oc₁ + 2*23.49*1.631*40*805.6*0.0000000042*‖x‖) ∧
        ‖a‖ ≤ 0.00000032 ∧ ‖c‖ ≤ 0.00000032 + 16.4*0.00000025 ∧
        ‖plane‖ ≤ 0.0000004 ∧ 0 ≤ U ∧ U ≤ 2.5e-7 ∧ V ≤ 3.2e-7 ∧
        (binder_type% moments in (cylinder_changed B (x + (a-c)) M p q U V δ)) ∧
        (binder_type% data in (cylinder_changed B (x + (a-c)) M p q U V δ)))
    (tail : binder_type% data in (cylinder_output (Mean := Mean) (Boundary := Boundary)
      A B C x₀ (x + (a-c)) M₀ M plane mp mz)) :
    |(rotate A).re - 1.74215| ≤ 0.12 ∧ |(rotate A).im + 6.2822| ≤ 1.36 ∧
    |(rotate B).re| ≤ 0.042 ∧ |(rotate B).im| ≤ 0.21 ∧
    ‖rotate C‖ ≤ 0.4161 + 16.41*0.0026 + 0.00628*0.154 + 0.00821*0.0000004 := by
  obtain ⟨_,_,_,hp₀,ha₀,hb₀,he₀,hm₀,hsigned⟩ := means
  have hi₀ := mean_prices hp₀ ha₀ hb₀ he₀ hm₀
  obtain ⟨hx₀,hM₀⟩ := mean_map (by norm_num) (by norm_num) hFixed.1 hFixed.2 hi₀.1 hi₀.2
  obtain ⟨hA',hA''⟩ := cylinder_signed A x₀ M₀ n m p q hSigned hx₀ hM₀ hsigned
  obtain ⟨D₁,B₁,U,V,δ,ha₁,hb₁,he₁,hm₁,hA,hC,hplane,hU,hU',hV,moments,hprices⟩ := changed
  have hi₁ := mean_prices (m := 0) (ma := 0) (rw := 0) (n := 0) (ρ := ρ₁) (oc := oc₁)
    (M := M) (P := M) (A := D₁) (B := B₁) (E := ‖x‖) (by rw [add_zero])
    (by simpa only [zero_add] using ha₁) (by simpa only [add_zero] using hb₁) he₁
    (by simpa only [mul_zero, add_zero] using hm₁)
  obtain ⟨hx₁,hM⟩ := mean_map (by norm_num) (by norm_num) hChanged.1 hChanged.2 hi₁.1 hi₁.2
  have hε := changed_inner x a c le_rfl hx₁ hA hC le_rfl le_rfl
  obtain ⟨hB',hB''⟩ := cylinder_changed B (x + (a-c)) M p q U V δ moments hU hU' hV hPrices hε hM hprices
  have hC := cylinder_output (Mean := Mean) (Boundary := Boundary) A B C x₀ (x + (a-c))
    M₀ M plane mp mz hTail hx₀ hε hM₀ hM hplane tail
  exact ⟨hA', hA'', hB', hB'', hC⟩

#print axioms cylinder_means
end Karman.Wake

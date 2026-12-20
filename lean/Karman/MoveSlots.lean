import Karman.MoveSw2
import Karman.MoveGlue
import Karman.BaseComplex

/-!
# The six trial slots of `move_pair` at the pencil's U and Z

With U = A.U t and Z = A.Z t' of the trial pencil (`trialPencil_U`, `trialPencil_Z`: toVκ of the test-field
combinations U₀, Z₀) and W₁ = transOpOf(1_D g′), W₂ = transOpOf(1_O g′) (`transOpOf_eq`), the six routes give
bounds whose right sides are integrals of U₀, Z₀ only. What is left for `move_pair`'s hypotheses is to bound
those integrals by sw_k (the (b) premises, `moving-weights-spec.md`).
-/

noncomputable section
namespace Karman.Wake
open MeasureTheory Set Filter Real JetData
open scoped ENNReal

/-- The primal trial combination at `s` (complex; the real pencil has `s = (λ − λ_c)/H0`). -/
def combU (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ) : VK.TestSol (rotKappa 1) :=
  ∑ j ∈ Finset.range 6, monoC s t j • trialTS A 0 j

/-- The adjoint trial combination at `s`. -/
def combZ (A : TrialData.TrialArchive) (s : ℂ) (t : ℂ) : VK.TestSol (rotKappa 1) :=
  ∑ j ∈ Finset.range 6, monoC (star s) t j • trialTS A 1 j

/-- The trial polynomial `U t` of any pencil with parameter `s` is the test field `combU A s t`. -/
theorem trialU_comb (A : TrialData.TrialArchive) (s t : ℂ) :
    VK.trialU (trialV A) s t = VK.toVκ (rotKappa 1) (combU A s t) :=
  trialComb_eq A 0 _

/-- The adjoint trial polynomial `Z t` at parameter `s` is `combZ A s t`. -/
theorem trialZ_comb (A : TrialData.TrialArchive) (s t : ℂ) :
    VK.trialZ (trialV A) s t = VK.toVκ (rotKappa 1) (combZ A s t) :=
  trialComb_eq A 1 _

theorem move_slots (A : TrialData.TrialArchive) (W : ℝ → VK.E₁ →L[ℂ] VK.E₁) (l : ℝ) (t t' : ℂ)
    (φ : Point → Idx → ℝ) {K : NNReal} (hφ : LipschitzWith K φ) (h1 : ∀ x, radius x = 1 → φ x = 0)
    (hm : Measurable φ) {B : ℝ} (hB : ∀ x k, |φ x k| ≤ B) {β : ℝ}
    (hout : ∀ x, x ∉ innerSet → φ x 0 ^ 2 + φ x 1 ^ 2 ≤ β ^ 2) {FU FZ : ℝ → ℝ}
    (hFU : ∀ x ∈ Annulus.annulus 1600,
      Real.sqrt (‖(combU A (((l : ℂ) - LC) / H0) t).val x 0‖ ^ 2 + ‖(combU A (((l : ℂ) - LC) / H0) t).val x 1‖ ^ 2) ≤ FU (radius x))
    (hFUi : IntegrableOn (fun r => r * Real.log r * FU r ^ 2) (Ioo 1 1600))
    (hFZ : ∀ x ∈ Annulus.annulus 1600,
      Real.sqrt (2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A (((l : ℂ) - LC) / H0) t').val x i k‖ ^ 2) ≤ FZ (radius x))
    (hFZi : IntegrableOn (fun r => r * Real.log r * FZ r ^ 2) (Ioo 1 1600))
    (hUi : IntegrableOn (fun x => ‖(combU A (((l : ℂ) - LC) / H0) t).val x 0‖ ^ 2 + ‖(combU A (((l : ℂ) - LC) / H0) t).val x 1‖ ^ 2) innerSetᶜ dx)
    (hZi : IntegrableOn (fun x => 2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A (((l : ℂ) - LC) / H0) t').val x i k‖ ^ 2)
      innerSetᶜ dx) :
    let U := (trialPencil A W l).U t
    let Z := (trialPencil A W l).Z t'
    let E := ∫ x in Annulus.annulus 1600, Annulus.gradSq φ x
    -- sw0, sw6
    (∀ y, ‖inner ℂ y (transOpOf (innerSet.indicator φ) U)‖ ≤
      ‖y‖ * (Real.sqrt E * Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * FU r ^ 2))) ∧
    (∀ y, ‖inner ℂ y (transOpOf (innerSetᶜ.indicator φ) U)‖ ≤
      ‖y‖ * (|β| * Real.sqrt (∫ x in innerSetᶜ,
        ‖(combU A (((l : ℂ) - LC) / H0) t).val x 0‖ ^ 2 + ‖(combU A (((l : ℂ) - LC) / H0) t).val x 1‖ ^ 2 ∂dx))) ∧
    -- sw1, sw7
    (∀ x, ‖inner ℂ Z (transOpOf (innerSet.indicator φ) x)‖ ≤
      Real.sqrt E * Real.sqrt (∫ r in Ioo 1 1600, r * Real.log r * FZ r ^ 2) * ‖VK.ι (rotKappa 1) x‖) ∧
    (∀ x, ‖inner ℂ Z (transOpOf (innerSetᶜ.indicator φ) x)‖ ≤
      |β| * Real.sqrt (∫ x in innerSetᶜ, 2 * ∑ i : Idx, ∑ k : Idx, ‖Move.Sym.symD (combZ A (((l : ℂ) - LC) / H0) t').val x i k‖ ^ 2 ∂dx) *
        ‖VK.ι (rotKappa 1) x‖) ∧
    -- sw8, sw2
    ‖inner ℂ Z (transOpOf (innerSetᶜ.indicator φ) U)‖ ≤
      |β| * ∫ x in innerSetᶜ, (Real.sqrt 2 * Real.sqrt (∑ i : Idx, ∑ k : Idx,
        ‖Move.Sym.symD (combZ A (((l : ℂ) - LC) / H0) t').val x i k‖ ^ 2)) *
        Real.sqrt (‖(combU A (((l : ℂ) - LC) / H0) t).val x 0‖ ^ 2 + ‖(combU A (((l : ℂ) - LC) / H0) t).val x 1‖ ^ 2) ∂dx ∧
    ENNReal.ofReal ‖inner ℂ Z (transOpOf (innerSet.indicator φ) U)‖ ≤
      (∫⁻ x in Annulus.annulus 1600, ENNReal.ofReal (Annulus.gradSq φ x)) ^ (1 / 2 : ℝ) *
        ∫⁻ r in Ioo 1 1600, ENNReal.ofReal r * (ENNReal.ofReal (√(log r)) *
          (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal
            (Move.Sym.wZU (combZ A (((l : ℂ) - LC) / H0) t').val (combU A (((l : ℂ) - LC) / H0) t).val (Annulus.pol r θ)) ^ 2) ^ (1 / 2 : ℝ)) := by
  intro U Z E
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) 0)
  have hS := measurableSet_innerSet
  have hmD : Measurable (innerSet.indicator φ) := hm.indicator hS
  have hmO : Measurable (innerSetᶜ.indicator φ) := hm.indicator hS.compl
  have ind_le : ∀ (S : Set Point) x k, |S.indicator φ x k| ≤ B := fun S x k => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hB x k
    · rw [Set.indicator_of_notMem hx]; simpa using hB0
  have hU : U = VK.toVκ (rotKappa 1) (combU A (((l : ℂ) - LC) / H0) t) := trialPencil_U A W l t
  have hZ : Z = VK.toVκ (rotKappa 1) (combZ A (((l : ℂ) - LC) / H0) t') := trialPencil_Z A W l t'
  rw [transOpOf_eq hmD (ind_le innerSet), transOpOf_eq hmO (ind_le innerSetᶜ), hU, hZ]
  refine ⟨fun y => ?_, fun y => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · exact Move.Sym.sw0_route (rotKappa 1) φ hφ h1 hmD B (ind_le innerSet) _ hFU hFUi y
  · exact Move.Sym.sw6_route (rotKappa 1) φ hmO B (ind_le innerSetᶜ) _ hout hUi y
  · exact Move.Sym.sw1_route (rotKappa 1) φ hφ h1 hmD B (ind_le innerSet) _ hFZ hFZi x
  · exact Move.Sym.sw7_route (rotKappa 1) φ hmO B (ind_le innerSetᶜ) _ hout hZi x
  · exact Move.Sym.sw8_route (rotKappa 1) φ hmO B (ind_le innerSetᶜ) _ _ hout
  · exact Move.Sym.sw2_route (rotKappa 1) φ hφ h1 hmD B (ind_le innerSet) _ _

#print axioms move_slots

end Karman.Wake

import Karman.ConvPtMain
import Karman.ConvDiff

/-! # `ConvZeroData` and `ConvRep` from a representative that is local in radius

`ConvPt.convZeroData_of_rep` asks for a bounded b with Lipschitz components equal to `transportField l` on
all of Ω ∩ `baseOpen l`. Every trial field `V = trialSol A k n` vanishes on `radius ≥ exp ξL`
(`fderiv_liftStream_far`), so only the values of b on `radius < exp ξL` are ever seen through a product with V.

Given b equal to `transportField l` on Ω ∩ `baseOpen l` ∩ {radius < exp ξL}, the function
`locExt l b` (b inside the radius, `transportField l` outside) equals `transportField l` on all of
Ω ∩ `baseOpen l`, and every product `(locExt l b)ᵢ V_j` equals `bᵢ V_j` on the whole plane. The existing
pointwise identities `convP_direct_ae`, `convP_adjoint_ae` are applied to `locExt l b`; the Lipschitz clauses
are those of b (`lip_products`, `lip_phi`), transported along these equalities of functions.
-/

noncomputable section
namespace Karman.Wake
namespace ConvPt
open MeasureTheory Set Filter Topology
open Karman.Wake.BaseBound Karman.Wake.Stress
open scoped ComplexConjugate Real NNReal

/-- Every trial field vanishes on `radius ≥ exp ξL`. -/
lemma trialSol_far (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) {y : Point}
    (hy : Real.exp TrialStream.ξL ≤ radius y) (j : Idx) : (trialSol A k n).val y j = 0 := by
  rw [trialSol_val']
  simp [curlOf, (trial_streamHyp (A.coeff k n)).fderiv_liftStream_far hy]

/-- b on `radius < exp ξL`, `transportField l` outside. -/
def locExt (l : ℝ) (b : Point → Idx → ℝ) : Point → Idx → ℝ := fun y =>
  if radius y < Real.exp TrialStream.ξL then b y else transportField l y

lemma locExt_on {l : ℝ} {b : Point → Idx → ℝ}
    (hb : ∀ y ∈ Ω ∩ baseOpen l, radius y < Real.exp TrialStream.ξL → ∀ i, b y i = transportField l y i) :
    ∀ y ∈ Ω ∩ baseOpen l, ∀ i, locExt l b y i = transportField l y i := by
  intro y hy i
  unfold locExt
  split_ifs with h
  · exact hb y hy h i
  · rfl

lemma locExt_mul (l : ℝ) (b : Point → Idx → ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6)
    (y : Point) (i j : Idx) :
    (locExt l b y i : ℂ) * (trialSol A k n).val y j = (b y i : ℂ) * (trialSol A k n).val y j := by
  by_cases h : radius y < Real.exp TrialStream.ξL
  · simp only [locExt, if_pos h]
  · rw [trialSol_far A k n (not_lt.1 h) j, mul_zero, mul_zero]

lemma locExt_G (l : ℝ) (b : Point → Idx → ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6)
    (i j : Idx) :
    (fun x => (locExt l b x i : ℂ) * (trialSol A k n).val x j +
      (trialSol A k n).val x i * (locExt l b x j : ℂ)) =
    (fun x => (b x i : ℂ) * (trialSol A k n).val x j + (trialSol A k n).val x i * (b x j : ℂ)) := by
  funext x
  rw [locExt_mul, mul_comm ((trialSol A k n).val x i), locExt_mul, mul_comm (b x j : ℂ)]

lemma locExt_h (l : ℝ) (b : Point → Idx → ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) :
    (fun x => ∑ i : Idx, (locExt l b x i : ℂ) * (trialSol A k n).val x i) =
    (fun x => ∑ i : Idx, (b x i : ℂ) * (trialSol A k n).val x i) := by
  funext x
  simp only [locExt_mul]

lemma locExt_LCh (l : ℝ) (b : Point → Idx → ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) :
    (fun x => (LC : ℂ) * ∑ i : Idx, (locExt l b x i : ℂ) * (trialSol A k n).val x i) =
    (fun x => (LC : ℂ) * ∑ i : Idx, (b x i : ℂ) * (trialSol A k n).val x i) := by
  funext x
  simp only [locExt_mul]

lemma locExt_phi (l : ℝ) (b : Point → Idx → ℝ) (A : TrialData.TrialArchive) (k : Fin 2) (n : Fin 6) :
    convPhi (locExt l b) (trialSol A k n).val = convPhi b (trialSol A k n).val := by
  funext x
  simp only [convPhi, locExt_mul]

/-- **The order-0 data at `λ = l` from a bounded representative with Lipschitz components that equals
`transportField l` on Ω ∩ `baseOpen l` ∩ {radius < exp ξL}.** -/
theorem convZeroData_of_repLoc {A : TrialData.TrialArchive} {l : ℝ} {b : Point → Idx → ℝ} {Kb Bb : ℝ≥0}
    (hbL : ∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) (hbB : ∀ x i, ‖(b x i : ℂ)‖ ≤ Bb)
    (hb : ∀ y ∈ Ω ∩ baseOpen l, radius y < Real.exp TrialStream.ξL → ∀ i, b y i = transportField l y i) :
    ConvZeroData A l := by
  have hb' := locExt_on hb
  intro k n w
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨⟨K, hG⟩, Kh, hh⟩ := lip_products hbL hbB (trialSol A k n)
    refine ⟨locExt l b, K, Kh, ae_of_on hb', fun i j => ?_, ?_, convP_direct_ae l A k n w hb'⟩
    · rw [locExt_G]; exact hG i j
    · rw [locExt_h]; exact hh
  · obtain ⟨-, Kh, hh⟩ := lip_products hbL hbB (trialSol A k n)
    obtain ⟨Kφ, hφ⟩ := lip_phi hbL hbB (trialSol A k n)
    refine ⟨locExt l b, convPhi (locExt l b) (trialSol A k n).val,
      fun y => (LC : ℂ) * ∑ i : Idx, (locExt l b y i : ℂ) * (trialSol A k n).val y i, Kφ, ‖(LC : ℂ)‖₊ * Kh,
      ae_of_on hb', ?_, ?_, convP_adjoint_ae l A k n w hb'⟩
    · rw [locExt_phi]; exact hφ
    · rw [locExt_LCh]; exact lip_LC_mul' hh

/-- **`ConvRep` with the fixed operators from a bounded Lipschitz representative near `λ_c` that equals
the transport field on `radius < exp ξL`.** Differentiation under the integral is `convDiffInt`. -/
theorem convRep_of_repLoc (A : TrialData.TrialArchive)
    (h : ∀ᶠ l in 𝓝 LC, ∃ (b : Point → Idx → ℝ) (Kb Bb : ℝ≥0),
      (∀ i, LipschitzWith Kb (fun x => (b x i : ℂ))) ∧ (∀ x i, ‖(b x i : ℂ)‖ ≤ Bb) ∧
      ∀ y ∈ Ω ∩ baseOpen l, radius y < Real.exp TrialStream.ξL → ∀ i, b y i = transportField l y i) :
    ConvRep A (baseTransport LC) convT₁ :=
  convRep_of_data A (h.mono fun _ ⟨_, _, _, h1, h2, h3⟩ => convZeroData_of_repLoc h1 h2 h3)
    (convDiffInt A)

end ConvPt
end Karman.Wake

#print axioms Karman.Wake.ConvPt.trialSol_far
#print axioms Karman.Wake.ConvPt.convZeroData_of_repLoc
#print axioms Karman.Wake.ConvPt.convRep_of_repLoc

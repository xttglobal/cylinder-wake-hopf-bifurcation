import Karman.SepRowFlat
import Karman.SepStress
import Karman.SepMesh
import Karman.RotFactor

/-! # `rotCore` from the k = 12 separation records

`notes/lean/factorisation-spec.md` §§6–7. The (b) premise `SepCertified12 F M par` is the conclusion of the k = 12
separation record of parity `par` (sep-12e.txt for `true`, sep-12o.txt for `false`): for every row vector `a` there
are stress coefficients with the program's boundary conditions whose flat field
`Φ = hqPk κ₁₂ (ext cσ) (ext cτ) + rowFlat a` has `∫_{(0,∞)×(0,π)} |Φ|² ≤ upper·‖a‖²`.

1. L² facts for the row field (`fl2Full_rowFlat_even/odd`, `fl2_rowFlat`), additivity of `flatFeatureFull`,
   `flatFeatureO` (`flatFeatureFull_add`, `flatFeatureO_add`), and `hup_of_OKs` (cells in the upper half strip).
2. `rotCore_of_sep`: the two records give `Freq.rotCore VK.Feature` through `LowCellsData.rotCore_of_records`.
   − sector (parity 'e', `flatFeature`): for `b` take `a = −√2·b`; `T = flatFeature Φ`
   `= flatFeature(hq) − 2^{-1/2} rowRep(a, −a)` (`flatFeature_rowFlat`), so `⟪T, em w⟫ = 0 + ⟪b, Λ₀ w⟫ − ⟪b, Λ₀ R w⟫`,
   and `‖T‖² = ∫|Φ|² ≤ U_e ‖a‖² = U_e · 2‖b‖²` (`norm_flatFeature_half`).
   + sector (parity 'o', `flatFeatureO`): the same with `(a, a)` (`flatFeatureO_rowFlat`, `norm_flatFeatureO_half`).

Control: `controls/RotSepFail.lean`.
-/

noncomputable section
namespace Karman.Wake
namespace LowCellsData
open MeasureTheory Set Filter
open scoped ComplexConjugate
open VK LowCells CellData Stress

/-! ## 1. L² facts and additivity -/

lemma fl2Full_of_rep {G : Flat} (hc : curlFnFull G = 0) (M : Mass) (hv : velFnFull G =ᵐ[dx] ⇑M) :
    FL2Full G :=
  ⟨by rw [hc]; exact MemLp.zero, (Lp.memLp M).ae_eq hv.symm⟩

section Row
variable (T : Table) (κ : ℝ) (hθ : ∀ c, -Real.pi < LogPolar.boxTh T.bt (T.box c) ∧
  LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ Real.pi)
  (hup : ∀ c, 0 ≤ LogPolar.boxTh T.bt (T.box c))
include hθ hup

theorem fl2Full_rowFlat_even (a : EuclideanSpace ℂ (Fin (nrow T))) :
    FL2Full (flatEvenExt (rowFlat T κ a)) := by
  refine fl2Full_of_rep (curlFnFull_rowFlat_even T κ a)
    ((-c2) • (kInv κ • (rowSum T hθ a + reflM (rowSum T hθ (-a))))) ?_
  filter_upwards [coeFn_repMass T κ hθ a (-a), ae_restrict_mem VK.isOpen_Ω.measurableSet,
    ae_restrict_of_ae ae_ne_axis] with x h hx hx2
  rw [h]
  exact vel_even_pt T κ hup a hx hx2

theorem fl2Full_rowFlat_odd (a : EuclideanSpace ℂ (Fin (nrow T))) :
    FL2Full (flatOddExt (rowFlat T κ a)) := by
  refine fl2Full_of_rep (curlFnFull_rowFlat_odd T κ a)
    ((-c2) • (kInv κ • (rowSum T hθ a + reflM (rowSum T hθ a)))) ?_
  filter_upwards [coeFn_repMass T κ hθ a a, ae_restrict_mem VK.isOpen_Ω.measurableSet,
    ae_restrict_of_ae ae_ne_axis] with x h hx hx2
  rw [h]
  exact vel_odd_pt T κ hup a hx hx2

theorem fl2_rowFlat (a : EuclideanSpace ℂ (Fin (nrow T))) : FL2 (rowFlat T κ a) :=
  (fl2_iff_full _).2 (fl2Full_rowFlat_even T κ hθ hup a)

end Row

lemma curlFnFull_add (F G : Flat) : curlFnFull (F + G) = curlFnFull F + curlFnFull G := by
  funext x; simp only [curlFnFull, Pi.add_apply]; ring

lemma velFnFull_add (F G : Flat) : velFnFull (F + G) = velFnFull F + velFnFull G := by
  funext x; ext k; fin_cases k <;>
    simp only [velFnFull, Pi.add_apply, PiLp.add_apply, PiLp.toLp_apply] <;> simp <;> ring

lemma fl2Full_add {F G : Flat} (hF : FL2Full F) (hG : FL2Full G) : FL2Full (F + G) :=
  ⟨by rw [curlFnFull_add]; exact hF.1.add hG.1, by rw [velFnFull_add]; exact hF.2.add hG.2⟩

theorem flatFeatureFull_add {F G : Flat} (hF : FL2Full F) (hG : FL2Full G) :
    flatFeatureFull (F + G) = flatFeatureFull F + flatFeatureFull G := by
  rw [flatFeatureFull_of (fl2Full_add hF hG), flatFeatureFull_of hF, flatFeatureFull_of hG, ← WithLp.toLp_add]
  congr 1
  refine Prod.ext ?_ ?_
  · show _ = hF.1.toLp _ + hG.1.toLp _
    rw [← MemLp.toLp_add hF.1 hG.1]
    exact MemLp.toLp_congr (fl2Full_add hF hG).1 (hF.1.add hG.1) (ae_of_all _ fun x => by rw [curlFnFull_add])
  · show _ = hF.2.toLp _ + hG.2.toLp _
    rw [← MemLp.toLp_add hF.2 hG.2]
    exact MemLp.toLp_congr (fl2Full_add hF hG).2 (hF.2.add hG.2) (ae_of_all _ fun x => by rw [velFnFull_add])

lemma flatEvenExt_add (F G : Flat) : flatEvenExt (F + G) = flatEvenExt F + flatEvenExt G := by
  funext s ξ θ; fin_cases s <;> simp [flatEvenExt, mul_add]

lemma flatOddExt_add (F G : Flat) : flatOddExt (F + G) = flatOddExt F + flatOddExt G := by
  funext s ξ θ; fin_cases s <;> simp [flatOddExt, mul_add]

theorem flatFeature_add_full {F G : Flat} (hF : FL2 F) (hG : FL2 G) :
    flatFeature (F + G) = flatFeature F + flatFeature G := flatFeature_add hF hG

theorem flatFeatureO_add {F G : Flat} (hF : FL2Full (flatOddExt F)) (hG : FL2Full (flatOddExt G)) :
    flatFeatureO (F + G) = flatFeatureO F + flatFeatureO G := by
  rw [flatFeatureO, flatOddExt_add, flatFeatureFull_add hF hG]; rfl

/-- The cells of a table with `TableOKs` lie in the closed upper half strip. -/
theorem hup_of_OKs {T : Table} {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} (h : TableOKs T N lim Γ) :
    ∀ c, 0 ≤ LogPolar.boxTh T.bt (T.box c) := fun c => by
  obtain ⟨-, -, hj01, hj1⟩ := h.hbox c
  exact h.hbt0 ▸ LogPolar.mono_of_succ T.bt h.hbt (Nat.zero_le _) (by omega)

/-! ## 2. The (b) premise -/

/-- The k = 12 separation record of parity `par` (sep-12e.txt for true, sep-12o.txt for false; separation.py with
element.cpp, joint.cpp), as its conclusion: for every row vector a there are stress coefficients with the program's
boundary conditions such that the program's flat field Φ = hqPk κ₁₂ (ext cσ) (ext cτ) + rowFlat a satisfies
∫_{upper half strip} |Φ|² ≤ upper·‖a‖². Stated for every mesh structure with the record's knots (all such are equal). -/
def SepCertified12 (F : CellFile 12 true) (M : MeshFile (meshSep 12)) (par : Bool) : Prop :=
  ∀ Ms : SepStress.Mesh, Ms.t₁ = (tbl F M).bx → Ms.n₁ = (tbl F M).nx → Ms.t₂ = (tbl F M).bt →
    Ms.n₂ = (tbl F M).nt →
  ∀ a : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ cσ cτ : ℕ → ℕ → ℂ,
    SepStress.OuterBC Ms cσ ∧ SepStress.OuterBC Ms cτ ∧ SepStress.AxisBC Ms (if par then cτ else cσ) ∧
    ∫ q in upperQ, ∑ s : Fin 3, ‖(hqPk (Freq.kapK 12) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) +
      rowFlat (tbl F M) (Freq.kapK 12) a) s q.1 q.2‖ ^ 2 ≤ rotUpper 12 par * ‖a‖ ^ 2

/-! ## 3. `rotCore` -/

lemma c2_mul_sqrt : c2 * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  rw [c2, inv_mul_cancel₀ hs]

lemma conj_c2 : conj c2 = c2 := by rw [c2, map_inv₀, Complex.conj_ofReal]

lemma norm_sqrt_smul_sq {n : ℕ} (b : EuclideanSpace ℂ (Fin n)) :
    ‖-(((Real.sqrt 2 : ℝ) : ℂ) • b)‖ ^ 2 = 2 * ‖b‖ ^ 2 := by
  rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma lam1_apply (T : Table) (hθ : ∀ c, -Real.pi < LogPolar.boxTh T.bt (T.box c) ∧
    LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ Real.pi) (κ : ℝ) [Fact (0 < κ)]
    (w : Vκ κ) :
    lam1 T hθ κ w = Parity.appendL _ _ (lam0 T hθ κ w, lam0 T hθ κ (reflV κ w)) := rfl

/-- **`rotCore` from the k = 12 records**: the lower records (`CellCertified 12`, …) and the two separation
records (`SepCertified12 F M true`, `SepCertified12 F M false`) give `Freq.rotCore VK.Feature`. -/
theorem rotCore_of_sep (F : CellFile 12 true) (M : MeshFile (meshSep 12)) (hD : RecordFacts F M)
    (hC : CellCertified 12 F M) (hfar : FarCertified 12) (hP : PoincHigh) (hrow : 0 < nrow (tbl F M))
    (hSe : SepCertified12 F M true) (hSo : SepCertified12 F M false) : Freq.rotCore Feature := by
  have hlimP : limP 12 = 1 - cHi - cHi - glP := by simp only [limP, ccP, etaP, if_true]
  have hsym : symP 12 = symK cHi cHi lmHi 12 := by simp only [symP, ccP, etaP, lmP, if_true]
  have hlim : 0 ≤ 1 - cHi - cHi - glP := by unfold cHi glP; norm_num
  have hT0 := OKs_of_records (cs := F.cells) (kn := M.knots) (hlimP ▸ hlim) hD hC hfar hP
  rw [hsym, hlimP] at hT0
  have hT : TableOKs (tbl F M) (symK cHi cHi lmHi 12) (1 - cHi - cHi - glP) (rotGamma 12 * Freq.kapK 12) :=
    hT0
  have hθ := hT.angles
  have hup := hup_of_OKs hT
  set Ms := meshOfOKs hT hrow with hMs
  set κ := Freq.kapK 12 with hκ
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hs
  have hcs : c2 * s = 1 := c2_mul_sqrt
  have hconj : conj s = s := Complex.conj_ofReal _
  refine rotCore_of_records F M hD hC hfar hP hθ hrow (fun b => ?_) (fun b => ?_)
  · -- + sector: parity 'o', `flatFeatureO`, rows `(a, a)`
    obtain ⟨cσ, cτ, hσ, hτ, hax, hint⟩ := hSo Ms rfl rfl rfl rfl (-(s • b))
    have hax' : SepStress.AxisBC Ms cσ := by simpa using hax
    set Φ : Flat := hqPk κ (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) + rowFlat (tbl F M) κ (-(s • b))
      with hΦ
    have hq2 := SepStress.fl2_odd Ms κ hσ hτ
    have hr2 := fl2Full_rowFlat_odd (tbl F M) κ hθ hup (-(s • b))
    refine ⟨flatFeatureO Φ, fun w => ?_, ?_⟩
    · have h0 : inner ℂ (flatFeatureO (hqPk κ (SepStress.ext Ms cσ) (SepStress.ext Ms cτ)))
          (em κ w) = 0 := by
        rw [← inner_conj_symm, SepStress.sep_orth_odd Ms κ hσ hτ hax' w, map_zero]
      rw [hΦ, flatFeatureO_add hq2 hr2, flatFeatureO_rowFlat (tbl F M) κ hθ hup, inner_add_left, h0,
        zero_add, inner_smul_left, ← inner_rowRep, lam1_apply, Parity.inner_appendL]
      simp only [inner_neg_left, inner_smul_left, conj_c2, map_neg, hconj]
      linear_combination (-(inner ℂ b (lam0 (tbl F M) hθ κ w)) -
        inner ℂ b (lam0 (tbl F M) hθ κ (reflV κ w))) * hcs
    · have hΦ2 : FL2Full (flatOddExt Φ) := by rw [hΦ, flatOddExt_add]; exact fl2Full_add hq2 hr2
      rw [norm_flatFeatureO_half Φ hΦ2]
      have := norm_sqrt_smul_sq b
      rw [← hs] at this
      rw [← this]
      exact hint
  · -- − sector: parity 'e', `flatFeature`, rows `(a, −a)`
    obtain ⟨cσ, cτ, hσ, hτ, hax, hint⟩ := hSe Ms rfl rfl rfl rfl (-(s • b))
    have hax' : SepStress.AxisBC Ms cτ := by simpa using hax
    set Φ : Flat := hqPk κ (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) + rowFlat (tbl F M) κ (-(s • b))
      with hΦ
    have hq2 := SepStress.fl2_even Ms κ hσ hτ
    have hr2 := fl2_rowFlat (tbl F M) κ hθ hup (-(s • b))
    refine ⟨flatFeature Φ, fun w => ?_, ?_⟩
    · have h0 : inner ℂ (flatFeature (hqPk κ (SepStress.ext Ms cσ) (SepStress.ext Ms cτ)))
          (em κ w) = 0 := by
        rw [← inner_conj_symm, SepStress.sep_orth_even Ms κ hσ hτ hax' w, map_zero]
      rw [hΦ, flatFeature_add hq2 hr2, flatFeature_rowFlat (tbl F M) κ hθ hup, inner_add_left, h0,
        zero_add, inner_smul_left, ← inner_rowRep, lam1_apply, Parity.inner_appendL]
      simp only [inner_neg_left, inner_smul_left, conj_c2, map_neg, hconj, neg_neg]
      linear_combination (-(inner ℂ b (lam0 (tbl F M) hθ κ w)) +
        inner ℂ b (lam0 (tbl F M) hθ κ (reflV κ w))) * hcs
    · rw [norm_flatFeature_half Φ (hq2.add hr2)]
      have := norm_sqrt_smul_sq b
      rw [← hs] at this
      rw [← this]
      exact hint

end LowCellsData
end Karman.Wake

#print axioms Karman.Wake.LowCellsData.rotCore_of_sep
#print axioms Karman.Wake.LowCellsData.flatFeatureFull_add
#print axioms Karman.Wake.LowCellsData.flatFeatureO_add
#print axioms Karman.Wake.LowCellsData.fl2Full_rowFlat_even
#print axioms Karman.Wake.LowCellsData.fl2Full_rowFlat_odd
#print axioms Karman.Wake.LowCellsData.hup_of_OKs

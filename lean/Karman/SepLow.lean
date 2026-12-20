import Karman.RotSepRows
import Karman.LowFactor
import Karman.SepVTerm
import Karman.SepCentreRep
import Karman.SepStream
import Karman.SectorFacts

/-! # `lowCoreP` (k = 2 … 11) from the separation records

`notes/lean/factorisation/seplow-brief.md`. The (b) premise `SepCertifiedK k F M par` is the conclusion of the k
separation record of parity `par` (sep-<k>e.txt for `true`, sep-<k>o.txt for `false`) on the true field: for every row
vector `a` there are stream coefficients `c₀, cs` and stress coefficients `cσ, cτ` with the program's boundary
conditions such that, with Ψ = `sepPsi Ms par c₀ cs`,
`∫_{upper} |centreFlat κ ω_P Ψ + hqPk κ (ext cσ) (ext cτ) + rowFlat a|² + ∫_{upper} |V|² ≤ upper·‖a‖²`,
V = (c₁ e^{−ξ}ΔΨ, v_m Ψ_ξ, v_m Ψ_θ) the program's stream term (`vFlat`).

1. Sector of a stream field under `reflV`: even Ψ gives a reversed field, odd Ψ (with c₀ = 0) a fixed one.
2. L² facts of the centre triple (`fl2Full_centreFull`, `fl2_centreFlat`, `fl2Full_oddExt_centreFlat`).
3. Three-part additivity of `flatFeature`, `flatFeatureO`.
4. `vFlat κ Ψ = scaleS c₁ (v_m/√κ) (streamFlat κ Ψ)`.
5. `lowCoreP_of_sep`: the two records give `Freq.lowCoreP VK.Feature k` through `lowCoreP_of_records`, with
   v = −(the stream field of Ψ) in both sectors and T = the flat feature of the first integrand's triple.
6. Guard: `RowFacts F` for the pinned k = 2…11 cell files.

Control: `controls/SepLowFail.lean`.
-/

noncomputable section
namespace Karman.Wake
namespace LowCellsData
open MeasureTheory Set Filter
open scoped ComplexConjugate
open VK LowCells CellData Stress

/-! ## 1. Sector of a stream field -/

/-- An odd 2πi-periodic stream vanishes on the line Im w = π. -/
lemma stream_odd_im_pi {Ψ : ℂ → ℂ} (ho : ∀ w, Ψ (conj w) = -Ψ w)
    (hp : ∀ w, Ψ (w + 2 * Real.pi * Complex.I) = Ψ w) {w : ℂ} (hw : w.im = Real.pi) : Ψ w = 0 := by
  have e : conj w + 2 * Real.pi * Complex.I = w := by
    apply Complex.ext <;> simp [hw]; ring
  have h1 : Ψ w = -Ψ w := by
    calc Ψ w = Ψ (conj w + 2 * Real.pi * Complex.I) := by rw [e]
      _ = Ψ (conj w) := hp _
      _ = -Ψ w := ho w
  linear_combination h1 / 2

/-- The planar lift of an even stream is even under (x₁, x₂) ↦ (x₁, −x₂). -/
lemma liftStream_rYL_even {Ψ : ℂ → ℂ} (he : ∀ w, Ψ (conj w) = Ψ w) (c₀ : ℂ) (p : Point) :
    liftStream Ψ c₀ (rYL p) = liftStream Ψ c₀ p := by
  unfold liftStream
  rw [SectorFacts.toC_rYL]
  by_cases h : toC p = 0
  · rw [if_pos (by rw [h, map_zero]), if_pos h]
  · rw [if_neg (fun h' => h (by simpa using h')), if_neg h, Complex.log_conj_eq_ite]
    split_ifs
    · rfl
    · exact he _

/-- The planar lift of an odd periodic stream with wall value 0 is odd under (x₁, x₂) ↦ (x₁, −x₂). -/
lemma liftStream_rYL_odd {Ψ : ℂ → ℂ} (ho : ∀ w, Ψ (conj w) = -Ψ w)
    (hp : ∀ w, Ψ (w + 2 * Real.pi * Complex.I) = Ψ w) (p : Point) :
    liftStream Ψ 0 (rYL p) = -liftStream Ψ 0 p := by
  unfold liftStream
  rw [SectorFacts.toC_rYL]
  by_cases h : toC p = 0
  · rw [if_pos (by rw [h, map_zero]), if_pos h, neg_zero]
  · rw [if_neg (fun h' => h (by simpa using h')), if_neg h, Complex.log_conj_eq_ite]
    split_ifs with ha
    · rw [stream_odd_im_pi ho hp (by rw [Complex.log_im, ha]), neg_zero]
    · exact ho _

/-- The rotated gradient of an odd stream is fixed by the reflection. -/
lemma reflY_curlOf_odd (c : ℂ) {ψ : Point → ℂ} (hψ : ∀ p, ψ (rYL p) = -ψ p) :
    reflY (curlOf c ψ) = curlOf c ψ := by
  have hD : ∀ p, fderiv ℝ ψ p = -(fderiv ℝ ψ (rYL p)).comp (rYL : Point →L[ℝ] Point) := by
    intro p
    have e : ψ = -(ψ ∘ rYL) := funext fun q => by
      simp only [Pi.neg_apply, Function.comp_apply, hψ, neg_neg]
    conv_lhs => rw [e]
    rw [fderiv_neg, rYL.comp_right_fderiv]
  funext p k
  have h1 : fderiv ℝ ψ p (axis 1) = fderiv ℝ ψ (rYL p) (axis 1) := by
    rw [hD p, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      rYL_axis1, map_neg, neg_neg]
  have h0 : fderiv ℝ ψ p (axis 0) = -fderiv ℝ ψ (rYL p) (axis 0) := by
    rw [hD p, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      rYL_axis0]
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [reflY_apply, ySgn_zero, one_mul]
    simp only [curlOf, ↓reduceIte, h1]
  · rw [reflY_apply, ySgn_one]
    simp only [curlOf, if_neg (show (1 : Idx) ≠ 0 by decide), h0]
    ring

/-- **Even streams give reversed fields**: R v = −v. -/
theorem reflV_streamField_even {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
    (he : ∀ w, Ψ (conj w) = Ψ w) (κ : ℝ) [Fact (0 < κ)] :
    reflV κ (toVκ κ (streamField Ψ c₀ ξL h κ)) = -toVκ κ (streamField Ψ c₀ ξL h κ) := by
  rw [reflV_toVκ]
  have e : reflT κ (streamField Ψ c₀ ξL h κ) = -streamField Ψ c₀ ξL h κ := TestSol.ext (by
    rw [reflT_val, streamField_val, SectorFacts.reflY_curlOf_even _ (liftStream_rYL_even he c₀)]
    rfl)
  rw [e]
  exact UniformSpace.Completion.coe_neg _

/-- **Odd streams with wall value 0 give fixed fields**: R v = v. -/
theorem reflV_streamField_odd {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL)
    (ho : ∀ w, Ψ (conj w) = -Ψ w) (hc : c₀ = 0) (κ : ℝ) [Fact (0 < κ)] :
    reflV κ (toVκ κ (streamField Ψ c₀ ξL h κ)) = toVκ κ (streamField Ψ c₀ ξL h κ) := by
  subst hc
  rw [reflV_toVκ]
  congr 1
  exact TestSol.ext (by
    rw [reflT_val, streamField_val, reflY_curlOf_odd _ (liftStream_rYL_odd ho h.periodic)])

/-! ## 2. L² facts of the centre triple -/

section Centre
variable {Ψ : ℂ → ℂ} {c₀ : ℂ} {ξL : ℝ} (h : StreamHyp Ψ c₀ ξL) (κ ω : ℝ) [Fact (0 < κ)]
include h

theorem fl2Full_centreFull : FL2Full (SepRep.centreFull κ ω Ψ) := by
  have hF := SepRep.fl2_streamFull h κ
  exact SepRep.fl2Full_add' (SepRep.fl2Full_add' (SepRep.fl2Full_curlHalf hF)
    (SepRep.fl2Full_smul' _ (SepRep.fl2Full_velHalf hF))) (SepRep.fl2_transFull κ h)

theorem fl2_centreFlat (he : ∀ w, Ψ (conj w) = Ψ w) : FL2 (SepRep.centreFlat κ ω Ψ) :=
  (fl2_iff_full _).2 (by rw [SepRep.evenExt_centreFlat he κ ω]; exact fl2Full_centreFull h κ ω)

theorem fl2Full_oddExt_centreFlat (ho : ∀ w, Ψ (conj w) = -Ψ w) :
    FL2Full (flatOddExt (SepRep.centreFlat κ ω Ψ)) := by
  rw [SepRep.oddExt_centreFlat ho κ ω]; exact fl2Full_centreFull h κ ω

theorem fl2_streamFlat_even (he : ∀ w, Ψ (conj w) = Ψ w) : FL2 (streamFlat κ Ψ) :=
  (fl2_iff_full _).2 (by rw [SepRep.evenExt_streamFlat he κ]; exact SepRep.fl2_streamFull h κ)

theorem fl2Full_streamFlat_odd (ho : ∀ w, Ψ (conj w) = -Ψ w) : FL2Full (flatOddExt (streamFlat κ Ψ)) := by
  rw [SepStream.flatOddExt_streamFlat ho κ]; exact SepRep.fl2_streamFull h κ

end Centre

/-! ## 3. Three-part additivity -/

theorem flatFeature_add3 {A B C : Flat} (hA : FL2 A) (hB : FL2 B) (hC : FL2 C) :
    flatFeature (A + B + C) = flatFeature A + flatFeature B + flatFeature C := by
  rw [flatFeature_add (hA.add hB) hC, flatFeature_add hA hB]

theorem fl2Full_oddExt_add {A B : Flat} (hA : FL2Full (flatOddExt A)) (hB : FL2Full (flatOddExt B)) :
    FL2Full (flatOddExt (A + B)) := by
  rw [flatOddExt_add]; exact fl2Full_add hA hB

theorem flatFeatureO_add3 {A B C : Flat} (hA : FL2Full (flatOddExt A)) (hB : FL2Full (flatOddExt B))
    (hC : FL2Full (flatOddExt C)) :
    flatFeatureO (A + B + C) = flatFeatureO A + flatFeatureO B + flatFeatureO C := by
  rw [flatFeatureO_add (fl2Full_oddExt_add hA hB) hC, flatFeatureO_add hA hB]

/-! ## 4. The program's stream term -/

/-- c₁ = fl(.2), c₂ = fl(.15), v_m = √(c₁²κ + c₂²): the program's V = (c₁ e^{−ξ}ΔΨ, v_m Ψ_ξ, v_m Ψ_θ). -/
def vFlat (κ : ℝ) (Ψ : ℂ → ℂ) : Flat := ![
  fun ξ θ => ((3602879701896397/18014398509481984 : ℝ) : ℂ) * (((Real.exp (-ξ) : ℝ) : ℂ) * lapLP Ψ (pt ξ θ)),
  fun ξ θ => ((Real.sqrt ((3602879701896397/18014398509481984 : ℝ) ^ 2 * κ +
      (5404319552844595/36028797018963968 : ℝ) ^ 2) : ℝ) : ℂ) * dξ Ψ (pt ξ θ),
  fun ξ θ => ((Real.sqrt ((3602879701896397/18014398509481984 : ℝ) ^ 2 * κ +
      (5404319552844595/36028797018963968 : ℝ) ^ 2) : ℝ) : ℂ) * dθ Ψ (pt ξ θ)]

theorem vFlat_eq_scaleS (κ : ℝ) [Fact (0 < κ)] (Ψ : ℂ → ℂ) :
    vFlat κ Ψ = SepV.scaleS ((3602879701896397/18014398509481984 : ℝ) : ℂ)
      (((Real.sqrt ((3602879701896397/18014398509481984 : ℝ) ^ 2 * κ +
        (5404319552844595/36028797018963968 : ℝ) ^ 2) / Real.sqrt κ : ℝ)) : ℂ) (streamFlat κ Ψ) := by
  have hsk : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 (Fact.out : 0 < κ)).ne'
  funext s ξ θ
  fin_cases s
  · rfl
  · show _ * dξ Ψ (pt ξ θ) = _ * (((Real.sqrt κ : ℝ) : ℂ) * dξ Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I))
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hsk]; rfl
  · show _ * dθ Ψ (pt ξ θ) = _ * (((Real.sqrt κ : ℝ) : ℂ) * dθ Ψ ((ξ : ℂ) + (θ : ℂ) * Complex.I))
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hsk]; rfl

/-! ## 5. The (b) premise -/

/-- The k separation record of parity `par` (2 ≤ k ≤ 11; sep-<k>e.txt for true, sep-<k>o.txt for false;
separation.py with element.cpp, joint.cpp at karman 26d4411), as its conclusion on the true field. -/
def SepCertifiedK (k : ℕ) (F : CellFile k true) (M : MeshFile (meshSep k)) (par : Bool) : Prop :=
  ∀ Ms : SepStress.Mesh, Ms.t₁ = (tbl F M).bx → Ms.n₁ = (tbl F M).nx → Ms.t₂ = (tbl F M).bt →
    Ms.n₂ = (tbl F M).nt →
  ∀ a : EuclideanSpace ℂ (Fin (nrow (tbl F M))), ∃ (c₀ : ℂ) (cs cσ cτ : ℕ → ℕ → ℂ),
    SepStream.SepBC Ms par c₀ cs ∧ SepStress.OuterBC Ms cσ ∧ SepStress.OuterBC Ms cτ ∧
    SepStress.AxisBC Ms (if par then cτ else cσ) ∧
    (∫ q in upperQ, ∑ s : Fin 3, ‖(SepRep.centreFlat (Freq.kapK k) (LowCells.omP k) (SepStream.sepPsi Ms par c₀ cs) +
        hqPk (Freq.kapK k) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) + rowFlat (tbl F M) (Freq.kapK k) a) s q.1 q.2‖ ^ 2) +
    (∫ q in upperQ, ∑ s : Fin 3, ‖vFlat (Freq.kapK k) (SepStream.sepPsi Ms par c₀ cs) s q.1 q.2‖ ^ 2) ≤
      rotUpper k par * ‖a‖ ^ 2

/-! ## 6. `lowCoreP` -/

/-- **`lowCoreP` (2 ≤ k ≤ 11) from the k records**: the lower records (`CellCertified k`, …), the row fact and the two
separation records (`SepCertifiedK k F M true`, `SepCertifiedK k F M false`) give `Freq.lowCoreP VK.Feature k`. -/
theorem lowCoreP_of_sep {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 11) (F : CellFile k true) (M : MeshFile (meshSep k))
    (hD : RecordFacts F M) (hR : RowFacts F) (hC : CellCertified k F M) (hfar : FarCertified k) (hP : PoincHigh)
    (hSe : SepCertifiedK k F M true) (hSo : SepCertifiedK k F M false) : Freq.lowCoreP VK.Feature k := by
  have h12 : k ≠ 12 := by omega
  have hsym : symP k = symK cLo etaLo lmLo k := by simp only [symP, ccP, etaP, lmP, h12, if_false]
  have hlimP : limP k = 1 - etaLo - cLo - glP := by simp only [limP, ccP, etaP, h12, if_false]
  have hlim : 0 ≤ 1 - etaLo - cLo - glP := by unfold etaLo cLo glP; norm_num
  have hT0 := OKs_of_records (cs := F.cells) (kn := M.knots) (hlimP ▸ hlim) hD hC hfar hP
  rw [hsym, hlimP] at hT0
  have hT : TableOKs (tbl F M) (symK cLo etaLo lmLo k) (1 - etaLo - cLo - glP) (rotGamma k * Freq.kapK k) :=
    hT0
  have hθ := hT.angles
  have hup := hup_of_OKs hT
  have hrow := nrow_pos_of_rowFacts F M hR
  set Ms := meshOfOKs hT hrow with hMs
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hs
  have hcs : c2 * s = 1 := c2_mul_sqrt
  have hconj : conj s = s := Complex.conj_ofReal _
  have hK : ∀ v : Freq.HSK k, Freq.centreKP k v = (VK.gradOp (Freq.kapK k) +
      (((LowCells.omP k : ℝ) : ℂ) * Complex.I) • VK.massOp (Freq.kapK k) +
      (LC : ℂ) • Freq.baseTransportK (Freq.kapK k) LC) v := fun v => rfl
  refine lowCoreP_of_records hk2 hk F M hD hC hfar hP hθ (fun b => ?_) (fun b => ?_)
  · -- + sector: parity 'o', odd stream, `flatFeatureO`, rows `(a, a)`
    obtain ⟨c₀, cs, cσ, cτ, hbc, hσ, hτ, hax, hint⟩ := hSo Ms rfl rfl rfl rfl (-(s • b))
    have hax' : SepStress.AxisBC Ms cσ := by simpa using hax
    have hc0 : c₀ = 0 := hbc.wall.2.2 rfl
    have h := SepStream.sepPsi_streamHyp Ms hbc
    have ho := SepStream.sepPsi_odd Ms hbc
    set Φ : Flat := SepRep.centreFlat (Freq.kapK k) (LowCells.omP k) (SepStream.sepPsi Ms false c₀ cs) +
      hqPk (Freq.kapK k) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) + rowFlat (tbl F M) (Freq.kapK k) (-(s • b))
      with hΦ
    have hc2 := fl2Full_oddExt_centreFlat h (Freq.kapK k) (LowCells.omP k) ho
    have hq2 := SepStress.fl2_odd Ms (Freq.kapK k) hσ hτ
    have hr2 := fl2Full_rowFlat_odd (tbl F M) (Freq.kapK k) hθ hup (-(s • b))
    refine ⟨-toVκ (Freq.kapK k) (streamField (SepStream.sepPsi Ms false c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)),
      flatFeatureO Φ, ?_, fun w => ?_, ?_⟩
    · rw [map_neg, reflV_streamField_odd h ho hc0 (Freq.kapK k)]
    · have h0 : inner ℂ (flatFeatureO (hqPk (Freq.kapK k) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ)))
          (em (Freq.kapK k) w) = 0 := by
        rw [← inner_conj_symm, SepStress.sep_orth_odd Ms (Freq.kapK k) hσ hτ hax' w, map_zero]
      have hcen : inner ℂ (flatFeatureO (SepRep.centreFlat (Freq.kapK k) (LowCells.omP k)
          (SepStream.sepPsi Ms false c₀ cs))) (em (Freq.kapK k) w) =
          inner ℂ (Freq.centreKP k (toVκ (Freq.kapK k)
            (streamField (SepStream.sepPsi Ms false c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)))) w := by
        rw [← inner_conj_symm, SepRep.centreFlat_rep_odd (Freq.kapK k) (LowCells.omP k) h ho w,
          inner_conj_symm, hK]
      rw [hΦ, flatFeatureO_add3 hc2 hq2 hr2, inner_add_left, inner_add_left, hcen, h0, add_zero,
        flatFeatureO_rowFlat (tbl F M) (Freq.kapK k) hθ hup, inner_smul_left, ← inner_rowRep, lam1_apply,
        Parity.inner_appendL]
      simp only [map_neg, inner_neg_left, inner_smul_left, conj_c2, hconj]
      linear_combination (-(inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) w)) -
        inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) (reflV (Freq.kapK k) w))) * hcs
    · have hΦ2 : FL2Full (flatOddExt Φ) := fl2Full_oddExt_add (fl2Full_oddExt_add hc2 hq2) hr2
      have hV := SepV.vterm_odd (toVκ (Freq.kapK k)
        (streamField (SepStream.sepPsi Ms false c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)))
        (fl2Full_streamFlat_odd h (Freq.kapK k) ho) (SepStream.sep_em_odd Ms hbc (Freq.kapK k))
        (3602879701896397/18014398509481984 : ℝ) (5404319552844595/36028797018963968 : ℝ)
      rw [← vFlat_eq_scaleS] at hV
      have hb2 := norm_sqrt_smul_sq b
      rw [← hs] at hb2
      rw [hb2, hV] at hint
      rw [norm_flatFeatureO_half Φ hΦ2, norm_neg, Freq.mK, map_neg, norm_neg, mul_pow, mul_pow]
      linarith
  · -- − sector: parity 'e', even stream, `flatFeature`, rows `(a, −a)`
    obtain ⟨c₀, cs, cσ, cτ, hbc, hσ, hτ, hax, hint⟩ := hSe Ms rfl rfl rfl rfl (-(s • b))
    have hax' : SepStress.AxisBC Ms cτ := by simpa using hax
    have h := SepStream.sepPsi_streamHyp Ms hbc
    have he := SepStream.sepPsi_even Ms c₀ cs
    set Φ : Flat := SepRep.centreFlat (Freq.kapK k) (LowCells.omP k) (SepStream.sepPsi Ms true c₀ cs) +
      hqPk (Freq.kapK k) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ) + rowFlat (tbl F M) (Freq.kapK k) (-(s • b))
      with hΦ
    have hc2 := fl2_centreFlat h (Freq.kapK k) (LowCells.omP k) he
    have hq2 := SepStress.fl2_even Ms (Freq.kapK k) hσ hτ
    have hr2 := fl2_rowFlat (tbl F M) (Freq.kapK k) hθ hup (-(s • b))
    refine ⟨-toVκ (Freq.kapK k) (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)),
      flatFeature Φ, ?_, fun w => ?_, ?_⟩
    · rw [map_neg, reflV_streamField_even h he (Freq.kapK k)]
    · have h0 : inner ℂ (flatFeature (hqPk (Freq.kapK k) (SepStress.ext Ms cσ) (SepStress.ext Ms cτ)))
          (em (Freq.kapK k) w) = 0 := by
        rw [← inner_conj_symm, SepStress.sep_orth_even Ms (Freq.kapK k) hσ hτ hax' w, map_zero]
      have hcen : inner ℂ (flatFeature (SepRep.centreFlat (Freq.kapK k) (LowCells.omP k)
          (SepStream.sepPsi Ms true c₀ cs))) (em (Freq.kapK k) w) =
          inner ℂ (Freq.centreKP k (toVκ (Freq.kapK k)
            (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)))) w := by
        rw [← inner_conj_symm, SepRep.centreFlat_rep_even (Freq.kapK k) (LowCells.omP k) h he w,
          inner_conj_symm, hK]
      rw [hΦ, flatFeature_add3 hc2 hq2 hr2, inner_add_left, inner_add_left, hcen, h0, add_zero,
        flatFeature_rowFlat (tbl F M) (Freq.kapK k) hθ hup, inner_smul_left, ← inner_rowRep, lam1_apply,
        Parity.inner_appendL]
      simp only [map_neg, inner_neg_left, inner_smul_left, conj_c2, hconj, neg_neg]
      linear_combination (-(inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) w)) +
        inner ℂ b (lam0 (tbl F M) hθ (Freq.kapK k) (reflV (Freq.kapK k) w))) * hcs
    · have hV := SepV.vterm_even (toVκ (Freq.kapK k)
        (streamField (SepStream.sepPsi Ms true c₀ cs) c₀ (Ms.t₁ Ms.n₁) h (Freq.kapK k)))
        (fl2_streamFlat_even h (Freq.kapK k) he) (SepStream.sep_em_even Ms hbc (Freq.kapK k))
        (3602879701896397/18014398509481984 : ℝ) (5404319552844595/36028797018963968 : ℝ)
      rw [← vFlat_eq_scaleS] at hV
      have hb2 := norm_sqrt_smul_sq b
      rw [← hs] at hb2
      rw [hb2, hV] at hint
      rw [norm_flatFeature_half Φ ((hc2.add hq2).add hr2), norm_neg, Freq.mK, map_neg, norm_neg, mul_pow,
        mul_pow]
      linarith

/-! ## 7. Guard: `RowFacts F` for the pinned k = 2…11 files (compiled evaluation; no theorem depends on it) -/

private def recsLow2 : String := include_str "../../data/cells/cells-2e.txt"
private def recsLow3 : String := include_str "../../data/cells/cells-3e.txt"
private def recsLow4 : String := include_str "../../data/cells/cells-4e.txt"
private def recsLow5 : String := include_str "../../data/cells/cells-5e.txt"
private def recsLow6 : String := include_str "../../data/cells/cells-6e.txt"
private def recsLow7 : String := include_str "../../data/cells/cells-7e.txt"
private def recsLow8 : String := include_str "../../data/cells/cells-8e.txt"
private def recsLow9 : String := include_str "../../data/cells/cells-9e.txt"
private def recsLow10 : String := include_str "../../data/cells/cells-10e.txt"
private def recsLow11 : String := include_str "../../data/cells/cells-11e.txt"

-- Each guarded string is the pinned file of its k, and carries a row (`RowFacts F`).
#guard Sha256.hex recsLow2.toUTF8 == cellDigest 2 true
#guard rowsB ((parseCells recsLow2).getD [])
#guard Sha256.hex recsLow3.toUTF8 == cellDigest 3 true
#guard rowsB ((parseCells recsLow3).getD [])
#guard Sha256.hex recsLow4.toUTF8 == cellDigest 4 true
#guard rowsB ((parseCells recsLow4).getD [])
#guard Sha256.hex recsLow5.toUTF8 == cellDigest 5 true
#guard rowsB ((parseCells recsLow5).getD [])
#guard Sha256.hex recsLow6.toUTF8 == cellDigest 6 true
#guard rowsB ((parseCells recsLow6).getD [])
#guard Sha256.hex recsLow7.toUTF8 == cellDigest 7 true
#guard rowsB ((parseCells recsLow7).getD [])
#guard Sha256.hex recsLow8.toUTF8 == cellDigest 8 true
#guard rowsB ((parseCells recsLow8).getD [])
#guard Sha256.hex recsLow9.toUTF8 == cellDigest 9 true
#guard rowsB ((parseCells recsLow9).getD [])
#guard Sha256.hex recsLow10.toUTF8 == cellDigest 10 true
#guard rowsB ((parseCells recsLow10).getD [])
#guard Sha256.hex recsLow11.toUTF8 == cellDigest 11 true
#guard rowsB ((parseCells recsLow11).getD [])
-- Control, guarded negated: the k = 2 records with their row-carrying cells removed.
#guard !rowsB (((parseCells recsLow2).getD []).filter fun c => c.r = 0)

end LowCellsData
end Karman.Wake

#print axioms Karman.Wake.LowCellsData.reflV_streamField_even
#print axioms Karman.Wake.LowCellsData.reflV_streamField_odd
#print axioms Karman.Wake.LowCellsData.lowCoreP_of_sep
#print axioms Karman.Wake.LowCellsData.vFlat_eq_scaleS
#print axioms Karman.Wake.LowCellsData.flatFeature_add3
#print axioms Karman.Wake.LowCellsData.flatFeatureO_add3
#print axioms Karman.Wake.LowCellsData.fl2_centreFlat
#print axioms Karman.Wake.LowCellsData.fl2Full_oddExt_centreFlat

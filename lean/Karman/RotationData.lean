import Karman.LowTarget
import Karman.Localization

/-! # Rotation scalars of the verified separation records

Each constant is the exact binary64 value printed in
`../karman/rigour/certificates/oscillation/proof/sep-{k}{e,o}.txt` (karman fb00dd7, ledger rows S1–S3; `upper` for
k = 1, 2, 3 re-pinned on 19 Dec 22:00 UTC to the repaired records of karman 26d4411, rerun at 18df10b: the Poincaré
repair changed them, larger for 1o, 2e, 2o, 3o; γ, δ, κ unchanged),
read by `proof/rotate.py:94–120` as `rat(float(·))`: `upper` (the certified upper bound of the reduced
Gram form, parity e = `true`), `gamma`, `delta` and `kap` of the `mesh` line. γ, δ and κ agree between the
two parities of each k. The comparisons that the earlier ledger took as numerical premises (hFirst,
hLowGram, h12, hOdd) are proved here from these constants; the program's own targets are recorded in
`proof/final.txt:69–92`. Regenerate with the script in `../notes/lean/rotation-data.md`. -/

noncomputable section
namespace Karman.Wake

def rotUpper : ℕ → Bool → ℝ
  | 1, true => (5783504875017717 / 36028797018963968 : ℝ)
  | 1, false => (7897218559167243 / 36028797018963968 : ℝ)
  | 2, true => (6042567044915385 / 36028797018963968 : ℝ)
  | 2, false => (3010327334910943 / 18014398509481984 : ℝ)
  | 3, true => (3162333392047053 / 72057594037927936 : ℝ)
  | 3, false => (6324535333258393 / 144115188075855872 : ℝ)
  | 4, true => (7961959481196395 / 144115188075855872 : ℝ)
  | 4, false => (7961951338553343 / 144115188075855872 : ℝ)
  | 5, true => (4316493835134439 / 72057594037927936 : ℝ)
  | 5, false => (8632983850459907 / 144115188075855872 : ℝ)
  | 6, true => (1496743822529387 / 36028797018963968 : ℝ)
  | 6, false => (5986973233248151 / 144115188075855872 : ℝ)
  | 7, true => (8752483266862373 / 288230376151711744 : ℝ)
  | 7, false => (8752475639194693 / 288230376151711744 : ℝ)
  | 8, true => (3325675136594645 / 144115188075855872 : ℝ)
  | 8, false => (6651347699199201 / 288230376151711744 : ℝ)
  | 9, true => (1300217201776741 / 72057594037927936 : ℝ)
  | 9, false => (1300216881277261 / 72057594037927936 : ℝ)
  | 10, true => (8391432901337817 / 576460752303423488 : ℝ)
  | 10, false => (4195670323851627 / 288230376151711744 : ℝ)
  | 11, true => (1588810522052005 / 144115188075855872 : ℝ)
  | 11, false => (6355100660771529 / 576460752303423488 : ℝ)
  | 12, true => (2903638492776487 / 9007199254740992 : ℝ)
  | 12, false => (5268052144073247 / 18014398509481984 : ℝ)
  | _, _ => 0

def rotGamma : ℕ → ℝ
  | 1 => (4681339687960033 / 1208925819614629174706176 : ℝ)
  | 2 => (2699226763867381 / 2417851639229258349412352 : ℝ)
  | 3 => (4872081548436719 / 9671406556917033397649408 : ℝ)
  | 4 => (173384839016797 / 604462909807314587353088 : ℝ)
  | 5 => (7162510823678543 / 38685626227668133590597632 : ℝ)
  | 6 => (2498848227401611 / 19342813113834066795298816 : ℝ)
  | 7 => (4522400396877439 / 38685626227668133590597632 : ℝ)
  | 8 => (5607989390974513 / 77371252455336267181195264 : ℝ)
  | 9 => (8801278413777491 / 154742504910672534362390528 : ℝ)
  | 10 => (7057443949655465 / 154742504910672534362390528 : ℝ)
  | 11 => (2884965924914991 / 77371252455336267181195264 : ℝ)
  | 12 => (6794645436961563 / 618970019642690137449562112 : ℝ)
  | _ => 0

def rotDelta : ℕ → ℝ
  | 1 => (3135252502773943 / 288230376151711744 : ℝ)
  | 2 => (3135252502773943 / 288230376151711744 : ℝ)
  | 3 => (2351439377080457 / 144115188075855872 : ℝ)
  | 4 => (3135252502773943 / 144115188075855872 : ℝ)
  | 5 => (979766407116857 / 36028797018963968 : ℝ)
  | 6 => (2351439377080457 / 72057594037927936 : ℝ)
  | 7 => (5486691879854399 / 144115188075855872 : ℝ)
  | 8 => (3135252502773943 / 72057594037927936 : ℝ)
  | 9 => (7054318131241371 / 144115188075855872 : ℝ)
  | 10 => (979766407116857 / 18014398509481984 : ℝ)
  | 11 => (4310972191314171 / 72057594037927936 : ℝ)
  | 12 => (3023279199103445 / 18014398509481984 : ℝ)
  | _ => 0

def rotKappa : ℕ → ℝ
  | 1 => (5029787613559525 / 144115188075855872 : ℝ)
  | 2 => (5029787613559525 / 36028797018963968 : ℝ)
  | 3 => (2829255532627233 / 9007199254740992 : ℝ)
  | 4 => (5029787613559525 / 9007199254740992 : ℝ)
  | 5 => (3929521573093379 / 4503599627370496 : ℝ)
  | 6 => (2829255532627233 / 2251799813685248 : ℝ)
  | 7 => (3850931141631511 / 2251799813685248 : ℝ)
  | 8 => (5029787613559525 / 2251799813685248 : ℝ)
  | 9 => (3182912474205637 / 1125899906842624 : ℝ)
  | 10 => (3929521573093379 / 1125899906842624 : ℝ)
  | 11 => (1188680275860747 / 281474976710656 : ℝ)
  | 12 => (4850152341646685 / 562949953421312 : ℝ)
  | _ => 0
/-- The first harmonic, even parity (formerly the premise hFirst). -/
theorem sep_first : rotUpper 1 true < 0.160590 ∧ rotGamma 1 < 0.000010 ∧
    1 + (rotDelta 1)^2 < (1.00006:ℝ)^2 ∧
    (5404319552844595/18014398509481984:ℝ) - 0.000010 - 1.00006*(LC*0.00000048*92) > 0.2989 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rotUpper, rotGamma, rotDelta, LC]

/-- Harmonics 2 to 11, both parities (formerly the premise hLowGram). -/
theorem sep_low : ∀ k : ℕ, 2 ≤ k → k < 12 →
    1 + (rotDelta k)^2 < (1.0018:ℝ)^2 ∧
    (5404319552844595/18014398509481984:ℝ) - rotGamma k - 1.0018*(LC*0.0000002*64.75) > 0.29969 ∧
    ∀ j : Bool, let σ : ℝ := lowSigma k
      rotUpper k j < (0.29969 - 1.0018 * σ) /
        (1 + ((σ + 0.00138) / (3602879701896397 / 18014398509481984))^2 +
          (0.0215 / (5404319552844595 / 36028797018963968))^2) := by
  intro k h2 h12
  interval_cases k <;>
    refine ⟨by norm_num [rotDelta], by norm_num [rotGamma, LC], fun j => ?_⟩ <;>
    cases j <;> norm_num [rotUpper, lowSigma]

/-- Harmonic twelve and beyond (formerly the premise h12, with κ₁₂ = rotKappa 12). -/
theorem sep_twelve : 8*rotKappa 12*31^4 > (66.5:ℝ)^4 ∧
    rotDelta 12*8.55 > 1.014*0.091*rotKappa 12/12 ∧
    ∀ j : Bool, (8106479329266893/18014398509481984:ℝ) - rotGamma 12 -
      1.014*(LC*0.0000002*31) - rotUpper 12 j > 1.014*0.091 := by
  refine ⟨by norm_num [rotKappa], by norm_num [rotDelta, rotKappa], fun j => ?_⟩
  cases j <;> norm_num [rotGamma, rotUpper, LC]

/-- The first harmonic, odd parity (formerly the premise hOdd). -/
theorem sep_odd :
    (5404319552844595/18014398509481984:ℝ)-rotGamma 1-1.00006*(LC*0.00000048*92) > 0.2989 ∧
    rotUpper 1 false < (0.2989 - 1.00006 * 0.046) /
      (1 + ((0.046 + 0.00271) / (3602879701896397 / 18014398509481984))^2 +
         (0.0431 / (5404319552844595 / 36028797018963968))^2) := by
  constructor <;> norm_num [rotGamma, rotUpper, LC]

#print axioms sep_first
#print axioms sep_low
#print axioms sep_twelve
#print axioms sep_odd

end Karman.Wake
end

namespace Karman.Wake

/-- The mass parameter of the trial norm: the square root of the stored κ, which is the same
binary64 number in `runs/jetC_data.npz` (`kap`) and in `proof/sep-1e.txt` (`chain.py:52–53`). -/
noncomputable def massScale : ℝ := Real.sqrt (rotKappa 1)

/-- Formerly the premise hKap. -/
theorem massScale_gt : 0.186 * 1.00000001 < massScale := by
  unfold massScale
  rw [Real.lt_sqrt (by norm_num)]
  norm_num [rotKappa]

#print axioms massScale_gt

end Karman.Wake

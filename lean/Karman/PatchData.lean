import Karman.PatchPrice
import Karman.PairData

/-! The three patch records of hWide and hPatch, from the verified programs pinned at
../karman fb00dd7: `rigour/verified/margins.py:patches` (U and Z, tight constants) and
`certificates/oscillation/proof/chain.py:patch` (Z, initial constants: Lean's `pw`).
Each field is the value that `tools/patchbound.py:bound` computes, read exactly by
`lean/tools/patch_extract.py` (log `lean/logs/patch-extract.log`) and rounded up at the
twelfth significant digit by `lean/tools/patch_lean.py`; `distance` is the stored binary64.
Field map: trialNorm = v, stressNorm = r, distance, scale = modulus(scale), diff = v1+f1,
constantStress = r0+e0, diffStress = r1+e1, diffMass = m1, flow, join. -/

namespace Karman.Wake

noncomputable section

/-- `U`, tight constants. -/
def verifiedPatchU : Patch where
  trialNorm i := match i with
    | 0 => (100000010030 : ℝ) / 10 ^ 11
    | 1 => (951520450545 : ℝ) / 10 ^ 14
    | 2 => (344149415956 : ℝ) / 10 ^ 14
    | 3 => (104417402818 : ℝ) / 10 ^ 15
    | 4 => (730831495960 : ℝ) / 10 ^ 16
    | 5 => (127696631081 : ℝ) / 10 ^ 16
    | _ => 0
  stressNorm i := match i with
    | 0 => (609342453982 : ℝ) / 10 ^ 17
    | 1 => (141692562236 : ℝ) / 10 ^ 18
    | 2 => (167257959143 : ℝ) / 10 ^ 16
    | 3 => (359865595812 : ℝ) / 10 ^ 19
    | 4 => (200851025295 : ℝ) / 10 ^ 18
    | 5 => (105223043417 : ℝ) / 10 ^ 18
    | 6 => (479452217912 : ℝ) / 10 ^ 17
    | 7 => (478105460762 : ℝ) / 10 ^ 17
    | 8 => (158764625621 : ℝ) / 10 ^ 17
    | 9 => (175865435686 : ℝ) / 10 ^ 18
    | 10 => (280011191376 : ℝ) / 10 ^ 21
    | 11 => (195969901588 : ℝ) / 10 ^ 21
    | 12 => (342541198185 : ℝ) / 10 ^ 22
    | _ => 0
  distance := (5865235012025083 : ℝ) / 295147905179352825856
  scale := (999999990928 : ℝ) / 10 ^ 12
  diff := (499436245746 : ℝ) / 10 ^ 17
  constantStress := (237412700594 : ℝ) / 10 ^ 18
  diffStress := (871066073895 : ℝ) / 10 ^ 19
  diffMass := (241420711519 : ℝ) / 10 ^ 17
  flow := (260940132062 : ℝ) / 10 ^ 18
  join := (355039707013 : ℝ) / 10 ^ 20

/-- `Z`, tight constants. -/
def verifiedPatchZ : Patch where
  trialNorm i := match i with
    | 0 => (100000009978 : ℝ) / 10 ^ 11
    | 1 => (415329446212 : ℝ) / 10 ^ 14
    | 2 => (123612228546 : ℝ) / 10 ^ 14
    | 3 => (863703673396 : ℝ) / 10 ^ 16
    | 4 => (543254728489 : ℝ) / 10 ^ 16
    | 5 => (853903915341 : ℝ) / 10 ^ 17
    | _ => 0
  stressNorm i := match i with
    | 0 => (810937204372 : ℝ) / 10 ^ 17
    | 1 => (582029313321 : ℝ) / 10 ^ 18
    | 2 => (167265047796 : ℝ) / 10 ^ 16
    | 3 => (520454959697 : ℝ) / 10 ^ 19
    | 4 => (202266034280 : ℝ) / 10 ^ 18
    | 5 => (105293029868 : ℝ) / 10 ^ 18
    | 6 => (449296335750 : ℝ) / 10 ^ 17
    | 7 => (417961683806 : ℝ) / 10 ^ 17
    | 8 => (129604844480 : ℝ) / 10 ^ 17
    | 9 => (133968091612 : ℝ) / 10 ^ 18
    | 10 => (225586409608 : ℝ) / 10 ^ 21
    | 11 => (141892881543 : ℝ) / 10 ^ 21
    | 12 => (223061204385 : ℝ) / 10 ^ 22
    | _ => 0
  distance := (7092456854746929 : ℝ) / 590295810358705651712
  scale := (100000000315 : ℝ) / 10 ^ 11
  diff := (263944534301 : ℝ) / 10 ^ 17
  constantStress := (366442882964 : ℝ) / 10 ^ 18
  diffStress := (786477913152 : ℝ) / 10 ^ 20
  diffMass := (271652278676 : ℝ) / 10 ^ 18
  flow := (165129265092 : ℝ) / 10 ^ 18
  join := (698391457144 : ℝ) / 10 ^ 20

/-- `Z`, initial constants. -/
def verifiedPatchW : Patch where
  trialNorm i := match i with
    | 0 => (100000009978 : ℝ) / 10 ^ 11
    | 1 => (415329446212 : ℝ) / 10 ^ 14
    | 2 => (123612228546 : ℝ) / 10 ^ 14
    | 3 => (863703673396 : ℝ) / 10 ^ 16
    | 4 => (543254728489 : ℝ) / 10 ^ 16
    | 5 => (853903915341 : ℝ) / 10 ^ 17
    | _ => 0
  stressNorm i := match i with
    | 0 => (810937204372 : ℝ) / 10 ^ 17
    | 1 => (582029313321 : ℝ) / 10 ^ 18
    | 2 => (167265047796 : ℝ) / 10 ^ 16
    | 3 => (520454959697 : ℝ) / 10 ^ 19
    | 4 => (202266034280 : ℝ) / 10 ^ 18
    | 5 => (105293029868 : ℝ) / 10 ^ 18
    | 6 => (449296335750 : ℝ) / 10 ^ 17
    | 7 => (417961683806 : ℝ) / 10 ^ 17
    | 8 => (129604844480 : ℝ) / 10 ^ 17
    | 9 => (133968091612 : ℝ) / 10 ^ 18
    | 10 => (225586409608 : ℝ) / 10 ^ 21
    | 11 => (141892881543 : ℝ) / 10 ^ 21
    | 12 => (223061204385 : ℝ) / 10 ^ 22
    | _ => 0
  distance := (7092456854746929 : ℝ) / 590295810358705651712
  scale := (100000000315 : ℝ) / 10 ^ 11
  diff := (263944534301 : ℝ) / 10 ^ 17
  constantStress := (366442882964 : ℝ) / 10 ^ 18
  diffStress := (786477913152 : ℝ) / 10 ^ 20
  diffMass := (271652278676 : ℝ) / 10 ^ 18
  flow := (358100153534 : ℝ) / 10 ^ 18
  join := (698391457144 : ℝ) / 10 ^ 20

theorem sum_erase_thirteen (f : ℕ → ℝ) :
    ∑ j ∈ (Finset.range 13).erase 0, f j =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  rw [Finset.sum_erase_eq_sub (by simp)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem price_expand (p : Patch) (S T d : ℝ) : p.price S T d =
    p.distance + p.scale * (p.diff + (d * (p.trialNorm 1 + 2*S*p.trialNorm 3) +
      T * (p.trialNorm 2 + S*p.trialNorm 4 + T*p.trialNorm 5))) +
    p.scale * (p.constantStress + (S*p.diffStress + (H0*S/LC)^2*p.diff + T*T0*p.diffMass/0.186) +
      (p.stressNorm 1 * S + p.stressNorm 2 * T + p.stressNorm 3 * S^2 + p.stressNorm 4 * (S*T) +
       p.stressNorm 5 * T^2 + p.stressNorm 6 * S^3 + p.stressNorm 7 * (S^2*T) +
       p.stressNorm 8 * (S*T^2) + p.stressNorm 9 * T^3 + p.stressNorm 10 * S^4 +
       p.stressNorm 11 * (S^3*T) + p.stressNorm 12 * (S^2*T^2)) + p.flow + p.join) / 0.088 := by
  simp only [Patch.price, Patch.trial, Patch.stress, Patch.extra, sum_erase_thirteen, JetData.degree]
  ring

/-- hWide, the comparison `caps(...,('.00003437',...))` of chain.py:patch for Z. -/
theorem verified_wide : verifiedPatchW.price 0.028 0.00402 pairDelta < 0.00003437 := by
  rw [price_expand]
  norm_num [verifiedPatchW, pairDelta, H0, LC, T0]

/-- hPatch, the two comparisons of margins.py:patches (caps tight.a, tight.b). -/
theorem verified_patch : verifiedPatchU.price 0.026 0.000597 0.000195 < 0.00003467 ∧
    verifiedPatchZ.price 0.026 0.000597 0.000195 < 0.00002262 := by
  constructor <;> rw [price_expand] <;> norm_num [verifiedPatchU, verifiedPatchZ, H0, LC, T0]

end

end Karman.Wake

import Karman.PairingWords
import Karman.JetRatioChecks
import Mathlib.Tactic.IntervalCases

/-! An exact table for `modulus (pairing k i j)`: n = ⌊10²⁰·‖w‖⌋ is computed outside (`modqN`); each entry
checks re² + im² ≤ ((n+1)/10²⁰)² in Lean, so `modulus ≤ modqVal = (n+2)/10²⁰` (one unit above the program).
Then `poly ≤ polyQ`, and `polyQ` has no square roots. -/

noncomputable section
namespace Karman.Wake
open JetData

def modqN : Array ℕ := #[47682557918, 133083311782, 41025470235, 1477280548, 891023865, 137282757, 1308036073988, 1372238146, 568277315, 15752861, 9976555, 1254971, 1672513827563416, 882090863, 330877600, 9968766, 6190202, 839624, 3548553202680, 5148701, 1541416, 57080, 35866, 5854, 20081463839796, 7281702, 2216376, 80693, 49462, 7945, 10522210786306, 2408881, 763034, 26704, 16201, 2548, 43746294281, 51465230, 98264672, 101966, 344328, 49715, 65526315087, 33371179, 140680210, 343795, 541416, 157820, 66766341791, 36538238, 71280942, 154562, 236714, 43051, 21475287760, 10109272, 15990830, 50429, 37305, 2526, 163308529, 65592, 88777, 1170, 882, 148, 222134916, 51440, 131162, 1496, 1044, 172, 73097858, 7970, 40527, 453, 307, 45, 47682557466, 105469285, 49318474, 545450, 545261, 145243, 1344501443498, 175167670, 65400026, 644413, 517457, 109863, 1672548374675637, 206672394, 86312201, 549711, 339608, 53079, 3548659192011, 1721458, 526906, 5978, 5034, 775, 20082018455020, 1156878, 379737, 2710, 2546, 411, 10522356519302, 456609, 161318, 300, 20, 44, 43733421858, 145082077, 222589996, 368628, 523568, 427199, 65519334699, 109106873, 92886230, 638252, 533996, 217104, 66764175978, 127195932, 60203244, 368550, 424516, 25220, 21475096170, 26823679, 15988312, 101420, 81738, 2526, 25649567, 342572, 158301, 1170, 1496, 453, 11560307, 74183, 57218, 882, 1044, 307, 17752085, 96258, 30640, 148, 172, 45]

def modqVal (k i j : ℕ) : ℝ := ((modqN.getD (78 * k + 6 * i + j) 0 : ℕ) + 2) / 10 ^ 20

theorem modq_0_0_0 : modulus (pairing 0 0 0) ≤ modqVal 0 0 0 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 0) 0 = 47682557918 := by decide +kernel
  rw [modqVal, e, pairing_0_0_0]
  refine (modulus_le_of (q := (47682557918 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_85, stored_86]
  norm_num
theorem modq_0_0_1 : modulus (pairing 0 0 1) ≤ modqVal 0 0 1 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 1) 0 = 133083311782 := by decide +kernel
  rw [modqVal, e, pairing_0_0_1]
  refine (modulus_le_of (q := (133083311782 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_87, stored_88]
  norm_num
theorem modq_0_0_2 : modulus (pairing 0 0 2) ≤ modqVal 0 0 2 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 2) 0 = 41025470235 := by decide +kernel
  rw [modqVal, e, pairing_0_0_2]
  refine (modulus_le_of (q := (41025470235 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_89, stored_90]
  norm_num
theorem modq_0_0_3 : modulus (pairing 0 0 3) ≤ modqVal 0 0 3 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 3) 0 = 1477280548 := by decide +kernel
  rw [modqVal, e, pairing_0_0_3]
  refine (modulus_le_of (q := (1477280548 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_91, stored_92]
  norm_num
theorem modq_0_0_4 : modulus (pairing 0 0 4) ≤ modqVal 0 0 4 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 4) 0 = 891023865 := by decide +kernel
  rw [modqVal, e, pairing_0_0_4]
  refine (modulus_le_of (q := (891023865 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_93, stored_94]
  norm_num
theorem modq_0_0_5 : modulus (pairing 0 0 5) ≤ modqVal 0 0 5 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 5) 0 = 137282757 := by decide +kernel
  rw [modqVal, e, pairing_0_0_5]
  refine (modulus_le_of (q := (137282757 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_95, stored_96]
  norm_num
theorem modq_0_1_0 : modulus (pairing 0 1 0) ≤ modqVal 0 1 0 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 0) 0 = 1308036073988 := by decide +kernel
  rw [modqVal, e, pairing_0_1_0]
  refine (modulus_le_of (q := (1308036073988 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_97, stored_98]
  norm_num
theorem modq_0_1_1 : modulus (pairing 0 1 1) ≤ modqVal 0 1 1 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 1) 0 = 1372238146 := by decide +kernel
  rw [modqVal, e, pairing_0_1_1]
  refine (modulus_le_of (q := (1372238146 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_99, stored_100]
  norm_num
theorem modq_0_1_2 : modulus (pairing 0 1 2) ≤ modqVal 0 1 2 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 2) 0 = 568277315 := by decide +kernel
  rw [modqVal, e, pairing_0_1_2]
  refine (modulus_le_of (q := (568277315 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_101, stored_102]
  norm_num
theorem modq_0_1_3 : modulus (pairing 0 1 3) ≤ modqVal 0 1 3 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 3) 0 = 15752861 := by decide +kernel
  rw [modqVal, e, pairing_0_1_3]
  refine (modulus_le_of (q := (15752861 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_103, stored_104]
  norm_num
theorem modq_0_1_4 : modulus (pairing 0 1 4) ≤ modqVal 0 1 4 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 4) 0 = 9976555 := by decide +kernel
  rw [modqVal, e, pairing_0_1_4]
  refine (modulus_le_of (q := (9976555 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_105, stored_106]
  norm_num
theorem modq_0_1_5 : modulus (pairing 0 1 5) ≤ modqVal 0 1 5 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 5) 0 = 1254971 := by decide +kernel
  rw [modqVal, e, pairing_0_1_5]
  refine (modulus_le_of (q := (1254971 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_107, stored_108]
  norm_num
theorem modq_0_2_0 : modulus (pairing 0 2 0) ≤ modqVal 0 2 0 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 0) 0 = 1672513827563416 := by decide +kernel
  rw [modqVal, e, pairing_0_2_0]
  refine (modulus_le_of (q := (1672513827563416 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_109, stored_110]
  norm_num
theorem modq_0_2_1 : modulus (pairing 0 2 1) ≤ modqVal 0 2 1 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 1) 0 = 882090863 := by decide +kernel
  rw [modqVal, e, pairing_0_2_1]
  refine (modulus_le_of (q := (882090863 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_111, stored_112]
  norm_num
theorem modq_0_2_2 : modulus (pairing 0 2 2) ≤ modqVal 0 2 2 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 2) 0 = 330877600 := by decide +kernel
  rw [modqVal, e, pairing_0_2_2]
  refine (modulus_le_of (q := (330877600 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_113, stored_114]
  norm_num
theorem modq_0_2_3 : modulus (pairing 0 2 3) ≤ modqVal 0 2 3 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 3) 0 = 9968766 := by decide +kernel
  rw [modqVal, e, pairing_0_2_3]
  refine (modulus_le_of (q := (9968766 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_115, stored_116]
  norm_num
theorem modq_0_2_4 : modulus (pairing 0 2 4) ≤ modqVal 0 2 4 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 4) 0 = 6190202 := by decide +kernel
  rw [modqVal, e, pairing_0_2_4]
  refine (modulus_le_of (q := (6190202 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_117, stored_118]
  norm_num
theorem modq_0_2_5 : modulus (pairing 0 2 5) ≤ modqVal 0 2 5 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 5) 0 = 839624 := by decide +kernel
  rw [modqVal, e, pairing_0_2_5]
  refine (modulus_le_of (q := (839624 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_119, stored_120]
  norm_num
theorem modq_0_3_0 : modulus (pairing 0 3 0) ≤ modqVal 0 3 0 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 0) 0 = 3548553202680 := by decide +kernel
  rw [modqVal, e, pairing_0_3_0]
  refine (modulus_le_of (q := (3548553202680 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_121, stored_122]
  norm_num
theorem modq_0_3_1 : modulus (pairing 0 3 1) ≤ modqVal 0 3 1 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 1) 0 = 5148701 := by decide +kernel
  rw [modqVal, e, pairing_0_3_1]
  refine (modulus_le_of (q := (5148701 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_123, stored_124]
  norm_num
theorem modq_0_3_2 : modulus (pairing 0 3 2) ≤ modqVal 0 3 2 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 2) 0 = 1541416 := by decide +kernel
  rw [modqVal, e, pairing_0_3_2]
  refine (modulus_le_of (q := (1541416 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_125, stored_126]
  norm_num
theorem modq_0_3_3 : modulus (pairing 0 3 3) ≤ modqVal 0 3 3 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 3) 0 = 57080 := by decide +kernel
  rw [modqVal, e, pairing_0_3_3]
  refine (modulus_le_of (q := (57080 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_127, stored_128]
  norm_num
theorem modq_0_3_4 : modulus (pairing 0 3 4) ≤ modqVal 0 3 4 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 4) 0 = 35866 := by decide +kernel
  rw [modqVal, e, pairing_0_3_4]
  refine (modulus_le_of (q := (35866 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_129, stored_130]
  norm_num
theorem modq_0_3_5 : modulus (pairing 0 3 5) ≤ modqVal 0 3 5 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 5) 0 = 5854 := by decide +kernel
  rw [modqVal, e, pairing_0_3_5]
  refine (modulus_le_of (q := (5854 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_131, stored_132]
  norm_num
theorem modq_0_4_0 : modulus (pairing 0 4 0) ≤ modqVal 0 4 0 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 0) 0 = 20081463839796 := by decide +kernel
  rw [modqVal, e, pairing_0_4_0]
  refine (modulus_le_of (q := (20081463839796 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_133, stored_134]
  norm_num
theorem modq_0_4_1 : modulus (pairing 0 4 1) ≤ modqVal 0 4 1 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 1) 0 = 7281702 := by decide +kernel
  rw [modqVal, e, pairing_0_4_1]
  refine (modulus_le_of (q := (7281702 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_135, stored_136]
  norm_num
theorem modq_0_4_2 : modulus (pairing 0 4 2) ≤ modqVal 0 4 2 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 2) 0 = 2216376 := by decide +kernel
  rw [modqVal, e, pairing_0_4_2]
  refine (modulus_le_of (q := (2216376 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_137, stored_138]
  norm_num
theorem modq_0_4_3 : modulus (pairing 0 4 3) ≤ modqVal 0 4 3 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 3) 0 = 80693 := by decide +kernel
  rw [modqVal, e, pairing_0_4_3]
  refine (modulus_le_of (q := (80693 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_139, stored_140]
  norm_num
theorem modq_0_4_4 : modulus (pairing 0 4 4) ≤ modqVal 0 4 4 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 4) 0 = 49462 := by decide +kernel
  rw [modqVal, e, pairing_0_4_4]
  refine (modulus_le_of (q := (49462 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_141, stored_142]
  norm_num
theorem modq_0_4_5 : modulus (pairing 0 4 5) ≤ modqVal 0 4 5 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 5) 0 = 7945 := by decide +kernel
  rw [modqVal, e, pairing_0_4_5]
  refine (modulus_le_of (q := (7945 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_143, stored_144]
  norm_num
theorem modq_0_5_0 : modulus (pairing 0 5 0) ≤ modqVal 0 5 0 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 0) 0 = 10522210786306 := by decide +kernel
  rw [modqVal, e, pairing_0_5_0]
  refine (modulus_le_of (q := (10522210786306 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_145, stored_146]
  norm_num
theorem modq_0_5_1 : modulus (pairing 0 5 1) ≤ modqVal 0 5 1 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 1) 0 = 2408881 := by decide +kernel
  rw [modqVal, e, pairing_0_5_1]
  refine (modulus_le_of (q := (2408881 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_147, stored_148]
  norm_num
theorem modq_0_5_2 : modulus (pairing 0 5 2) ≤ modqVal 0 5 2 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 2) 0 = 763034 := by decide +kernel
  rw [modqVal, e, pairing_0_5_2]
  refine (modulus_le_of (q := (763034 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_149, stored_150]
  norm_num
theorem modq_0_5_3 : modulus (pairing 0 5 3) ≤ modqVal 0 5 3 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 3) 0 = 26704 := by decide +kernel
  rw [modqVal, e, pairing_0_5_3]
  refine (modulus_le_of (q := (26704 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_151, stored_152]
  norm_num
theorem modq_0_5_4 : modulus (pairing 0 5 4) ≤ modqVal 0 5 4 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 4) 0 = 16201 := by decide +kernel
  rw [modqVal, e, pairing_0_5_4]
  refine (modulus_le_of (q := (16201 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_153, stored_154]
  norm_num
theorem modq_0_5_5 : modulus (pairing 0 5 5) ≤ modqVal 0 5 5 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 5) 0 = 2548 := by decide +kernel
  rw [modqVal, e, pairing_0_5_5]
  refine (modulus_le_of (q := (2548 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_155, stored_156]
  norm_num
theorem modq_0_6_0 : modulus (pairing 0 6 0) ≤ modqVal 0 6 0 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 0) 0 = 43746294281 := by decide +kernel
  rw [modqVal, e, pairing_0_6_0]
  refine (modulus_le_of (q := (43746294281 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_157, stored_158]
  norm_num
theorem modq_0_6_1 : modulus (pairing 0 6 1) ≤ modqVal 0 6 1 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 1) 0 = 51465230 := by decide +kernel
  rw [modqVal, e, pairing_0_6_1]
  refine (modulus_le_of (q := (51465230 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_159, stored_160]
  norm_num
theorem modq_0_6_2 : modulus (pairing 0 6 2) ≤ modqVal 0 6 2 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 2) 0 = 98264672 := by decide +kernel
  rw [modqVal, e, pairing_0_6_2]
  refine (modulus_le_of (q := (98264672 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_161, stored_162]
  norm_num
theorem modq_0_6_3 : modulus (pairing 0 6 3) ≤ modqVal 0 6 3 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 3) 0 = 101966 := by decide +kernel
  rw [modqVal, e, pairing_0_6_3]
  refine (modulus_le_of (q := (101966 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_163, stored_164]
  norm_num
theorem modq_0_6_4 : modulus (pairing 0 6 4) ≤ modqVal 0 6 4 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 4) 0 = 344328 := by decide +kernel
  rw [modqVal, e, pairing_0_6_4]
  refine (modulus_le_of (q := (344328 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_165, stored_166]
  norm_num
theorem modq_0_6_5 : modulus (pairing 0 6 5) ≤ modqVal 0 6 5 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 5) 0 = 49715 := by decide +kernel
  rw [modqVal, e, pairing_0_6_5]
  refine (modulus_le_of (q := (49715 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_167, stored_168]
  norm_num
theorem modq_0_7_0 : modulus (pairing 0 7 0) ≤ modqVal 0 7 0 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 0) 0 = 65526315087 := by decide +kernel
  rw [modqVal, e, pairing_0_7_0]
  refine (modulus_le_of (q := (65526315087 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_169, stored_170]
  norm_num
theorem modq_0_7_1 : modulus (pairing 0 7 1) ≤ modqVal 0 7 1 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 1) 0 = 33371179 := by decide +kernel
  rw [modqVal, e, pairing_0_7_1]
  refine (modulus_le_of (q := (33371179 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_171, stored_172]
  norm_num
theorem modq_0_7_2 : modulus (pairing 0 7 2) ≤ modqVal 0 7 2 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 2) 0 = 140680210 := by decide +kernel
  rw [modqVal, e, pairing_0_7_2]
  refine (modulus_le_of (q := (140680210 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_173, stored_174]
  norm_num
theorem modq_0_7_3 : modulus (pairing 0 7 3) ≤ modqVal 0 7 3 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 3) 0 = 343795 := by decide +kernel
  rw [modqVal, e, pairing_0_7_3]
  refine (modulus_le_of (q := (343795 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_175, stored_176]
  norm_num
theorem modq_0_7_4 : modulus (pairing 0 7 4) ≤ modqVal 0 7 4 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 4) 0 = 541416 := by decide +kernel
  rw [modqVal, e, pairing_0_7_4]
  refine (modulus_le_of (q := (541416 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_177, stored_178]
  norm_num
theorem modq_0_7_5 : modulus (pairing 0 7 5) ≤ modqVal 0 7 5 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 5) 0 = 157820 := by decide +kernel
  rw [modqVal, e, pairing_0_7_5]
  refine (modulus_le_of (q := (157820 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_179, stored_180]
  norm_num
theorem modq_0_8_0 : modulus (pairing 0 8 0) ≤ modqVal 0 8 0 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 0) 0 = 66766341791 := by decide +kernel
  rw [modqVal, e, pairing_0_8_0]
  refine (modulus_le_of (q := (66766341791 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_181, stored_182]
  norm_num
theorem modq_0_8_1 : modulus (pairing 0 8 1) ≤ modqVal 0 8 1 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 1) 0 = 36538238 := by decide +kernel
  rw [modqVal, e, pairing_0_8_1]
  refine (modulus_le_of (q := (36538238 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_183, stored_184]
  norm_num
theorem modq_0_8_2 : modulus (pairing 0 8 2) ≤ modqVal 0 8 2 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 2) 0 = 71280942 := by decide +kernel
  rw [modqVal, e, pairing_0_8_2]
  refine (modulus_le_of (q := (71280942 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_185, stored_186]
  norm_num
theorem modq_0_8_3 : modulus (pairing 0 8 3) ≤ modqVal 0 8 3 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 3) 0 = 154562 := by decide +kernel
  rw [modqVal, e, pairing_0_8_3]
  refine (modulus_le_of (q := (154562 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_187, stored_188]
  norm_num
theorem modq_0_8_4 : modulus (pairing 0 8 4) ≤ modqVal 0 8 4 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 4) 0 = 236714 := by decide +kernel
  rw [modqVal, e, pairing_0_8_4]
  refine (modulus_le_of (q := (236714 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_189, stored_190]
  norm_num
theorem modq_0_8_5 : modulus (pairing 0 8 5) ≤ modqVal 0 8 5 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 5) 0 = 43051 := by decide +kernel
  rw [modqVal, e, pairing_0_8_5]
  refine (modulus_le_of (q := (43051 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_191, stored_192]
  norm_num
theorem modq_0_9_0 : modulus (pairing 0 9 0) ≤ modqVal 0 9 0 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 0) 0 = 21475287760 := by decide +kernel
  rw [modqVal, e, pairing_0_9_0]
  refine (modulus_le_of (q := (21475287760 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_193, stored_194]
  norm_num
theorem modq_0_9_1 : modulus (pairing 0 9 1) ≤ modqVal 0 9 1 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 1) 0 = 10109272 := by decide +kernel
  rw [modqVal, e, pairing_0_9_1]
  refine (modulus_le_of (q := (10109272 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_195, stored_196]
  norm_num
theorem modq_0_9_2 : modulus (pairing 0 9 2) ≤ modqVal 0 9 2 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 2) 0 = 15990830 := by decide +kernel
  rw [modqVal, e, pairing_0_9_2]
  refine (modulus_le_of (q := (15990830 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_197, stored_198]
  norm_num
theorem modq_0_9_3 : modulus (pairing 0 9 3) ≤ modqVal 0 9 3 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 3) 0 = 50429 := by decide +kernel
  rw [modqVal, e, pairing_0_9_3]
  refine (modulus_le_of (q := (50429 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_199, stored_200]
  norm_num
theorem modq_0_9_4 : modulus (pairing 0 9 4) ≤ modqVal 0 9 4 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 4) 0 = 37305 := by decide +kernel
  rw [modqVal, e, pairing_0_9_4]
  refine (modulus_le_of (q := (37305 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_201, stored_202]
  norm_num
theorem modq_0_9_5 : modulus (pairing 0 9 5) ≤ modqVal 0 9 5 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 5) 0 = 2526 := by decide +kernel
  rw [modqVal, e, pairing_0_9_5]
  refine (modulus_le_of (q := (2526 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_203, stored_204]
  norm_num
theorem modq_0_10_0 : modulus (pairing 0 10 0) ≤ modqVal 0 10 0 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 0) 0 = 163308529 := by decide +kernel
  rw [modqVal, e, pairing_0_10_0]
  refine (modulus_le_of (q := (163308529 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_205, stored_206]
  norm_num
theorem modq_0_10_1 : modulus (pairing 0 10 1) ≤ modqVal 0 10 1 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 1) 0 = 65592 := by decide +kernel
  rw [modqVal, e, pairing_0_10_1]
  refine (modulus_le_of (q := (65592 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_207, stored_208]
  norm_num
theorem modq_0_10_2 : modulus (pairing 0 10 2) ≤ modqVal 0 10 2 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 2) 0 = 88777 := by decide +kernel
  rw [modqVal, e, pairing_0_10_2]
  refine (modulus_le_of (q := (88777 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_209, stored_210]
  norm_num
theorem modq_0_10_3 : modulus (pairing 0 10 3) ≤ modqVal 0 10 3 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 3) 0 = 1170 := by decide +kernel
  rw [modqVal, e, pairing_0_10_3]
  refine (modulus_le_of (q := (1170 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_211, stored_212]
  norm_num
theorem modq_0_10_4 : modulus (pairing 0 10 4) ≤ modqVal 0 10 4 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 4) 0 = 882 := by decide +kernel
  rw [modqVal, e, pairing_0_10_4]
  refine (modulus_le_of (q := (882 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_213, stored_214]
  norm_num
theorem modq_0_10_5 : modulus (pairing 0 10 5) ≤ modqVal 0 10 5 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 5) 0 = 148 := by decide +kernel
  rw [modqVal, e, pairing_0_10_5]
  refine (modulus_le_of (q := (148 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_215, stored_216]
  norm_num
theorem modq_0_11_0 : modulus (pairing 0 11 0) ≤ modqVal 0 11 0 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 0) 0 = 222134916 := by decide +kernel
  rw [modqVal, e, pairing_0_11_0]
  refine (modulus_le_of (q := (222134916 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_217, stored_218]
  norm_num
theorem modq_0_11_1 : modulus (pairing 0 11 1) ≤ modqVal 0 11 1 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 1) 0 = 51440 := by decide +kernel
  rw [modqVal, e, pairing_0_11_1]
  refine (modulus_le_of (q := (51440 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_219, stored_220]
  norm_num
theorem modq_0_11_2 : modulus (pairing 0 11 2) ≤ modqVal 0 11 2 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 2) 0 = 131162 := by decide +kernel
  rw [modqVal, e, pairing_0_11_2]
  refine (modulus_le_of (q := (131162 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_221, stored_222]
  norm_num
theorem modq_0_11_3 : modulus (pairing 0 11 3) ≤ modqVal 0 11 3 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 3) 0 = 1496 := by decide +kernel
  rw [modqVal, e, pairing_0_11_3]
  refine (modulus_le_of (q := (1496 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_223, stored_224]
  norm_num
theorem modq_0_11_4 : modulus (pairing 0 11 4) ≤ modqVal 0 11 4 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 4) 0 = 1044 := by decide +kernel
  rw [modqVal, e, pairing_0_11_4]
  refine (modulus_le_of (q := (1044 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_225, stored_226]
  norm_num
theorem modq_0_11_5 : modulus (pairing 0 11 5) ≤ modqVal 0 11 5 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 5) 0 = 172 := by decide +kernel
  rw [modqVal, e, pairing_0_11_5]
  refine (modulus_le_of (q := (172 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_227, stored_228]
  norm_num
theorem modq_0_12_0 : modulus (pairing 0 12 0) ≤ modqVal 0 12 0 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 0) 0 = 73097858 := by decide +kernel
  rw [modqVal, e, pairing_0_12_0]
  refine (modulus_le_of (q := (73097858 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_229, stored_230]
  norm_num
theorem modq_0_12_1 : modulus (pairing 0 12 1) ≤ modqVal 0 12 1 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 1) 0 = 7970 := by decide +kernel
  rw [modqVal, e, pairing_0_12_1]
  refine (modulus_le_of (q := (7970 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_231, stored_232]
  norm_num
theorem modq_0_12_2 : modulus (pairing 0 12 2) ≤ modqVal 0 12 2 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 2) 0 = 40527 := by decide +kernel
  rw [modqVal, e, pairing_0_12_2]
  refine (modulus_le_of (q := (40527 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_233, stored_234]
  norm_num
theorem modq_0_12_3 : modulus (pairing 0 12 3) ≤ modqVal 0 12 3 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 3) 0 = 453 := by decide +kernel
  rw [modqVal, e, pairing_0_12_3]
  refine (modulus_le_of (q := (453 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_235, stored_236]
  norm_num
theorem modq_0_12_4 : modulus (pairing 0 12 4) ≤ modqVal 0 12 4 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 4) 0 = 307 := by decide +kernel
  rw [modqVal, e, pairing_0_12_4]
  refine (modulus_le_of (q := (307 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_237, stored_238]
  norm_num
theorem modq_0_12_5 : modulus (pairing 0 12 5) ≤ modqVal 0 12 5 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 5) 0 = 45 := by decide +kernel
  rw [modqVal, e, pairing_0_12_5]
  refine (modulus_le_of (q := (45 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_239, stored_240]
  norm_num
theorem modq_1_0_0 : modulus (pairing 1 0 0) ≤ modqVal 1 0 0 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 0) 0 = 47682557466 := by decide +kernel
  rw [modqVal, e, pairing_1_0_0]
  refine (modulus_le_of (q := (47682557466 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_241, stored_242]
  norm_num
theorem modq_1_0_1 : modulus (pairing 1 0 1) ≤ modqVal 1 0 1 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 1) 0 = 105469285 := by decide +kernel
  rw [modqVal, e, pairing_1_0_1]
  refine (modulus_le_of (q := (105469285 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_243, stored_244]
  norm_num
theorem modq_1_0_2 : modulus (pairing 1 0 2) ≤ modqVal 1 0 2 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 2) 0 = 49318474 := by decide +kernel
  rw [modqVal, e, pairing_1_0_2]
  refine (modulus_le_of (q := (49318474 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_245, stored_246]
  norm_num
theorem modq_1_0_3 : modulus (pairing 1 0 3) ≤ modqVal 1 0 3 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 3) 0 = 545450 := by decide +kernel
  rw [modqVal, e, pairing_1_0_3]
  refine (modulus_le_of (q := (545450 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_247, stored_248]
  norm_num
theorem modq_1_0_4 : modulus (pairing 1 0 4) ≤ modqVal 1 0 4 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 4) 0 = 545261 := by decide +kernel
  rw [modqVal, e, pairing_1_0_4]
  refine (modulus_le_of (q := (545261 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_249, stored_250]
  norm_num
theorem modq_1_0_5 : modulus (pairing 1 0 5) ≤ modqVal 1 0 5 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 5) 0 = 145243 := by decide +kernel
  rw [modqVal, e, pairing_1_0_5]
  refine (modulus_le_of (q := (145243 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_251, stored_252]
  norm_num
theorem modq_1_1_0 : modulus (pairing 1 1 0) ≤ modqVal 1 1 0 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 0) 0 = 1344501443498 := by decide +kernel
  rw [modqVal, e, pairing_1_1_0]
  refine (modulus_le_of (q := (1344501443498 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_253, stored_254]
  norm_num
theorem modq_1_1_1 : modulus (pairing 1 1 1) ≤ modqVal 1 1 1 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 1) 0 = 175167670 := by decide +kernel
  rw [modqVal, e, pairing_1_1_1]
  refine (modulus_le_of (q := (175167670 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_255, stored_256]
  norm_num
theorem modq_1_1_2 : modulus (pairing 1 1 2) ≤ modqVal 1 1 2 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 2) 0 = 65400026 := by decide +kernel
  rw [modqVal, e, pairing_1_1_2]
  refine (modulus_le_of (q := (65400026 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_257, stored_258]
  norm_num
theorem modq_1_1_3 : modulus (pairing 1 1 3) ≤ modqVal 1 1 3 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 3) 0 = 644413 := by decide +kernel
  rw [modqVal, e, pairing_1_1_3]
  refine (modulus_le_of (q := (644413 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_259, stored_260]
  norm_num
theorem modq_1_1_4 : modulus (pairing 1 1 4) ≤ modqVal 1 1 4 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 4) 0 = 517457 := by decide +kernel
  rw [modqVal, e, pairing_1_1_4]
  refine (modulus_le_of (q := (517457 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_261, stored_262]
  norm_num
theorem modq_1_1_5 : modulus (pairing 1 1 5) ≤ modqVal 1 1 5 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 5) 0 = 109863 := by decide +kernel
  rw [modqVal, e, pairing_1_1_5]
  refine (modulus_le_of (q := (109863 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_263, stored_264]
  norm_num
theorem modq_1_2_0 : modulus (pairing 1 2 0) ≤ modqVal 1 2 0 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 0) 0 = 1672548374675637 := by decide +kernel
  rw [modqVal, e, pairing_1_2_0]
  refine (modulus_le_of (q := (1672548374675637 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_265, stored_266]
  norm_num
theorem modq_1_2_1 : modulus (pairing 1 2 1) ≤ modqVal 1 2 1 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 1) 0 = 206672394 := by decide +kernel
  rw [modqVal, e, pairing_1_2_1]
  refine (modulus_le_of (q := (206672394 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_267, stored_268]
  norm_num
theorem modq_1_2_2 : modulus (pairing 1 2 2) ≤ modqVal 1 2 2 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 2) 0 = 86312201 := by decide +kernel
  rw [modqVal, e, pairing_1_2_2]
  refine (modulus_le_of (q := (86312201 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_269, stored_270]
  norm_num
theorem modq_1_2_3 : modulus (pairing 1 2 3) ≤ modqVal 1 2 3 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 3) 0 = 549711 := by decide +kernel
  rw [modqVal, e, pairing_1_2_3]
  refine (modulus_le_of (q := (549711 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_271, stored_272]
  norm_num
theorem modq_1_2_4 : modulus (pairing 1 2 4) ≤ modqVal 1 2 4 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 4) 0 = 339608 := by decide +kernel
  rw [modqVal, e, pairing_1_2_4]
  refine (modulus_le_of (q := (339608 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_273, stored_274]
  norm_num
theorem modq_1_2_5 : modulus (pairing 1 2 5) ≤ modqVal 1 2 5 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 5) 0 = 53079 := by decide +kernel
  rw [modqVal, e, pairing_1_2_5]
  refine (modulus_le_of (q := (53079 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_275, stored_276]
  norm_num
theorem modq_1_3_0 : modulus (pairing 1 3 0) ≤ modqVal 1 3 0 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 0) 0 = 3548659192011 := by decide +kernel
  rw [modqVal, e, pairing_1_3_0]
  refine (modulus_le_of (q := (3548659192011 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_277, stored_278]
  norm_num
theorem modq_1_3_1 : modulus (pairing 1 3 1) ≤ modqVal 1 3 1 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 1) 0 = 1721458 := by decide +kernel
  rw [modqVal, e, pairing_1_3_1]
  refine (modulus_le_of (q := (1721458 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_279, stored_280]
  norm_num
theorem modq_1_3_2 : modulus (pairing 1 3 2) ≤ modqVal 1 3 2 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 2) 0 = 526906 := by decide +kernel
  rw [modqVal, e, pairing_1_3_2]
  refine (modulus_le_of (q := (526906 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_281, stored_282]
  norm_num
theorem modq_1_3_3 : modulus (pairing 1 3 3) ≤ modqVal 1 3 3 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 3) 0 = 5978 := by decide +kernel
  rw [modqVal, e, pairing_1_3_3]
  refine (modulus_le_of (q := (5978 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_283, stored_284]
  norm_num
theorem modq_1_3_4 : modulus (pairing 1 3 4) ≤ modqVal 1 3 4 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 4) 0 = 5034 := by decide +kernel
  rw [modqVal, e, pairing_1_3_4]
  refine (modulus_le_of (q := (5034 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_285, stored_286]
  norm_num
theorem modq_1_3_5 : modulus (pairing 1 3 5) ≤ modqVal 1 3 5 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 5) 0 = 775 := by decide +kernel
  rw [modqVal, e, pairing_1_3_5]
  refine (modulus_le_of (q := (775 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_287, stored_288]
  norm_num
theorem modq_1_4_0 : modulus (pairing 1 4 0) ≤ modqVal 1 4 0 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 0) 0 = 20082018455020 := by decide +kernel
  rw [modqVal, e, pairing_1_4_0]
  refine (modulus_le_of (q := (20082018455020 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_289, stored_290]
  norm_num
theorem modq_1_4_1 : modulus (pairing 1 4 1) ≤ modqVal 1 4 1 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 1) 0 = 1156878 := by decide +kernel
  rw [modqVal, e, pairing_1_4_1]
  refine (modulus_le_of (q := (1156878 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_291, stored_292]
  norm_num
theorem modq_1_4_2 : modulus (pairing 1 4 2) ≤ modqVal 1 4 2 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 2) 0 = 379737 := by decide +kernel
  rw [modqVal, e, pairing_1_4_2]
  refine (modulus_le_of (q := (379737 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_293, stored_294]
  norm_num
theorem modq_1_4_3 : modulus (pairing 1 4 3) ≤ modqVal 1 4 3 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 3) 0 = 2710 := by decide +kernel
  rw [modqVal, e, pairing_1_4_3]
  refine (modulus_le_of (q := (2710 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_295, stored_296]
  norm_num
theorem modq_1_4_4 : modulus (pairing 1 4 4) ≤ modqVal 1 4 4 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 4) 0 = 2546 := by decide +kernel
  rw [modqVal, e, pairing_1_4_4]
  refine (modulus_le_of (q := (2546 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_297, stored_298]
  norm_num
theorem modq_1_4_5 : modulus (pairing 1 4 5) ≤ modqVal 1 4 5 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 5) 0 = 411 := by decide +kernel
  rw [modqVal, e, pairing_1_4_5]
  refine (modulus_le_of (q := (411 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_299, stored_300]
  norm_num
theorem modq_1_5_0 : modulus (pairing 1 5 0) ≤ modqVal 1 5 0 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 0) 0 = 10522356519302 := by decide +kernel
  rw [modqVal, e, pairing_1_5_0]
  refine (modulus_le_of (q := (10522356519302 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_301, stored_302]
  norm_num
theorem modq_1_5_1 : modulus (pairing 1 5 1) ≤ modqVal 1 5 1 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 1) 0 = 456609 := by decide +kernel
  rw [modqVal, e, pairing_1_5_1]
  refine (modulus_le_of (q := (456609 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_303, stored_304]
  norm_num
theorem modq_1_5_2 : modulus (pairing 1 5 2) ≤ modqVal 1 5 2 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 2) 0 = 161318 := by decide +kernel
  rw [modqVal, e, pairing_1_5_2]
  refine (modulus_le_of (q := (161318 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_305, stored_306]
  norm_num
theorem modq_1_5_3 : modulus (pairing 1 5 3) ≤ modqVal 1 5 3 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 3) 0 = 300 := by decide +kernel
  rw [modqVal, e, pairing_1_5_3]
  refine (modulus_le_of (q := (300 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_307, stored_308]
  norm_num
theorem modq_1_5_4 : modulus (pairing 1 5 4) ≤ modqVal 1 5 4 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 4) 0 = 20 := by decide +kernel
  rw [modqVal, e, pairing_1_5_4]
  refine (modulus_le_of (q := (20 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_309, stored_310]
  norm_num
theorem modq_1_5_5 : modulus (pairing 1 5 5) ≤ modqVal 1 5 5 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 5) 0 = 44 := by decide +kernel
  rw [modqVal, e, pairing_1_5_5]
  refine (modulus_le_of (q := (44 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_311, stored_312]
  norm_num
theorem modq_1_6_0 : modulus (pairing 1 6 0) ≤ modqVal 1 6 0 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 0) 0 = 43733421858 := by decide +kernel
  rw [modqVal, e, pairing_1_6_0]
  refine (modulus_le_of (q := (43733421858 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_313, stored_314]
  norm_num
theorem modq_1_6_1 : modulus (pairing 1 6 1) ≤ modqVal 1 6 1 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 1) 0 = 145082077 := by decide +kernel
  rw [modqVal, e, pairing_1_6_1]
  refine (modulus_le_of (q := (145082077 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_315, stored_316]
  norm_num
theorem modq_1_6_2 : modulus (pairing 1 6 2) ≤ modqVal 1 6 2 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 2) 0 = 222589996 := by decide +kernel
  rw [modqVal, e, pairing_1_6_2]
  refine (modulus_le_of (q := (222589996 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_317, stored_318]
  norm_num
theorem modq_1_6_3 : modulus (pairing 1 6 3) ≤ modqVal 1 6 3 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 3) 0 = 368628 := by decide +kernel
  rw [modqVal, e, pairing_1_6_3]
  refine (modulus_le_of (q := (368628 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_319, stored_320]
  norm_num
theorem modq_1_6_4 : modulus (pairing 1 6 4) ≤ modqVal 1 6 4 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 4) 0 = 523568 := by decide +kernel
  rw [modqVal, e, pairing_1_6_4]
  refine (modulus_le_of (q := (523568 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_321, stored_322]
  norm_num
theorem modq_1_6_5 : modulus (pairing 1 6 5) ≤ modqVal 1 6 5 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 5) 0 = 427199 := by decide +kernel
  rw [modqVal, e, pairing_1_6_5]
  refine (modulus_le_of (q := (427199 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_323, stored_324]
  norm_num
theorem modq_1_7_0 : modulus (pairing 1 7 0) ≤ modqVal 1 7 0 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 0) 0 = 65519334699 := by decide +kernel
  rw [modqVal, e, pairing_1_7_0]
  refine (modulus_le_of (q := (65519334699 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_325, stored_326]
  norm_num
theorem modq_1_7_1 : modulus (pairing 1 7 1) ≤ modqVal 1 7 1 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 1) 0 = 109106873 := by decide +kernel
  rw [modqVal, e, pairing_1_7_1]
  refine (modulus_le_of (q := (109106873 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_327, stored_328]
  norm_num
theorem modq_1_7_2 : modulus (pairing 1 7 2) ≤ modqVal 1 7 2 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 2) 0 = 92886230 := by decide +kernel
  rw [modqVal, e, pairing_1_7_2]
  refine (modulus_le_of (q := (92886230 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_329, stored_330]
  norm_num
theorem modq_1_7_3 : modulus (pairing 1 7 3) ≤ modqVal 1 7 3 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 3) 0 = 638252 := by decide +kernel
  rw [modqVal, e, pairing_1_7_3]
  refine (modulus_le_of (q := (638252 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_331, stored_332]
  norm_num
theorem modq_1_7_4 : modulus (pairing 1 7 4) ≤ modqVal 1 7 4 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 4) 0 = 533996 := by decide +kernel
  rw [modqVal, e, pairing_1_7_4]
  refine (modulus_le_of (q := (533996 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_333, stored_334]
  norm_num
theorem modq_1_7_5 : modulus (pairing 1 7 5) ≤ modqVal 1 7 5 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 5) 0 = 217104 := by decide +kernel
  rw [modqVal, e, pairing_1_7_5]
  refine (modulus_le_of (q := (217104 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_335, stored_336]
  norm_num
theorem modq_1_8_0 : modulus (pairing 1 8 0) ≤ modqVal 1 8 0 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 0) 0 = 66764175978 := by decide +kernel
  rw [modqVal, e, pairing_1_8_0]
  refine (modulus_le_of (q := (66764175978 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_337, stored_338]
  norm_num
theorem modq_1_8_1 : modulus (pairing 1 8 1) ≤ modqVal 1 8 1 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 1) 0 = 127195932 := by decide +kernel
  rw [modqVal, e, pairing_1_8_1]
  refine (modulus_le_of (q := (127195932 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_339, stored_340]
  norm_num
theorem modq_1_8_2 : modulus (pairing 1 8 2) ≤ modqVal 1 8 2 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 2) 0 = 60203244 := by decide +kernel
  rw [modqVal, e, pairing_1_8_2]
  refine (modulus_le_of (q := (60203244 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_341, stored_342]
  norm_num
theorem modq_1_8_3 : modulus (pairing 1 8 3) ≤ modqVal 1 8 3 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 3) 0 = 368550 := by decide +kernel
  rw [modqVal, e, pairing_1_8_3]
  refine (modulus_le_of (q := (368550 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_343, stored_344]
  norm_num
theorem modq_1_8_4 : modulus (pairing 1 8 4) ≤ modqVal 1 8 4 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 4) 0 = 424516 := by decide +kernel
  rw [modqVal, e, pairing_1_8_4]
  refine (modulus_le_of (q := (424516 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_345, stored_346]
  norm_num
theorem modq_1_8_5 : modulus (pairing 1 8 5) ≤ modqVal 1 8 5 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 5) 0 = 25220 := by decide +kernel
  rw [modqVal, e, pairing_1_8_5]
  refine (modulus_le_of (q := (25220 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_347, stored_348]
  norm_num
theorem modq_1_9_0 : modulus (pairing 1 9 0) ≤ modqVal 1 9 0 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 0) 0 = 21475096170 := by decide +kernel
  rw [modqVal, e, pairing_1_9_0]
  refine (modulus_le_of (q := (21475096170 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_349, stored_350]
  norm_num
theorem modq_1_9_1 : modulus (pairing 1 9 1) ≤ modqVal 1 9 1 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 1) 0 = 26823679 := by decide +kernel
  rw [modqVal, e, pairing_1_9_1]
  refine (modulus_le_of (q := (26823679 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_351, stored_352]
  norm_num
theorem modq_1_9_2 : modulus (pairing 1 9 2) ≤ modqVal 1 9 2 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 2) 0 = 15988312 := by decide +kernel
  rw [modqVal, e, pairing_1_9_2]
  refine (modulus_le_of (q := (15988312 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_353, stored_354]
  norm_num
theorem modq_1_9_3 : modulus (pairing 1 9 3) ≤ modqVal 1 9 3 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 3) 0 = 101420 := by decide +kernel
  rw [modqVal, e, pairing_1_9_3]
  refine (modulus_le_of (q := (101420 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_355, stored_356]
  norm_num
theorem modq_1_9_4 : modulus (pairing 1 9 4) ≤ modqVal 1 9 4 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 4) 0 = 81738 := by decide +kernel
  rw [modqVal, e, pairing_1_9_4]
  refine (modulus_le_of (q := (81738 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_357, stored_358]
  norm_num
theorem modq_1_9_5 : modulus (pairing 1 9 5) ≤ modqVal 1 9 5 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 5) 0 = 2526 := by decide +kernel
  rw [modqVal, e, pairing_1_9_5]
  refine (modulus_le_of (q := (2526 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_359, stored_360]
  norm_num
theorem modq_1_10_0 : modulus (pairing 1 10 0) ≤ modqVal 1 10 0 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 0) 0 = 25649567 := by decide +kernel
  rw [modqVal, e, pairing_1_10_0]
  refine (modulus_le_of (q := (25649567 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_361, stored_362]
  norm_num
theorem modq_1_10_1 : modulus (pairing 1 10 1) ≤ modqVal 1 10 1 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 1) 0 = 342572 := by decide +kernel
  rw [modqVal, e, pairing_1_10_1]
  refine (modulus_le_of (q := (342572 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_363, stored_364]
  norm_num
theorem modq_1_10_2 : modulus (pairing 1 10 2) ≤ modqVal 1 10 2 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 2) 0 = 158301 := by decide +kernel
  rw [modqVal, e, pairing_1_10_2]
  refine (modulus_le_of (q := (158301 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_365, stored_366]
  norm_num
theorem modq_1_10_3 : modulus (pairing 1 10 3) ≤ modqVal 1 10 3 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 3) 0 = 1170 := by decide +kernel
  rw [modqVal, e, pairing_1_10_3]
  refine (modulus_le_of (q := (1170 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_367, stored_368]
  norm_num
theorem modq_1_10_4 : modulus (pairing 1 10 4) ≤ modqVal 1 10 4 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 4) 0 = 1496 := by decide +kernel
  rw [modqVal, e, pairing_1_10_4]
  refine (modulus_le_of (q := (1496 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_369, stored_370]
  norm_num
theorem modq_1_10_5 : modulus (pairing 1 10 5) ≤ modqVal 1 10 5 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 5) 0 = 453 := by decide +kernel
  rw [modqVal, e, pairing_1_10_5]
  refine (modulus_le_of (q := (453 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_371, stored_372]
  norm_num
theorem modq_1_11_0 : modulus (pairing 1 11 0) ≤ modqVal 1 11 0 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 0) 0 = 11560307 := by decide +kernel
  rw [modqVal, e, pairing_1_11_0]
  refine (modulus_le_of (q := (11560307 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_373, stored_374]
  norm_num
theorem modq_1_11_1 : modulus (pairing 1 11 1) ≤ modqVal 1 11 1 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 1) 0 = 74183 := by decide +kernel
  rw [modqVal, e, pairing_1_11_1]
  refine (modulus_le_of (q := (74183 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_375, stored_376]
  norm_num
theorem modq_1_11_2 : modulus (pairing 1 11 2) ≤ modqVal 1 11 2 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 2) 0 = 57218 := by decide +kernel
  rw [modqVal, e, pairing_1_11_2]
  refine (modulus_le_of (q := (57218 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_377, stored_378]
  norm_num
theorem modq_1_11_3 : modulus (pairing 1 11 3) ≤ modqVal 1 11 3 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 3) 0 = 882 := by decide +kernel
  rw [modqVal, e, pairing_1_11_3]
  refine (modulus_le_of (q := (882 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_379, stored_380]
  norm_num
theorem modq_1_11_4 : modulus (pairing 1 11 4) ≤ modqVal 1 11 4 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 4) 0 = 1044 := by decide +kernel
  rw [modqVal, e, pairing_1_11_4]
  refine (modulus_le_of (q := (1044 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_381, stored_382]
  norm_num
theorem modq_1_11_5 : modulus (pairing 1 11 5) ≤ modqVal 1 11 5 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 5) 0 = 307 := by decide +kernel
  rw [modqVal, e, pairing_1_11_5]
  refine (modulus_le_of (q := (307 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_383, stored_384]
  norm_num
theorem modq_1_12_0 : modulus (pairing 1 12 0) ≤ modqVal 1 12 0 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 0) 0 = 17752085 := by decide +kernel
  rw [modqVal, e, pairing_1_12_0]
  refine (modulus_le_of (q := (17752085 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_385, stored_386]
  norm_num
theorem modq_1_12_1 : modulus (pairing 1 12 1) ≤ modqVal 1 12 1 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 1) 0 = 96258 := by decide +kernel
  rw [modqVal, e, pairing_1_12_1]
  refine (modulus_le_of (q := (96258 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_387, stored_388]
  norm_num
theorem modq_1_12_2 : modulus (pairing 1 12 2) ≤ modqVal 1 12 2 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 2) 0 = 30640 := by decide +kernel
  rw [modqVal, e, pairing_1_12_2]
  refine (modulus_le_of (q := (30640 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_389, stored_390]
  norm_num
theorem modq_1_12_3 : modulus (pairing 1 12 3) ≤ modqVal 1 12 3 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 3) 0 = 148 := by decide +kernel
  rw [modqVal, e, pairing_1_12_3]
  refine (modulus_le_of (q := (148 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_391, stored_392]
  norm_num
theorem modq_1_12_4 : modulus (pairing 1 12 4) ≤ modqVal 1 12 4 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 4) 0 = 172 := by decide +kernel
  rw [modqVal, e, pairing_1_12_4]
  refine (modulus_le_of (q := (172 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_393, stored_394]
  norm_num
theorem modq_1_12_5 : modulus (pairing 1 12 5) ≤ modqVal 1 12 5 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 5) 0 = 45 := by decide +kernel
  rw [modqVal, e, pairing_1_12_5]
  refine (modulus_le_of (q := (45 + 1) / 10 ^ 20) (by norm_num) ?_).trans (by norm_num)
  simp only [stored_395, stored_396]
  norm_num

theorem modqv_0_0_0 : modqVal 0 0 0 = (47682557918 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 0) 0 = 47682557918 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_0_1 : modqVal 0 0 1 = (133083311782 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 1) 0 = 133083311782 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_0_2 : modqVal 0 0 2 = (41025470235 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 2) 0 = 41025470235 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_0_3 : modqVal 0 0 3 = (1477280548 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 3) 0 = 1477280548 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_0_4 : modqVal 0 0 4 = (891023865 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 4) 0 = 891023865 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_0_5 : modqVal 0 0 5 = (137282757 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 0 + 5) 0 = 137282757 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_1_0 : modqVal 0 1 0 = (1308036073988 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 0) 0 = 1308036073988 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_1_1 : modqVal 0 1 1 = (1372238146 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 1) 0 = 1372238146 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_1_2 : modqVal 0 1 2 = (568277315 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 2) 0 = 568277315 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_1_3 : modqVal 0 1 3 = (15752861 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 3) 0 = 15752861 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_1_4 : modqVal 0 1 4 = (9976555 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 4) 0 = 9976555 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_1_5 : modqVal 0 1 5 = (1254971 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 1 + 5) 0 = 1254971 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_2_0 : modqVal 0 2 0 = (1672513827563416 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 0) 0 = 1672513827563416 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_2_1 : modqVal 0 2 1 = (882090863 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 1) 0 = 882090863 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_2_2 : modqVal 0 2 2 = (330877600 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 2) 0 = 330877600 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_2_3 : modqVal 0 2 3 = (9968766 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 3) 0 = 9968766 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_2_4 : modqVal 0 2 4 = (6190202 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 4) 0 = 6190202 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_2_5 : modqVal 0 2 5 = (839624 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 2 + 5) 0 = 839624 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_3_0 : modqVal 0 3 0 = (3548553202680 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 0) 0 = 3548553202680 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_3_1 : modqVal 0 3 1 = (5148701 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 1) 0 = 5148701 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_3_2 : modqVal 0 3 2 = (1541416 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 2) 0 = 1541416 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_3_3 : modqVal 0 3 3 = (57080 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 3) 0 = 57080 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_3_4 : modqVal 0 3 4 = (35866 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 4) 0 = 35866 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_3_5 : modqVal 0 3 5 = (5854 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 3 + 5) 0 = 5854 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_4_0 : modqVal 0 4 0 = (20081463839796 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 0) 0 = 20081463839796 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_4_1 : modqVal 0 4 1 = (7281702 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 1) 0 = 7281702 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_4_2 : modqVal 0 4 2 = (2216376 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 2) 0 = 2216376 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_4_3 : modqVal 0 4 3 = (80693 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 3) 0 = 80693 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_4_4 : modqVal 0 4 4 = (49462 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 4) 0 = 49462 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_4_5 : modqVal 0 4 5 = (7945 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 4 + 5) 0 = 7945 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_5_0 : modqVal 0 5 0 = (10522210786306 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 0) 0 = 10522210786306 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_5_1 : modqVal 0 5 1 = (2408881 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 1) 0 = 2408881 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_5_2 : modqVal 0 5 2 = (763034 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 2) 0 = 763034 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_5_3 : modqVal 0 5 3 = (26704 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 3) 0 = 26704 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_5_4 : modqVal 0 5 4 = (16201 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 4) 0 = 16201 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_5_5 : modqVal 0 5 5 = (2548 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 5 + 5) 0 = 2548 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_6_0 : modqVal 0 6 0 = (43746294281 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 0) 0 = 43746294281 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_6_1 : modqVal 0 6 1 = (51465230 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 1) 0 = 51465230 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_6_2 : modqVal 0 6 2 = (98264672 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 2) 0 = 98264672 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_6_3 : modqVal 0 6 3 = (101966 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 3) 0 = 101966 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_6_4 : modqVal 0 6 4 = (344328 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 4) 0 = 344328 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_6_5 : modqVal 0 6 5 = (49715 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 6 + 5) 0 = 49715 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_7_0 : modqVal 0 7 0 = (65526315087 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 0) 0 = 65526315087 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_7_1 : modqVal 0 7 1 = (33371179 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 1) 0 = 33371179 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_7_2 : modqVal 0 7 2 = (140680210 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 2) 0 = 140680210 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_7_3 : modqVal 0 7 3 = (343795 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 3) 0 = 343795 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_7_4 : modqVal 0 7 4 = (541416 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 4) 0 = 541416 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_7_5 : modqVal 0 7 5 = (157820 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 7 + 5) 0 = 157820 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_8_0 : modqVal 0 8 0 = (66766341791 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 0) 0 = 66766341791 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_8_1 : modqVal 0 8 1 = (36538238 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 1) 0 = 36538238 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_8_2 : modqVal 0 8 2 = (71280942 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 2) 0 = 71280942 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_8_3 : modqVal 0 8 3 = (154562 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 3) 0 = 154562 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_8_4 : modqVal 0 8 4 = (236714 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 4) 0 = 236714 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_8_5 : modqVal 0 8 5 = (43051 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 8 + 5) 0 = 43051 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_9_0 : modqVal 0 9 0 = (21475287760 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 0) 0 = 21475287760 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_9_1 : modqVal 0 9 1 = (10109272 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 1) 0 = 10109272 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_9_2 : modqVal 0 9 2 = (15990830 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 2) 0 = 15990830 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_9_3 : modqVal 0 9 3 = (50429 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 3) 0 = 50429 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_9_4 : modqVal 0 9 4 = (37305 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 4) 0 = 37305 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_9_5 : modqVal 0 9 5 = (2526 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 9 + 5) 0 = 2526 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_10_0 : modqVal 0 10 0 = (163308529 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 0) 0 = 163308529 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_10_1 : modqVal 0 10 1 = (65592 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 1) 0 = 65592 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_10_2 : modqVal 0 10 2 = (88777 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 2) 0 = 88777 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_10_3 : modqVal 0 10 3 = (1170 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 3) 0 = 1170 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_10_4 : modqVal 0 10 4 = (882 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 4) 0 = 882 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_10_5 : modqVal 0 10 5 = (148 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 10 + 5) 0 = 148 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_11_0 : modqVal 0 11 0 = (222134916 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 0) 0 = 222134916 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_11_1 : modqVal 0 11 1 = (51440 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 1) 0 = 51440 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_11_2 : modqVal 0 11 2 = (131162 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 2) 0 = 131162 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_11_3 : modqVal 0 11 3 = (1496 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 3) 0 = 1496 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_11_4 : modqVal 0 11 4 = (1044 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 4) 0 = 1044 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_11_5 : modqVal 0 11 5 = (172 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 11 + 5) 0 = 172 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_12_0 : modqVal 0 12 0 = (73097858 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 0) 0 = 73097858 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_12_1 : modqVal 0 12 1 = (7970 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 1) 0 = 7970 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_12_2 : modqVal 0 12 2 = (40527 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 2) 0 = 40527 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_12_3 : modqVal 0 12 3 = (453 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 3) 0 = 453 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_12_4 : modqVal 0 12 4 = (307 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 4) 0 = 307 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_0_12_5 : modqVal 0 12 5 = (45 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 0 + 6 * 12 + 5) 0 = 45 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_0_0 : modqVal 1 0 0 = (47682557466 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 0) 0 = 47682557466 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_0_1 : modqVal 1 0 1 = (105469285 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 1) 0 = 105469285 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_0_2 : modqVal 1 0 2 = (49318474 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 2) 0 = 49318474 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_0_3 : modqVal 1 0 3 = (545450 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 3) 0 = 545450 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_0_4 : modqVal 1 0 4 = (545261 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 4) 0 = 545261 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_0_5 : modqVal 1 0 5 = (145243 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 0 + 5) 0 = 145243 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_1_0 : modqVal 1 1 0 = (1344501443498 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 0) 0 = 1344501443498 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_1_1 : modqVal 1 1 1 = (175167670 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 1) 0 = 175167670 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_1_2 : modqVal 1 1 2 = (65400026 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 2) 0 = 65400026 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_1_3 : modqVal 1 1 3 = (644413 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 3) 0 = 644413 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_1_4 : modqVal 1 1 4 = (517457 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 4) 0 = 517457 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_1_5 : modqVal 1 1 5 = (109863 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 1 + 5) 0 = 109863 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_2_0 : modqVal 1 2 0 = (1672548374675637 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 0) 0 = 1672548374675637 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_2_1 : modqVal 1 2 1 = (206672394 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 1) 0 = 206672394 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_2_2 : modqVal 1 2 2 = (86312201 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 2) 0 = 86312201 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_2_3 : modqVal 1 2 3 = (549711 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 3) 0 = 549711 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_2_4 : modqVal 1 2 4 = (339608 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 4) 0 = 339608 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_2_5 : modqVal 1 2 5 = (53079 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 2 + 5) 0 = 53079 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_3_0 : modqVal 1 3 0 = (3548659192011 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 0) 0 = 3548659192011 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_3_1 : modqVal 1 3 1 = (1721458 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 1) 0 = 1721458 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_3_2 : modqVal 1 3 2 = (526906 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 2) 0 = 526906 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_3_3 : modqVal 1 3 3 = (5978 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 3) 0 = 5978 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_3_4 : modqVal 1 3 4 = (5034 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 4) 0 = 5034 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_3_5 : modqVal 1 3 5 = (775 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 3 + 5) 0 = 775 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_4_0 : modqVal 1 4 0 = (20082018455020 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 0) 0 = 20082018455020 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_4_1 : modqVal 1 4 1 = (1156878 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 1) 0 = 1156878 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_4_2 : modqVal 1 4 2 = (379737 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 2) 0 = 379737 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_4_3 : modqVal 1 4 3 = (2710 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 3) 0 = 2710 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_4_4 : modqVal 1 4 4 = (2546 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 4) 0 = 2546 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_4_5 : modqVal 1 4 5 = (411 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 4 + 5) 0 = 411 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_5_0 : modqVal 1 5 0 = (10522356519302 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 0) 0 = 10522356519302 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_5_1 : modqVal 1 5 1 = (456609 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 1) 0 = 456609 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_5_2 : modqVal 1 5 2 = (161318 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 2) 0 = 161318 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_5_3 : modqVal 1 5 3 = (300 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 3) 0 = 300 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_5_4 : modqVal 1 5 4 = (20 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 4) 0 = 20 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_5_5 : modqVal 1 5 5 = (44 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 5 + 5) 0 = 44 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_6_0 : modqVal 1 6 0 = (43733421858 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 0) 0 = 43733421858 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_6_1 : modqVal 1 6 1 = (145082077 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 1) 0 = 145082077 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_6_2 : modqVal 1 6 2 = (222589996 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 2) 0 = 222589996 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_6_3 : modqVal 1 6 3 = (368628 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 3) 0 = 368628 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_6_4 : modqVal 1 6 4 = (523568 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 4) 0 = 523568 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_6_5 : modqVal 1 6 5 = (427199 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 6 + 5) 0 = 427199 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_7_0 : modqVal 1 7 0 = (65519334699 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 0) 0 = 65519334699 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_7_1 : modqVal 1 7 1 = (109106873 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 1) 0 = 109106873 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_7_2 : modqVal 1 7 2 = (92886230 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 2) 0 = 92886230 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_7_3 : modqVal 1 7 3 = (638252 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 3) 0 = 638252 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_7_4 : modqVal 1 7 4 = (533996 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 4) 0 = 533996 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_7_5 : modqVal 1 7 5 = (217104 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 7 + 5) 0 = 217104 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_8_0 : modqVal 1 8 0 = (66764175978 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 0) 0 = 66764175978 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_8_1 : modqVal 1 8 1 = (127195932 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 1) 0 = 127195932 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_8_2 : modqVal 1 8 2 = (60203244 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 2) 0 = 60203244 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_8_3 : modqVal 1 8 3 = (368550 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 3) 0 = 368550 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_8_4 : modqVal 1 8 4 = (424516 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 4) 0 = 424516 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_8_5 : modqVal 1 8 5 = (25220 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 8 + 5) 0 = 25220 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_9_0 : modqVal 1 9 0 = (21475096170 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 0) 0 = 21475096170 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_9_1 : modqVal 1 9 1 = (26823679 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 1) 0 = 26823679 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_9_2 : modqVal 1 9 2 = (15988312 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 2) 0 = 15988312 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_9_3 : modqVal 1 9 3 = (101420 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 3) 0 = 101420 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_9_4 : modqVal 1 9 4 = (81738 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 4) 0 = 81738 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_9_5 : modqVal 1 9 5 = (2526 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 9 + 5) 0 = 2526 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_10_0 : modqVal 1 10 0 = (25649567 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 0) 0 = 25649567 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_10_1 : modqVal 1 10 1 = (342572 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 1) 0 = 342572 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_10_2 : modqVal 1 10 2 = (158301 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 2) 0 = 158301 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_10_3 : modqVal 1 10 3 = (1170 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 3) 0 = 1170 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_10_4 : modqVal 1 10 4 = (1496 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 4) 0 = 1496 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_10_5 : modqVal 1 10 5 = (453 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 10 + 5) 0 = 453 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_11_0 : modqVal 1 11 0 = (11560307 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 0) 0 = 11560307 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_11_1 : modqVal 1 11 1 = (74183 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 1) 0 = 74183 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_11_2 : modqVal 1 11 2 = (57218 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 2) 0 = 57218 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_11_3 : modqVal 1 11 3 = (882 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 3) 0 = 882 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_11_4 : modqVal 1 11 4 = (1044 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 4) 0 = 1044 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_11_5 : modqVal 1 11 5 = (307 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 11 + 5) 0 = 307 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_12_0 : modqVal 1 12 0 = (17752085 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 0) 0 = 17752085 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_12_1 : modqVal 1 12 1 = (96258 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 1) 0 = 96258 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_12_2 : modqVal 1 12 2 = (30640 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 2) 0 = 30640 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_12_3 : modqVal 1 12 3 = (148 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 3) 0 = 148 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_12_4 : modqVal 1 12 4 = (172 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 4) 0 = 172 := by decide +kernel
  rw [modqVal, e]; norm_num
theorem modqv_1_12_5 : modqVal 1 12 5 = (45 + 2) / 10 ^ 20 := by
  have e : modqN.getD (78 * 1 + 6 * 12 + 5) 0 = 45 := by decide +kernel
  rw [modqVal, e]; norm_num

def polyQ (S D : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    let coeff := if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else modqVal k i j
    let err := (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
      0.00000001 * rr k i * vv (1 - k) j) * up + 1 / 10 ^ 135
    (coeff + err) * mon S D i * mon S D j

theorem poly_le_q_0 {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) : poly S D 0 ≤ polyQ S D 0 := by
  unfold poly polyQ
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have hi' : 0 ≤ mon S D i := by unfold mon; positivity
  have hj' : 0 ≤ mon S D j := by unfold mon; positivity
  dsimp only
  gcongr (?_ + _) * _ * _
  split_ifs
  · exact le_rfl
  · rw [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j
    exacts [modq_0_0_0, modq_0_0_1, modq_0_0_2, modq_0_0_3, modq_0_0_4, modq_0_0_5, modq_0_1_0, modq_0_1_1, modq_0_1_2, modq_0_1_3, modq_0_1_4, modq_0_1_5, modq_0_2_0, modq_0_2_1, modq_0_2_2, modq_0_2_3, modq_0_2_4, modq_0_2_5, modq_0_3_0, modq_0_3_1, modq_0_3_2, modq_0_3_3, modq_0_3_4, modq_0_3_5, modq_0_4_0, modq_0_4_1, modq_0_4_2, modq_0_4_3, modq_0_4_4, modq_0_4_5, modq_0_5_0, modq_0_5_1, modq_0_5_2, modq_0_5_3, modq_0_5_4, modq_0_5_5, modq_0_6_0, modq_0_6_1, modq_0_6_2, modq_0_6_3, modq_0_6_4, modq_0_6_5, modq_0_7_0, modq_0_7_1, modq_0_7_2, modq_0_7_3, modq_0_7_4, modq_0_7_5, modq_0_8_0, modq_0_8_1, modq_0_8_2, modq_0_8_3, modq_0_8_4, modq_0_8_5, modq_0_9_0, modq_0_9_1, modq_0_9_2, modq_0_9_3, modq_0_9_4, modq_0_9_5, modq_0_10_0, modq_0_10_1, modq_0_10_2, modq_0_10_3, modq_0_10_4, modq_0_10_5, modq_0_11_0, modq_0_11_1, modq_0_11_2, modq_0_11_3, modq_0_11_4, modq_0_11_5, modq_0_12_0, modq_0_12_1, modq_0_12_2, modq_0_12_3, modq_0_12_4, modq_0_12_5]

theorem poly_le_q_1 {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) : poly S D 1 ≤ polyQ S D 1 := by
  unfold poly polyQ
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have hi' : 0 ≤ mon S D i := by unfold mon; positivity
  have hj' : 0 ≤ mon S D j := by unfold mon; positivity
  dsimp only
  gcongr (?_ + _) * _ * _
  split_ifs
  · exact le_rfl
  · rw [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j
    exacts [modq_1_0_0, modq_1_0_1, modq_1_0_2, modq_1_0_3, modq_1_0_4, modq_1_0_5, modq_1_1_0, modq_1_1_1, modq_1_1_2, modq_1_1_3, modq_1_1_4, modq_1_1_5, modq_1_2_0, modq_1_2_1, modq_1_2_2, modq_1_2_3, modq_1_2_4, modq_1_2_5, modq_1_3_0, modq_1_3_1, modq_1_3_2, modq_1_3_3, modq_1_3_4, modq_1_3_5, modq_1_4_0, modq_1_4_1, modq_1_4_2, modq_1_4_3, modq_1_4_4, modq_1_4_5, modq_1_5_0, modq_1_5_1, modq_1_5_2, modq_1_5_3, modq_1_5_4, modq_1_5_5, modq_1_6_0, modq_1_6_1, modq_1_6_2, modq_1_6_3, modq_1_6_4, modq_1_6_5, modq_1_7_0, modq_1_7_1, modq_1_7_2, modq_1_7_3, modq_1_7_4, modq_1_7_5, modq_1_8_0, modq_1_8_1, modq_1_8_2, modq_1_8_3, modq_1_8_4, modq_1_8_5, modq_1_9_0, modq_1_9_1, modq_1_9_2, modq_1_9_3, modq_1_9_4, modq_1_9_5, modq_1_10_0, modq_1_10_1, modq_1_10_2, modq_1_10_3, modq_1_10_4, modq_1_10_5, modq_1_11_0, modq_1_11_1, modq_1_11_2, modq_1_11_3, modq_1_11_4, modq_1_11_5, modq_1_12_0, modq_1_12_1, modq_1_12_2, modq_1_12_3, modq_1_12_4, modq_1_12_5]

#print axioms poly_le_q_0
#print axioms poly_le_q_1

end Karman.Wake

end

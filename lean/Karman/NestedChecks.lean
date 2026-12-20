import Karman.ModulusTable
import Karman.DiscCheck
import Karman.TightMove

/-! hc and hcTotal of `cylinder_wake` on the stored words.

Both nest a ratio in its own D. `jetRatio S D` and `tightRatio S D` are increasing in D on D ≥ 0 (every
coefficient is a nonnegative stored word, `stored_nonneg_lt`), so the inner ratio is bounded above by the crude
bracket (.0049, .0081) and the outer ratio is evaluated once at that D through the exact modulus table.
Designs compared: (i) rejected: evaluate the inner ratio exactly and substitute it (a rational with thousands of
digits inside a degree-4 polynomial, then the floor-of-norm table at that point); (ii) adopted: monotonicity in D
and one evaluation at a short decimal above the inner value. Exact values: `lean/tools/jet_eval.py`. -/

noncomputable section
namespace Karman.Wake
open JetData

theorem stored_nonneg_lt {i : ℕ} (hi : i < 85) : 0 ≤ stored i := by
  have h : ∀ i < 85, (table.getD i (false, 0, 0)).1 = false := by decide +kernel
  have hb := h i hi
  rcases hw : table.getD i (false, 0, 0) with ⟨b, e, N⟩
  rw [hw] at hb
  subst hb
  rw [stored_of hw]
  positivity

theorem up_pos : (0 : ℝ) < up := by norm_num [up]

theorem rr_nonneg {k i : ℕ} (hk : k ≤ 1) (hi : i < 13) : 0 ≤ rr k i := by
  rw [rr_stored]; exact stored_nonneg_lt (by omega)
theorem dr_nonneg {k i : ℕ} (hk : k ≤ 1) (hi : i < 13) : 0 ≤ dr k i := by
  rw [dr_stored]; exact stored_nonneg_lt (by omega)
theorem vv_nonneg {k j : ℕ} (hk : k ≤ 1) (hj : j < 6) : 0 ≤ vv k j := by
  rw [vv_stored]; exact stored_nonneg_lt (by omega)
theorem dv_nonneg {k j : ℕ} (hk : k ≤ 1) (hj : j < 6) : 0 ≤ dv k j := by
  rw [dv_stored]; exact stored_nonneg_lt (by omega)
theorem weight_nonneg {i : ℕ} (hi : i < 9) : 0 ≤ weight i := by
  rw [weight_stored]; exact mul_nonneg (stored_nonneg_lt (by omega)) up_pos.le

theorem LC_pos : (0 : ℝ) < LC := by norm_num [LC]
theorem outer_nonneg : 0 ≤ outer := by norm_num [outer, LC]
theorem nonlinear_nonneg (S : ℝ) : 0 ≤ nonlinear S := by
  unfold nonlinear; exact mul_nonneg (by norm_num) (sq_nonneg _)

section mono
variable {S D D' : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (h : D ≤ D')
include hS hD

theorem mon_nonneg (i : ℕ) : 0 ≤ mon S D i := by unfold mon; positivity

include h in
theorem mon_mono (i : ℕ) : mon S D i ≤ mon S D' i := by
  unfold mon
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD h _) (by positivity)

include h in
/-- A sum of nonnegative coefficients times monomials is increasing in D. -/
theorem sum_mon_mono {n : ℕ} {c : ℕ → ℝ} (hc : ∀ i < n, 0 ≤ c i) :
    ∑ i ∈ Finset.range n, c i * mon S D i * up ≤ ∑ i ∈ Finset.range n, c i * mon S D' i * up := by
  refine Finset.sum_le_sum fun i hi => ?_
  have := hc i (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mon_mono hS hD h i) this) up_pos.le

theorem sum_mon_nonneg {n : ℕ} {c : ℕ → ℝ} (hc : ∀ i < n, 0 ≤ c i) :
    0 ≤ ∑ i ∈ Finset.range n, c i * mon S D i * up :=
  Finset.sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (hc i (Finset.mem_range.mp hi)) (mon_nonneg hS hD i)) up_pos.le

theorem stress_nonneg {k : ℕ} (hk : k ≤ 1) : 0 ≤ stress S D k :=
  sum_mon_nonneg hS hD fun i hi => add_nonneg (rr_nonneg hk hi) (dr_nonneg hk hi)

include h in
theorem stress_mono {k : ℕ} (hk : k ≤ 1) : stress S D k ≤ stress S D' k :=
  sum_mon_mono hS hD h fun i hi => add_nonneg (rr_nonneg hk hi) (dr_nonneg hk hi)

theorem trial_nonneg {k : ℕ} (hk : k ≤ 1) : 0 ≤ trial S D k :=
  sum_mon_nonneg hS hD fun j hj => add_nonneg (vv_nonneg hk hj) (dv_nonneg hk hj)

include h in
theorem trial_mono {k : ℕ} (hk : k ≤ 1) : trial S D k ≤ trial S D' k :=
  sum_mon_mono hS hD h fun j hj => add_nonneg (vv_nonneg hk hj) (dv_nonneg hk hj)

include h in
theorem poly_mono {k : ℕ} (hk : k ≤ 1) : poly S D k ≤ poly S D' k := by
  unfold poly
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hc : 0 ≤ (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else modulus (pairing k i j)) := by
    split_ifs
    · exact le_rfl
    · exact (modulus_pos _).le
  have h1 := rr_nonneg hk hi
  have h2 := dr_nonneg hk hi
  have h3 := vv_nonneg (k := 1 - k) (by omega) hj
  have h4 := dv_nonneg (k := 1 - k) (by omega) hj
  have hu := up_pos
  have he : 0 ≤ (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
      0.00000001 * rr k i * vv (1 - k) j) * up + 1 / 10 ^ 135 :=
    add_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg h1 h4) (mul_nonneg h2 (add_nonneg h3 h4)))
      (mul_nonneg (mul_nonneg (by norm_num) h1) h3)) hu.le) (by norm_num)
  have hce := add_nonneg hc he
  dsimp only
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mon_mono hS hD h i) hce) (mon_mono hS hD h j)
    (mon_nonneg hS hD j) (mul_nonneg hce (mon_nonneg hS (hD.trans h) i))

theorem poly_nonneg {k : ℕ} (hk : k ≤ 1) : 0 ≤ poly S D k := by
  unfold poly
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hc : 0 ≤ (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else modulus (pairing k i j)) := by
    split_ifs
    · exact le_rfl
    · exact (modulus_pos _).le
  have h1 := rr_nonneg hk hi
  have h2 := dr_nonneg hk hi
  have h3 := vv_nonneg (k := 1 - k) (by omega) hj
  have h4 := dv_nonneg (k := 1 - k) (by omega) hj
  have hu := up_pos
  have he : 0 ≤ (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
      0.00000001 * rr k i * vv (1 - k) j) * up + 1 / 10 ^ 135 :=
    add_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg h1 h4) (mul_nonneg h2 (add_nonneg h3 h4)))
      (mul_nonneg (mul_nonneg (by norm_num) h1) h3)) hu.le) (by norm_num)
  dsimp only
  exact mul_nonneg (mul_nonneg (add_nonneg hc he) (mon_nonneg hS hD i)) (mon_nonneg hS hD j)

variable {G : ℝ} (hG : 0 ≤ G) (hT : 0 ≤ tail S)
include hG hT

theorem direct_nonneg : 0 ≤ direct S D G := by
  have hs := stress_nonneg hS hD (k := 0) (by omega)
  have ht := trial_nonneg hS hD (k := 0) (by omega)
  have w0 := weight_nonneg (i := 0) (by omega)
  have w6 := weight_nonneg (i := 6) (by omega)
  have w4 := weight_nonneg (i := 4) (by omega)
  unfold direct
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hs (mul_nonneg (mul_nonneg LC_pos.le hG) w0))
    (mul_nonneg outer_nonneg w6)) (mul_nonneg (nonlinear_nonneg S) w4)) (mul_nonneg hT ht)

include h in
theorem direct_mono : direct S D G ≤ direct S D' G := by
  unfold direct
  gcongr ?_ + _ + _ + _ + _ * ?_
  · exact stress_mono hS hD h (by omega)
  · exact trial_mono hS hD h (by omega)

theorem adjoint_nonneg : 0 ≤ adjoint S D G := by
  have hs := stress_nonneg hS hD (k := 1) (by omega)
  have hz := trial_nonneg hS hD (k := 1) (by omega)
  have w1 := weight_nonneg (i := 1) (by omega)
  have w7 := weight_nonneg (i := 7) (by omega)
  unfold adjoint
  dsimp only
  exact add_nonneg (add_nonneg hs (div_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg LC_pos.le hG) w1) (mul_nonneg outer_nonneg w7))
    (mul_nonneg (nonlinear_nonneg S) hz)) (by norm_num))) (mul_nonneg hT hz)

include h in
theorem adjoint_mono : adjoint S D G ≤ adjoint S D' G := by
  have h0 := trial_nonneg hS hD (k := 1) (by omega)
  have h1 := trial_mono hS hD h (k := 1) (by omega)
  have hn := nonlinear_nonneg S
  unfold adjoint
  dsimp only
  gcongr ?_ + (_ + _ + _ * ?_) / _ + _ * ?_
  · exact stress_mono hS hD h (by omega)

include h in
theorem flow_mono : flow S D G ≤ flow S D' G := by
  have a0 := trial_nonneg hS hD (k := 0) (by omega)
  have a1 := trial_nonneg hS hD (k := 1) (by omega)
  have b0 := trial_mono hS hD h (k := 0) (by omega)
  have b1 := trial_mono hS hD h (k := 1) (by omega)
  have := mul_le_mul (mul_le_mul_of_nonneg_left b0 hT) b1 a1 (mul_nonneg hT (a0.trans b0))
  unfold flow
  linarith

include h in
/-- The pairing ratio `(poly + flow + direct·adjoint/.088)/.0000167` is increasing in D. -/
theorem ratio_mono {k : ℕ} (hk : k ≤ 1) :
    (poly S D k + flow S D G + direct S D G * adjoint S D G / 0.088) / 0.0000167 ≤
      (poly S D' k + flow S D' G + direct S D' G * adjoint S D' G / 0.088) / 0.0000167 := by
  have := poly_mono hS hD h hk
  have := flow_mono hS hD h hG hT
  have := direct_mono hS hD h hG hT
  have := adjoint_mono hS hD h hG hT
  have := direct_nonneg hS hD hG hT
  have := adjoint_nonneg hS hD hG hT
  have := adjoint_nonneg hS (hD.trans h) hG hT
  have := direct_nonneg hS (hD.trans h) hG hT
  gcongr

end mono

theorem tail_nonneg_of {S : ℝ} (hS : 0 ≤ S) (h1 : S * H0 / LC < 1) : 0 ≤ tail S := by
  have : 0 ≤ S * H0 / LC := by
    have : (0 : ℝ) < H0 := by norm_num [H0]
    have := LC_pos
    positivity
  unfold tail
  dsimp only
  exact div_nonneg (pow_nonneg this 3) (by linarith)

set_option linter.unusedSimpArgs false in
/-- hc, inner ratio: crude bracket, exact .0048261, crude .0048968. -/
theorem jet_inner_eval : polyCrude 0.106 0.068 0 + flow 0.106 0.068 0.00000001437 +
    direct 0.106 0.068 0.00000001437 * adjoint 0.106 0.068 0.00000001437 / 0.088 ≤ 0.0049 * 0.0000167 := by
  simp only [polyCrude, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, degree,
    pairing_0_0_0, pairing_0_0_1, pairing_0_0_2, pairing_0_0_3, pairing_0_0_4, pairing_0_0_5, pairing_0_1_0, pairing_0_1_1, pairing_0_1_2, pairing_0_1_3, pairing_0_1_4, pairing_0_1_5, pairing_0_2_0, pairing_0_2_1, pairing_0_2_2, pairing_0_2_3, pairing_0_2_4, pairing_0_2_5, pairing_0_3_0, pairing_0_3_1, pairing_0_3_2, pairing_0_3_3, pairing_0_3_4, pairing_0_3_5, pairing_0_4_0, pairing_0_4_1, pairing_0_4_2, pairing_0_4_3, pairing_0_4_4, pairing_0_4_5, pairing_0_5_0, pairing_0_5_1, pairing_0_5_2, pairing_0_5_3, pairing_0_5_4, pairing_0_5_5, pairing_0_6_0, pairing_0_6_1, pairing_0_6_2, pairing_0_6_3, pairing_0_6_4, pairing_0_6_5, pairing_0_7_0, pairing_0_7_1, pairing_0_7_2, pairing_0_7_3, pairing_0_7_4, pairing_0_7_5, pairing_0_8_0, pairing_0_8_1, pairing_0_8_2, pairing_0_8_3, pairing_0_8_4, pairing_0_8_5, pairing_0_9_0, pairing_0_9_1, pairing_0_9_2, pairing_0_9_3, pairing_0_9_4, pairing_0_9_5, pairing_0_10_0, pairing_0_10_1, pairing_0_10_2, pairing_0_10_3, pairing_0_10_4, pairing_0_10_5, pairing_0_11_0, pairing_0_11_1, pairing_0_11_2, pairing_0_11_3, pairing_0_11_4, pairing_0_11_5, pairing_0_12_0, pairing_0_12_1, pairing_0_12_2, pairing_0_12_3, pairing_0_12_4, pairing_0_12_5,
    rr_stored, dr_stored, vv_stored, dv_stored, flow, directResidual, adjointResidual,
    direct, adjoint, stress, trial, weight_stored, nonlinear, tail, outer, tightG]
  simp only [stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]
  norm_num [up, H0, LC, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

set_option linter.unusedSimpArgs false in
/-- hc, outer ratio at D = .0049: exact table, value .0040115. -/
theorem jet_outer_eval : polyQ 0.031 0.0049 0 + flow 0.031 0.0049 0.00000001437 +
    direct 0.031 0.0049 0.00000001437 * adjoint 0.031 0.0049 0.00000001437 / 0.088 < 0.00402 * 0.0000167 := by
  simp only [polyQ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, degree,
    modqv_0_0_0, modqv_0_0_1, modqv_0_0_2, modqv_0_0_3, modqv_0_0_4, modqv_0_0_5, modqv_0_1_0, modqv_0_1_1, modqv_0_1_2, modqv_0_1_3, modqv_0_1_4, modqv_0_1_5, modqv_0_2_0, modqv_0_2_1, modqv_0_2_2, modqv_0_2_3, modqv_0_2_4, modqv_0_2_5, modqv_0_3_0, modqv_0_3_1, modqv_0_3_2, modqv_0_3_3, modqv_0_3_4, modqv_0_3_5, modqv_0_4_0, modqv_0_4_1, modqv_0_4_2, modqv_0_4_3, modqv_0_4_4, modqv_0_4_5, modqv_0_5_0, modqv_0_5_1, modqv_0_5_2, modqv_0_5_3, modqv_0_5_4, modqv_0_5_5, modqv_0_6_0, modqv_0_6_1, modqv_0_6_2, modqv_0_6_3, modqv_0_6_4, modqv_0_6_5, modqv_0_7_0, modqv_0_7_1, modqv_0_7_2, modqv_0_7_3, modqv_0_7_4, modqv_0_7_5, modqv_0_8_0, modqv_0_8_1, modqv_0_8_2, modqv_0_8_3, modqv_0_8_4, modqv_0_8_5, modqv_0_9_0, modqv_0_9_1, modqv_0_9_2, modqv_0_9_3, modqv_0_9_4, modqv_0_9_5, modqv_0_10_0, modqv_0_10_1, modqv_0_10_2, modqv_0_10_3, modqv_0_10_4, modqv_0_10_5, modqv_0_11_0, modqv_0_11_1, modqv_0_11_2, modqv_0_11_3, modqv_0_11_4, modqv_0_11_5, modqv_0_12_0, modqv_0_12_1, modqv_0_12_2, modqv_0_12_3, modqv_0_12_4, modqv_0_12_5,
    rr_stored, dr_stored, vv_stored, dv_stored, flow, directResidual, adjointResidual,
    direct, adjoint, stress, trial, weight_stored, nonlinear, tail, outer, tightG]
  norm_num [up, H0, LC, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

set_option linter.unusedSimpArgs false in
/-- jetLoss: tightRatio .026 1 = .0113814 by the exact table. -/
theorem loss_eval : polyQ 0.026 1 1 + flow 0.026 1 tightG +
    directResidual 0.026 1 * adjointResidual 0.026 1 / 0.088 < 0.011382 * 0.0000167 := by
  simp only [polyQ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, degree,
    modqv_1_0_0, modqv_1_0_1, modqv_1_0_2, modqv_1_0_3, modqv_1_0_4, modqv_1_0_5, modqv_1_1_0, modqv_1_1_1, modqv_1_1_2, modqv_1_1_3, modqv_1_1_4, modqv_1_1_5, modqv_1_2_0, modqv_1_2_1, modqv_1_2_2, modqv_1_2_3, modqv_1_2_4, modqv_1_2_5, modqv_1_3_0, modqv_1_3_1, modqv_1_3_2, modqv_1_3_3, modqv_1_3_4, modqv_1_3_5, modqv_1_4_0, modqv_1_4_1, modqv_1_4_2, modqv_1_4_3, modqv_1_4_4, modqv_1_4_5, modqv_1_5_0, modqv_1_5_1, modqv_1_5_2, modqv_1_5_3, modqv_1_5_4, modqv_1_5_5, modqv_1_6_0, modqv_1_6_1, modqv_1_6_2, modqv_1_6_3, modqv_1_6_4, modqv_1_6_5, modqv_1_7_0, modqv_1_7_1, modqv_1_7_2, modqv_1_7_3, modqv_1_7_4, modqv_1_7_5, modqv_1_8_0, modqv_1_8_1, modqv_1_8_2, modqv_1_8_3, modqv_1_8_4, modqv_1_8_5, modqv_1_9_0, modqv_1_9_1, modqv_1_9_2, modqv_1_9_3, modqv_1_9_4, modqv_1_9_5, modqv_1_10_0, modqv_1_10_1, modqv_1_10_2, modqv_1_10_3, modqv_1_10_4, modqv_1_10_5, modqv_1_11_0, modqv_1_11_1, modqv_1_11_2, modqv_1_11_3, modqv_1_11_4, modqv_1_11_5, modqv_1_12_0, modqv_1_12_1, modqv_1_12_2, modqv_1_12_3, modqv_1_12_4, modqv_1_12_5,
    rr_stored, dr_stored, vv_stored, dv_stored, flow, directResidual, adjointResidual,
    direct, adjoint, stress, trial, weight_stored, nonlinear, tail, outer, tightG]
  norm_num [up, H0, LC, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

set_option linter.unusedSimpArgs false in
/-- hcTotal, inner ratio: crude .0080299 (exact .0077524). -/
theorem tight_inner_eval : polyCrude 0.2761 0.110 1 + flow 0.2761 0.110 tightG +
    directResidual 0.2761 0.110 * adjointResidual 0.2761 0.110 / 0.088 ≤ 0.0081 * 0.0000167 := by
  simp only [polyCrude, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, degree,
    pairing_1_0_0, pairing_1_0_1, pairing_1_0_2, pairing_1_0_3, pairing_1_0_4, pairing_1_0_5, pairing_1_1_0, pairing_1_1_1, pairing_1_1_2, pairing_1_1_3, pairing_1_1_4, pairing_1_1_5, pairing_1_2_0, pairing_1_2_1, pairing_1_2_2, pairing_1_2_3, pairing_1_2_4, pairing_1_2_5, pairing_1_3_0, pairing_1_3_1, pairing_1_3_2, pairing_1_3_3, pairing_1_3_4, pairing_1_3_5, pairing_1_4_0, pairing_1_4_1, pairing_1_4_2, pairing_1_4_3, pairing_1_4_4, pairing_1_4_5, pairing_1_5_0, pairing_1_5_1, pairing_1_5_2, pairing_1_5_3, pairing_1_5_4, pairing_1_5_5, pairing_1_6_0, pairing_1_6_1, pairing_1_6_2, pairing_1_6_3, pairing_1_6_4, pairing_1_6_5, pairing_1_7_0, pairing_1_7_1, pairing_1_7_2, pairing_1_7_3, pairing_1_7_4, pairing_1_7_5, pairing_1_8_0, pairing_1_8_1, pairing_1_8_2, pairing_1_8_3, pairing_1_8_4, pairing_1_8_5, pairing_1_9_0, pairing_1_9_1, pairing_1_9_2, pairing_1_9_3, pairing_1_9_4, pairing_1_9_5, pairing_1_10_0, pairing_1_10_1, pairing_1_10_2, pairing_1_10_3, pairing_1_10_4, pairing_1_10_5, pairing_1_11_0, pairing_1_11_1, pairing_1_11_2, pairing_1_11_3, pairing_1_11_4, pairing_1_11_5, pairing_1_12_0, pairing_1_12_1, pairing_1_12_2, pairing_1_12_3, pairing_1_12_4, pairing_1_12_5,
    rr_stored, dr_stored, vv_stored, dv_stored, flow, directResidual, adjointResidual,
    direct, adjoint, stress, trial, weight_stored, nonlinear, tail, outer, tightG]
  simp only [stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]
  norm_num [up, H0, LC, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

set_option linter.unusedSimpArgs false in
/-- hcTotal, outer ratio at D = .0081: exact table, value .0071602. -/
theorem tight_outer_eval : polyQ 0.2761 0.0081 1 + flow 0.2761 0.0081 tightG +
    directResidual 0.2761 0.0081 * adjointResidual 0.2761 0.0081 / 0.088 ≤ 0.007162 * 0.0000167 := by
  simp only [polyQ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, degree,
    modqv_1_0_0, modqv_1_0_1, modqv_1_0_2, modqv_1_0_3, modqv_1_0_4, modqv_1_0_5, modqv_1_1_0, modqv_1_1_1, modqv_1_1_2, modqv_1_1_3, modqv_1_1_4, modqv_1_1_5, modqv_1_2_0, modqv_1_2_1, modqv_1_2_2, modqv_1_2_3, modqv_1_2_4, modqv_1_2_5, modqv_1_3_0, modqv_1_3_1, modqv_1_3_2, modqv_1_3_3, modqv_1_3_4, modqv_1_3_5, modqv_1_4_0, modqv_1_4_1, modqv_1_4_2, modqv_1_4_3, modqv_1_4_4, modqv_1_4_5, modqv_1_5_0, modqv_1_5_1, modqv_1_5_2, modqv_1_5_3, modqv_1_5_4, modqv_1_5_5, modqv_1_6_0, modqv_1_6_1, modqv_1_6_2, modqv_1_6_3, modqv_1_6_4, modqv_1_6_5, modqv_1_7_0, modqv_1_7_1, modqv_1_7_2, modqv_1_7_3, modqv_1_7_4, modqv_1_7_5, modqv_1_8_0, modqv_1_8_1, modqv_1_8_2, modqv_1_8_3, modqv_1_8_4, modqv_1_8_5, modqv_1_9_0, modqv_1_9_1, modqv_1_9_2, modqv_1_9_3, modqv_1_9_4, modqv_1_9_5, modqv_1_10_0, modqv_1_10_1, modqv_1_10_2, modqv_1_10_3, modqv_1_10_4, modqv_1_10_5, modqv_1_11_0, modqv_1_11_1, modqv_1_11_2, modqv_1_11_3, modqv_1_11_4, modqv_1_11_5, modqv_1_12_0, modqv_1_12_1, modqv_1_12_2, modqv_1_12_3, modqv_1_12_4, modqv_1_12_5,
    rr_stored, dr_stored, vv_stored, dv_stored, flow, directResidual, adjointResidual,
    direct, adjoint, stress, trial, weight_stored, nonlinear, tail, outer, tightG]
  norm_num [up, H0, LC, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

set_option linter.unusedSimpArgs false in
/-- tightMotion is exact rational arithmetic on the stored words (no `modulus`): value 3.44133e-7. -/
theorem motion_eval : tightMotion ≤ 0.00000034414 := by
  simp only [tightMotion, directResidual, adjointResidual, direct, adjoint, stress, trial,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, degree, rr_stored, dr_stored, vv_stored,
    dv_stored, weight_stored, nonlinear, tail, outer, tightG]
  norm_num [up, H0, LC, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

theorem flow_pos {S D G : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (hG : 0 < G) (hT : 0 ≤ tail S) :
    0 < flow S D G := by
  have a0 := trial_nonneg hS hD (k := 0) (by omega)
  have a1 := trial_nonneg hS hD (k := 1) (by omega)
  have w2 : 0 < weight 2 := by rw [weight_stored, stored_2]; norm_num [up]
  have w8 := weight_nonneg (i := 8) (by omega)
  have w3 := weight_nonneg (i := 3) (by omega)
  unfold flow
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos LC_pos hG) w2) (mul_nonneg outer_nonneg w8)) (mul_nonneg (nonlinear_nonneg S) w3))
    (mul_nonneg (mul_nonneg hT a0) a1)

/-- hc of `cylinder_wake` (refine.py eleventh with localize.py's domain), a Lean theorem on the stored
words. Exact values .0048261 and .0040114 (`lean/tools/jet_eval.py`). -/
theorem jet_nested :
    jetRatio 0.106 0.068 ∈ Set.Ioc 0 1 ∧ jetRatio 0.031 (jetRatio 0.106 0.068) < 0.00402 := by
  have hT1 : 0 ≤ tail 0.106 := tail_nonneg_of (by norm_num) (by norm_num [H0, LC])
  have hT2 : 0 ≤ tail 0.031 := tail_nonneg_of (by norm_num) (by norm_num [H0, LC])
  have hG : (0 : ℝ) < 0.00000001437 := by norm_num
  have hu : jetRatio 0.106 0.068 ≤ 0.0049 := by
    have := poly_le_crude (S := 0.106) (D := 0.068) (by norm_num) (by norm_num) 0
    have := jet_inner_eval
    unfold jetRatio
    dsimp only
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hp : 0 < jetRatio 0.106 0.068 := by
    have h1 := poly_nonneg (S := 0.106) (D := 0.068) (by norm_num) (by norm_num) (k := 0) (by omega)
    have h2 := direct_nonneg (S := 0.106) (D := 0.068) (by norm_num) (by norm_num) hG.le hT1
    have h3 := adjoint_nonneg (S := 0.106) (D := 0.068) (by norm_num) (by norm_num) hG.le hT1
    have h4 := flow_pos (S := 0.106) (D := 0.068) (by norm_num) (by norm_num) hG hT1
    have h5 := div_nonneg (mul_nonneg h2 h3) (by norm_num : (0 : ℝ) ≤ 0.088)
    unfold jetRatio
    dsimp only
    exact div_pos (by linarith) (by norm_num)
  refine ⟨⟨hp, hu.trans (by norm_num)⟩, ?_⟩
  have hm := ratio_mono (S := 0.031) (by norm_num) hp.le hu hG.le hT2 (k := 0) (by omega)
  have := poly_le_q_0 (S := 0.031) (D := 0.0049) (by norm_num) (by norm_num)
  have := jet_outer_eval
  unfold jetRatio
  dsimp only
  refine hm.trans_lt ?_
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- hcTotal of `cylinder_wake` (tight.py crossing, final-tight.log line 2), a Lean theorem on the stored
words. Exact values: tightRatio .026 1 = .0113814, jetLoss = .0113882, inner tightRatio .0077524, outer at
D = .0081 .0071602, tightMotion 3.44133e-7, total .0015088. -/
theorem tight_total : jetLoss < 0.01139 ∧
    (1 + 0.03901 / LC) * T0 * tightRatio 0.2761 (tightRatio 0.2761 0.110) / 0.01 +
      23.49 * T0 * tightMotion / (0.0000167 * (1 - jetLoss)) < 0.001509 := by
  have hl : jetLoss < 0.01139 := by
    have := poly_le_q_1 (S := 0.026) (D := 1) (by norm_num) (by norm_num)
    have := loss_eval
    have e : tightRatio 0.026 1 < 0.011382 := by
      unfold tightRatio
      rw [div_lt_iff₀ (by norm_num)]
      linarith
    unfold jetLoss
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  refine ⟨hl, ?_⟩
  have hT3 : 0 ≤ tail 0.2761 := tail_nonneg_of (by norm_num) (by norm_num [H0, LC])
  have hin := tight_disc
  have hiu : tightRatio 0.2761 0.110 ≤ 0.0081 := by
    have := poly_le_crude (S := 0.2761) (D := 0.110) (by norm_num) (by norm_num) 1
    have := tight_inner_eval
    unfold tightRatio
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hR : tightRatio 0.2761 (tightRatio 0.2761 0.110) ≤ 0.007162 := by
    have hm := ratio_mono (S := 0.2761) (by norm_num) hin.1.le hiu (G := tightG) (by norm_num [tightG])
      hT3 (k := 1) (by omega)
    have := poly_le_q_1 (S := 0.2761) (D := 0.0081) (by norm_num) (by norm_num)
    have e := tight_outer_eval
    unfold directResidual adjointResidual at e
    unfold tightRatio directResidual adjointResidual
    refine hm.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hM := motion_eval
  have hLC := LC_pos
  have hT0 : (0 : ℝ) < T0 := by norm_num [T0]
  have hl' := hl.le
  have hc : 0 ≤ (1 + 0.03901 / LC) * T0 :=
    mul_nonneg (by have := div_pos (by norm_num : (0 : ℝ) < 0.03901) hLC; linarith) hT0.le
  have hA : (1 + 0.03901 / LC) * T0 * tightRatio 0.2761 (tightRatio 0.2761 0.110) / 0.01 ≤
      (1 + 0.03901 / LC) * T0 * 0.007162 / 0.01 := by
    have := mul_le_mul_of_nonneg_left hR hc
    have h01 : (0 : ℝ) < 0.01 := by norm_num
    gcongr
  have hB : 23.49 * T0 * tightMotion / (0.0000167 * (1 - jetLoss)) ≤
      23.49 * T0 * 0.00000034414 / (0.0000167 * (1 - 0.01139)) := by
    have hd : 0 < 0.0000167 * (1 - jetLoss) := mul_pos (by norm_num) (by linarith)
    have hd' : (0 : ℝ) < 0.0000167 * (1 - 0.01139) := by norm_num
    have hY : (0 : ℝ) ≤ 23.49 * T0 * 0.00000034414 := by norm_num [T0]
    have hX : 23.49 * T0 * tightMotion ≤ 23.49 * T0 * 0.00000034414 :=
      mul_le_mul_of_nonneg_left hM (by norm_num [T0])
    calc _ ≤ 23.49 * T0 * 0.00000034414 / (0.0000167 * (1 - jetLoss)) := by gcongr
      _ ≤ _ := by gcongr
  have hn : (1 + 0.03901 / LC) * T0 * 0.007162 / 0.01 +
      23.49 * T0 * 0.00000034414 / (0.0000167 * (1 - 0.01139)) < 0.001509 := by
    norm_num [LC, T0]
  linarith

#print axioms jet_nested
#print axioms tight_total

end Karman.Wake

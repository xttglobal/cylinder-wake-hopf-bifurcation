import Karman.HfCheck
import Karman.PairData
import Karman.WideBins
import Karman.WideFeatures

/-! # hRadius and hOther of `cylinder_wake` on the stored words

Designs compared. hOther: (A) a rational bound on the norm of each grouped bin coefficient (26 bin
filters, sharpest) against (B) the triangle inequality inside each bin and the exact modulus table
per cell (no new table; 3.6457e-7 against the cap 3.7e-7); B is used.
hRadius: (A) brackets of `modulus` above in `poly` and below in `pairDiscard` against (B) the exact
cancellation `poly .028 1 0 - pairDiscard = polyErr .028 1 0` (at D = 1 the monomials agree); B is
used, so only `pairVariation` (table) and the rounded slope norm (a square bound) are bracketed.

Exact values (`tools/jet_eval.py` reader, Fractions): pairRadius = 7.79338369e-5 (cap 7.8e-5);
checkOther wideFee = 3.63545724e-7 (cap 3.7e-7).
-/

noncomputable section
namespace Karman.Wake
open JetData Finset

theorem norm_le_modulus (w : ℂ) : ‖w‖ ≤ modulus w := by
  unfold modulus
  rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 10) _), mul_comm]
  exact (Int.lt_floor_add_one _).le

/-- The 10²⁵ rounding of pairing.py's `norm`, bounded above by a rational square bound. -/
theorem floor25_le {w : ℂ} {q : ℝ} (hq : 0 ≤ q) (h : w.re ^ 2 + w.im ^ 2 ≤ q ^ 2) :
    ((⌊10 ^ 25 * ‖w‖⌋ : ℝ) + 1) / 10 ^ 25 ≤ (10 ^ 25 * q + 1) / 10 ^ 25 := by
  gcongr
  exact (Int.floor_le _).trans (by gcongr; exact norm_le_of_sq hq h)

/-! ## hRadius -/

set_option linter.unusedSimpArgs false in
theorem slope_sq : (pairSlope / T0 - pairD).re ^ 2 + (pairSlope / T0 - pairD).im ^ 2 ≤
    (0.00000033 : ℝ) ^ 2 := by
  simp only [pairSlope, pairN, pairK, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, degree,
    pairing_0_0_0, pairing_0_0_1, pairing_0_0_2, pairing_0_0_3, pairing_0_0_4, pairing_0_0_5, pairing_0_1_0, pairing_0_1_1, pairing_0_1_2, pairing_0_1_3, pairing_0_1_4, pairing_0_1_5, pairing_0_2_0, pairing_0_2_1, pairing_0_2_2, pairing_0_2_3, pairing_0_2_4, pairing_0_2_5, pairing_0_3_0, pairing_0_3_1, pairing_0_3_2, pairing_0_3_3, pairing_0_3_4, pairing_0_3_5, pairing_0_4_0, pairing_0_4_1, pairing_0_4_2, pairing_0_4_3, pairing_0_4_4, pairing_0_4_5, pairing_0_5_0, pairing_0_5_1, pairing_0_5_2, pairing_0_5_3, pairing_0_5_4, pairing_0_5_5, pairing_0_6_0, pairing_0_6_1, pairing_0_6_2, pairing_0_6_3, pairing_0_6_4, pairing_0_6_5, pairing_0_7_0, pairing_0_7_1, pairing_0_7_2, pairing_0_7_3, pairing_0_7_4, pairing_0_7_5, pairing_0_8_0, pairing_0_8_1, pairing_0_8_2, pairing_0_8_3, pairing_0_8_4, pairing_0_8_5, pairing_0_9_0, pairing_0_9_1, pairing_0_9_2, pairing_0_9_3, pairing_0_9_4, pairing_0_9_5, pairing_0_10_0, pairing_0_10_1, pairing_0_10_2, pairing_0_10_3, pairing_0_10_4, pairing_0_10_5, pairing_0_11_0, pairing_0_11_1, pairing_0_11_2, pairing_0_11_3, pairing_0_11_4, pairing_0_11_5, pairing_0_12_0, pairing_0_12_1, pairing_0_12_2, pairing_0_12_3, pairing_0_12_4, pairing_0_12_5]
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.add_re, Complex.add_im, ← Complex.ofReal_pow, Complex.re_mul_ofReal,
    Complex.im_mul_ofReal, Complex.zero_re, Complex.zero_im, pairD]
  norm_num [pairS, scaled, LC, H0, T0, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

theorem pairDelta_eq : pairDelta = (23.464021 - 23.46396844) / H0 := by
  unfold pairDelta
  rw [max_eq_right (by norm_num)]

theorem pairVar_nonneg {S T d : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hd : 0 ≤ d) (n k : ℕ) :
    0 ≤ pairVar S T d n k := by
  unfold pairVar
  split_ifs <;> positivity

theorem var_le_q : pairVariation ≤ ∑ i ∈ range 13, ∑ j ∈ range 6,
    modqVal 0 i j * pairVar 0.028 0.00402 pairDelta (pairN i j) (pairK i j) := by
  have hd : 0 ≤ pairDelta := by rw [pairDelta_eq]; norm_num [H0]
  unfold pairVariation
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  refine mul_le_mul_of_nonneg_right ?_ (pairVar_nonneg (by norm_num) (by norm_num) hd _ _)
  rw [Finset.mem_range] at hi hj
  interval_cases i <;> interval_cases j
  exacts [modq_0_0_0, modq_0_0_1, modq_0_0_2, modq_0_0_3, modq_0_0_4, modq_0_0_5, modq_0_1_0, modq_0_1_1, modq_0_1_2, modq_0_1_3, modq_0_1_4, modq_0_1_5, modq_0_2_0, modq_0_2_1, modq_0_2_2, modq_0_2_3, modq_0_2_4, modq_0_2_5, modq_0_3_0, modq_0_3_1, modq_0_3_2, modq_0_3_3, modq_0_3_4, modq_0_3_5, modq_0_4_0, modq_0_4_1, modq_0_4_2, modq_0_4_3, modq_0_4_4, modq_0_4_5, modq_0_5_0, modq_0_5_1, modq_0_5_2, modq_0_5_3, modq_0_5_4, modq_0_5_5, modq_0_6_0, modq_0_6_1, modq_0_6_2, modq_0_6_3, modq_0_6_4, modq_0_6_5, modq_0_7_0, modq_0_7_1, modq_0_7_2, modq_0_7_3, modq_0_7_4, modq_0_7_5, modq_0_8_0, modq_0_8_1, modq_0_8_2, modq_0_8_3, modq_0_8_4, modq_0_8_5, modq_0_9_0, modq_0_9_1, modq_0_9_2, modq_0_9_3, modq_0_9_4, modq_0_9_5, modq_0_10_0, modq_0_10_1, modq_0_10_2, modq_0_10_3, modq_0_10_4, modq_0_10_5, modq_0_11_0, modq_0_11_1, modq_0_11_2, modq_0_11_3, modq_0_11_4, modq_0_11_5, modq_0_12_0, modq_0_12_1, modq_0_12_2, modq_0_12_3, modq_0_12_4, modq_0_12_5]

set_option linter.unusedSimpArgs false in
theorem var_eval : ∑ i ∈ range 13, ∑ j ∈ range 6,
    modqVal 0 i j * pairVar 0.028 0.00402 pairDelta (pairN i j) (pairK i j) ≤ 0.000000001111 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pairVar, pairN, pairK, degree,
    pairDelta_eq, modqv_0_0_0, modqv_0_0_1, modqv_0_0_2, modqv_0_0_3, modqv_0_0_4, modqv_0_0_5, modqv_0_1_0, modqv_0_1_1, modqv_0_1_2, modqv_0_1_3, modqv_0_1_4, modqv_0_1_5, modqv_0_2_0, modqv_0_2_1, modqv_0_2_2, modqv_0_2_3, modqv_0_2_4, modqv_0_2_5, modqv_0_3_0, modqv_0_3_1, modqv_0_3_2, modqv_0_3_3, modqv_0_3_4, modqv_0_3_5, modqv_0_4_0, modqv_0_4_1, modqv_0_4_2, modqv_0_4_3, modqv_0_4_4, modqv_0_4_5, modqv_0_5_0, modqv_0_5_1, modqv_0_5_2, modqv_0_5_3, modqv_0_5_4, modqv_0_5_5, modqv_0_6_0, modqv_0_6_1, modqv_0_6_2, modqv_0_6_3, modqv_0_6_4, modqv_0_6_5, modqv_0_7_0, modqv_0_7_1, modqv_0_7_2, modqv_0_7_3, modqv_0_7_4, modqv_0_7_5, modqv_0_8_0, modqv_0_8_1, modqv_0_8_2, modqv_0_8_3, modqv_0_8_4, modqv_0_8_5, modqv_0_9_0, modqv_0_9_1, modqv_0_9_2, modqv_0_9_3, modqv_0_9_4, modqv_0_9_5, modqv_0_10_0, modqv_0_10_1, modqv_0_10_2, modqv_0_10_3, modqv_0_10_4, modqv_0_10_5, modqv_0_11_0, modqv_0_11_1, modqv_0_11_2, modqv_0_11_3, modqv_0_11_4, modqv_0_11_5, modqv_0_12_0, modqv_0_12_1, modqv_0_12_2, modqv_0_12_3, modqv_0_12_4, modqv_0_12_5]
  norm_num [H0]

/-- At D = 1 the monomials of `poly .028 1 0` are those of `pairDiscard`, so the moduli cancel. -/
theorem pairError_eq : pairError = polyErr 0.028 1 0 + flow 0.028 1 0.00000001437 +
    direct 0.028 1 0.00000001437 * adjoint 0.028 1 0.00000001437 / 0.088 := by
  have hp : poly 0.028 1 0 - pairDiscard = polyErr 0.028 1 0 := by
    unfold poly pairDiscard polyErr
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mon, pairN, one_pow, mul_one, pow_add]
    ring
  unfold pairError jetRatio
  dsimp only
  rw [div_mul_cancel₀ _ (by norm_num)]
  linarith

set_option linter.unusedSimpArgs false in
theorem err_eval : polyErr 0.028 1 0 + flow 0.028 1 0.00000001437 +
    direct 0.028 1 0.00000001437 * adjoint 0.028 1 0.00000001437 / 0.088 ≤ 0.00000009552 := by
  simp only [polyErr, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, degree,
    rr_stored, dr_stored, vv_stored, dv_stored, flow, direct, adjoint, stress, trial, weight_stored,
    nonlinear, tail, outer]
  norm_num [up, H0, LC, stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

/-- hRadius of `cylinder_wake`, a Lean theorem on the stored words. -/
theorem pair_radius : pairRadius < 0.000078 := by
  have h1 := floor25_le (w := pairSlope / T0 - pairD) (by norm_num) slope_sq
  have h2 := var_le_q.trans var_eval
  have h3 : pairError ≤ 0.00000009552 := pairError_eq ▸ err_eval
  have hT : T0 = 5764607523034235 / 4611686018427387904 := by norm_num [T0]
  have h4 : (pairVariation + pairError / (1 - 0.00402)) / T0 ≤
      (0.000000001111 + 0.00000009552 / (1 - 0.00402)) / T0 := by
    rw [hT]; gcongr
  have h5 : (0.000000001111 + 0.00000009552 / (1 - 0.00402)) / T0 + (10 ^ 25 * 0.00000033 + 1) / 10 ^ 25
      < (0.000078 : ℝ) := by
    rw [hT]; norm_num
  unfold pairRadius
  linarith

#print axioms pair_radius

/-! ## hOther -/

theorem bins_le_cells : ∑ b ∈ bins.erase (0, 1), ‖grouped (pairing 0) b‖ ≤
    ∑ i ∈ range 13, ∑ j ∈ range 6,
      (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else ‖pairing 0 i j‖) := by
  set f : ℕ × ℕ → ℝ := fun c => ‖pairing 0 c.1 c.2‖ with hf
  have hmap : ∀ c ∈ cells.filter (fun c => binOf c ≠ (0, 1)), binOf c ∈ bins.erase (0, 1) := by
    decide +kernel
  have hiff : ∀ c ∈ cells, (binOf c = (0, 1) ↔ c = (0, 2) ∨ c = (2, 0)) := by decide +kernel
  calc ∑ b ∈ bins.erase (0, 1), ‖grouped (pairing 0) b‖
      ≤ ∑ b ∈ bins.erase (0, 1), ∑ c ∈ cells.filter (fun c => binOf c = b), f c :=
        Finset.sum_le_sum fun b _ => norm_sum_le _ _
    _ = ∑ c ∈ cells.filter (fun c => binOf c ≠ (0, 1)), f c := by
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.filter_filter]
        congr 1
        refine Finset.filter_congr fun c _ => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        rw [h]; exact Finset.ne_of_mem_erase hb
    _ = ∑ c ∈ cells, (if c = (0, 2) ∨ c = (2, 0) then 0 else f c) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c hc => ?_
        have := hiff c hc
        split_ifs <;> tauto
    _ = _ := by rw [cells, Finset.sum_product]

theorem cells_le_q : ∑ i ∈ range 13, ∑ j ∈ range 6,
      (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else ‖pairing 0 i j‖) ≤
    ∑ i ∈ range 13, ∑ j ∈ range 6,
      (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else modqVal 0 i j) := by
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  split_ifs
  · exact le_rfl
  · rw [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j
    exacts [(norm_le_modulus _).trans modq_0_0_0, (norm_le_modulus _).trans modq_0_0_1, (norm_le_modulus _).trans modq_0_0_2, (norm_le_modulus _).trans modq_0_0_3, (norm_le_modulus _).trans modq_0_0_4, (norm_le_modulus _).trans modq_0_0_5, (norm_le_modulus _).trans modq_0_1_0, (norm_le_modulus _).trans modq_0_1_1, (norm_le_modulus _).trans modq_0_1_2, (norm_le_modulus _).trans modq_0_1_3, (norm_le_modulus _).trans modq_0_1_4, (norm_le_modulus _).trans modq_0_1_5, (norm_le_modulus _).trans modq_0_2_0, (norm_le_modulus _).trans modq_0_2_1, (norm_le_modulus _).trans modq_0_2_2, (norm_le_modulus _).trans modq_0_2_3, (norm_le_modulus _).trans modq_0_2_4, (norm_le_modulus _).trans modq_0_2_5, (norm_le_modulus _).trans modq_0_3_0, (norm_le_modulus _).trans modq_0_3_1, (norm_le_modulus _).trans modq_0_3_2, (norm_le_modulus _).trans modq_0_3_3, (norm_le_modulus _).trans modq_0_3_4, (norm_le_modulus _).trans modq_0_3_5, (norm_le_modulus _).trans modq_0_4_0, (norm_le_modulus _).trans modq_0_4_1, (norm_le_modulus _).trans modq_0_4_2, (norm_le_modulus _).trans modq_0_4_3, (norm_le_modulus _).trans modq_0_4_4, (norm_le_modulus _).trans modq_0_4_5, (norm_le_modulus _).trans modq_0_5_0, (norm_le_modulus _).trans modq_0_5_1, (norm_le_modulus _).trans modq_0_5_2, (norm_le_modulus _).trans modq_0_5_3, (norm_le_modulus _).trans modq_0_5_4, (norm_le_modulus _).trans modq_0_5_5, (norm_le_modulus _).trans modq_0_6_0, (norm_le_modulus _).trans modq_0_6_1, (norm_le_modulus _).trans modq_0_6_2, (norm_le_modulus _).trans modq_0_6_3, (norm_le_modulus _).trans modq_0_6_4, (norm_le_modulus _).trans modq_0_6_5, (norm_le_modulus _).trans modq_0_7_0, (norm_le_modulus _).trans modq_0_7_1, (norm_le_modulus _).trans modq_0_7_2, (norm_le_modulus _).trans modq_0_7_3, (norm_le_modulus _).trans modq_0_7_4, (norm_le_modulus _).trans modq_0_7_5, (norm_le_modulus _).trans modq_0_8_0, (norm_le_modulus _).trans modq_0_8_1, (norm_le_modulus _).trans modq_0_8_2, (norm_le_modulus _).trans modq_0_8_3, (norm_le_modulus _).trans modq_0_8_4, (norm_le_modulus _).trans modq_0_8_5, (norm_le_modulus _).trans modq_0_9_0, (norm_le_modulus _).trans modq_0_9_1, (norm_le_modulus _).trans modq_0_9_2, (norm_le_modulus _).trans modq_0_9_3, (norm_le_modulus _).trans modq_0_9_4, (norm_le_modulus _).trans modq_0_9_5, (norm_le_modulus _).trans modq_0_10_0, (norm_le_modulus _).trans modq_0_10_1, (norm_le_modulus _).trans modq_0_10_2, (norm_le_modulus _).trans modq_0_10_3, (norm_le_modulus _).trans modq_0_10_4, (norm_le_modulus _).trans modq_0_10_5, (norm_le_modulus _).trans modq_0_11_0, (norm_le_modulus _).trans modq_0_11_1, (norm_le_modulus _).trans modq_0_11_2, (norm_le_modulus _).trans modq_0_11_3, (norm_le_modulus _).trans modq_0_11_4, (norm_le_modulus _).trans modq_0_11_5, (norm_le_modulus _).trans modq_0_12_0, (norm_le_modulus _).trans modq_0_12_1, (norm_le_modulus _).trans modq_0_12_2, (norm_le_modulus _).trans modq_0_12_3, (norm_le_modulus _).trans modq_0_12_4, (norm_le_modulus _).trans modq_0_12_5]

set_option linter.unusedSimpArgs false in
theorem other_eval : ((∑ i ∈ range 13, ∑ j ∈ range 6,
      (if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else modqVal 0 i j)) +
    ∑ i ∈ range 13, ∑ j ∈ range 6, wideFee i j) * 1.00000001 * 1.00000001 < 0.00000037 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, wideFee,
    rr_stored, dr_stored, vv_stored, dv_stored, modqv_0_0_0, modqv_0_0_1, modqv_0_0_2, modqv_0_0_3, modqv_0_0_4, modqv_0_0_5, modqv_0_1_0, modqv_0_1_1, modqv_0_1_2, modqv_0_1_3, modqv_0_1_4, modqv_0_1_5, modqv_0_2_0, modqv_0_2_1, modqv_0_2_2, modqv_0_2_3, modqv_0_2_4, modqv_0_2_5, modqv_0_3_0, modqv_0_3_1, modqv_0_3_2, modqv_0_3_3, modqv_0_3_4, modqv_0_3_5, modqv_0_4_0, modqv_0_4_1, modqv_0_4_2, modqv_0_4_3, modqv_0_4_4, modqv_0_4_5, modqv_0_5_0, modqv_0_5_1, modqv_0_5_2, modqv_0_5_3, modqv_0_5_4, modqv_0_5_5, modqv_0_6_0, modqv_0_6_1, modqv_0_6_2, modqv_0_6_3, modqv_0_6_4, modqv_0_6_5, modqv_0_7_0, modqv_0_7_1, modqv_0_7_2, modqv_0_7_3, modqv_0_7_4, modqv_0_7_5, modqv_0_8_0, modqv_0_8_1, modqv_0_8_2, modqv_0_8_3, modqv_0_8_4, modqv_0_8_5, modqv_0_9_0, modqv_0_9_1, modqv_0_9_2, modqv_0_9_3, modqv_0_9_4, modqv_0_9_5, modqv_0_10_0, modqv_0_10_1, modqv_0_10_2, modqv_0_10_3, modqv_0_10_4, modqv_0_10_5, modqv_0_11_0, modqv_0_11_1, modqv_0_11_2, modqv_0_11_3, modqv_0_11_4, modqv_0_11_5, modqv_0_12_0, modqv_0_12_1, modqv_0_12_2, modqv_0_12_3, modqv_0_12_4, modqv_0_12_5]
  norm_num [stored_0, stored_1, stored_2, stored_3, stored_4, stored_5, stored_6, stored_7, stored_8, stored_9, stored_10, stored_11, stored_12, stored_13, stored_14, stored_15, stored_16, stored_17, stored_18, stored_19, stored_20, stored_21, stored_22, stored_23, stored_24, stored_25, stored_26, stored_27, stored_28, stored_29, stored_30, stored_31, stored_32, stored_33, stored_34, stored_35, stored_36, stored_37, stored_38, stored_39, stored_40, stored_41, stored_42, stored_43, stored_44, stored_45, stored_46, stored_47, stored_48, stored_49, stored_50, stored_51, stored_52, stored_53, stored_54, stored_55, stored_56, stored_57, stored_58, stored_59, stored_60, stored_61, stored_62, stored_63, stored_64, stored_65, stored_66, stored_67, stored_68, stored_69, stored_70, stored_71, stored_72, stored_73, stored_74, stored_75, stored_76, stored_77, stored_78, stored_79, stored_80, stored_81, stored_82, stored_83, stored_84, stored_85, stored_86, stored_87, stored_88, stored_89, stored_90, stored_91, stored_92, stored_93, stored_94, stored_95, stored_96, stored_97, stored_98, stored_99, stored_100, stored_101, stored_102, stored_103, stored_104, stored_105, stored_106, stored_107, stored_108, stored_109, stored_110, stored_111, stored_112, stored_113, stored_114, stored_115, stored_116, stored_117, stored_118, stored_119, stored_120, stored_121, stored_122, stored_123, stored_124, stored_125, stored_126, stored_127, stored_128, stored_129, stored_130, stored_131, stored_132, stored_133, stored_134, stored_135, stored_136, stored_137, stored_138, stored_139, stored_140, stored_141, stored_142, stored_143, stored_144, stored_145, stored_146, stored_147, stored_148, stored_149, stored_150, stored_151, stored_152, stored_153, stored_154, stored_155, stored_156, stored_157, stored_158, stored_159, stored_160, stored_161, stored_162, stored_163, stored_164, stored_165, stored_166, stored_167, stored_168, stored_169, stored_170, stored_171, stored_172, stored_173, stored_174, stored_175, stored_176, stored_177, stored_178, stored_179, stored_180, stored_181, stored_182, stored_183, stored_184, stored_185, stored_186, stored_187, stored_188, stored_189, stored_190, stored_191, stored_192, stored_193, stored_194, stored_195, stored_196, stored_197, stored_198, stored_199, stored_200, stored_201, stored_202, stored_203, stored_204, stored_205, stored_206, stored_207, stored_208, stored_209, stored_210, stored_211, stored_212, stored_213, stored_214, stored_215, stored_216, stored_217, stored_218, stored_219, stored_220, stored_221, stored_222, stored_223, stored_224, stored_225, stored_226, stored_227, stored_228, stored_229, stored_230, stored_231, stored_232, stored_233, stored_234, stored_235, stored_236, stored_237, stored_238, stored_239, stored_240, stored_241, stored_242, stored_243, stored_244, stored_245, stored_246, stored_247, stored_248, stored_249, stored_250, stored_251, stored_252, stored_253, stored_254, stored_255, stored_256, stored_257, stored_258, stored_259, stored_260, stored_261, stored_262, stored_263, stored_264, stored_265, stored_266, stored_267, stored_268, stored_269, stored_270, stored_271, stored_272, stored_273, stored_274, stored_275, stored_276, stored_277, stored_278, stored_279, stored_280, stored_281, stored_282, stored_283, stored_284, stored_285, stored_286, stored_287, stored_288, stored_289, stored_290, stored_291, stored_292, stored_293, stored_294, stored_295, stored_296, stored_297, stored_298, stored_299, stored_300, stored_301, stored_302, stored_303, stored_304, stored_305, stored_306, stored_307, stored_308, stored_309, stored_310, stored_311, stored_312, stored_313, stored_314, stored_315, stored_316, stored_317, stored_318, stored_319, stored_320, stored_321, stored_322, stored_323, stored_324, stored_325, stored_326, stored_327, stored_328, stored_329, stored_330, stored_331, stored_332, stored_333, stored_334, stored_335, stored_336, stored_337, stored_338, stored_339, stored_340, stored_341, stored_342, stored_343, stored_344, stored_345, stored_346, stored_347, stored_348, stored_349, stored_350, stored_351, stored_352, stored_353, stored_354, stored_355, stored_356, stored_357, stored_358, stored_359, stored_360, stored_361, stored_362, stored_363, stored_364, stored_365, stored_366, stored_367, stored_368, stored_369, stored_370, stored_371, stored_372, stored_373, stored_374, stored_375, stored_376, stored_377, stored_378, stored_379, stored_380, stored_381, stored_382, stored_383, stored_384, stored_385, stored_386, stored_387, stored_388, stored_389, stored_390, stored_391, stored_392, stored_393, stored_394, stored_395, stored_396]

/-- hOther of `cylinder_wake`, a Lean theorem on the stored words. -/
theorem other_premise : checkOther wideFee < 0.00000037 := by
  have h := bins_le_cells.trans cells_le_q
  unfold checkOther
  refine lt_of_le_of_lt ?_ other_eval
  gcongr

#print axioms other_premise

end Karman.Wake

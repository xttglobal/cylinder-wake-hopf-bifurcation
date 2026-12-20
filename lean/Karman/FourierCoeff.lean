import Karman.FourierLine
import Mathlib.MeasureTheory.Integral.Prod

namespace Karman.Wake
open MeasureTheory

/-- Taking the first time coefficient commutes with subtraction of a real linear combination. -/
theorem first_sub (a b c d : Oscillation) (ha : Y a) (hb : Y b) (hc : Y c) (hd : Y d)
    (p q : ℝ) (h : ∀ᵐ y ∂spacetime, oscillatory d y =
      oscillatory a y - (p • oscillatory b y + q • oscillatory c y)) :
    ∀ᵐ x ∂dx, firstMode d x = firstMode a x - (p • firstMode b x + q • firstMode c x) := by
  letI : IsFiniteMeasure dτ := by unfold dτ; infer_instance
  letI : SFinite dx := by unfold dx; infer_instance
  have slice (v : Oscillation) (hv : Y v) :
      ∀ᵐ x ∂dx, Integrable (fun t => (v.W t).u x) dτ := by
    have hm : MemLp (oscillatory v) 2 (dτ.prod dx) := hv.2.2.2.1
    have hs := hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    filter_upwards [hm.1.prodMk_right, hs.prod_left_ae] with x hx hi
    exact ((integrable_norm_rpow_iff (p := 2) hx two_ne_zero ENNReal.ofNat_ne_top).mp hi).integrable
      (by norm_num)
  rw [spacetime, ← Measure.prod_swap] at h
  have hswap := ae_of_ae_map measurable_swap.aemeasurable h
  filter_upwards [slice a ha, slice b hb, slice c hc, Measure.ae_ae_of_ae_prod hswap]
    with x hax hbx hcx hx
  funext i
  let F (v : Oscillation) (t : ℝ) := Complex.exp (-(t : ℂ) * Complex.I) * ((v.W t).u x i : ℂ)
  have weighted (v : Oscillation) (hv : Integrable (fun t => (v.W t).u x) dτ) :
      Integrable (F v) dτ := by
    have he : Continuous (fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I)) := by fun_prop
    have hi : Continuous (fun u : Idx → ℝ => (u i : ℂ)) := by fun_prop
    refine hv.norm.mono' (he.aestronglyMeasurable.mul (hi.comp_aestronglyMeasurable hv.1)) ?_
    refine ae_of_all _ fun t => ?_
    unfold F
    rw [Complex.norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real]
    exact norm_le_pi_norm _ i
  have hp := (weighted b hbx).fun_smul p
  have hq := (weighted c hcx).fun_smul q
  change (∫ t, F d t ∂dτ) =
    (∫ t, F a t ∂dτ) - (p • (∫ t, F b t ∂dτ) + q • (∫ t, F c t ∂dτ))
  rw [← integral_smul, ← integral_smul, ← integral_add hp hq,
    ← integral_sub (weighted a hax) (hp.fun_add hq)]
  refine integral_congr_ae ?_
  filter_upwards [hx] with t ht
  have hdi := congrFun ht i
  change (d.W t).u x i = (a.W t).u x i - (p * (b.W t).u x i + q * (c.W t).u x i) at hdi
  dsimp only [F]
  rw [hdi, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.real_smul, Complex.real_smul]
  ring

#print axioms first_sub

end Karman.Wake

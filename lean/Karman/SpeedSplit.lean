import Karman.JetRoot

/-! # Splitting the tracked speed into frozen and moving contributions -/

namespace Karman.Wake

open scoped Topology

/-- The two branches agree at the evaluation point, so the derivative of
the physical scale cancels when we subtract their speeds. -/
theorem speed_split {j : ℝ → ℂ → ℂ} {l : ℝ} {a b dj : ℂ} (ha : a ≠ 0)
    (ht : HasDerivAt (fun x => selected (j x)) (-(b + dj) / a) l)
    (f : ℂ → ℂ) (u : ℂ → ℂ) (hu : u l = selected (j l))
    (hd : HasDerivAt u (-b / a) (l : ℂ))
    (he : f =ᶠ[𝓝 (l : ℂ)] fun x => x / LC * T0 * u x) :
    DifferentiableAt ℝ (tracked j) l ∧
    a * (deriv (tracked j) l - refSpeed l - deriv f (l : ℂ)) = -(l : ℂ) / LC * T0 * dj := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 l := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := l))
  have hm : HasDerivAt (tracked j) _ l :=
    (ref_deriv l).add (((h.div_const (LC : ℂ)).mul_const (T0 : ℂ)).mul ht)
  have hf : HasDerivAt f _ (l : ℂ) :=
    ((((hasDerivAt_id' (l : ℂ)).div_const (LC : ℂ)).mul_const (T0 : ℂ)).mul hd).congr_of_eventuallyEq he
  refine ⟨hm.differentiableAt, ?_⟩
  rw [hm.deriv, hf.deriv, hu]
  calc
    _ = -(l : ℂ) / LC * T0 * dj * (a / a) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [div_self ha, mul_one]

#print axioms speed_split

end Karman.Wake

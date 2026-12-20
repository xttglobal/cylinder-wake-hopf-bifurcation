import Karman.BinderType
import Karman.WakeChosen
import Karman.WakeMirror

/-! # The selected steady flow in the symmetric rectangle -/

namespace Karman.Wake

variable {Near Outer : Type} [MetricSpace Near] [MetricSpace Outer]

/-- Use the symmetric wake correction at the unique fixed point. Outside the
closed interval use the continuation supplied for the endpoint charts. -/
noncomputable def wakeFlow (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) (l : ℝ) : Flow := by
  classical
  exact if l ∈ I then mirrorFlow l (raw l (wakeChosen o (F l))) else outside l

/-- The estimates used for existence also identify every fixed point in the
rectangle with the one chosen in the definition of the branch. -/
theorem wake_identify [CompleteSpace Near] [CompleteSpace Outer]
    (o : Near × Outer) (F : ℝ → Near × Outer → Near × Outer)
    (raw : ℝ → Near × Outer → Flow) (outside : ℝ → Flow) (e : ℝ → Near × Outer → ℝ)
    (image : binder_type% image in (wake_steady (wakeFlow o F raw outside) o F
      (fun t z => (mirrorFlow t (raw t z)).vel) e))
    (difference : binder_type% difference in (wake_steady (wakeFlow o F raw outside) o F
      (fun t z => (mirrorFlow t (raw t z)).vel) e))
    (l : ℝ) (hl : l ∈ I) (x : Near × Outer) (hx : x ∈ wakeRect o) (hf : F l x = x) :
    mirrorFlow l (raw l x) = wakeFlow o F raw outside l := by
  have hE (z) (hz : z ∈ wakeRect o) : e l z ≤ innerE := by
    obtain ⟨p,a,r,he,hp,ha,hef,hb,hn,hw⟩ := image l hl z hz
    have hm : outerDist z o ≤ (Box.M : ℝ) := hz.2.trans (by norm_num [Box.M])
    obtain ⟨hpp,haa⟩ := annulus_size (show 0 ≤ outerDist z o from dist_nonneg) hm hp ha
    exact (image_rows he hpp haa hef hb hn (far_sup dist_nonneg hw)).1
  have hu (y) (hy : y ∈ wakeRect o) (hfy : F l y = y) : x = y := by
    obtain ⟨a,p,g,r,ha,hp,hg,he,hr,hn,hc⟩ := difference l hl x hx y hy
    rw [hf, hfy] at hn hc
    exact wake_pair_unique x y (delta_sup ha hp hg (hE x hx) (hE y hy) he hr hn dist_nonneg hc)
  rw [wakeFlow, if_pos hl, wake_chosen o (F l) x hx hf hu]

#print axioms wake_identify

end Karman.Wake

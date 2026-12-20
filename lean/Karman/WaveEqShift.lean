import Karman.PhysicalEnergy

namespace Karman.Wake
open MeasureTheory

theorem wave_eq_shift (a b : Oscillation) (ha : Y a) (hb : Y b)
    (h : ∀ᵐ y ∂spacetime, oscillatory a y = oscillatory b y) :
    waveform a = waveform b := by
  apply Lp.ext
  filter_upwards [waveform_ae ha, waveform_ae hb, h] with y hya hyb hy
  rw [hya, hyb, hy]

#print axioms wave_eq_shift

end Karman.Wake

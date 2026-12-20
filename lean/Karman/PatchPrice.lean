import Karman.PatchMove
import Karman.PatchBudget
import Karman.PatchScale
import Karman.StressSeries

namespace Karman.Wake
open JetData
noncomputable section

/-- Parameters used by `patchbound.bound`. The two vectors of numbers are the
six norms v and thirteen norms r after adding their shape errors. The scalar
fields have the names of the intermediate quantities in that computation.
There are no inequalities on these data. -/
structure Patch where
  trialNorm : ℕ → ℝ
  stressNorm : ℕ → ℝ
  distance : ℝ
  scale : ℝ
  diff : ℝ
  constantStress : ℝ
  diffStress : ℝ
  diffMass : ℝ
  flow : ℝ
  join : ℝ

namespace Patch
def extra (p : Patch) (S T : ℝ) :=
  S*p.diffStress + (H0*S/LC)^2*p.diff + T*T0*p.diffMass/0.186

def stress (p : Patch) (S T : ℝ) :=
  p.constantStress + p.extra S T +
    ∑ j ∈ (Finset.range 13).erase 0, p.stressNorm j * S ^ (degree j).1 * T ^ (degree j).2

def trial (p : Patch) (S T d : ℝ) :=
  p.distance + p.scale * (p.diff +
    (d * (p.trialNorm 1 + 2*S*p.trialNorm 3) + T * (p.trialNorm 2 + S*p.trialNorm 4 + T*p.trialNorm 5)))

/-- The first return value in oscillation/tools/patchbound.py:73–125. -/
def price (p : Patch) (S T d : ℝ) :=
  p.trial S T d + p.scale * (p.stress S T + p.flow + p.join) / 0.088

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def vector (v : ℕ → E) (s t : ℂ) (e : E) := (∑ j ∈ Finset.range 6, monoC s t j • v j) + e

theorem price_bound (p : Patch) (L : E →L[ℂ] E) (s t : ℂ) (S T d : ℝ)
    (hs : ‖s‖ ≤ S) (h₀ : ‖(pairS : ℂ)‖ ≤ S) (ht : ‖t‖ ≤ T) (hd : ‖s - (pairS : ℂ)‖ ≤ d)
    (W : E) (κ : ℂ) (v r : ℕ → E) (e c m f j : E)
    (hv : ∀ i, i < 6 → ‖v i‖ ≤ p.trialNorm i)
    (hr : ∀ i ∈ Finset.range 13, ‖r i‖ ≤ p.stressNorm i)
    (hw : ‖κ • (v 0 + (pairS:ℂ) • v 1 + (pairS:ℂ)^2 • v 3) - W‖ ≤ p.distance)
    (hk : ‖κ‖ ≤ p.scale) (he : ‖e‖ ≤ p.diff)
    (hL : L (vector v s t e) =
      (c + m + ∑ i ∈ (Finset.range 13).erase 0, monoC s t i • r i) + f + j)
    (hc : ‖c‖ ≤ p.constantStress) (hm : ‖m‖ ≤ p.extra S T)
    (hf : ‖f‖ ≤ p.flow) (hj : ‖j‖ ≤ p.join) :
    ‖κ • vector v s t e - W‖ + ‖L (κ • vector v s t e)‖ / 0.088 ≤ p.price S T d := by
  have move := patch_move v p.trialNorm W s pairS t κ S T d p.distance p.diff p.scale
    hv hs h₀ ht hd hw hk e he
  have ch := (norm_add_le c m).trans (add_le_add hc hm)
  have res := stress_series 13 r p.stressNorm s t S T hr hs ht
  exact patch_budget L _ W _ _ _ κ (p.stress S T) p.flow p.join p.scale (p.trial S T d)
    hL ((norm_add_le _ _).trans (add_le_add ch res)) hf hj hk move

#print axioms price_bound
end Patch
end
end Karman.Wake

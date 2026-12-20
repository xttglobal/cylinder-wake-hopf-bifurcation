import Karman.CentreSplit
import Karman.FarBlend

/-!
# The spline part of the base-change premise, split at the join

`BaseChangeCertified` (`CentreSplit.lean`) states λ_c|C(w) − C(λ_c)|₂ ≤ .304937|w − λ_c| on all of Ω. Its program
evidence (`notes/lean/base-change-premise.md`, `notes/lean/far-base-plan.md`) is of two kinds: the spline change of
`far.hpp` `Change::addcell` via `outer.cpp` (a certified computation), and beyond the mesh `wake.cpp:165–171`, which
uses literals that are written estimates. The two premises below are the certified computation alone, split as
`outer.cpp:16` splits it (`ch` for strips e < 167, `bch` for the join strips 167–173), so that the written part can
be proved in Lean (`FarOrder01`, `FarBlend`, `FarPolar`, `FarCauchy`) instead of assumed.

Program and records (`../karman` at fb00dd7): `rigour/verified/base/far.hpp:95–108` (`Change`: per cell,
470·(r_x + r_t) + Σ_{k≥1} 470(4/5)^{k−1}|(x_k, y_k)| over the lower strip radius for the velocity, `v`; the same sums of
the stream coefficients without the division, `p`), `outer.cpp:8–21`, record `repaired/outer.log:181` (job bc66fb9e):
`change 0.305390601503 … blend 0.0015649633 stream 0.27506801`; `sharp.py:23–25` (exact: λ_c/(2H) < 469.3 and
.305391·469.3/470 < .304937), record `repaired/sharp.txt` (job 2ab83e83, EXACT PASS). sha256: far.hpp 198b7859…,
outer.cpp a09341ad…, repaired/outer.log e97143d2…, sharp.py 59146d7e…, repaired/sharp.txt 9dfc6e60…. Ledger row S4.
The factor 470 ≥ λ_c/(2H) and (4/5)^{k−1} ≥ |u|^{k−1} for |w − λ_c| = 2H|u| ≤ .04 turn the coefficient sums into
λ_c|Δ·|/|w − λ_c| (`base.md:919–938`); the 2-norm is Euclidean, of (r⁻¹∂_θ, −∂_r) = e^{−ξ}(∂_θ, −∂_ξ).
-/

namespace Karman.Wake
open MeasureTheory Metric Filter Karman.BaseC

/-- (b) premise, ledger S4, mesh part: `ch.v` of `outer.cpp` on strips 0–166 (r < e^{bx 167}, where the matched stream
is the spline alone), rescaled by `sharp.py`. Cartesian form, as `BaseChangeCertified`. -/
def MeshChangeCertified : Prop :=
  ∀ᵐ x ∂(volume : Measure Point), x ∈ Ω → Real.log (radius x) < Base.bx 167 → ∀ w ∈ closedBall (LC : ℂ) 0.04,
    LC * vnorm (fun k => Base.baseFlowC w x k - Base.baseFlowC (LC : ℂ) x k) ≤ 0.304937 * ‖w - LC‖

/-- (b) premise, ledger S4, join part: on the join strips 167–173 (bx 167 ≤ ξ < bx 174) the spline stream I alone
(`interiorC`, without the blend weight): λ_c e^{−ξ}|ΔDI|₂ ≤ .0015649633|w − λ_c| (`bch.v`) wherever both I(w), I(λ_c)
are differentiable at (ξ, θ), and λ_c|ΔI| ≤ .27506801|w − λ_c| (`bch.p`). -/
def JoinSplineCertified : Prop :=
  ∀ ξ θ : ℝ, Base.bx 167 ≤ ξ → ξ < Base.bx 174 → 0 < θ → θ < Real.pi → ∀ w ∈ closedBall (LC : ℂ) 0.04,
    (DifferentiableAt ℝ (fun q : ℝ × ℝ => interiorC w q.1 q.2) (ξ, θ) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => interiorC (LC : ℂ) q.1 q.2) (ξ, θ) →
      LC * Real.exp (-ξ) *
        pn ((fderiv ℝ (fun q : ℝ × ℝ => interiorC w q.1 q.2) (ξ, θ) -
              fderiv ℝ (fun q : ℝ × ℝ => interiorC (LC : ℂ) q.1 q.2) (ξ, θ)) (1, 0))
           ((fderiv ℝ (fun q : ℝ × ℝ => interiorC w q.1 q.2) (ξ, θ) -
              fderiv ℝ (fun q : ℝ × ℝ => interiorC (LC : ℂ) q.1 q.2) (ξ, θ)) (0, 1))
        ≤ 0.0015649633 * ‖w - LC‖) ∧
    LC * ‖interiorC w ξ θ - interiorC (LC : ℂ) ξ θ‖ ≤ 0.27506801 * ‖w - LC‖

end Karman.Wake

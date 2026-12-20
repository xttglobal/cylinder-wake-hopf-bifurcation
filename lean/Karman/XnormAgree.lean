import Karman.JetAgree

namespace Karman.Wake
open MeasureTheory

private theorem component_lpNorm_agree {f g : Field ℝ} (h : f =ᵐ[dx] g) (k : Idx) (p : ENNReal) :
    lpNorm (fun x => f x k) p dx = lpNorm (fun x => g x k) p dx := by
  classical
  have hk : (fun x => f x k) =ᵐ[dx] (fun x => g x k) :=
    h.mono fun _ hx => congrFun hx k
  rw [lpNorm, lpNorm, eLpNorm_congr_ae hk]
  exact if_congr (aestronglyMeasurable_congr hk) rfl rfl

/-- The Galdi norm is independent of the representative of the velocity. -/
theorem xnorm_agree (q : ℝ) (a b : Jet ℝ) (ha : X₀ q a) (hb : X₀ q b)
    (hu : a.u =ᵐ[dx] b.u) : Xnorm q a = Xnorm q b := by
  have h := jet_agree a b ha.1.1 hb.1.1 hu
  have hd (i : Idx) : a.d i =ᵐ[dx] b.d i := h.mono fun _ hx => hx.2.1 i
  have hdd (i j : Idx) : a.dd i j =ᵐ[dx] b.dd i j := h.mono fun _ hx => hx.2.2 i j
  have h₁ (i : Idx) := component_lpNorm_agree (hd i)
  have h₂ (i j : Idx) := component_lpNorm_agree (hdd i j)
  simp only [Xnorm, Xcoords, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.map_cons, List.map_nil, component_lpNorm_agree hu, h₁, h₂]

#print axioms xnorm_agree

end Karman.Wake

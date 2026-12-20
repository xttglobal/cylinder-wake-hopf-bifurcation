import Karman.JetPairBound
import Karman.JetProjection
import Karman.JetColumns
import Karman.WideJoin
import Karman.WideScalar
import Karman.JetScale
import Karman.TrialAxes
import Karman.FirstJoint
namespace Karman.Wake
open Set Filter Metric MeasureTheory
open scoped Topology Real InnerProduct
open JetData

/-- Real and frozen tests in a full neighbourhood, with the same Gram estimate. -/
theorem cylinder_bands
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (realP : ℝ → StreamPencil E) (frozenP : ℝ → ℂ → StreamPencil E)
    (hLow : ∀ k ≤ 1, 0.98 * 1.00000001 < checkLow k)
    (hDegree : ∀ k ≤ 1, checkV k 2 + checkV k 4 + checkV k 5 < checkLow k * 0.99)
    (hOther : checkOther wideFee < 0.00000037)
    (weightU weightZ cκ dReal eReal fReal dFrozen eFrozen fFrozen : ℝ)
    (hKap : 0.186 * 1.00000001 < cκ)
    (hCol : (refCheck 0 dReal (T0*weightU/cκ) < 0.0128 ∧ refCheck 1 eReal (T0*weightZ/cκ) < 0.0054) ∧
      (refCheck 0 dFrozen (T0*weightU/cκ) < 0.0128 ∧ refCheck 1 eFrozen (T0*weightZ/cκ) < 0.0054))
    (hTotal : (totalCheck 0 dReal < 0.000121 ∧ totalCheck 1 eReal < 0.000189) ∧
      (totalCheck 0 dFrozen < 0.000149 ∧ totalCheck 1 eFrozen < 0.000270))
    (hScalar : fReal * 1.00000001 < 0.00000037 ∧ fFrozen * 1.00000001 < 0.00000079)
    (rotδ rotγ : ℕ → ℝ) (top : ℕ → Bool → ℝ)
    (hFirst : top 1 true < 0.160590 ∧ rotγ 1 < 0.000010 ∧
      1 + (rotδ 1)^2 < (1.00006:ℝ)^2 ∧
      (5404319552844595/18014398509481984:ℝ) - 0.000010 - 1.00006*(LC*0.00000048*92) > 0.2989)
    (R V : ℕ → ℕ → E)
    {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature]
    (em : E →ₗᵢ[ℂ] Feature) (rT : ℕ → ℕ → Feature)
    (hRiesz : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ u, inner ℂ u (R k i) = inner ℂ (em u) (rT k i))
    (hJet : JetCertified V em rT)
    {Stress : Type} [NormedAddCommGroup Stress] [InnerProductSpace ℂ Stress]
    {Mass : Type} [NormedAddCommGroup Mass] [InnerProductSpace ℂ Mass]
    (realData : ∀ l ∈ J, ∀ᶠ x in 𝓝 l, let A := realP x
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC (scaled x) t j • V 0 j) ∧
      (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star (scaled x : ℂ)) t j • V 1 j) ∧
      (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
      ∃ ι : E →ₗ[ℂ] Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / cκ) ∧
      (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
      ‖ι (A.U 0)‖ ≤ weightU ∧ ‖ι (A.Z 0)‖ ≤ weightZ ∧
      ∀ t ∈ closedBall (0:ℂ) 1, let s : ℂ := scaled x
        (∃ (n : ℕ) (B : E →L[ℂ] E) (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n))
             (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : E →L[ℂ] Stress) (g m : E → ℝ) (d : ℂ),
          (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
          (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotδ 1 : ℂ) * Complex.I ∧
          (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
            ((5404319552844595/18014398509481984:ℝ)-rotγ 1)*‖w‖^2 ≤
              (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
          (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
            0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
            (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
          (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → E)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((top 1 true-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
        ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i‖ ≤ dReal ∧
        ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
          ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i‖ ≤ eReal ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
          ∑ i ∈ Finset.range 13, monoC s t i • R 0 i)‖ ≤ fReal))
    (frozenData : ∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), let A := frozenP l z
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∀ t : ℂ, A.U t = ∑ j ∈ Finset.range 6, monoC ((z - (LC:ℂ)) / (H0:ℂ)) t j • V 0 j) ∧
      (∀ t : ℂ, A.Z t = ∑ j ∈ Finset.range 6, monoC (star ((z - (LC:ℂ)) / (H0:ℂ))) t j • V 1 j) ∧
      (∃ r q : ℂ, A.U 0 = r • A.u ∧ A.Z 0 = q • A.z) ∧
      ∃ ι : E →ₗ[ℂ] Mass, (∀ x, ‖ι x‖ ≤ ‖x‖ / cκ) ∧
      (∀ x y, inner ℂ y (A.M x) = (T0 : ℂ)*inner ℂ (ι y) (ι x)) ∧
      ‖ι (A.U 0)‖ ≤ weightU ∧ ‖ι (A.Z 0)‖ ≤ weightZ ∧
      ∀ t ∈ closedBall (0:ℂ) 1, let s : ℂ := (z - (LC:ℂ)) / (H0:ℂ)
        (∃ (n : ℕ) (B : E →L[ℂ] E) (Λ : E →L[ℂ] EuclideanSpace ℂ (Fin n))
             (f : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (P : E →L[ℂ] Stress) (g m : E → ℝ) (d : ℂ),
          (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, g v ≤ ‖v‖) ∧ (∀ v, m v ≤ ‖v‖ / 0.186) ∧
          (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ m v) ∧ d = 1 - (rotδ 1 : ℂ) * Complex.I ∧
          (∀ w, ∃ z : ℂ, ‖z‖ ≤ LC*0.00000048*92 * ‖w‖^2 ∧
            ((5404319552844595/18014398509481984:ℝ)-rotγ 1)*‖w‖^2 ≤
              (d * (inner ℂ w (A.op t w) + z)).re + ‖Λ w‖^2) ∧
          (∀ x y, ‖inner ℂ y ((A.op t - B) x)‖ ≤
            0.03901 / (LC - 0.03901) * g x * g y + LC * 92 * 0.00000048 * ‖x‖ * ‖y‖ +
            (0.32 * 0.03901 + LC * 0.0000034) * m x * g y + 0.005668 * m x * m y) ∧
          (∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (Y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
             (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (e : ℝ)
             (v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → E)
             (T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n') → Stress),
            (∀ x y w, inner ℂ x (Λ w) - inner ℂ (B (v x y)) w = inner ℂ (T x y) (P w)) ∧
            (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
              ((5404319552844595/36028797018963968:ℝ) * m (v x y))^2 ≤
              ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
            (∀ x, f x = 0 → 0 ≤ (inner ℂ x (((top 1 true-e : ℝ) •
                ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) - S) x)).re))) ∧
        ‖A.op t (A.U t) - ∑ i ∈ Finset.range 13, monoC s t i • R 0 i‖ ≤ dFrozen ∧
        ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t)) -
          ∑ i ∈ Finset.range 13, monoC (star s) (star t) i • R 1 i‖ ≤ eFrozen ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t) -
          ∑ i ∈ Finset.range 13, monoC s t i • R 0 i)‖ ≤ fFrozen)) :
    (∀ l ∈ J, ∀ᶠ x in 𝓝 l, let A := realP x
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∃ (r s : ℂ) (v w y z : E),
        (∀ t : ℂ, A.U t = r • A.u + t • v + t^2 • w) ∧ ‖v‖ + ‖w‖ < ‖r • A.u‖ ∧
        (∀ t : ℂ, A.Z t = s • A.z + t • y + t^2 • z) ∧ ‖y‖ + ‖z‖ < ‖s • A.z‖) ∧
      ∀ t ∈ closedBall (0:ℂ) 1,
        ‖A.op t A.u‖ ≤ 0.0128 ∧ ‖ContinuousLinearMap.adjoint (A.op t) A.z‖ ≤ 0.0054 ∧
        (∀ x y : E, (∀ p q : ℂ, ‖A.op t (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
          ¬ LinearIndependent ℂ ![x, y]) ∧
        (∀ K : E →L[ℂ] E, IsCompactOperator K →
          Function.Injective (A.op t + K) → Function.Surjective (A.op t + K)) ∧
        ‖A.op t (A.U t)‖ ≤ 0.000121 ∧ ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ 0.000189 ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + 0.00000037)) ∧
    (∀ l ∈ J, ∀ᶠ z in 𝓝ˢ (closedBall (l:ℂ) 0.014), let A := frozenP l z
      (‖A.u‖ = 1 ∧ ‖A.z‖ = 1 ∧
      (∃ (r s : ℂ) (v w y z : E),
        (∀ t : ℂ, A.U t = r • A.u + t • v + t^2 • w) ∧ ‖v‖ + ‖w‖ < ‖r • A.u‖ ∧
        (∀ t : ℂ, A.Z t = s • A.z + t • y + t^2 • z) ∧ ‖y‖ + ‖z‖ < ‖s • A.z‖) ∧
      ∀ t ∈ closedBall (0:ℂ) 1,
        ‖A.op t A.u‖ ≤ 0.0128 ∧ ‖ContinuousLinearMap.adjoint (A.op t) A.z‖ ≤ 0.0054 ∧
        (∀ x y : E, (∀ p q : ℂ, ‖A.op t (p • x + q • y)‖ ≤ 0.090 * ‖p • x + q • y‖) →
          ¬ LinearIndependent ℂ ![x, y]) ∧
        (∀ K : E →L[ℂ] E, IsCompactOperator K →
          Function.Injective (A.op t + K) → Function.Surjective (A.op t + K)) ∧
        ‖A.op t (A.U t)‖ ≤ 0.000149 ∧ ‖ContinuousLinearMap.adjoint (A.op t) (A.Z (star t))‖ ≤ 0.000270 ∧
        ‖inner ℂ (A.Z (star t)) (A.op t (A.U t)) - directLead*t‖ ≤ 0.00000037 + 0.00000079)) := by
  obtain ⟨hWr,hgp,hR,hV₀,hV₁,hP⟩ := jet_columns R V em rT hRiesz hJet
  constructor
  · intro l hj
    filter_upwards [realData l hj, (jet_scale hj).1] with x h hs
    obtain ⟨hu,hz,hU,hZ,hr,ι,hi,hM,ha,hb',hb⟩ := h
    refine ⟨hu,hz,(trial_axes (realP x) V _ hs hV₀ hV₁ hLow hDegree hU hZ hr).2.2,?_⟩
    intro t ht
    obtain ⟨⟨n,B,Λ,f,P,g,m,d,hP',hg,hm,hg₀,hm₀,hd,hc,hΔ,hG⟩,_,_,hf'⟩ := hb t ht
    obtain ⟨n',X,Y,S,e,v,T,hid,hj',hs'⟩ := hG
    have h := first_joint _ B Λ f P g m d hP' hg hm hg₀ hm₀ _ _ _ hd hFirst.1 hFirst.2.1
      hFirst.2.2.1 hFirst.2.2.2 hc hΔ X Y S e v T hid hj' hs'
    obtain ⟨hu',hz',hu'',hz''⟩ := wide_join (realP x) V R _ hs hV₀ hV₁ hWr hLow hu hz hU hZ hr
      ι cκ weightU weightZ dReal eReal _ _ (lt_trans (by norm_num) hKap) hi hM ha hb'
      hCol.1 hTotal.1 (fun t ht => ⟨(hb t ht).2.1,(hb t ht).2.2.1⟩) t ht
    exact ⟨hu',hz',h.1,h.2,hu'',hz'',wide_scalar _ R V _ t hs (mem_closedBall_zero_iff.mp ht)
      _ _ (hU t) (hZ (star t)) hgp hOther _ _ hScalar.1 hf'⟩
  · intro l hj
    filter_upwards [frozenData l hj, (jet_scale hj).2] with x h hs
    obtain ⟨hu,hz,hU,hZ,hr,ι,hi,hM,ha,hb',hb⟩ := h
    refine ⟨hu,hz,(trial_axes (frozenP l x) V _ hs hV₀ hV₁ hLow hDegree hU hZ hr).2.2,?_⟩
    intro t ht
    obtain ⟨⟨n,B,Λ,f,P,g,m,d,hP',hg,hm,hg₀,hm₀,hd,hc,hΔ,hG⟩,_,_,hf'⟩ := hb t ht
    obtain ⟨n',X,Y,S,e,v,T,hid,hj',hs'⟩ := hG
    have h := first_joint _ B Λ f P g m d hP' hg hm hg₀ hm₀ _ _ _ hd hFirst.1 hFirst.2.1
      hFirst.2.2.1 hFirst.2.2.2 hc hΔ X Y S e v T hid hj' hs'
    obtain ⟨hu',hz',hu'',hz''⟩ := wide_join (frozenP l x) V R _ hs hV₀ hV₁ hWr hLow hu hz hU hZ hr
      ι cκ weightU weightZ dFrozen eFrozen _ _ (lt_trans (by norm_num) hKap) hi hM ha hb'
      hCol.2 hTotal.2 (fun t ht => ⟨(hb t ht).2.1,(hb t ht).2.2.1⟩) t ht
    exact ⟨hu',hz',h.1,h.2,hu'',hz'',wide_scalar _ R V _ t hs (mem_closedBall_zero_iff.mp ht)
      _ _ (hU t) (hZ (star t)) hgp hOther _ _ hScalar.2 hf'⟩

#print axioms cylinder_bands
end Karman.Wake

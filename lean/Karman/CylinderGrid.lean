import Karman.GridJoin
import Karman.JetProjection
import Karman.GridNode
import Karman.GridTwoNorm
import Karman.PolyBlend

namespace Karman.Wake
open JetData MeasureTheory

/-- Apply the Gram estimate and the dot product bound in both trial orders.
The printed quadrature error in runs/jetC.log is the binary float q. The
inequality on the exact Gram discrepancy is a separate premise. -/
theorem cylinder_grid
    {Feature : Type} [NormedAddCommGroup Feature] [InnerProductSpace ℂ Feature]
    (r₀ v₀ : ℕ → ℕ → Feature)
    (z w : Fin 18 → ℝ) (A : Fin 18 → Fin 18 → ℝ)
    (e m M q : ℝ)
    (hGram : Function.Injective z ∧
      (∀ i j, A i j = (∫ t in Set.Icc (0 : ℝ) 1, (Lagrange.basis Finset.univ z i).eval t *
      (Lagrange.basis Finset.univ z j).eval t) - if i = j then w i else 0) ∧
      0 ≤ e ∧
      0 < m ∧
      m ≤ M ∧
      (∀ i, m ≤ w i) ∧
      (∑ i, ∑ j, A i j ^ 2) ≤ e ^ 2 ∧
      e * (2 * M + e) / m ^ 2 ≤ q)
    (hQuad : q = 1219134578510647 / 618970019642690137449562112)
    (hGrid : ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      let x := if k = 0 then v₀ (1-k) j else r₀ k i
      let y := if k = 0 then r₀ k i else v₀ (1-k) j
      let r := if k = 0 then vv (1-k) j else rr k i
      let v := if k = 0 then rr k i else vv (1-k) j
      ∃ (a b : Feature) (N : ℕ) (P Q : Fin N → ℝ → ℝ → ℂ),
      (∀ k, Continuous (Function.uncurry (P k))) ∧
      (∀ k y, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, P k t y = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      (∀ k i, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, P k (z i) t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      (∀ k, Continuous (Function.uncurry (Q k))) ∧
      (∀ k y, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, Q k t y = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      (∀ k i, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, Q k (z i) t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      (∀ α β : ℂ, let R := fun k s t => α * P k s t + β * Q k s t
      ‖α • x + β • y‖ ^ 2 = (∑ k, ∫ t in Set.Icc (0:ℝ) 1, ∫ s in Set.Icc (0:ℝ) 1, ‖R k s t‖ ^ 2) ∧
      ‖α • a + β • b‖ ^ 2 = ∑ k, ∑ i, w i * ∑ j, w j * ‖R k (z i) (z j)‖ ^ 2) ∧
      0 ≤ r ∧ 0 ≤ v ∧
      |r ^ 2 - ‖a‖ ^ 2| ≤ 0.000000001 * ‖a‖ ^ 2 ∧
      |v ^ 2 - ‖b‖ ^ 2| ≤ 0.000000001 * ‖b‖ ^ 2 ∧
      (∃ (n : ℕ) (u v t : Fin n → ℂ), (∑ i, ‖u i‖^2) = ‖a‖^2 ∧ (∑ i, ‖v i‖^2) = ‖b‖^2 ∧
      inner ℂ a b = ∑ i, star (u i) * v i ∧ pairing k i j = ∑ i, t i ∧
      (∀ i, ‖star (u i) * v i - t i‖ ≤ 9.99e-9*‖u i‖*‖v i‖ + 1/10^160) ∧ n ≤ 10^20)) :
    ∀ k ≤ 1, ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 6,
      (‖(if k = 0 then inner ℂ (v₀ (1-k) j) (r₀ k i) else inner ℂ (r₀ k i) (v₀ (1-k) j)) -
        pairing k i j‖ ≤ 0.00000001 * rr k i * vv (1-k) j + 1 / 10 ^ 140) ∧
      ‖r₀ k i‖ ≤ 1.00000001 * rr k i ∧ ‖v₀ (1-k) j‖ ≤ 1.00000001 * vv (1-k) j ∧
      (j = 0 → vv (1-k) j ≤ 1.000000001 * ‖v₀ (1-k) j‖) := by
  obtain ⟨hz,ha,he,hm,hM,hw,hA,hq⟩ := hGram
  have hp : 0 ≤ q := by rw [hQuad]; norm_num
  have hq' : q ≤ 2e-12 := by rw [hQuad]; norm_num
  intro k hk i hi j hj
  obtain ⟨a,b,N,P,Q,hp₀,hp₁,hp₂,hq₀,hq₁,hq₂,hs,hr,hv₀,he₁,he₂,hd⟩ := hGrid k hk i hi j hj
  obtain ⟨hu,hur⟩ := grid_node hr (norm_nonneg a) he₁
  obtain ⟨hv,hvr⟩ := grid_node hv₀ (norm_nonneg b) he₂
  let x := if k = 0 then v₀ (1-k) j else r₀ k i
  let y := if k = 0 then r₀ k i else v₀ (1-k) j
  have h : ∀ α β : ℂ, ∃ (N : ℕ) (P : Fin N → ℝ → ℝ → ℂ),
      (∀ k, Continuous (Function.uncurry (P k))) ∧
      (∀ k y, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, P k t y = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      (∀ k i, ∃ a b : Polynomial ℝ, a.degree < 18 ∧ b.degree < 18 ∧
        ∀ t, P k (z i) t = ((a.eval t : ℝ) : ℂ) + ((b.eval t : ℝ) : ℂ) * Complex.I) ∧
      ‖α • x + β • y‖ ^ 2 = (∑ k, ∫ t in Set.Icc (0:ℝ) 1, ∫ s in Set.Icc (0:ℝ) 1, ‖P k s t‖ ^ 2) ∧
      ‖α • a + β • b‖ ^ 2 = ∑ k, ∑ i, w i * ∑ j, w j * ‖P k (z i) (z j)‖ ^ 2 := by
    intro α β
    exact ⟨N,fun k s t => α * P k s t + β * Q k s t,
      fun k => (continuous_const.mul (hp₀ k)).add (continuous_const.mul (hq₀ k)),
      fun k y => poly_blend (fun t => P k t y) (fun t => Q k t y) α β (hp₁ k y) (hq₁ k y),
      fun k i => poly_blend (P k (z i)) (Q k (z i)) α β (hp₂ k i) (hq₂ k i),hs α β⟩
  have hn := grid_two_norm x y a b _ _ z w A e m M q hz ha he hm hM hw hA hq hp hq' h hu hv
  have hxn := grid_base_norm (norm_nonneg x) hur hn.1.2
  have hyn := grid_base_norm (norm_nonneg y) hvr hn.2.2
  have h₀ := grid_join _ _ a b _ _ (pairing k i j) z w A e m M q hz ha he hm hM hw hA hq hp hq'
    h hu hv hd
  dsimp only [x, y] at h₀ hn hxn hyn
  by_cases hk₀ : k = 0
  · simp only [if_pos hk₀] at h₀ hn hxn ⊢
    rw [mul_right_comm] at h₀
    exact ⟨h₀,hn.2.1,hn.1.1,fun _ => hxn⟩
  · simp only [if_neg hk₀] at h₀ hn hyn ⊢
    exact ⟨h₀,hn.1.1,hn.2.1,fun _ => hyn⟩

#print axioms cylinder_grid
end Karman.Wake


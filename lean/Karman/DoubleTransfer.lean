import Karman.DoubleData
import Karman.DoubleExpand
import Karman.JetPairProj

namespace Karman.Wake

/-- Transfer bounds on three ambient columns to the quadratic residual
represented by their pairings with isometrically embedded test vectors. -/
theorem double_transfer {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (D : DoubleData) (X V : Fin 10 → G) (I : E →ₗᵢ[ℂ] G)
    (hn : ∀ i, ‖V i‖ ≤ D.n i) (he : ∀ i, ‖X i - V i‖ ≤ D.e i)
    (i j k : Fin 10) (x b f A U W : E) (l r : ℝ)
    (hl : |l - 23.46396844| ≤ doubleDL)
    (h₀ : ∀ z, inner ℂ z (b - A - (23.46396844:ℝ) • U -
      (23.46396844*((23.46396844-LC)/H0)) • W) = inner ℂ (I z) (X i))
    (h₁ : ∀ z, inner ℂ z (f - U - ((23.46396844-LC)/H0+23.46396844*(1/H0)) • W) =
      inner ℂ (I z) (X j))
    (h₂ : ∀ z, inner ℂ z ((-(1/H0)) • W) = inner ℂ (I z) (X k))
    (hr : ‖x - (b + (l-23.46396844) • f - A - l • U - (l*((l-LC)/H0)) • W)‖ ≤ r) :
    ‖x‖ ≤ D.a i + doubleDL*D.a j + doubleDL^2*D.a k + r := by
  have bound (p : Fin 10) (y : E) (h : ∀ z, inner ℂ z y = inner ℂ (I z) (X p)) :
      ‖y‖ ≤ D.a p :=
    (jet_pair_proj I y y (X p) h).1.trans
      ((norm_le_norm_add_norm_sub' (X p) (V p)).trans (add_le_add (hn p) (he p)))
  refine double_expand x b f A U W l 23.46396844 ((23.46396844-LC)/H0) (1/H0)
    doubleDL (D.a i) (D.a j) (D.a k) r hl (bound i _ h₀) (bound j _ h₁) (bound k _ h₂) ?_
  have hs : (l-LC)/H0 = (23.46396844-LC)/H0 + (l-23.46396844)*(1/H0) := by ring
  rw [← hs]
  exact hr

#print axioms double_transfer

end Karman.Wake

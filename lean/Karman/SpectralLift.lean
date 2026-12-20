import Karman.ZeroVel
import Karman.ShiftWeak
import Karman.ParityRecon
import Karman.VelocityNull
import Karman.HighEmbed
import Karman.MovePair

namespace Karman.Wake
open MeasureTheory

/-- Both parity restrictions of the projected equation, with a dense set of
velocity tests in the first parity and linear recombination of velocities. -/
theorem spectral_lift {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (l : ℝ) (u : Jet ℝ) (z : ℂ) (K N W : E →L[ℂ] E) (V : Jet ℂ → E)
    (Yo : Jet ℂ → G) (Q : G →L[ℂ] G)
    (data : ∃ (P : Field ℂ → E) (R : Field ℂ → G) (S : Set E)
        (U : E →ₗ[ℂ] Field ℂ) (Y : G →ₗ[ℂ] Field ℂ),
      (∀ f, ∀ p : Pressure ℂ, D1 2 p → f =ᵐ[dx] p.grad → P f = 0 ∧ R f = 0) ∧
      (∀ v w, Z v → Z w → H₂ v.u → H₂ w.u →
        P (fun x k => lin l u v x k - z * v.u x k - w.u x k) =
          K (V v) + z • N (V v) + (l : ℂ) • W (V v) + N (V w)) ∧
      (∀ v, Z v → H₂ v.u → R (fun x k => lin l u v x k - z * v.u x k) = Q (Yo v)) ∧
      Dense S ∧ (∀ v, Z v → ∀ y ∈ S, ∃ g : Point → (Idx → ℂ),
        inner ℂ y (V v) = ∫ x, ∑ i, star (g x i) * v.u x i ∂dx) ∧
      (∀ v, Z v → v.u =ᵐ[dx] U (V v) + Y (Yo v))) :
    (∀ v w, Z w → Shifted l u z v w.u →
      K (V v) + z • N (V v) + (l : ℂ) • W (V v) = -N (V w)) ∧
    (∃ v, Z v ∧ v.u = 0 ∧ V v = 0) ∧
    (∀ v, Z v → v.u =ᵐ[dx] 0 → V v = 0) ∧
    (∀ v w, Z v → Z w → ∀ c : ℂ, V w = c • V v → Yo w = c • Yo v → w.u =ᵐ[dx] c • v.u) ∧
    (∀ v, Shifted l u z v 0 → Q (Yo v) = 0) := by
  obtain ⟨P,R,S,U,Y,hp,hP,hR,hS,hV,hr⟩ := data
  have hz := velocity_null V S hS hV
  obtain ⟨v,hv,hzero⟩ := zero_vel
  refine ⟨shift_weak l u z K N W V P (fun f p h e => (hp f p h e).1) hP,
    ⟨v,hv,hzero,hz v hv (Filter.EventuallyEq.of_eq hzero)⟩,hz,parity_recon V Yo U Y hr,?_⟩
  rintro a ⟨ha,hu,_,p,hgrad,he⟩
  rw [← hR a ha hu]
  refine (hp _ p hgrad ?_).2
  filter_upwards [he] with x hx
  funext k
  simpa using hx k

#print axioms spectral_lift
end Karman.Wake

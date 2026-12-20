import Karman.Statement

/-!
# Galdi spaces on an exterior domain

The domain is a parameter of the restricted measure and of the test functions.
The unit-disc specializations reduce to the definitions in `Karman.Statement`.
-/

noncomputable section
namespace Karman.Wake.Exterior

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable (D : Set Point) {𝕜 : Type} [RCLike 𝕜]

def dx : Measure Point := volume.restrict D

def Weak (i : Idx) (f g : Point → 𝕜) (S : Set Point := D) : Prop :=
  LocallyIntegrableOn f S (dx D) ∧ LocallyIntegrableOn g S (dx D) ∧
  ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    (∫ x, partialD i φ x • f x ∂(dx D)) = -(∫ x, φ x • g x ∂(dx D))

def Derivatives (v : Jet 𝕜) : Prop :=
  (∀ i k, Weak D i (fun x => v.u x k) (fun x => v.d i x k)) ∧
  ∀ i j k, Weak D i (fun x => v.d j x k) (fun x => v.dd i j x k)

/-- Integration by parts through the wall for the zero extension of v − b. -/
def Trace (v : Jet 𝕜) (b : Idx → 𝕜) : Prop :=
  ∀ i k, Weak D i (fun x => v.u x k - b k) (fun x => v.d i x k) univ

def Solenoidal (v : Jet 𝕜) := ∀ᵐ x ∂(dx D), v.d 0 x 0 + v.d 1 x 1 = 0

def D1 (q : ℝ) (p : Pressure 𝕜) : Prop :=
  (∀ i, Weak D i p.p (fun x => p.grad x i)) ∧ MemLp p.grad (.ofReal q) (dx D)

def X (q : ℝ) (v : Jet ℝ) :=
  Derivatives D v ∧ ∀ a ∈ Xcoords q v, MemLp a.2 (.ofReal a.1) (dx D)

def X₀ (q : ℝ) (v : Jet ℝ) := X D q v ∧ Solenoidal D v ∧ Trace D v 0

def Test (f : Field 𝕜) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ D ∧
  ∀ x, partialD 0 f x 0 + partialD 1 f x 1 = 0

def H₂ (f : Field 𝕜) : Prop :=
  MemLp f 2 (dx D) ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : Field 𝕜, Test D φ ∧ lpNorm (f - φ) 2 (dx D) < ε

def Z (v : Jet 𝕜) : Prop :=
  Derivatives D v ∧ MemLp v.u 2 (dx D) ∧ (∀ i, MemLp (v.d i) 2 (dx D)) ∧
  (∀ i j, MemLp (v.dd i j) 2 (dx D)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ φ : Field 𝕜, Test D φ ∧ ∀ i, lpNorm (v.d i - partialD i φ) 2 (dx D) < ε) ∧
  Trace D v 0

/-- Graph of A − z on H₂, with the Helmholtz gradient written explicitly. -/
def Shifted (l : ℝ) (u : Jet ℝ) (z : ℂ) (v : Jet ℂ) (f : Field ℂ) : Prop :=
  Z D v ∧ H₂ D v.u ∧ H₂ D f ∧ ∃ p : Pressure ℂ, D1 D 2 p ∧
  ∀ᵐ x ∂(dx D), ∀ k, lin l u v x k - z * v.u x k = f x k + p.grad x k

def Simple (l : ℝ) (u : Jet ℝ) (z : ℂ) : Prop :=
  ∃ v, Shifted D l u z v 0 ∧ ¬ v.u =ᵐ[dx D] 0 ∧
    (∀ w, Shifted D l u z w 0 → ∃ c : ℂ, w.u =ᵐ[dx D] c • v.u) ∧
    ¬ ∃ w, Shifted D l u z w v.u

def Resolvent (l : ℝ) (u : Jet ℝ) (z : ℂ) : Prop :=
  (∀ f, H₂ D f → ∃ v, Shifted D l u z v f) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ v f, Shifted D l u z v f → lpNorm v.u 2 (dx D) ≤ C * lpNorm f 2 (dx D)) ∧
  ∀ v w f, Shifted D l u z v f → Shifted D l u z w f → v.u =ᵐ[dx D] w.u

theorem X_unit (q : ℝ) (v : Jet ℝ) : X Ω q v ↔ Karman.Wake.X q v := Iff.rfl

theorem shifted_unit (l : ℝ) (v : Jet ℝ) (z : ℂ) (w : Jet ℂ) (f : Field ℂ) :
    Shifted Ω l v z w f ↔ Karman.Wake.Shifted l v z w f := Iff.rfl

theorem resolvent_unit (l : ℝ) (v : Jet ℝ) (z : ℂ) :
    Resolvent Ω l v z ↔ Karman.Wake.Resolvent l v z := Iff.rfl

#print axioms X_unit
#print axioms shifted_unit
#print axioms resolvent_unit

end Karman.Wake.Exterior

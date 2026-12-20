import Karman.ParitySplit

/-! # The factorisation clause joined over the parities

Spec `notes/lean/parity-split-spec.md`, item 5. For the joined rows Λ = `Parity.joinΛ J Λe Λo` (ParitySplit.lean),
an even and an odd factorisation datum give the factorisation clause of `Freq.lowCore` (LowWire.lean) and of
`centreCore` (CentreBand.lean). With `lowCore_lower_of_parity` this gives `lowCore` as a whole from per-parity
statements (`lowCore_of_parity`), and `centreCore centreB` likewise (`centreCore_of_parity`).

Data per parity p: rows Λ_p, X_p, Y_p, S_p, e_p, v_p, T_p with v_p x y in the p-eigenspace of J, the identity
⟨x, Λ_p w⟩ − ⟨A v_p, w⟩ = ⟨T_p, P w⟩ for w in the p-eigenspace, the norm bound, and M_p − e_p − S_p ≥ 0 with M_p ≤ M.
P : H →L St intertwines J with an involutive isometry R of St (P ∘ J = R ∘ P). The joined datum:
x = append x_e x_o, X = X_e ⊕ X_o, Y = Y_e ⊕ Y_o, v = v_e + v_o, T = P_e^R T_e + P_o^R T_o, e = 0,
S = (S_e + e_e) ⊕ (S_o + e_o).
-/

noncomputable section
namespace Karman.Wake
namespace VK
open MeasureTheory

namespace Parity

/-! ## Rows: splitting ℂ^{m+n} -/

/-- x ↦ (x ∘ castAdd, x ∘ natAdd), from ℂ^{m+n} to ℂ^m × ℂ^n. -/
def splitL (m n : ℕ) :
    EuclideanSpace ℂ (Fin (m + n)) →ₗ[ℂ] (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) where
  toFun x := (WithLp.toLp 2 (fun i => x (Fin.castAdd n i)), WithLp.toLp 2 (fun j => x (Fin.natAdd m j)))
  map_add' x y := by refine Prod.ext ?_ ?_ <;> ext i <;> simp
  map_smul' c x := by refine Prod.ext ?_ ?_ <;> ext i <;> simp

theorem append_split {m n : ℕ} (x : EuclideanSpace ℂ (Fin (m + n))) : appendL m n (splitL m n x) = x := by
  ext i
  induction i using Fin.addCases <;> simp [appendL, splitL, Fin.append_left, Fin.append_right]

theorem split_append {m n : ℕ} (p : EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) :
    splitL m n (appendL m n p) = p := by
  refine Prod.ext ?_ ?_ <;> ext i <;> simp [appendL, splitL, Fin.append_left, Fin.append_right]

theorem exists_append {m n : ℕ} (x : EuclideanSpace ℂ (Fin (m + n))) : ∃ p, appendL m n p = x :=
  ⟨_, append_split x⟩

theorem inner_appendL {m n : ℕ} (p q : EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) :
    inner ℂ (appendL m n p) (appendL m n q) = inner ℂ p.1 q.1 + inner ℂ p.2 q.2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  simp [appendL, Fin.append_left, Fin.append_right]

/-- `appendL` as a linear equivalence. -/
def appendE (m n : ℕ) :
    (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (m + n)) :=
  LinearEquiv.ofLinear (appendL m n) (splitL m n) (LinearMap.ext fun x => append_split x)
    (LinearMap.ext fun p => split_append p)

/-- The block-diagonal equivalence X_e ⊕ X_o. -/
def diagE {m n : ℕ} (Xe : EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (Xo : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (m + n)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (m + n)) :=
  (appendE m n).symm ≪≫ₗ ((Xe.prodCongr Xo) ≪≫ₗ appendE m n)

theorem diagE_append {m n : ℕ} (Xe : EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (Xo : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)) (a b) :
    diagE Xe Xo (appendL m n (a, b)) = appendL m n (Xe a, Xo b) := by
  show appendL m n ((Xe.prodCongr Xo) (splitL m n (appendL m n (a, b)))) = _
  rw [split_append]
  rfl

/-- The block-diagonal map Y_e ⊕ Y_o. -/
def diagL {m n m' n' : ℕ} (Ye : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m'))
    (Yo : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n')) :
    EuclideanSpace ℂ (Fin (m + n)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m' + n')) :=
  (appendL m' n').comp ((Ye.prodMap Yo).comp (splitL m n))

theorem diagL_append {m n m' n' : ℕ} (Ye : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m'))
    (Yo : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n')) (a b) :
    diagL Ye Yo (appendL m n (a, b)) = appendL m' n' (Ye a, Yo b) := by
  show appendL m' n' ((Ye.prodMap Yo) (splitL m n (appendL m n (a, b)))) = _
  rw [split_append]
  rfl

/-- The block-diagonal operator S_e ⊕ S_o, continuous. -/
def diagC {m n : ℕ} (Se : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (So : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (m + n)) →L[ℂ] EuclideanSpace ℂ (Fin (m + n)) :=
  LinearMap.toContinuousLinearMap (diagL Se.toLinearMap So.toLinearMap)

theorem diagC_append {m n : ℕ} (Se : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (So : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (a b) :
    diagC Se So (appendL m n (a, b)) = appendL m n (Se a, So b) := by
  rw [diagC, LinearMap.coe_toContinuousLinearMap', diagL_append]
  rfl

theorem joinΛ_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : H ≃ₗᵢ[ℂ] H)
    {ne no : ℕ} (Λe : H →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : H →L[ℂ] EuclideanSpace ℂ (Fin no)) (w : H) :
    joinΛ J Λe Λo w = appendL ne no (Λe (pe J w), Λo (po J w)) := rfl

/-! ## Two real-part identities -/

theorem re_inner_sub_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : ℝ)
    (S : E →L[ℂ] E) (x : E) :
    (inner ℂ x ((r • ContinuousLinearMap.id ℂ E - S) x)).re = r * ‖x‖ ^ 2 - (inner ℂ x (S x)).re := by
  have hx : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_right, ← Complex.coe_smul, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hx]

theorem re_inner_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (c : ℝ)
    (S : E →L[ℂ] E) (x : E) :
    (inner ℂ x ((S + (c : ℂ) • ContinuousLinearMap.id ℂ E) x)).re = (inner ℂ x (S x)).re + c * ‖x‖ ^ 2 := by
  have hx : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hx]

/-! ## The abstract join -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : H ≃ₗᵢ[ℂ] H}
variable {St : Type*} [NormedAddCommGroup St] [InnerProductSpace ℂ St]

theorem norm_pe_sq_le (hJ : ∀ x, J (J x) = x) (a : H) : ‖pe J a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have h := norm_sq_split hJ a
  have : 0 ≤ ‖po J a‖ ^ 2 := by positivity
  linarith

theorem norm_po_sq_le (hJ : ∀ x, J (J x) = x) (a : H) : ‖po J a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have h := norm_sq_split hJ a
  have : 0 ≤ ‖pe J a‖ ^ 2 := by positivity
  linarith

theorem norm_pe_add_po_sq (hJ : ∀ x, J (J x) = x) (a b : H) :
    ‖pe J a + po J b‖ ^ 2 = ‖pe J a‖ ^ 2 + ‖po J b‖ ^ 2 := by
  rw [norm_sq_split hJ (pe J a + po J b), map_add, map_add, pe_pe hJ, pe_po hJ, po_pe hJ, po_po hJ,
    add_zero, zero_add]

theorem pe_even_add_odd {a b : H} (ha : J a = a) (hb : J b = -b) : pe J (a + b) = a := by
  rw [map_add, pe_of_even ha, pe_of_odd hb, add_zero]

theorem po_even_add_odd {a b : H} (ha : J a = a) (hb : J b = -b) : po J (a + b) = b := by
  rw [map_add, po_of_even ha, po_of_odd hb, zero_add]

/-- P ∘ P_e = P_e^R ∘ P when P ∘ J = R ∘ P. -/
theorem map_pe_intertwine {R : St ≃ₗᵢ[ℂ] St} (P : H →L[ℂ] St) (hPR : ∀ w, P (J w) = R (P w)) (w : H) :
    P (pe J w) = pe R (P w) := by
  rw [pe_apply, pe_apply, map_smul, map_add, hPR]

theorem map_po_intertwine {R : St ≃ₗᵢ[ℂ] St} (P : H →L[ℂ] St) (hPR : ∀ w, P (J w) = R (P w)) (w : H) :
    P (po J w) = po R (P w) := by
  rw [po_apply, po_apply, map_smul, map_sub, hPR]

/-- **The factorisation clause joined over the parities** (abstract form). The positivity of M − e − S is joined
under per-parity side conditions `Ce`, `Co` on the blocks of x (`True` for `lowCore`, a kernel condition for
`centreCore`). -/
theorem join_factor (hJ : ∀ x, J (J x) = x) (A : H →L[ℂ] H) (hA : ∀ x, J (A x) = A (J x))
    (m : H → ℝ) (hm : ∀ w, m w ^ 2 = m (pe J w) ^ 2 + m (po J w) ^ 2)
    (P : H →L[ℂ] St) (R : St ≃ₗᵢ[ℂ] St) (hR : ∀ s, R (R s) = s) (hPR : ∀ w, P (J w) = R (P w))
    (c₁ c₂ M : ℝ) {ne no ne' no' : ℕ}
    (Λe : H →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : H →L[ℂ] EuclideanSpace ℂ (Fin no))
    (Xe : EuclideanSpace ℂ (Fin ne') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Xo : EuclideanSpace ℂ (Fin no') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Ye : EuclideanSpace ℂ (Fin ne) →ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Yo : EuclideanSpace ℂ (Fin no) →ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Se : EuclideanSpace ℂ (Fin ne) →L[ℂ] EuclideanSpace ℂ (Fin ne))
    (So : EuclideanSpace ℂ (Fin no) →L[ℂ] EuclideanSpace ℂ (Fin no)) (ee eo Me Mo : ℝ)
    (ve : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → H)
    (vo : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → H)
    (Te : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → St)
    (To : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → St)
    (Ce : EuclideanSpace ℂ (Fin ne) → Prop) (Co : EuclideanSpace ℂ (Fin no) → Prop)
    (hMe : Me ≤ M) (hMo : Mo ≤ M)
    (hve : ∀ x y, J (ve x y) = ve x y) (hvo : ∀ x y, J (vo x y) = -vo x y)
    (hide : ∀ x y w, J w = w → inner ℂ x (Λe w) - inner ℂ (A (ve x y)) w = inner ℂ (Te x y) (P w))
    (hido : ∀ x y w, J w = -w → inner ℂ x (Λo w) - inner ℂ (A (vo x y)) w = inner ℂ (To x y) (P w))
    (hne : ∀ x y, ‖Te x y‖ ^ 2 + (c₁ * ‖ve x y‖) ^ 2 + (c₂ * m (ve x y)) ^ 2 ≤
      ‖Xe y + Ye x‖ ^ 2 + (inner ℂ x (Se x)).re + ee * ‖x‖ ^ 2)
    (hno : ∀ x y, ‖To x y‖ ^ 2 + (c₁ * ‖vo x y‖) ^ 2 + (c₂ * m (vo x y)) ^ 2 ≤
      ‖Xo y + Yo x‖ ^ 2 + (inner ℂ x (So x)).re + eo * ‖x‖ ^ 2)
    (hSe : ∀ x, Ce x → 0 ≤ (inner ℂ x (((Me - ee : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ne)) - Se) x)).re)
    (hSo : ∀ x, Co x → 0 ≤ (inner ℂ x (((Mo - eo : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin no)) - So) x)).re) :
    ∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin (ne + no)) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin (ne + no)) →L[ℂ] EuclideanSpace ℂ (Fin (ne + no))) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin (ne + no)) → EuclideanSpace ℂ (Fin n') → H)
       (T : EuclideanSpace ℂ (Fin (ne + no)) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (joinΛ J Λe Λo w) - inner ℂ (A (v x y)) w = inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖ ^ 2 + (c₁ * ‖v x y‖) ^ 2 + (c₂ * m (v x y)) ^ 2 ≤
        ‖X y + Y x‖ ^ 2 + (inner ℂ x (S x)).re + e * ‖x‖ ^ 2) ∧
      (∀ x, Ce (splitL ne no x).1 → Co (splitL ne no x).2 →
        0 ≤ (inner ℂ x (((M - e : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (ne + no))) - S) x)).re) := by
  refine ⟨ne' + no', diagE Xe Xo, diagL Ye Yo,
    diagC (Se + (ee : ℂ) • ContinuousLinearMap.id ℂ _) (So + (eo : ℂ) • ContinuousLinearMap.id ℂ _), 0,
    fun x y => ve (splitL ne no x).1 (splitL ne' no' y).1 + vo (splitL ne no x).2 (splitL ne' no' y).2,
    fun x y => pe R (Te (splitL ne no x).1 (splitL ne' no' y).1) +
      po R (To (splitL ne no x).2 (splitL ne' no' y).2), ?_, ?_, ?_⟩
  · intro x y w
    obtain ⟨⟨xe, xo⟩, rfl⟩ := exists_append x
    obtain ⟨⟨ye, yo⟩, rfl⟩ := exists_append y
    simp only [split_append]
    have h1 := hide xe ye (pe J w) (J_pe hJ w)
    have h2 := hido xo yo (po J w) (J_po hJ w)
    have a1 : inner ℂ (A (ve xe ye)) w = inner ℂ (A (ve xe ye)) (pe J w) := by
      rw [← inner_pe_left hJ, pe_of_even (by rw [hA, hve])]
    have a2 : inner ℂ (A (vo xo yo)) w = inner ℂ (A (vo xo yo)) (po J w) := by
      rw [← inner_po_left hJ, po_of_odd (by rw [hA, hvo, map_neg])]
    have b1 : inner ℂ (pe R (Te xe ye)) (P w) = inner ℂ (Te xe ye) (P (pe J w)) := by
      rw [inner_pe_left hR, map_pe_intertwine P hPR]
    have b2 : inner ℂ (po R (To xo yo)) (P w) = inner ℂ (To xo yo) (P (po J w)) := by
      rw [inner_po_left hR, map_po_intertwine P hPR]
    rw [joinΛ_apply, inner_appendL, map_add, inner_add_left, inner_add_left, a1, a2, b1, b2]
    dsimp only
    linear_combination h1 + h2
  · intro x y
    obtain ⟨⟨xe, xo⟩, rfl⟩ := exists_append x
    obtain ⟨⟨ye, yo⟩, rfl⟩ := exists_append y
    simp only [split_append]
    have he := hne xe ye
    have ho := hno xo yo
    have pv := pe_even_add_odd (hve xe ye) (hvo xo yo)
    have qv := po_even_add_odd (hve xe ye) (hvo xo yo)
    have nv : ‖ve xe ye + vo xo yo‖ ^ 2 = ‖ve xe ye‖ ^ 2 + ‖vo xo yo‖ ^ 2 := by
      rw [norm_sq_split hJ, pv, qv]
    have mv : m (ve xe ye + vo xo yo) ^ 2 = m (ve xe ye) ^ 2 + m (vo xo yo) ^ 2 := by
      rw [hm, pv, qv]
    have na := norm_pe_sq_le hR (Te xe ye)
    have nb := norm_po_sq_le hR (To xo yo)
    rw [norm_pe_add_po_sq hR, mul_pow, mul_pow, nv, mv, diagE_append, diagL_append, ← map_add,
      Prod.mk_add_mk, norm_appendL_sq, diagC_append, inner_appendL, Complex.add_re]
    dsimp only
    rw [re_inner_add_smul, re_inner_add_smul]
    rw [mul_pow, mul_pow] at he ho
    nlinarith [he, ho, na, nb]
  · intro x hce hco
    obtain ⟨⟨xe, xo⟩, rfl⟩ := exists_append x
    rw [split_append] at hce hco
    have he := hSe xe hce
    have ho := hSo xo hco
    rw [re_inner_sub_smul] at he ho
    rw [re_inner_sub_smul, diagC_append, inner_appendL, Complex.add_re, norm_appendL_sq]
    dsimp only
    rw [re_inner_add_smul, re_inner_add_smul]
    have t1 : 0 ≤ (M - Me) * ‖xe‖ ^ 2 := mul_nonneg (by linarith) (by positivity)
    have t2 : 0 ≤ (M - Mo) * ‖xo‖ ^ 2 := mul_nonneg (by linarith) (by positivity)
    nlinarith [t1, t2, he, ho]

end Parity

/-! ## The factorisation clause of `lowCore`, and `lowCore`, from per-parity statements -/

/-- **The factorisation clause of `Freq.lowCore` for the joined rows**, from an even and an odd factorisation
datum (identities on the eigenspaces, v_p in the eigenspaces, M_p ≤ M := max (rotUpper k true) (rotUpper k false)).
-/
theorem lowCore_factor_of_parity (St : Type) [NormedAddCommGroup St] [InnerProductSpace ℂ St] (k : ℕ)
    {ne no ne' no' : ℕ}
    (Λe : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin no))
    (P : Freq.HSK k →L[ℂ] St) (R : St ≃ₗᵢ[ℂ] St) (hR : ∀ s, R (R s) = s)
    (hPR : ∀ w, P (reflV (Freq.kapK k) w) = R (P w))
    (Xe : EuclideanSpace ℂ (Fin ne') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Xo : EuclideanSpace ℂ (Fin no') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Ye : EuclideanSpace ℂ (Fin ne) →ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Yo : EuclideanSpace ℂ (Fin no) →ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Se : EuclideanSpace ℂ (Fin ne) →L[ℂ] EuclideanSpace ℂ (Fin ne))
    (So : EuclideanSpace ℂ (Fin no) →L[ℂ] EuclideanSpace ℂ (Fin no)) (ee eo Me Mo : ℝ)
    (ve : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → Freq.HSK k)
    (vo : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → Freq.HSK k)
    (Te : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → St)
    (To : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → St)
    (hMe : Me ≤ max (rotUpper k true) (rotUpper k false))
    (hMo : Mo ≤ max (rotUpper k true) (rotUpper k false))
    (hve : ∀ x y, reflV (Freq.kapK k) (ve x y) = ve x y)
    (hvo : ∀ x y, reflV (Freq.kapK k) (vo x y) = -vo x y)
    (hide : ∀ x y w, reflV (Freq.kapK k) w = w →
      inner ℂ x (Λe w) - inner ℂ (Freq.centreK k (ve x y)) w = inner ℂ (Te x y) (P w))
    (hido : ∀ x y w, reflV (Freq.kapK k) w = -w →
      inner ℂ x (Λo w) - inner ℂ (Freq.centreK k (vo x y)) w = inner ℂ (To x y) (P w))
    (hne : ∀ x y, ‖Te x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖ve x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k (ve x y))^2 ≤
        ‖Xe y + Ye x‖^2 + (inner ℂ x (Se x)).re + ee * ‖x‖^2)
    (hno : ∀ x y, ‖To x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖vo x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k (vo x y))^2 ≤
        ‖Xo y + Yo x‖^2 + (inner ℂ x (So x)).re + eo * ‖x‖^2)
    (hSe : ∀ x, 0 ≤ (inner ℂ x (((Me - ee : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ne)) - Se) x)).re)
    (hSo : ∀ x, 0 ≤ (inner ℂ x (((Mo - eo : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin no)) - So) x)).re) :
    ∃ (n' : ℕ) (X : EuclideanSpace ℂ (Fin n') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (Y : EuclideanSpace ℂ (Fin (ne + no)) →ₗ[ℂ] EuclideanSpace ℂ (Fin n'))
       (S : EuclideanSpace ℂ (Fin (ne + no)) →L[ℂ] EuclideanSpace ℂ (Fin (ne + no))) (e : ℝ)
       (v : EuclideanSpace ℂ (Fin (ne + no)) → EuclideanSpace ℂ (Fin n') → Freq.HSK k)
       (T : EuclideanSpace ℂ (Fin (ne + no)) → EuclideanSpace ℂ (Fin n') → St),
      (∀ x y w, inner ℂ x (Parity.joinΛ (reflV (Freq.kapK k)) Λe Λo w) - inner ℂ (Freq.centreK k (v x y)) w =
        inner ℂ (T x y) (P w)) ∧
      (∀ x y, ‖T x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖v x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k (v x y))^2 ≤
        ‖X y + Y x‖^2 + (inner ℂ x (S x)).re + e * ‖x‖^2) ∧
      (∀ x, 0 ≤ (inner ℂ x (((max (rotUpper k true) (rotUpper k false)-e : ℝ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (ne + no))) - S) x)).re) := by
  obtain ⟨n', X, Y, S, e, v, T, h1, h2, h3⟩ :=
    Parity.join_factor (reflV_reflV (Freq.kapK k)) (Freq.centreK k) (commutes_centreK k) (Freq.mK k)
      (fun w => ι_sq_split (Freq.kapK k) w) P R hR hPR _ _ _ Λe Λo Xe Xo Ye Yo Se So ee eo Me Mo ve vo Te To
      (fun _ => True) (fun _ => True) hMe hMo hve hvo hide hido hne hno (fun x _ => hSe x) (fun x _ => hSo x)
  exact ⟨n', X, Y, S, e, v, T, h1, h2, fun x => h3 x trivial trivial⟩

/-- **`Freq.lowCore` from per-parity statements.** The contraction P (intertwining reflV with an involutive
isometry R of St), the rotated lower form of `centreK k` on each eigenspace of reflV, and an even and an odd
factorisation datum give `lowCore St k`, with rows `Parity.joinΛ (reflV (kapK k)) Λe Λo`. -/
theorem lowCore_of_parity (St : Type) [NormedAddCommGroup St] [InnerProductSpace ℂ St] (k : ℕ)
    {ne no ne' no' : ℕ}
    (Λe : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin no))
    (P : Freq.HSK k →L[ℂ] St) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (R : St ≃ₗᵢ[ℂ] St) (hR : ∀ s, R (R s) = s)
    (hPR : ∀ w, P (reflV (Freq.kapK k) w) = R (P w))
    (hle : ∀ w, reflV (Freq.kapK k) w = w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
        0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λe w‖ ^ 2)
    (hlo : ∀ w, reflV (Freq.kapK k) w = -w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
        0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λo w‖ ^ 2)
    (Xe : EuclideanSpace ℂ (Fin ne') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Xo : EuclideanSpace ℂ (Fin no') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Ye : EuclideanSpace ℂ (Fin ne) →ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Yo : EuclideanSpace ℂ (Fin no) →ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Se : EuclideanSpace ℂ (Fin ne) →L[ℂ] EuclideanSpace ℂ (Fin ne))
    (So : EuclideanSpace ℂ (Fin no) →L[ℂ] EuclideanSpace ℂ (Fin no)) (ee eo Me Mo : ℝ)
    (ve : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → Freq.HSK k)
    (vo : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → Freq.HSK k)
    (Te : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → St)
    (To : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → St)
    (hMe : Me ≤ max (rotUpper k true) (rotUpper k false))
    (hMo : Mo ≤ max (rotUpper k true) (rotUpper k false))
    (hve : ∀ x y, reflV (Freq.kapK k) (ve x y) = ve x y)
    (hvo : ∀ x y, reflV (Freq.kapK k) (vo x y) = -vo x y)
    (hide : ∀ x y w, reflV (Freq.kapK k) w = w →
      inner ℂ x (Λe w) - inner ℂ (Freq.centreK k (ve x y)) w = inner ℂ (Te x y) (P w))
    (hido : ∀ x y w, reflV (Freq.kapK k) w = -w →
      inner ℂ x (Λo w) - inner ℂ (Freq.centreK k (vo x y)) w = inner ℂ (To x y) (P w))
    (hne : ∀ x y, ‖Te x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖ve x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k (ve x y))^2 ≤
        ‖Xe y + Ye x‖^2 + (inner ℂ x (Se x)).re + ee * ‖x‖^2)
    (hno : ∀ x y, ‖To x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖vo x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * Freq.mK k (vo x y))^2 ≤
        ‖Xo y + Yo x‖^2 + (inner ℂ x (So x)).re + eo * ‖x‖^2)
    (hSe : ∀ x, 0 ≤ (inner ℂ x (((Me - ee : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ne)) - Se) x)).re)
    (hSo : ∀ x, 0 ≤ (inner ℂ x (((Mo - eo : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin no)) - So) x)).re) :
    Freq.lowCore St k :=
  ⟨ne + no, Parity.joinΛ (reflV (Freq.kapK k)) Λe Λo, P, hP, lowCore_lower_of_parity k Λe Λo hle hlo,
    lowCore_factor_of_parity St k Λe Λo P R hR hPR Xe Xo Ye Yo Se So ee eo Me Mo ve vo Te To hMe hMo hve hvo
      hide hido hne hno hSe hSo⟩

/-! ## `centreCore centreB` from per-parity statements -/

/-- **`centreCore centreB` from per-parity statements.** As `lowCore_of_parity` at k = 1 with `centreB`, the
reserves .026, .0075 and M = rotUpper 1 true; the positivity of M − e − S is required on the kernel of a functional
f_p in each parity, and the joined functional f = f_e ∘ π_e + f_o ∘ π_o is taken with one of f_e, f_o zero (a single
scalar kernel condition does not split over two blocks otherwise: f x = 0 does not give f_e x_e = 0 = f_o x_o). -/
theorem centreCore_of_parity (St : Type) [NormedAddCommGroup St] [InnerProductSpace ℂ St]
    {ne no ne' no' : ℕ}
    (Λe : E₁ →L[ℂ] EuclideanSpace ℂ (Fin ne)) (Λo : E₁ →L[ℂ] EuclideanSpace ℂ (Fin no))
    (fe : EuclideanSpace ℂ (Fin ne) →L[ℂ] ℂ) (fo : EuclideanSpace ℂ (Fin no) →L[ℂ] ℂ)
    (hf : fe = 0 ∨ fo = 0)
    (P : E₁ →L[ℂ] St) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (R : St ≃ₗᵢ[ℂ] St) (hR : ∀ s, R (R s) = s)
    (hPR : ∀ w, P (reflV (rotKappa 1) w) = R (P w))
    (hle : ∀ w, reflV (rotKappa 1) w = w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.026 * gSemi w ^ 2 +
        0.0075 * mSemi w ^ 2 ≤ (dRot * inner ℂ w (centreB w)).re + ‖Λe w‖ ^ 2)
    (hlo : ∀ w, reflV (rotKappa 1) w = -w →
      ((5404319552844595/18014398509481984:ℝ) - rotGamma 1) * ‖w‖ ^ 2 + 0.026 * gSemi w ^ 2 +
        0.0075 * mSemi w ^ 2 ≤ (dRot * inner ℂ w (centreB w)).re + ‖Λo w‖ ^ 2)
    (Xe : EuclideanSpace ℂ (Fin ne') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Xo : EuclideanSpace ℂ (Fin no') ≃ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Ye : EuclideanSpace ℂ (Fin ne) →ₗ[ℂ] EuclideanSpace ℂ (Fin ne'))
    (Yo : EuclideanSpace ℂ (Fin no) →ₗ[ℂ] EuclideanSpace ℂ (Fin no'))
    (Se : EuclideanSpace ℂ (Fin ne) →L[ℂ] EuclideanSpace ℂ (Fin ne))
    (So : EuclideanSpace ℂ (Fin no) →L[ℂ] EuclideanSpace ℂ (Fin no)) (ee eo Me Mo : ℝ)
    (ve : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → E₁)
    (vo : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → E₁)
    (Te : EuclideanSpace ℂ (Fin ne) → EuclideanSpace ℂ (Fin ne') → St)
    (To : EuclideanSpace ℂ (Fin no) → EuclideanSpace ℂ (Fin no') → St)
    (hMe : Me ≤ rotUpper 1 true) (hMo : Mo ≤ rotUpper 1 true)
    (hve : ∀ x y, reflV (rotKappa 1) (ve x y) = ve x y)
    (hvo : ∀ x y, reflV (rotKappa 1) (vo x y) = -vo x y)
    (hide : ∀ x y w, reflV (rotKappa 1) w = w →
      inner ℂ x (Λe w) - inner ℂ (centreB (ve x y)) w = inner ℂ (Te x y) (P w))
    (hido : ∀ x y w, reflV (rotKappa 1) w = -w →
      inner ℂ x (Λo w) - inner ℂ (centreB (vo x y)) w = inner ℂ (To x y) (P w))
    (hne : ∀ x y, ‖Te x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖ve x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * mSemi (ve x y))^2 ≤
        ‖Xe y + Ye x‖^2 + (inner ℂ x (Se x)).re + ee * ‖x‖^2)
    (hno : ∀ x y, ‖To x y‖^2 + ((3602879701896397/18014398509481984:ℝ) * ‖vo x y‖)^2 +
        ((5404319552844595/36028797018963968:ℝ) * mSemi (vo x y))^2 ≤
        ‖Xo y + Yo x‖^2 + (inner ℂ x (So x)).re + eo * ‖x‖^2)
    (hSe : ∀ x, fe x = 0 → 0 ≤ (inner ℂ x (((Me - ee : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ne)) - Se) x)).re)
    (hSo : ∀ x, fo x = 0 → 0 ≤ (inner ℂ x (((Mo - eo : ℝ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin no)) - So) x)).re) :
    centreCore (St := St) centreB := by
  obtain ⟨n', X, Y, S, e, v, T, h1, h2, h3⟩ :=
    Parity.join_factor (reflV_reflV (rotKappa 1)) centreB commutes_centreB mSemi
      (fun w => ι_sq_split (rotKappa 1) w) P R hR hPR _ _ _ Λe Λo Xe Xo Ye Yo Se So ee eo Me Mo ve vo Te To
      (fun x => fe x = 0) (fun x => fo x = 0) hMe hMo hve hvo hide hido hne hno hSe hSo
  refine ⟨ne + no, Parity.joinΛ (reflV (rotKappa 1)) Λe Λo,
    fe.comp ((ContinuousLinearMap.fst ℂ _ _).comp (LinearMap.toContinuousLinearMap (Parity.splitL ne no))) +
      fo.comp ((ContinuousLinearMap.snd ℂ _ _).comp (LinearMap.toContinuousLinearMap (Parity.splitL ne no))),
    P, hP, centreCore_lower_of_parity Λe Λo hle hlo, n', X, Y, S, e, v, T, h1, h2, fun x hx => ?_⟩
  have hx' : fe (Parity.splitL ne no x).1 + fo (Parity.splitL ne no x).2 = 0 := hx
  rcases hf with h | h
  · subst h
    exact h3 x (by simp) (by simpa using hx')
  · subst h
    exact h3 x (by simpa using hx') (by simp)

end VK
end Karman.Wake

#print axioms Karman.Wake.VK.Parity.join_factor
#print axioms Karman.Wake.VK.lowCore_factor_of_parity
#print axioms Karman.Wake.VK.lowCore_of_parity
#print axioms Karman.Wake.VK.centreCore_of_parity

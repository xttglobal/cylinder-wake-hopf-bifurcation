import Karman.LowCells
import Karman.CellData
import Karman.Wirtinger

/-! # The lower clauses of `lowCore k` / `rotCore` from the pinned cell records

Spec: `../notes/lean/cell-sum-spec.md`, "Module 3" ("The cell (b) premise", "The far premise"); log:
`../notes/lean/low-cells/log.md` (heading "LowCellsData").

The cell records are the files `data/cells/cells-<k>e.txt` (`CellData.CellFile k true`, pinned by the SHA-256 lines of
`data/cells/SHA256`), written by `tools/cell_dump.py` from `oscillation/proof/cells.py` + `cells.cpp` at karman 26d4411
(records `proof/sep-<k>e.txt`; spline arrays of the base flow pinned by the token
`COMPLETE sep2 eae1102f4bb868b7dd25a3b7d95fea24458abad4cf26bcc1a55185406339f146`); the knots are
`data/cells/mesh-sep2.txt` (`CellData.MeshFile 2`, k ≥ 2).

1. `foldl` counting and `coverOK_card`: `coverOK nx nt cs = true` gives the Finset-card cover of `Table.OK`.
2. Mesh and record facts from the Boolean checks (`meshOK`, `cellOK`).
3. The table `tblOf cs kn` of a record list and a knot pair; `MUP` (the doubles of `fem.Cells.MUP`); the certificate of a
   record (`certOf`).
4. The (b) premise `RecCertified` of one record (exactly what cells.py/cells.cpp assert, see its docstring),
   `CellCertified k F M`, the far premise `FarCertified k`, the data facts `RecordFacts F M` (a Boolean checked by the
   compiled guards at the end, never evaluated by the kernel), and the Poincaré hypothesis `PoincHigh` for degrees
   2 … 7 (BLOCKED until the Lemma-2 lane, `notes/rigour/repair-poincare.md` in karman).
5. `Table.OKs`: the cell premise with a dominating symbol per kind-≥1 cell, and the chain of `LowCells` §3, §6, §7
   re-proved for it (`Table.OK` asks for the moment bound of the true symbol, which the program does not certify).
6. `OKs_of_records` and the conclusions `lowCore_lower_of_records` (2 ≤ k ≤ 11), `rotCore_lower_of_records` (k = 12).
-/

noncomputable section
namespace Karman.Wake
namespace LowCellsData
open MeasureTheory Set Real Filter
open scoped ComplexConjugate NNReal
open VK VK.DriftStrain LowCells CellData

/-! ## 1. Counting by `foldl`, and the cover -/

/-- A `foldl` whose step adds `cnt x p` at every index `p` adds the sum of the counts. -/
lemma foldl_add {α : Type*} (L : List α) (s : Array ℕ → α → Array ℕ) (cnt : α → ℕ → ℕ)
    (hs : ∀ a x p, (s a x)[p]? = a[p]?.map (· + cnt x p)) :
    ∀ a p, (L.foldl s a)[p]? = a[p]?.map (· + (L.map (cnt · p)).sum) := by
  induction L with
  | nil => intro a p; simp
  | cons x L ih =>
    intro a p
    rw [List.foldl_cons, ih, hs, Option.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply, List.map_cons, List.sum_cons, add_assoc]

lemma modify_succ (a : Array ℕ) (i p : ℕ) :
    (a.modify i (· + 1))[p]? = a[p]?.map (· + if i = p then 1 else 0) := by
  rw [Array.getElem?_modify]
  by_cases h : i = p <;> simp [h]

/-- The number of index pairs `(di, dj)` of a cell landing on `p`. -/
def cellCnt (nt : ℕ) (c : CellRec) (p : ℕ) : ℕ :=
  ((List.range (c.i1 - c.i0)).map fun di =>
    ((List.range (c.j1 - c.j0)).map fun dj => if (c.i0 + di) * nt + (c.j0 + dj) = p then 1 else 0).sum).sum

lemma coverCounts_get (nx nt : ℕ) (cs : List CellRec) (p : ℕ) :
    (coverCounts nx nt cs)[p]? = if p < nx * nt then some (cs.map (cellCnt nt · p)).sum else none := by
  unfold coverCounts
  have hin : ∀ (c : CellRec) (di : ℕ) (a : Array ℕ) (p : ℕ),
      ((List.range (c.j1 - c.j0)).foldl (fun a dj => a.modify ((c.i0 + di) * nt + (c.j0 + dj)) (· + 1)) a)[p]? =
        a[p]?.map (· + ((List.range (c.j1 - c.j0)).map fun dj =>
          if (c.i0 + di) * nt + (c.j0 + dj) = p then 1 else 0).sum) := fun c di =>
    foldl_add _ _ _ fun a dj p => modify_succ a _ p
  have hout : ∀ (c : CellRec) (a : Array ℕ) (p : ℕ),
      ((List.range (c.i1 - c.i0)).foldl (fun a di =>
        (List.range (c.j1 - c.j0)).foldl (fun a dj => a.modify ((c.i0 + di) * nt + (c.j0 + dj)) (· + 1)) a) a)[p]? =
        a[p]?.map (· + cellCnt nt c p) := fun c =>
    foldl_add _ _ _ fun a di p => hin c di a p
  rw [foldl_add cs _ (fun c p => cellCnt nt c p) (fun a c p => hout c a p), Array.getElem?_replicate]
  by_cases h : p < nx * nt <;> simp [h]

/-- A run of indicators over `List.range B`. -/
lemma sum_range_ite (x0 x B v : ℕ) :
    ((List.range B).map fun d => if x0 + d = x then v else 0).sum = if x0 ≤ x ∧ x < x0 + B then v else 0 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> omega

lemma index_eq_iff {nt i j i' j' : ℕ} (hj : j < nt) (hj' : j' < nt) :
    i' * nt + j' = i * nt + j ↔ i' = i ∧ j' = j := by
  constructor
  · intro h
    rcases lt_trichotomy i' i with hl | rfl | hl
    · exfalso
      have : (i' + 1) * nt ≤ i * nt := Nat.mul_le_mul_right _ hl
      rw [add_mul, one_mul] at this
      omega
    · exact ⟨rfl, by omega⟩
    · exfalso
      have : (i + 1) * nt ≤ i' * nt := Nat.mul_le_mul_right _ hl
      rw [add_mul, one_mul] at this
      omega
  · rintro ⟨rfl, rfl⟩; rfl

lemma cellCnt_eq {nt : ℕ} (c : CellRec) (hj1 : c.j1 ≤ nt) {i j : ℕ} (hj : j < nt) :
    cellCnt nt c (i * nt + j) =
      if c.i0 ≤ i ∧ i < c.i0 + (c.i1 - c.i0) ∧ c.j0 ≤ j ∧ j < c.j0 + (c.j1 - c.j0) then 1 else 0 := by
  unfold cellCnt
  have hin : ∀ di, ((List.range (c.j1 - c.j0)).map fun dj =>
      if (c.i0 + di) * nt + (c.j0 + dj) = i * nt + j then 1 else 0).sum =
      if c.i0 + di = i then (if c.j0 ≤ j ∧ j < c.j0 + (c.j1 - c.j0) then 1 else 0) else 0 := by
    intro di
    by_cases hd : c.i0 + di = i
    · rw [if_pos hd, ← sum_range_ite c.j0 j (c.j1 - c.j0) 1]
      congr 1
      refine List.map_congr_left fun dj hdj => ?_
      have hdj' := List.mem_range.1 hdj
      simp only [index_eq_iff hj (by omega : c.j0 + dj < nt), hd, true_and]
    · rw [if_neg hd]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨dj, hdj, rfl⟩ := List.mem_map.1 hx
      have hdj' := List.mem_range.1 hdj
      rw [if_neg]
      rw [index_eq_iff hj (by omega)]
      exact fun h => hd h.1
  simp only [hin]
  rw [sum_range_ite]
  split_ifs <;> tauto

/-- **The cover check gives the cover statement of `Table.OK`**: if every cell lies in the grid (`j1 ≤ nt`, `i0 < i1`,
`j0 < j1`) and `coverOK nx nt cs = true` (cells.py l. 95, `seen == 1`), every element `(i, j)` lies in exactly one cell. -/
theorem coverOK_card {nx nt : ℕ} {cs : List CellRec} (hcs : ∀ c ∈ cs, c.i0 < c.i1 ∧ c.j0 < c.j1 ∧ c.j1 ≤ nt)
    (hcov : coverOK nx nt cs = true) {i j : ℕ} (hi : i < nx) (hj : j < nt) :
    (Finset.univ.filter fun c : Fin cs.length =>
      (LogPolar.CellBox.mk cs[c.1].i0 cs[c.1].i1 cs[c.1].j0 cs[c.1].j1).Mem i j).card = 1 := by
  have hp : i * nt + j < nx * nt := by
    have : (i + 1) * nt ≤ nx * nt := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at this; omega
  have hsize : (coverCounts nx nt cs).size = nx * nt := by
    have h1 := coverCounts_get nx nt cs (nx * nt)
    have h2 : ∀ p, p < nx * nt → p < (coverCounts nx nt cs).size := fun p hp' => by
      have := coverCounts_get nx nt cs p
      rw [if_pos hp'] at this
      exact (Array.getElem?_eq_some_iff.1 this).1
    rw [if_neg (lt_irrefl _), Array.getElem?_eq_none_iff] at h1
    by_cases h0 : nx * nt = 0
    · omega
    · have := h2 (nx * nt - 1) (by omega); omega
  unfold coverOK at hcov
  rw [Array.all_eq_true] at hcov
  have hv := hcov (i * nt + j) (by omega)
  have hg := coverCounts_get nx nt cs (i * nt + j)
  rw [if_pos hp, Array.getElem?_eq_some_iff] at hg
  obtain ⟨_, hg⟩ := hg
  simp only [hg, beq_iff_eq] at hv
  rw [Finset.card_filter, Fin.sum_univ_fun_getElem cs (fun c =>
    if (LogPolar.CellBox.mk c.i0 c.i1 c.j0 c.j1).Mem i j then 1 else 0)]
  refine Eq.trans ?_ hv
  congr 1
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨h1, h2, h3⟩ := hcs c hc
  rw [cellCnt_eq c h3 hj]
  simp only [LogPolar.CellBox.Mem]
  congr 1
  apply propext
  omega

/-! ## 2. Mesh and record facts from the Boolean checks -/

lemma increasing_getD {l : List ℚ} (h : increasing l = true) :
    ∀ i, i + 1 < l.length → l.getD i 0 < l.getD (i + 1) 0 := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    intro i hi
    cases t with
    | nil => simp at hi
    | cons b t' =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := ih h.2 i (by simp at hi ⊢; omega)
        simpa using this

lemma head_getD {l : List ℚ} (h : l.head? = some 0) : l.getD 0 0 = 0 := by
  cases l <;> simp_all

lemma last_getD {l : List ℚ} {n : ℕ} {x : ℚ} (hl : l.length = n + 1) (h : l.getLast? = some x) :
    l.getD n 0 = x := by
  rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel] at h
  rw [List.getD_eq_getElem?_getD, h]; rfl

lemma meshOK_spec {nx nt : ℕ} {kn : List ℚ × List ℚ} (h : meshOK nx nt kn = true) :
    kn.1.length = nx + 1 ∧ kn.2.length = nt + 1 ∧ kn.1.head? = some 0 ∧ kn.2.head? = some 0 ∧
      kn.2.getLast? = some flPiQ ∧ increasing kn.1 = true ∧ increasing kn.2 = true := by
  simp only [meshOK, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

lemma cellOK_spec {nx nt : ℕ} {c : CellRec} (h : cellOK nx nt c = true) :
    (c.i0 < c.i1 ∧ c.i1 ≤ nx ∧ c.j0 < c.j1 ∧ c.j1 ≤ nt) ∧ (c.kind = 0 → c.d ≤ 0) ∧
      (c.kind ≠ 0 → c.mx ≤ 7 ∧ c.mt ≤ 7 ∧ 0 < c.invTauLo ∧ c.invTauLo ≤ c.invTauHi ∧
        0 ≤ c.cost ∧ 0 ≤ c.price) := by
  unfold cellOK at h
  by_cases hk : c.kind = 0
  · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1⟩, fun _ => h.2, fun h' => absurd hk h'⟩
  · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hA, hE⟩ := h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, hτ⟩, -⟩, hc⟩ := hE
    refine ⟨⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, fun h' => absurd h' hk, fun _ => ?_⟩
    have hk2 := hA.2.2.2.2
    have hm : c.mx ≤ 7 ∧ c.mt ≤ 7 := by
      rcases (show c.kind = 1 ∨ c.kind = 2 by omega) with e | e
      · have := h1 e; omega
      · have := h2 e; omega
    exact ⟨hm.1, hm.2, hτ.1, hτ.2, hc.1, hc.2⟩

lemma scaledAngle_lt {a b : ℚ} (h : a < b) : scaledAngle a < scaledAngle b := by
  unfold scaledAngle
  have hp : (0 : ℝ) < (flPiQ : ℝ) := by norm_num [flPiQ]
  have hab : (a : ℝ) < b := by exact_mod_cast h
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab pi_pos) hp

/-! ## 3. The table of a record list -/

/-- The index box of a record. -/
def recBox (c : CellRec) : LogPolar.CellBox := ⟨c.i0, c.i1, c.j0, c.j1⟩

/-- `fem.Cells.MUP` (karman 26d4411, `tools/fem.py` l. 165: 9.869604, 39.478417, 80.762914, 132.869847, 195.324774,
267.817247, 350.124880, 442.078832), entries 0 … 7 as the exact binary64 values (Python `Fraction(float)`); 1 beyond
(no record has degree > 7, by `cellOK`). -/
def MUPQ : ℕ → ℚ
  | 0 => 5556093112086795 / 562949953421312
  | 1 => 5556093252824283 / 140737488355328
  | 2 => 2841592417154339 / 35184372088832
  | 3 => 2337471068117089 / 17592186044416
  | 4 => 3436189763291509 / 17592186044416
  | 5 => 4711490835127313 / 17592186044416
  | 6 => 6159462027738827 / 17592186044416
  | 7 => 7777133058842125 / 17592186044416
  | _ => 1

/-- The Poincaré constants of the cells, as reals. -/
def MUP (m : ℕ) : ℝ := (MUPQ m : ℝ)

lemma MUPQ_pos (m : ℕ) : 0 < MUPQ m := by
  unfold MUPQ; split <;> norm_num

lemma MUP_pos (m : ℕ) : 0 < MUP m := by unfold MUP; exact_mod_cast MUPQ_pos m

/-- τ of a record: `1 / hi(1/τ)` (the upper end of the box of 1/τ in `par0`; the program's τ satisfies
1/τ ≤ hi(1/τ), so this τ is at most the program's). -/
def tauOf (c : CellRec) : ℝ := 1 / (c.invTauHi : ℝ)

/-- B = ob·I + Re zb·σ_z + Im zb·σ_x, σ_z = diag(1, −1), σ_x = [[0, 1], [1, 0]]. -/
def BOf (c : CellRec) : Matrix Idx Idx ℝ := fun i j =>
  if i = j then (c.ob : ℝ) + (if i = 0 then (c.zbRe : ℝ) else -(c.zbRe : ℝ)) else (c.zbIm : ℝ)

/-- Y of a record as an n × r matrix (n = `cellDim mx mt`): entry (ix, j) is entry ix of the j-th `Y` line. No cast
of n is needed: the lines are read by index (`cellOK` checks that each has n = 2(1+mx)(1+mt) entries). -/
def YOf (c : CellRec) : Matrix (Fin (LogPolar.cellDim c.mx c.mt)) (Fin c.r) ℝ :=
  fun ix j => (((c.Y.getD j.1 []).getD ix.1 0 : ℚ) : ℝ)

/-- cost + price of a record. -/
def cstOf (c : CellRec) : ℝ := ((c.cost + c.price : ℚ) : ℝ)

/-- The certificate of a record. u = max(d, −τ) (see the log: `Valid` needs u + τ ≥ 0). -/
def certOf (c : CellRec) : LogPolar.CellCert where
  m₁ := c.mx
  m₂ := c.mt
  M₁ := MUP c.mx
  M₂ := MUP c.mt
  u := max (c.d : ℝ) (-tauOf c)
  τ := tauOf c
  B := BOf c
  r := c.r
  Y := YOf c
  cst := cstOf c

/-- The radial knots ξ = bx i of a knot pair. -/
def knX (kn : List ℚ × List ℚ) (i : ℕ) : ℝ := (kn.1.getD i 0 : ℝ)

/-- The true angles θ = bt j · π / fl(π) of a knot pair. -/
def knT (kn : List ℚ × List ℚ) (j : ℕ) : ℝ := scaledAngle (kn.2.getD j 0)

/-- The table of a record list on a knot pair: nx, nt = number of knots − 1, kind = (record kind ≠ 0). -/
def tblOf (cs : List CellRec) (kn : List ℚ × List ℚ) : Table where
  nx := kn.1.length - 1
  nt := kn.2.length - 1
  nc := cs.length
  bx := knX kn
  bt := knT kn
  box c := recBox cs[c.1]
  kind c := decide (cs[c.1].kind ≠ 0)
  cert c := certOf cs[c.1]

/-- The table of the pinned files. -/
def tbl {k : ℕ} (F : CellFile k true) (M : MeshFile (meshSep k)) : Table := tblOf F.cells M.knots

/-! ## 4. The premises -/

/-- **The (b) premise of one cell record** `c` for the symbol `N`, budget `lim` and mass charge `Γ`, on knots `bx`, `bt`
(Q = `cellRect bx bt (recBox c)` = [bx i0, bx i1] × [θ j0, θ j1]): there is a symbol `Ns` (the program's spline
symbol; it is not defined in Lean), measurable, symmetric and bounded on lp Q, with
* (i) on Q, for real z: ⟨z, Ñ z⟩ ≤ ⟨z, Ñs z⟩ ≤ d·|z|² (Ñ = `Ntil`), cells.py l. 61–63 (`cellmax`, d ≤ 0 on kind 0);
* for kind ≠ 0:
  (ii) for every real coefficient vector v, ∫_Q ⟨p, (Ñs + τ⁻¹(Ñs − B)²) p⟩ ≤ |Q|(|Q|·|Yᵀv|² + (cost + price)|v|²),
       p = Σ v_ix L_ix (`cellL`, the order of `cellIdx`), τ = `tauOf`, B = `BOf`, Y = `YOf`
       (`moments` + `verifyrows`, cells.py l. 79–86);
  (cap) (d + τ)·max(a²/MUP mx, b²/MUP mt) ≤ lim, a = bx i1 − bx i0, b = θ j1 − θ j0 (cells.py l. 72–78: the program
       has b·ANGLE₁ ≥ b and its τ ≥ `tauOf`, so this follows from its assertion `0 < τ ≤ cap`);
  (γ) cost + price ≤ Γ·e^{2 bx i0} (cells.py l. 87, 92: γ = up(max (cost + price)/(κ·r²(i0))), r²(i0) ≤ e^{2ξ₀}).
Keyed to karman 26d4411 (`proof/cells.py`, `proof/cells.cpp`), records `proof/sep-<k>e.txt`, the sep2 token, and the
dump `data/cells/cells-<k>e.txt` with its digest in `data/cells/SHA256`. -/
def RecCertified (N : Point → Matrix Idx Idx ℝ) (lim Γ : ℝ) (bx bt : ℕ → ℝ) (c : CellRec) : Prop :=
  ∃ Ns : Point → Matrix Idx Idx ℝ, (∀ i j, Measurable fun x => Ns x i j) ∧ (∀ x i j, Ns x i j = Ns x j i) ∧
    (∃ C : ℝ, ∀ x ∈ LogPolar.lp '' LogPolar.cellRect bx bt (recBox c), ∀ i j, |Ns x i j| ≤ C) ∧
    (∀ q ∈ LogPolar.cellRect bx bt (recBox c), ∀ z : Idx → ℝ,
      LogPolar.rqf (LogPolar.Ntil N q) z ≤ LogPolar.rqf (LogPolar.Ntil Ns q) z ∧
      LogPolar.rqf (LogPolar.Ntil Ns q) z ≤ (c.d : ℝ) * ∑ i : Idx, z i ^ 2) ∧
    (c.kind ≠ 0 →
      (∀ v : Fin (LogPolar.cellDim c.mx c.mt) → ℝ, ∫ q in LogPolar.cellRect bx bt (recBox c),
        LogPolar.rqf (LogPolar.Ntil Ns q + (tauOf c)⁻¹ •
            ((LogPolar.Ntil Ns q - BOf c) * (LogPolar.Ntil Ns q - BOf c)))
          (fun i => ∑ ix, v ix *
            LogPolar.cellL (bx c.i0) (bx c.i1 - bx c.i0) (bt c.j0) (bt c.j1 - bt c.j0) c.mx c.mt ix q i) ≤
        ((bx c.i1 - bx c.i0) * (bt c.j1 - bt c.j0)) * (((bx c.i1 - bx c.i0) * (bt c.j1 - bt c.j0)) *
          ∑ j, (∑ ix, YOf c ix j * v ix) ^ 2 + cstOf c * ∑ ix, v ix ^ 2)) ∧
      ((c.d : ℝ) + tauOf c) * max ((bx c.i1 - bx c.i0) ^ 2 / MUP c.mx) ((bt c.j1 - bt c.j0) ^ 2 / MUP c.mt)
        ≤ lim ∧
      cstOf c ≤ Γ * exp (2 * bx c.i0))

/-- The program's c of `cells.py:parameters(k)` (k = 12: .45; else .3), as doubles. -/
def ccP (k : ℕ) : ℝ := if k = 12 then cHi else cLo
/-- η (k = 12: .45; else .35). -/
def etaP (k : ℕ) : ℝ := if k = 12 then cHi else etaLo
/-- l_m (k = 12: .008; else .004). -/
def lmP (k : ℕ) : ℝ := if k = 12 then lmHi else lmLo
/-- The cell symbol of harmonic k (2 ≤ k ≤ 12). -/
def symP (k : ℕ) : Point → Matrix Idx Idx ℝ := symK (ccP k) (etaP k) (lmP k) k
/-- lim = 1 − η − c − gl. -/
def limP (k : ℕ) : ℝ := 1 - etaP k - ccP k - glP
/-- The mass charge γ_k κ_k. -/
def gamP (k : ℕ) : ℝ := rotGamma k * Freq.kapK k

/-- **The cell (b) premise** of harmonic k: every record of the pinned file satisfies `RecCertified` for the symbol
`symP k`, budget `limP k` and charge `gamP k` on the pinned knots. -/
def CellCertified (k : ℕ) (F : CellFile k true) (M : MeshFile (meshSep k)) : Prop :=
  ∀ c ∈ F.cells, RecCertified (symP k) (limP k) (gamP k) M.bx M.theta c

/-- **The far premise**: N_k(x) ≤ 0 (real quadratic form) for |x| ≥ 17000 (`proof/rotate.py:shift(k)` at 26d4411 with
the envelope of `notes/rigour/base.md` §3; a separate lane). -/
def FarCertified (k : ℕ) : Prop :=
  ∀ x : Point, 17000 ≤ radius x → ∀ z : Idx → ℝ, LogPolar.rqf (symP k x) z ≤ 0

/-- The Boolean data checks of a record list on a knot pair: the mesh checks, `cellOK` on every record, the `seen == 1`
cover, and the last radial knot ≥ 9.8387 (so that the mesh ends beyond r = 17000). -/
def recordFactsB (cs : List CellRec) (kn : List ℚ × List ℚ) : Bool :=
  meshOK (kn.1.length - 1) (kn.2.length - 1) kn && cs.all (cellOK (kn.1.length - 1) (kn.2.length - 1)) &&
    coverOK (kn.1.length - 1) (kn.2.length - 1) cs &&
    decide ((98387 / 10000 : ℚ) ≤ kn.1.getD (kn.1.length - 1) 0)

/-- **The data facts** of the pinned files (a fact about two particular strings; checked by the compiled guards at the
end of this module on the files with these digests, never evaluated by the kernel). -/
def RecordFacts {k : ℕ} (F : CellFile k true) (M : MeshFile (meshSep k)) : Prop :=
  recordFactsB F.cells M.knots = true

/-- **BLOCKED** (until the Lemma-2 lane, `notes/rigour/repair-poincare.md` in karman, `proof/projpoinc.py`): the
projection Poincaré inequality with the program's constants for degrees 2 … 7. Degrees 0, 1 are theorems
(`pp_MUP_zero`, `pp_MUP_one`). -/
def PoincHigh : Prop := ∀ m, 2 ≤ m → m ≤ 7 → Poinc.ProjPoincare m (MUP m)

lemma pp_mono {m : ℕ} {M M' : ℝ} (h : Poinc.ProjPoincare m M) (hM' : 0 < M') (hle : M' ≤ M) :
    Poinc.ProjPoincare m M' := by
  intro x₀ a u p ha hl hp
  refine (h x₀ a u p ha hl hp).trans ?_
  refine mul_le_mul_of_nonneg_right ?_
    (intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _)
  gcongr

/-- MUP[0] ≤ π² on the double. -/
lemma MUP_zero_le : MUP 0 ≤ π ^ 2 := by
  have h := Real.pi_gt_d20
  have h2 : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) h.le 2
  simp only [MUP, MUPQ]; norm_num at h2 ⊢; linarith

/-- MUP[1] ≤ 4π² on the double. -/
lemma MUP_one_le : MUP 1 ≤ 4 * π ^ 2 := by
  have h := Real.pi_gt_d20
  have h2 : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) h.le 2
  simp only [MUP, MUPQ]; norm_num at h2 ⊢; linarith

theorem pp_MUP_zero : Poinc.ProjPoincare 0 (MUP 0) := pp_mono Poinc.projPoincare_zero (MUP_pos 0) MUP_zero_le
theorem pp_MUP_one : Poinc.ProjPoincare 1 (MUP 1) := pp_mono Poinc.projPoincare_one (MUP_pos 1) MUP_one_le

lemma pp_MUP (hP : PoincHigh) {m : ℕ} (hm : m ≤ 7) : Poinc.ProjPoincare m (MUP m) := by
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | h
  · exact pp_MUP_zero
  · exact pp_MUP_one
  · exact hP m h hm

/-! ## 5. The cell premise with a dominating symbol, and the chain of `LowCells` for it

`Table.OK` asks, on a kind-≥1 cell, for `CellCert.Valid` of the true symbol, whose `prem` is the moment bound of
Ñ + τ⁻¹(Ñ − B)². The program bounds that form for its spline symbol Ñs ≥ Ñ, and the form is not monotone in Ñ. So the
premise here is `DomValid`: some Ns ≥ N on the cell with `Valid Ns`. Per cell, `cell_step` runs for Ns and
∫ qf(N)(w) ≤ ∫ qf(Ns)(w) pointwise; the assembly is that of `cell_sum` (CellSum.lean) and `LowCells` §3, §6, §7,
re-proved below with that one change (no symmetry of N is needed any more in the cell step). -/

/-- A kind-≥1 cell certificate for `N` through a dominating symbol `Ns` (measurable, symmetric, bounded on lp Q,
⟨z, Ñ z⟩ ≤ ⟨z, Ñs z⟩ on Q for real z, and `Valid Ns`). -/
def DomValid (Z : LogPolar.CellCert) (N : Point → Matrix Idx Idx ℝ) (ξ₀ a θ₀ b lim Γ : ℝ) : Prop :=
  ∃ Ns : Point → Matrix Idx Idx ℝ, (∀ i j, Measurable fun x => Ns x i j) ∧ (∀ x i j, Ns x i j = Ns x j i) ∧
    (∃ C : ℝ, ∀ x ∈ LogPolar.lp '' (Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b)), ∀ i j, |Ns x i j| ≤ C) ∧
    (∀ q ∈ Icc ξ₀ (ξ₀ + a) ×ˢ Icc θ₀ (θ₀ + b), ∀ z : Idx → ℝ,
      LogPolar.rqf (LogPolar.Ntil N q) z ≤ LogPolar.rqf (LogPolar.Ntil Ns q) z) ∧
    Z.Valid Ns ξ₀ a θ₀ b lim Γ

/-- Real domination gives complex domination of the forms. -/
lemma qf_le_of_dom {A S : Matrix Idx Idx ℝ} (h : ∀ z : Idx → ℝ, LogPolar.rqf A z ≤ LogPolar.rqf S z)
    (z : Idx → ℂ) : LogPolar.qf A z ≤ LogPolar.qf S z := by
  have h' := LogPolar.qf_le_of_real (A := A - S) (u := 0) (fun z => by
    have := h z
    simp only [LogPolar.rqf] at this
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, zero_mul]
    linarith) z
  have e : LogPolar.qf A z = LogPolar.qf (A - S) z + LogPolar.qf S z := by
    rw [← LogPolar.qf_add, sub_add_cancel]
  rw [zero_mul] at h'
  linarith

section Dom
open LogPolar

lemma cell_bound_s (bx bt : ℕ → ℝ) {nx nt : ℕ} (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (hbt0 : bt 0 = 0) (hbtn : bt nt = π) (B : CellBox)
    (hB : B.i0 < B.i1 ∧ B.i1 ≤ nx ∧ B.j0 < B.j1 ∧ B.j1 ≤ nt)
    {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    {C : ℝ} (hNb : ∀ x i j, |N x i j| ≤ C)
    {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) {lim Γ : ℝ} (hlim : 0 ≤ lim)
    (hΓ : 0 ≤ Γ) (kind : Bool) (Z : CellCert)
    (h0 : kind = false → ∀ q ∈ cellRect bx bt B, ∀ z : Idx → ℝ, rqf (Ntil N q) z ≤ 0)
    (h1 : kind = true → DomValid Z N (boxXi bx B) (boxA bx B) (boxTh bt B) (boxB bt B) lim Γ) :
    ∫ q in cellRect bx bt B, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) ≤
      (if kind = true then
        obsSq Z.Y (momC (boxXi bx B) (boxA bx B) (boxTh bt B) (boxB bt B) Z.m₁ Z.m₂ w) else 0) +
      Γ * (∫ q in cellRect bx bt B, exp (2 * q.1) * nsq (w (lp q))) +
      lim * ∫ q in cellRect bx bt B, exp (2 * q.1) * gradSq w (lp q) := by
  obtain ⟨hi01, hi1, hj01, hj1⟩ := hB
  have hθ₀ : -π < boxTh bt B := by
    have : 0 ≤ boxTh bt B := hbt0 ▸ mono_of_succ bt hbt (Nat.zero_le _) (by omega)
    linarith [pi_pos]
  have hθ₁ : boxTh bt B + boxB bt B ≤ π := by
    simp only [boxTh, boxB, add_sub_cancel]
    exact hbtn ▸ mono_of_succ bt hbt hj1 le_rfl
  rw [cellRect_eq] at h0 ⊢
  set Q := Icc (boxXi bx B) (boxXi bx B + boxA bx B) ×ˢ Icc (boxTh bt B) (boxTh bt B + boxB bt B)
    with hQ
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQs : Q ⊆ strip := fun q hq => ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have conv : ∀ g : Point → ℝ, ∫ x in lp '' Q, g x = ∫ q in Q, exp (2 * q.1) * g (lp q) :=
    fun g => by rw [integral_image_lp hQm hQs]; simp only [smul_eq_mul]
  have e1 := conv fun x => qf (N x) (w x)
  have e2 := conv fun x => nsq (w x)
  have e3 := conv (gradSq w)
  rw [← e1, ← e2, ← e3]
  have hIn : 0 ≤ ∫ x in lp '' Q, nsq (w x) :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIg : 0 ≤ ∫ x in lp '' Q, gradSq w x :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  cases kind with
  | false =>
    have := cell_step0 hθ₀ hθ₁ w (h0 rfl)
    simp only [Bool.false_eq_true, if_false, zero_add]
    linarith [mul_nonneg hΓ hIn, mul_nonneg hlim hIg]
  | true =>
    obtain ⟨Ns, hNsm, hNss, ⟨Cs, hNsb⟩, hcmp, V⟩ := h1 rfl
    have ha : 0 < boxA bx B := by
      have := (hbx B.i0 (by omega)).trans_le (mono_of_succ bx hbx (by omega : B.i0 + 1 ≤ B.i1) hi1)
      simp only [boxA]; linarith
    have hb : 0 < boxB bt B := by
      have := (hbt B.j0 (by omega)).trans_le (mono_of_succ bt hbt (by omega : B.j0 + 1 ≤ B.j1) hj1)
      simp only [boxB]; linarith
    have hs := cell_step V.hm₁ V.hm₂ V.pp₁ V.pp₂ V.hM₁ V.hM₂ ha hb hθ₀ hθ₁ hw hNsm hNss
      hNsb V.hBs V.hτ V.huτ V.hu Z.Y V.hcst V.prem
    have hle : ∫ x in lp '' Q, qf (N x) (w x) ≤ ∫ x in lp '' Q, qf (Ns x) (w x) := by
      rw [integral_image_lp hQm hQs, integral_image_lp hQm hQs]
      have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
      have hv : ∀ k, BM Q (fun q => w (lp q) k) := fun k =>
        BM.of_continuous hQc ((continuous_apply k).comp (hw.continuous.comp continuous_lp))
      have hNb' : ∀ x ∈ lp '' Q, ∀ i j, |N x i j| ≤ C := fun x _ i j => hNb x i j
      have i1 := (BM.qf (fun i j => BM_Ntil hNm hNb' i j) hv).integrableOn hQc.measure_lt_top.ne
      have i2 := (BM.qf (fun i j => BM_Ntil hNsm hNsb i j) hv).integrableOn hQc.measure_lt_top.ne
      have eN : ∀ (M : Point → Matrix Idx Idx ℝ) (q : ℝ × ℝ),
          exp (2 * q.1) • qf (M (lp q)) (w (lp q)) = qf (Ntil M q) (w (lp q)) := fun M q => by
        rw [Ntil, qf_smul, smul_eq_mul]
      simp only [eN]
      exact setIntegral_mono_on i1 i2 hQm fun q hq => qf_le_of_dom (hcmp q hq) _
    have g1 := mul_le_mul_of_nonneg_right V.gam hIn
    have g2 := mul_le_mul_of_nonneg_right V.budget hIg
    simp only [if_true]
    linarith

/-- **Assembly with dominating symbols** (`cell_sum` with `DomValid` in place of `Valid`). -/
theorem cell_sum_s {nx nt nc : ℕ} (bx bt : ℕ → ℝ) (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (hbx0 : bx 0 = 0) (hbt0 : bt 0 = 0) (hbtn : bt nt = π)
    (box : Fin nc → CellBox)
    (hbox : ∀ c, (box c).i0 < (box c).i1 ∧ (box c).i1 ≤ nx ∧ (box c).j0 < (box c).j1 ∧
      (box c).j1 ≤ nt)
    (hcover : ∀ i < nx, ∀ j < nt, (Finset.univ.filter fun c => (box c).Mem i j).card = 1)
    {N : Point → Matrix Idx Idx ℝ} (hNm : ∀ i j, Measurable fun x => N x i j)
    {C : ℝ} (hNb : ∀ x i j, |N x i j| ≤ C)
    (hfar : ∀ q ∈ Ici (bx nx) ×ˢ Icc 0 π, ∀ z : Idx → ℝ, rqf (N (lp q)) z ≤ 0)
    (kind : Fin nc → Bool) (cert : Fin nc → CellCert) {lim Γ : ℝ} (hlim : 0 ≤ lim) (hΓ : 0 ≤ Γ)
    (h0 : ∀ c, kind c = false → ∀ q ∈ cellRect bx bt (box c), ∀ z : Idx → ℝ, rqf (Ntil N q) z ≤ 0)
    (h1 : ∀ c, kind c = true → DomValid (cert c) N (boxXi bx (box c)) (boxA bx (box c))
      (boxTh bt (box c)) (boxB bt (box c)) lim Γ)
    {w : Point → Idx → ℂ} {K : ℝ≥0} (hw : LipschitzWith K w) (hws : HasCompactSupport w) :
    ∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), qf (N x) (w x) ≤
      (∑ c ∈ Finset.univ.filter (fun c => kind c = true),
        obsSq (cert c).Y (momC (boxXi bx (box c)) (boxA bx (box c)) (boxTh bt (box c))
          (boxB bt (box c)) (cert c).m₁ (cert c).m₂ w)) +
      lim * (∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), gradSq w x) +
      Γ * ∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), nsq (w x) := by
  set X := bx nx with hXdef
  have hX0 : 0 ≤ X := hbx0 ▸ mono_of_succ bx hbx (Nat.zero_le nx) le_rfl
  have hF := intlp_qf hNm hNb hw hws
  have hn := intlp_nsq hw hws
  have hg := intlp_grad hw hws
  have hSm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Icc 0 π) := measurableSet_Ioi.prod measurableSet_Icc
  have hSs : Ioi (0 : ℝ) ×ˢ Icc 0 π ⊆ strip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1, pi_pos], hq.2.2⟩
  have hSSb : Ioi (0 : ℝ) ×ˢ Icc 0 π ⊆ Ici 0 ×ˢ Icc 0 π := prod_mono Ioi_subset_Ici_self subset_rfl
  have conv : ∀ g : Point → ℝ, ∫ x in lp '' (Ioi 0 ×ˢ Icc 0 π), g x =
      ∫ q in Ioi 0 ×ˢ Icc 0 π, exp (2 * q.1) * g (lp q) :=
    fun g => by rw [integral_image_lp hSm hSs]; simp only [smul_eq_mul]
  have e1 := conv fun x => qf (N x) (w x)
  have e2 := conv fun x => nsq (w x)
  have e3 := conv (gradSq w)
  rw [e1, e2, e3]
  -- the grid rectangle and its half-open version
  have hReq : Icc (bx 0) (bx nx) ×ˢ Icc (bt 0) (bt nt) = Icc 0 X ×ˢ Icc 0 π := by
    rw [hbx0, hbt0, hbtn]
  have hRSb : Icc 0 X ×ˢ Icc 0 π ⊆ Ici 0 ×ˢ Icc 0 π := prod_mono Icc_subset_Ici_self subset_rfl
  have hae : (Ioc 0 X ×ˢ Icc 0 π : Set (ℝ × ℝ)) =ᵐ[volume] Icc 0 X ×ˢ Icc 0 π := by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Filter.EventuallyEq.rfl
  have hcov : ∀ f : ℝ × ℝ → ℝ, IntegrableOn f (Ici 0 ×ˢ Icc 0 π) →
      ∫ q in Ioc 0 X ×ˢ Icc 0 π, f q = ∑ c, ∫ q in cellRect bx bt (box c), f q := by
    intro f hf
    rw [setIntegral_congr_set hae, ← hReq]
    exact grid_cover bx bt hbx hbt box hbox hcover (hf.mono_set (hReq ▸ hRSb))
  have hR'S : Ioc 0 X ×ˢ Icc 0 π ⊆ Ioi (0 : ℝ) ×ˢ Icc 0 π := prod_mono Ioc_subset_Ioi_self subset_rfl
  have hmono : ∀ g : ℝ × ℝ → ℝ, IntegrableOn g (Ici 0 ×ˢ Icc 0 π) → (∀ q, 0 ≤ g q) →
      ∑ c, ∫ q in cellRect bx bt (box c), g q ≤ ∫ q in Ioi 0 ×ˢ Icc 0 π, g q := by
    intro g hgi hg0
    rw [← hcov g hgi]
    exact setIntegral_mono_set (hgi.mono_set hSSb) (Filter.Eventually.of_forall hg0)
      hR'S.eventuallyLE
  -- split off the far region
  have hsplit : Ioi (0 : ℝ) ×ˢ Icc 0 π = (Ioc 0 X ×ˢ Icc 0 π) ∪ (Ioi X ×ˢ Icc 0 π) := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi hX0]
  have hdisj : Disjoint (Ioc 0 X ×ˢ Icc 0 π) (Ioi X ×ˢ Icc (0 : ℝ) π) := by
    rw [Set.disjoint_left]
    rintro q ⟨⟨-, h1⟩, -⟩ ⟨h2, -⟩
    exact absurd (lt_of_lt_of_le (mem_Ioi.1 h2) h1) (lt_irrefl _)
  have hFar : ∫ q in Ioi X ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) ≤ 0 := by
    refine setIntegral_nonpos (measurableSet_Ioi.prod measurableSet_Icc) fun q hq => ?_
    have h := qf_le_of_real (A := N (lp q)) (u := 0)
      (fun z => by rw [zero_mul]; exact hfar q ⟨mem_Ici.2 (le_of_lt (mem_Ioi.1 hq.1)), hq.2⟩ z) (w (lp q))
    rw [zero_mul] at h
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h
  have hFS : IntegrableOn (fun q : ℝ × ℝ => exp (2 * q.1) * qf (N (lp q)) (w (lp q)))
      (Ioi 0 ×ˢ Icc 0 π) := hF.mono_set hSSb
  rw [hsplit] at hFS
  have hLS : ∫ q in Ioi 0 ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) =
      (∫ q in Ioc 0 X ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q))) +
        ∫ q in Ioi X ×ˢ Icc 0 π, exp (2 * q.1) * qf (N (lp q)) (w (lp q)) := by
    rw [hsplit, setIntegral_union hdisj (measurableSet_Ioi.prod measurableSet_Icc)
      (hFS.mono_set subset_union_left) (hFS.mono_set subset_union_right)]
  rw [hLS, hcov _ hF]
  -- the cells
  have hcell := fun c => cell_bound_s bx bt hbx hbt hbt0 hbtn (box c) (hbox c) hNm hNb hw hlim hΓ
    (kind c) (cert c) (h0 c) (h1 c)
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcell c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter] at hsum
  have hN := hmono _ hn fun q => mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hG := hmono _ hg fun q => mul_nonneg (exp_pos _).le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g1 := mul_le_mul_of_nonneg_left hN hΓ
  have g2 := mul_le_mul_of_nonneg_left hG hlim
  linarith

end Dom

/-- **The cell premise with dominating symbols**: as `Table.OK`, with `DomValid` on the kind-≥1 cells. -/
structure TableOKs (T : Table) (N : Point → Matrix Idx Idx ℝ) (lim Γ : ℝ) : Prop where
  hbx : ∀ i < T.nx, T.bx i < T.bx (i + 1)
  hbt : ∀ j < T.nt, T.bt j < T.bt (j + 1)
  hbx0 : T.bx 0 = 0
  hbt0 : T.bt 0 = 0
  hbtn : T.bt T.nt = π
  hbox : ∀ c, (T.box c).i0 < (T.box c).i1 ∧ (T.box c).i1 ≤ T.nx ∧ (T.box c).j0 < (T.box c).j1 ∧
    (T.box c).j1 ≤ T.nt
  hcover : ∀ i < T.nx, ∀ j < T.nt, (Finset.univ.filter fun c => (T.box c).Mem i j).card = 1
  hfar : ∀ q ∈ Ici (T.bx T.nx) ×ˢ Icc 0 π, ∀ z : Idx → ℝ, LogPolar.rqf (N (LogPolar.lp q)) z ≤ 0
  h0 : ∀ c, T.kind c = false → ∀ q ∈ LogPolar.cellRect T.bx T.bt (T.box c), ∀ z : Idx → ℝ,
    LogPolar.rqf (LogPolar.Ntil N q) z ≤ 0
  h1 : ∀ c, T.kind c = true → DomValid (T.cert c) N (LogPolar.boxXi T.bx (T.box c))
    (LogPolar.boxA T.bx (T.box c)) (LogPolar.boxTh T.bt (T.box c)) (LogPolar.boxB T.bt (T.box c)) lim Γ

lemma TableOKs.angles {T : Table} {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} (h : TableOKs T N lim Γ) (c : Fin T.nc) :
    -π < LogPolar.boxTh T.bt (T.box c) ∧
      LogPolar.boxTh T.bt (T.box c) + LogPolar.boxB T.bt (T.box c) ≤ π := by
  obtain ⟨-, -, hj01, hj1⟩ := h.hbox c
  refine ⟨?_, ?_⟩
  · have : 0 ≤ LogPolar.boxTh T.bt (T.box c) :=
      h.hbt0 ▸ LogPolar.mono_of_succ T.bt h.hbt (Nat.zero_le _) (by omega)
    linarith [pi_pos]
  · simp only [LogPolar.boxTh, LogPolar.boxB, add_sub_cancel]
    exact h.hbtn ▸ LogPolar.mono_of_succ T.bt h.hbt hj1 le_rfl

/-- `trial_cells` (LowCells §3) with dominating symbols. -/
theorem trial_cells_s (κ : ℝ) [Fact (0 < κ)] (cc η lm : ℝ) (k : ℕ) (hη : 0 < η)
    {nx nt nc : ℕ} (bx bt : ℕ → ℝ) (hbx : ∀ i < nx, bx i < bx (i + 1))
    (hbt : ∀ j < nt, bt j < bt (j + 1)) (hbx0 : bx 0 = 0) (hbt0 : bt 0 = 0) (hbtn : bt nt = π)
    (box : Fin nc → LogPolar.CellBox)
    (hbox : ∀ c, (box c).i0 < (box c).i1 ∧ (box c).i1 ≤ nx ∧ (box c).j0 < (box c).j1 ∧
      (box c).j1 ≤ nt)
    (hcover : ∀ i < nx, ∀ j < nt, (Finset.univ.filter fun c => (box c).Mem i j).card = 1)
    (hfar : ∀ q ∈ Ici (bx nx) ×ˢ Icc 0 π, ∀ z : Idx → ℝ,
      LogPolar.rqf (symK cc η lm k (LogPolar.lp q)) z ≤ 0)
    (kind : Fin nc → Bool) (cert : Fin nc → LogPolar.CellCert) {lim Γ : ℝ} (hlim : 0 ≤ lim)
    (hΓ : 0 ≤ Γ)
    (h0 : ∀ c, kind c = false → ∀ q ∈ LogPolar.cellRect bx bt (box c), ∀ z : Idx → ℝ,
      LogPolar.rqf (LogPolar.Ntil (symK cc η lm k) q) z ≤ 0)
    (h1 : ∀ c, kind c = true → DomValid (cert c) (symK cc η lm k) (LogPolar.boxXi bx (box c))
      (LogPolar.boxA bx (box c)) (LogPolar.boxTh bt (box c)) (LogPolar.boxB bt (box c)) lim Γ)
    (u : TestSol κ) :
    ∫ x, LogPolar.qf (symK cc η lm k x) (u.val x) ∂dx ≤
      rowsum bx bt box kind cert u.val + rowsum bx bt box kind cert (reflY u.val) +
        lim * ‖γ₀ κ u‖ ^ 2 + Γ * ‖ι₀ κ u‖ ^ 2 := by
  have hu := u.lip
  have hr := hu.reflY
  obtain ⟨⟨K, hK⟩, hcs, -, -⟩ := hu
  obtain ⟨⟨K', hK'⟩, hcs', -, -⟩ := hr
  obtain ⟨C, hC⟩ := symK_bound cc η lm k hη
  have cs1 := cell_sum_s bx bt hbx hbt hbx0 hbt0 hbtn box hbox hcover (symK_meas cc η lm k)
    hC hfar kind cert hlim hΓ h0 h1 hK hcs
  have cs2 := cell_sum_s bx bt hbx hbt hbx0 hbt0 hbtn box hbox hcover (symK_meas cc η lm k)
    hC hfar kind cert hlim hΓ h0 h1 hK' hcs'
  rw [upper_eq] at cs1 cs2
  have eF := split_refl (integrable_qf u.lip (symK_meas cc η lm k) hC)
  have eG := split_refl (integrable_gradSq u.lip)
  have eN := split_refl (integrable_nsq u.lip)
  simp only [qf_symK_refl, ← gradSq_refl, ← nsq_refl] at eF eG eN
  have hγ : ‖γ₀ κ u‖ ^ 2 = ∫ x, LogPolar.gradSq u.val x ∂dx := by rw [γ₀_apply, norm_γ₀ₗ_sq]; rfl
  have hι : ‖ι₀ κ u‖ ^ 2 = ∫ x, LogPolar.nsq (u.val x) ∂dx := by rw [ι₀_apply, norm_ι₀ₗ_sq]; rfl
  rw [eF, hγ, hι, eG, eN]
  unfold rowsum
  linarith


/-- `cells_lower_V` (LowCells §6) with dominating symbols: (A − Γ)‖ι w‖² − lim‖γ w‖² − ‖Λ w‖² ≤ ∫_Ω q(x, ι w). -/
theorem cells_lower_V_s (κ : ℝ) [Fact (0 < κ)] (cc η lm : ℝ) (k : ℕ) (hη : 0 < η) (T : Table) {lim Γ : ℝ}
    (hlim : 0 ≤ lim) (hΓ : 0 ≤ Γ) (hT : TableOKs T (symK cc η lm k) lim Γ) (w : Vκ κ) :
    (aK cc lm k - Γ) * ‖ι κ w‖ ^ 2 - lim * ‖γ κ w‖ ^ 2 - ‖lam1 T hT.angles κ w‖ ^ 2 ≤
      ∫ x, q (centreField LC) LC (rotDelta k) η x ((ι κ w : Mass) x) ∂dx := by
  obtain ⟨hm, B, hB, Kb, hKb, -, -⟩ := centreField_data
  have hc : (0 : ℝ) ≤ LC := by norm_num [LC]
  have hδ : 0 ≤ rotDelta k := Freq.rotDelta_nonneg k
  rw [integral_q_eq (centreField LC) hm hKb hB hc hδ hη]
  set Q := qOp (centreField LC) hm hKb hB hc hδ hη
  have hcl : IsClosed {v : UniformSpace.Completion (TestSol κ) |
      (aK cc lm k - Γ) * ‖ι κ v‖ ^ 2 - lim * ‖γ κ v‖ ^ 2 - ‖lam1 T hT.angles κ v‖ ^ 2 ≤
        (inner ℂ (ι κ v) (Q (ι κ v))).re} := by
    refine isClosed_le ?_ ?_
    · exact ((continuous_const.mul (((ι κ).continuous.norm).pow 2)).sub
        (continuous_const.mul (((γ κ).continuous.norm).pow 2))).sub
        (((lam1 T hT.angles κ).continuous.norm).pow 2)
    · exact Complex.continuous_re.comp (((ι κ).continuous).inner (Q.continuous.comp (ι κ).continuous))
  refine UniformSpace.Completion.induction_on (p := fun v : UniformSpace.Completion (TestSol κ) =>
    (aK cc lm k - Γ) * ‖ι κ v‖ ^ 2 - lim * ‖γ κ v‖ ^ 2 - ‖lam1 T hT.angles κ v‖ ^ 2 ≤
      (inner ℂ (ι κ v) (Q (ι κ v))).re) w hcl fun u => ?_
  change (aK cc lm k - Γ) * ‖ι κ (toVκ κ u)‖ ^ 2 - lim * ‖γ κ (toVκ κ u)‖ ^ 2 -
    ‖lam1 T hT.angles κ (toVκ κ u)‖ ^ 2 ≤ (inner ℂ (ι κ (toVκ κ u)) (Q (ι κ (toVκ κ u)))).re
  rw [norm_lam1_trial, ι_toVκ, γ_toVκ, ← integral_q_eq (centreField LC) hm hKb hB hc hδ hη]
  have he : ∫ x, q (centreField LC) LC (rotDelta k) η x ((ι₀ κ u : Mass) x) ∂dx =
      ∫ x, (aK cc lm k * LogPolar.nsq (u.val x) - LogPolar.qf (symK cc η lm k x) (u.val x)) ∂dx := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ι₀ₗ κ u] with x hx
    rw [ι₀_apply, hx, qf_symK_eq]
    simp only [vec]
    ring
  obtain ⟨C, hC⟩ := symK_bound cc η lm k hη
  rw [he, integral_sub ((integrable_nsq u.lip).const_mul _) (integrable_qf u.lip (symK_meas cc η lm k) hC),
    integral_const_mul]
  have htr := trial_cells_s κ cc η lm k hη T.bx T.bt hT.hbx hT.hbt hT.hbx0 hT.hbt0 hT.hbtn T.box hT.hbox
    hT.hcover hT.hfar T.kind T.cert hlim hΓ hT.h0 hT.h1 u
  have hι : ‖ι₀ κ u‖ ^ 2 = ∫ x, LogPolar.nsq (u.val x) ∂dx := by rw [ι₀_apply, norm_ι₀ₗ_sq]; rfl
  rw [hι] at htr ⊢
  linarith

/-- `lower_of_cells` (LowCells §7) with dominating symbols, with the rows named: Λ = `lam1 T hT.angles (kapK k)`
(the factorisation clause must speak of the same Λ; `notes/lean/factorisation-spec.md`). -/
theorem lower_of_cells_s_lam (cc η gl lm : ℝ) (k : ℕ) (hη : 0 < η) (hlim : 0 ≤ 1 - η - cc - gl)
    (hγ : 0 ≤ rotGamma k) (T : Table)
    (hT : TableOKs T (symK cc η lm k) (1 - η - cc - gl) (rotGamma k * Freq.kapK k)) (w : Freq.HSK k) :
      (cc - rotGamma k) * ‖w‖ ^ 2 + gl * Freq.gK k w ^ 2 +
        (lm + rotDelta k * (8.5561 * k - omP k)) * Freq.mK k w ^ 2 ≤
        (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖lam1 T hT.angles (Freq.kapK k) w‖ ^ 2 := by
  have hκ := Freq.kapK_pos k
  have hΓ : 0 ≤ rotGamma k * Freq.kapK k := mul_nonneg hγ hκ.le
  obtain ⟨hm, B, hB, Kb, hKb, hdiv, hrep⟩ := centreField_data
  have hc : (0 : ℝ) ≤ LC := by norm_num [LC]
  have hδ : 0 ≤ rotDelta k := Freq.rotDelta_nonneg k
  have hV := cells_lower_V_s (Freq.kapK k) cc η lm k hη T hlim hΓ hT w
  have hD := drift_strain_lower (centreField LC) (Freq.kapK k) hm B hB hKb hdiv hc hδ hη w
  rw [← baseTransportK_eq (Freq.kapK k) hrep] at hD
  have hG := grad_mass_rot (Freq.kapK k) (rotDelta k) (8.5561 * k) w
  have hsplit : (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re =
      ((1 - (rotDelta k : ℂ) * Complex.I) * (inner ℂ w (gradOp (Freq.kapK k) w) +
        (((8.5561 * k : ℝ) : ℂ) * Complex.I) * inner ℂ w (massOp (Freq.kapK k) w))).re +
      ((1 - (rotDelta k : ℂ) * Complex.I) * ((LC : ℂ) *
        inner ℂ w (Freq.baseTransportK (Freq.kapK k) LC w))).re := by
    rw [← Complex.add_re, ← mul_add]
    simp only [Freq.dRotK, Freq.centreK, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_right, inner_smul_right]
  have hN := norm_sq_split (Freq.kapK k) w
  rw [hsplit, hG]
  simp only [Freq.gK, Freq.mK]
  rw [hN]
  have e1 : 0 ≤ rotGamma k * ‖γ (Freq.kapK k) w‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
  unfold aK at hV
  nlinarith [hV, hD, e1]

/-- `lower_of_cells` (LowCells §7) with dominating symbols. -/
theorem lower_of_cells_s (cc η gl lm : ℝ) (k : ℕ) (hη : 0 < η) (hlim : 0 ≤ 1 - η - cc - gl)
    (hγ : 0 ≤ rotGamma k) (T : Table)
    (hT : TableOKs T (symK cc η lm k) (1 - η - cc - gl) (rotGamma k * Freq.kapK k)) :
    ∃ (n : ℕ) (Λ : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin n)), ∀ w,
      (cc - rotGamma k) * ‖w‖ ^ 2 + gl * Freq.gK k w ^ 2 +
        (lm + rotDelta k * (8.5561 * k - omP k)) * Freq.mK k w ^ 2 ≤
        (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λ w‖ ^ 2 :=
  ⟨_, lam1 T hT.angles (Freq.kapK k), lower_of_cells_s_lam cc η gl lm k hη hlim hγ T hT⟩

/-! ## 6. The cell premise of the table from the records, and the conclusions -/

lemma budget_max {d τ μ lim : ℝ} (hlim : 0 ≤ lim) (h : (d + τ) * μ ≤ lim) :
    (max d (-τ) + τ) * μ ≤ lim := by
  rcases le_total d (-τ) with hd | hd
  · rw [max_eq_right hd, neg_add_cancel, zero_mul]; exact hlim
  · rw [max_eq_left hd]; exact h

lemma gam_of {s Γ x : ℝ} (h : s ≤ Γ * exp (2 * x)) : s * exp (-(2 * x)) ≤ Γ := by
  have := mul_le_mul_of_nonneg_right h (exp_pos (-(2 * x))).le
  rwa [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at this

lemma BOf_symm (c : CellRec) (i j : Idx) : BOf c i j = BOf c j i := by
  unfold BOf
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The kind-≥1 certificate of one record from its (b) premise and its `cellOK` facts. -/
lemma domValid_of_rec {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ} {bx bt : ℕ → ℝ} {c : CellRec} (hlim : 0 ≤ lim)
    (hP : PoincHigh) (hk0 : c.kind ≠ 0)
    (hok : c.mx ≤ 7 ∧ c.mt ≤ 7 ∧ 0 < c.invTauLo ∧ c.invTauLo ≤ c.invTauHi ∧ 0 ≤ c.cost ∧ 0 ≤ c.price)
    (hC : RecCertified N lim Γ bx bt c) :
    DomValid (certOf c) N (LogPolar.boxXi bx (recBox c)) (LogPolar.boxA bx (recBox c))
      (LogPolar.boxTh bt (recBox c)) (LogPolar.boxB bt (recBox c)) lim Γ := by
  obtain ⟨hm1, hm2, hlo, hlohi, hcost, hprice⟩ := hok
  obtain ⟨Ns, hNm, hNs, hNb, hi, hrest⟩ := hC
  obtain ⟨hprem, hcap, hgam⟩ := hrest hk0
  have hτ : 0 < tauOf c := by
    unfold tauOf; exact one_div_pos.2 (by exact_mod_cast hlo.trans_le hlohi)
  have hQ : ∀ q, q ∈ Icc (LogPolar.boxXi bx (recBox c))
      (LogPolar.boxXi bx (recBox c) + LogPolar.boxA bx (recBox c)) ×ˢ
      Icc (LogPolar.boxTh bt (recBox c))
      (LogPolar.boxTh bt (recBox c) + LogPolar.boxB bt (recBox c)) →
      q ∈ LogPolar.cellRect bx bt (recBox c) := fun q hq => by
    rwa [LogPolar.cellRect_eq]
  refine ⟨Ns, hNm, hNs, ?_, fun q hq z => (hi q (hQ q hq) z).1, ?_⟩
  · obtain ⟨C, hC'⟩ := hNb
    exact ⟨C, fun x hx i j => hC' x (by rwa [LogPolar.cellRect_eq]) i j⟩
  · refine
      { hm₁ := hm1, hm₂ := hm2, pp₁ := pp_MUP hP hm1, pp₂ := pp_MUP hP hm2, hM₁ := MUP_pos _,
        hM₂ := MUP_pos _, hτ := hτ, huτ := ?_, hBs := BOf_symm _, hcst := ?_, hu := ?_, prem := ?_,
        budget := ?_, gam := gam_of hgam }
    · show 0 ≤ max (c.d : ℝ) (-tauOf c) + tauOf c
      linarith [le_max_right (c.d : ℝ) (-tauOf c)]
    · show 0 ≤ cstOf c
      unfold cstOf; exact_mod_cast add_nonneg hcost hprice
    · intro q hq z
      have hs : 0 ≤ ∑ i : Idx, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (hi q (hQ q hq) z).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
    · intro v
      have := hprem v
      rw [LogPolar.cellRect_eq] at this
      exact this
    · exact budget_max hlim hcap

/-- **`TableOKs` of the record table** from the data facts, the per-record (b) premise, the far premise and the
Poincaré constants of degrees 2 … 7. -/
theorem OKs_of_records {cs : List CellRec} {kn : List ℚ × List ℚ} {N : Point → Matrix Idx Idx ℝ} {lim Γ : ℝ}
    (hlim : 0 ≤ lim) (hD : recordFactsB cs kn = true)
    (hC : ∀ c ∈ cs, RecCertified N lim Γ (knX kn) (knT kn) c)
    (hfar : ∀ x : Point, 17000 ≤ radius x → ∀ z : Idx → ℝ, LogPolar.rqf (N x) z ≤ 0)
    (hP : PoincHigh) : TableOKs (tblOf cs kn) N lim Γ := by
  unfold recordFactsB at hD
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
  obtain ⟨⟨⟨hM, hcell⟩, hcov⟩, hend⟩ := hD
  rw [List.all_eq_true] at hcell
  obtain ⟨hl1, hl2, hh1, hh2, hlast, hinc1, hinc2⟩ := meshOK_spec hM
  have hrec : ∀ c : Fin cs.length, cellOK (kn.1.length - 1) (kn.2.length - 1) cs[c.1] = true :=
    fun c => hcell _ (List.getElem_mem _)
  refine
    { hbx := ?_, hbt := ?_, hbx0 := ?_, hbt0 := ?_, hbtn := ?_, hbox := ?_, hcover := ?_, hfar := ?_,
      h0 := ?_, h1 := ?_ }
  · intro i hi
    have hi' : i < kn.1.length - 1 := hi
    show knX kn i < knX kn (i + 1)
    unfold knX
    exact_mod_cast increasing_getD hinc1 i (by omega)
  · intro j hj
    have hj' : j < kn.2.length - 1 := hj
    show knT kn j < knT kn (j + 1)
    exact scaledAngle_lt (increasing_getD hinc2 j (by omega))
  · show knX kn 0 = 0
    unfold knX; rw [head_getD hh1]; simp
  · show knT kn 0 = 0
    unfold knT; rw [head_getD hh2, scaledAngle_zero]
  · show knT kn (kn.2.length - 1) = π
    unfold knT; rw [last_getD (by omega) hlast, scaledAngle_flPi]
  · intro c
    exact (cellOK_spec (hrec c)).1
  · intro i hi j hj
    exact coverOK_card (fun c hc => by
      obtain ⟨h1, -, h3, h4⟩ := (cellOK_spec (hcell c hc)).1
      exact ⟨h1, h3, h4⟩) hcov hi hj
  · have hX : (98387 / 10000 : ℝ) ≤ knX kn (kn.1.length - 1) := by
      unfold knX
      have := (Rat.cast_le (K := ℝ)).2 hend
      push_cast at this
      exact this
    have h17 : (17000 : ℝ) ≤ exp (knX kn (kn.1.length - 1)) :=
      exp_mesh_end.trans (exp_le_exp.2 (by norm_num at hX ⊢; linarith))
    exact far_of_radius h17 hfar
  · intro c hk q hq z
    have hk0 : cs[c.1].kind = 0 := by
      have : decide (cs[c.1].kind ≠ 0) = false := hk
      simpa using this
    obtain ⟨Ns, -, -, -, hi, -⟩ := hC _ (List.getElem_mem c.2)
    have hd : (cs[c.1].d : ℝ) ≤ 0 := by exact_mod_cast (cellOK_spec (hrec c)).2.1 hk0
    have h2 := hi q hq z
    have hs : 0 ≤ ∑ i : Idx, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h2.1.trans (h2.2.trans (mul_nonpos_of_nonpos_of_nonneg hd hs))
  · intro c hk
    have hk0 : cs[c.1].kind ≠ 0 := by
      have : decide (cs[c.1].kind ≠ 0) = true := hk
      simpa using this
    exact domValid_of_rec hlim hP hk0 ((cellOK_spec (hrec c)).2.2 hk0) (hC _ (List.getElem_mem c.2))

/-- **The lower clause of `Freq.lowCore k` from the cell records** (2 ≤ k ≤ 11): under the data facts of the pinned
files, the (b) premise of every record, the far premise and the Poincaré constants of degrees 2 … 7 (BLOCKED),
there is a continuous linear Λ with the lower form of `lowCore` (reserves .0099, .0039) for every w ∈ HSK k. -/
theorem lowCore_lower_of_records {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 11) (F : CellFile k true)
    (M : MeshFile (meshSep k)) (hD : RecordFacts F M) (hC : CellCertified k F M) (hfar : FarCertified k)
    (hP : PoincHigh) :
    ∃ (n : ℕ) (Λ : Freq.HSK k →L[ℂ] EuclideanSpace ℂ (Fin n)), ∀ w,
      ((5404319552844595/18014398509481984:ℝ) - rotGamma k) * ‖w‖ ^ 2 + 0.0099 * Freq.gK k w ^ 2 +
        0.0039 * Freq.mK k w ^ 2 ≤ (Freq.dRotK k * inner ℂ w (Freq.centreK k w)).re + ‖Λ w‖ ^ 2 := by
  have h12 : k ≠ 12 := by omega
  have hsym : symP k = symK cLo etaLo lmLo k := by simp only [symP, ccP, etaP, lmP, h12, if_false]
  have hlimP : limP k = 1 - etaLo - cLo - glP := by simp only [limP, ccP, etaP, h12, if_false]
  have hη : 0 < etaLo := by unfold etaLo; norm_num
  have hlim : 0 ≤ 1 - etaLo - cLo - glP := by unfold etaLo cLo glP; norm_num
  have hT0 := OKs_of_records (cs := F.cells) (kn := M.knots) (hlimP ▸ hlim) hD hC hfar hP
  rw [hsym, hlimP] at hT0
  have hT : TableOKs (tbl F M) (symK cLo etaLo lmLo k) (1 - etaLo - cLo - glP) (rotGamma k * Freq.kapK k) :=
    hT0
  obtain ⟨n, Λ, h⟩ := lower_of_cells_s cLo etaLo glP lmLo k hη hlim (rotGamma_nonneg k) (tbl F M) hT
  refine ⟨n, Λ, fun w => ?_⟩
  have hw := h w
  have hc : cLo = (5404319552844595/18014398509481984:ℝ) := by unfold cLo; norm_num
  have hg : (0.0099 : ℝ) ≤ glP := by unfold glP; norm_num
  have hm := lo_mass hk2 hk
  rw [hc] at hw
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK k w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK k w))]

/-- **The lower clause of `Freq.rotCore` from the cell records** (k = 12; c = η = .45, gl = .010, l_m = .008). -/
theorem rotCore_lower_of_records (F : CellFile 12 true) (M : MeshFile (meshSep 12)) (hD : RecordFacts F M)
    (hC : CellCertified 12 F M) (hfar : FarCertified 12) (hP : PoincHigh) :
    ∃ (n : ℕ) (Λ : Freq.HSK 12 →L[ℂ] EuclideanSpace ℂ (Fin n)), ∀ w,
      ((8106479329266893/18014398509481984:ℝ) - rotGamma 12) * ‖w‖ ^ 2 + 0.0099 * Freq.gK 12 w ^ 2 +
        0.0079 * Freq.mK 12 w ^ 2 ≤ (Freq.dRotK 12 * inner ℂ w (Freq.centreK 12 w)).re + ‖Λ w‖ ^ 2 := by
  have hsym : symP 12 = symK cHi cHi lmHi 12 := by simp only [symP, ccP, etaP, lmP, if_true]
  have hlimP : limP 12 = 1 - cHi - cHi - glP := by simp only [limP, ccP, etaP, if_true]
  have hη : 0 < cHi := by unfold cHi; norm_num
  have hlim : 0 ≤ 1 - cHi - cHi - glP := by unfold cHi glP; norm_num
  have hT0 := OKs_of_records (cs := F.cells) (kn := M.knots) (hlimP ▸ hlim) hD hC hfar hP
  rw [hsym, hlimP] at hT0
  have hT : TableOKs (tbl F M) (symK cHi cHi lmHi 12) (1 - cHi - cHi - glP) (rotGamma 12 * Freq.kapK 12) :=
    hT0
  obtain ⟨n, Λ, h⟩ := lower_of_cells_s cHi cHi glP lmHi 12 hη hlim (rotGamma_nonneg 12) (tbl F M) hT
  refine ⟨n, Λ, fun w => ?_⟩
  have hw := h w
  have hc : cHi = (8106479329266893/18014398509481984:ℝ) := by unfold cHi; norm_num
  have hg : (0.0099 : ℝ) ≤ glP := by unfold glP; norm_num
  have hm := hi_mass
  rw [hc] at hw
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK 12 w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK 12 w))]

/-- **`rotCore_lower_of_records` with the rows named**: Λ = `lam1 (tbl F M) hθ (kapK 12)` for any proof hθ of the angle
bounds (all such Λ are the same term). -/
theorem rotCore_lower_of_records_lam (F : CellFile 12 true) (M : MeshFile (meshSep 12)) (hD : RecordFacts F M)
    (hC : CellCertified 12 F M) (hfar : FarCertified 12) (hP : PoincHigh)
    (hθ : ∀ c, -π < LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) ∧
      LogPolar.boxTh (tbl F M).bt ((tbl F M).box c) + LogPolar.boxB (tbl F M).bt ((tbl F M).box c) ≤ π)
    (w : Freq.HSK 12) :
    ((8106479329266893/18014398509481984:ℝ) - rotGamma 12) * ‖w‖ ^ 2 + 0.0099 * Freq.gK 12 w ^ 2 +
      0.0079 * Freq.mK 12 w ^ 2 ≤ (Freq.dRotK 12 * inner ℂ w (Freq.centreK 12 w)).re +
        ‖lam1 (tbl F M) hθ (Freq.kapK 12) w‖ ^ 2 := by
  have hsym : symP 12 = symK cHi cHi lmHi 12 := by simp only [symP, ccP, etaP, lmP, if_true]
  have hlimP : limP 12 = 1 - cHi - cHi - glP := by simp only [limP, ccP, etaP, if_true]
  have hη : 0 < cHi := by unfold cHi; norm_num
  have hlim : 0 ≤ 1 - cHi - cHi - glP := by unfold cHi glP; norm_num
  have hT0 := OKs_of_records (cs := F.cells) (kn := M.knots) (hlimP ▸ hlim) hD hC hfar hP
  rw [hsym, hlimP] at hT0
  have hT : TableOKs (tbl F M) (symK cHi cHi lmHi 12) (1 - cHi - cHi - glP) (rotGamma 12 * Freq.kapK 12) :=
    hT0
  have hw := lower_of_cells_s_lam cHi cHi glP lmHi 12 hη hlim (rotGamma_nonneg 12) (tbl F M) hT w
  change _ ≤ _ + ‖lam1 (tbl F M) hθ (Freq.kapK 12) w‖ ^ 2 at hw
  have hc : cHi = (8106479329266893/18014398509481984:ℝ) := by unfold cHi; norm_num
  have hg : (0.0099 : ℝ) ≤ glP := by unfold glP; norm_num
  have hm := hi_mass
  rw [hc] at hw
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (Freq.gK 12 w)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Freq.mK 12 w))]

/-! ## Guards: the data facts on the pinned files (compiled evaluation through `include_str`; no theorem depends on
these strings) -/

private def mesh2 : String := include_str "../../data/cells/mesh-sep2.txt"
private def recs : List (ℕ × String) :=
  [(2, include_str "../../data/cells/cells-2e.txt"), (3, include_str "../../data/cells/cells-3e.txt"),
   (4, include_str "../../data/cells/cells-4e.txt"), (5, include_str "../../data/cells/cells-5e.txt"),
   (6, include_str "../../data/cells/cells-6e.txt"), (7, include_str "../../data/cells/cells-7e.txt"),
   (8, include_str "../../data/cells/cells-8e.txt"), (9, include_str "../../data/cells/cells-9e.txt"),
   (10, include_str "../../data/cells/cells-10e.txt"), (11, include_str "../../data/cells/cells-11e.txt"),
   (12, include_str "../../data/cells/cells-12e.txt")]

-- The guarded strings are the pinned files.
#guard Sha256.hex mesh2.toUTF8 = meshDigest 2
#guard recs.all fun (k, s) => Sha256.hex s.toUTF8 == cellDigest k true
-- `RecordFacts F M` for k = 2 … 12 (`F.cells = (parseCells F.1).getD []`, `M.knots = (parseMesh M.1).getD ([], [])`).
#guard recs.all fun (_, s) => recordFactsB ((parseCells s).getD []) ((parseMesh mesh2).getD ([], []))
-- Controls, guarded negated: the k = 12 records without their first cell, and a mesh-end bound past the last knot.
#guard !recordFactsB (((parseCells (recs.getLast!).2).getD []).tail) ((parseMesh mesh2).getD ([], []))
#guard !(decide ((98388 / 10000 : ℚ) ≤ ((parseMesh mesh2).getD ([], [])).1.getD 160 0))

lemma meshSep_ge {k : ℕ} (hk : 2 ≤ k) : meshSep k = 2 := by unfold meshSep; rw [if_neg (by omega)]

end LowCellsData
end Karman.Wake

#print axioms Karman.Wake.LowCellsData.coverOK_card
#print axioms Karman.Wake.LowCellsData.pp_MUP_zero
#print axioms Karman.Wake.LowCellsData.pp_MUP_one
#print axioms Karman.Wake.LowCellsData.cell_sum_s
#print axioms Karman.Wake.LowCellsData.lower_of_cells_s
#print axioms Karman.Wake.LowCellsData.OKs_of_records
#print axioms Karman.Wake.LowCellsData.lowCore_lower_of_records
#print axioms Karman.Wake.LowCellsData.rotCore_lower_of_records
#print axioms Karman.Wake.LowCellsData.rotCore_lower_of_records_lam

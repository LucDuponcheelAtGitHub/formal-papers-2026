module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.SlotInvariance
public import Papers.arxiv_2610_15478.TimedAutomata
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alur–Dill Region Codes and Timed-Automaton Bisimulation

This module formalizes finite Alur–Dill region codes (`RegionCode K C`) augmented with a global
fractional-time coordinate `c_frac = Fin.last C`:

* Explicit computable radix bijection `encodeRegion` / `decodeRegion` between `RegionCode K C` and
  `Fin ((K + 2) ^ C * (C + 2) ^ (C + 1))`.
* Computable constraint evaluation (`regionAtomSat`, `regionConstraintSat`), clock reset
  (`regionReset`), deterministic immediate time successor (`timeSucc`), and integer-boundary tick
  detector (`tick`).
* Exact forward soundness (`exists_delay_timeSucc`, `exists_pos_delay_same_region`) and backward
  completeness (`exists_timeSucc_iter_of_delay`) against concrete timed-automaton valuations.
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

/-! ### Maximum clock threshold constant -/

/-- Maximum bound in a list of concrete clock atoms. -/
@[expose] def atomsMaxConst (cs : List ConcreteAtom) : ℕ :=
  cs.foldl (fun m a ↦ max m a.bound) 0

/-- Maximum clock threshold constant appearing in any invariant or guard of `A`. -/
@[expose] def ConcreteTA.maxConst (A : ConcreteTA) : ℕ :=
  max (A.invariants.foldl (fun acc inv ↦ max acc (atomsMaxConst inv)) 0)
      (A.edges.foldl (fun acc e ↦ max acc (atomsMaxConst e.guard)) 0)

private lemma foldl_max_ge {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun m a ↦ max m (f a)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left _ _).trans (ih _)

private lemma foldl_max_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) {x : α}
    (hx : x ∈ l) : f x ≤ l.foldl (fun m a ↦ max m (f a)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact (le_max_right _ _).trans (foldl_max_ge f ys _)
    · exact ih _ hmem

theorem ConcreteTA.le_maxConst_of_inv {A : ConcreteTA} (hw : A.WellFormed)
    (l : Fin A.numLocs) {a : AtomicConstraint (Fin A.numClocks)}
    (ha : a ∈ (A.toTA hw).invariant l) : a.bound ≤ A.maxConst := by
  have hinv_len : A.invariants.length = A.numLocs := by
    have h := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.1.1.1.2
  rw [ConcreteTA.toTA_def, mem_toConstraint_iff] at ha
  obtain ⟨ca, hca_mem, _, _, hca_bnd⟩ := ha
  rw [← hca_bnd]
  have hget : A.invariants.getD l.val [] = A.invariants[l.val]'(by omega) := by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : l.val < A.invariants.length)]
  rw [hget] at hca_mem
  have h1 : ca.bound ≤ atomsMaxConst (A.invariants[l.val]'(by omega)) :=
    foldl_max_mem ConcreteAtom.bound _ 0 hca_mem
  have h2 : atomsMaxConst (A.invariants[l.val]'(by omega)) ≤
      A.invariants.foldl (fun acc inv ↦ max acc (atomsMaxConst inv)) 0 :=
    foldl_max_mem atomsMaxConst A.invariants 0 (List.getElem_mem _)
  exact (h1.trans h2).trans (le_max_left _ _)

theorem ConcreteTA.le_maxConst_of_edge {A : ConcreteTA} (hw : A.WellFormed)
    {e : Edge (Fin A.numActions) (Fin A.numLocs) (Fin A.numClocks)}
    (he : e ∈ (A.toTA hw).edges) {a : AtomicConstraint (Fin A.numClocks)}
    (ha : a ∈ e.guard) : a.bound ≤ A.maxConst := by
  obtain ⟨ce, hce_mem, hce_eq⟩ := he
  obtain ⟨_, _, hgrd, _, _, _⟩ := ConcreteEdge.toEdge?_eq_some hce_eq
  rw [hgrd, mem_toConstraint_iff] at ha
  obtain ⟨ca, hca_mem, _, _, hca_bnd⟩ := ha
  rw [← hca_bnd]
  have h1 : ca.bound ≤ atomsMaxConst ce.guard :=
    foldl_max_mem ConcreteAtom.bound _ 0 hca_mem
  have h2 : atomsMaxConst ce.guard ≤
      A.edges.foldl (fun acc e ↦ max acc (atomsMaxConst e.guard)) 0 :=
    foldl_max_mem (fun e ↦ atomsMaxConst e.guard) A.edges 0 hce_mem
  exact (h1.trans h2).trans (le_max_right _ _)

/-! ### Finite region codes and explicit radix bijection -/

/-- Finite Alur–Dill region code for `C` clocks with threshold cap `K` and global fractional-time
coordinate `Fin.last C`. -/
@[ext]
structure RegionCode (K C : ℕ) where
  /-- Capped integer part of each clock (`K + 1` denotes `> K`). -/
  intPart : Fin C → Fin (K + 2)
  /-- Canonical rank of the fractional parts of clocks `0..C-1` and global time `Fin.last C`. -/
  fracRank : Fin (C + 1) → Fin (C + 2)
  deriving DecidableEq

/-- Cardinality of the radix code space for `RegionCode K C`. -/
@[expose] def regionCount (K C : ℕ) : ℕ :=
  (K + 2) ^ C * (C + 2) ^ (C + 1)

theorem regionCount_pos (K C : ℕ) : 0 < regionCount K C :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

/-- Radix encoding of a tuple `f : Fin n → Fin B` into `Fin (B ^ n)`. -/
@[expose] def encodeFinFun (B : ℕ) : ∀ {n : ℕ}, (Fin n → Fin B) → Fin (B ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, f =>
    let rest := encodeFinFun B (fun i : Fin n ↦ f i.castSucc)
    ⟨rest.val * B + (f (Fin.last n)).val, by
      have h1 := rest.isLt
      have h2 := (f (Fin.last n)).isLt
      calc rest.val * B + (f (Fin.last n)).val
          < rest.val * B + B := Nat.add_lt_add_left h2 _
        _ = (rest.val + 1) * B := by ring
        _ ≤ B ^ n * B := Nat.mul_le_mul_right B h1
        _ = B ^ (n + 1) := by rw [Nat.pow_succ]⟩

/-- Radix decoding from `Fin (B ^ n)` back to `Fin n → Fin B` (for `0 < B`). -/
@[expose] def decodeFinFun (B : ℕ) (hB : 0 < B) : ∀ {n : ℕ}, Fin (B ^ n) → (Fin n → Fin B)
  | 0, _ => fun i ↦ i.elim0
  | n + 1, x =>
    let q : Fin (B ^ n) := ⟨x.val / B, by
      rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_succ]; exact x.isLt⟩
    let r : Fin B := ⟨x.val % B, Nat.mod_lt _ hB⟩
    Fin.snoc (decodeFinFun B hB q) r

theorem decodeFinFun_encodeFinFun (B : ℕ) (hB : 0 < B) :
    ∀ {n : ℕ} (f : Fin n → Fin B), decodeFinFun B hB (encodeFinFun B f) = f
  | 0, f => funext fun i ↦ i.elim0
  | n + 1, f => by
    funext i
    dsimp only [encodeFinFun, decodeFinFun]
    have hq : ((encodeFinFun B fun j : Fin n ↦ f j.castSucc).val * B + (f (Fin.last n)).val) / B =
        (encodeFinFun B fun j : Fin n ↦ f j.castSucc).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (f (Fin.last n)).isLt, add_zero]
    have hr : ((encodeFinFun B fun j : Fin n ↦ f j.castSucc).val * B + (f (Fin.last n)).val) % B =
        (f (Fin.last n)).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f (Fin.last n)).isLt]
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]; exact Fin.ext hr
    · intro j
      simp only [Fin.snoc_castSucc]
      have hq' : (⟨((encodeFinFun B fun j : Fin n ↦ f j.castSucc).val * B +
          (f (Fin.last n)).val) / B,
          by rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_succ]; exact (encodeFinFun B f).isLt⟩ :
          Fin (B ^ n)) = encodeFinFun B (fun j : Fin n ↦ f j.castSucc) := Fin.ext hq
      rw [hq', decodeFinFun_encodeFinFun B hB]

theorem encodeFinFun_decodeFinFun (B : ℕ) (hB : 0 < B) :
    ∀ {n : ℕ} (x : Fin (B ^ n)), encodeFinFun B (decodeFinFun B hB x) = x
  | 0, x => by
    apply Fin.ext
    dsimp only [encodeFinFun]
    have hx := x.isLt
    simp only [Nat.pow_zero] at hx
    omega
  | n + 1, x => by
    apply Fin.ext
    dsimp only [encodeFinFun, decodeFinFun]
    let q : Fin (B ^ n) := ⟨x.val / B, by
      rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_succ]; exact x.isLt⟩
    have h1 : (fun j : Fin n ↦ Fin.snoc (α := fun _ ↦ Fin B) (decodeFinFun B hB q)
        ⟨x.val % B, Nat.mod_lt _ hB⟩ j.castSucc) = decodeFinFun B hB q := by
      funext j; simp [Fin.snoc_castSucc]
    rw [h1, encodeFinFun_decodeFinFun B hB q, Fin.snoc_last]
    dsimp only [q]
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Explicit computable bijection `RegionCode K C → Fin (regionCount K C)`. -/
@[expose] def encodeRegion {K C : ℕ} (r : RegionCode K C) : Fin (regionCount K C) :=
  let a := encodeFinFun (K + 2) r.intPart
  let b := encodeFinFun (C + 2) r.fracRank
  ⟨a.val * (C + 2) ^ (C + 1) + b.val, by
    have h1 := a.isLt
    have h2 := b.isLt
    calc a.val * (C + 2) ^ (C + 1) + b.val
        < a.val * (C + 2) ^ (C + 1) + (C + 2) ^ (C + 1) := Nat.add_lt_add_left h2 _
      _ = (a.val + 1) * (C + 2) ^ (C + 1) := by ring
      _ ≤ (K + 2) ^ C * (C + 2) ^ (C + 1) := Nat.mul_le_mul_right _ h1⟩

/-- Inverse of `encodeRegion`. -/
@[expose] def decodeRegion (K C : ℕ) (x : Fin (regionCount K C)) : RegionCode K C :=
  let M := (C + 2) ^ (C + 1)
  have hM : 0 < M := Nat.pow_pos (by omega)
  let a : Fin ((K + 2) ^ C) := ⟨x.val / M, by
    rw [Nat.div_lt_iff_lt_mul hM]; exact x.isLt⟩
  let b : Fin M := ⟨x.val % M, Nat.mod_lt _ hM⟩
  ⟨decodeFinFun (K + 2) (by omega) a, decodeFinFun (C + 2) (by omega) b⟩

theorem decodeRegion_encodeRegion {K C : ℕ} (r : RegionCode K C) :
    decodeRegion K C (encodeRegion r) = r := by
  let M := (C + 2) ^ (C + 1)
  have hM : 0 < M := Nat.pow_pos (by omega)
  let x := encodeRegion r
  have hq_val : x.val / M = (encodeFinFun (K + 2) r.intPart).val := by
    dsimp only [x, encodeRegion, M]
    rw [Nat.mul_comm, Nat.mul_add_div hM,
      Nat.div_eq_of_lt (encodeFinFun (C + 2) r.fracRank).isLt, add_zero]
  have hr_val : x.val % M = (encodeFinFun (C + 2) r.fracRank).val := by
    dsimp only [x, encodeRegion, M]
    rw [Nat.mul_comm, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (encodeFinFun (C + 2) r.fracRank).isLt]
  have hq : (⟨x.val / M, by rw [Nat.div_lt_iff_lt_mul hM]; exact x.isLt⟩ : Fin ((K + 2) ^ C)) =
      encodeFinFun (K + 2) r.intPart := Fin.ext hq_val
  have hr : (⟨x.val % M, Nat.mod_lt _ hM⟩ : Fin M) =
      encodeFinFun (C + 2) r.fracRank := Fin.ext hr_val
  dsimp only [decodeRegion]
  change RegionCode.mk (decodeFinFun (K + 2) (by omega) ⟨x.val / M, _⟩)
    (decodeFinFun (C + 2) (by omega) ⟨x.val % M, _⟩) = r
  rw [hq, hr, decodeFinFun_encodeFinFun, decodeFinFun_encodeFinFun]

theorem encodeRegion_decodeRegion (K C : ℕ) (x : Fin (regionCount K C)) :
    encodeRegion (decodeRegion K C x) = x := by
  apply Fin.ext
  dsimp only [encodeRegion, decodeRegion]
  rw [encodeFinFun_decodeFinFun, encodeFinFun_decodeFinFun]
  dsimp only
  rw [Nat.mul_comm, Nat.div_add_mod]

/-! ### Computable operations on `RegionCode K C` -/

/-- Initial zero region (`μ = 0, t = 0`). -/
@[expose] def regionZero (K C : ℕ) : RegionCode K C :=
  ⟨fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩⟩

/-- Whether the global time coordinate `Fin.last C` has fractional part `0` (integer time). -/
@[expose] def RegionCode.isInt {K C : ℕ} (r : RegionCode K C) : Bool :=
  decide ((r.fracRank (Fin.last C)).val = 0)

/-- Boolean evaluation of an atomic clock constraint on a region code (exact for `b ≤ K`). -/
@[expose] def regionAtomSat (K : ℕ) {C : ℕ} (r : RegionCode K C) (c : Fin C)
    (op : CompOp) (b : ℕ) : Bool :=
  let i := (r.intPart c).val
  let f := (r.fracRank c.castSucc).val
  if K < i then
    match op with
    | .lt | .le | .eq => false
    | .ge | .gt => true
  else
    match op with
    | .lt => decide (i < b)
    | .le => decide (i < b ∨ (i = b ∧ f = 0))
    | .eq => decide (i = b ∧ f = 0)
    | .ge => decide (b ≤ i)
    | .gt => decide (b < i ∨ (b = i ∧ 0 < f))

/-- Boolean evaluation of a clock constraint on a region code. -/
@[expose] def regionConstraintSat (K : ℕ) {C : ℕ} (r : RegionCode K C)
    (cs : ClockConstraint (Fin C)) : Bool :=
  cs.all fun a ↦ regionAtomSat K r a.clock a.op a.bound

/-- Canonical weak-order rank normalization `Fin (C + 1) → Fin (C + 2)` preserving `0` and `<`. -/
@[expose] def normalizeRank {C : ℕ} (f : Fin (C + 1) → ℕ) (i : Fin (C + 1)) : Fin (C + 2) :=
  if f i = 0 then ⟨0, by omega⟩
  else ⟨1 + (Finset.univ.filter fun j : Fin (C + 1) ↦ 0 < f j ∧ f j < f i).card, by
    have hnot : i ∉ Finset.univ.filter (fun j : Fin (C + 1) ↦ 0 < f j ∧ f j < f i) := by simp
    have hsub : Finset.univ.filter (fun j : Fin (C + 1) ↦ 0 < f j ∧ f j < f i) ⊆
        Finset.univ.erase i :=
      fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hj), Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      at hcard
    omega⟩

/-- Reset clocks selected by `R` in a region code. -/
@[expose] def regionReset {K C : ℕ} (r : RegionCode K C) (R : Fin C → Bool) : RegionCode K C :=
  let ip : Fin C → Fin (K + 2) := fun c ↦ if R c then ⟨0, by omega⟩ else r.intPart c
  let raw : Fin (C + 1) → ℕ := fun i ↦
    if h : i.val < C then (if R ⟨i.val, h⟩ then 0 else (r.fracRank i).val)
    else (r.fracRank i).val
  ⟨ip, normalizeRank raw⟩

/-- Whether coordinate `i` is active (not overflowed) and currently sits at an integer value. -/
@[expose] def RegionCode.isActiveZero {K C : ℕ} (r : RegionCode K C) (i : Fin (C + 1)) : Bool :=
  if h : i.val < C then
    decide ((r.intPart ⟨i.val, h⟩).val ≤ K ∧ (r.fracRank i).val = 0)
  else
    decide ((r.fracRank i).val = 0)

/-- Whether at least one active clock or the global time coordinate sits at an integer value. -/
@[expose] def RegionCode.hasActiveZero {K C : ℕ} (r : RegionCode K C) : Bool :=
  (List.finRange (C + 1)).any (r.isActiveZero)

/-- Maximum fractional rank across all coordinates of `r`. -/
@[expose] def RegionCode.maxFracRank {K C : ℕ} (r : RegionCode K C) : ℕ :=
  (List.finRange (C + 1)).foldl (fun m i ↦ max m (r.fracRank i).val) 0

/-- Immediate deterministic time successor of a region code. -/
@[expose] def timeSucc {K C : ℕ} (r : RegionCode K C) : RegionCode K C :=
  if r.hasActiveZero then
    let ip : Fin C → Fin (K + 2) := fun c ↦
      if (r.intPart c).val = K then ⟨K + 1, by omega⟩ else r.intPart c
    let raw : Fin (C + 1) → ℕ := fun i ↦
      if h : i.val < C then
        if K ≤ (r.intPart ⟨i.val, h⟩).val then 0
        else if (r.fracRank i).val = 0 then 1
        else (r.fracRank i).val + 1
      else
        if (r.fracRank i).val = 0 then 1 else (r.fracRank i).val + 1
    ⟨ip, normalizeRank raw⟩
  else
    let M := r.maxFracRank
    let ip : Fin C → Fin (K + 2) := fun c ↦
      if h : (r.intPart c).val < K ∧ (r.fracRank c.castSucc).val = M then
        ⟨(r.intPart c).val + 1, by omega⟩
      else r.intPart c
    let raw : Fin (C + 1) → ℕ := fun i ↦
      if (r.fracRank i).val = M then 0 else (r.fracRank i).val
    ⟨ip, normalizeRank raw⟩

/-- Whether stepping from `r` to `timeSucc r` crosses an integer global-time boundary. -/
@[expose] def tick {K C : ℕ} (r : RegionCode K C) : Bool :=
  (!r.hasActiveZero) && decide ((r.fracRank (Fin.last C)).val = r.maxFracRank)

/-! ### Concrete-to-region abstraction (`regionOf`) and bisimulation -/

/-- Nonnegative fractional part `x - ⌊x⌋ ∈ [0, 1)`. -/
@[expose] noncomputable def nnFract (x : ℝ≥0) : ℝ≥0 :=
  x - (Nat.floor x : ℝ≥0)

theorem nnFract_lt_one (x : ℝ≥0) : nnFract x < 1 := by
  unfold nnFract
  rw [tsub_lt_iff_left (Nat.floor_le zero_le)]
  exact Nat.lt_floor_add_one x

theorem floor_add_nnFract (x : ℝ≥0) : (Nat.floor x : ℝ≥0) + nnFract x = x :=
  add_tsub_cancel_of_le (Nat.floor_le zero_le)

theorem nnFract_eq_zero_iff (x : ℝ≥0) : nnFract x = 0 ↔ x = (Nat.floor x : ℝ≥0) := by
  unfold nnFract
  constructor
  · intro h; exact le_antisymm (tsub_eq_zero_iff_le.mp h) (Nat.floor_le zero_le)
  · intro h; rw [h, Nat.floor_natCast, tsub_self]

@[simp]
theorem nnFract_zero : nnFract 0 = 0 := by simp [nnFract]

theorem floor_and_nnFract_add_of_lt_one {x d : ℝ≥0} (h : nnFract x + d < 1) :
    Nat.floor (x + d) = Nat.floor x ∧ nnFract (x + d) = nnFract x + d := by
  have hxd : x + d = (Nat.floor x : ℝ≥0) + (nnFract x + d) := by
    rw [← add_assoc, floor_add_nnFract]
  have hfl : Nat.floor (x + d) = Nat.floor x := by
    rw [Nat.floor_eq_iff zero_le, hxd]
    exact ⟨le_self_add, add_lt_add_right h _⟩
  refine ⟨hfl, ?_⟩
  change (x + d) - (Nat.floor (x + d) : ℝ≥0) = nnFract x + d
  rw [hfl, hxd, add_tsub_cancel_left]

theorem floor_and_nnFract_add_of_eq_one {x d : ℝ≥0} (h : nnFract x + d = 1) :
    Nat.floor (x + d) = Nat.floor x + 1 ∧ nnFract (x + d) = 0 := by
  have hxd : x + d = ((Nat.floor x + 1 : ℕ) : ℝ≥0) := by
    rw [Nat.cast_succ, ← h, ← add_assoc, floor_add_nnFract]
  have hfl : Nat.floor (x + d) = Nat.floor x + 1 := by rw [hxd, Nat.floor_natCast]
  exact ⟨hfl, (nnFract_eq_zero_iff _).mpr (by rw [hfl, hxd])⟩

/-- Active fractional value of coordinate `i : Fin (C + 1)` (`0` for overflowed clocks). -/
@[expose] noncomputable def fracVal (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (i : Fin (C + 1)) : ℝ≥0 :=
  if h : i.val < C then
    if μ ⟨i.val, h⟩ ≤ (K : ℝ≥0) then nnFract (μ ⟨i.val, h⟩) else 0
  else nnFract t

/-- Canonical region code of `(μ, t)` with threshold cap `K`. -/
@[expose] noncomputable def regionOf (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) :
    RegionCode K C where
  intPart c :=
    if h : μ c ≤ (K : ℝ≥0) then
      ⟨Nat.floor (μ c), by
        have hfl : Nat.floor (μ c) ≤ K := Nat.floor_le_of_le (by exact_mod_cast h)
        omega⟩
    else ⟨K + 1, by omega⟩
  fracRank i :=
    if fracVal K μ t i = 0 then ⟨0, by omega⟩
    else ⟨1 + (Finset.univ.filter fun j : Fin (C + 1) ↦
        0 < fracVal K μ t j ∧ fracVal K μ t j < fracVal K μ t i).card, by
      have hnot : i ∉ Finset.univ.filter (fun j : Fin (C + 1) ↦
          0 < fracVal K μ t j ∧ fracVal K μ t j < fracVal K μ t i) := by simp
      have hsub : Finset.univ.filter (fun j : Fin (C + 1) ↦
          0 < fracVal K μ t j ∧ fracVal K μ t j < fracVal K μ t i) ⊆ Finset.univ.erase i :=
        fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hj), Finset.mem_univ _⟩
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        at hcard
      omega⟩

theorem regionOf_zero (K C : ℕ) : regionOf K (zeroVal : Fin C → ℝ≥0) 0 = regionZero K C := by
  ext c
  · simp [regionOf, regionZero, zeroVal]
  · have hf : ∀ i : Fin (C + 1), fracVal K (zeroVal : Fin C → ℝ≥0) 0 i = 0 := by
      intro i; unfold fracVal; split_ifs <;> simp [zeroVal]
    simp [regionOf, regionZero, hf]

theorem regionOf_fracRank_eq_zero_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (i : Fin (C + 1)) :
    ((regionOf K μ t).fracRank i).val = 0 ↔ fracVal K μ t i = 0 := by
  dsimp only [regionOf]
  split_ifs with h <;> simp [h]

theorem regionOf_fracRank_lt_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (i j : Fin (C + 1)) :
    ((regionOf K μ t).fracRank i).val < ((regionOf K μ t).fracRank j).val ↔
      fracVal K μ t i < fracVal K μ t j := by
  dsimp only [regionOf]
  split_ifs with hi hj hj
  · simp [hi, hj]
  · have hpos : 0 < fracVal K μ t j := pos_iff_ne_zero.mpr hj
    simp [hi, hpos]
  · have hpos : 0 < fracVal K μ t i := pos_iff_ne_zero.mpr hi
    simp [hj, not_lt_of_ge hpos.le]
  · have hi_pos : 0 < fracVal K μ t i := pos_iff_ne_zero.mpr hi
    have hj_pos : 0 < fracVal K μ t j := pos_iff_ne_zero.mpr hj
    dsimp only
    constructor
    · intro hlt
      by_contra hle
      push Not at hle
      have hsub : Finset.univ.filter (fun k ↦ 0 < fracVal K μ t k ∧
          fracVal K μ t k < fracVal K μ t j) ⊆
          Finset.univ.filter (fun k ↦ 0 < fracVal K μ t k ∧
          fracVal K μ t k < fracVal K μ t i) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk.1, lt_of_lt_of_le hk.2 hle⟩
      have hcard := Finset.card_le_card hsub
      omega
    · intro hlt
      have hssub : Finset.univ.filter (fun k ↦ 0 < fracVal K μ t k ∧
          fracVal K μ t k < fracVal K μ t i) ⊂
          Finset.univ.filter (fun k ↦ 0 < fracVal K μ t k ∧
          fracVal K μ t k < fracVal K μ t j) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, by simp [hi_pos, hlt], by simp⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨hk.1, hk.2.trans hlt⟩
      have hcard := Finset.card_lt_card hssub
      omega

theorem regionOf_fracRank_eq_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (i j : Fin (C + 1)) :
    ((regionOf K μ t).fracRank i).val = ((regionOf K μ t).fracRank j).val ↔
      fracVal K μ t i = fracVal K μ t j := by
  constructor
  · intro heq
    rcases lt_trichotomy (fracVal K μ t i) (fracVal K μ t j) with h1 | h2 | h3
    · have := (regionOf_fracRank_lt_iff K μ t i j).mpr h1; omega
    · exact h2
    · have := (regionOf_fracRank_lt_iff K μ t j i).mpr h3; omega
  · intro heq
    have h1 := (regionOf_fracRank_lt_iff K μ t i j).not.mpr (by rw [heq]; exact lt_irrefl _)
    have h2 := (regionOf_fracRank_lt_iff K μ t j i).not.mpr (by rw [heq]; exact lt_irrefl _)
    omega

theorem regionOf_isInt_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) :
    (regionOf K μ t).isInt = true ↔ nnFract t = 0 := by
  simp only [RegionCode.isInt, decide_eq_true_eq, regionOf_fracRank_eq_zero_iff, fracVal,
    Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private lemma normalizeRank_eq_regionOf_fracRank {C : ℕ} (g : Fin (C + 1) → ℕ)
    (h : Fin (C + 1) → ℝ≥0) (h0 : ∀ i, g i = 0 ↔ h i = 0)
    (hlt : ∀ i j, g i < g j ↔ h i < h j) (i : Fin (C + 1)) :
    (normalizeRank g i).val =
      (if h i = 0 then 0 else
        1 + (Finset.univ.filter fun j : Fin (C + 1) ↦ 0 < h j ∧ h j < h i).card) := by
  unfold normalizeRank
  by_cases hgi : g i = 0
  · simp [hgi, (h0 i).mp hgi]
  · have hhi : h i ≠ 0 := fun hc ↦ hgi ((h0 i).mpr hc)
    simp only [hgi, hhi, ↓reduceIte]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj0 : 0 < g j ↔ 0 < h j := by
      rw [Nat.pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not]; exact h0 j
    rw [hj0, hlt j i]

theorem regionAtomSat_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (c : Fin C) (op : CompOp) {b : ℕ} (hb : b ≤ K) :
    regionAtomSat K (regionOf K μ t) c op b = true ↔ op.eval (μ c) b := by
  unfold regionAtomSat
  by_cases hle : μ c ≤ (K : ℝ≥0)
  · have hip : ((regionOf K μ t).intPart c).val = Nat.floor (μ c) := by
      simp [regionOf, hle]
    have hfl_le : Nat.floor (μ c) ≤ K := Nat.floor_le_of_le (by exact_mod_cast hle)
    have hnotgt : ¬ K < Nat.floor (μ c) := by omega
    have hf0 : ((regionOf K μ t).fracRank c.castSucc).val = 0 ↔ nnFract (μ c) = 0 := by
      rw [regionOf_fracRank_eq_zero_iff]
      simp [fracVal, c.isLt, hle]
    have hfpos : 0 < ((regionOf K μ t).fracRank c.castSucc).val ↔ 0 < nnFract (μ c) := by
      rw [Nat.pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not]; exact hf0
    simp only [hip, hnotgt, ↓reduceIte]
    cases op with
    | lt =>
      simp only [CompOp.eval_def, decide_eq_true_eq]
      exact Nat.floor_lt zero_le
    | le =>
      simp only [CompOp.eval_def, decide_eq_true_eq, hf0, nnFract_eq_zero_iff]
      constructor
      · rintro (h | ⟨rfl, heq⟩)
        · exact ((Nat.floor_lt zero_le).mp h).le
        · exact heq.le
      · intro h
        have hfl : Nat.floor (μ c) ≤ b := Nat.floor_le_of_le (by exact_mod_cast h)
        rcases eq_or_lt_of_le hfl with hfeq | hflt
        · exact Or.inr ⟨hfeq, le_antisymm (hfeq ▸ h) (Nat.floor_le zero_le)⟩
        · exact Or.inl hflt
    | eq =>
      simp only [CompOp.eval_def, decide_eq_true_eq, hf0, nnFract_eq_zero_iff]
      constructor
      · rintro ⟨rfl, heq⟩; exact heq
      · intro heq; rw [heq]; exact ⟨Nat.floor_natCast b, by simp⟩
    | ge =>
      simp only [CompOp.eval_def, decide_eq_true_eq]
      exact Nat.le_floor_iff (zero_le : (0 : ℝ≥0) ≤ μ c)
    | gt =>
      simp only [CompOp.eval_def, decide_eq_true_eq, hfpos]
      constructor
      · rintro (h | ⟨rfl, hpos⟩)
        · have h1 : ((b + 1 : ℕ) : ℝ≥0) ≤ (Nat.floor (μ c) : ℝ≥0) := by
            exact_mod_cast Nat.succ_le_of_lt h
          have h2 : (b : ℝ≥0) < ((b + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self b
          exact lt_of_lt_of_le h2 (h1.trans (Nat.floor_le zero_le))
        · calc (Nat.floor (μ c) : ℝ≥0)
              < (Nat.floor (μ c) : ℝ≥0) + nnFract (μ c) := lt_add_of_pos_right _ hpos
            _ = μ c := floor_add_nnFract (μ c)
      · intro h
        have hfl : b ≤ Nat.floor (μ c) := Nat.le_floor (by exact_mod_cast h.le)
        rcases eq_or_lt_of_le hfl with hfeq | hflt
        · refine Or.inr ⟨hfeq, ?_⟩
          rw [pos_iff_ne_zero]
          intro h0
          have heq := (nnFract_eq_zero_iff _).mp h0
          rw [heq, ← hfeq] at h
          exact lt_irrefl _ h
        · exact Or.inl hflt
  · push Not at hle
    have hip : ((regionOf K μ t).intPart c).val = K + 1 := by
      simp [regionOf, not_le.mpr hle]
    have hgt : K < K + 1 := Nat.lt_succ_self K
    have hbK : (b : ℝ≥0) ≤ (K : ℝ≥0) := by exact_mod_cast hb
    have hbm : (b : ℝ≥0) < μ c := lt_of_le_of_lt hbK hle
    simp only [hip, hgt, ↓reduceIte]
    cases op <;> simp [CompOp.eval_def, hbm, hbm.le, not_lt_of_ge hbm.le, not_le_of_gt hbm, hbm.ne']

theorem regionConstraintSat_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (cs : ClockConstraint (Fin C)) (hb : ∀ a ∈ cs, a.bound ≤ K) :
    regionConstraintSat K (regionOf K μ t) cs = true ↔ satisfies μ cs := by
  simp only [regionConstraintSat, List.all_eq_true, satisfies_def]
  constructor
  · intro h a ha; exact (regionAtomSat_iff K μ t a.clock a.op (hb a ha)).mp (h a ha)
  · intro h a ha; exact (regionAtomSat_iff K μ t a.clock a.op (hb a ha)).mpr (h a ha)

theorem regionOf_reset (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) (R : Fin C → Bool) :
    regionOf K (fun c ↦ if R c then 0 else μ c) t = regionReset (regionOf K μ t) R := by
  let μ' : Fin C → ℝ≥0 := fun c ↦ if R c then 0 else μ c
  let raw : Fin (C + 1) → ℕ := fun i ↦
    if h : i.val < C then (if R ⟨i.val, h⟩ then 0 else ((regionOf K μ t).fracRank i).val)
    else ((regionOf K μ t).fracRank i).val
  have hraw_eq : ∀ k : Fin (C + 1),
      (raw k = 0 ∧ fracVal K μ' t k = 0) ∨
      (raw k = ((regionOf K μ t).fracRank k).val ∧ fracVal K μ' t k = fracVal K μ t k) := by
    intro k
    by_cases hk : k.val < C
    · by_cases hR : R ⟨k.val, hk⟩ = true
      · left; simp [raw, fracVal, μ', hk, hR]
      · right; simp [raw, fracVal, μ', hk, hR]
    · right; simp [raw, fracVal, hk]
  have h0 : ∀ i : Fin (C + 1), raw i = 0 ↔ fracVal K μ' t i = 0 := by
    intro i
    rcases hraw_eq i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · rw [h1, h2]; exact regionOf_fracRank_eq_zero_iff K μ t i
  have hlt : ∀ i j : Fin (C + 1), raw i < raw j ↔ fracVal K μ' t i < fracVal K μ' t j := by
    intro i j
    rcases hraw_eq i with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
    rcases hraw_eq j with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · simp [hi1, hi2, hj1, hj2]
    · rw [hi1, hi2, Nat.pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not]; exact h0 j
    · rw [hj1, hj2]; simp
    · rw [hi1, hi2, hj1, hj2]; exact regionOf_fracRank_lt_iff K μ t i j
  ext c
  · dsimp only [regionOf, regionReset, μ']
    by_cases hR : R c = true
    · simp [hR]
    · simp [hR]
  · change ((regionOf K μ' t).fracRank c).val = (normalizeRank raw c).val
    rw [normalizeRank_eq_regionOf_fracRank raw (fracVal K μ' t) h0 hlt c]
    dsimp only [regionOf]
    split_ifs <;> rfl

theorem regionOf_isActiveZero_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (i : Fin (C + 1)) :
    (regionOf K μ t).isActiveZero i = true ↔
      (∀ h : i.val < C, μ ⟨i.val, h⟩ ≤ (K : ℝ≥0)) ∧ fracVal K μ t i = 0 := by
  unfold RegionCode.isActiveZero
  split_ifs with hi
  · simp only [decide_eq_true_eq, regionOf_fracRank_eq_zero_iff]
    constructor
    · rintro ⟨hip, hf⟩
      refine ⟨fun _ ↦ ?_, hf⟩
      by_contra hgt; push Not at hgt
      have : ((regionOf K μ t).intPart ⟨i.val, hi⟩).val = K + 1 := by
        simp [regionOf, not_le.mpr hgt]
      omega
    · rintro ⟨hle, hf⟩
      have h1 := hle hi
      have hip : ((regionOf K μ t).intPart ⟨i.val, hi⟩).val = Nat.floor (μ ⟨i.val, hi⟩) := by
        simp [regionOf, h1]
      have hfl : Nat.floor (μ ⟨i.val, hi⟩) ≤ K := Nat.floor_le_of_le (by exact_mod_cast h1)
      exact ⟨by omega, hf⟩
  · simp only [decide_eq_true_eq, regionOf_fracRank_eq_zero_iff]
    exact ⟨fun h ↦ ⟨fun hlt ↦ (hi hlt).elim, h⟩, fun h ↦ h.2⟩

theorem regionOf_hasActiveZero_iff (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) :
    (regionOf K μ t).hasActiveZero = true ↔
      ∃ i : Fin (C + 1), (∀ h : i.val < C, μ ⟨i.val, h⟩ ≤ (K : ℝ≥0)) ∧ fracVal K μ t i = 0 := by
  simp only [RegionCode.hasActiveZero, List.any_eq_true, List.mem_finRange, true_and,
    regionOf_isActiveZero_iff]

private lemma maxFracRank_ge {K C : ℕ} (r : RegionCode K C) (i : Fin (C + 1)) :
    (r.fracRank i).val ≤ r.maxFracRank :=
  foldl_max_mem (fun j ↦ (r.fracRank j).val) (List.finRange (C + 1)) 0 (List.mem_finRange i)

private lemma exists_maxFracRank {K C : ℕ} (r : RegionCode K C) :
    ∃ i : Fin (C + 1), (r.fracRank i).val = r.maxFracRank := by
  have hle : ∀ (l : List (Fin (C + 1))) (init : ℕ),
      l.foldl (fun m j ↦ max m (r.fracRank j).val) init = init ∨
      ∃ i ∈ l, (r.fracRank i).val = l.foldl (fun m j ↦ max m (r.fracRank j).val) init := by
    intro l
    induction l with
    | nil => intro init; exact Or.inl rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      rcases ih (max init (r.fracRank x).val) with heq | ⟨y, hy, hyeq⟩
      · rcases max_choice init (r.fracRank x).val with hm | hm
        · left; rw [heq, hm]
        · right; exact ⟨x, List.mem_cons_self .., by rw [heq, hm]⟩
      · right; exact ⟨y, List.mem_cons_of_mem _ hy, hyeq⟩
  rcases hle (List.finRange (C + 1)) 0 with h0 | ⟨i, _, hi⟩
  · refine ⟨Fin.last C, ?_⟩
    have hge := maxFracRank_ge r (Fin.last C)
    change r.maxFracRank = 0 at h0
    omega
  · exact ⟨i, hi⟩

/-- Maximum fractional value `max_i fracVal K μ t i` in `[0, 1)`. -/
@[expose] noncomputable def maxFracVal (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  Finset.univ.sup (fun i : Fin (C + 1) ↦ fracVal K μ t i)

lemma maxFracVal_lt_one (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) :
    maxFracVal K μ t < 1 := by
  have hne : (Finset.univ : Finset (Fin (C + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fracVal K μ t)
  rw [maxFracVal, hi]
  unfold fracVal
  split_ifs
  · exact nnFract_lt_one _
  · norm_num
  · exact nnFract_lt_one _

lemma fracVal_le_maxFracVal (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (i : Fin (C + 1)) : fracVal K μ t i ≤ maxFracVal K μ t :=
  Finset.le_sup (f := fracVal K μ t) (Finset.mem_univ i)

lemma nnFract_le_maxFracVal (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) :
    nnFract t ≤ maxFracVal K μ t := by
  simpa [fracVal] using fracVal_le_maxFracVal K μ t (Fin.last C)

lemma fracVal_eq_max_iff_rank_eq_max (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (i : Fin (C + 1)) :
    fracVal K μ t i = maxFracVal K μ t ↔
      ((regionOf K μ t).fracRank i).val = (regionOf K μ t).maxFracRank := by
  obtain ⟨j, hj⟩ := exists_maxFracRank (regionOf K μ t)
  have hmax_le : maxFracVal K μ t ≤ fracVal K μ t j := by
    apply Finset.sup_le
    intro k _
    have hle : ((regionOf K μ t).fracRank k).val ≤ ((regionOf K μ t).fracRank j).val :=
      hj ▸ maxFracRank_ge _ k
    by_contra hgt; push Not at hgt
    have := (regionOf_fracRank_lt_iff K μ t j k).mpr hgt; omega
  have hj_max : fracVal K μ t j = maxFracVal K μ t :=
    le_antisymm (fracVal_le_maxFracVal K μ t j) hmax_le
  rw [← hj, ← hj_max]
  exact (regionOf_fracRank_eq_iff K μ t i j).symm

/-- Small delay `0 < d < 1 - maxFracVal` when `hasActiveZero = true` moves directly to
`timeSucc`. -/
lemma regionOf_shift_of_hasActiveZero (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (hz : (regionOf K μ t).hasActiveZero = true) {d : ℝ≥0} (hd0 : 0 < d)
    (hd1 : maxFracVal K μ t + d < 1) :
    regionOf K (shiftVal μ d) (t + d) = timeSucc (regionOf K μ t) ∧
    Nat.floor (t + d) = Nat.floor t := by
  have ht_lt : nnFract t + d < 1 :=
    lt_of_le_of_lt (add_le_add_left (nnFract_le_maxFracVal K μ t) d) hd1
  obtain ⟨ht_fl, ht_fr⟩ := floor_and_nnFract_add_of_lt_one ht_lt
  refine ⟨?_, ht_fl⟩
  let r := regionOf K μ t
  let raw : Fin (C + 1) → ℕ := fun i ↦
    if h : i.val < C then
      if K ≤ (r.intPart ⟨i.val, h⟩).val then 0
      else if (r.fracRank i).val = 0 then 1
      else (r.fracRank i).val + 1
    else
      if (r.fracRank i).val = 0 then 1 else (r.fracRank i).val + 1
  have hc_case : ∀ c : Fin C,
      (μ c < (K : ℝ≥0) →
        shiftVal μ d c ≤ (K : ℝ≥0) ∧ Nat.floor (shiftVal μ d c) = Nat.floor (μ c) ∧
        nnFract (shiftVal μ d c) = nnFract (μ c) + d ∧ (r.intPart c).val < K) ∧
      ((K : ℝ≥0) ≤ μ c →
        (K : ℝ≥0) < shiftVal μ d c ∧ K ≤ (r.intPart c).val) := by
    intro c
    constructor
    · intro hlt
      have hle : μ c ≤ (K : ℝ≥0) := hlt.le
      have hfc_lt : nnFract (μ c) + d < 1 := by
        have hle_m : fracVal K μ t c.castSucc ≤ maxFracVal K μ t :=
          fracVal_le_maxFracVal K μ t c.castSucc
        have hfv : fracVal K μ t c.castSucc = nnFract (μ c) := by
          simp [fracVal, c.isLt, hle]
        rw [hfv] at hle_m
        exact lt_of_le_of_lt (add_le_add_left hle_m d) hd1
      obtain ⟨hfl, hfr⟩ := floor_and_nnFract_add_of_lt_one hfc_lt
      have hfl_lt : Nat.floor (μ c) < K := (Nat.floor_lt zero_le).mpr hlt
      have hsd_lt : shiftVal μ d c < (K : ℝ≥0) := by
        have h1 : shiftVal μ d c = (Nat.floor (μ c) : ℝ≥0) + (nnFract (μ c) + d) := by
          dsimp only [shiftVal_def]; rw [← add_assoc, floor_add_nnFract]
        rw [h1]
        have h2 : ((Nat.floor (μ c) + 1 : ℕ) : ℝ≥0) ≤ (K : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hfl_lt
        exact (add_lt_add_right hfc_lt (Nat.floor (μ c) : ℝ≥0)).trans_le (by
          simpa [Nat.cast_succ] using h2)
      have hip : (r.intPart c).val = Nat.floor (μ c) := by simp [r, regionOf, hle]
      exact ⟨hsd_lt.le, hfl, hfr, hip ▸ hfl_lt⟩
    · intro hge
      have hgt : (K : ℝ≥0) < shiftVal μ d c :=
        lt_of_le_of_lt hge (lt_add_of_pos_right _ hd0)
      refine ⟨hgt, ?_⟩
      by_cases hle : μ c ≤ (K : ℝ≥0)
      · have heq : μ c = (K : ℝ≥0) := le_antisymm hle hge
        simp [r, regionOf, heq]
      · simp [r, regionOf, hle]
  have hfv' : ∀ i : Fin (C + 1),
      (raw i = 0 ∧ fracVal K (shiftVal μ d) (t + d) i = 0) ∨
      (raw i = 1 ∧ fracVal K (shiftVal μ d) (t + d) i = d) ∨
      (∃ v > 0, raw i = v + 1 ∧ ((r.fracRank i).val = v) ∧
        fracVal K (shiftVal μ d) (t + d) i = fracVal K μ t i + d ∧ 0 < fracVal K μ t i) := by
    intro i
    by_cases hi : i.val < C
    · let c : Fin C := ⟨i.val, hi⟩
      rcases lt_or_ge (μ c) (K : ℝ≥0) with hlt | hge
      · obtain ⟨hsd, _, hfr, hip_lt⟩ := (hc_case c).1 hlt
        have hnotK : ¬ K ≤ (r.intPart c).val := by omega
        have hfv_old : fracVal K μ t i = nnFract (μ c) := by
          simp [fracVal, hi, c, hlt.le]
        have hfv_new : fracVal K (shiftVal μ d) (t + d) i = nnFract (μ c) + d := by
          simp [fracVal, hi, c, hsd, hfr]
        by_cases hfr0 : nnFract (μ c) = 0
        · right; left
          have hr0 : (r.fracRank i).val = 0 :=
            (regionOf_fracRank_eq_zero_iff K μ t i).mpr (by rw [hfv_old, hfr0])
          refine ⟨?_, by rw [hfv_new, hfr0, zero_add]⟩
          simp [raw, hi, c, hnotK, hr0]
        · right; right
          have hrpos : 0 < (r.fracRank i).val := by
            rw [Nat.pos_iff_ne_zero]
            intro h0
            exact hfr0 (hfv_old ▸ (regionOf_fracRank_eq_zero_iff K μ t i).mp h0)
          refine ⟨(r.fracRank i).val, hrpos, ?_, rfl, by rw [hfv_new, hfv_old],
            by rw [hfv_old]; exact pos_iff_ne_zero.mpr hfr0⟩
          simp only [raw, hi, c, hnotK, hrpos.ne', ↓reduceDIte, ↓reduceIte]
      · obtain ⟨hgt, hip_ge⟩ := (hc_case c).2 hge
        left; exact ⟨by simp [raw, hi, c, hip_ge], by simp [fracVal, hi, c, not_le.mpr hgt]⟩
    · have hfv_old : fracVal K μ t i = nnFract t := by simp [fracVal, hi]
      have hfv_new : fracVal K (shiftVal μ d) (t + d) i = nnFract t + d := by
        simp [fracVal, hi, ht_fr]
      by_cases hfr0 : nnFract t = 0
      · right; left
        have hr0 : (r.fracRank i).val = 0 :=
          (regionOf_fracRank_eq_zero_iff K μ t i).mpr (by rw [hfv_old, hfr0])
        exact ⟨by simp [raw, hi, hr0], by rw [hfv_new, hfr0, zero_add]⟩
      · right; right
        have hrpos : 0 < (r.fracRank i).val := Nat.pos_iff_ne_zero.mpr fun h0 ↦
          hfr0 (hfv_old ▸ (regionOf_fracRank_eq_zero_iff K μ t i).mp h0)
        refine ⟨(r.fracRank i).val, hrpos,
          by simp only [raw, hi, hrpos.ne', ↓reduceDIte, ↓reduceIte],
          rfl, by rw [hfv_new, hfv_old], by rw [hfv_old]; exact pos_iff_ne_zero.mpr hfr0⟩
  have h0 : ∀ i, raw i = 0 ↔ fracVal K (shiftVal μ d) (t + d) i = 0 := by
    intro i
    rcases hfv' i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨v, hv, h1, _, h2, hpos⟩
    · simp [h1, h2]
    · simp [h1, h2, hd0.ne']
    · have : fracVal K μ t i + d ≠ 0 := (add_pos_of_pos_of_nonneg hpos zero_le).ne'
      simp [h1, h2, this]
  have hlt : ∀ i j, raw i < raw j ↔
      fracVal K (shiftVal μ d) (t + d) i < fracVal K (shiftVal μ d) (t + d) j := by
    intro i j
    rcases hfv' i with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ | ⟨vi, hvi, hi1, hir, hi2, hipos⟩ <;>
    rcases hfv' j with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨vj, hvj, hj1, hjr, hj2, hjpos⟩
    · simp [hi1, hi2, hj1, hj2]
    · simp [hi1, hi2, hj1, hj2, hd0]
    · simp [hi1, hi2, hj1, hj2, add_pos_of_pos_of_nonneg hjpos zero_le]
    · simp [hi1, hi2, hj1, hj2]
    · simp [hi1, hi2, hj1, hj2]
    · rw [hi1, hi2, hj1, hj2]; simp [hvj, lt_add_of_pos_left d hjpos]
    · simp [hi1, hi2, hj1, hj2]
    · rw [hi1, hi2, hj1, hj2]
      have hnot : ¬ (fracVal K μ t i + d < d) := not_lt_of_ge le_add_self
      simp [hnot]
    · rw [hi1, hi2, hj1, hj2, add_lt_add_iff_right d, ← regionOf_fracRank_lt_iff K μ t i j,
        hir, hjr]
      omega
  ext c
  · dsimp only [timeSucc, r]
    simp only [hz, ↓reduceIte]
    rcases lt_or_ge (μ c) (K : ℝ≥0) with hclt | hcge
    · obtain ⟨hsd, hfl, _, _⟩ := (hc_case c).1 hclt
      have hne : Nat.floor (μ c) ≠ K := ((Nat.floor_lt zero_le).mpr hclt).ne
      simp [regionOf, hsd, hclt.le, hne, hfl]
    · obtain ⟨hgt, _⟩ := (hc_case c).2 hcge
      by_cases hle : μ c ≤ (K : ℝ≥0)
      · have heq : μ c = (K : ℝ≥0) := le_antisymm hle hcge
        simp [regionOf, not_le.mpr hgt, heq]
      · simp [regionOf, not_le.mpr hgt, hle]
  · dsimp only [timeSucc, r]
    simp only [hz, ↓reduceIte]
    change ((regionOf K (shiftVal μ d) (t + d)).fracRank c).val = (normalizeRank raw c).val
    rw [normalizeRank_eq_regionOf_fracRank raw (fracVal K (shiftVal μ d) (t + d)) h0 hlt c]
    dsimp only [regionOf]
    split_ifs <;> rfl

/-- When `hasActiveZero = false`, any delay `0 ≤ d < 1 - maxFracVal` preserves the exact region
and `⌊t⌋`. -/
lemma regionOf_shift_same_of_noZero (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (hnz : (regionOf K μ t).hasActiveZero = false) {d : ℝ≥0}
    (hd1 : maxFracVal K μ t + d < 1) :
    regionOf K (shiftVal μ d) (t + d) = regionOf K μ t ∧
    Nat.floor (t + d) = Nat.floor t := by
  have hno0 : ∀ i : Fin (C + 1),
      (∀ h : i.val < C, μ ⟨i.val, h⟩ ≤ (K : ℝ≥0)) → 0 < fracVal K μ t i := by
    intro i hi
    rw [pos_iff_ne_zero]
    intro hf0
    have := (regionOf_hasActiveZero_iff K μ t).mpr ⟨i, hi, hf0⟩
    rw [hnz] at this; cases this
  have ht_pos : 0 < nnFract t := by
    have := hno0 (Fin.last C) (fun h ↦ by simp at h)
    simpa [fracVal] using this
  have ht_lt : nnFract t + d < 1 :=
    lt_of_le_of_lt (add_le_add_left (nnFract_le_maxFracVal K μ t) d) hd1
  obtain ⟨ht_fl, ht_fr⟩ := floor_and_nnFract_add_of_lt_one ht_lt
  refine ⟨?_, ht_fl⟩
  have hcl : ∀ c : Fin C,
      (μ c ≤ (K : ℝ≥0) →
        shiftVal μ d c ≤ (K : ℝ≥0) ∧ Nat.floor (shiftVal μ d c) = Nat.floor (μ c) ∧
        nnFract (shiftVal μ d c) = nnFract (μ c) + d ∧ 0 < nnFract (μ c)) ∧
      ((K : ℝ≥0) < μ c → (K : ℝ≥0) < shiftVal μ d c) := by
    intro c
    constructor
    · intro hle
      have hpos : 0 < nnFract (μ c) := by
        have := hno0 c.castSucc (fun _ ↦ hle)
        simpa [fracVal, c.isLt, hle] using this
      have hltK : μ c < (K : ℝ≥0) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso; rw [heq] at hpos; simp [nnFract] at hpos
        · exact hlt
      have hfc_lt : nnFract (μ c) + d < 1 := by
        have hle_m : fracVal K μ t c.castSucc ≤ maxFracVal K μ t :=
          fracVal_le_maxFracVal K μ t c.castSucc
        have hfv : fracVal K μ t c.castSucc = nnFract (μ c) := by simp [fracVal, c.isLt, hle]
        rw [hfv] at hle_m
        exact lt_of_le_of_lt (add_le_add_left hle_m d) hd1
      obtain ⟨hfl, hfr⟩ := floor_and_nnFract_add_of_lt_one hfc_lt
      have hfl_lt : Nat.floor (μ c) < K := (Nat.floor_lt zero_le).mpr hltK
      have hsd_lt : shiftVal μ d c < (K : ℝ≥0) := by
        have h1 : shiftVal μ d c = (Nat.floor (μ c) : ℝ≥0) + (nnFract (μ c) + d) := by
          dsimp only [shiftVal_def]; rw [← add_assoc, floor_add_nnFract]
        rw [h1]
        have h2 : ((Nat.floor (μ c) + 1 : ℕ) : ℝ≥0) ≤ (K : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hfl_lt
        exact (add_lt_add_right hfc_lt (Nat.floor (μ c) : ℝ≥0)).trans_le (by
          simpa [Nat.cast_succ] using h2)
      exact ⟨hsd_lt.le, hfl, hfr, hpos⟩
    · intro hgt; exact lt_of_lt_of_le hgt le_self_add
  have hfv : ∀ i : Fin (C + 1),
      (fracVal K μ t i = 0 ∧ fracVal K (shiftVal μ d) (t + d) i = 0) ∨
      (0 < fracVal K μ t i ∧ fracVal K (shiftVal μ d) (t + d) i = fracVal K μ t i + d) := by
    intro i
    by_cases hi : i.val < C
    · let c : Fin C := ⟨i.val, hi⟩
      by_cases hle : μ c ≤ (K : ℝ≥0)
      · obtain ⟨hsd, _, hfr, hpos⟩ := (hcl c).1 hle
        right; simp [fracVal, hi, c, hle, hsd, hfr, hpos]
      · push Not at hle
        have hgt := (hcl c).2 hle
        left; simp [fracVal, hi, c, not_le.mpr hle, not_le.mpr hgt]
    · right; simp [fracVal, hi, ht_fr, ht_pos]
  ext c
  · dsimp only [regionOf]
    by_cases hle : μ c ≤ (K : ℝ≥0)
    · obtain ⟨hsd, hfl, _, _⟩ := (hcl c).1 hle
      simp [hle, hsd, hfl]
    · push Not at hle
      simp [not_le.mpr hle, not_le.mpr ((hcl c).2 hle)]
  · have h0 : ∀ i, fracVal K (shiftVal μ d) (t + d) i = 0 ↔ fracVal K μ t i = 0 := by
      intro i
      rcases hfv i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1.ne', h2]
    have hlt : ∀ i j, fracVal K (shiftVal μ d) (t + d) i < fracVal K (shiftVal μ d) (t + d) j ↔
        fracVal K μ t i < fracVal K μ t j := by
      intro i j
      rcases hfv i with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hfv j with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · simp [hi1, hi2, hj1, hj2]
      · simp [hi1, hi2, hj1, hj2]
      · simp [hi2, hj1, hj2]
      · simp [hi2, hj2]
    dsimp only [regionOf]
    by_cases hfi : fracVal K μ t c = 0
    · simp [hfi, (h0 c).mpr hfi]
    · have hfi' : fracVal K (shiftVal μ d) (t + d) c ≠ 0 := fun hc ↦ hfi ((h0 c).mp hc)
      simp only [hfi, hfi', ↓reduceIte]
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj0 : 0 < fracVal K (shiftVal μ d) (t + d) j ↔ 0 < fracVal K μ t j := by
        rw [pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not]; exact h0 j
      rw [hj0, hlt j c]

/-- When `hasActiveZero = false`, the exact delay `d = 1 - maxFracVal > 0` moves to `timeSucc`
with `⌊t + d⌋ = ⌊t⌋ + (if tick then 1 else 0)`. -/
lemma regionOf_shift_hit_of_noZero (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (hnz : (regionOf K μ t).hasActiveZero = false) :
    let d := 1 - maxFracVal K μ t
    regionOf K (shiftVal μ d) (t + d) = timeSucc (regionOf K μ t) ∧
    Nat.floor (t + d) = Nat.floor t + (if tick (regionOf K μ t) then 1 else 0) := by
  intro d
  have hmax_lt : maxFracVal K μ t < 1 := maxFracVal_lt_one K μ t
  have hmax_add : maxFracVal K μ t + d = 1 := add_tsub_cancel_of_le hmax_lt.le
  have hno0 : ∀ i : Fin (C + 1),
      (∀ h : i.val < C, μ ⟨i.val, h⟩ ≤ (K : ℝ≥0)) → 0 < fracVal K μ t i := by
    intro i hi
    rw [pos_iff_ne_zero]
    intro hf0
    have := (regionOf_hasActiveZero_iff K μ t).mpr ⟨i, hi, hf0⟩
    rw [hnz] at this; cases this
  have hcl : ∀ c : Fin C,
      (μ c ≤ (K : ℝ≥0) →
        shiftVal μ d c ≤ (K : ℝ≥0) ∧ 0 < nnFract (μ c) ∧ Nat.floor (μ c) < K ∧
        (nnFract (μ c) = maxFracVal K μ t →
          Nat.floor (shiftVal μ d c) = Nat.floor (μ c) + 1 ∧ nnFract (shiftVal μ d c) = 0) ∧
        (nnFract (μ c) < maxFracVal K μ t →
          Nat.floor (shiftVal μ d c) = Nat.floor (μ c) ∧
          nnFract (shiftVal μ d c) = nnFract (μ c) + d)) ∧
      ((K : ℝ≥0) < μ c → (K : ℝ≥0) < shiftVal μ d c) := by
    intro c
    constructor
    · intro hle
      have hpos : 0 < nnFract (μ c) := by
        have := hno0 c.castSucc (fun _ ↦ hle)
        simpa [fracVal, c.isLt, hle] using this
      have hltK : μ c < (K : ℝ≥0) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso; rw [heq] at hpos; simp [nnFract] at hpos
        · exact hlt
      have hfl_lt : Nat.floor (μ c) < K := (Nat.floor_lt zero_le).mpr hltK
      have hle_m : nnFract (μ c) ≤ maxFracVal K μ t := by
        have := fracVal_le_maxFracVal K μ t c.castSucc
        simpa [fracVal, c.isLt, hle] using this
      have hsd_le : shiftVal μ d c ≤ (K : ℝ≥0) := by
        have h1 : shiftVal μ d c = (Nat.floor (μ c) : ℝ≥0) + (nnFract (μ c) + d) := by
          dsimp only [shiftVal_def]; rw [← add_assoc, floor_add_nnFract]
        rw [h1]
        have h2 : nnFract (μ c) + d ≤ 1 := hmax_add ▸ add_le_add_left hle_m d
        have h3 : ((Nat.floor (μ c) + 1 : ℕ) : ℝ≥0) ≤ (K : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hfl_lt
        exact (add_le_add_right h2 _).trans (by simpa [Nat.cast_succ] using h3)
      refine ⟨hsd_le, hpos, hfl_lt, ?_, ?_⟩
      · intro heq; exact floor_and_nnFract_add_of_eq_one (by rw [heq, hmax_add])
      · intro hlt
        exact floor_and_nnFract_add_of_lt_one (by rw [← hmax_add]; exact add_lt_add_left hlt d)
    · intro hgt; exact lt_of_lt_of_le hgt le_self_add
  have ht_pos : 0 < nnFract t := by
    have := hno0 (Fin.last C) (fun h ↦ by simp at h)
    simpa [fracVal] using this
  have ht_le : nnFract t ≤ maxFracVal K μ t := nnFract_le_maxFracVal K μ t
  have ht_fl : Nat.floor (t + d) = Nat.floor t + (if tick (regionOf K μ t) then 1 else 0) := by
    have htick_iff : tick (regionOf K μ t) = true ↔ nnFract t = maxFracVal K μ t := by
      simp only [tick, hnz, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      rw [← fracVal_eq_max_iff_rank_eq_max]
      simp [fracVal]
    by_cases htm : nnFract t = maxFracVal K μ t
    · rw [htick_iff.mpr htm]
      simp only [↓reduceIte]
      exact (floor_and_nnFract_add_of_eq_one (by rw [htm, hmax_add])).1
    · have hnt : tick (regionOf K μ t) = false := by
        cases h : tick (regionOf K μ t)
        · rfl
        · exact (htm (htick_iff.mp h)).elim
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hlt : nnFract t < maxFracVal K μ t := lt_of_le_of_ne ht_le htm
      exact (floor_and_nnFract_add_of_lt_one (by rw [← hmax_add]; exact add_lt_add_left hlt d)).1
  refine ⟨?_, ht_fl⟩
  let r := regionOf K μ t
  let M := r.maxFracRank
  let raw : Fin (C + 1) → ℕ := fun i ↦ if (r.fracRank i).val = M then 0 else (r.fracRank i).val
  have hfv : ∀ i : Fin (C + 1),
      (raw i = 0 ∧ fracVal K (shiftVal μ d) (t + d) i = 0) ∨
      (raw i = (r.fracRank i).val ∧ 0 < raw i ∧ 0 < fracVal K μ t i ∧
        fracVal K (shiftVal μ d) (t + d) i = fracVal K μ t i + d) := by
    intro i
    by_cases hi : i.val < C
    · let c : Fin C := ⟨i.val, hi⟩
      by_cases hle : μ c ≤ (K : ℝ≥0)
      · obtain ⟨hsd, hpos, _, heq_m, hlt_m⟩ := (hcl c).1 hle
        have hfv_old : fracVal K μ t i = nnFract (μ c) := by simp [fracVal, hi, c, hle]
        by_cases hm : fracVal K μ t i = maxFracVal K μ t
        · have hrM : (r.fracRank i).val = M := (fracVal_eq_max_iff_rank_eq_max K μ t i).mp hm
          left
          refine ⟨by simp [raw, hrM], ?_⟩
          simp [fracVal, hi, c, hsd, (heq_m (hfv_old ▸ hm)).2]
        · have hneM : (r.fracRank i).val ≠ M := fun hc ↦
            hm ((fracVal_eq_max_iff_rank_eq_max K μ t i).mpr hc)
          have hltm : nnFract (μ c) < maxFracVal K μ t :=
            lt_of_le_of_ne (hfv_old ▸ fracVal_le_maxFracVal K μ t i) (hfv_old ▸ hm)
          have hrpos : 0 < (r.fracRank i).val := by
            rw [Nat.pos_iff_ne_zero]
            intro h0
            exact hpos.ne' (hfv_old ▸ (regionOf_fracRank_eq_zero_iff K μ t i).mp h0)
          right
          refine ⟨by simp [raw, hneM], by simp [raw, hneM, hrpos], by rw [hfv_old]; exact hpos, ?_⟩
          rw [hfv_old]
          simp [fracVal, hi, c, hsd, (hlt_m hltm).2]
      · push Not at hle
        have hgt := (hcl c).2 hle
        have hf0 : fracVal K μ t i = 0 := by simp [fracVal, hi, c, not_le.mpr hle]
        have hr0 : (r.fracRank i).val = 0 := (regionOf_fracRank_eq_zero_iff K μ t i).mpr hf0
        left
        refine ⟨by simp [raw, hr0], by simp [fracVal, hi, c, not_le.mpr hgt]⟩
    · have hfv_old : fracVal K μ t i = nnFract t := by simp [fracVal, hi]
      by_cases hm : fracVal K μ t i = maxFracVal K μ t
      · have hrM : (r.fracRank i).val = M := (fracVal_eq_max_iff_rank_eq_max K μ t i).mp hm
        left
        refine ⟨by simp [raw, hrM], ?_⟩
        simp [fracVal, hi, (floor_and_nnFract_add_of_eq_one (by rw [← hfv_old, hm, hmax_add])).2]
      · have hneM : (r.fracRank i).val ≠ M := fun hc ↦
          hm ((fracVal_eq_max_iff_rank_eq_max K μ t i).mpr hc)
        have hltm : nnFract t < maxFracVal K μ t :=
          lt_of_le_of_ne (hfv_old ▸ fracVal_le_maxFracVal K μ t i) (hfv_old ▸ hm)
        have hrpos : 0 < (r.fracRank i).val := by
          rw [Nat.pos_iff_ne_zero]
          intro h0
          exact ht_pos.ne' (hfv_old ▸ (regionOf_fracRank_eq_zero_iff K μ t i).mp h0)
        right
        refine ⟨by simp [raw, hneM], by simp [raw, hneM, hrpos], by rw [hfv_old]; exact ht_pos, ?_⟩
        have hfr :=
          (floor_and_nnFract_add_of_lt_one (by rw [← hmax_add]; exact add_lt_add_left hltm d)).2
        rw [hfv_old]; simp [fracVal, hi, hfr]
  have h0 : ∀ i, raw i = 0 ↔ fracVal K (shiftVal μ d) (t + d) i = 0 := by
    intro i
    rcases hfv i with ⟨h1, h2⟩ | ⟨_, hpos, hfpos, h2⟩
    · simp [h1, h2]
    · have hne : fracVal K μ t i + d ≠ 0 := (add_pos_of_pos_of_nonneg hfpos zero_le).ne'
      simp [hpos.ne', h2, hne]
  have hlt : ∀ i j, raw i < raw j ↔
      fracVal K (shiftVal μ d) (t + d) i < fracVal K (shiftVal μ d) (t + d) j := by
    intro i j
    rcases hfv i with ⟨hi1, hi2⟩ | ⟨hi1, hipos, _, hi2⟩ <;>
    rcases hfv j with ⟨hj1, hj2⟩ | ⟨hj1, hjpos, hjfpos, hj2⟩
    · simp [hi1, hi2, hj1, hj2]
    · have hj_pos' : 0 < fracVal K μ t j + d := add_pos_of_pos_of_nonneg hjfpos zero_le
      simp [hi1, hi2, hjpos, hj2, hj_pos']
    · simp [hi1, hi2, hj1, hj2]
    · rw [hi1, hi2, hj1, hj2, add_lt_add_iff_right]
      exact regionOf_fracRank_lt_iff K μ t i j
  ext c
  · dsimp only [timeSucc, r, M]
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : μ c ≤ (K : ℝ≥0)
    · obtain ⟨hsd, _, hfl_lt, heq_m, hlt_m⟩ := (hcl c).1 hle
      have hip : ((regionOf K μ t).intPart c).val = Nat.floor (μ c) := by simp [regionOf, hle]
      have hfv_c : fracVal K μ t c.castSucc = nnFract (μ c) := by simp [fracVal, c.isLt, hle]
      by_cases hm : nnFract (μ c) = maxFracVal K μ t
      · have hrM : ((regionOf K μ t).fracRank c.castSucc).val = (regionOf K μ t).maxFracRank :=
          (fracVal_eq_max_iff_rank_eq_max K μ t c.castSucc).mp (hfv_c.trans hm)
        split_ifs with hcond
        · simp [regionOf, hle, hsd, (heq_m hm).1]
        · exact (hcond ⟨hip ▸ hfl_lt, hrM⟩).elim
      · have hneM : ((regionOf K μ t).fracRank c.castSucc).val ≠ (regionOf K μ t).maxFracRank :=
          fun hc ↦ hm (hfv_c ▸ (fracVal_eq_max_iff_rank_eq_max K μ t c.castSucc).mpr hc)
        have hltm : nnFract (μ c) < maxFracVal K μ t :=
          lt_of_le_of_ne (hfv_c ▸ fracVal_le_maxFracVal K μ t c.castSucc) hm
        split_ifs with hcond
        · exact (hneM hcond.2).elim
        · simp [regionOf, hle, hsd, (hlt_m hltm).1]
    · push Not at hle
      have hgt := (hcl c).2 hle
      have hip : ((regionOf K μ t).intPart c).val = K + 1 := by simp [regionOf, not_le.mpr hle]
      split_ifs with hcond
      · omega
      · simp [regionOf, not_le.mpr hle, not_le.mpr hgt]
  · dsimp only [timeSucc, r, M]
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    change ((regionOf K (shiftVal μ d) (t + d)).fracRank c).val = (normalizeRank raw c).val
    rw [normalizeRank_eq_regionOf_fracRank raw (fracVal K (shiftVal μ d) (t + d)) h0 hlt c]
    dsimp only [regionOf]
    split_ifs <;> rfl

/-- **Forward soundness of `timeSucc`**: from any concrete `(μ, t)`, there is a positive delay `d`
advancing directly to `timeSucc (regionOf K μ t)` and incrementing `⌊t⌋` by `tick`. -/
theorem exists_delay_timeSucc (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) :
    ∃ d : ℝ≥0, 0 < d ∧
      regionOf K (shiftVal μ d) (t + d) = timeSucc (regionOf K μ t) ∧
      Nat.floor (t + d) = Nat.floor t + (if tick (regionOf K μ t) then 1 else 0) := by
  have hmax_lt : maxFracVal K μ t < 1 := maxFracVal_lt_one K μ t
  have hpos : 0 < 1 - maxFracVal K μ t := tsub_pos_of_lt hmax_lt
  cases hz : (regionOf K μ t).hasActiveZero with
  | true =>
    let d : ℝ≥0 := (1 - maxFracVal K μ t) / 2
    have hd0 : 0 < d := half_pos hpos
    have hd1 : maxFracVal K μ t + d < 1 := by
      have h1 : d < 1 - maxFracVal K μ t := half_lt_self hpos
      have h2 := add_lt_add_right h1 (maxFracVal K μ t)
      rwa [add_tsub_cancel_of_le hmax_lt.le] at h2
    obtain ⟨hreg, hfl⟩ := regionOf_shift_of_hasActiveZero K μ t hz hd0 hd1
    have hnt : tick (regionOf K μ t) = false := by simp [tick, hz]
    exact ⟨d, hd0, hreg, by simp [hnt, hfl]⟩
  | false =>
    let d : ℝ≥0 := 1 - maxFracVal K μ t
    obtain ⟨hreg, hfl⟩ := regionOf_shift_hit_of_noZero K μ t hz
    exact ⟨d, hpos, hreg, hfl⟩

/-- **Forward soundness of staying in an open region**: when `hasActiveZero = false`, there is a
strictly positive delay `d > 0` preserving the exact region and `⌊t⌋`. -/
theorem exists_pos_delay_same_region (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0)
    (hnz : (regionOf K μ t).hasActiveZero = false) :
    ∃ d : ℝ≥0, 0 < d ∧
      regionOf K (shiftVal μ d) (t + d) = regionOf K μ t ∧
      Nat.floor (t + d) = Nat.floor t := by
  have hmax_lt : maxFracVal K μ t < 1 := maxFracVal_lt_one K μ t
  have hpos : 0 < 1 - maxFracVal K μ t := tsub_pos_of_lt hmax_lt
  let d : ℝ≥0 := (1 - maxFracVal K μ t) / 2
  have hd0 : 0 < d := half_pos hpos
  have hd1 : maxFracVal K μ t + d < 1 := by
    have h1 : d < 1 - maxFracVal K μ t := half_lt_self hpos
    have h2 := add_lt_add_right h1 (maxFracVal K μ t)
    rwa [add_tsub_cancel_of_le hmax_lt.le] at h2
  obtain ⟨hreg, hfl⟩ := regionOf_shift_same_of_noZero K μ t hnz hd1
  exact ⟨d, hd0, hreg, hfl⟩

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem ConcreteTA.maxConst_def (A : ConcreteTA) :
    A.maxConst =
      max (A.invariants.foldl (fun acc inv ↦ max acc (atomsMaxConst inv)) 0)
          (A.edges.foldl (fun acc e ↦ max acc (atomsMaxConst e.guard)) 0) := rfl

theorem regionCount_def (K C : ℕ) :
    regionCount K C = (K + 2) ^ C * (C + 2) ^ (C + 1) := rfl

theorem encodeFinFun_zero_val (B : ℕ) (f : Fin 0 → Fin B) : (encodeFinFun B f).val = 0 := rfl

theorem encodeFinFun_succ_val (B : ℕ) {n : ℕ} (f : Fin (n + 1) → Fin B) :
    (encodeFinFun B f).val =
      (encodeFinFun B (fun i : Fin n ↦ f i.castSucc)).val * B + (f (Fin.last n)).val := rfl

theorem decodeFinFun_zero (B : ℕ) (hB : 0 < B) (x : Fin (B ^ 0)) :
    decodeFinFun B hB x = fun i ↦ i.elim0 := rfl

theorem decodeFinFun_succ (B : ℕ) (hB : 0 < B) {n : ℕ} (x : Fin (B ^ (n + 1))) :
    decodeFinFun B hB x =
      Fin.snoc (decodeFinFun B hB ⟨x.val / B, by
        rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_succ]; exact x.isLt⟩)
        ⟨x.val % B, Nat.mod_lt _ hB⟩ := rfl

theorem encodeRegion_val {K C : ℕ} (r : RegionCode K C) :
    (encodeRegion r).val =
      (encodeFinFun (K + 2) r.intPart).val * (C + 2) ^ (C + 1) +
        (encodeFinFun (C + 2) r.fracRank).val := rfl

theorem decodeRegion_def (K C : ℕ) (x : Fin (regionCount K C)) :
    decodeRegion K C x =
      ⟨decodeFinFun (K + 2) (by omega) ⟨x.val / (C + 2) ^ (C + 1), by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]; exact x.isLt⟩,
       decodeFinFun (C + 2) (by omega)
        ⟨x.val % (C + 2) ^ (C + 1), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩⟩ := rfl

theorem regionZero_def (K C : ℕ) :
    regionZero K C = ⟨fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩⟩ := rfl

theorem RegionCode.isInt_def {K C : ℕ} (r : RegionCode K C) :
    r.isInt = decide ((r.fracRank (Fin.last C)).val = 0) := rfl

theorem regionAtomSat_def (K : ℕ) {C : ℕ} (r : RegionCode K C) (c : Fin C)
    (op : CompOp) (b : ℕ) :
    regionAtomSat K r c op b =
      (let i := (r.intPart c).val; let f := (r.fracRank c.castSucc).val
       if K < i then match op with | .lt | .le | .eq => false | .ge | .gt => true
       else match op with
         | .lt => decide (i < b)
         | .le => decide (i < b ∨ (i = b ∧ f = 0))
         | .eq => decide (i = b ∧ f = 0)
         | .ge => decide (b ≤ i)
         | .gt => decide (b < i ∨ (b = i ∧ 0 < f))) := rfl

theorem regionConstraintSat_def (K : ℕ) {C : ℕ} (r : RegionCode K C)
    (cs : ClockConstraint (Fin C)) :
    regionConstraintSat K r cs = cs.all fun a ↦ regionAtomSat K r a.clock a.op a.bound := rfl

theorem normalizeRank_val {C : ℕ} (f : Fin (C + 1) → ℕ) (i : Fin (C + 1)) :
    (normalizeRank f i).val =
      if f i = 0 then 0
      else 1 + (Finset.univ.filter fun j : Fin (C + 1) ↦ 0 < f j ∧ f j < f i).card := by
  dsimp only [normalizeRank]; split_ifs <;> rfl

theorem regionReset_def {K C : ℕ} (r : RegionCode K C) (R : Fin C → Bool) :
    regionReset r R =
      ⟨fun c ↦ if R c then ⟨0, by omega⟩ else r.intPart c,
       normalizeRank fun i ↦
         if h : i.val < C then (if R ⟨i.val, h⟩ then 0 else (r.fracRank i).val)
         else (r.fracRank i).val⟩ := rfl

theorem RegionCode.isActiveZero_def {K C : ℕ} (r : RegionCode K C) (i : Fin (C + 1)) :
    r.isActiveZero i =
      if h : i.val < C then decide ((r.intPart ⟨i.val, h⟩).val ≤ K ∧ (r.fracRank i).val = 0)
      else decide ((r.fracRank i).val = 0) := rfl

theorem RegionCode.hasActiveZero_def {K C : ℕ} (r : RegionCode K C) :
    r.hasActiveZero = (List.finRange (C + 1)).any r.isActiveZero := rfl

theorem RegionCode.maxFracRank_def {K C : ℕ} (r : RegionCode K C) :
    r.maxFracRank = (List.finRange (C + 1)).foldl (fun m i ↦ max m (r.fracRank i).val) 0 := rfl

theorem timeSucc_def {K C : ℕ} (r : RegionCode K C) :
    timeSucc r =
      if r.hasActiveZero then
        ⟨fun c ↦ if (r.intPart c).val = K then ⟨K + 1, by omega⟩ else r.intPart c,
         normalizeRank fun i ↦
           if h : i.val < C then
             if K ≤ (r.intPart ⟨i.val, h⟩).val then 0
             else if (r.fracRank i).val = 0 then 1 else (r.fracRank i).val + 1
           else if (r.fracRank i).val = 0 then 1 else (r.fracRank i).val + 1⟩
      else
        let M := r.maxFracRank
        ⟨fun c ↦ if h : (r.intPart c).val < K ∧ (r.fracRank c.castSucc).val = M then
           ⟨(r.intPart c).val + 1, by omega⟩ else r.intPart c,
         normalizeRank fun i ↦ if (r.fracRank i).val = M then 0 else (r.fracRank i).val⟩ := rfl

theorem tick_def {K C : ℕ} (r : RegionCode K C) :
    tick r = ((!r.hasActiveZero) && decide ((r.fracRank (Fin.last C)).val = r.maxFracRank)) := rfl

theorem nnFract_def (x : ℝ≥0) : nnFract x = x - (Nat.floor x : ℝ≥0) := rfl

theorem fracVal_def (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) (i : Fin (C + 1)) :
    fracVal K μ t i =
      if h : i.val < C then if μ ⟨i.val, h⟩ ≤ (K : ℝ≥0) then nnFract (μ ⟨i.val, h⟩) else 0
      else nnFract t := rfl

theorem maxFracVal_def (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) :
    maxFracVal K μ t = Finset.univ.sup (fun i : Fin (C + 1) ↦ fracVal K μ t i) := rfl

theorem regionOf_intPart_val (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) (c : Fin C) :
    ((regionOf K μ t).intPart c).val =
      if μ c ≤ (K : ℝ≥0) then Nat.floor (μ c) else K + 1 := by
  dsimp only [regionOf]; split_ifs <;> rfl

theorem regionOf_fracRank_val (K : ℕ) {C : ℕ} (μ : Fin C → ℝ≥0) (t : ℝ≥0) (i : Fin (C + 1)) :
    ((regionOf K μ t).fracRank i).val =
      if fracVal K μ t i = 0 then 0
      else 1 + (Finset.univ.filter fun j : Fin (C + 1) ↦
        0 < fracVal K μ t j ∧ fracVal K μ t j < fracVal K μ t i).card := by
  dsimp only [regionOf]; split_ifs <;> rfl

end Papers.arxiv_2610_15478

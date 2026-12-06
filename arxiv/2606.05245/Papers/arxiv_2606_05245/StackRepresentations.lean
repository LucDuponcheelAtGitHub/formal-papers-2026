module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack as
   Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic Foundations and
   Online Complexity", arXiv:2606.05245 (v2), https://arxiv.org/abs/2606.05245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Dynamics.HybridSystem.Preisach.StaircaseUniqueness
public import PaperLib.Dynamics.HybridSystem.Preisach.StackBounds

/-!
# Extremum Stack Representations, Rate-Independence, and Compactness

Formalizes Sections 3 and 7.1 (`\label{sec:prelim}`, Definitions 3.1–3.3, 3.7, 7.1–7.2) of
`preisach_unified_NN.tex` (`arXiv:2606.05245v2`, Piotr Frydrych)
on the canonical `PaperLib` carriers `Dynamics.PreisachGrid`, `Dynamics.NonemptyWord`,
`Dynamics.ExtremumStack`, `Dynamics.staircaseRegion`, and `Computability.prefixComplexity`, using
only standard Lean axioms.

## Main declarations and source correspondence

- **Section 3.1 (`\label{sec:settings}`, lines 435–465)**: `gridStep`, `toReal_eq_mul_gridStep`.
- **Definition 3.2 (`\label{def:stack}`, lines 484–516)**: `IsStrictExtremumStack`, `strictPairs`,
  `domBoundary`, `wipeBoundary`, `survivingPrefix`, `wipedPairCount`,
  `length_extremumStack_le_half_add_one`, `length_extremumStack_le_ceil_half_add_one`.
- **Definition 3.3 (`\label{def:stack_process}`, lines 518–525)**: `stackProcess`,
  `stackProcess_determines_input`.
- **Definition 3.7 (`\label{def:ri}`, lines 610–638, Remark `\label{rem:standard-def}`)**:
  `extremaPush`, `unwipedExtrema`, `unwipedExtrema_comp_monotone_surjective`,
  `ExtremumStack.step_step_of_between`, `evalRevStack`, `evalRevStack_foldl_extremaPush`,
  `extremumStack_eq_of_unwipedExtrema_eq`, `IsRateIndependent`, `IsStutterRateIndependent`,
  `IsStackFactorizable`, `IsRateIndependent.stutter`, `IsStackFactorizable.isRateIndependent`,
  `isStackFactorizable_iff_factors`, `isStackFactorizable_iff_staircaseRegion`,
  `isRateIndependent_preisachOperator`, `strictMono_reparam_forces_const`.
- **Definition 7.1 (`\label{def:repr}`, lines 1104–1113)**: `encodeNatPair`, `encodeGridPair`,
  `encodeGridPairList`, `encodeGridStack`, `IsRMinimalRepr`, `isRMinimalRepr_canonical`,
  `isRMinimalRepr_of_computable_equiv`, `prefixComplexity_equiv_of_computable`.
- **Definition 7.2 (`\label{def:compact}`, lines 1115–1123)**: `IsDeadPairAt`, `IsCompactPairs`,
  `isCompactPairs_of_extremumStack`, `TaggedRelayStack`, `activePairs`, `deadPairCount`,
  `IsCompactTagged`, `encodeTaggedGridStack`, `DeterministicOnlineCompactRepr`,
  `canonicalOnlineAlgo`, `OnlineCompactAlgo`, `canonicalOnlineAlgoGeneral`.
-/

public section

namespace Papers.arxiv_2606_05245

open Computability Dynamics MeasureTheory

section GridAndRateIndependence

/-- Discrete grid step size $\Delta = 1 / L$ for $\mathcal{G}_L = \{0, \Delta, \ldots, 1\}$. -/
noncomputable def gridStep (L : ℕ) : ℝ := 1 / (L : ℝ)

/-- Definitional expansion of `gridStep`. -/
theorem gridStep_def (L : ℕ) : gridStep L = 1 / (L : ℝ) := by unfold gridStep; rfl

/-- For positive resolution `0 < L`, the grid step `gridStep L` is positive. -/
@[simp]
theorem gridStep_pos {L : ℕ} (hL : 0 < L) : 0 < gridStep L := by rw [gridStep_def]; positivity

/-- For `0 < L`, `L * gridStep L = 1`. -/
@[simp, grind =]
theorem mul_gridStep_self {L : ℕ} (hL : 0 < L) : (L : ℝ) * gridStep L = 1 := by
  rw [gridStep_def]; exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hL.ne')

/-- The real coordinate of `x : PreisachGrid L` equals `x.index * gridStep L`. -/
theorem toReal_eq_mul_gridStep {L : ℕ} (x : PreisachGrid L) :
    x.toReal = (x.index : ℝ) * gridStep L := by
  rw [PreisachGrid.toReal_def, gridStep_def, div_eq_mul_one_div]

/-- Canonical fold characterizing `ExtremumStack.evalList`. -/
theorem evalList_eq_foldl {α : Type*} [LinearOrder α] (s : ExtremumStack α) (xs : List α) :
    s.evalList xs = xs.foldl ExtremumStack.step s := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ExtremumStack.evalList_cons, ih]

/-- Online evaluation of `extremumStack w` as a left fold from `w`'s initial sample. -/
theorem extremumStack_eq_foldl {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    extremumStack w =
      w.toList.tail.foldl ExtremumStack.step
        (ExtremumStack.singleton (w.toList.head w.nonempty)) := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    cases xs with
    | nil =>
      change extremumStack (NonemptyWord.singleton x) = _
      rw [extremumStack_singleton]; rfl
    | cons y ys =>
      change extremumStack (NonemptyWord.cons x ⟨y :: ys, List.cons_ne_nil y ys⟩) = _
      rw [extremumStack_cons, evalList_eq_foldl]; rfl

/-- Online reduction step maintaining the reversed sequence of unwiped turning points (collapsing
consecutive duplicates and monotone interior triples). -/
@[expose] def extremaPush {α : Type*} [LinearOrder α] : List α → α → List α
  | [], z => [z]
  | [y], z => if y = z then [y] else [z, y]
  | y :: x :: rest, z =>
      if (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x) then z :: x :: rest else z :: y :: x :: rest

/-- `extremaPush` on `[]` yields `[z]`. -/
@[simp]
theorem extremaPush_nil {α : Type*} [LinearOrder α] (z : α) :
    extremaPush [] z = [z] := by unfold extremaPush; rfl

/-- `extremaPush` on singleton `[y]` collapses consecutive duplicates and otherwise prepends `z`. -/
@[simp]
theorem extremaPush_singleton {α : Type*} [LinearOrder α] (y z : α) :
    extremaPush [y] z = if y = z then [y] else [z, y] := by unfold extremaPush; rfl

/-- `extremaPush` on `y :: x :: rest` drops monotone interior points `y` between `x` and `z`. -/
@[simp]
theorem extremaPush_cons_cons {α : Type*} [LinearOrder α] (y x : α) (rest : List α) (z : α) :
    extremaPush (y :: x :: rest) z =
      if (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x) then z :: x :: rest else z :: y :: x :: rest := by
  unfold extremaPush; rfl

/-- `extremaPush` never returns the empty list. -/
theorem extremaPush_ne_nil {α : Type*} [LinearOrder α] (rev : List α) (z : α) :
    extremaPush rev z ≠ [] := by
  cases rev with
  | nil => simp [extremaPush]
  | cons y rest => cases rest <;> dsimp only [extremaPush] <;> split_ifs <;> simp

/-- Pushing the same sample twice consecutively is idempotent. -/
theorem extremaPush_idem_head {α : Type*} [LinearOrder α] (rev : List α) (z : α) :
    extremaPush (extremaPush rev z) z = extremaPush rev z := by
  cases rev with
  | nil => simp [extremaPush]
  | cons y rest =>
    cases rest with
    | nil =>
      dsimp only [extremaPush]
      by_cases hy : y = z <;> simp [hy, le_total]
    | cons x xs =>
      dsimp only [extremaPush]
      split_ifs <;> simp [le_total]

private theorem foldl_extremaPush_ne_nil_of_ne_nil {α : Type*} [LinearOrder α]
    (l : List α) (acc : List α) (h : acc ≠ [] ∨ l ≠ []) :
    l.foldl extremaPush acc ≠ [] := by
  induction l generalizing acc with
  | nil => exact h.elim id (fun hl ↦ absurd rfl hl)
  | cons x xs ih => exact ih (extremaPush acc x) (Or.inl (extremaPush_ne_nil acc x))

/-- Folding `extremaPush` over any nonempty word `w` produces a nonempty reversed list. -/
theorem foldl_extremaPush_ne_nil {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    w.toList.foldl extremaPush [] ≠ [] :=
  foldl_extremaPush_ne_nil_of_ne_nil w.toList [] (Or.inr w.nonempty)

/-- The reduced ordered sequence of unwiped turning points (extrema) of a nonempty word `w`,
obtained by removing consecutive duplicates and interior monotone points. -/
@[expose] def unwipedExtrema {α : Type*} [LinearOrder α] (w : NonemptyWord α) : List α :=
  (w.toList.foldl extremaPush []).reverse

/-- Definitional expansion of `unwipedExtrema`. -/
theorem unwipedExtrema_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    unwipedExtrema w = (w.toList.foldl extremaPush []).reverse := by unfold unwipedExtrema; rfl

/-- `unwipedExtrema w` is always nonempty. -/
theorem unwipedExtrema_ne_nil {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    unwipedExtrema w ≠ [] := by
  rw [unwipedExtrema_def, ne_eq, List.reverse_eq_nil_iff]
  exact foldl_extremaPush_ne_nil w

/-- `unwipedExtrema` of a singleton word is the singleton list. -/
@[simp]
theorem unwipedExtrema_singleton {α : Type*} [LinearOrder α] (x : α) :
    unwipedExtrema (NonemptyWord.singleton x) = [x] := by
  simp [unwipedExtrema_def, NonemptyWord.toList_singleton, extremaPush]

private theorem monotone_surjective_zero {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    (hmono : Monotone φ) (hsurj : Function.Surjective φ) : φ 0 = 0 := by
  obtain ⟨i, hi⟩ := hsurj 0
  exact le_antisymm ((hmono (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)

private theorem monotone_surjective_step {m n : ℕ} {φ : Fin (m + 2) → Fin (n + 1)}
    (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    φ 1 = 0 ∨ (φ 1).val = 1 := by
  have h0 : φ 0 = 0 := monotone_surjective_zero hmono hsurj
  by_contra h
  push Not at h
  have hpos : 0 < (φ 1).val := Nat.pos_of_ne_zero fun hz ↦ h.1 (Fin.ext hz)
  have hgt : 1 < (φ 1).val := lt_of_le_of_ne hpos (Ne.symm h.2)
  obtain ⟨j, hj⟩ := hsurj ⟨1, lt_trans hgt (φ 1).isLt⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [h0] at hj; have hval := congrArg Fin.val hj; simp at hval
  · have hle : φ 1 ≤ φ j'.succ := hmono (Fin.succ_le_succ_iff.mpr (Fin.zero_le j'))
    rw [hj] at hle; exact absurd hle (not_le.mpr hgt)

private theorem foldl_extremaPush_ofFn_comp {α : Type*} [LinearOrder α] :
    ∀ {m n : ℕ} (acc : List α) (u : Fin (n + 1) → α) (φ : Fin (m + 1) → Fin (n + 1)),
      Monotone φ → Function.Surjective φ →
      (List.ofFn (u ∘ φ)).foldl extremaPush acc = (List.ofFn u).foldl extremaPush acc
  | 0, n, acc, u, φ, hmono, hsurj => by
    have h0 : φ 0 = 0 := monotone_surjective_zero hmono hsurj
    obtain ⟨j, hj⟩ := hsurj (Fin.last n)
    have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [hj0, h0] at hj
    have hn : n = 0 := by simpa [Fin.ext_iff] using hj.symm
    subst hn; simp [List.ofFn_succ, h0]
  | m + 1, n, acc, u, φ, hmono, hsurj => by
    have h0 : φ 0 = 0 := monotone_surjective_zero hmono hsurj
    rcases monotone_surjective_step hmono hsurj with h1 | h1
    · let φ' : Fin (m + 1) → Fin (n + 1) := fun i ↦ φ i.succ
      have hmono' : Monotone φ' := fun _ _ hab ↦ hmono (Fin.succ_le_succ_iff.mpr hab)
      have hsurj' : Function.Surjective φ' := fun y ↦ by
        obtain ⟨j, hj⟩ := hsurj y
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact ⟨0, by dsimp only [φ']; rw [Fin.succ_zero_eq_one, h1, ← h0, hj]⟩
        · exact ⟨j', hj⟩
      conv_lhs => rw [List.ofFn_succ, List.foldl_cons]
      change (List.ofFn (u ∘ φ')).foldl extremaPush (extremaPush acc (u (φ 0))) = _
      rw [h0, foldl_extremaPush_ofFn_comp (extremaPush acc (u 0)) u φ' hmono' hsurj']
      conv_lhs => rw [List.ofFn_succ, List.foldl_cons, extremaPush_idem_head]
      conv_rhs => rw [List.ofFn_succ, List.foldl_cons]
    · cases n with
      | zero => omega
      | succ n' =>
        have hpos : ∀ i : Fin (m + 1), 0 < (φ i.succ).val := fun i ↦ by
          have hle : (φ 1).val ≤ (φ i.succ).val :=
            hmono (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
          omega
        let ψ : Fin (m + 1) → Fin (n' + 1) := fun i ↦
          (φ i.succ).pred (fun hz ↦ by have := hpos i; rw [hz] at this; exact lt_irrefl 0 this)
        have hψ : ∀ i : Fin (m + 1), (ψ i).succ = φ i.succ := fun _ ↦ Fin.succ_pred _ _
        have hmono' : Monotone ψ := fun _ _ hab ↦ by
          rw [← Fin.succ_le_succ_iff, hψ, hψ]; exact hmono (Fin.succ_le_succ_iff.mpr hab)
        have hsurj' : Function.Surjective ψ := fun y ↦ by
          obtain ⟨j, hj⟩ := hsurj y.succ
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · rw [h0] at hj; exact absurd hj.symm (Fin.succ_ne_zero y)
          · exact ⟨j', Fin.succ_injective _ (by rw [hψ, hj])⟩
        conv_lhs => rw [List.ofFn_succ, List.foldl_cons]
        conv_rhs => rw [List.ofFn_succ, List.foldl_cons]
        have hcomp : (fun i : Fin (m + 1) ↦ (u ∘ φ) i.succ) = (u ∘ Fin.succ) ∘ ψ :=
          funext fun i ↦ by simp [Function.comp, hψ]
        rw [Function.comp_apply, h0, hcomp]
        exact foldl_extremaPush_ofFn_comp (extremaPush acc (u 0)) (u ∘ Fin.succ) ψ hmono' hsurj'

/-- `unwipedExtrema` is invariant under precomposition with any monotone surjective time
reparametrisation `φ : Fin (m + 1) → Fin (n + 1)`. -/
theorem unwipedExtrema_comp_monotone_surjective {α : Type*} [LinearOrder α] {m n : ℕ}
    (u : Fin (n + 1) → α) (φ : Fin (m + 1) → Fin (n + 1))
    (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    unwipedExtrema (NonemptyWord.ofFn (u ∘ φ)) = unwipedExtrema (NonemptyWord.ofFn u) := by
  simp only [unwipedExtrema_def, NonemptyWord.toList_ofFn]
  rw [foldl_extremaPush_ofFn_comp [] u φ hmono hsurj]

private theorem takeWhile_append_singleton_takeWhile {α : Type*} (l : List α) (a : α)
    (p₁ p₂ : α → Bool) (himp : ∀ x, p₂ x = true → p₁ x = true) (ha : p₂ a = false) :
    (l.takeWhile p₁ ++ [a]).takeWhile p₂ = l.takeWhile p₂ := by
  induction l with
  | nil => simp [ha]
  | cons x xs ih =>
    by_cases h2 : p₂ x = true
    · simp [himp x h2, h2, ih]
    · have h2f : p₂ x = false := Bool.eq_false_iff.mpr h2
      by_cases h1 : p₁ x = true
      · simp [h1, h2f]
      · simp [Bool.eq_false_iff.mpr h1, h2f, ha]

private theorem dropWhile_append_of_false {α : Type*} (A B : List α) (p : α → Bool)
    (b c : α) (hb : p b = false) (hB : B = b :: B.tail) (hc : p c = false) :
    ∃ (h₁ : (A ++ B).dropWhile p ≠ []) (h₂ : (A ++ [c]).dropWhile p ≠ []),
      ((A ++ B).dropWhile p).head h₁ = ((A ++ [c]).dropWhile p).head h₂ ∨
        (((A ++ B).dropWhile p).head h₁ = b ∧ ((A ++ [c]).dropWhile p).head h₂ = c) := by
  induction A with
  | nil =>
    have hdB : B.dropWhile p = b :: B.tail := by conv_lhs => rw [hB]; simp [hb]
    have hdc : [c].dropWhile p = [c] := by simp [hc]
    exact ⟨by simp [hdB], by simp [hdc], Or.inr ⟨by simp [hdB], by simp [hdc]⟩⟩
  | cons a as ih =>
    by_cases ha : p a = true
    · simpa [ha] using ih
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      exact ⟨by simp [haf], by simp [haf], Or.inl (by simp [haf])⟩

/-- Stepping through an intermediate monotone level `y` between `s.currentLevel` and `z`
produces the same extremum stack as stepping directly to `z`. -/
theorem ExtremumStack.step_step_of_between {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) {y z : α}
    (h : (s.currentLevel ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ s.currentLevel)) :
    (s.step y).step z = s.step z := by
  rcases h with ⟨hsy, hyz⟩ | ⟨hzy, hys⟩
  · rcases eq_or_lt_of_le hsy with rfl | hsy_lt
    · rw [ExtremumStack.step_currentLevel]
    · rcases eq_or_lt_of_le hyz with rfl | hyz_lt
      · exact ExtremumStack.step_idem s y
      · have hsy_step := (ExtremumStack.stepWithOps_of_gt hsy_lt).1
        have hsz_step := (ExtremumStack.stepWithOps_of_gt (lt_trans hsy_lt hyz_lt)).1
        have hy_lvl : (s.step y).currentLevel < z := by
          rw [ExtremumStack.currentLevel_step]; exact hyz_lt
        apply ExtremumStack.ext
        rw [(ExtremumStack.stepWithOps_of_gt hy_lvl).1, hsy_step, hsz_step]
        congr 1
        exact takeWhile_append_singleton_takeWhile s.pairs (y, y)
          (fun p ↦ decide (y < p.1)) (fun p ↦ decide (z < p.1))
          (fun p hp ↦ decide_eq_true (lt_trans hyz_lt (of_decide_eq_true hp)))
          (decide_eq_false (not_lt.mpr hyz_lt.le))
  · rcases eq_or_lt_of_le hys with rfl | hys_lt
    · rw [ExtremumStack.step_currentLevel]
    · rcases eq_or_lt_of_le hzy with rfl | hzy_lt
      · exact ExtremumStack.step_idem s z
      · obtain ⟨hrest_y, hsy_pairs, _⟩ := ExtremumStack.stepWithOps_of_lt hys_lt
        obtain ⟨hrest_z, hsz_pairs, _⟩ := ExtremumStack.stepWithOps_of_lt (lt_trans hzy_lt hys_lt)
        have hy_lvl : z < (s.step y).currentLevel := by
          rw [ExtremumStack.currentLevel_step]; exact hzy_lt
        obtain ⟨hrest_yz, hsyz_pairs, _⟩ := ExtremumStack.stepWithOps_of_lt hy_lvl
        let py : α × α → Bool := fun p ↦ decide (p.2 < y)
        let pz : α × α → Bool := fun p ↦ decide (p.2 < z)
        let A := s.pairs.takeWhile py
        let B := s.pairs.dropWhile py
        let b := B.head hrest_y
        let c : α × α := (b.1, y)
        have htake : (s.step y).pairs.takeWhile pz = s.pairs.takeWhile pz := by
          rw [hsy_pairs]
          exact takeWhile_append_singleton_takeWhile s.pairs c py pz
            (fun p hp ↦ decide_eq_true (lt_trans (of_decide_eq_true hp) hzy_lt))
            (decide_eq_false (not_lt.mpr hzy_lt.le))
        have hpz_b : pz b = false := decide_eq_false (not_lt.mpr (hzy_lt.le.trans
          (not_lt.mp (of_decide_eq_false (ExtremumStack.head_dropWhile_not py s.pairs hrest_y)))))
        have hpz_c : pz c = false := decide_eq_false (not_lt.mpr hzy_lt.le)
        obtain ⟨h₁, h₂, hhead⟩ := dropWhile_append_of_false A B pz b c hpz_b
          (List.cons_head_tail hrest_y).symm hpz_c
        have hfst : (((s.step y).pairs.dropWhile pz).head hrest_yz).1 =
            ((s.pairs.dropWhile pz).head hrest_z).1 := by
          have h1' : ((A ++ B).dropWhile pz).head h₁ = (s.pairs.dropWhile pz).head hrest_z := by
            congr 1; exact congrArg (List.dropWhile pz) List.takeWhile_append_dropWhile
          have h2' : ((A ++ [c]).dropWhile pz).head h₂ =
              ((s.step y).pairs.dropWhile pz).head hrest_yz := by
            congr 1; exact congrArg (List.dropWhile pz) hsy_pairs.symm
          rw [← h1', ← h2']
          rcases hhead with heq | ⟨hb1, hc2⟩
          · exact congrArg Prod.fst heq.symm
          · rw [hb1, hc2]
        apply ExtremumStack.ext
        rw [hsyz_pairs, hsz_pairs, htake, hfst]

/-- Evaluates a nonempty reversed list of samples into an `ExtremumStack`. -/
def evalRevStack {α : Type*} [LinearOrder α] : (rev : List α) → rev ≠ [] → ExtremumStack α
  | [], h => absurd rfl h
  | [x], _ => ExtremumStack.singleton x
  | z :: x :: rest, _ => (evalRevStack (x :: rest) (List.cons_ne_nil x rest)).step z

private theorem currentLevel_evalRevStack {α : Type*} [LinearOrder α] :
    ∀ (rev : List α) (h : rev ≠ []), (evalRevStack rev h).currentLevel = rev.head h
  | [], h => absurd rfl h
  | [x], _ => by simp [evalRevStack]
  | z :: x :: rest, _ => by simp [evalRevStack]

private theorem evalRevStack_extremaPush {α : Type*} [LinearOrder α]
    (rev : List α) (h : rev ≠ []) (z : α) :
    evalRevStack (extremaPush rev z) (extremaPush_ne_nil rev z) =
      (evalRevStack rev h).step z := by
  cases rev with
  | nil => exact absurd rfl h
  | cons y rest =>
    cases rest with
    | nil =>
      dsimp only [extremaPush]
      split_ifs with hyz
      · subst hyz
        simp only [evalRevStack]
        exact (ExtremumStack.step_of_eq (ExtremumStack.currentLevel_singleton y).symm).symm
      · simp [evalRevStack]
    | cons x xs =>
      dsimp only [extremaPush]
      split_ifs with hbet
      · simp only [evalRevStack]
        have hcur : (evalRevStack (x :: xs) (List.cons_ne_nil x xs)).currentLevel = x :=
          currentLevel_evalRevStack (x :: xs) (List.cons_ne_nil x xs)
        rw [← hcur] at hbet
        exact (ExtremumStack.step_step_of_between _ hbet).symm
      · simp [evalRevStack]

private theorem evalRevStack_foldl_extremaPush_aux {α : Type*} [LinearOrder α]
    (xs : List α) (rev : List α) (h : rev ≠ []) :
    evalRevStack (xs.foldl extremaPush rev)
        (foldl_extremaPush_ne_nil_of_ne_nil xs rev (Or.inl h)) =
      xs.foldl ExtremumStack.step (evalRevStack rev h) := by
  induction xs generalizing rev with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [ih (extremaPush rev z) (extremaPush_ne_nil rev z), evalRevStack_extremaPush rev h z]

/-- Folding `extremaPush` over `w.toList` and evaluating with `evalRevStack` recovers
`extremumStack w`. -/
theorem evalRevStack_foldl_extremaPush {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    evalRevStack (w.toList.foldl extremaPush []) (foldl_extremaPush_ne_nil w) =
      extremumStack w := by
  rw [extremumStack_eq_foldl w]
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    simp only [List.foldl_cons, List.head_cons, List.tail_cons, extremaPush_nil]
    exact evalRevStack_foldl_extremaPush_aux xs [x] (List.cons_ne_nil x [])

/-- Equal reduced sequences of unwiped extrema yield equal extremum stacks. -/
theorem extremumStack_eq_of_unwipedExtrema_eq {α : Type*} [LinearOrder α]
    {u v : NonemptyWord α} (h : unwipedExtrema u = unwipedExtrema v) :
    extremumStack u = extremumStack v := by
  rw [unwipedExtrema_def, unwipedExtrema_def] at h
  have hrev := List.reverse_injective h
  rw [← evalRevStack_foldl_extremaPush u, ← evalRevStack_foldl_extremaPush v]; congr 1

/-- Rate-independent sequence functional on discrete grid words (Definition 3.7,
lines 610–638): `F` depends on `u` only through its reduced sequence of unwiped extrema
`unwipedExtrema u`, without circularly assuming stack factorisation. -/
def IsRateIndependent {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) : Prop :=
  ∀ u v : NonemptyWord (PreisachGrid L), unwipedExtrema u = unwipedExtrema v → F u = F v

/-- Definitional expansion of `IsRateIndependent`. -/
theorem isRateIndependent_def {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) :
    IsRateIndependent F ↔
      ∀ u v : NonemptyWord (PreisachGrid L), unwipedExtrema u = unwipedExtrema v → F u = F v :=
  Iff.rfl

/-- Stuttering rate-independence: invariance under precomposition with every monotone surjective
time reparametrisation `φ : Fin (m + 1) → Fin (n + 1)`. -/
def IsStutterRateIndependent {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) : Prop :=
  ∀ (m n : ℕ) (u : Fin (n + 1) → PreisachGrid L) (φ : Fin (m + 1) → Fin (n + 1)),
    Monotone φ → Function.Surjective φ → F (NonemptyWord.ofFn (u ∘ φ)) = F (NonemptyWord.ofFn u)

/-- Definitional expansion of `IsStutterRateIndependent`. -/
theorem isStutterRateIndependent_def {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) :
    IsStutterRateIndependent F ↔
      ∀ (m n : ℕ) (u : Fin (n + 1) → PreisachGrid L) (φ : Fin (m + 1) → Fin (n + 1)),
        Monotone φ → Function.Surjective φ →
          F (NonemptyWord.ofFn (u ∘ φ)) = F (NonemptyWord.ofFn u) := Iff.rfl

/-- Stack-factorizable grid functional: equal extremum stacks yield equal outputs (the wiping-out
subclass of rate-independent functionals). -/
def IsStackFactorizable {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) : Prop :=
  ∀ u v : NonemptyWord (PreisachGrid L), extremumStack u = extremumStack v → F u = F v

/-- Definitional expansion of `IsStackFactorizable`. -/
theorem isStackFactorizable_def {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) :
    IsStackFactorizable F ↔
      ∀ u v : NonemptyWord (PreisachGrid L), extremumStack u = extremumStack v → F u = F v :=
  Iff.rfl

/-- Every rate-independent functional is invariant under all monotone surjective
reparametrisations. -/
theorem IsRateIndependent.stutter {L : ℕ} {F : NonemptyWord (PreisachGrid L) → ℝ}
    (hF : IsRateIndependent F) : IsStutterRateIndependent F :=
  fun _ _ u φ hmono hsurj ↦ hF _ _ (unwipedExtrema_comp_monotone_surjective u φ hmono hsurj)

/-- Every stack-factorizable functional is rate-independent. -/
theorem IsStackFactorizable.isRateIndependent {L : ℕ} {F : NonemptyWord (PreisachGrid L) → ℝ}
    (hF : IsStackFactorizable F) : IsRateIndependent F :=
  fun _ _ h ↦ hF _ _ (extremumStack_eq_of_unwipedExtrema_eq h)

/-- Every stack-factorizable functional equals its evaluation on the canonical word of its stack. -/
theorem IsStackFactorizable.eq_canonicalWord {L : ℕ} {F : NonemptyWord (PreisachGrid L) → ℝ}
    (hF : IsStackFactorizable F) (u : NonemptyWord (PreisachGrid L)) :
    F u = F (extremumStack u).canonicalWord :=
  hF u (extremumStack u).canonicalWord (extremumStack_canonicalWord (extremumStack u)).symm

/-- A grid functional is stack-factorizable if and only if it factors through `extremumStack`. -/
theorem isStackFactorizable_iff_factors {L : ℕ} (F : NonemptyWord (PreisachGrid L) → ℝ) :
    IsStackFactorizable F ↔
      ∃ g : ExtremumStack (PreisachGrid L) → ℝ, ∀ u, F u = g (extremumStack u) :=
  ⟨fun hF ↦ ⟨fun s ↦ F s.canonicalWord, hF.eq_canonicalWord⟩,
    fun ⟨_, hg⟩ u v huv ↦ by rw [hg u, hg v, huv]⟩

/-- A grid functional is stack-factorizable if and only if it depends only on the active Preisach
staircase region `staircaseRegion (extremumStack u).toReal`. -/
theorem isStackFactorizable_iff_staircaseRegion {L : ℕ}
    (F : NonemptyWord (PreisachGrid L) → ℝ) :
    IsStackFactorizable F ↔
      ∀ u v : NonemptyWord (PreisachGrid L),
        staircaseRegion (extremumStack u).toReal = staircaseRegion (extremumStack v).toReal →
          F u = F v :=
  ⟨fun hF u v hreg ↦ hF u v (ExtremumStack.ext_staircaseRegion_grid hreg),
    fun h u v huv ↦ h u v (by rw [huv])⟩

/-- Every continuous Preisach operator `Dynamics.preisachOperator μ` induces a rate-independent
functional on discrete grid words `NonemptyWord (PreisachGrid L)`. -/
theorem isRateIndependent_preisachOperator {L : ℕ}
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    IsRateIndependent (fun w : NonemptyWord (PreisachGrid L) ↦
      preisachOperator μ w.toRealWord.toList) :=
  IsStackFactorizable.isRateIndependent fun u v huv ↦ by
    rw [preisachOperator_grid_eq_preisachStackEval, preisachOperator_grid_eq_preisachStackEval, huv]

/-- Exposing the literal `StrictMono` wording in Definition 3.7 (`\label{def:ri}`, line 614):
invariance under all strictly increasing maps `φ : Fin (m + 1) → Fin (n + 1)` (without requiring
surjectivity) forces `F` to be constant on all nonempty grid words. -/
theorem strictMono_reparam_forces_const {L : ℕ} {F : NonemptyWord (PreisachGrid L) → ℝ}
    (hF : ∀ (m n : ℕ) (u : Fin (n + 1) → PreisachGrid L) (φ : Fin (m + 1) → Fin (n + 1)),
      StrictMono φ → F (NonemptyWord.ofFn (u ∘ φ)) = F (NonemptyWord.ofFn u)) :
    ∀ u v : NonemptyWord (PreisachGrid L), F u = F v := by
  have hconst : ∀ {k : ℕ} (c : Fin (k + 1)), StrictMono (fun _ : Fin 1 ↦ c) :=
    fun _ a b hab ↦ absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl _)
  have hhead : ∀ w : NonemptyWord (PreisachGrid L),
      F (NonemptyWord.singleton (w.toList.head w.nonempty)) = F w := by
    intro ⟨l, hl⟩
    let n : ℕ := l.length - 1
    have hn : l.length = n + 1 := (Nat.sub_add_cancel (List.length_pos_of_ne_nil hl)).symm
    let u : Fin (n + 1) → PreisachGrid L := fun i ↦ l[i.val]'(i.isLt.trans_eq hn.symm)
    have hwu : NonemptyWord.ofFn u = ⟨l, hl⟩ := by
      ext1; simp only [NonemptyWord.toList_ofFn]
      exact List.ext_getElem (by simp [hn]) fun _ _ _ ↦ by simp only [List.getElem_ofFn, u]
    have h0 : u 0 = l.head hl := by cases l with | nil => exact absurd rfl hl | cons _ _ => rfl
    have hsing : NonemptyWord.ofFn (u ∘ fun _ : Fin 1 ↦ (0 : Fin (n + 1))) =
        NonemptyWord.singleton (l.head hl) := by
          rw [NonemptyWord.ofFn_zero, Function.comp_apply, h0]
    rw [← hsing, ← hwu]; exact hF 0 n u (fun _ ↦ 0) (hconst 0)
  intro u v
  let w₂ : Fin 2 → PreisachGrid L :=
    fun i ↦ if i.val = 0 then u.toList.head u.nonempty else v.toList.head v.nonempty
  have hx : F (NonemptyWord.singleton (w₂ 0)) = F (NonemptyWord.ofFn w₂) := by
    simpa [NonemptyWord.ofFn_zero] using hF 0 1 w₂ (fun _ ↦ 0) (hconst 0)
  have hy : F (NonemptyWord.singleton (w₂ 1)) = F (NonemptyWord.ofFn w₂) := by
    simpa [NonemptyWord.ofFn_zero] using hF 0 1 w₂ (fun _ ↦ 1) (hconst 1)
  rw [← hhead u, ← hhead v]; exact hx.trans hy.symm

end GridAndRateIndependence

section StrictStackAndDominationBoundary

/-- Strict extremum stack invariant (Definition 3.2, lines 484–516):
$M_1 > M_2 > \cdots > M_k$, $m_1 < m_2 < \cdots < m_k$, and $M_i > m_i$ for every pair. -/
def IsStrictExtremumStack {α : Type*} [LinearOrder α] (π : List (α × α)) : Prop :=
  π.IsChain (fun p q ↦ q.1 < p.1) ∧ π.IsChain (fun p q ↦ p.2 < q.2) ∧ ∀ p ∈ π, p.2 < p.1

/-- Definitional expansion of `IsStrictExtremumStack`. -/
theorem isStrictExtremumStack_def {α : Type*} [LinearOrder α] (π : List (α × α)) :
    IsStrictExtremumStack π ↔
      π.IsChain (fun p q ↦ q.1 < p.1) ∧ π.IsChain (fun p q ↦ p.2 < q.2) ∧
        ∀ p ∈ π, p.2 < p.1 := by unfold IsStrictExtremumStack; rfl

/-- Empty pair list satisfies `IsStrictExtremumStack`. -/
@[simp]
theorem isStrictExtremumStack_nil {α : Type*} [LinearOrder α] :
    IsStrictExtremumStack ([] : List (α × α)) := by
  rw [isStrictExtremumStack_def]; exact ⟨List.isChain_nil, List.isChain_nil, by simp⟩

/-- Singleton pair `[(M, m)]` satisfies `IsStrictExtremumStack` iff `m < M`. -/
@[simp]
theorem isStrictExtremumStack_singleton {α : Type*} [LinearOrder α] (p : α × α) :
    IsStrictExtremumStack [p] ↔ p.2 < p.1 := by simp [isStrictExtremumStack_def]

private instance instIsTransFstGt {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (fun p q ↦ q.1 < p.1) := ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩

private instance instIsTransSndLt {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (fun p q ↦ p.2 < q.2) := ⟨fun _ _ _ hab hbc ↦ lt_trans hab hbc⟩

/-- In a strict extremum stack, `i < j` implies `π[j].1 < π[i].1` and `π[i].2 < π[j].2`. -/
theorem IsStrictExtremumStack.fst_gt_snd_lt_of_lt {α : Type*} [LinearOrder α]
    {π : List (α × α)} (hπ : IsStrictExtremumStack π) {i j : ℕ}
    (hij : i < j) (hj : j < π.length) :
    π[j].1 < π[i].1 ∧ π[i].2 < π[j].2 := by
  rw [isStrictExtremumStack_def] at hπ
  exact ⟨List.pairwise_iff_getElem.mp hπ.1.pairwise i j (hij.trans hj) hj hij,
    List.pairwise_iff_getElem.mp hπ.2.1.pairwise i j (hij.trans hj) hj hij⟩

/-- In any canonical `ExtremumStack`, if `i < j` then `s.pairs[j].1 < s.pairs[i].1` and
`s.pairs[i].2 < s.pairs[j].2`. -/
theorem extremumStack_fst_gt_snd_lt_of_lt {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) {i j : ℕ} (hij : i < j) (hj : j < s.pairs.length) :
    s.pairs[j].1 < s.pairs[i].1 ∧ s.pairs[i].2 < s.pairs[j].2 :=
  ⟨List.pairwise_iff_getElem.mp s.chain_fst.pairwise i j (hij.trans hj) hj hij,
    List.pairwise_iff_getElem.mp s.chain_snd.pairwise i j (hij.trans hj) hj hij⟩

/-- Extracts the strict pairs ($M_i > m_i$) from a canonical `ExtremumStack` (dropping at most
a trailing unclosed level `(x, x)`). -/
def strictPairs {α : Type*} [LinearOrder α] (s : ExtremumStack α) : List (α × α) :=
  s.pairs.filter (fun p ↦ decide (p.2 < p.1))

/-- Definitional expansion of `strictPairs`. -/
theorem strictPairs_def {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    strictPairs s = s.pairs.filter (fun p ↦ decide (p.2 < p.1)) := by unfold strictPairs; rfl

/-- Every pair in `strictPairs s` satisfies `p.2 < p.1`, decreasing maxima, and increasing
minima (Definition 3.2). -/
theorem isStrictExtremumStack_strictPairs {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    IsStrictExtremumStack (strictPairs s) := by
  rw [isStrictExtremumStack_def, strictPairs_def]
  exact ⟨(s.chain_fst.pairwise.sublist List.filter_sublist).isChain,
    (s.chain_snd.pairwise.sublist List.filter_sublist).isChain,
    fun _ hp ↦ of_decide_eq_true (List.mem_filter.mp hp).2⟩

/-- When all pairs of `s : ExtremumStack α` have `p.2 < p.1`, `strictPairs s = s.pairs`. -/
theorem strictPairs_eq_self {α : Type*} [LinearOrder α] (s : ExtremumStack α)
    (hlt : ∀ p ∈ s.pairs, p.2 < p.1) : strictPairs s = s.pairs := by
  rw [strictPairs_def]; exact List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (hlt p hp)

/-- When all pairs of `s : ExtremumStack α` have `p.2 < p.1`, `s.pairs` satisfies
`IsStrictExtremumStack`. -/
theorem isStrictExtremumStack_of_extremumStack {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (hlt : ∀ p ∈ s.pairs, p.2 < p.1) :
    IsStrictExtremumStack s.pairs := ⟨s.chain_fst, s.chain_snd, hlt⟩

private theorem length_strictPairs_le {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    (strictPairs s).length ≤ s.length := by
  rw [strictPairs_def]; exact List.length_filter_le _ _

/-- Depth bound of Definition 3.2 (`\label{def:stack}`, line 510): for any input sequence
$u : \mathrm{Fin}\,(n + 1) \to \mathcal{G}_L$, both $|\Pi_t|$ and `strictPairs` depth satisfy
$|\Pi_t| \le \lfloor t / 2 \rfloor + 1$. -/
theorem length_extremumStack_le_half_add_one {L n : ℕ}
    (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)) :
    (extremumStackTrajectory u t).length ≤ t.val / 2 + 1 ∧
      (strictPairs (extremumStackTrajectory u t)).length ≤ t.val / 2 + 1 :=
  ⟨length_extremumStackTrajectory_le u t,
    (length_strictPairs_le _).trans (length_extremumStackTrajectory_le u t)⟩

/-- Grid depth bound of Definition 3.2 (`\label{def:stack}`, line 512): on the finite grid
$\mathcal{G}_L$, both $|\Pi_t|$ and `strictPairs` depth satisfy
$|\Pi_t| \le \lceil (L + 1) / 2 \rceil = \lfloor L / 2 \rfloor + 1$. -/
theorem length_extremumStack_le_ceil_half_add_one {L n : ℕ}
    (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)) :
    (extremumStackTrajectory u t).length ≤ L / 2 + 1 ∧
      (strictPairs (extremumStackTrajectory u t)).length ≤ L / 2 + 1 :=
  have h1 := (length_extremumStackTrajectory_grid_le u t).trans (min_le_right _ _)
  ⟨h1, (length_strictPairs_le _).trans h1⟩

/-- The stack process $(\Pi_t)_{t=0}^n$ of an input sequence $u : \mathrm{Fin}\,(n + 1) \to \alpha$
(Definition 3.3). -/
def stackProcess {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    Fin (n + 1) → ExtremumStack α := extremumStackTrajectory u

/-- Definitional expansion of `stackProcess`. -/
theorem stackProcess_def {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    stackProcess u = extremumStackTrajectory u := by unfold stackProcess; rfl

/-- Initial stack of `stackProcess u` at time `0`. -/
@[simp]
theorem stackProcess_zero {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    stackProcess u 0 = ExtremumStack.singleton (u 0) := extremumStackTrajectory_zero u

/-- Inductive transition of `stackProcess u` at step `t.succ`. -/
@[simp]
theorem stackProcess_succ {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) (t : Fin n) :
    stackProcess u t.succ = (stackProcess u t.castSucc).step (u t.succ) :=
  extremumStackTrajectory_succ u t

/-- Final stack of `stackProcess u` at `Fin.last n`. -/
@[simp]
theorem stackProcess_last {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    stackProcess u (Fin.last n) = extremumStack (NonemptyWord.ofFn u) :=
  extremumStackTrajectory_last u

/-- Current level at time `t` of `stackProcess u` recovers `u t`. -/
@[simp]
theorem currentLevel_stackProcess {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) (t : Fin (n + 1)) :
    (stackProcess u t).currentLevel = u t := currentLevel_extremumStackTrajectory u t

/-- The full stack process `stackProcess u` uniquely determines the entire input trajectory `u`. -/
theorem stackProcess_determines_input {α : Type*} [LinearOrder α] {n : ℕ}
    {u v : Fin (n + 1) → α} (h : stackProcess u = stackProcess v) : u = v :=
  funext fun t ↦ by rw [← currentLevel_stackProcess u t, h, currentLevel_stackProcess v t]

/-- Domination boundary index $i^* = \min\{i : M_i < u\}$ (Theorem 7.8 `\label{thm:binsearch}`;
Definition 7.10 `\label{def:ftree}`): length of the longest prefix satisfying $u \le M_i$. -/
def domBoundary {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) : ℕ :=
  (π.takeWhile (fun p ↦ decide (u ≤ p.1))).length

/-- Definitional expansion of `domBoundary`. -/
theorem domBoundary_def {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    domBoundary π u = (π.takeWhile (fun p ↦ decide (u ≤ p.1))).length := by unfold domBoundary; rfl

/-- Strict-comparison wiping boundary `(π.takeWhile (fun p ↦ decide (u < p.1))).length`
matching `ExtremumStack.stepWithOps` on upward moves. -/
def wipeBoundary {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) : ℕ :=
  (π.takeWhile (fun p ↦ decide (u < p.1))).length

/-- Definitional expansion of `wipeBoundary`. -/
theorem wipeBoundary_def {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    wipeBoundary π u = (π.takeWhile (fun p ↦ decide (u < p.1))).length := by
  unfold wipeBoundary; rfl

/-- Surviving prefix after wiping pairs dominated by `u`. -/
def survivingPrefix {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) : List (α × α) :=
  π.take (domBoundary π u)

/-- Definitional expansion of `survivingPrefix`. -/
theorem survivingPrefix_def {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    survivingPrefix π u = π.take (domBoundary π u) := by unfold survivingPrefix; rfl

/-- Number of dominated pairs wiped by `u` under strict domination `M_i < u`. -/
def wipedPairCount {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) : ℕ :=
  π.length - domBoundary π u

/-- Definitional expansion of `wipedPairCount`. -/
theorem wipedPairCount_def {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    wipedPairCount π u = π.length - domBoundary π u := by unfold wipedPairCount; rfl

/-- `domBoundary π u ≤ π.length`. -/
theorem domBoundary_le_length {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    domBoundary π u ≤ π.length := by
  rw [domBoundary_def]; exact (List.takeWhile_prefix _).length_le

/-- `survivingPrefix π u` and `wipedPairCount π u` partition `π.length`. -/
theorem length_survivingPrefix_add_wipedPairCount {α : Type*} [LinearOrder α]
    (π : List (α × α)) (u : α) :
    (survivingPrefix π u).length + wipedPairCount π u = π.length := by
  simp [survivingPrefix_def, wipedPairCount_def, domBoundary_le_length π u]

/-- `domBoundary` and `wipeBoundary` coincide whenever no pair has `p.1 = u`. -/
theorem domBoundary_eq_wipeBoundary {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α)
    (hne : ∀ p ∈ π, p.1 ≠ u) :
    domBoundary π u = wipeBoundary π u := by
  induction π with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.1 ≠ u := hne p List.mem_cons_self
    have hrec := ih fun q hq ↦ hne q (List.mem_cons_of_mem p hq)
    rw [domBoundary_def, wipeBoundary_def] at hrec ⊢
    simp only [List.takeWhile_cons]
    have heqv : decide (u ≤ p.1) = decide (u < p.1) := by
      rcases lt_trichotomy u p.1 with hlt | heq | hgt
      · simp [hlt, hlt.le]
      · exact absurd heq.symm hp
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
    rw [heqv]; split_ifs <;> simp [hrec]

/-- When all maxima are strictly below `u`, `domBoundary π u = 0` and
`wipedPairCount π u = π.length`. -/
theorem domBoundary_eq_zero_of_forall_lt {α : Type*} [LinearOrder α] {π : List (α × α)} {u : α}
    (hu : ∀ p ∈ π, p.1 < u) :
    domBoundary π u = 0 ∧ wipedPairCount π u = π.length := by
  cases π with
  | nil => simp [domBoundary_def, wipedPairCount_def]
  | cons p ps =>
    have hd : domBoundary (p :: ps) u = 0 := by
      simp [domBoundary_def, not_le.mpr (hu p List.mem_cons_self)]
    exact ⟨hd, by simp [wipedPairCount_def, hd]⟩

/-- Monotonicity equivalence on any decreasing-first-coordinate chain:
`domBoundary π u ≤ i ↔ π[i].1 < u`. -/
theorem domBoundary_le_iff_fst_lt {α : Type*} [LinearOrder α]
    {π : List (α × α)} (hchain : π.IsChain (fun p q ↦ q.1 < p.1)) (u : α)
    {i : ℕ} (hi : i < π.length) :
    domBoundary π u ≤ i ↔ π[i].1 < u := by
  induction π generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    by_cases hpu : u ≤ p.1
    · have htake : (p :: ps).takeWhile (fun q ↦ decide (u ≤ q.1)) =
          p :: ps.takeWhile (fun q ↦ decide (u ≤ q.1)) := by simp [hpu]
      cases i with
      | zero => simp [domBoundary_def, htake, not_lt.mpr hpu]
      | succ j =>
        have hd : domBoundary (p :: ps) u = domBoundary ps u + 1 := by simp [domBoundary_def, htake]
        rw [hd, Nat.succ_le_succ_iff]
        exact ih hchain.tail (by simpa using hi)
    · have hd : domBoundary (p :: ps) u = 0 := by simp [domBoundary_def, hpu]
      rw [hd]
      refine ⟨fun _ ↦ ?_, fun _ ↦ Nat.zero_le _⟩
      cases i with
      | zero => exact lt_of_not_ge hpu
      | succ j =>
        have hp_gt : (p :: ps)[j + 1].1 < p.1 :=
          List.pairwise_iff_getElem.mp hchain.pairwise 0 (j + 1)
            (Nat.zero_lt_succ _) hi (Nat.zero_lt_succ _)
        exact hp_gt.trans (lt_of_not_ge hpu)

end StrictStackAndDominationBoundary

section BinaryEncodingAndRMinimality

/-- Self-delimiting binary encoding of a pair of natural numbers `(M, m)`. -/
def encodeNatPair (p : ℕ × ℕ) : List Bool := pairStrings (natAsString p.1) (natAsString p.2)

/-- Definitional expansion of `encodeNatPair`. -/
theorem encodeNatPair_def (p : ℕ × ℕ) :
    encodeNatPair p = pairStrings (natAsString p.1) (natAsString p.2) := by
  unfold encodeNatPair; rfl

/-- `encodeNatPair` is injective. -/
theorem encodeNatPair_injective : Function.Injective encodeNatPair := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [encodeNatPair, pairStrings_inj, natAsString_inj] at h
  exact Prod.ext h.1 h.2

/-- `encodeNatPair` equality characterization. -/
@[simp, grind =]
theorem encodeNatPair_inj {p q : ℕ × ℕ} : encodeNatPair p = encodeNatPair q ↔ p = q :=
  encodeNatPair_injective.eq_iff

/-- `encodeNatPair` is primitive recursive. -/
theorem primrec_encodeNatPair : Primrec encodeNatPair :=
  primrec_pairStrings.comp
    (Primrec.pair (primrec_natAsString.comp Primrec.fst) (primrec_natAsString.comp Primrec.snd))

/-- Canonical binary encoding of a grid pair `(M, m) : PreisachGrid L × PreisachGrid L`. -/
def encodeGridPair (L : ℕ) (p : PreisachGrid L × PreisachGrid L) : List Bool :=
  encodeNatPair (p.1.index, p.2.index)

/-- Definitional expansion of `encodeGridPair`. -/
theorem encodeGridPair_def (L : ℕ) (p : PreisachGrid L × PreisachGrid L) :
    encodeGridPair L p = encodeNatPair (p.1.index, p.2.index) := by unfold encodeGridPair; rfl

/-- `encodeGridPair L` is injective. -/
theorem encodeGridPair_injective (L : ℕ) : Function.Injective (encodeGridPair L) := by
  intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ h
  simp only [encodeGridPair, encodeNatPair_inj, Prod.mk.injEq] at h
  exact Prod.ext (PreisachGrid.ext h.1) (PreisachGrid.ext h.2)

/-- `encodeGridPair` equality characterization. -/
@[simp, grind =]
theorem encodeGridPair_inj (L : ℕ) {p q : PreisachGrid L × PreisachGrid L} :
    encodeGridPair L p = encodeGridPair L q ↔ p = q :=
  (encodeGridPair_injective L).eq_iff

private theorem primrec_gridIndex (L : ℕ) : Primrec (fun x : PreisachGrid L ↦ x.index) :=
  Primrec.encode.of_eq fun _ ↦ rfl

/-- `encodeGridPair L` is primitive recursive. -/
theorem primrec_encodeGridPair (L : ℕ) : Primrec (encodeGridPair L) :=
  primrec_encodeNatPair.comp
    (Primrec.pair ((primrec_gridIndex L).comp Primrec.fst) ((primrec_gridIndex L).comp Primrec.snd))

/-- Canonical prefix-free binary encoding of `List (PreisachGrid L × PreisachGrid L)`. -/
def encodeGridPairList (L : ℕ) (π : List (PreisachGrid L × PreisachGrid L)) : List Bool :=
  π.foldr (fun p acc ↦ pairStrings (encodeGridPair L p) acc) []

/-- Definitional expansion of `encodeGridPairList`. -/
theorem encodeGridPairList_def (L : ℕ) (π : List (PreisachGrid L × PreisachGrid L)) :
    encodeGridPairList L π = π.foldr (fun p acc ↦ pairStrings (encodeGridPair L p) acc) [] := by
  unfold encodeGridPairList; rfl

/-- `encodeGridPairList L` on `[]` is `[]`. -/
@[simp, grind =]
theorem encodeGridPairList_nil (L : ℕ) : encodeGridPairList L [] = [] := by
  unfold encodeGridPairList; rfl

/-- `encodeGridPairList L` on `p :: π` pairs `encodeGridPair L p` with `encodeGridPairList L π`. -/
@[simp, grind =]
theorem encodeGridPairList_cons (L : ℕ) (p : PreisachGrid L × PreisachGrid L)
    (π : List (PreisachGrid L × PreisachGrid L)) :
    encodeGridPairList L (p :: π) = pairStrings (encodeGridPair L p) (encodeGridPairList L π) := by
  unfold encodeGridPairList; rfl

/-- `encodeGridPairList L` is injective. -/
theorem encodeGridPairList_injective (L : ℕ) : Function.Injective (encodeGridPairList L) := by
  intro π₁
  induction π₁ with
  | nil =>
    intro π₂ h; cases π₂ with
    | nil => rfl
    | cons _ _ =>
      have hlen := congr_arg List.length h
      simp [encodeGridPairList_cons, length_pairStrings] at hlen
  | cons p₁ π₁' ih =>
    intro π₂ h; cases π₂ with
    | nil =>
      have hlen := congr_arg List.length h
      simp [encodeGridPairList_cons, length_pairStrings] at hlen
    | cons p₂ π₂' =>
      simp only [encodeGridPairList_cons, pairStrings_inj, encodeGridPair_inj] at h
      rcases h with ⟨rfl, htail⟩; rw [ih htail]

/-- `encodeGridPairList L` is primitive recursive. -/
theorem primrec_encodeGridPairList (L : ℕ) : Primrec (encodeGridPairList L) :=
  Primrec.list_foldr Primrec.id (Primrec.const [])
    (primrec_pairStrings.comp
      (Primrec.pair ((primrec_encodeGridPair L).comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).to₂

/-- `encodeGridPairList L` is computable. -/
theorem computable_encodeGridPairList (L : ℕ) : Computable (encodeGridPairList L) :=
  (primrec_encodeGridPairList L).to_comp

/-- Canonical binary encoding of a `ExtremumStack (PreisachGrid L)`. -/
def encodeGridStack (L : ℕ) (s : ExtremumStack (PreisachGrid L)) : List Bool :=
  encodeGridPairList L s.pairs

/-- Definitional expansion of `encodeGridStack`. -/
theorem encodeGridStack_def (L : ℕ) (s : ExtremumStack (PreisachGrid L)) :
    encodeGridStack L s = encodeGridPairList L s.pairs := by unfold encodeGridStack; rfl

/-- `encodeGridStack L` is injective on `ExtremumStack (PreisachGrid L)`. -/
theorem encodeGridStack_injective (L : ℕ) : Function.Injective (encodeGridStack L) :=
  fun _ _ h ↦ ExtremumStack.ext (encodeGridPairList_injective L h)

/-- Definition 7.1 (`\label{def:repr}`, lines 1104–1113): an online representation
`S : NonemptyWord (PreisachGrid L) → σ` with binary encoding `enc : σ → List Bool` is an
*$\mathcal{R}$-minimal representation* if:
1. (`computable_decode`) `encodeGridStack L (extremumStack u)` is computably recoverable from
   `enc (S u)` (so every computable $F \in \mathcal{R}_{\mathrm{wip}}$ is computable from $S_n$),
   and
2. (`kolmogorov_le`) `prefixComplexity (enc (S u))` is bounded by
   `prefixComplexity (encodeGridStack L (extremumStack u)) + C` uniformly in `u`. -/
structure IsRMinimalRepr (L : ℕ) {σ : Type*}
    (S : NonemptyWord (PreisachGrid L) → σ) (enc : σ → List Bool) : Prop where
  /-- Computable decoding of the canonical stack encoding from `enc (S u)`. -/
  computable_decode : ∃ dec : List Bool → List Bool, Computable dec ∧
    ∀ u : NonemptyWord (PreisachGrid L), dec (enc (S u)) = encodeGridStack L (extremumStack u)
  /-- Prefix Kolmogorov minimality bound `K(S_n) ≤ K(Π_n) + O(1)`. -/
  kolmogorov_le : ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
    prefixComplexity (enc (S u)) ≤ prefixComplexity (encodeGridStack L (extremumStack u)) + C

/-- Characterization of `IsRMinimalRepr`. -/
theorem isRMinimalRepr_iff (L : ℕ) {σ : Type*}
    (S : NonemptyWord (PreisachGrid L) → σ) (enc : σ → List Bool) :
    IsRMinimalRepr L S enc ↔
      (∃ dec : List Bool → List Bool, Computable dec ∧
        ∀ u : NonemptyWord (PreisachGrid L),
          dec (enc (S u)) = encodeGridStack L (extremumStack u)) ∧
        ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
          prefixComplexity (enc (S u)) ≤
            prefixComplexity (encodeGridStack L (extremumStack u)) + C :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Sufficiency derived from `computable_decode`: equal states yield equal stacks. -/
theorem IsRMinimalRepr.sufficient {L : ℕ} {σ : Type*}
    {S : NonemptyWord (PreisachGrid L) → σ} {enc : σ → List Bool}
    (hS : IsRMinimalRepr L S enc) {u v : NonemptyWord (PreisachGrid L)} (huv : S u = S v) :
    extremumStack u = extremumStack v := by
  obtain ⟨dec, _, hdec⟩ := hS.computable_decode
  exact encodeGridStack_injective L (by rw [← hdec u, ← hdec v, huv])

/-- Lower bound $K(\Pi_n) \le K(S_n) + O(1)$ derived from `computable_decode`. -/
theorem IsRMinimalRepr.kolmogorov_ge {L : ℕ} {σ : Type*}
    {S : NonemptyWord (PreisachGrid L) → σ} {enc : σ → List Bool}
    (hS : IsRMinimalRepr L S enc) :
    ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
      prefixComplexity (encodeGridStack L (extremumStack u)) ≤
        prefixComplexity (enc (S u)) + C := by
  obtain ⟨dec, hc, hdec⟩ := hS.computable_decode
  obtain ⟨C, hC⟩ := prefixComplexity_map_le hc
  exact ⟨C, fun u ↦ by rw [← hdec u]; exact hC (enc (S u))⟩

/-- Two-sided Kolmogorov complexity equivalence $K(S_n) = K(\Pi_n) \pm O(1)$ for any
`IsRMinimalRepr`. -/
theorem IsRMinimalRepr.kolmogorov_equiv {L : ℕ} {σ : Type*}
    {S : NonemptyWord (PreisachGrid L) → σ} {enc : σ → List Bool}
    (hS : IsRMinimalRepr L S enc) :
    ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
      prefixComplexity (enc (S u)) ≤
          prefixComplexity (encodeGridStack L (extremumStack u)) + C ∧
        prefixComplexity (encodeGridStack L (extremumStack u)) ≤
          prefixComplexity (enc (S u)) + C := by
  obtain ⟨C₁, hC₁⟩ := hS.kolmogorov_le
  obtain ⟨C₂, hC₂⟩ := hS.kolmogorov_ge
  exact ⟨max C₁ C₂, fun u ↦ ⟨(hC₁ u).trans (Nat.add_le_add_left (le_max_left C₁ C₂) _),
    (hC₂ u).trans (Nat.add_le_add_left (le_max_right C₁ C₂) _)⟩⟩

/-- Every stack-factorizable functional takes equal values on inputs mapped to equal states under
any `IsRMinimalRepr`. -/
theorem IsRMinimalRepr.stackFactorizable_eq_of_eq {L : ℕ} {σ : Type*}
    {S : NonemptyWord (PreisachGrid L) → σ} {enc : σ → List Bool}
    (hS : IsRMinimalRepr L S enc) {F : NonemptyWord (PreisachGrid L) → ℝ}
    (hF : IsStackFactorizable F) {u v : NonemptyWord (PreisachGrid L)} (huv : S u = S v) :
    F u = F v :=
  hF u v (hS.sufficient huv)

/-- The canonical stack `extremumStack` is itself an $\mathcal{R}$-minimal representation with
additive constant `0`. -/
theorem isRMinimalRepr_canonical (L : ℕ) :
    IsRMinimalRepr L (extremumStack (α := PreisachGrid L)) (encodeGridStack L) :=
  ⟨⟨id, Computable.id, fun _ ↦ rfl⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- Any online representation `S u = toState (extremumStack u)` equipped with computable binary
encoding converters `conv` and `invConv` is $\mathcal{R}$-minimal. -/
theorem isRMinimalRepr_of_computable_equiv {L : ℕ} {σ : Type*}
    {toState : ExtremumStack (PreisachGrid L) → σ}
    {enc : σ → List Bool} {conv invConv : List Bool → List Bool}
    (hConv : Computable conv) (hInvConv : Computable invConv)
    (hEnc : ∀ s, enc (toState s) = conv (encodeGridStack L s))
    (hInvEnc : ∀ s, encodeGridStack L s = invConv (enc (toState s))) :
    IsRMinimalRepr L (fun u ↦ toState (extremumStack u)) enc := by
  refine ⟨⟨invConv, hInvConv, fun u ↦ (hInvEnc (extremumStack u)).symm⟩, ?_⟩
  obtain ⟨C, hC⟩ := prefixComplexity_map_le hConv
  exact ⟨C, fun u ↦ by rw [hEnc (extremumStack u)]; exact hC (encodeGridStack L (extremumStack u))⟩

/-- Two-sided prefix Kolmogorov complexity invariance $K(S_n) = K(\Pi_n) \pm O(1)$ under
computable interconvertibility between binary encodings. -/
theorem prefixComplexity_equiv_of_computable {L : ℕ} {σ : Type*}
    {toState : ExtremumStack (PreisachGrid L) → σ} {enc : σ → List Bool}
    {conv invConv : List Bool → List Bool}
    (hConv : Computable conv) (hInvConv : Computable invConv)
    (hEnc : ∀ s, enc (toState s) = conv (encodeGridStack L s))
    (hInvEnc : ∀ s, encodeGridStack L s = invConv (enc (toState s))) :
    ∃ C : ℕ, ∀ u : NonemptyWord (PreisachGrid L),
      prefixComplexity (enc (toState (extremumStack u))) ≤
          prefixComplexity (encodeGridStack L (extremumStack u)) + C ∧
        prefixComplexity (encodeGridStack L (extremumStack u)) ≤
          prefixComplexity (enc (toState (extremumStack u))) + C :=
  (isRMinimalRepr_of_computable_equiv hConv hInvConv hEnc hInvEnc).kolmogorov_equiv

end BinaryEncodingAndRMinimality

section CompactAndOnlineAlgorithm

/-- A pair at index `i` in `π` is a *dead pair* (Definition 7.2) if a newer
entry at `j > i` dominates its maximum (`π[i].1 ≤ π[j].1`) or minimum (`π[j].2 ≤ π[i].2`). -/
def IsDeadPairAt {α : Type*} [LinearOrder α] (π : List (α × α)) (i : ℕ) : Prop :=
  ∃ j : ℕ, i < j ∧ ∃ (hi : i < π.length) (hj : j < π.length),
    (π[i]'hi).1 ≤ (π[j]'hj).1 ∨ (π[j]'hj).2 ≤ (π[i]'hi).2

/-- Definitional expansion of `IsDeadPairAt`. -/
theorem isDeadPairAt_def {α : Type*} [LinearOrder α] (π : List (α × α)) (i : ℕ) :
    IsDeadPairAt π i ↔
      ∃ j : ℕ, i < j ∧ ∃ (hi : i < π.length) (hj : j < π.length),
        (π[i]'hi).1 ≤ (π[j]'hj).1 ∨ (π[j]'hj).2 ≤ (π[i]'hi).2 := Iff.rfl

/-- A pair list `π` is *compact* (Definition 7.2) if it contains no dead
pairs. -/
def IsCompactPairs {α : Type*} [LinearOrder α] (π : List (α × α)) : Prop :=
  ∀ i : ℕ, ¬ IsDeadPairAt π i

/-- Definitional expansion of `IsCompactPairs`. -/
theorem isCompactPairs_def {α : Type*} [LinearOrder α] (π : List (α × α)) :
    IsCompactPairs π ↔ ∀ i : ℕ, ¬ IsDeadPairAt π i := Iff.rfl

/-- Every canonical `ExtremumStack α` has a compact pair list. -/
theorem isCompactPairs_of_extremumStack {α : Type*} [LinearOrder α] (s : ExtremumStack α) :
    IsCompactPairs s.pairs := by
  rintro i ⟨j, hij, hi, hj, hdom | hdom⟩
  · exact not_lt_of_ge hdom (extremumStack_fst_gt_snd_lt_of_lt s hij hj).1
  · exact not_lt_of_ge hdom (extremumStack_fst_gt_snd_lt_of_lt s hij hj).2

/-- Non-compact tagged relay stack carrier (Definition 7.2) storing pairs
together with active (`true`) / inactive-dead (`false`) flags. -/
abbrev TaggedRelayStack (α : Type*) : Type _ := List ((α × α) × Bool)

/-- Active pairs extracted from a `TaggedRelayStack`. -/
def activePairs {α : Type*} (S : TaggedRelayStack α) : List (α × α) :=
  (S.filter Prod.snd).map Prod.fst

/-- Definitional expansion of `activePairs`. -/
theorem activePairs_def {α : Type*} (S : TaggedRelayStack α) :
    activePairs S = (S.filter Prod.snd).map Prod.fst := by unfold activePairs; rfl

/-- `activePairs` on `[]` is `[]`. -/
@[simp, grind =]
theorem activePairs_nil {α : Type*} : activePairs ([] : TaggedRelayStack α) = [] := by
  unfold activePairs; rfl

/-- `activePairs` retains `(p, true)`. -/
@[simp, grind =]
theorem activePairs_cons_true {α : Type*} (p : α × α) (S : TaggedRelayStack α) :
    activePairs ((p, true) :: S) = p :: activePairs S := by unfold activePairs; rfl

/-- `activePairs` drops `(p, false)`. -/
@[simp, grind =]
theorem activePairs_cons_false {α : Type*} (p : α × α) (S : TaggedRelayStack α) :
    activePairs ((p, false) :: S) = activePairs S := by unfold activePairs; rfl

/-- Number of inactive (dead) pairs retained in a `TaggedRelayStack`. -/
def deadPairCount {α : Type*} (S : TaggedRelayStack α) : ℕ := (S.filter (fun e ↦ !e.2)).length

/-- Definitional expansion of `deadPairCount`. -/
theorem deadPairCount_def {α : Type*} (S : TaggedRelayStack α) :
    deadPairCount S = (S.filter (fun e ↦ !e.2)).length := by unfold deadPairCount; rfl

/-- `deadPairCount` on `[]` is `0`. -/
@[simp, grind =]
theorem deadPairCount_nil {α : Type*} : deadPairCount ([] : TaggedRelayStack α) = 0 := by
  unfold deadPairCount; rfl

/-- An active entry `(p, true)` does not increment `deadPairCount`. -/
@[simp, grind =]
theorem deadPairCount_cons_true {α : Type*} (p : α × α) (S : TaggedRelayStack α) :
    deadPairCount ((p, true) :: S) = deadPairCount S := by unfold deadPairCount; rfl

/-- An inactive entry `(p, false)` increments `deadPairCount` by `1`. -/
@[simp, grind =]
theorem deadPairCount_cons_false {α : Type*} (p : α × α) (S : TaggedRelayStack α) :
    deadPairCount ((p, false) :: S) = deadPairCount S + 1 := by unfold deadPairCount; rfl

/-- A tagged relay stack is *compact* if it retains zero inactive/dead pairs. -/
def IsCompactTagged {α : Type*} (S : TaggedRelayStack α) : Prop := deadPairCount S = 0

/-- Characterization of `IsCompactTagged`. -/
theorem isCompactTagged_def {α : Type*} (S : TaggedRelayStack α) :
    IsCompactTagged S ↔ deadPairCount S = 0 := Iff.rfl

/-- Total length decomposition `S.length = (activePairs S).length + deadPairCount S`. -/
theorem length_taggedRelayStack_eq_active_add_dead {α : Type*} (S : TaggedRelayStack α) :
    S.length = (activePairs S).length + deadPairCount S := by
  induction S with
  | nil => rfl
  | cons e S' ih => rcases e with ⟨p, _ | _⟩ <;> simp [ih] <;> omega

/-- Embedding a pair list `π` with all `true` flags produces a compact tagged stack. -/
theorem isCompactTagged_of_canonical {α : Type*} (π : List (α × α)) :
    IsCompactTagged (π.map (·, true)) := by
  induction π with | nil => rfl | cons _ _ ih => exact ih

/-- `activePairs` of `π.map (·, true)` equals `π`. -/
@[simp, grind =]
theorem activePairs_of_canonical {α : Type*} (π : List (α × α)) :
    activePairs (π.map (·, true)) = π := by
  induction π with | nil => rfl | cons _ _ ih => simp [ih]

/-- `deadPairCount` of `π.map (·, true)` equals `0`. -/
@[simp, grind =]
theorem deadPairCount_of_canonical {α : Type*} (π : List (α × α)) :
    deadPairCount (π.map (·, true)) = 0 := isCompactTagged_of_canonical π

/-- Injectively binary-encoding a `TaggedRelayStack (PreisachGrid L)`. -/
def encodeTaggedGridStack (L : ℕ) (S : TaggedRelayStack (PreisachGrid L)) : List Bool :=
  S.foldr (fun e acc ↦ pairStrings (pairStrings (encodeGridPair L e.1) [e.2]) acc) []

/-- Definitional expansion of `encodeTaggedGridStack`. -/
theorem encodeTaggedGridStack_def (L : ℕ) (S : TaggedRelayStack (PreisachGrid L)) :
    encodeTaggedGridStack L S =
      S.foldr (fun e acc ↦ pairStrings (pairStrings (encodeGridPair L e.1) [e.2]) acc) [] := by
  unfold encodeTaggedGridStack; rfl

/-- `encodeTaggedGridStack L [] = []`. -/
@[simp, grind =]
theorem encodeTaggedGridStack_nil (L : ℕ) : encodeTaggedGridStack L [] = [] := by
  unfold encodeTaggedGridStack; rfl

/-- `encodeTaggedGridStack L` cons unfolding. -/
@[simp, grind =]
theorem encodeTaggedGridStack_cons (L : ℕ) (e : (PreisachGrid L × PreisachGrid L) × Bool)
    (S : TaggedRelayStack (PreisachGrid L)) :
    encodeTaggedGridStack L (e :: S) =
      pairStrings (pairStrings (encodeGridPair L e.1) [e.2]) (encodeTaggedGridStack L S) := by
  unfold encodeTaggedGridStack; rfl

/-- `encodeTaggedGridStack L` is injective. -/
theorem encodeTaggedGridStack_injective (L : ℕ) :
    Function.Injective (encodeTaggedGridStack L) := by
  intro S₁
  induction S₁ with
  | nil =>
    intro S₂ h; cases S₂ with
    | nil => rfl
    | cons _ _ =>
      have hlen := congr_arg List.length h
      simp [encodeTaggedGridStack_cons, length_pairStrings] at hlen
  | cons e₁ S₁' ih =>
    intro S₂ h; cases S₂ with
    | nil =>
      have hlen := congr_arg List.length h
      simp [encodeTaggedGridStack_cons, length_pairStrings] at hlen
    | cons e₂ S₂' =>
      simp only [encodeTaggedGridStack_cons, pairStrings_inj, encodeGridPair_inj,
        List.cons.injEq, and_true] at h
      rcases h with ⟨⟨hpair, hflag⟩, htail⟩
      have he : e₁ = e₂ := Prod.ext hpair hflag; subst he; rw [ih htail]

/-- Deterministic online algorithm maintaining a compact, exact $\mathcal{R}$-minimal
representation over $\mathcal{G}_L$ (`\label{def:repr}`, Theorem 7.4
`\label{thm:lower}`). -/
structure DeterministicOnlineCompactRepr (L : ℕ) where
  /-- Internal algorithm state space. -/
  State : Type
  /-- Initial state after observing `u₀ : PreisachGrid L`. -/
  init : PreisachGrid L → State
  /-- Deterministic transition on sample `u : PreisachGrid L`. -/
  step : State → PreisachGrid L → State
  /-- Prefix-free state encoding into binary strings. -/
  enc : State → List Bool
  /-- Tagged relay pairs (active and dead) stored in a state. -/
  stored : State → TaggedRelayStack (PreisachGrid L)
  /-- Compactness: zero dead pairs are retained in `stored` on reachable states. -/
  compact_dead : ∀ w : NonemptyWord (PreisachGrid L),
    IsCompactTagged (stored (w.toList.tail.foldl step (init (w.toList.head w.nonempty))))
  /-- Exactness of active relay set: active pairs coincide with `(extremumStack w).pairs`. -/
  exact_active : ∀ w : NonemptyWord (PreisachGrid L),
    (activePairs
      (stored (w.toList.tail.foldl step (init (w.toList.head w.nonempty))))).toFinset =
      (extremumStack w).pairs.toFinset
  /-- $\mathcal{R}$-minimality of the online state representation. -/
  rMinimal : IsRMinimalRepr L
    (fun w ↦ w.toList.tail.foldl step (init (w.toList.head w.nonempty))) enc

/-- Online execution of a `DeterministicOnlineCompactRepr` on a nonempty input word `w`. -/
def DeterministicOnlineCompactRepr.run {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) : A.State :=
  w.toList.tail.foldl A.step (A.init (w.toList.head w.nonempty))

/-- Definitional expansion of `DeterministicOnlineCompactRepr.run`. -/
theorem DeterministicOnlineCompactRepr.run_def {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) :
    A.run w = w.toList.tail.foldl A.step (A.init (w.toList.head w.nonempty)) := by
  unfold DeterministicOnlineCompactRepr.run; rfl

/-- Logical set of active extremum pairs represented by state `s` of `A`. -/
def DeterministicOnlineCompactRepr.activeSet {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (s : A.State) : Finset (PreisachGrid L × PreisachGrid L) := (activePairs (A.stored s)).toFinset

/-- Definitional expansion of `DeterministicOnlineCompactRepr.activeSet`. -/
theorem DeterministicOnlineCompactRepr.activeSet_def {L : ℕ}
    (A : DeterministicOnlineCompactRepr L) (s : A.State) :
    A.activeSet s = (activePairs (A.stored s)).toFinset := by
  unfold DeterministicOnlineCompactRepr.activeSet; rfl

/-- Number of inactive (dead) pairs stored in state `s` of `A`. -/
def DeterministicOnlineCompactRepr.deadCount {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (s : A.State) : ℕ := deadPairCount (A.stored s)

/-- Definitional expansion of `DeterministicOnlineCompactRepr.deadCount`. -/
theorem DeterministicOnlineCompactRepr.deadCount_def {L : ℕ}
    (A : DeterministicOnlineCompactRepr L) (s : A.State) :
    A.deadCount s = deadPairCount (A.stored s) := by
  unfold DeterministicOnlineCompactRepr.deadCount; rfl

/-- On every reachable state `A.run w`, the dead-pair count equals `0`. -/
@[simp, grind =]
theorem DeterministicOnlineCompactRepr.deadCount_run_eq_zero {L : ℕ}
    (A : DeterministicOnlineCompactRepr L) (w : NonemptyWord (PreisachGrid L)) :
    A.deadCount (A.run w) = 0 := A.compact_dead w

/-- On every reachable state `A.run w`, `A.activeSet` equals `(extremumStack w).pairs.toFinset`. -/
@[simp, grind =]
theorem DeterministicOnlineCompactRepr.activeSet_run_eq {L : ℕ}
    (A : DeterministicOnlineCompactRepr L) (w : NonemptyWord (PreisachGrid L)) :
    A.activeSet (A.run w) = (extremumStack w).pairs.toFinset := A.exact_active w

/-- On every reachable state `A.run w`, `(A.stored (A.run w)).length` equals
`(activePairs (A.stored (A.run w))).length`. -/
theorem DeterministicOnlineCompactRepr.stored_length_eq {L : ℕ}
    (A : DeterministicOnlineCompactRepr L) (w : NonemptyWord (PreisachGrid L)) :
    (A.stored (A.run w)).length = (activePairs (A.stored (A.run w))).length := by
  have h := length_taggedRelayStack_eq_active_add_dead (A.stored (A.run w))
  have hd : deadPairCount (A.stored (A.run w)) = 0 := A.compact_dead w; omega

/-- Step relation `A.run (w.snoc x) = A.step (A.run w) x`. -/
theorem DeterministicOnlineCompactRepr.run_snoc {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (x : PreisachGrid L) :
    A.run (w.snoc x) = A.step (A.run w) x := by
  rcases w with ⟨l, hl⟩; cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => simp [DeterministicOnlineCompactRepr.run, NonemptyWord.snoc_def]

/-- Canonical `DeterministicOnlineCompactRepr L` instantiated on `Dynamics.ExtremumStack`,
establishing non-vacuity of the interface. -/
def canonicalOnlineAlgo (L : ℕ) : DeterministicOnlineCompactRepr L where
  State := ExtremumStack (PreisachGrid L)
  init := ExtremumStack.singleton
  step := ExtremumStack.step
  enc := encodeGridStack L
  stored s := s.pairs.map (·, true)
  compact_dead _ := isCompactTagged_of_canonical _
  exact_active w := by rw [activePairs_of_canonical, ← extremumStack_eq_foldl w]
  rMinimal := ⟨⟨id, Computable.id, fun u ↦ by rw [id_eq, ← extremumStack_eq_foldl u]⟩,
    ⟨0, fun u ↦ by rw [← extremumStack_eq_foldl u]; exact Nat.le_refl _⟩⟩

/-- Non-vacuity witness: `canonicalOnlineAlgo L` inhabits `DeterministicOnlineCompactRepr L` for
every resolution `L : ℕ`. -/
theorem exists_deterministicOnlineCompactRepr (L : ℕ) :
    Nonempty (DeterministicOnlineCompactRepr L) := ⟨canonicalOnlineAlgo L⟩

/-- General compact deterministic online algorithm maintaining the exact active extremum stack
pairs over any linearly ordered value domain `α` (Section 7.1). -/
structure OnlineCompactAlgo.{u} (α : Type u) [LinearOrder α] where
  /-- Internal algorithm state space. -/
  State : Type u
  /-- Initial state after observing `u₀ : α`. -/
  init : α → State
  /-- Deterministic transition on sample `u : α`. -/
  step : State → α → State
  /-- Tagged relay pairs (active and dead) stored in a state. -/
  stored : State → TaggedRelayStack α
  /-- Compactness: zero dead pairs are retained in `stored` on reachable states. -/
  compact_dead : ∀ w : NonemptyWord α,
    IsCompactTagged (stored (w.toList.tail.foldl step (init (w.toList.head w.nonempty))))
  /-- Exactness of active relay set: active pairs coincide with `(extremumStack w).pairs`. -/
  exact_active : ∀ w : NonemptyWord α,
    (activePairs
      (stored (w.toList.tail.foldl step (init (w.toList.head w.nonempty))))).toFinset =
      (extremumStack w).pairs.toFinset

/-- Online execution of an `OnlineCompactAlgo` on a nonempty input word `w`. -/
def OnlineCompactAlgo.run {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) : A.State :=
  w.toList.tail.foldl A.step (A.init (w.toList.head w.nonempty))

/-- Definitional expansion of `OnlineCompactAlgo.run`. -/
theorem OnlineCompactAlgo.run_def {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) :
    A.run w = w.toList.tail.foldl A.step (A.init (w.toList.head w.nonempty)) := by
  unfold OnlineCompactAlgo.run; rfl

/-- Logical set of active extremum pairs represented by state `s` of `A`. -/
def OnlineCompactAlgo.activeSet {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (s : A.State) : Finset (α × α) := (activePairs (A.stored s)).toFinset

/-- Definitional expansion of `OnlineCompactAlgo.activeSet`. -/
theorem OnlineCompactAlgo.activeSet_def {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (s : A.State) : A.activeSet s = (activePairs (A.stored s)).toFinset := by
  unfold OnlineCompactAlgo.activeSet; rfl

/-- Number of inactive (dead) pairs stored in state `s` of `A`. -/
def OnlineCompactAlgo.deadCount {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (s : A.State) : ℕ := deadPairCount (A.stored s)

/-- Definitional expansion of `OnlineCompactAlgo.deadCount`. -/
theorem OnlineCompactAlgo.deadCount_def {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (s : A.State) : A.deadCount s = deadPairCount (A.stored s) := by
  unfold OnlineCompactAlgo.deadCount; rfl

/-- On every reachable state `A.run w`, the dead-pair count equals `0`. -/
@[simp, grind =]
theorem OnlineCompactAlgo.deadCount_run_eq_zero {α : Type*} [LinearOrder α]
    (A : OnlineCompactAlgo α) (w : NonemptyWord α) :
    A.deadCount (A.run w) = 0 := A.compact_dead w

/-- On every reachable state `A.run w`, `A.activeSet` equals `(extremumStack w).pairs.toFinset`. -/
@[simp, grind =]
theorem OnlineCompactAlgo.activeSet_run_eq {α : Type*} [LinearOrder α]
    (A : OnlineCompactAlgo α) (w : NonemptyWord α) :
    A.activeSet (A.run w) = (extremumStack w).pairs.toFinset := A.exact_active w

/-- On every reachable state `A.run w`, `(A.stored (A.run w)).length` equals
`(activePairs (A.stored (A.run w))).length`. -/
theorem OnlineCompactAlgo.stored_length_eq {α : Type*} [LinearOrder α]
    (A : OnlineCompactAlgo α) (w : NonemptyWord α) :
    (A.stored (A.run w)).length = (activePairs (A.stored (A.run w))).length := by
  have h := length_taggedRelayStack_eq_active_add_dead (A.stored (A.run w))
  have hd : deadPairCount (A.stored (A.run w)) = 0 := A.compact_dead w; omega

/-- Step relation `A.run (w.snoc x) = A.step (A.run w) x`. -/
theorem OnlineCompactAlgo.run_snoc {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (x : α) :
    A.run (w.snoc x) = A.step (A.run w) x := by
  rcases w with ⟨l, hl⟩; cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => simp [OnlineCompactAlgo.run, NonemptyWord.snoc_def]

/-- Canonical `OnlineCompactAlgo α` instantiated on `Dynamics.ExtremumStack α`, establishing
non-vacuity over any linearly ordered domain `α`. -/
def canonicalOnlineAlgoGeneral (α : Type*) [LinearOrder α] : OnlineCompactAlgo α where
  State := ExtremumStack α
  init := ExtremumStack.singleton
  step := ExtremumStack.step
  stored s := s.pairs.map (·, true)
  compact_dead _ := isCompactTagged_of_canonical _
  exact_active w := by rw [activePairs_of_canonical, ← extremumStack_eq_foldl w]

/-- Every grid `DeterministicOnlineCompactRepr L` forgets its encoding to an
`OnlineCompactAlgo (PreisachGrid L)`. -/
def DeterministicOnlineCompactRepr.toOnlineCompactAlgo {L : ℕ}
    (A : DeterministicOnlineCompactRepr L) : OnlineCompactAlgo (PreisachGrid L) :=
  ⟨A.State, A.init, A.step, A.stored, A.compact_dead, A.exact_active⟩

end CompactAndOnlineAlgorithm

end Papers.arxiv_2606_05245

end

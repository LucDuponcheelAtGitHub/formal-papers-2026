module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityMndCarry
public import Papers.arxiv_2604_15274.TractabilityMndReduce

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preorder Enumeration, Mode Checking, and Soundness for `mnd` (`arXiv:2604.15274`)

This module defines the executable preorder/subset/mode enumerators and full padded decision
procedure `mndSolvePadded` for **Theorem 23** (`\label{thm:fpt-ndm}`, `paper.tex:923–1037`), proves
completeness of the bounded enumerators in the zero-truncation regime, and proves soundness of
`mndCheckPreorder` relative to `PreorderILPSolution G' p k (k + 1)` under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».mndBitstrings`, `mndEndpointPairs`, `mndPreorderTuples`,
  `mndPreorderProperBool`, `mndValidSubsetBool`, `mndModes`: bounded enumerators and predicates.
* `Papers.«arxiv-2604.15274».mndCheckPreorder`, `mndSolvePadded`: per-preorder bit-carry ILP
  checker and full padded `FPT(mnd)` decision algorithm.

## Main results

* `Papers.«arxiv-2604.15274».mndBitstrings_complete`, `mndPreorderTuples_complete`,
  `mndModes_complete`: completeness of bounded enumerators.
* `Papers.«arxiv-2604.15274».mndCheckPreorder_sound`: soundness of `mndCheckPreorder`.
-/

public section

namespace Papers.arxiv_2604_15274

open PaperLib Turing.MultiTapeTM

/-! ### 1. Preorder, Mode, and Full Padded FPT Decision Procedure -/

/-- Enumerates all bitstrings of length `m` (capped at `P`). -/
@[expose]
def mndBitstrings (m P : ℕ) : List (List Bool) :=
  (List.range m).foldl
    (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P) [[]]

/-- Enumerates all ordered pairs `(l, h)` with `l < h < ℓ`. -/
@[expose]
def mndEndpointPairs (ℓ : ℕ) : List (ℕ × ℕ) :=
  (List.range ℓ).flatMap fun l ↦
    ((List.range ℓ).filter fun h ↦ decide (l < h)).map fun h ↦ (l, h)

theorem mem_mndEndpointPairs_iff (ℓ : ℕ) (p : ℕ × ℕ) :
    p ∈ mndEndpointPairs ℓ ↔ p.1 < p.2 ∧ p.2 < ℓ := by
  simp only [mndEndpointPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨l, _, h, ⟨hh, hlh⟩, rfl⟩; exact ⟨hlh, hh⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, lt_trans h1 h2, p.2, ⟨h2, h1⟩, rfl⟩

/-- Enumerates all `m`-tuples of ordered endpoint pairs in `0 .. ℓ - 1` (capped at `P`). -/
@[expose]
def mndPreorderTuples (m ℓ P : ℕ) : List (List (ℕ × ℕ)) :=
  let pairs := mndEndpointPairs ℓ
  (List.range m).foldl (fun acc _ ↦ (acc.flatMap fun t ↦ pairs.map fun p ↦ t ++ [p]).take P) [[]]

/-- Tests whether a preorder tuple `ps` (aligned with `reps`) is proper for `G`. -/
@[expose]
def mndPreorderProperBool (G : MixedGraphInstance) (reps : List ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  (List.range reps.length).all fun t₁ ↦
    (List.range reps.length).all fun t₂ ↦
      !mndTypeArcBool G reps t₁ t₂ || decide ((ps.getD t₁ (0, 0)).2 ≤ (ps.getD t₂ (0, 0)).1)

theorem mndPreorderProperBool_eq_true_iff (G : MixedGraphInstance) (reps : List ℕ)
    (ps : List (ℕ × ℕ)) :
    mndPreorderProperBool G reps ps = true ↔
      ∀ t₁ < reps.length, ∀ t₂ < reps.length,
        mndTypeArcBool G reps t₁ t₂ = true → (ps.getD t₁ (0, 0)).2 ≤ (ps.getD t₂ (0, 0)).1 := by
  unfold mndPreorderProperBool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.eq_false_iff, imp_iff_not_or]

/-- Tests whether type subset `S : List Bool` is nonempty, independent (no `TypeEdge`), and active
on interval `i` under preorder tuple `ps`. -/
@[expose]
def mndValidSubsetBool (G : MixedGraphInstance) (reps : List ℕ) (ps : List (ℕ × ℕ))
    (i : ℕ) (S : List Bool) : Bool :=
  S.any id &&
  (List.range reps.length).all fun t ↦
    !S.getD t false ||
      (decide ((ps.getD t (0, 0)).1 ≤ i) && decide (i < (ps.getD t (0, 0)).2) &&
        (List.range reps.length).all fun t' ↦
          !S.getD t' false || !mndTypeEdgeBool G reps t t')

/-- Enumerates all interval-activity mode lists `mode : List (List Bool)` where `mode[i] = []`
means interval `i` is empty, and `mode[i] = S` (nonempty, length `m`) means interval `i` uses
subset `S` at least once (capped at `P`). -/
@[expose]
def mndModes (validPerInt : List (List (List Bool))) (P : ℕ) : List (List (List Bool)) :=
  validPerInt.foldl
    (fun acc cands ↦
      (acc.flatMap fun md ↦ ([] :: cands).map fun ch ↦ md ++ [ch]).take P)
    [[]]

/-- Checks whether a given proper preorder `(ℓ, ps)` admits a feasible ILP solution via mode
elimination and `bitCarrySolve`. -/
@[expose]
def mndCheckPreorder (G : MixedGraphInstance) (reps sizes : List ℕ) (k B P ℓ : ℕ)
    (ps : List (ℕ × ℕ)) : Bool :=
  let m := reps.length
  if decide (k < ℓ - 1) then false
  else
    let allSubs := mndBitstrings m P
    let validPerInt := (List.range (ℓ - 1)).map fun i ↦
      allSubs.filter fun S ↦ mndValidSubsetBool G reps ps i S
    (mndModes validPerInt P).any fun mode ↦
      let used := (List.range m).map fun t ↦
        (mode.filter fun ch ↦ ch.getD t false).length
      if (List.range m).all fun t ↦ decide (used.getD t 0 ≤ sizes.getD t 0) then
        let rhs := ((List.range m).map fun t ↦ sizes.getD t 0 - used.getD t 0) ++ [k - (ℓ - 1)]
        let activeCols := ((List.range (ℓ - 1)).flatMap fun i ↦
          if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ S ++ [true]) ++
          [List.replicate m false ++ [true]]
        bitCarrySolve activeCols rhs B P
      else false

theorem mndCheckPreorder_eq_of_le (G : MixedGraphInstance) (reps sizes : List ℕ) (k B P ℓ : ℕ)
    (ps : List (ℕ × ℕ)) (hk : ℓ - 1 ≤ k) :
    mndCheckPreorder G reps sizes k B P ℓ ps =
      let m := reps.length
      let allSubs := mndBitstrings m P
      let validPerInt := (List.range (ℓ - 1)).map fun i ↦
        allSubs.filter fun S ↦ mndValidSubsetBool G reps ps i S
      (mndModes validPerInt P).any fun mode ↦
        let used := (List.range m).map fun t ↦
          (mode.filter fun ch ↦ ch.getD t false).length
        if (List.range m).all fun t ↦ decide (used.getD t 0 ≤ sizes.getD t 0) then
          let rhs := ((List.range m).map fun t ↦ sizes.getD t 0 - used.getD t 0) ++ [k - (ℓ - 1)]
          let activeCols := ((List.range (ℓ - 1)).flatMap fun i ↦
            if (mode.getD i []).isEmpty then []
            else (validPerInt.getD i []).map fun S ↦ S ++ [true]) ++
            [List.replicate m false ++ [true]]
          bitCarrySolve activeCols rhs B P
        else false := by
  unfold mndCheckPreorder
  have hnot : ¬ (k < ℓ - 1) := by omega
  simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]

/-- Full padded decision algorithm for **Theorem 23** (`\label{thm:fpt-ndm}`). -/
@[expose]
def mndSolvePadded (x : MixedColoringInstance) (P : ℕ) : Bool :=
  if !x.graph.isAcyclicBool then false
  else
    let V₀ := x.graph.vertices.dedup
    let k := min (x.graph.vertices.length + 1) x.k
    if decide (V₀.length ≤ k) then true
    else
      let V' := mndReduceVerts x.graph
      if V'.isEmpty then true
      else
        let G' := mndSubgraph x.graph V'
        let reps := mndTypeReps x.graph V'
        let sizes := mndTypeSizes x.graph V' reps
        let m := reps.length
        let B := (encNat (x.graph.vertices.length + 1)).length
        ((List.range (2 * m + 1)).filter fun ℓ ↦ decide (2 ≤ ℓ)).any fun ℓ ↦
          ((mndPreorderTuples m ℓ P).filter fun ps ↦ mndPreorderProperBool G' reps ps).any fun ps ↦
            mndCheckPreorder G' reps sizes k B P ℓ ps

theorem mndSolvePadded_eq (x : MixedColoringInstance) (P : ℕ) :
    mndSolvePadded x P =
      if !x.graph.isAcyclicBool then false
      else
        let V₀ := x.graph.vertices.dedup
        let k := min (x.graph.vertices.length + 1) x.k
        if decide (V₀.length ≤ k) then true
        else
          let V' := mndReduceVerts x.graph
          if V'.isEmpty then true
          else
            let G' := mndSubgraph x.graph V'
            let reps := mndTypeReps x.graph V'
            let sizes := mndTypeSizes x.graph V' reps
            let m := reps.length
            let B := (encNat (x.graph.vertices.length + 1)).length
            ((List.range (2 * m + 1)).filter fun ℓ ↦ decide (2 ≤ ℓ)).any fun ℓ ↦
              ((mndPreorderTuples m ℓ P).filter fun ps ↦ mndPreorderProperBool G' reps ps).any
                fun ps ↦ mndCheckPreorder G' reps sizes k B P ℓ ps := rfl

/-! ### 2. Completeness of Enumerators and Shared Bitstring/Subset Helpers -/

theorem mndBitstrings_nodup (m P : ℕ) : (mndBitstrings m P).Nodup := by
  unfold mndBitstrings
  induction m with
  | zero => exact List.nodup_singleton []
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine (List.take_sublist _ _).nodup ?_
    rw [List.nodup_flatMap]
    refine ⟨fun s _ ↦ by simp, ih.imp_of_mem fun {s₁ s₂} _ _ hne x h1 h2 ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
    · exact hne (List.append_inj_left' heq rfl)
    · exact absurd (List.append_inj_right' heq rfl) (by decide)
    · exact absurd (List.append_inj_right' heq rfl) (by decide)
    · exact hne (List.append_inj_left' heq rfl)

theorem mndBitstrings_length_le (m P : ℕ) : (mndBitstrings m P).length ≤ 2 ^ m := by
  unfold mndBitstrings
  induction m with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_take]
    refine (Nat.min_le_right _ _).trans ?_
    rw [List.length_flatMap]
    have hsum : ∀ l : List (List Bool),
        (l.map fun s ↦ [s ++ [false], s ++ [true]].length).sum = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ _ => simp; omega
    rw [hsum, pow_succ']; omega

theorem mndBitstrings_complete {m P : ℕ} (hP : 2 ^ m ≤ P) :
    ∀ s : List Bool, s ∈ mndBitstrings m P ↔ s.length = m := by
  unfold mndBitstrings
  have hgen : ∀ t ≤ m,
      let acc := (List.range t).foldl
        (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P) [[]]
      acc.length = 2 ^ t ∧ ∀ s : List Bool, s ∈ acc ↔ s.length = t := by
    intro t ht; induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.length_singleton, pow_zero,
        List.mem_singleton, List.length_eq_zero_iff, true_and, implies_true]
    | succ t ih =>
      obtain ⟨hl, hm⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range t).foldl
        (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P) [[]]
      have hfl_len : (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).length = 2 ^ (t + 1) := by
        rw [List.length_flatMap]
        have hsum : ∀ l : List (List Bool),
            (l.map fun s ↦ [s ++ [false], s ++ [true]].length).sum = 2 * l.length := by
          intro l; induction l with | nil => simp | cons _ _ _ => simp; omega
        rw [hsum, hl, pow_succ']
      have htake : (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P =
          acc.flatMap fun s ↦ [s ++ [false], s ++ [true]] :=
        List.take_of_length_le (hfl_len.le.trans ((Nat.pow_le_pow_right (by decide) ht).trans hP))
      rw [htake]
      refine ⟨hfl_len, fun s ↦ ?_⟩
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨s₀, hs₀, h1⟩
        have hl0 := (hm s₀).mp hs₀
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp [hl0]
      · intro hsl
        have hne : s ≠ [] := fun h ↦ by simp [h] at hsl
        refine ⟨s.dropLast, (hm _).mpr (by simp [hsl]), ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hb : s.getLast hne with
        | false => left; rw [← hb]; exact (List.dropLast_append_getLast hne).symm
        | true => right; rw [← hb]; exact (List.dropLast_append_getLast hne).symm
  exact (hgen m le_rfl).2

theorem mndPreorderTuples_complete {m ℓ P : ℕ} (hP : (ℓ * ℓ) ^ m ≤ P) :
    ∀ ps : List (ℕ × ℕ), ps ∈ mndPreorderTuples m ℓ P ↔
      ps.length = m ∧ ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ := by
  unfold mndPreorderTuples
  set pairs := mndEndpointPairs ℓ
  have hpairs_mem : ∀ p : ℕ × ℕ, p ∈ pairs ↔ p.1 < p.2 ∧ p.2 < ℓ := by
    intro ⟨l, h⟩
    simp only [pairs, mndEndpointPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨l', hl', h', ⟨hh', hlh'⟩, rfl, rfl⟩; exact ⟨hlh', hh'⟩
    · rintro ⟨hlh, hh⟩; exact ⟨l, lt_trans hlh hh, h, ⟨hh, hlh⟩, rfl, rfl⟩
  have hpairs_len : pairs.length ≤ ℓ * ℓ := by
    unfold pairs mndEndpointPairs
    rw [List.length_flatMap]
    have hsum : ∀ l : List ℕ,
        (l.map fun a ↦ (((List.range ℓ).filter fun h ↦ decide (a < h)).map fun h ↦
          (a, h)).length).sum ≤ l.length * ℓ := by
      intro l; induction l with
      | nil => simp
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map] at ih ⊢
        have h1 : ((List.range ℓ).filter fun h ↦ decide (a < h)).length ≤ ℓ :=
          (List.length_filter_le _ _).trans (by rw [List.length_range])
        nlinarith
    exact (hsum _).trans (by rw [List.length_range])
  have hgen : ∀ t ≤ m,
      let acc := (List.range t).foldl
        (fun acc _ ↦ (acc.flatMap fun u ↦ pairs.map fun p ↦ u ++ [p]).take P) [[]]
      acc.length ≤ (ℓ * ℓ) ^ t ∧
      ∀ ps : List (ℕ × ℕ), ps ∈ acc ↔ ps.length = t ∧ ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ := by
    intro t ht; induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.length_singleton, pow_zero, le_refl,
        List.mem_singleton, true_and]
      intro ps; constructor
      · rintro rfl; exact ⟨rfl, fun _ h ↦ nomatch h⟩
      · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
    | succ t ih =>
      obtain ⟨hl, hm⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range t).foldl
        (fun acc _ ↦ (acc.flatMap fun u ↦ pairs.map fun p ↦ u ++ [p]).take P) [[]]
      have hfl_len :
          (acc.flatMap fun u ↦ pairs.map fun p ↦ u ++ [p]).length ≤ (ℓ * ℓ) ^ (t + 1) := by
        rw [List.length_flatMap]
        have hsum : ∀ l : List (List (ℕ × ℕ)),
            (l.map fun u ↦ (pairs.map fun p ↦ u ++ [p]).length).sum = l.length * pairs.length := by
          intro l; induction l with
          | nil => simp
          | cons _ _ _ => simp [Nat.succ_mul, Nat.add_comm]
        rw [hsum, pow_succ]
        exact Nat.mul_le_mul hl hpairs_len
      have hleP : (acc.flatMap fun u ↦ pairs.map fun p ↦ u ++ [p]).length ≤ P := by
        cases hℓ0 : ℓ with
        | zero =>
          have : pairs = [] := by simp [pairs, mndEndpointPairs, hℓ0]
          simp [this]
        | succ ℓ' =>
          have hpos : 1 ≤ ℓ * ℓ := by rw [hℓ0]; nlinarith
          exact hfl_len.trans ((Nat.pow_le_pow_right hpos ht).trans hP)
      rw [List.take_of_length_le hleP]
      refine ⟨hfl_len, fun ps ↦ ?_⟩
      simp only [List.mem_flatMap, List.mem_map, hpairs_mem]
      constructor
      · rintro ⟨u, hu, p, hp, rfl⟩
        obtain ⟨hul, hub⟩ := (hm u).mp hu
        refine ⟨by simp [hul], fun q hq ↦ ?_⟩
        rcases List.mem_append.mp hq with h1 | h2
        · exact hub q h1
        · rw [List.mem_singleton.mp h2]; exact hp
      · rintro ⟨hpsl, hpsb⟩
        have hne : ps ≠ [] := fun h ↦ by simp [h] at hpsl
        refine ⟨ps.dropLast, (hm _).mpr ⟨by simp [hpsl], fun q hq ↦
          hpsb q (List.dropLast_subset ps hq)⟩, ps.getLast hne,
          hpsb _ (List.getLast_mem hne), List.dropLast_append_getLast hne⟩
  exact (hgen m le_rfl).2

theorem mndModes_complete {validPerInt : List (List (List Bool))} {M P : ℕ}
    (hM : ∀ cs ∈ validPerInt, cs.length ≤ M)
    (hP : (M + 1) ^ validPerInt.length ≤ P) :
    ∀ md : List (List Bool), md ∈ mndModes validPerInt P ↔
      ∃ (hmdl : md.length = validPerInt.length),
      ∀ (i : ℕ) (hi : i < validPerInt.length),
        md[i]'(hmdl.symm ▸ hi) = [] ∨ md[i]'(hmdl.symm ▸ hi) ∈ validPerInt[i] := by
  unfold mndModes
  induction validPerInt using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.mem_singleton, List.length_nil]
    intro md; constructor
    · rintro rfl; exact ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | append_singleton xs cands ih =>
    have hP_xs : (M + 1) ^ xs.length ≤ P :=
      (Nat.pow_le_pow_right (Nat.succ_pos M) (by simp)).trans hP
    have hM_xs : ∀ cs ∈ xs, cs.length ≤ M := fun cs hcs ↦ hM cs (List.mem_append_left _ hcs)
    have hM_c : cands.length ≤ M := hM cands (List.mem_append_right _ List.mem_cons_self)
    have hlen_fold : ∀ l : List (List (List Bool)), (∀ cs ∈ l, cs.length ≤ M) →
        (l.foldl (fun acc cs ↦ (acc.flatMap fun md ↦ ([] :: cs).map fun ch ↦ md ++ [ch]).take P)
          [[]]).length ≤ (M + 1) ^ l.length := by
      intro l; induction l using List.reverseRecOn with
      | nil => intro _; simp
      | append_singleton ys cs ihy =>
        intro hMy
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_take]
        refine (Nat.min_le_right _ _).trans ?_
        rw [List.length_flatMap]
        have hsum : ∀ a : List (List (List Bool)),
            (a.map fun md ↦ (([] :: cs).map fun ch ↦ md ++ [ch]).length).sum =
              a.length * (cs.length + 1) := by
          intro a; induction a with
          | nil => simp
          | cons _ _ _ => simp [Nat.succ_mul, Nat.add_comm]
        rw [hsum, List.length_append, List.length_singleton, pow_succ]
        exact Nat.mul_le_mul (ihy fun u hu ↦ hMy u (List.mem_append_left _ hu))
          (Nat.succ_le_succ (hMy cs (List.mem_append_right _ List.mem_cons_self)))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := xs.foldl
      (fun acc cs ↦ (acc.flatMap fun md ↦ ([] :: cs).map fun ch ↦ md ++ [ch]).take P) [[]]
    have hfl_len : (acc.flatMap fun md ↦ ([] :: cands).map fun ch ↦ md ++ [ch]).length ≤ P := by
      rw [List.length_flatMap]
      have hsum : ∀ a : List (List (List Bool)),
          (a.map fun md ↦ (([] :: cands).map fun ch ↦ md ++ [ch]).length).sum =
            a.length * (cands.length + 1) := by
        intro a; induction a with
        | nil => simp
        | cons _ _ _ => simp [Nat.succ_mul, Nat.add_comm]
      rw [hsum]
      calc acc.length * (cands.length + 1)
          ≤ (M + 1) ^ xs.length * (M + 1) := Nat.mul_le_mul (hlen_fold xs hM_xs) (by omega)
        _ = (M + 1) ^ (xs ++ [cands]).length := by simp [pow_succ]
        _ ≤ P := hP
    rw [List.take_of_length_le hfl_len]
    intro md
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, ih hM_xs hP_xs]
    constructor
    · rintro ⟨md₀, ⟨hml, hmi⟩, ch, hch, rfl⟩
      refine ⟨by simp [hml], fun i hi ↦ ?_⟩
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < xs.length
      · simp only [List.getElem_append_left (hml.symm ▸ hlt), List.getElem_append_left hlt]
        exact hmi i hlt
      · have heq : i = xs.length := by omega
        subst heq
        simp only [List.getElem_append_right (by omega : md₀.length ≤ xs.length), hml,
          Nat.sub_self, List.getElem_singleton, List.getElem_append_right le_rfl]
        exact hch
    · rintro ⟨hmdl, hmdi⟩
      have hne : md ≠ [] := fun h ↦ by simp [h] at hmdl
      have hdl_len : md.dropLast.length = xs.length := by simp [hmdl]
      refine ⟨md.dropLast, ⟨hdl_len, fun i hi ↦ ?_⟩, md.getLast hne, ?_,
        List.dropLast_append_getLast hne⟩
      · have h1 := hmdi i (by simp; omega)
        rw [List.getElem_append_left hi] at h1
        simpa [List.getElem_dropLast (hdl_len.symm ▸ hi)] using h1
      · have h1 := hmdi xs.length (by simp)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h1
        have hlast : md.getLast hne = md[xs.length]'(by simp [hmdl]) := by
          rw [List.getLast_eq_getElem]; congr 1; simp [hmdl]
        rwa [hlast]

/-- Helper converting bitstring `S : List Bool` into a `Finset` of mixed types of `(G, V)`. -/
noncomputable def mndToFinset (G : MixedGraphInstance) (V : List ℕ) (S : List Bool) :
    Finset (Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid) := by
  classical
  exact Finset.univ.filter fun C ↦ S.getD ((mndTypeEquiv G V).symm C).1 false = true

/-- Helper converting a `Finset` of mixed types of `(G, V)` into its indicator bitstring. -/
noncomputable def mndOfFinset (G : MixedGraphInstance) (V : List ℕ)
    (F : Finset (Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid)) : List Bool := by
  classical
  exact (List.range (mndTypeReps G V).length).map fun t ↦
    if ht : t < (mndTypeReps G V).length then decide (mndTypeEquiv G V ⟨t, ht⟩ ∈ F) else false

theorem mndOfFinset_length (G : MixedGraphInstance) (V : List ℕ)
    (F : Finset (Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid)) :
    (mndOfFinset G V F).length = (mndTypeReps G V).length := by
  unfold mndOfFinset; simp

theorem mndOfFinset_getD (G : MixedGraphInstance) (V : List ℕ)
    (F : Finset (Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid))
    (t : Fin (mndTypeReps G V).length) :
    (mndOfFinset G V F).getD t.1 false = true ↔ mndTypeEquiv G V t ∈ F := by
  classical
  unfold mndOfFinset
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [t.2]), Option.getD_some,
    List.getElem_map, List.getElem_range]
  simp only [t.2, ↓reduceDIte, decide_eq_true_eq]

theorem mndToFinset_ofFinset (G : MixedGraphInstance) (V : List ℕ)
    (F : Finset (Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid)) :
    mndToFinset G V (mndOfFinset G V F) = F := by
  classical
  ext C
  unfold mndToFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mndOfFinset_getD, Equiv.apply_symm_apply]

theorem mndOfFinset_toFinset (G : MixedGraphInstance) (V : List ℕ) {S : List Bool}
    (hSl : S.length = (mndTypeReps G V).length) :
    mndOfFinset G V (mndToFinset G V S) = S := by
  classical
  refine List.ext_getElem ((mndOfFinset_length G V _).trans hSl.symm) fun t ht1 ht2 ↦ ?_
  have htm : t < (mndTypeReps G V).length := (mndOfFinset_length G V _) ▸ ht1
  have h1 : (mndOfFinset G V (mndToFinset G V S))[t]'ht1 =
      (mndOfFinset G V (mndToFinset G V S)).getD t false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some]
  rw [h1]
  apply Bool.eq_iff_iff.mpr
  rw [mndOfFinset_getD G V (mndToFinset G V S) ⟨t, htm⟩]
  unfold mndToFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some]

theorem mndValidSubsetBool_iff {G : MixedGraphInstance} {V : List ℕ} {ℓ : ℕ} {ps : List (ℕ × ℕ)}
    (hps_len : ps.length = (mndTypeReps G V).length)
    (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ) (i : ℕ) {S : List Bool}
    (hSl : S.length = (mndTypeReps G V).length) :
    let G' := mndSubgraph G V
    let p := preorderOfList G V ℓ ps hps_len hps_ord
    mndValidSubsetBool G' (mndTypeReps G V) ps i S = true ↔
      (mndToFinset G V S).Nonempty ∧
      (∀ C ∈ mndToFinset G V S, (p.low C).1 ≤ i ∧ i < (p.high C).1) ∧
      (∀ C₁ ∈ mndToFinset G V S, ∀ C₂ ∈ mndToFinset G V S, ¬ G'.toMixedGraph.TypeEdge C₁ C₂) := by
  classical
  set reps := mndTypeReps G V
  set m := reps.length
  let eT := mndTypeEquiv G V
  unfold mndValidSubsetBool
  simp only [Bool.and_eq_true, List.any_eq_true, id_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
  have hps_get : ∀ (t : Fin m), ps.getD t.1 (0, 0) = ps[t.1]'(hps_len.symm ▸ t.2) := fun t ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hps_len.symm ▸ t.2), Option.getD_some]
  have hmem_to : ∀ C, C ∈ mndToFinset G V S ↔ S.getD (eT.symm C).1 false = true := fun C ↦ by
    unfold mndToFinset; simp [eT]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hall⟩
    obtain ⟨t0, ht0, hget0⟩ := List.getElem_of_mem hb
    have ht0m : t0 < m := hSl ▸ ht0
    refine ⟨⟨eT ⟨t0, ht0m⟩, (hmem_to _).mpr (by
      rw [eT.symm_apply_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht0,
        Option.getD_some, hget0])⟩, fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hte ↦ ?_⟩
    · have hSC : S.getD (eT.symm C).1 false = true := (hmem_to C).mp hC
      have h1 := (hall (eT.symm C).1 (eT.symm C).2).resolve_left fun h ↦ h hSC
      rw [hps_get (eT.symm C)] at h1
      exact h1.1
    · have hSC₁ : S.getD (eT.symm C₁).1 false = true := (hmem_to C₁).mp hC₁
      have hSC₂ : S.getD (eT.symm C₂).1 false = true := (hmem_to C₂).mp hC₂
      have h1 := ((hall (eT.symm C₁).1 (eT.symm C₁).2).resolve_left fun h ↦ h hSC₁).2
        (eT.symm C₂).1 (eT.symm C₂).2
      have h2 := h1.resolve_left fun h ↦ h hSC₂
      have hte' : (mndSubgraph G V).toMixedGraph.TypeEdge (eT (eT.symm C₁)) (eT (eT.symm C₂)) := by
        simpa [eT] using hte
      exact h2 ((mndTypeEdgeBool_iff G V (eT.symm C₁) (eT.symm C₂)).mpr hte')
  · rintro ⟨⟨C₀, hC₀⟩, hrange, hind⟩
    have hSC₀ : S.getD (eT.symm C₀).1 false = true := (hmem_to C₀).mp hC₀
    have ht₀ : (eT.symm C₀).1 < S.length := hSl.symm ▸ (eT.symm C₀).2
    refine ⟨⟨true, ?_, rfl⟩, fun t ht ↦ ?_⟩
    · have : S[(eT.symm C₀).1]'ht₀ = true := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht₀] using hSC₀
      rw [← this]; exact List.getElem_mem ht₀
    · by_cases hSt : S.getD t false = true
      · right
        have hmem : eT ⟨t, ht⟩ ∈ mndToFinset G V S :=
          (hmem_to _).mpr (by simpa [eT] using hSt)
        have hr := hrange _ hmem
        rw [preorderOfList_low_val, preorderOfList_high_val] at hr
        simp only [eT, Equiv.symm_apply_apply] at hr
        rw [hps_get ⟨t, ht⟩]
        refine ⟨hr, fun t' ht' ↦ ?_⟩
        by_cases hSt' : S.getD t' false = true
        · right
          intro hte
          have hmem' : eT ⟨t', ht'⟩ ∈ mndToFinset G V S :=
            (hmem_to _).mpr (by simpa [eT] using hSt')
          exact hind _ hmem _ hmem' ((mndTypeEdgeBool_iff G V ⟨t, ht⟩ ⟨t', ht'⟩).mp hte)
        · exact Or.inl hSt'
      · exact Or.inl hSt

/-! ### 3. Soundness of `mndCheckPreorder` -/

private theorem mndActiveFlat_sum (n r : ℕ) (mode : List (List Bool))
    (validPerInt : List (List (List Bool))) (tailCols : List (List Bool)) (y : List ℕ)
    (hvalid_nd : ∀ i < n, (validPerInt.getD i []).Nodup) :
    let blocks : List (List (List Bool)) := (List.range n).map fun i ↦
      if (mode.getD i []).isEmpty then [] else validPerInt.getD i []
    let offsets (i : ℕ) : ℕ := ((blocks.take i).map List.length).sum
    let xActive (i : ℕ) (S : List Bool) : ℕ :=
      if !(mode.getD i []).isEmpty ∧ S ∈ validPerInt.getD i [] then
        y.getD (offsets i + (validPerInt.getD i []).idxOf S) 0
      else 0
    let activeFlat := (List.range n).flatMap fun i ↦
      if (mode.getD i []).isEmpty then []
      else (validPerInt.getD i []).map fun S ↦ S ++ [true]
    let activeCols := activeFlat ++ tailCols
    ((List.range activeFlat.length).map fun j ↦
      if (activeCols.getD j []).getD r false then y.getD j 0 else 0).sum =
    ((List.range n).map fun i ↦
      ((validPerInt.getD i []).map fun S ↦
        if (S ++ [true]).getD r false then xActive i S else 0).sum).sum := by
  dsimp only
  let blocks : List (List (List Bool)) := (List.range n).map fun i ↦
    if (mode.getD i []).isEmpty then [] else validPerInt.getD i []
  let offsets (i : ℕ) : ℕ := ((blocks.take i).map List.length).sum
  let xActive (i : ℕ) (S : List Bool) : ℕ :=
    if !(mode.getD i []).isEmpty ∧ S ∈ validPerInt.getD i [] then
      y.getD (offsets i + (validPerInt.getD i []).idxOf S) 0
    else 0
  let activeFlat := (List.range n).flatMap fun i ↦
    if (mode.getD i []).isEmpty then []
    else (validPerInt.getD i []).map fun S ↦ S ++ [true]
  let activeCols := activeFlat ++ tailCols
  have hgen : ∀ k_i ≤ n,
      let pref := (List.range k_i).flatMap fun i ↦
        if (mode.getD i []).isEmpty then []
        else (validPerInt.getD i []).map fun S ↦ S ++ [true]
      pref.length = offsets k_i ∧
      ((List.range pref.length).map fun j ↦
        if (activeCols.getD j []).getD r false then y.getD j 0 else 0).sum =
      ((List.range k_i).map fun i ↦
        ((validPerInt.getD i []).map fun S ↦
          if (S ++ [true]).getD r false then xActive i S else 0).sum).sum := by
    intro k_i hki
    induction k_i with
    | zero => simp [offsets]
    | succ k_i ih =>
      obtain ⟨hlen_p, hsum_p⟩ := ih (by omega)
      dsimp only
      set pref := (List.range k_i).flatMap fun i ↦
        if (mode.getD i []).isEmpty then []
        else (validPerInt.getD i []).map fun S ↦ S ++ [true]
      set blk := if (mode.getD k_i []).isEmpty then ([] : List (List Bool))
        else (validPerInt.getD k_i []).map fun S ↦ S ++ [true]
      have hpref_succ : ((List.range (k_i + 1)).flatMap fun i ↦
          if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ S ++ [true]) = pref ++ blk := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      have hoff_succ : offsets (k_i + 1) = offsets k_i + blk.length := by
        simp only [offsets, blocks]
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, List.getElem_map,
          List.getElem_range]
        dsimp only [blk]; split_ifs <;> simp
      rw [hpref_succ, List.length_append, hlen_p, ← hoff_succ]
      refine ⟨rfl, ?_⟩
      rw [hoff_succ, List.range_add, List.map_append, List.sum_append, ← hlen_p, hsum_p,
        List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, hlen_p]
      congr 1
      by_cases hemp : (mode.getD k_i []).isEmpty = true
      · simp only [blk, hemp, ↓reduceIte, List.length_nil, List.range_zero, List.map_nil,
          List.sum_nil]
        symm
        have hzero : ∀ l : List (List Bool),
            (l.map fun S ↦ if (S ++ [true]).getD r false then xActive k_i S else 0).sum = 0 := by
          intro l
          have h0 : ∀ S, (if (S ++ [true]).getD r false then xActive k_i S else 0) = 0 := fun S ↦ by
            simp only [xActive, hemp, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte,
              ite_self]
          simp_rw [h0]; simp
        exact hzero _
      · have hne_e : (mode.getD k_i []).isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [blk, hne_e, Bool.false_eq_true, ↓reduceIte, List.length_map]
        have hblk_sub : ∀ (d : ℕ) (hd : d < (validPerInt.getD k_i []).length),
            activeCols.getD (offsets k_i + d) [] = (validPerInt.getD k_i [])[d]'hd ++ [true] := by
          intro d hd
          set suf := ((List.range n).drop (k_i + 1)).flatMap fun i ↦
            if (mode.getD i []).isEmpty then []
            else (validPerInt.getD i []).map fun S ↦ S ++ [true]
          have hsplit_af : activeFlat = pref ++ blk ++ suf := by
            have hr1 : List.range n = List.range (k_i + 1) ++ (List.range n).drop (k_i + 1) := by
              have := (List.take_append_drop (k_i + 1) (List.range n)).symm
              rwa [List.take_range, Nat.min_eq_left (by omega)] at this
            change ((List.range n).flatMap _) = _
            rw [hr1, List.flatMap_append, hpref_succ]
          have hlt_blk : d < blk.length := by
            simp only [blk, hne_e, Bool.false_eq_true, ↓reduceIte, List.length_map]; exact hd
          have hlt_pb : offsets k_i + d < (pref ++ blk).length := by
            rw [List.length_append, hlen_p]; omega
          have hlt_af : offsets k_i + d < activeFlat.length := by
            rw [hsplit_af, List.length_append]; omega
          have hget_ac : activeCols.getD (offsets k_i + d) [] =
              ((pref ++ blk ++ suf) ++ tailCols).getD (offsets k_i + d) [] := by
            simp only [activeCols, hsplit_af]
          rw [hget_ac, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_append, List.length_append]; omega),
            Option.getD_some,
            List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hlt_pb,
            List.getElem_append_right (by omega)]
          have hsub : offsets k_i + d - pref.length = d := by omega
          simp only [hsub, blk, hne_e, Bool.false_eq_true, ↓reduceIte, List.getElem_map]
        have hnd_v := hvalid_nd k_i (by omega)
        rw [List.map_map]
        have hmap_eq : ((List.range (validPerInt.getD k_i []).length).map fun d ↦
            if (activeCols.getD (offsets k_i + d) []).getD r false then
              y.getD (offsets k_i + d) 0
            else 0) =
            ((validPerInt.getD k_i []).map fun S ↦
              if (S ++ [true]).getD r false then xActive k_i S else 0) := by
          refine List.ext_getElem (by simp) fun d hd1 hd2 ↦ ?_
          have hd : d < (validPerInt.getD k_i []).length := by simpa using hd2
          simp only [List.getElem_map, List.getElem_range]
          rw [hblk_sub d hd]
          have hmem_d : (validPerInt.getD k_i [])[d] ∈ validPerInt.getD k_i [] :=
            List.getElem_mem hd
          have hidx_d : (validPerInt.getD k_i []).idxOf (validPerInt.getD k_i [])[d] = d := by
            have hlt := List.idxOf_lt_length_iff.mpr hmem_d
            exact (List.Nodup.getElem_inj_iff hnd_v).mp (List.getElem_idxOf hlt)
          simp only [xActive, hne_e, Bool.not_false, hmem_d, and_self, ↓reduceIte, hidx_d]
        exact congrArg List.sum hmap_eq
  exact (hgen n le_rfl).2

private theorem filter_getD_length_eq_sum (l : List (List Bool)) (t : ℕ) :
    (l.filter fun ch ↦ ch.getD t false).length =
      ∑ i : Fin l.length, if l[i.1].getD t false = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons]
    have hsum : (∑ i : Fin (a :: xs).length, if (a :: xs)[i.1].getD t false = true then 1 else 0) =
        (if a.getD t false = true then 1 else 0) +
        ∑ i : Fin xs.length, if xs[i.1].getD t false = true then 1 else 0 :=
      Fin.sum_univ_succ fun i : Fin (xs.length + 1) ↦
        if (a :: xs)[i.1].getD t false = true then 1 else 0
    rw [hsum, ← ih]
    cases a.getD t false <;> simp [Nat.add_comm]

private theorem sum_fin_eq_sum_range (n : ℕ) (g : ℕ → ℕ) :
    (∑ i : Fin n, g i.1) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

theorem mndCheckPreorder_sound {G : MixedGraphInstance} {V : List ℕ}
    (hnd : V.Nodup) {k B P ℓ : ℕ} {ps : List (ℕ × ℕ)}
    (hreps_pos : 0 < (mndTypeReps G V).length)
    (hℓ_ge : 2 ≤ ℓ) (hℓ_le : ℓ ≤ 2 * (mndTypeReps G V).length)
    (hps_len : ps.length = (mndTypeReps G V).length)
    (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ)
    (hk_lt : k < 2 ^ B) (hV_lt : V.length < 2 ^ B)
    (hP : 2 ^ (10 * ((mndTypeReps G V).length + 1) ^ 2 + 10) ≤ P)
    (hchk : mndCheckPreorder (mndSubgraph G V) (mndTypeReps G V)
      (mndTypeSizes G V (mndTypeReps G V)) k B P ℓ ps = true) :
    Nonempty (PreorderILPSolution (mndSubgraph G V).toMixedGraph
      (preorderOfList G V ℓ ps hps_len hps_ord) k (k + 1)) := by
  classical
  set G' := mndSubgraph G V
  set reps := mndTypeReps G V
  set sizes := mndTypeSizes G V reps
  set m := reps.length
  let eT := mndTypeEquiv G V
  let p := preorderOfList G V ℓ ps hps_len hps_ord
  have hP_sub : 2 ^ m ≤ P :=
    (Nat.pow_le_pow_right (by decide) (by nlinarith)).trans hP
  have hbits := mndBitstrings_complete hP_sub
  set allSubs := mndBitstrings m P
  set validPerInt := (List.range (ℓ - 1)).map fun i ↦
    allSubs.filter fun S ↦ mndValidSubsetBool G' reps ps i S
  have hallSubs_len : allSubs.length ≤ 2 ^ m := mndBitstrings_length_le m P
  have hP_modes : (2 ^ m + 1) ^ validPerInt.length ≤ P := by
    have hvl : validPerInt.length ≤ 2 * m := by simp [validPerInt]; omega
    calc (2 ^ m + 1) ^ validPerInt.length
        ≤ (2 ^ (m + 1)) ^ (2 * m) :=
          (Nat.pow_le_pow_left
            (by rw [pow_succ']; have := Nat.one_le_two_pow (n := m); omega) _).trans
            (Nat.pow_le_pow_right Nat.one_le_two_pow hvl)
      _ = 2 ^ ((m + 1) * (2 * m)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (10 * (m + 1) ^ 2 + 10) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ P := hP
  have hmodes := mndModes_complete (M := 2 ^ m) (validPerInt := validPerInt)
    (fun cs hcs ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcs
      exact (List.length_filter_le _ _).trans hallSubs_len) hP_modes
  unfold mndCheckPreorder at hchk
  by_cases hk_small : k < ℓ - 1
  · simp only [decide_eq_true hk_small, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [decide_eq_false hk_small, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hchk
  obtain ⟨mode, hmode_mem, hmode_ok⟩ := hchk
  obtain ⟨hmlen, hmentry⟩ := (hmodes mode).mp hmode_mem
  have hmlen' : mode.length = ℓ - 1 := by simpa [validPerInt] using hmlen
  split_ifs at hmode_ok with hused_ok
  · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hused_ok
    set used := (List.range m).map fun t ↦ (mode.filter fun ch ↦ ch.getD t false).length
    set rhs := ((List.range m).map fun t ↦ sizes.getD t 0 - used.getD t 0) ++ [k - (ℓ - 1)]
    set activeCols := ((List.range (ℓ - 1)).flatMap fun i ↦
      if (mode.getD i []).isEmpty then []
      else (validPerInt.getD i []).map fun S ↦ S ++ [true]) ++
      [List.replicate m false ++ [true]]
    have hvg_eq : ∀ i < ℓ - 1, validPerInt.getD i [] =
        allSubs.filter fun S ↦ mndValidSubsetBool G' reps ps i S := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [validPerInt, hi]),
        Option.getD_some]
      simp only [validPerInt, List.getElem_map, List.getElem_range]
    have hcol_len : ∀ col ∈ activeCols, col.length = rhs.length := by
      intro col hcol
      have hrhs_len : rhs.length = m + 1 := by simp [rhs]
      rw [hrhs_len]
      rcases List.mem_append.mp hcol with h1 | h2
      · obtain ⟨i, hi, h1'⟩ := List.mem_flatMap.mp h1
        split_ifs at h1' with he
        · exact nomatch h1'
        · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h1'
          rw [hvg_eq i (List.mem_range.mp hi)] at hS
          simp [(hbits S).mp (List.mem_of_mem_filter hS)]
      · rw [List.mem_singleton.mp h2]; simp
    have hcol_cnt : activeCols.length ≤ 2 * m * 2 ^ m + 1 := by
      have h1 : ((List.range (ℓ - 1)).flatMap fun i ↦
          if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ S ++ [true]).length ≤ (ℓ - 1) * 2 ^ m := by
        rw [List.length_flatMap]
        have hsum : ∀ l : List ℕ,
            (l.map fun i ↦ (if (mode.getD i []).isEmpty then []
              else (validPerInt.getD i []).map fun S ↦ S ++ [true]).length).sum ≤
            l.length * 2 ^ m := by
          intro l; induction l with
          | nil => simp
          | cons a xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hlen_a : (if (mode.getD a []).isEmpty then ([] : List (List Bool))
                else (validPerInt.getD a []).map fun S ↦ S ++ [true]).length ≤ 2 ^ m := by
              split_ifs
              · exact Nat.zero_le _
              · rw [List.length_map]
                by_cases ha : a < ℓ - 1
                · rw [hvg_eq a ha]; exact (List.length_filter_le _ _).trans hallSubs_len
                · rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by simp [validPerInt]; omega)]
                  exact Nat.zero_le _
            nlinarith
        exact (hsum _).trans (by rw [List.length_range])
      simp only [activeCols, List.length_append, List.length_singleton]
      have : (ℓ - 1) * 2 ^ m ≤ 2 * m * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
      omega
    have hP_dp : (2 * activeCols.length + 1) ^ rhs.length ≤ P := by
      have hrhs_len : rhs.length = m + 1 := by simp [rhs]
      rw [hrhs_len]
      have hbase : 2 * activeCols.length + 1 ≤ 2 ^ (2 * m + 3) := by
        have h1 : 2 * (2 * m * 2 ^ m + 1) + 1 = 4 * m * 2 ^ m + 3 := by ring
        have h2 : 4 * m * 2 ^ m ≤ 2 ^ (m + 2) * 2 ^ m := by
          have : 4 * m ≤ 2 ^ (m + 2) := by
            have := Nat.lt_two_pow_self (n := m); rw [pow_succ', pow_succ']; omega
          exact Nat.mul_le_mul_right _ this
        have h3 : 2 ^ (m + 2) * 2 ^ m = 2 ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
        have h4 : 3 ≤ 2 ^ (2 * m + 2) := by
          have := Nat.one_le_two_pow (n := 2 * m); rw [pow_succ', pow_succ']; omega
        rw [pow_succ' 2 (2 * m + 2)]; omega
      calc (2 * activeCols.length + 1) ^ (m + 1)
          ≤ (2 ^ (2 * m + 3)) ^ (m + 1) := Nat.pow_le_pow_left hbase _
        _ = 2 ^ ((2 * m + 3) * (m + 1)) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ (10 * (m + 1) ^ 2 + 10) := Nat.pow_le_pow_right (by decide) (by nlinarith)
        _ ≤ P := hP
    have hrhs_lt : ∀ b ∈ rhs, b < 2 ^ B := by
      intro b hb
      rcases List.mem_append.mp hb with h1 | h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
        have htm : t < m := List.mem_range.mp ht
        have hsz_le : sizes.getD t 0 ≤ V.length := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa [sizes] using htm),
            Option.getD_some, getElem_mndTypeSizes]
          exact List.length_filter_le _ _
        omega
      · rw [List.mem_singleton.mp h2]; omega
    obtain ⟨y, hyl, _, hysum⟩ := (bitCarrySolve_eq_true_iff hcol_len hrhs_lt hP_dp).mp hmode_ok
    let blocks : List (List (List Bool)) := (List.range (ℓ - 1)).map fun i ↦
      if (mode.getD i []).isEmpty then [] else validPerInt.getD i []
    let offsets (i : ℕ) : ℕ := ((blocks.take i).map List.length).sum
    let xActive (i : ℕ) (S : List Bool) : ℕ :=
      if !(mode.getD i []).isEmpty ∧ S ∈ validPerInt.getD i [] then
        y.getD (offsets i + (validPerInt.getD i []).idxOf S) 0
      else 0
    have hvalid_nd : ∀ i < ℓ - 1, (validPerInt.getD i []).Nodup := fun i hi ↦ by
      rw [hvg_eq i hi]; exact (mndBitstrings_nodup m P).filter _
    let activeFlat := (List.range (ℓ - 1)).flatMap fun i ↦
      if (mode.getD i []).isEmpty then []
      else (validPerInt.getD i []).map fun S ↦ S ++ [true]
    have hflat_sum : ∀ (r : ℕ) (_hr : r < m + 1),
        ((List.range activeFlat.length).map fun j ↦
          if (activeCols.getD j []).getD r false then y.getD j 0 else 0).sum =
        ((List.range (ℓ - 1)).map fun i ↦
          ((validPerInt.getD i []).map fun S ↦
            if (S ++ [true]).getD r false then xActive i S else 0).sum).sum :=
      fun r _ ↦ mndActiveFlat_sum (ℓ - 1) r mode validPerInt [List.replicate m false ++ [true]] y
        hvalid_nd
    have htot_eq : ∀ (r : ℕ) (hr : r < m + 1),
        ((List.range (ℓ - 1)).map fun i ↦
          ((validPerInt.getD i []).map fun S ↦
            if (S ++ [true]).getD r false then xActive i S else 0).sum).sum +
        (if r = m then y.getD activeFlat.length 0 else 0) = rhs[r]'(by simp [rhs]; omega) := by
      intro r hr
      have hs := hysum r (by simp [rhs]; omega)
      have hlen_ac : activeCols.length = activeFlat.length + 1 := by
        change (activeFlat ++ [List.replicate m false ++ [true]]).length = activeFlat.length + 1
        rw [List.length_append, List.length_singleton]
      rw [hlen_ac, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, hflat_sum r hr] at hs
      have hlast_col : activeCols.getD activeFlat.length [] =
          List.replicate m false ++ [true] := by
        change (activeFlat ++ [List.replicate m false ++ [true]]).getD activeFlat.length [] = _
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; omega),
          Option.getD_some, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
      rw [hlast_col] at hs
      have hbit_last : (List.replicate m false ++ [true]).getD r false = decide (r = m) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
          Option.getD_some]
        by_cases hrm : r = m
        · subst hrm; simp
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [hrm]
      rw [hbit_last] at hs
      simpa using hs
    let xVar (F : Finset (Quotient G'.toMixedGraph.mixedTypeSetoid)) (i : Fin (ℓ - 1)) : ℕ :=
      let S := mndOfFinset G V F
      (if mode.getD i.1 [] = S then 1 else 0) + xActive i.1 S
    have hmode_valid : ∀ i : Fin (ℓ - 1),
        mode.getD i.1 [] = [] ∨ mode.getD i.1 [] ∈ validPerInt.getD i.1 [] := by
      intro i
      have h1 := hmentry i.1 (by simp [validPerInt])
      have hm_get : mode.getD i.1 [] = mode[i.1]'(hmlen'.symm ▸ i.2) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmlen'.symm ▸ i.2),
          Option.getD_some]
      have hv_get : validPerInt.getD i.1 [] = validPerInt[i.1]'(by simp [validPerInt]) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [validPerInt]), Option.getD_some]
      rw [hm_get, hv_get]; exact h1
    have hxVar_zero_of_invalid : ∀ (i : Fin (ℓ - 1))
        (F : Finset (Quotient G'.toMixedGraph.mixedTypeSetoid)),
        mndOfFinset G V F ∉ validPerInt.getD i.1 [] → xVar F i = 0 := by
      intro i F hnot
      have hne_m : mode.getD i.1 [] ≠ mndOfFinset G V F := by
        intro heq
        rcases hmode_valid i with hemp | hmem
        · have : (mndOfFinset G V F).length = 0 := by rw [← heq, hemp]; rfl
          rw [mndOfFinset_length] at this; omega
        · exact hnot (heq ▸ hmem)
      simp only [xVar, xActive, hne_m, hnot, and_false, ↓reduceIte, add_zero]
    have hsum_allF : ∀ (i : Fin (ℓ - 1))
        (P_pred : Finset (Quotient G'.toMixedGraph.mixedTypeSetoid) → Prop) [DecidablePred P_pred],
        (∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter P_pred, xVar F i) =
        (if ∃ _ : mode.getD i.1 [] ≠ [],
            P_pred (mndToFinset G V (mode.getD i.1 [])) then 1 else 0) +
        ((validPerInt.getD i.1 []).map fun S ↦
          if P_pred (mndToFinset G V S) then xActive i.1 S else 0).sum := by
      intro i P_pred _
      have hnd_v := hvalid_nd i.1 i.2
      have hsum_add : (∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter P_pred, xVar F i) =
          (∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter P_pred,
            if mode.getD i.1 [] = mndOfFinset G V F then 1 else 0) +
          (∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter P_pred,
            xActive i.1 (mndOfFinset G V F)) := by
        rw [← Finset.sum_add_distrib]
      rw [hsum_add]
      congr 1
      · rcases hmode_valid i with hemp | hmem
        · have h0 : ∀ F, mode.getD i.1 [] ≠ mndOfFinset G V F := fun F heq ↦ by
            have := congrArg List.length heq
            rw [hemp, mndOfFinset_length] at this; simp at this; omega
          rw [Finset.sum_eq_zero (fun F _ ↦ by
            split_ifs with h
            · exact absurd h (h0 F)
            · rfl)]
          split_ifs with h
          · exact absurd hemp h.1
          · rfl
        · have hlen_m : (mode.getD i.1 []).length = m :=
            (hbits _).mp (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ hmem))
          have hne_m : mode.getD i.1 [] ≠ [] := fun h ↦ by rw [h, List.length_nil] at hlen_m; omega
          have hF0 : mndToFinset G V (mode.getD i.1 []) ∈ allTypeSubsets G'.toMixedGraph :=
            mem_allTypeSubsets _ _
          by_cases hP0 : P_pred (mndToFinset G V (mode.getD i.1 []))
          · rw [Finset.sum_eq_single (mndToFinset G V (mode.getD i.1 []))]
            · rw [mndOfFinset_toFinset G V hlen_m]
              split_ifs with h1 h2
              · rfl
              · exact absurd ⟨hne_m, hP0⟩ h2
              · exact absurd rfl h1
              · rfl
            · intro F _ hne
              have hne' : mode.getD i.1 [] ≠ mndOfFinset G V F := fun heq ↦
                hne (by rw [heq, mndToFinset_ofFinset])
              split_ifs with h
              · exact absurd h hne'
              · rfl
            · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hF0, hP0⟩)).elim
          · rw [Finset.sum_eq_zero]
            · split_ifs with h
              · exact absurd h.2 hP0
              · rfl
            · intro F hF
              have hne : mode.getD i.1 [] ≠ mndOfFinset G V F := fun heq ↦
                hP0 (by rw [heq, mndToFinset_ofFinset]; exact (Finset.mem_filter.mp hF).2)
              split_ifs with h
              · exact absurd h hne
              · rfl
      · have h1 : ((validPerInt.getD i.1 []).map fun S ↦
            if P_pred (mndToFinset G V S) then xActive i.1 S else 0).sum =
            ∑ S ∈ (validPerInt.getD i.1 []).toFinset,
              if P_pred (mndToFinset G V S) then xActive i.1 S else 0 := by
          rw [Finset.sum_eq_multiset_sum, List.toFinset_val, List.Nodup.dedup hnd_v,
            Multiset.map_coe, Multiset.sum_coe]
        rw [h1]
        symm
        refine Finset.sum_bij_ne_zero (fun S _ _ ↦ mndToFinset G V S) ?_ ?_ ?_ ?_
        · intro S _ hnz
          refine Finset.mem_filter.mpr ⟨mem_allTypeSubsets _ _, ?_⟩
          by_contra hnp; simp [hnp] at hnz
        · intro S₁ h1 _ S₂ h2 _ heq
          have hl1 := (hbits S₁).mp
            (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp h1))
          have hl2 := (hbits S₂).mp
            (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp h2))
          rw [← mndOfFinset_toFinset G V hl1, ← mndOfFinset_toFinset G V hl2, heq]
        · intro F hF hnz
          have hS_in : mndOfFinset G V F ∈ validPerInt.getD i.1 [] := by
            by_contra hnot
            simp only [xActive, hnot, and_false, ↓reduceIte] at hnz
            exact hnz rfl
          refine ⟨mndOfFinset G V F, List.mem_toFinset.mpr hS_in, ?_, mndToFinset_ofFinset G V F⟩
          simp [mndToFinset_ofFinset G V F, (Finset.mem_filter.mp hF).2, hnz]
        · intro S hS hnz
          have hl := (hbits S).mp
            (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp hS))
          have hP1 : P_pred (mndToFinset G V S) := by by_contra hnp; simp [hnp] at hnz
          simp [hP1, mndOfFinset_toFinset G V hl]
    have hint_sum : ∀ i : Fin (ℓ - 1),
        max 1 (∑ F ∈ allTypeSubsets G'.toMixedGraph, xVar F i) =
        1 + ((validPerInt.getD i.1 []).map fun S ↦ xActive i.1 S).sum := by
      intro i
      have h1 := hsum_allF i (fun _ ↦ True)
      simp only [Finset.filter_true, ↓reduceIte] at h1
      rw [h1]
      rcases hmode_valid i with hemp | hmem
      · have h0 : ∀ S, xActive i.1 S = 0 := fun S ↦ by
          simp only [xActive, hemp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
            false_and, ↓reduceIte]
        have hzero : ((validPerInt.getD i.1 []).map fun S ↦ xActive i.1 S).sum = 0 := by
          simp [h0]
        rw [hzero]
        split_ifs with h
        · exact absurd hemp h.1
        · omega
      · have hlen_m : (mode.getD i.1 []).length = m :=
          (hbits _).mp (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ hmem))
        have hne_m : mode.getD i.1 [] ≠ [] := fun h ↦ by rw [h, List.length_nil] at hlen_m; omega
        split_ifs with h
        · omega
        · exact absurd ⟨hne_m, trivial⟩ h
    let dVal (i : ℕ) : ℕ :=
      if hi : i < ℓ - 1 then max 1 (∑ F ∈ allTypeSubsets G'.toMixedGraph, xVar F ⟨i, hi⟩)
      else 1
    let cVar (j : Fin ℓ) : ℕ := ((List.range j.1).map dVal).sum
    have hcVar_step : ∀ (i : ℕ) (hi : i + 1 < ℓ),
        cVar ⟨i + 1, hi⟩ = cVar ⟨i, by omega⟩ + dVal i := fun i hi ↦ by
      simp only [cVar, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
    have hcVar_le_k : ∀ j : Fin ℓ, cVar j ≤ k := by
      have htot_m := htot_eq m (Nat.lt_succ_self m)
      have hrhs_m : rhs[m]'(by simp [rhs]) = k - (ℓ - 1) := by simp [rhs]
      rw [hrhs_m] at htot_m
      have hsum_d : ((List.range (ℓ - 1)).map dVal).sum ≤ k := by
        have heq_d : ((List.range (ℓ - 1)).map dVal).sum =
            (ℓ - 1) + ((List.range (ℓ - 1)).map fun i ↦
              ((validPerInt.getD i []).map fun S ↦
                if (S ++ [true]).getD m false then xActive i S else 0).sum).sum := by
          have h1 : ∀ l : List ℕ, (∀ i ∈ l, i < ℓ - 1) →
              (l.map dVal).sum = l.length + (l.map fun i ↦
                ((validPerInt.getD i []).map fun S ↦
                  if (S ++ [true]).getD m false then xActive i S else 0).sum).sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a xs ih =>
              intro hlt
              have ha := hlt a List.mem_cons_self
              simp only [List.map_cons, List.sum_cons, List.length_cons,
                ih (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu))]
              simp only [dVal, ha, ↓reduceDIte, hint_sum ⟨a, ha⟩]
              have hm_eq : ((validPerInt.getD a []).map fun S ↦
                    if (S ++ [true]).getD m false then xActive a S else 0) =
                  ((validPerInt.getD a []).map fun S ↦ xActive a S) := by
                apply List.map_congr_left
                intro S hS
                have hSl := (hbits S).mp (List.mem_of_mem_filter (hvg_eq a ha ▸ hS))
                have htm' : (S ++ [true]).getD m false = true := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hSl,
                    Nat.sub_self]; rfl
                rw [htm']; rfl
              rw [hm_eq]; omega
          simpa using h1 (List.range (ℓ - 1)) fun i hi ↦ List.mem_range.mp hi
        rw [heq_d]; omega
      intro j
      have hsub : (List.range j.1).Sublist (List.range (ℓ - 1)) := by
        rw [show List.range j.1 = (List.range (ℓ - 1)).take j.1 by
          rw [List.take_range, Nat.min_eq_left (by omega)]]
        exact List.take_sublist _ _
      exact ((hsub.map dVal).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans hsum_d
    refine ⟨{
      cVar := cVar
      xVar := xVar
      cVar_lt := fun j ↦ Nat.lt_succ_of_le (hcVar_le_k j)
      xVar_le := fun F i ↦ by
        have hi' : i.1 < ℓ - 1 := i.2
        have h1 : xVar F ⟨i.1, hi'⟩ ≤ ∑ S ∈ allTypeSubsets G'.toMixedGraph, xVar S ⟨i.1, hi'⟩ :=
          Finset.single_le_sum (f := fun S ↦ xVar S ⟨i.1, hi'⟩) (fun _ _ ↦ Nat.zero_le _)
            (mem_allTypeSubsets _ F)
        have h2 := hcVar_step i.1 (by omega)
        have h3 := hcVar_le_k ⟨i.1 + 1, by omega⟩
        dsimp only [dVal] at h2; simp only [hi', ↓reduceDIte] at h2
        change xVar F ⟨i.1, hi'⟩ ≤ k
        omega
      cVar_strictMono := fun i hi ↦ by
        change cVar ⟨i, _⟩ < cVar ⟨i + 1, hi⟩
        have hi' : i + 1 < ℓ := hi
        rw [hcVar_step i hi']
        dsimp only [dVal]; simp only [show i < ℓ - 1 by omega, ↓reduceDIte]
        omega
      interval_cap := fun i ↦ by
        have hi' : i.1 < ℓ - 1 := i.2
        change ∑ S ∈ allTypeSubsets G'.toMixedGraph, xVar S ⟨i.1, hi'⟩ ≤
          cVar ⟨i.1 + 1, by omega⟩ - cVar ⟨i.1, by omega⟩
        rw [hcVar_step i.1 (by omega)]
        dsimp only [dVal]; simp only [hi', ↓reduceDIte]
        omega
      lower_zero := fun C ↦ by
        apply Finset.sum_eq_zero; intro i hi
        apply Finset.sum_eq_zero; intro F hF
        apply hxVar_zero_of_invalid i F
        intro hmem
        rw [hvg_eq i.1 i.2, List.mem_filter] at hmem
        have hval := (mndValidSubsetBool_iff hps_len hps_ord i.1 (mndOfFinset_length G V F)).mp
          hmem.2
        simp only [Finset.mem_filter] at hF hi
        have hC_in : C ∈ mndToFinset G V (mndOfFinset G V F) := by
          rw [mndToFinset_ofFinset]; exact hF.2
        have hrange := hval.2.1 C hC_in
        have hilt := hi.2
        omega
      upper_zero := fun C ↦ by
        apply Finset.sum_eq_zero; intro i hi
        apply Finset.sum_eq_zero; intro F hF
        apply hxVar_zero_of_invalid i F
        intro hmem
        rw [hvg_eq i.1 i.2, List.mem_filter] at hmem
        have hval := (mndValidSubsetBool_iff hps_len hps_ord i.1 (mndOfFinset_length G V F)).mp
          hmem.2
        simp only [Finset.mem_filter] at hF hi
        have hC_in : C ∈ mndToFinset G V (mndOfFinset G V F) := by
          rw [mndToFinset_ofFinset]; exact hF.2
        have hrange := hval.2.1 C hC_in
        have hige := hi.2
        omega
      edge_zero := fun i F ⟨C₁, hC₁, C₂, hC₂, hte⟩ ↦ by
        apply hxVar_zero_of_invalid i F
        intro hmem
        rw [hvg_eq i.1 i.2, List.mem_filter] at hmem
        have hval := (mndValidSubsetBool_iff hps_len hps_ord i.1 (mndOfFinset_length G V F)).mp
          hmem.2
        exact hval.2.2 C₁ (by rw [mndToFinset_ofFinset]; exact hC₁)
          C₂ (by rw [mndToFinset_ofFinset]; exact hC₂) hte
      clique_size := fun C ↦ by
        let t := eT.symm C
        have hC_eq : C = eT t := (eT.apply_symm_apply C).symm
        have hall_i : (∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) ↦
              (p.low C).1 ≤ i.1 ∧ i.1 < (p.high C).1),
            ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ C ∈ F), xVar F i) =
            ∑ i : Fin (ℓ - 1),
              ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ C ∈ F), xVar F i := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni ↦ ?_
          apply Finset.sum_eq_zero; intro F hF
          apply hxVar_zero_of_invalid i F
          intro hmem
          rw [hvg_eq i.1 i.2, List.mem_filter] at hmem
          have hval := (mndValidSubsetBool_iff hps_len hps_ord i.1 (mndOfFinset_length G V F)).mp
            hmem.2
          have hr := hval.2.1 C (by rw [mndToFinset_ofFinset]; exact (Finset.mem_filter.mp hF).2)
          exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        have hsum_f : (∑ i : Fin (ℓ - 1),
            ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ C ∈ F), xVar F i) =
            used.getD t.1 0 + ((List.range (ℓ - 1)).map fun i ↦
              ((validPerInt.getD i []).map fun S ↦
                if (S ++ [true]).getD t.1 false then xActive i S else 0).sum).sum := by
          have hrew : ∀ i : Fin (ℓ - 1),
              (∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ C ∈ F), xVar F i) =
              (if (mode.getD i.1 []).getD t.1 false = true then 1 else 0) +
              ((validPerInt.getD i.1 []).map fun S ↦
                if (S ++ [true]).getD t.1 false then xActive i.1 S else 0).sum := by
            intro i
            rw [hsum_allF i (fun F ↦ C ∈ F)]
            congr 1
            · have hiff : (∃ _ : mode.getD i.1 [] ≠ [], C ∈ mndToFinset G V (mode.getD i.1 [])) ↔
                  (mode.getD i.1 []).getD t.1 false = true := by
                unfold mndToFinset
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, t, eT]
                constructor
                · exact fun ⟨_, h⟩ ↦ h
                · intro h
                  refine ⟨fun hemp ↦ ?_, h⟩
                  rw [hemp] at h
                  exact Bool.false_ne_true h
              simp only [hiff]
            · congr 1
              apply List.map_congr_left
              intro S hS
              have hSl := (hbits S).mp (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ hS))
              have hget : (S ++ [true]).getD t.1 false = S.getD t.1 false := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (hSl.symm ▸ t.2)]
              unfold mndToFinset
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, t, eT, hget]
          simp_rw [hrew, Finset.sum_add_distrib]
          congr 1
          · have hu_get : used.getD t.1 0 = (mode.filter fun ch ↦ ch.getD t.1 false).length := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem
                  (by simp only [used, List.length_map, List.length_range]; exact t.2),
                Option.getD_some]
              simp only [used, List.getElem_map, List.getElem_range]
            rw [hu_get, filter_getD_length_eq_sum mode t.1]
            refine Finset.sum_bij (fun i _ ↦ ⟨i.1, hmlen'.symm ▸ i.2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := mode.length)) h))
              (fun j _ ↦ ⟨⟨j.1, hmlen' ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ by
                have hm : mode.getD i.1 [] = mode[i.1]'(hmlen'.symm ▸ i.2) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmlen'.symm ▸ i.2),
                    Option.getD_some]
                rw [hm]
          · exact sum_fin_eq_sum_range (ℓ - 1) fun i ↦
              ((validPerInt.getD i []).map fun S ↦
                if (S ++ [true]).getD t.1 false then xActive i S else 0).sum
        have htot_t := htot_eq t.1 (Nat.lt_succ_of_lt t.2)
        have hne_tm : t.1 ≠ m := Nat.ne_of_lt t.2
        simp only [hne_tm, ↓reduceIte, add_zero] at htot_t
        have hrhs_t : rhs[t.1]'(by simp [rhs]; omega) = sizes.getD t.1 0 - used.getD t.1 0 := by
          have ht_lt :
              t.1 < ((List.range m).map fun k ↦ sizes.getD k 0 - used.getD k 0).length := by
            simp only [List.length_map, List.length_range]; exact t.2
          simp only [rhs, List.getElem_append_left ht_lt, List.getElem_map, List.getElem_range]
        rw [hrhs_t] at htot_t
        have hused_le := hused_ok t.1 t.2
        have hsz_eq : sizes.getD t.1 0 = (typeClassFinset G'.toMixedGraph C).card := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [sizes, length_mndTypeSizes]; exact t.2),
            Option.getD_some, hC_eq]
          exact mndTypeSizes_getElem hnd t
        have hfinal : (∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) ↦
              (p.low C).1 ≤ i.1 ∧ i.1 < (p.high C).1),
            ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ C ∈ F), xVar F i) =
            (typeClassFinset G'.toMixedGraph C).card := by
          rw [hall_i, hsum_f]; omega
        refine Eq.trans ?_ hfinal
        refine Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl)
          fun _ _ ↦
            Finset.sum_congr (by ext F; simp only [Finset.mem_filter]; rfl) fun _ _ ↦ rfl }⟩

end Papers.arxiv_2604_15274

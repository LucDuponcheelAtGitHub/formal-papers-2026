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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2606_05245.OutputChangeLowerBound

/-!
# Array Binary Search and Non-Compact Lazy Deletion

This module formalizes Section 7.2 (`\label{thm:binsearch}`,
lines 1208–1279) of `preisach_unified_NN.tex` (`arXiv:2606.05245v2`,
*The Extremum Stack as Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic
Foundations and Online Complexity* by Piotr Frydrych) over `Array`,
`DeterministicOnlineCompactRepr`, `OnlineCompactAlgo`, `Dynamics.ExtremumStack`, and
`Computability.prefixComplexity`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations and source correspondence (`preisach_unified_NN.tex`, lines 1208–1279)

- **Theorem 7.8 (`\label{thm:binsearch}`, lines 1216–1264)**:
  - Random-access `Array` binary search: `arrayBinarySearchPredWithOps`,
    `arrayBinarySearchDom`, `arrayBinarySearchDomComps`, `arrayBinarySearchDom_eq_domBoundary`,
    `arrayBinarySearchDomComps_le_clog` (bound `Nat.clog 2 (arr.size + 1)` comparisons).
  - Compact online binary-search algorithm $\mathcal{A}_{\mathrm{bs}}$ (`binSearchStepWithOps`,
    `binSearchStep`, `binSearchComps`, `binSearchDelCost`, `binSearchStepCost`, `binSearchRun`,
    `binSearchAlgo`, `binSearchAlgoGeneral`), realizing `DeterministicOnlineCompactRepr L` and
    `OnlineCompactAlgo α` over any linearly ordered domain `α`.
  - Per-step $O(\log k + d)$, adversarial $\Theta(k)$, and unconditional $O(n \log n)$ cumulative
    bounds over arbitrary totally ordered domains and grids (`binSearchDelCost_le_size`,
    `total_binSearchDelCost_le`, `binSearchStepCost_le`, `binSearchStepCost_adversarial`,
    `binSearchStepCost_adversarial_of_orderEmbedding`, `total_binSearchStepCost_le`,
    `total_binSearchStepCost_le_nlogn`, `binarySearch_complexity_theorem`,
    `binarySearch_complexity_theorem_general`).
- **Remark 7.9 (`\label{rem:wipe_info}`, lines 1266–1278)**:
  - Non-compact lazy deletion (`lazyWipeTagged`, `activePairs_lazyWipeTagged`,
    `deadPairCount_lazyWipeTagged`, `not_isCompactTagged_lazyWipeTagged`) and Kolmogorov
    $\mathcal{R}$-minimality violation via `InformationTheory.IsPrefixFree.natCard_length_le`
    (`LazyHistoryState`, `lazyHistoryStep`, `lazyHistoryRun`, `lazyCycleWord`,
    `not_isRMinimalRepr_lazyHistoryRun`).

## Formalization notes

None in Section 7.2. Notice Theorem 7.8(1) mentions $\lceil \log_2 k \rceil$ comparisons in informal
prose; on a nonempty stack of depth $k = 1$, inspecting the single pair requires $1 =
\lceil \log_2(1 + 1) \rceil$ comparison, so the exact universal upper bound is
`Nat.clog 2 (k + 1)`.
-/

public section

namespace Papers.arxiv_2606_05245

open Computability Dynamics InformationTheory

section ArrayBinarySearch

/-- Fuel-bounded binary search on half-open interval `[lo, hi)` of `arr : Array β`, returning
`(boundaryIdx, comparisonCount)` for a monotone `false`-then-`true` predicate `q : β → Bool`. -/
def arrayBinarySearchPredAux {β : Type*} (arr : Array β) (q : β → Bool) :
    ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if _h : lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < arr.size then
        if q arr[mid] then
          let res := arrayBinarySearchPredAux arr q fuel lo mid
          (res.1, 1 + res.2)
        else
          let res := arrayBinarySearchPredAux arr q fuel (mid + 1) hi
          (res.1, 1 + res.2)
      else
        (lo, 0)
    else
      (lo, 0)

/-- Binary search on `arr : Array β` for the first index where monotone `q` holds, returning
`(boundaryIdx, comparisonCount)`. -/
def arrayBinarySearchPredWithOps {β : Type*} (arr : Array β) (q : β → Bool) : ℕ × ℕ :=
  arrayBinarySearchPredAux arr q arr.size 0 arr.size

/-- Definitional expansion of `arrayBinarySearchPredWithOps`. -/
theorem arrayBinarySearchPredWithOps_def {β : Type*} (arr : Array β) (q : β → Bool) :
    arrayBinarySearchPredWithOps arr q = arrayBinarySearchPredAux arr q arr.size 0 arr.size := by
  unfold arrayBinarySearchPredWithOps
  rfl

/-- `arrayBinarySearchPredWithOps` on `#[]` returns `(0, 0)`. -/
@[simp, grind =]
theorem arrayBinarySearchPredWithOps_empty {β : Type*} (q : β → Bool) :
    arrayBinarySearchPredWithOps (#[] : Array β) q = (0, 0) := by
  rw [arrayBinarySearchPredWithOps_def]
  rfl

private lemma takeWhile_not_eq_iff {β : Type*} (arr : Array β) (q : β → Bool)
    (hq : ∀ ⦃i j : ℕ⦄ (hi : i < arr.size) (hj : j < arr.size), i < j →
      q (arr[i]'hi) = true → q (arr[j]'hj) = true) :
    let k := (arr.toList.takeWhile (fun x ↦ !q x)).length
    ∀ ⦃i : ℕ⦄ (hi : i < arr.size), (q (arr[i]'hi) = true ↔ k ≤ i) := by
  intro k i hi
  have htake : arr.toList.takeWhile (fun x ↦ !q x) = arr.toList.take k := by
    conv_rhs =>
      rw [← List.takeWhile_append_dropWhile (p := fun x ↦ !q x) (l := arr.toList)]
    exact List.take_left.symm
  constructor
  · intro hqi
    by_contra hik
    have hik' : i < k := lt_of_not_ge hik
    have hmem : arr[i] ∈ arr.toList.takeWhile (fun x ↦ !q x) := by
      rw [htake]
      have hi_len : i < (arr.toList.take k).length := by
        simp [List.length_take, k]
        omega
      have hget : (arr.toList.take k)[i] = arr[i] := by simp
      rw [← hget]
      exact List.getElem_mem hi_len
    have hnotq := List.mem_takeWhile_imp hmem
    simp [hqi] at hnotq
  · intro hki
    have hk_lt : k < arr.size := lt_of_le_of_lt hki hi
    have hdrop_ne : arr.toList.dropWhile (fun x ↦ !q x) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length
        (List.takeWhile_append_dropWhile (p := fun x ↦ !q x) (l := arr.toList))
      rw [hnil, List.append_nil, Array.length_toList] at hlen
      change k = arr.size at hlen
      omega
    have hhead : (arr.toList.dropWhile (fun x ↦ !q x)).head hdrop_ne = arr[k] := by
      have hsp := List.takeWhile_append_dropWhile (p := fun x ↦ !q x) (l := arr.toList)
      have hdrop_eq : arr.toList.drop k = arr.toList.dropWhile (fun x ↦ !q x) := by
        conv_lhs => rw [← hsp]
        exact List.drop_left
      have hh : (arr.toList.drop k).head (by rw [hdrop_eq]; exact hdrop_ne) = arr.toList[k] := by
        simp [List.head_drop]
      simpa [hdrop_eq] using hh
    have hqk_false : (!q arr[k]) = false := by
      rw [← hhead]
      exact ExtremumStack.head_dropWhile_not (fun x ↦ !q x) arr.toList hdrop_ne
    have hqk : q arr[k] = true := by simpa using hqk_false
    rcases eq_or_lt_of_le hki with rfl | hlt
    · exact hqk
    · exact hq hk_lt hi hlt hqk

private lemma arrayBinarySearchPredAux_fst_eq {β : Type*} (arr : Array β) (q : β → Bool)
    (k : ℕ) (hk : ∀ ⦃i : ℕ⦄ (hi : i < arr.size), (q (arr[i]'hi) = true ↔ k ≤ i))
    (hk_le : k ≤ arr.size) :
    ∀ fuel lo hi : ℕ,
      lo ≤ k → k ≤ hi → hi ≤ arr.size → hi - lo ≤ fuel →
      (arrayBinarySearchPredAux arr q fuel lo hi).1 = k
  | 0, lo, hi, hlo, hhi, _, hfuel => by
    unfold arrayBinarySearchPredAux
    omega
  | fuel + 1, lo, hi, hlo, hhi, hlen, hfuel => by
    unfold arrayBinarySearchPredAux
    split_ifs with hlt
    · dsimp only
      split_ifs with hmid hcmp
      · have hle : k ≤ (lo + hi) / 2 := (hk hmid).mp hcmp
        exact arrayBinarySearchPredAux_fst_eq arr q k hk hk_le fuel lo ((lo + hi) / 2)
          hlo hle (by omega) (by omega)
      · have hnot : ¬ (k ≤ (lo + hi) / 2) := fun h ↦ by
          have ht := (hk hmid).mpr h
          exact hcmp ht
        exact arrayBinarySearchPredAux_fst_eq arr q k hk hk_le fuel ((lo + hi) / 2 + 1) hi
          (by omega) hhi hlen (by omega)
      · omega
    · omega

private lemma arrayBinarySearchPredAux_snd_le_clog {β : Type*} (arr : Array β) (q : β → Bool) :
    ∀ fuel lo hi : ℕ, (arrayBinarySearchPredAux arr q fuel lo hi).2 ≤ Nat.clog 2 (hi - lo + 1)
  | 0, _, _ => by
    unfold arrayBinarySearchPredAux
    exact Nat.zero_le _
  | fuel + 1, lo, hi => by
    unfold arrayBinarySearchPredAux
    split_ifs with hlt
    · dsimp only
      split_ifs with hmid hcmp
      · have ih := arrayBinarySearchPredAux_snd_le_clog arr q fuel lo ((lo + hi) / 2)
        have h1 : 1 < hi - lo + 1 := by omega
        rw [Nat.clog_of_one_lt one_lt_two h1]
        have hmono : Nat.clog 2 ((lo + hi) / 2 - lo + 1) ≤
            Nat.clog 2 ((hi - lo + 1 + 2 - 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        omega
      · have ih := arrayBinarySearchPredAux_snd_le_clog arr q fuel ((lo + hi) / 2 + 1) hi
        have h1 : 1 < hi - lo + 1 := by omega
        rw [Nat.clog_of_one_lt one_lt_two h1]
        have hmono : Nat.clog 2 (hi - ((lo + hi) / 2 + 1) + 1) ≤
            Nat.clog 2 ((hi - lo + 1 + 2 - 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        omega
      · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- Domination boundary search $i^* = \min\{i : M_i < u\}$ (Theorem 7.8(1),
line 1241) on `arr : Array (α × α)`, returning `(idx, comparisons)`. -/
def arrayBinarySearchDomWithOps {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    ℕ × ℕ :=
  arrayBinarySearchPredWithOps arr (fun p ↦ decide (p.1 < u))

/-- Boundary index returned by `arrayBinarySearchDomWithOps`. -/
def arrayBinarySearchDom {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) : ℕ :=
  (arrayBinarySearchDomWithOps arr u).1

/-- Number of midpoint comparisons performed by `arrayBinarySearchDomWithOps`. -/
def arrayBinarySearchDomComps {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) : ℕ :=
  (arrayBinarySearchDomWithOps arr u).2

/-- Definitional expansion of `arrayBinarySearchDomWithOps`. -/
theorem arrayBinarySearchDomWithOps_def {α : Type*} [LinearOrder α]
    (arr : Array (α × α)) (u : α) :
    arrayBinarySearchDomWithOps arr u =
      arrayBinarySearchPredWithOps arr (fun p ↦ decide (p.1 < u)) := by
  unfold arrayBinarySearchDomWithOps
  rfl

/-- Characterization of `arrayBinarySearchDom`. -/
@[simp, grind =]
theorem arrayBinarySearchDom_eq {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    arrayBinarySearchDom arr u = (arrayBinarySearchDomWithOps arr u).1 := by
  unfold arrayBinarySearchDom
  rfl

/-- Characterization of `arrayBinarySearchDomComps`. -/
@[simp, grind =]
theorem arrayBinarySearchDomComps_eq {α : Type*} [LinearOrder α]
    (arr : Array (α × α)) (u : α) :
    arrayBinarySearchDomComps arr u = (arrayBinarySearchDomWithOps arr u).2 := by
  unfold arrayBinarySearchDomComps
  rfl

private instance instIsTransFstGtBs {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (fun p q ↦ q.1 < p.1) :=
  ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩

private instance instIsTransSndLtBs {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (fun p q ↦ p.2 < q.2) :=
  ⟨fun _ _ _ hab hbc ↦ lt_trans hab hbc⟩

private lemma arrayBinarySearchPredWithOps_fst_chain {β : Type*} (arr : Array β) (q : β → Bool)
    (hq : ∀ ⦃i j : ℕ⦄ (hi : i < arr.size) (hj : j < arr.size), i < j →
      q (arr[i]'hi) = true → q (arr[j]'hj) = true) :
    (arrayBinarySearchPredWithOps arr q).1 = (arr.toList.takeWhile (fun x ↦ !q x)).length := by
  rw [arrayBinarySearchPredWithOps_def]
  set k := (arr.toList.takeWhile (fun x ↦ !q x)).length
  have hk_le : k ≤ arr.size := by
    have h : k ≤ arr.toList.length := (List.takeWhile_prefix _).length_le
    simpa using h
  exact arrayBinarySearchPredAux_fst_eq arr q k (takeWhile_not_eq_iff arr q hq) hk_le
    arr.size 0 arr.size (Nat.zero_le k) hk_le le_rfl (by omega)

/-- Theorem 7.8(1) (`\label{thm:binsearch}`, lines 1223–1224, 1238–1242): on any array whose pair
maxima strictly decrease ($M_1 > M_2 > \cdots > M_k$), binary search returns
`domBoundary arr.toList u` exactly. -/
theorem arrayBinarySearchDom_eq_domBoundary {α : Type*} [LinearOrder α] {arr : Array (α × α)}
    (hchain : arr.toList.IsChain (fun p q ↦ q.1 < p.1)) (u : α) :
    arrayBinarySearchDom arr u = domBoundary arr.toList u := by
  rw [arrayBinarySearchDom_eq, arrayBinarySearchDomWithOps_def]
  have hmono : ∀ ⦃i j : ℕ⦄ (hi : i < arr.size) (hj : j < arr.size), i < j →
      decide (arr[i].1 < u) = true → decide (arr[j].1 < u) = true := by
    intro i j hi hj hij hqi
    simp only [decide_eq_true_eq] at hqi ⊢
    have hgt : arr[j].1 < arr[i].1 := by
      simpa using List.pairwise_iff_getElem.mp hchain.pairwise i j hi hj hij
    exact hgt.trans hqi
  have hres := arrayBinarySearchPredWithOps_fst_chain arr (fun p ↦ decide (p.1 < u)) hmono
  have hpred : (fun p : α × α ↦ !decide (p.1 < u)) = fun p : α × α ↦ decide (u ≤ p.1) := by
    funext p
    by_cases h : p.1 < u <;> simp [h, not_lt.mp]
  rw [hres, hpred, domBoundary_def]

/-- Theorem 7.8(1) (`\label{thm:binsearch}`, lines 1223–1224, 1242): binary search performs at most
`Nat.clog 2 (arr.size + 1)` comparisons ($O(\log k)$). -/
theorem arrayBinarySearchDomComps_le_clog {α : Type*} [LinearOrder α]
    (arr : Array (α × α)) (u : α) :
    arrayBinarySearchDomComps arr u ≤ Nat.clog 2 (arr.size + 1) := by
  rw [arrayBinarySearchDomComps_eq, arrayBinarySearchDomWithOps_def,
    arrayBinarySearchPredWithOps_def]
  simpa using arrayBinarySearchPredAux_snd_le_clog arr (fun p ↦ decide (p.1 < u))
    arr.size 0 arr.size

/-- Binary search for the upward wiping boundary `wipeBoundary` (`M_i ≤ u`). -/
def arrayBinarySearchWipeWithOps {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    ℕ × ℕ :=
  arrayBinarySearchPredWithOps arr (fun p ↦ decide (p.1 ≤ u))

/-- Binary search for the downward minimum boundary (`u ≤ m_i`). -/
def arrayBinarySearchDownWithOps {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    ℕ × ℕ :=
  arrayBinarySearchPredWithOps arr (fun p ↦ decide (u ≤ p.2))

/-- Single-step update of the binary-search random-access array algorithm
$\mathcal{A}_{\mathrm{bs}}$, returning
`(newArray, binarySearchComparisons, deletedPairsCount)`. -/
def binSearchStepWithOps {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    Array (α × α) × ℕ × ℕ :=
  if hpos : 0 < arr.size then
    let cur := arr[arr.size - 1].2
    if u = cur then
      (arr, 0, 0)
    else if cur < u then
      let res := arrayBinarySearchWipeWithOps arr u
      ((arr.extract 0 res.1).push (u, u), res.2, arr.size - res.1)
    else
      let res := arrayBinarySearchDownWithOps arr u
      let newM := if hidx : res.1 < arr.size then arr[res.1].1 else u
      ((arr.extract 0 res.1).push (newM, u), res.2, arr.size - res.1)
  else
    (#[(u, u)], 0, 0)

/-- Definitional expansion of `binSearchStepWithOps`. -/
theorem binSearchStepWithOps_def {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    binSearchStepWithOps arr u =
      if hpos : 0 < arr.size then
        let cur := arr[arr.size - 1].2
        if u = cur then
          (arr, 0, 0)
        else if cur < u then
          let res := arrayBinarySearchWipeWithOps arr u
          ((arr.extract 0 res.1).push (u, u), res.2, arr.size - res.1)
        else
          let res := arrayBinarySearchDownWithOps arr u
          let newM := if hidx : res.1 < arr.size then arr[res.1].1 else u
          ((arr.extract 0 res.1).push (newM, u), res.2, arr.size - res.1)
      else
        (#[(u, u)], 0, 0) := by
  unfold binSearchStepWithOps
  rfl

/-- Updated array returned by `binSearchStepWithOps`. -/
def binSearchStep {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) : Array (α × α) :=
  (binSearchStepWithOps arr u).1

/-- Number of binary-search comparisons performed in one step of `binSearchStepWithOps`. -/
def binSearchComps {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) : ℕ :=
  (binSearchStepWithOps arr u).2.1

/-- Number of dominated pairs deleted in one step of `binSearchStepWithOps`. -/
def binSearchDelCost {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) : ℕ :=
  (binSearchStepWithOps arr u).2.2

/-- Total single-step cost (comparisons plus deleted pairs) of $\mathcal{A}_{\mathrm{bs}}$. -/
def binSearchStepCost {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) : ℕ :=
  binSearchComps arr u + binSearchDelCost arr u

/-- Characterization of `binSearchStep`. -/
@[simp, grind =]
theorem binSearchStep_eq {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    binSearchStep arr u = (binSearchStepWithOps arr u).1 := by
  unfold binSearchStep
  rfl

/-- Characterization of `binSearchComps`. -/
@[simp, grind =]
theorem binSearchComps_eq {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    binSearchComps arr u = (binSearchStepWithOps arr u).2.1 := by
  unfold binSearchComps
  rfl

/-- Characterization of `binSearchDelCost`. -/
@[simp, grind =]
theorem binSearchDelCost_eq {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    binSearchDelCost arr u = (binSearchStepWithOps arr u).2.2 := by
  unfold binSearchDelCost
  rfl

/-- Definitional expansion of `binSearchStepCost`. -/
theorem binSearchStepCost_def {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α) :
    binSearchStepCost arr u = binSearchComps arr u + binSearchDelCost arr u := by
  unfold binSearchStepCost
  rfl

private lemma arrayBinarySearchWipe_eq {α : Type*} [LinearOrder α] {arr : Array (α × α)}
    (hchain : arr.toList.IsChain (fun p q ↦ q.1 < p.1)) (u : α) :
    (arrayBinarySearchWipeWithOps arr u).1 = wipeBoundary arr.toList u ∧
      (arrayBinarySearchWipeWithOps arr u).2 ≤ Nat.clog 2 (arr.size + 1) := by
  have hmono : ∀ ⦃i j : ℕ⦄ (hi : i < arr.size) (hj : j < arr.size), i < j →
      decide (arr[i].1 ≤ u) = true → decide (arr[j].1 ≤ u) = true := by
    intro i j hi hj hij hqi
    simp only [decide_eq_true_eq] at hqi ⊢
    have hgt : arr[j].1 < arr[i].1 := by
      simpa using List.pairwise_iff_getElem.mp hchain.pairwise i j hi hj hij
    exact hgt.le.trans hqi
  have hres := arrayBinarySearchPredWithOps_fst_chain arr (fun p ↦ decide (p.1 ≤ u)) hmono
  have hpred : (fun p : α × α ↦ !decide (p.1 ≤ u)) = fun p : α × α ↦ decide (u < p.1) := by
    funext p
    by_cases h : p.1 ≤ u <;> simp [h, not_le.mp]
  refine ⟨?_, ?_⟩
  · rw [arrayBinarySearchWipeWithOps, hres, hpred, wipeBoundary_def]
  · rw [arrayBinarySearchWipeWithOps, arrayBinarySearchPredWithOps_def]
    simpa using arrayBinarySearchPredAux_snd_le_clog arr (fun p ↦ decide (p.1 ≤ u))
      arr.size 0 arr.size

private lemma arrayBinarySearchDown_eq {α : Type*} [LinearOrder α] {arr : Array (α × α)}
    (hchain : arr.toList.IsChain (fun p q ↦ p.2 < q.2)) (u : α) :
    (arrayBinarySearchDownWithOps arr u).1 =
        (arr.toList.takeWhile (fun p ↦ decide (p.2 < u))).length ∧
      (arrayBinarySearchDownWithOps arr u).2 ≤ Nat.clog 2 (arr.size + 1) := by
  have hmono : ∀ ⦃i j : ℕ⦄ (hi : i < arr.size) (hj : j < arr.size), i < j →
      decide (u ≤ arr[i].2) = true → decide (u ≤ arr[j].2) = true := by
    intro i j hi hj hij hqi
    simp only [decide_eq_true_eq] at hqi ⊢
    have hlt : arr[i].2 < arr[j].2 := by
      simpa using List.pairwise_iff_getElem.mp hchain.pairwise i j hi hj hij
    exact hqi.trans hlt.le
  have hres := arrayBinarySearchPredWithOps_fst_chain arr (fun p ↦ decide (u ≤ p.2)) hmono
  have hpred : (fun p : α × α ↦ !decide (u ≤ p.2)) = fun p : α × α ↦ decide (p.2 < u) := by
    funext p
    by_cases h : u ≤ p.2 <;> simp [h, not_le.mp]
  refine ⟨?_, ?_⟩
  · rw [arrayBinarySearchDownWithOps, hres, hpred]
  · rw [arrayBinarySearchDownWithOps, arrayBinarySearchPredWithOps_def]
    simpa using arrayBinarySearchPredAux_snd_le_clog arr (fun p ↦ decide (u ≤ p.2))
      arr.size 0 arr.size

private lemma array_extract_zero_toList {β : Type*} (arr : Array β) (k : ℕ) :
    (arr.extract 0 k).toList = arr.toList.take k := by
  simp [Array.toList_extract]

private lemma take_length_takeWhile_arr {β : Type*} (q : β → Bool) (l : List β) :
    l.take (l.takeWhile q).length = l.takeWhile q := by
  conv_lhs =>
    arg 2
    rw [← List.takeWhile_append_dropWhile (p := q) (l := l)]
  exact List.take_left

private lemma list_head_eq_of_eq {β : Type*} {l₁ l₂ : List β} (h : l₁ = l₂) (h₁ : l₁ ≠ [])
    (h₂ : l₂ ≠ []) : l₁.head h₁ = l₂.head h₂ := by
  subst h
  rfl

/-- Complete single-step correctness and cost invariant for `binSearchStepWithOps` whenever
`arr.toList = s.pairs` for `s : ExtremumStack α`: exact state transition, logarithmic comparison
bound `≤ Nat.clog 2 (arr.size + 1)`, bounded deletion `≤ arr.size`, and the exact potential
bound `(s.step u).length + binSearchDelCost arr u ≤ s.length + 1`. -/
theorem binSearchStepWithOps_spec {α : Type*} [LinearOrder α] {arr : Array (α × α)}
    {s : ExtremumStack α} (hs : arr.toList = s.pairs) (u : α) :
    (binSearchStep arr u).toList = (s.step u).pairs ∧
      binSearchComps arr u ≤ Nat.clog 2 (arr.size + 1) ∧
      binSearchDelCost arr u ≤ arr.size ∧
      (s.step u).length + binSearchDelCost arr u ≤ s.length + 1 := by
  have hne : s.pairs ≠ [] := s.nonempty
  have hpos : 0 < arr.size := by
    rw [← Array.length_toList, hs]
    exact List.length_pos_of_ne_nil hne
  have hcur_eq : arr[arr.size - 1].2 = s.currentLevel := by
    have hlast : arr[arr.size - 1] = arr.toList.getLast (by rw [hs]; exact hne) := by
      simp [List.getLast_eq_getElem]
    rw [hlast]
    have hgl : arr.toList.getLast (by rw [hs]; exact hne) = s.pairs.getLast hne :=
      List.getLast_congr _ hne hs
    rw [hgl, ExtremumStack.currentLevel_def, ExtremumStack.topPair_def]
  have hchain1 : arr.toList.IsChain (fun p q ↦ q.1 < p.1) := hs ▸ s.chain_fst
  have hchain2 : arr.toList.IsChain (fun p q ↦ p.2 < q.2) := hs ▸ s.chain_snd
  rw [binSearchStep_eq, binSearchComps_eq, binSearchDelCost_eq, binSearchStepWithOps_def]
  simp only [hpos, ↓reduceDIte]
  rw [hcur_eq]
  rcases lt_trichotomy u s.currentLevel with hlt | heq | hgt
  · have hne_cur : u ≠ s.currentLevel := hlt.ne
    have hng_cur : ¬ s.currentLevel < u := not_lt.mpr hlt.le
    simp only [hne_cur, hng_cur, ↓reduceIte]
    have hdown := arrayBinarySearchDown_eq hchain2 u
    set idx := (arrayBinarySearchDownWithOps arr u).1
    have hidx_eq : idx = (s.pairs.takeWhile (fun p ↦ decide (p.2 < u))).length := by
      rw [hdown.1, hs]
    obtain ⟨hrest, hStepPairs, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
    have hsplit : s.pairs.length =
        idx + (s.pairs.dropWhile (fun p ↦ decide (p.2 < u))).length := by
      have hsp := List.takeWhile_append_dropWhile
        (p := fun p : α × α ↦ decide (p.2 < u)) (l := s.pairs)
      rw [hidx_eq, ← List.length_append, hsp]
    have hidx_lt : idx < arr.size := by
      have hr : 0 < (s.pairs.dropWhile (fun p ↦ decide (p.2 < u))).length :=
        List.length_pos_of_ne_nil hrest
      have hsiz : arr.size = s.pairs.length := by rw [← Array.length_toList, hs]
      omega
    have hhead_eq : (s.pairs.dropWhile (fun p ↦ decide (p.2 < u))).head hrest = arr[idx] := by
      have hdrop : s.pairs.drop idx = s.pairs.dropWhile (fun p ↦ decide (p.2 < u)) := by
        conv_lhs =>
          rw [← List.takeWhile_append_dropWhile
            (p := fun p : α × α ↦ decide (p.2 < u)) (l := s.pairs)]
        rw [hidx_eq]
        exact List.drop_left
      have hh : (s.pairs.drop idx).head (by rw [hdrop]; exact hrest) =
          s.pairs[idx]'(by rw [← Array.length_toList, hs] at hidx_lt; exact hidx_lt) := by
        simp [List.head_drop]
      have harreq : arr[idx] = s.pairs[idx]'(by
          rw [← Array.length_toList, hs] at hidx_lt; exact hidx_lt) := by
        have hget : arr[idx] = arr.toList[idx] := rfl
        rw [hget]
        exact List.getElem_of_eq hs _
      have hcongr : (s.pairs.drop idx).head (by rw [hdrop]; exact hrest) =
          (s.pairs.dropWhile (fun p ↦ decide (p.2 < u))).head hrest :=
        list_head_eq_of_eq hdrop (by rw [hdrop]; exact hrest) hrest
      rw [← hcongr, hh, harreq]
    simp only [hidx_lt, ↓reduceDIte]
    have hpush : ((arr.extract 0 idx).push (arr[idx].1, u)).toList = (s.step u).pairs := by
      have htake_eq : s.pairs.take idx = s.pairs.takeWhile (fun p ↦ decide (p.2 < u)) := by
        rw [hidx_eq]
        exact take_length_takeWhile_arr _ _
      rw [Array.toList_push, array_extract_zero_toList, hs, htake_eq, ← hhead_eq, hStepPairs]
    have hlen_step : (s.step u).length = idx + 1 := by
      simp [ExtremumStack.length_def, hStepPairs, hidx_eq]
    have hlen_arr : arr.size = s.length := by
      rw [← Array.length_toList, hs, ExtremumStack.length_def]
    refine ⟨hpush, hdown.2, Nat.sub_le _ _, by omega⟩
  · simp only [heq, ↓reduceIte]
    rw [ExtremumStack.step_currentLevel]
    exact ⟨hs, Nat.zero_le _, Nat.zero_le _, by omega⟩
  · have hne_cur : u ≠ s.currentLevel := hgt.ne'
    simp only [hne_cur, hgt, ↓reduceIte]
    have hwipe := arrayBinarySearchWipe_eq hchain1 u
    set idx := (arrayBinarySearchWipeWithOps arr u).1
    have hidx_eq : idx = (s.pairs.takeWhile (fun p ↦ decide (u < p.1))).length := by
      rw [hwipe.1, wipeBoundary_def, hs]
    have hStepPairs := (ExtremumStack.stepWithOps_of_gt hgt).1
    have hpush : ((arr.extract 0 idx).push (u, u)).toList = (s.step u).pairs := by
      have htake_eq : s.pairs.take idx = s.pairs.takeWhile (fun p ↦ decide (u < p.1)) := by
        rw [hidx_eq]
        exact take_length_takeWhile_arr _ _
      rw [Array.toList_push, array_extract_zero_toList, hs, htake_eq, hStepPairs]
    have hlen_step : (s.step u).length = idx + 1 := by
      simp [ExtremumStack.length_def, hStepPairs, hidx_eq]
    have hlen_arr : arr.size = s.length := by
      rw [← Array.length_toList, hs, ExtremumStack.length_def]
    have hidx_le : idx ≤ arr.size := by
      rw [hidx_eq, hlen_arr, ExtremumStack.length_def]
      exact (List.takeWhile_prefix _).length_le
    refine ⟨hpush, hwipe.2, Nat.sub_le _ _, by omega⟩

/-- On an upward transition `s.currentLevel < u`, the deletion count `binSearchDelCost arr u`
equals `(stackDeactivatedPairs s u).card` when `arr.toList = s.pairs`. -/
theorem binSearchDelCost_eq_stackDeactivated_of_gt {α : Type*} [LinearOrder α]
    {arr : Array (α × α)} {s : ExtremumStack α} (hs : arr.toList = s.pairs)
    {u : α} (hu : s.currentLevel < u) :
    binSearchDelCost arr u = (stackDeactivatedPairs s u).card := by
  have hne : s.pairs ≠ [] := s.nonempty
  have hpos : 0 < arr.size := by
    rw [← Array.length_toList, hs]
    exact List.length_pos_of_ne_nil hne
  have hcur_eq : arr[arr.size - 1].2 = s.currentLevel := by
    have hlast : arr[arr.size - 1] = arr.toList.getLast (by rw [hs]; exact hne) := by
      simp [List.getLast_eq_getElem]
    rw [hlast, List.getLast_congr _ hne hs, ExtremumStack.currentLevel_def,
      ExtremumStack.topPair_def]
  have hchain1 : arr.toList.IsChain (fun p q ↦ q.1 < p.1) := hs ▸ s.chain_fst
  have hwipe := arrayBinarySearchWipe_eq hchain1 u
  have hoc := stackOutputChange_of_gt s hu
  rw [binSearchDelCost_eq, binSearchStepWithOps_def]
  simp only [hpos, ↓reduceDIte]
  rw [hcur_eq]
  have hne_cur : u ≠ s.currentLevel := hu.ne'
  simp only [hne_cur, hu, ↓reduceIte]
  have hlen_arr : arr.size = s.pairs.length := by rw [← Array.length_toList, hs]
  have hsplit : s.pairs.length =
      (s.pairs.takeWhile (fun p ↦ decide (u < p.1))).length +
        (s.pairs.dropWhile (fun p ↦ decide (u < p.1))).length := by
    have hsp := List.takeWhile_append_dropWhile
      (p := fun p : α × α ↦ decide (u < p.1)) (l := s.pairs)
    rw [← List.length_append, hsp]
  rw [hwipe.1, wipeBoundary_def, hs, hoc.1]
  omega

/-- Online array execution of `binSearchStep` on a nonempty input word `w`. -/
def binSearchRun {α : Type*} [LinearOrder α] (w : NonemptyWord α) : Array (α × α) :=
  let u0 := w.toList.head w.nonempty
  w.toList.tail.foldl binSearchStep #[(u0, u0)]

/-- Definitional expansion of `binSearchRun`. -/
theorem binSearchRun_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    binSearchRun w =
      let u0 := w.toList.head w.nonempty
      w.toList.tail.foldl binSearchStep #[(u0, u0)] := by
  unfold binSearchRun
  rfl

/-- `binSearchRun` on a singleton word `NonemptyWord.singleton x`. -/
@[simp, grind =]
theorem binSearchRun_singleton {α : Type*} [LinearOrder α] (x : α) :
    binSearchRun (NonemptyWord.singleton x) = #[(x, x)] := by
  rw [binSearchRun_def]
  rfl

/-- `binSearchRun` satisfies the online step recurrence
`binSearchRun (w.snoc x) = binSearchStep (binSearchRun w) x`. -/
@[simp, grind =]
theorem binSearchRun_snoc {α : Type*} [LinearOrder α] (w : NonemptyWord α) (x : α) :
    binSearchRun (w.snoc x) = binSearchStep (binSearchRun w) x := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a as =>
    simp [binSearchRun_def, NonemptyWord.snoc_def]

/-- Exact representation invariant: `(binSearchRun w).toList = (extremumStack w).pairs`. -/
theorem binSearchRun_toList {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (binSearchRun w).toList = (extremumStack w).pairs := by
  induction w using NonemptyWord.snocInduction with
  | singleton x =>
    simp [extremumStack_singleton, ExtremumStack.pairs_singleton]
  | snoc w x ih =>
    rw [binSearchRun_snoc, extremumStack_snoc]
    exact (binSearchStepWithOps_spec ih x).1

/-- Size of `binSearchRun w` equals `(extremumStack w).length`. -/
@[simp, grind =]
theorem binSearchRun_size {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (binSearchRun w).size = (extremumStack w).length := by
  rw [← Array.length_toList, binSearchRun_toList, ExtremumStack.length_def]

/-- Binary-search array algorithm $\mathcal{A}_{\mathrm{bs}}$ as a genuine compact
$\mathcal{R}$-minimal online algorithm (`DeterministicOnlineCompactRepr L`). -/
@[expose] def binSearchAlgo (L : ℕ) : DeterministicOnlineCompactRepr L where
  State := Array (PreisachGrid L × PreisachGrid L)
  init x := #[(x, x)]
  step := binSearchStep
  enc arr := encodeGridPairList L arr.toList
  stored arr := arr.toList.map (·, true)
  compact_dead _ := isCompactTagged_of_canonical _
  exact_active w := by
    change (activePairs ((w.toList.tail.foldl binSearchStep
      #[(w.toList.head w.nonempty, w.toList.head w.nonempty)]).toList.map (·, true))).toFinset =
      (extremumStack w).pairs.toFinset
    rw [activePairs_of_canonical, ← binSearchRun_def, binSearchRun_toList]
  rMinimal := by
    refine ⟨⟨id, Computable.id, fun u ↦ ?_⟩, ⟨0, fun u ↦ ?_⟩⟩
    · change encodeGridPairList L (binSearchRun u).toList =
        encodeGridStack L (extremumStack u)
      rw [binSearchRun_toList, encodeGridStack_def]
    · change prefixComplexity (encodeGridPairList L (binSearchRun u).toList) ≤
        prefixComplexity (encodeGridStack L (extremumStack u)) + 0
      rw [binSearchRun_toList, encodeGridStack_def]
      exact Nat.le_refl _

/-- Execution of `binSearchAlgo L` coincides with `binSearchRun`. -/
@[simp, grind =]
theorem binSearchAlgo_run_eq (L : ℕ) (w : NonemptyWord (PreisachGrid L)) :
    (binSearchAlgo L).run w = binSearchRun w := by
  rw [DeterministicOnlineCompactRepr.run_def]
  rfl

/-- General compact online array-backed binary-search algorithm $\mathcal{A}_{\mathrm{bs}}$ as
an `OnlineCompactAlgo α` over any linearly ordered domain `α`. -/
@[expose] def binSearchAlgoGeneral (α : Type*) [LinearOrder α] : OnlineCompactAlgo α where
  State := Array (α × α)
  init x := #[(x, x)]
  step := binSearchStep
  stored arr := arr.toList.map (·, true)
  compact_dead _ := isCompactTagged_of_canonical _
  exact_active w := by
    change (activePairs ((w.toList.tail.foldl binSearchStep
      #[(w.toList.head w.nonempty, w.toList.head w.nonempty)]).toList.map (·, true))).toFinset =
      (extremumStack w).pairs.toFinset
    rw [activePairs_of_canonical, ← binSearchRun_def, binSearchRun_toList]

/-- Execution of `binSearchAlgoGeneral α` coincides with `binSearchRun`. -/
@[simp, grind =]
theorem binSearchAlgoGeneral_run_eq (α : Type*) [LinearOrder α] (w : NonemptyWord α) :
    (binSearchAlgoGeneral α).run w = binSearchRun w := by
  rw [OnlineCompactAlgo.run_def]
  rfl

/-- Theorem 7.8(1) on `binSearchRun w`: comparisons per step are at most
`Nat.clog 2 ((extremumStack w).length + 1)` ($O(\log k)$). -/
theorem binSearchComps_binSearchRun_le_clog {α : Type*} [LinearOrder α]
    (w : NonemptyWord α) (u : α) :
    binSearchComps (binSearchRun w) u ≤ Nat.clog 2 ((extremumStack w).length + 1) := by
  have h := (binSearchStepWithOps_spec (binSearchRun_toList w) u).2.1
  rwa [binSearchRun_size] at h

/-- Theorem 7.8(2): single-step deletion cost never exceeds array size. -/
theorem binSearchDelCost_le_size {α : Type*} [LinearOrder α] (arr : Array (α × α)) (u : α)
    {s : ExtremumStack α} (hs : arr.toList = s.pairs) :
    binSearchDelCost arr u ≤ arr.size :=
  (binSearchStepWithOps_spec hs u).2.2.1

private lemma prefix_ofFn_castSucc_bs {α : Type*} {n : ℕ} (u : Fin (n + 2) → α)
    (t : Fin (n + 1)) :
    (NonemptyWord.ofFn (fun i : Fin (n + 1) ↦ u i.castSucc)).«prefix» t.val =
      (NonemptyWord.ofFn u).«prefix» t.castSucc.val := by
  ext1
  simp only [NonemptyWord.toList_prefix, NonemptyWord.toList_ofFn, Fin.val_castSucc]
  apply List.ext_getElem
  · simp; omega
  · intro i _ _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

/-- Theorem 7.8(2) (`\label{thm:binsearch}`, lines 1225–1227, 1244–1249): over `n` online steps
along any trajectory `u : Fin (n + 1) → α` in any linearly ordered domain `α`, total deletions
by `binSearchRun` never exceed `n` ($O(n)$ total deletion cost). -/
theorem total_binSearchDelCost_le {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    (∑ t : Fin n,
      binSearchDelCost (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
        (u t.succ)) ≤ n := by
  have hsum :
      (∑ t : Fin n,
        binSearchDelCost (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
          (u t.succ)) +
        (extremumStackTrajectory u (Fin.last n)).length ≤
        (extremumStackTrajectory u 0).length + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      let u' : Fin (n + 1) → α := fun i ↦ u i.castSucc
      have hih := ih u'
      have hpref : ∀ t : Fin n,
          (NonemptyWord.ofFn u').«prefix» t.castSucc.val =
            (NonemptyWord.ofFn u).«prefix» t.castSucc.castSucc.val := fun t ↦
        prefix_ofFn_castSucc_bs u t.castSucc
      have hlast_eq :
          extremumStackTrajectory u' (Fin.last n) =
            extremumStackTrajectory u (Fin.last n).castSucc := by
        rw [← extremumStack_prefix_ofFn, ← extremumStack_prefix_ofFn,
          prefix_ofFn_castSucc_bs u (Fin.last n)]
      have hstep := (binSearchStepWithOps_spec
        (binSearchRun_toList ((NonemptyWord.ofFn u).«prefix» (Fin.last n).castSucc.val))
        (u (Fin.last n).succ)).2.2.2
      rw [extremumStack_prefix_ofFn, ← extremumStackTrajectory_succ] at hstep
      have hlast_succ : Fin.last (n + 1) = (Fin.last n).succ := by ext; simp
      rw [Fin.sum_univ_castSucc, hlast_succ]
      have hcongr :
          (∑ t : Fin n,
            binSearchDelCost
              (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.castSucc.val))
              (u t.succ.castSucc)) =
            ∑ t : Fin n,
              binSearchDelCost (binSearchRun ((NonemptyWord.ofFn u').«prefix» t.castSucc.val))
                (u' t.succ) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hpref t]
      have h0 : extremumStackTrajectory u' 0 = extremumStackTrajectory u 0 := by
        simp [extremumStackTrajectory_zero, u']
      rw [hlast_eq, h0] at hih
      dsimp only [Fin.succ_castSucc]
      rw [hcongr]
      omega
  have h1 : (extremumStackTrajectory u 0).length = 1 := by simp
  have hpos : 0 < (extremumStackTrajectory u (Fin.last n)).length :=
    (extremumStackTrajectory u (Fin.last n)).length_pos
  omega

/-- Theorem 7.8(3) (`\label{thm:binsearch}`, line 1228): single-step worst-case cost of
$\mathcal{A}_{\mathrm{bs}}$ is at most `Nat.clog 2 ((extremumStack w).length + 1) + d`, where
`d = binSearchDelCost (binSearchRun w) u`. -/
theorem binSearchStepCost_le {α : Type*} [LinearOrder α] (w : NonemptyWord α) (u : α) :
    binSearchStepCost (binSearchRun w) u ≤
      Nat.clog 2 ((extremumStack w).length + 1) + binSearchDelCost (binSearchRun w) u := by
  rw [binSearchStepCost_def]
  exact Nat.add_le_add_right (binSearchComps_binSearchRun_le_clog w u) _

private lemma binSearchStepCost_of_forall_lt {α : Type*} [LinearOrder α]
    (w : NonemptyWord α) {u : α} (hlt : ∀ p ∈ (extremumStack w).pairs, p.1 < u) :
    let arr := binSearchRun w
    let k := (extremumStack w).length
    arrayBinarySearchDom arr u = 0 ∧
      binSearchDelCost arr u = k ∧
      k ≤ binSearchStepCost arr u ∧
      binSearchStepCost arr u ≤ Nat.clog 2 (k + 1) + k := by
  intro arr k
  have hto : arr.toList = (extremumStack w).pairs := binSearchRun_toList w
  have hchain : arr.toList.IsChain (fun p q ↦ q.1 < p.1) :=
    hto ▸ (extremumStack w).chain_fst
  have hdom : arrayBinarySearchDom arr u = 0 := by
    rw [arrayBinarySearchDom_eq_domBoundary hchain u, hto]
    exact (domBoundary_eq_zero_of_forall_lt hlt).1
  have hcur : (extremumStack w).currentLevel < u :=
    (extremumStack w).currentLevel_le_topMax.trans_lt
      (hlt _ (List.getLast_mem (extremumStack w).nonempty))
  have hdel_deact := binSearchDelCost_eq_stackDeactivated_of_gt hto hcur
  have hdeact := (stackOutputChange_of_forall_lt (extremumStack w) hlt).1
  have hdel : binSearchDelCost arr u = k := by rw [hdel_deact, hdeact]
  have hstep_le := binSearchStepCost_le w u
  rw [hdel] at hstep_le
  have hstep_ge : k ≤ binSearchStepCost arr u := by
    rw [binSearchStepCost_def, hdel]
    omega
  exact ⟨hdom, hdel, hstep_ge, hstep_le⟩

/-- Theorem 7.8(3) (`\label{thm:binsearch}`, lines 1228–1231, 1251–1256): on Theorem 7.4's
adversarial sequence `w = adversarialPrefixWord L k hk_pos hk` ($0 < k$, $2k \le L$) and
`u = PreisachGrid.one L`, domination search returns boundary `0` ($i^* = 1$ in 1-based paper
indexing), deletion cost is `k`, and total step cost satisfies
`k ≤ binSearchStepCost ≤ Nat.clog 2 (k + 1) + k`. -/
theorem binSearchStepCost_adversarial {L k : ℕ} (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    let w := adversarialPrefixWord L k hk_pos hk
    let arr := binSearchRun w
    let u := PreisachGrid.one L
    arrayBinarySearchDom arr u = 0 ∧
      binSearchDelCost arr u = k ∧
      k ≤ binSearchStepCost arr u ∧
      binSearchStepCost arr u ≤ Nat.clog 2 (k + 1) + k := by
  intro w arr u
  have hstack : extremumStack w = adversarialExtremumStack L k hk_pos hk :=
    extremumStack_adversarialPrefixWord L k hk_pos hk
  have hlt : ∀ p ∈ (extremumStack w).pairs, p.1 < u := by
    rw [hstack, pairs_adversarialExtremumStack]
    intro p hp
    exact (adversarialPairs_strict_lt_one hk p hp).2
  have hlen : (extremumStack w).length = k := by
    rw [hstack, length_adversarialExtremumStack]
  simpa only [hlen] using binSearchStepCost_of_forall_lt w hlt

private def gridToFinOrderEmbBs (n : ℕ) : PreisachGrid n ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (PreisachGrid.equivFin n) fun a b hab ↦ by
    change (PreisachGrid.equivFin n a).val < (PreisachGrid.equivFin n b).val
    rw [PreisachGrid.equivFin_apply_val, PreisachGrid.equivFin_apply_val,
      ← PreisachGrid.lt_iff_index_lt]
    exact hab

private lemma extremumStack_cons_head_bs {β : Type*} [LinearOrder β] (w : NonemptyWord β) :
    extremumStack (NonemptyWord.cons (w.toList.head w.nonempty) w) = extremumStack w := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a tl =>
    rw [extremumStack_eq_foldl, extremumStack_eq_foldl]
    simp [ExtremumStack.step_of_eq (ExtremumStack.currentLevel_singleton a).symm]

/-- General-domain Theorem 7.8(3) (`\label{thm:binsearch}`, lines 1228–1231, 1251–1256) via an
order embedding `e : Fin (n + 1) ↪o α` witnessing $|\alpha| \ge n + 1$: for every `n ≥ 2`, there
exist `w : NonemptyWord α` (`w.length = n - 1`) and `uLast : α` on which `binSearchAlgoGeneral α`
finds domination boundary `0`, pays deletion cost `k`, and incurs total step cost satisfying
`k ≤ binSearchStepCost ≤ Nat.clog 2 (k + 1) + k` where `k = if n = 2 then 1 else (n - 1) / 2`. -/
theorem binSearchStepCost_adversarial_of_orderEmbedding {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 2 ≤ n) (e : Fin (n + 1) ↪o α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      let arr := (binSearchAlgoGeneral α).run w
      let k := if n = 2 then 1 else (n - 1) / 2
      w.length = n - 1 ∧
        (extremumStack w).length = k ∧
        arrayBinarySearchDom arr uLast = 0 ∧
        binSearchDelCost arr uLast = k ∧
        k ≤ binSearchStepCost arr uLast ∧
        binSearchStepCost arr uLast ≤ Nat.clog 2 (k + 1) + k := by
  obtain ⟨w0, u0Last, hw0_len, hstack0_len, hlt0⟩ :
      ∃ (w0 : NonemptyWord (PreisachGrid n)) (u0Last : PreisachGrid n),
        w0.length = n - 1 ∧
        (extremumStack w0).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        ∀ p ∈ (extremumStack w0).pairs, p.1 < u0Last := by
    by_cases hn2 : n = 2
    · subst hn2
      refine ⟨NonemptyWord.singleton (PreisachGrid.zero 2), PreisachGrid.one 2, rfl, by simp, ?_⟩
      intro p hp
      rw [extremumStack_singleton, ExtremumStack.pairs_singleton, List.mem_singleton] at hp
      subst hp
      rw [PreisachGrid.lt_iff_index_lt, PreisachGrid.index_zero, PreisachGrid.index_one]
      omega
    · let k : ℕ := (n - 1) / 2
      have hk_pos : 0 < k := by omega
      have hk_le : 2 * k ≤ n := by omega
      let wbase := adversarialPrefixWord n k hk_pos hk_le
      have hwbase_len : wbase.length = 2 * k := length_adversarialPrefixWord n k hk_pos hk_le
      have hstack_base : extremumStack wbase = adversarialExtremumStack n k hk_pos hk_le :=
        extremumStack_adversarialPrefixWord n k hk_pos hk_le
      let w0 := if 2 * k = n - 1 then wbase else
        NonemptyWord.cons (wbase.toList.head wbase.nonempty) wbase
      have hst : extremumStack w0 = adversarialExtremumStack n k hk_pos hk_le := by
        dsimp [w0]
        split_ifs
        · exact hstack_base
        · rw [extremumStack_cons_head_bs, hstack_base]
      refine ⟨w0, PreisachGrid.one n, ?_, ?_, ?_⟩
      · dsimp [w0]; split_ifs <;> simp [hwbase_len] <;> omega
      · simp [hn2, hst, k]
      · rw [hst, pairs_adversarialExtremumStack]
        exact fun p hp ↦ (adversarialPairs_strict_lt_one hk_le p hp).2
  let emb : PreisachGrid n ↪o α := (gridToFinOrderEmbBs n).trans e
  let w : NonemptyWord α := w0.map emb
  let uLast : α := emb u0Last
  have hw_len : w.length = n - 1 := by rw [NonemptyWord.length_map, hw0_len]
  have hstack_len : (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) := by
    rw [← mapOrderEmbedding_extremumStack emb w0, ExtremumStack.length_mapOrderEmbedding,
      hstack0_len]
  have hlt : ∀ p ∈ (extremumStack w).pairs, p.1 < uLast := by
    intro p hp
    rw [← mapOrderEmbedding_extremumStack emb w0, ExtremumStack.pairs_mapOrderEmbedding,
      List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact emb.lt_iff_lt.mpr (hlt0 q hq)
  have hbs := binSearchStepCost_of_forall_lt w hlt
  rw [hstack_len] at hbs
  refine ⟨w, uLast, hw_len, hstack_len, ?_⟩
  simpa only [binSearchAlgoGeneral_run_eq] using hbs

/-- Theorem 7.8(4) (`\label{thm:binsearch}`, lines 1232–1233, 1258–1263): unconditionally over any
trajectory `u : Fin (n + 1) → α` in any linearly ordered domain `α`, total step cost of
$\mathcal{A}_{\mathrm{bs}}$ satisfies `≤ n * Nat.clog 2 (n / 2 + 2) + n`. -/
theorem total_binSearchStepCost_le {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    (∑ t : Fin n,
      binSearchStepCost (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
        (u t.succ)) ≤ n * Nat.clog 2 (n / 2 + 2) + n := by
  have hcmp :
      (∑ t : Fin n,
        binSearchComps (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
          (u t.succ)) ≤ n * Nat.clog 2 (n / 2 + 2) := by
    calc
      (∑ t : Fin n,
          binSearchComps (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
            (u t.succ)) ≤
          ∑ _t : Fin n, Nat.clog 2 (n / 2 + 2) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have h1 := binSearchComps_binSearchRun_le_clog
          ((NonemptyWord.ofFn u).«prefix» t.castSucc.val) (u t.succ)
        have hlen := length_extremumStackTrajectory_le u t.castSucc
        rw [← extremumStack_prefix_ofFn] at hlen
        have ht_le : t.castSucc.val ≤ n := by omega
        exact h1.trans (Nat.clog_mono_right 2 (by omega))
      _ = n * Nat.clog 2 (n / 2 + 2) := by simp
  have hdel := total_binSearchDelCost_le u
  calc
    (∑ t : Fin n,
        binSearchStepCost (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
          (u t.succ)) =
        (∑ t : Fin n,
          binSearchComps (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
            (u t.succ)) +
          ∑ t : Fin n,
            binSearchDelCost (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
              (u t.succ) := by
      simp [binSearchStepCost_def, Finset.sum_add_distrib]
    _ ≤ n * Nat.clog 2 (n / 2 + 2) + n := Nat.add_le_add hcmp hdel

/-- Unconditional $O(n \log n)$ form of Theorem 7.8(4):
`total cost ≤ n * Nat.clog 2 (n + 1) + n` for every `n` and trajectory `u : Fin (n + 1) → α`. -/
theorem total_binSearchStepCost_le_nlogn {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    (∑ t : Fin n,
      binSearchStepCost (binSearchRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
        (u t.succ)) ≤ n * Nat.clog 2 (n + 1) + n := by
  cases n with
  | zero => simp
  | succ m =>
    have hbase := total_binSearchStepCost_le u
    have hlog : Nat.clog 2 ((m + 1) / 2 + 2) ≤ Nat.clog 2 (m + 1 + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hmul := Nat.mul_le_mul_left (m + 1) hlog
    omega

/-- General-domain Theorem 7.8 (`\label{thm:binsearch}`, lines 1216–1264):
`binSearchAlgoGeneral α` maintains a compact online array state over any linearly ordered value
domain `α`, achieving $O(\log k)$ boundary detection, $\le n$ total deletions, $O(\log k + d)$
worst-case per step, and $O(n \log n)$ cumulative cost over any `n` online steps. -/
theorem binarySearch_complexity_theorem_general (α : Type*) [LinearOrder α] :
    (∀ w : NonemptyWord α,
      (binSearchAlgoGeneral α).deadCount ((binSearchAlgoGeneral α).run w) = 0 ∧
      ((binSearchAlgoGeneral α).run w).toList = (extremumStack w).pairs ∧
      ∀ u : α,
        arrayBinarySearchDom ((binSearchAlgoGeneral α).run w) u =
          domBoundary (extremumStack w).pairs u ∧
        arrayBinarySearchDomComps ((binSearchAlgoGeneral α).run w) u ≤
          Nat.clog 2 ((extremumStack w).length + 1) ∧
        binSearchComps ((binSearchAlgoGeneral α).run w) u ≤
          Nat.clog 2 ((extremumStack w).length + 1) ∧
        binSearchDelCost ((binSearchAlgoGeneral α).run w) u ≤ (extremumStack w).length ∧
        binSearchStepCost ((binSearchAlgoGeneral α).run w) u ≤
          Nat.clog 2 ((extremumStack w).length + 1) +
            binSearchDelCost ((binSearchAlgoGeneral α).run w) u) ∧
      (∀ (n : ℕ) (u : Fin (n + 1) → α),
        (∑ t : Fin n,
          binSearchDelCost
            ((binSearchAlgoGeneral α).run ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
            (u t.succ)) ≤ n ∧
        (∑ t : Fin n,
          binSearchStepCost
            ((binSearchAlgoGeneral α).run ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
            (u t.succ)) ≤ n * Nat.clog 2 (n + 1) + n) := by
  refine ⟨fun w ↦ ?_, fun n u ↦ ?_⟩
  · refine ⟨(binSearchAlgoGeneral α).deadCount_run_eq_zero w, ?_, fun u ↦ ?_⟩
    · rw [binSearchAlgoGeneral_run_eq]
      exact binSearchRun_toList w
    · rw [binSearchAlgoGeneral_run_eq]
      have hto := binSearchRun_toList w
      have hdom := arrayBinarySearchDom_eq_domBoundary
        (arr := binSearchRun w) (hto ▸ (extremumStack w).chain_fst) u
      rw [hto] at hdom
      have hdc := arrayBinarySearchDomComps_le_clog (binSearchRun w) u
      rw [binSearchRun_size w] at hdc
      have hdel := binSearchDelCost_le_size (binSearchRun w) u hto
      rw [binSearchRun_size w] at hdel
      exact ⟨hdom, hdc, binSearchComps_binSearchRun_le_clog w u, hdel,
        binSearchStepCost_le w u⟩
  · simpa only [binSearchAlgoGeneral_run_eq] using
      ⟨total_binSearchDelCost_le u, total_binSearchStepCost_le_nlogn u⟩

/-- Unified Theorem 7.8 (`\label{thm:binsearch}`, lines 1216–1264): `binSearchAlgo L` maintains a
compact $\mathcal{R}$-minimal array state achieving $O(\log k)$ boundary detection, $\le n$ total
deletions, $O(\log k + d)$ worst-case per step ($\Theta(k)$ on Theorem 7.4's adversarial sequence),
and $O(n \log n)$ cumulative cost over any `n` online steps. -/
theorem binarySearch_complexity_theorem (L : ℕ) :
    (∀ w : NonemptyWord (PreisachGrid L),
      (binSearchAlgo L).deadCount ((binSearchAlgo L).run w) = 0 ∧
      ((binSearchAlgo L).run w).toList = (extremumStack w).pairs ∧
      ∀ u : PreisachGrid L,
        arrayBinarySearchDom ((binSearchAlgo L).run w) u = domBoundary (extremumStack w).pairs u ∧
        arrayBinarySearchDomComps ((binSearchAlgo L).run w) u ≤
          Nat.clog 2 ((extremumStack w).length + 1) ∧
        binSearchComps ((binSearchAlgo L).run w) u ≤
          Nat.clog 2 ((extremumStack w).length + 1) ∧
        binSearchDelCost ((binSearchAlgo L).run w) u ≤ (extremumStack w).length ∧
        binSearchStepCost ((binSearchAlgo L).run w) u ≤
          Nat.clog 2 ((extremumStack w).length + 1) +
            binSearchDelCost ((binSearchAlgo L).run w) u) ∧
      (∀ (n : ℕ) (u : Fin (n + 1) → PreisachGrid L),
        (∑ t : Fin n,
          binSearchDelCost
            ((binSearchAlgo L).run ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
            (u t.succ)) ≤ n ∧
        (∑ t : Fin n,
          binSearchStepCost
            ((binSearchAlgo L).run ((NonemptyWord.ofFn u).«prefix» t.castSucc.val))
            (u t.succ)) ≤ n * Nat.clog 2 (n + 1) + n) := by
  have hg := binarySearch_complexity_theorem_general (PreisachGrid L)
  refine ⟨fun w ↦ ?_, fun n u ↦ ?_⟩
  · refine ⟨(binSearchAlgo L).deadCount_run_eq_zero w, ?_⟩
    simpa only [binSearchAlgo_run_eq, binSearchAlgoGeneral_run_eq] using (hg.1 w).2
  · simpa only [binSearchAlgo_run_eq, binSearchAlgoGeneral_run_eq] using hg.2 n u

end ArrayBinarySearch

section LazyDeletionNonCompact

/-- Lazy-deletion tagged representation (Remark 7.9, lines 1274–1277):
keeps surviving pairs tagged active (`true`) and retains wiped pairs tagged dead (`false`). -/
def lazyWipeTagged {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) : TaggedRelayStack α :=
  (survivingPrefix π u).map (·, true) ++ (π.drop (domBoundary π u)).map (·, false)

/-- Definitional expansion of `lazyWipeTagged`. -/
theorem lazyWipeTagged_def {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    lazyWipeTagged π u =
      (survivingPrefix π u).map (·, true) ++ (π.drop (domBoundary π u)).map (·, false) := by
  unfold lazyWipeTagged
  rfl

private lemma activePairs_append_bs {α : Type*} (S₁ S₂ : TaggedRelayStack α) :
    activePairs (S₁ ++ S₂) = activePairs S₁ ++ activePairs S₂ := by
  induction S₁ with
  | nil => simp
  | cons e S₁' ih => rcases e with ⟨p, _ | _⟩ <;> simp [ih]

private lemma activePairs_map_false_bs {α : Type*} (π : List (α × α)) :
    activePairs (π.map (·, false)) = [] := by
  induction π with
  | nil => simp
  | cons p π' ih => simp [ih]

private lemma deadPairCount_append_bs {α : Type*} (S₁ S₂ : TaggedRelayStack α) :
    deadPairCount (S₁ ++ S₂) = deadPairCount S₁ + deadPairCount S₂ := by
  induction S₁ with
  | nil => simp
  | cons e S₁' ih =>
    rcases e with ⟨p, _ | _⟩
    · simp only [List.cons_append, deadPairCount_cons_false, ih]
      omega
    · simp [ih]

private lemma deadPairCount_map_false_bs {α : Type*} (π : List (α × α)) :
    deadPairCount (π.map (·, false)) = π.length := by
  induction π with
  | nil => simp
  | cons p π' ih => simp [ih]

/-- Active pairs of `lazyWipeTagged π u` coincide with `survivingPrefix π u`. -/
@[simp, grind =]
theorem activePairs_lazyWipeTagged {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    activePairs (lazyWipeTagged π u) = survivingPrefix π u := by
  rw [lazyWipeTagged_def, activePairs_append_bs, activePairs_of_canonical,
    activePairs_map_false_bs, List.append_nil]

/-- Dead pairs retained in `lazyWipeTagged π u` equal `wipedPairCount π u`. -/
@[simp, grind =]
theorem deadPairCount_lazyWipeTagged {α : Type*} [LinearOrder α] (π : List (α × α)) (u : α) :
    deadPairCount (lazyWipeTagged π u) = wipedPairCount π u := by
  rw [lazyWipeTagged_def, deadPairCount_append_bs, deadPairCount_of_canonical,
    deadPairCount_map_false_bs, Nat.zero_add, List.length_drop, wipedPairCount_def]

/-- Remark 7.9 (`\label{rem:wipe_info}`, lines 1274–1277): whenever at least one pair is wiped
(`0 < wipedPairCount π u`), lazy deletion is non-compact (`¬ IsCompactTagged`). -/
theorem not_isCompactTagged_lazyWipeTagged {α : Type*} [LinearOrder α]
    {π : List (α × α)} {u : α} (hd : 0 < wipedPairCount π u) :
    ¬ IsCompactTagged (lazyWipeTagged π u) := by
  rw [isCompactTagged_def, deadPairCount_lazyWipeTagged]
  exact hd.ne'

/-- Online lazy-deletion state carrying the active stack `active` together with accumulated lazy
dead history `dead`. -/
structure LazyHistoryState (α : Type*) [LinearOrder α] where
  /-- Current active `ExtremumStack`. -/
  active : ExtremumStack α
  /-- Accumulated logically wiped pairs kept lazily in state. -/
  dead : List (α × α)

/-- Encodes `st : LazyHistoryState α` as a `TaggedRelayStack α` (`true` for active, `false` for
accumulated dead pairs). -/
def LazyHistoryState.toTagged {α : Type*} [LinearOrder α] (st : LazyHistoryState α) :
    TaggedRelayStack α :=
  st.active.pairs.map (·, true) ++ st.dead.map (·, false)

/-- Definitional expansion of `LazyHistoryState.toTagged`. -/
theorem LazyHistoryState.toTagged_def {α : Type*} [LinearOrder α] (st : LazyHistoryState α) :
    st.toTagged = st.active.pairs.map (·, true) ++ st.dead.map (·, false) := by
  unfold LazyHistoryState.toTagged
  rfl

/-- `activePairs` of `st.toTagged` recovers `st.active.pairs`. -/
@[simp, grind =]
theorem LazyHistoryState.activePairs_toTagged {α : Type*} [LinearOrder α]
    (st : LazyHistoryState α) :
    activePairs st.toTagged = st.active.pairs := by
  rw [toTagged_def, activePairs_append_bs, activePairs_of_canonical, activePairs_map_false_bs,
    List.append_nil]

/-- `deadPairCount` of `st.toTagged` equals `st.dead.length`. -/
@[simp, grind =]
theorem LazyHistoryState.deadPairCount_toTagged {α : Type*} [LinearOrder α]
    (st : LazyHistoryState α) :
    deadPairCount st.toTagged = st.dead.length := by
  rw [toTagged_def, deadPairCount_append_bs, deadPairCount_of_canonical, deadPairCount_map_false_bs,
    Nat.zero_add]

/-- Online lazy-deletion transition retaining overwritten/wiped pairs in `st.dead` instead of
reclaiming them. -/
def lazyHistoryStep {α : Type*} [LinearOrder α] (st : LazyHistoryState α) (x : α) :
    LazyHistoryState α :=
  if x = st.active.currentLevel then
    st
  else if st.active.currentLevel < x then
    { active := st.active.step x
      dead := st.dead ++ st.active.pairs.dropWhile (fun p ↦ decide (x < p.1)) }
  else
    { active := st.active.step x
      dead := st.dead ++ st.active.pairs.dropWhile (fun p ↦ decide (p.2 < x)) }

/-- Definitional expansion of `lazyHistoryStep`. -/
theorem lazyHistoryStep_def {α : Type*} [LinearOrder α] (st : LazyHistoryState α) (x : α) :
    lazyHistoryStep st x =
      if x = st.active.currentLevel then
        st
      else if st.active.currentLevel < x then
        { active := st.active.step x
          dead := st.dead ++ st.active.pairs.dropWhile (fun p ↦ decide (x < p.1)) }
      else
        { active := st.active.step x
          dead := st.dead ++ st.active.pairs.dropWhile (fun p ↦ decide (p.2 < x)) } := by
  unfold lazyHistoryStep
  rfl

/-- Active component of `lazyHistoryStep st x` equals `st.active.step x`. -/
@[simp, grind =]
theorem lazyHistoryStep_active {α : Type*} [LinearOrder α] (st : LazyHistoryState α) (x : α) :
    (lazyHistoryStep st x).active = st.active.step x := by
  rw [lazyHistoryStep_def]
  split_ifs with heq
  · rw [ExtremumStack.step_of_eq heq]
  · rfl
  · rfl

/-- Online execution of `lazyHistoryStep` on a nonempty word `w`. -/
def lazyHistoryRun {α : Type*} [LinearOrder α] (w : NonemptyWord α) : LazyHistoryState α :=
  w.toList.tail.foldl lazyHistoryStep
    { active := ExtremumStack.singleton (w.toList.head w.nonempty), dead := [] }

/-- Definitional expansion of `lazyHistoryRun`. -/
theorem lazyHistoryRun_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    lazyHistoryRun w =
      w.toList.tail.foldl lazyHistoryStep
        { active := ExtremumStack.singleton (w.toList.head w.nonempty), dead := [] } := by
  unfold lazyHistoryRun
  rfl

/-- `lazyHistoryRun` on a singleton word `NonemptyWord.singleton x`. -/
@[simp, grind =]
theorem lazyHistoryRun_singleton {α : Type*} [LinearOrder α] (x : α) :
    lazyHistoryRun (NonemptyWord.singleton x) =
      { active := ExtremumStack.singleton x, dead := [] } := by
  rw [lazyHistoryRun_def]
  rfl

/-- Step recurrence `lazyHistoryRun (w.snoc x) = lazyHistoryStep (lazyHistoryRun w) x`. -/
@[simp, grind =]
theorem lazyHistoryRun_snoc {α : Type*} [LinearOrder α] (w : NonemptyWord α) (x : α) :
    lazyHistoryRun (w.snoc x) = lazyHistoryStep (lazyHistoryRun w) x := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a as => simp [lazyHistoryRun_def, NonemptyWord.snoc_def]

/-- Active stack maintained by `lazyHistoryRun w` coincides with `extremumStack w`. -/
@[simp, grind =]
theorem lazyHistoryRun_active {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (lazyHistoryRun w).active = extremumStack w := by
  induction w using NonemptyWord.snocInduction with
  | singleton x => simp [extremumStack_singleton]
  | snoc w x ih => rw [lazyHistoryRun_snoc, lazyHistoryStep_active, extremumStack_snoc, ih]

/-- Family of cyclic full-swing words `[1, 0, 1, 0, 1, ..., 0, 1]` on $\mathcal{G}_L$, returning
every cycle to the singleton active stack `[(1, 1)]` while accumulating `2 * m` dead pairs. -/
def lazyCycleWord (L : ℕ) : ℕ → NonemptyWord (PreisachGrid L)
  | 0 => NonemptyWord.singleton (PreisachGrid.one L)
  | m + 1 => ((lazyCycleWord L m).snoc (PreisachGrid.zero L)).snoc (PreisachGrid.one L)

private lemma list_head_eq_of_eq_singleton_bs {α : Type*} {l : List α} (h : l ≠ []) {a : α}
    (hl : l = [a]) : l.head h = a := by
  subst hl
  rfl

private lemma lazyHistoryRun_lazyCycleWord {L : ℕ} (hL : 0 < L) (m : ℕ) :
    (lazyHistoryRun (lazyCycleWord L m)).active =
        ExtremumStack.singleton (PreisachGrid.one L) ∧
      (lazyHistoryRun (lazyCycleWord L m)).dead.length = 2 * m := by
  have hlt_zo : PreisachGrid.zero L < PreisachGrid.one L := by
    rw [PreisachGrid.lt_iff_index_lt, PreisachGrid.index_zero, PreisachGrid.index_one]
    exact hL
  induction m with
  | zero =>
    simp [lazyCycleWord]
  | succ m ih =>
    rcases ih with ⟨hact, hdead⟩
    rw [lazyCycleWord, lazyHistoryRun_snoc, lazyHistoryRun_snoc]
    set st := lazyHistoryRun (lazyCycleWord L m)
    have hcur1 : st.active.currentLevel = PreisachGrid.one L := by
      rw [hact, ExtremumStack.currentLevel_singleton]
    have hpairs1 : st.active.pairs = [(PreisachGrid.one L, PreisachGrid.one L)] := by
      rw [hact, ExtremumStack.pairs_singleton]
    have hne1 : PreisachGrid.zero L ≠ st.active.currentLevel := by
      rw [hcur1]
      exact hlt_zo.ne
    have hng1 : ¬ st.active.currentLevel < PreisachGrid.zero L := by
      rw [hcur1]
      exact not_lt.mpr hlt_zo.le
    have hnot : ¬ (PreisachGrid.one L < PreisachGrid.zero L) := not_lt.mpr hlt_zo.le
    have hstep1 : lazyHistoryStep st (PreisachGrid.zero L) =
        { active := st.active.step (PreisachGrid.zero L)
          dead := st.dead ++ [(PreisachGrid.one L, PreisachGrid.one L)] } := by
      rw [lazyHistoryStep_def]
      simp only [hne1, hng1, ↓reduceIte, hpairs1, List.dropWhile_cons, decide_eq_false hnot]
      rfl
    have hact1_pairs : (st.active.step (PreisachGrid.zero L)).pairs =
        [(PreisachGrid.one L, PreisachGrid.zero L)] := by
      rw [hact]
      have hcur_lt : PreisachGrid.zero L <
          (ExtremumStack.singleton (PreisachGrid.one L)).currentLevel := by
        simpa using hlt_zo
      obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hcur_lt
      have htake : (ExtremumStack.singleton (PreisachGrid.one L)).pairs.takeWhile
          (fun p ↦ decide (p.2 < PreisachGrid.zero L)) = [] := by
        rw [ExtremumStack.pairs_singleton, List.takeWhile_cons, decide_eq_false hnot]
        rfl
      have hdrop : (ExtremumStack.singleton (PreisachGrid.one L)).pairs.dropWhile
          (fun p ↦ decide (p.2 < PreisachGrid.zero L)) =
          [(PreisachGrid.one L, PreisachGrid.one L)] := by
        rw [ExtremumStack.pairs_singleton, List.dropWhile_cons, decide_eq_false hnot]
        rfl
      have hhead := list_head_eq_of_eq_singleton_bs hrest hdrop
      rw [hpairs, htake, hhead]
      rfl
    have hcur2 : (st.active.step (PreisachGrid.zero L)).currentLevel = PreisachGrid.zero L :=
      ExtremumStack.currentLevel_step _ _
    have hlt2 : (st.active.step (PreisachGrid.zero L)).currentLevel < PreisachGrid.one L := by
      rw [hcur2]
      exact hlt_zo
    have hne2 : PreisachGrid.one L ≠ (st.active.step (PreisachGrid.zero L)).currentLevel :=
      hlt2.ne'
    have hact_final : (st.active.step (PreisachGrid.zero L)).step (PreisachGrid.one L) =
        ExtremumStack.singleton (PreisachGrid.one L) := by
      obtain ⟨hpairs2, _⟩ := ExtremumStack.stepWithOps_of_gt hlt2
      ext1
      rw [hpairs2, hact1_pairs, ExtremumStack.pairs_singleton, List.takeWhile_cons,
        decide_eq_false (lt_irrefl (PreisachGrid.one L))]
      rfl
    rw [hstep1, lazyHistoryStep_def]
    dsimp only
    simp only [hne2, hlt2, ↓reduceIte, hact1_pairs]
    refine ⟨hact_final, ?_⟩
    simp [hdead, Nat.mul_succ]

/-- Remark 7.9 (`\label{rem:wipe_info}`, lines 1274–1277): retaining `O(k_dead)` dead pairs in a
non-compact lazy-deletion representation violates exact $\mathcal{R}$-minimality
(`¬ IsRMinimalRepr`) for every positive grid resolution `0 < L`. -/
theorem not_isRMinimalRepr_lazyHistoryRun {L : ℕ} (hL : 0 < L) :
    ¬ IsRMinimalRepr L (fun w ↦ (lazyHistoryRun w).toTagged) (encodeTaggedGridStack L) := by
  intro hR
  obtain ⟨C, hC⟩ := hR.kolmogorov_le
  let refStack : List Bool := encodeGridStack L (ExtremumStack.singleton (PreisachGrid.one L))
  let B : ℕ := prefixComplexity refStack + C
  let encLazy : ℕ → List Bool :=
    fun m ↦ encodeTaggedGridStack L (lazyHistoryRun (lazyCycleWord L m)).toTagged
  have henc_inj : Function.Injective encLazy := by
    intro m₁ m₂ heq
    have htag := encodeTaggedGridStack_injective L heq
    have hd := congrArg deadPairCount htag
    rw [LazyHistoryState.deadPairCount_toTagged, LazyHistoryState.deadPairCount_toTagged,
      (lazyHistoryRun_lazyCycleWord hL m₁).2, (lazyHistoryRun_lazyCycleWord hL m₂).2] at hd
    omega
  have hbound : ∀ m : ℕ, prefixComplexity (encLazy m) ≤ B := by
    intro m
    have hm := hC (lazyCycleWord L m)
    have hstack : extremumStack (lazyCycleWord L m) =
        ExtremumStack.singleton (PreisachGrid.one L) := by
      rw [← lazyHistoryRun_active]
      exact (lazyHistoryRun_lazyCycleWord hL m).1
    rw [hstack] at hm
    exact hm
  let prog : ℕ → List Bool := fun m ↦ Classical.choose (exists_prog_prefixComplexity (encLazy m))
  have hprog_spec : ∀ m : ℕ,
      (prog m).length ≤ B ∧ encLazy m ∈ univPrefixMachine (prog m) [] := by
    intro m
    obtain ⟨hlen, hmem⟩ := Classical.choose_spec (exists_prog_prefixComplexity (encLazy m))
    exact ⟨hlen.le.trans (hbound m), hmem⟩
  let domSet : Set (List Bool) := {p : List Bool | (univPrefixMachine p []).Dom}
  have hpf : IsPrefixFree domSet := isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []
  have hcard_le : Nat.card {p : List Bool | p ∈ domSet ∧ p.length ≤ B} ≤ 2 ^ B :=
    hpf.natCard_length_le B
  have hfin : Finite {p : List Bool | p ∈ domSet ∧ p.length ≤ B} :=
    (Computability.finite_mem_and_length_le domSet B).to_subtype
  let f : Fin (2 ^ B + 1) → {p : List Bool | p ∈ domSet ∧ p.length ≤ B} := fun m ↦
    ⟨prog m.1,
      ⟨Part.dom_iff_mem.mpr ⟨encLazy m.1, (hprog_spec m.1).2⟩, (hprog_spec m.1).1⟩⟩
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hm
    have hpeq : prog m₁.1 = prog m₂.1 := congrArg Subtype.val hm
    have h1 : encLazy m₁.1 ∈ univPrefixMachine (prog m₁.1) [] := (hprog_spec m₁.1).2
    have h2 : encLazy m₂.1 ∈ univPrefixMachine (prog m₁.1) [] := by
      rw [hpeq]
      exact (hprog_spec m₂.1).2
    have henc : encLazy m₁.1 = encLazy m₂.1 := Part.mem_unique h1 h2
    exact Fin.ext (henc_inj henc)
  have hnat := @Nat.card_le_card_of_injective _ _ hfin f hf_inj
  rw [Nat.card_fin] at hnat
  omega

end LazyDeletionNonCompact

end Papers.arxiv_2606_05245

end


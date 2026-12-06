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

public import PaperLib.Data.Tree.TwoThreeSplit
public import Papers.arxiv_2606_05245.OutputChangeLowerBound

/-!
# Finger-Tree Preisach Extremum Stack Update and Worst-Case Complexity

This module formalizes Section 7.3 (`\label{sec:ftree}`, lines 1280–1446) of
`preisach_unified_NN.tex` (`arXiv:2606.05245v2`, Piotr Frydrych,
*The Extremum Stack as Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic
Foundations and Online Complexity*) over `Data.TwoThreeTree` and `Dynamics.ExtremumStack`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

- **Definition 7.10 (`\label{def:ftree}`, lines 1289–1330)**: `ExtremumSummary`, `pairSummary`,
  `ExtremumTree`, monotone predicates (`domPred`, `wipePred`, `downPred`) with `findPrefixIdx`
  characterizations, and $O(\log k)$ tree operations (`ftreeSearchWithOps`, `ftreeSearch`,
  `ftreeSplitDomWithOps`, `ftreeSplitDom`, `ftreePushWithOps`, `ftreePush`,
  `ftreeViewFirstWithOps`, `ftreeViewFirst`, `ftreeViewLastWithOps`, `ftreeViewLast`,
  `ftreeFindMin`).
- **Algorithm 2 (`\label{alg:ftree}`, lines 1332–1371)**: genuine structural $O(\log k)$ online
  update (`fingerTreeStepWithOps`, `fingerTreeStep`, `fingerTreeStepOps`, `fingerTreeRun`),
  invariant proofs (`fingerTreeStepWithOps_spec`, `fingerTreeRun_spec`), compact algorithm witnesses
  (`fingerTreeAlgo`, `fingerTreeAlgoGeneral`), and reversal analysis (`printedV2Alg2Reversal`,
  `isStrictExtremumStack_printedV2Alg2Reversal_wipe`,
  `not_isStrictExtremumStack_printedV2Alg2Reversal_noWipe`, `fingerTreeStep_noWipe_repair`).
- **Theorem 7.11 (`\label{thm:ftree}`, lines 1373–1437)**: $O(\log k)$ worst-case visits including
  global wipes (`fingerTree_stepOps_le_clog`, `fingerTree_globalWipe_le_clog`), exact $\Theta(d)$
  Definition 7.3 output changes (`fingerTree_outputChanges_eq_wipedCount`,
  `fingerTree_outputChanges_eq_deactivated`, `fingerTree_outputChanges_eq_deactivated_general`),
  $O(k)$ space (`fingerTreeRun_nodeCount_le`), and full witnesses (`fingerTree_exact_worstCase`,
  `fingerTree_exact_worstCase_general`).
- **Remark 7.12 (Comparison with buffer-based approaches, lines 1439–1446)**: `LazyBufferStack`,
  `LazyBufferStack.flushAll`, `LazyBufferStack.flushAll_spec`, `remark_buffer_comparison`.

## Formalization notes

- **`\label{alg:ftree}` reversal block (`preisach_unified_NN.tex:1350–1366`)**: In `v2`, Algorithm 2
  replaces `T.FindMin()` with `T_suf.ViewFirst().m` on wipes (`T_suf ≠ ∅`), which inherits
  $m_{i^*}$ and preserves `IsStrictExtremumStack` on $\mathcal{G}_8$
  (`isStrictExtremumStack_printedV2Alg2Reversal_wipe`). When no wipe occurs (`T_suf = ∅`,
  `T_pre ≠ ∅`), `m_last ← T_pre.ViewLast().m` still copies $m_k$ before pushing `(e_prev, m_last)`,
  duplicating `m₁` on $\mathcal{G}_4$ (`not_isStrictExtremumStack_printedV2Alg2Reversal_noWipe`);
  `fingerTreeStepWithOps` avoids this by tracking exact `ExtremumStack.step` transitions at each
  sample (`fingerTreeStep_noWipe_repair`).
-/

public section

namespace Papers.arxiv_2606_05245

open Computability Data Data.TwoThreeTree Dynamics

section ExtremumSummaryAndPredicates

/-- Cached subtree summary monoid for a finger-tree extremum stack:
`minM` tracks the minimum upper threshold $M_i$, `maxm` tracks the maximum lower threshold $m_i$,
and `minm` tracks the minimum lower threshold $m_i$ (auxiliary cached minimum query). -/
@[ext]
structure ExtremumSummary (α : Type*) where
  /-- Minimum upper threshold $M_i$ across the subtree (`⊤` on empty). -/
  minM : WithTop α
  /-- Maximum lower threshold $m_i$ across the subtree (`⊥` on empty). -/
  maxm : WithBot α
  /-- Minimum lower threshold $m_i$ across the subtree (`⊤` on empty). -/
  minm : WithTop α
  deriving DecidableEq

/-- Monoid instance on `ExtremumSummary α` combining `minM`, `maxm`, and `minm`. -/
instance instMonoidExtremumSummary {α : Type*} [LinearOrder α] :
    Monoid (ExtremumSummary α) where
  one := { minM := ⊤, maxm := ⊥, minm := ⊤ }
  mul a b := { minM := min a.minM b.minM, maxm := max a.maxm b.maxm, minm := min a.minm b.minm }
  mul_assoc a b c := ExtremumSummary.ext (min_assoc a.minM b.minM c.minM)
    (max_assoc a.maxm b.maxm c.maxm) (min_assoc a.minm b.minm c.minm)
  one_mul a := ExtremumSummary.ext (min_eq_right le_top) (max_eq_right bot_le)
    (min_eq_right le_top)
  mul_one a := ExtremumSummary.ext (min_eq_left le_top) (max_eq_left bot_le) (min_eq_left le_top)

/-- `minM` of the identity summary `1` is `⊤`. -/
@[simp, grind =]
theorem ExtremumSummary.one_minM {α : Type*} [LinearOrder α] :
    (1 : ExtremumSummary α).minM = ⊤ := rfl

/-- `maxm` of the identity summary `1` is `⊥`. -/
@[simp, grind =]
theorem ExtremumSummary.one_maxm {α : Type*} [LinearOrder α] :
    (1 : ExtremumSummary α).maxm = ⊥ := rfl

/-- `minm` of the identity summary `1` is `⊤`. -/
@[simp, grind =]
theorem ExtremumSummary.one_minm {α : Type*} [LinearOrder α] :
    (1 : ExtremumSummary α).minm = ⊤ := rfl

/-- `minM` of a monoid product is the minimum of `minM` components. -/
@[simp, grind =]
theorem ExtremumSummary.mul_minM {α : Type*} [LinearOrder α] (a b : ExtremumSummary α) :
    (a * b).minM = min a.minM b.minM := rfl

/-- `maxm` of a monoid product is the maximum of `maxm` components. -/
@[simp, grind =]
theorem ExtremumSummary.mul_maxm {α : Type*} [LinearOrder α] (a b : ExtremumSummary α) :
    (a * b).maxm = max a.maxm b.maxm := rfl

/-- `minm` of a monoid product is the minimum of `minm` components. -/
@[simp, grind =]
theorem ExtremumSummary.mul_minm {α : Type*} [LinearOrder α] (a b : ExtremumSummary α) :
    (a * b).minm = min a.minm b.minm := rfl

/-- Single-pair leaf summary `(M, m) ↦ (M, m, m)` for `TwoThreeTree`. -/
def pairSummary {α : Type*} (p : α × α) : ExtremumSummary α :=
  { minM := (p.1 : WithTop α), maxm := (p.2 : WithBot α), minm := (p.2 : WithTop α) }

/-- Definitional expansion of `pairSummary`. -/
theorem pairSummary_def {α : Type*} (p : α × α) :
    pairSummary p =
      { minM := (p.1 : WithTop α), maxm := (p.2 : WithBot α), minm := (p.2 : WithTop α) } := by
  unfold pairSummary; rfl

/-- `minM` field of `pairSummary p`. -/
@[simp, grind =]
theorem pairSummary_minM {α : Type*} (p : α × α) :
    (pairSummary p).minM = (p.1 : WithTop α) := by unfold pairSummary; rfl

/-- `maxm` field of `pairSummary p`. -/
@[simp, grind =]
theorem pairSummary_maxm {α : Type*} (p : α × α) :
    (pairSummary p).maxm = (p.2 : WithBot α) := by unfold pairSummary; rfl

/-- `minm` field of `pairSummary p`. -/
@[simp, grind =]
theorem pairSummary_minm {α : Type*} (p : α × α) :
    (pairSummary p).minm = (p.2 : WithTop α) := by unfold pairSummary; rfl

/-- Canonical 2-3 tree storing extremum pairs `(M_i, m_i)` with cached `ExtremumSummary α`
measures (Definition 7.10, lines 1289–1330). -/
abbrev ExtremumTree (α : Type*) : Type _ := Data.TwoThreeTree (α × α) (ExtremumSummary α)

/-- Right-monotone summary predicate detecting the domination boundary $M_i < u$
(Definition 7.10, line 1319). -/
def domPred {α : Type*} [LinearOrder α] (u : α) (s : ExtremumSummary α) : Bool :=
  decide (s.minM < (u : WithTop α))

/-- Definitional expansion of `domPred`. -/
theorem domPred_def {α : Type*} [LinearOrder α] (u : α) :
    domPred u = fun s ↦ decide (s.minM < (u : WithTop α)) := by unfold domPred; rfl

/-- Evaluation of `domPred`. -/
@[simp, grind =]
theorem domPred_apply {α : Type*} [LinearOrder α] (u : α) (s : ExtremumSummary α) :
    domPred u s = decide (s.minM < (u : WithTop α)) := by unfold domPred; rfl

/-- `domPred u` is right-monotone under `ExtremumSummary` multiplication. -/
theorem domPred_right_mono {α : Type*} [LinearOrder α] (u : α) :
    ∀ a b : ExtremumSummary α, domPred u a = true → domPred u (a * b) = true := by
  intro a b ha
  simp only [domPred_apply, ExtremumSummary.mul_minM, decide_eq_true_eq] at ha ⊢
  exact lt_of_le_of_lt (min_le_left _ _) ha

/-- Right-monotone summary predicate detecting the upward wiping boundary $M_i \le x$
used in `ExtremumStack.stepWithOps`. -/
def wipePred {α : Type*} [LinearOrder α] (x : α) (s : ExtremumSummary α) : Bool :=
  decide (s.minM ≤ (x : WithTop α))

/-- Definitional expansion of `wipePred`. -/
theorem wipePred_def {α : Type*} [LinearOrder α] (x : α) :
    wipePred x = fun s ↦ decide (s.minM ≤ (x : WithTop α)) := by unfold wipePred; rfl

/-- Evaluation of `wipePred`. -/
@[simp, grind =]
theorem wipePred_apply {α : Type*} [LinearOrder α] (x : α) (s : ExtremumSummary α) :
    wipePred x s = decide (s.minM ≤ (x : WithTop α)) := by unfold wipePred; rfl

/-- `wipePred x` is right-monotone under `ExtremumSummary` multiplication. -/
theorem wipePred_right_mono {α : Type*} [LinearOrder α] (x : α) :
    ∀ a b : ExtremumSummary α, wipePred x a = true → wipePred x (a * b) = true := by
  intro a b ha
  simp only [wipePred_apply, ExtremumSummary.mul_minM, decide_eq_true_eq] at ha ⊢
  exact (min_le_left _ _).trans ha

/-- Right-monotone summary predicate detecting the downward boundary $x \le m_i$
used in `ExtremumStack.stepWithOps`. -/
def downPred {α : Type*} [LinearOrder α] (x : α) (s : ExtremumSummary α) : Bool :=
  decide ((x : WithBot α) ≤ s.maxm)

/-- Definitional expansion of `downPred`. -/
theorem downPred_def {α : Type*} [LinearOrder α] (x : α) :
    downPred x = fun s ↦ decide ((x : WithBot α) ≤ s.maxm) := by unfold downPred; rfl

/-- Evaluation of `downPred`. -/
@[simp, grind =]
theorem downPred_apply {α : Type*} [LinearOrder α] (x : α) (s : ExtremumSummary α) :
    downPred x s = decide ((x : WithBot α) ≤ s.maxm) := by unfold downPred; rfl

/-- `downPred x` is right-monotone under `ExtremumSummary` multiplication. -/
theorem downPred_right_mono {α : Type*} [LinearOrder α] (x : α) :
    ∀ a b : ExtremumSummary α, downPred x a = true → downPred x (a * b) = true := by
  intro a b ha
  simp only [downPred_apply, ExtremumSummary.mul_maxm, decide_eq_true_eq] at ha ⊢
  exact ha.trans (le_max_left _ _)

private lemma findPrefixIdx_domPred_aux {α : Type*} [LinearOrder α] (u : α)
    (π : List (α × α)) (acc : ExtremumSummary α) (hacc : ¬ (acc.minM < (u : WithTop α))) :
    Data.TwoThreeTree.findPrefixIdx pairSummary (domPred u) acc π = domBoundary π u := by
  induction π generalizing acc with
  | nil => simp [domBoundary_def]
  | cons p ps ih =>
    simp only [Data.TwoThreeTree.findPrefixIdx_cons, domPred_apply, ExtremumSummary.mul_minM,
      pairSummary_minM, domBoundary_def, List.takeWhile_cons]
    by_cases hpu : u ≤ p.1
    · have hnot : ¬ ((acc.minM ⊓ (p.1 : WithTop α)) < (u : WithTop α)) := by
        rw [min_lt_iff]
        rintro (h | h)
        · exact hacc h
        · exact absurd (WithTop.coe_lt_coe.mp h) (not_lt.mpr hpu)
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hpu, decide_true,
        List.length_cons]
      have hih := ih (acc * pairSummary p) (by simpa using hnot)
      rw [domBoundary_def] at hih
      rw [hih]
    · have hpv : (p.1 : WithTop α) < (u : WithTop α) := WithTop.coe_lt_coe.mpr (lt_of_not_ge hpu)
      have hmin : (acc.minM ⊓ (p.1 : WithTop α)) < (u : WithTop α) :=
        lt_of_le_of_lt (min_le_right _ _) hpv
      simp [hmin, hpu]

/-- Exact characterization of `findPrefixIdx` with `domPred u` as `domBoundary π u`
for every pair list `π`. -/
theorem findPrefixIdx_domPred_eq_domBoundary {α : Type*} [LinearOrder α]
    (π : List (α × α)) (u : α) :
    Data.TwoThreeTree.findPrefixIdx pairSummary (domPred u) 1 π = domBoundary π u :=
  findPrefixIdx_domPred_aux u π 1 (by simp)

private lemma findPrefixIdx_wipePred_aux {α : Type*} [LinearOrder α] (x : α)
    (π : List (α × α)) (acc : ExtremumSummary α) (hacc : ¬ (acc.minM ≤ (x : WithTop α))) :
    Data.TwoThreeTree.findPrefixIdx pairSummary (wipePred x) acc π = wipeBoundary π x := by
  induction π generalizing acc with
  | nil => simp [wipeBoundary_def]
  | cons p ps ih =>
    simp only [Data.TwoThreeTree.findPrefixIdx_cons, wipePred_apply, ExtremumSummary.mul_minM,
      pairSummary_minM, wipeBoundary_def, List.takeWhile_cons]
    by_cases hxp : x < p.1
    · have hnot : ¬ ((acc.minM ⊓ (p.1 : WithTop α)) ≤ (x : WithTop α)) := by
        rw [min_le_iff]
        rintro (h | h)
        · exact hacc h
        · exact absurd (WithTop.coe_le_coe.mp h) (not_le.mpr hxp)
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hxp, decide_true,
        List.length_cons]
      have hih := ih (acc * pairSummary p) (by simpa using hnot)
      rw [wipeBoundary_def] at hih
      rw [hih]
    · have hpv : (p.1 : WithTop α) ≤ (x : WithTop α) := WithTop.coe_le_coe.mpr (le_of_not_gt hxp)
      have hmin : (acc.minM ⊓ (p.1 : WithTop α)) ≤ (x : WithTop α) :=
        (min_le_right _ _).trans hpv
      simp [hmin, hxp]

/-- Exact characterization of `findPrefixIdx` with `wipePred x` as `wipeBoundary π x`
for every pair list `π`. -/
theorem findPrefixIdx_wipePred_eq_wipeBoundary {α : Type*} [LinearOrder α]
    (π : List (α × α)) (x : α) :
    Data.TwoThreeTree.findPrefixIdx pairSummary (wipePred x) 1 π = wipeBoundary π x :=
  findPrefixIdx_wipePred_aux x π 1 (by simp)

private lemma findPrefixIdx_downPred_aux {α : Type*} [LinearOrder α] (x : α)
    (π : List (α × α)) (acc : ExtremumSummary α) (hacc : ¬ ((x : WithBot α) ≤ acc.maxm)) :
    Data.TwoThreeTree.findPrefixIdx pairSummary (downPred x) acc π =
      (π.takeWhile (fun p ↦ decide (p.2 < x))).length := by
  induction π generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [Data.TwoThreeTree.findPrefixIdx_cons, downPred_apply, ExtremumSummary.mul_maxm,
      pairSummary_maxm, List.takeWhile_cons]
    by_cases hpx : p.2 < x
    · have hnot : ¬ ((x : WithBot α) ≤ acc.maxm ⊔ (p.2 : WithBot α)) := by
        rw [le_max_iff]
        rintro (h | h)
        · exact hacc h
        · exact absurd (WithBot.coe_le_coe.mp h) (not_le.mpr hpx)
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hpx, decide_true,
        List.length_cons]
      rw [ih (acc * pairSummary p) (by simpa using hnot)]
    · have hxp : (x : WithBot α) ≤ (p.2 : WithBot α) := WithBot.coe_le_coe.mpr (le_of_not_gt hpx)
      have hmax : (x : WithBot α) ≤ acc.maxm ⊔ (p.2 : WithBot α) :=
        hxp.trans (le_max_right _ _)
      simp [hmax, hpx]

/-- Exact characterization of `findPrefixIdx` with `downPred x` as the length of
`π.takeWhile (fun p ↦ decide (p.2 < x))` for every pair list `π`. -/
theorem findPrefixIdx_downPred_eq_takeWhile {α : Type*} [LinearOrder α]
    (π : List (α × α)) (x : α) :
    Data.TwoThreeTree.findPrefixIdx pairSummary (downPred x) 1 π =
      (π.takeWhile (fun p ↦ decide (p.2 < x))).length :=
  findPrefixIdx_downPred_aux x π 1 (by simp)

end ExtremumSummaryAndPredicates

section Definition710Operations

/-- Definition 7.10(a) (`\label{def:ftree}`, lines 1318–1319): monotone search returning
`(domBoundary, visitedNodes)` in $O(\log k)$ structural node visits. -/
def ftreeSearchWithOps {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) : ℕ × ℕ :=
  Data.TwoThreeTree.searchPrefixWithVisits (domPred u) 1 t

/-- Definitional expansion of `ftreeSearchWithOps`. -/
theorem ftreeSearchWithOps_def {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) :
    ftreeSearchWithOps t u = Data.TwoThreeTree.searchPrefixWithVisits (domPred u) 1 t := by
  unfold ftreeSearchWithOps; rfl

/-- Definition 7.10(a): index $i^* = \min\{i : M_i < u\}$ found by monotone search. -/
def ftreeSearch {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) : ℕ :=
  (ftreeSearchWithOps t u).1

/-- Characterization of `ftreeSearch`. -/
@[simp, grind =]
theorem ftreeSearch_eq {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) :
    ftreeSearch t u = (ftreeSearchWithOps t u).1 := by unfold ftreeSearch; rfl

/-- `ftreeSearchWithOps` visits at most `t.height + 1` nodes. -/
theorem ftreeSearchWithOps_visits_le {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) :
    (ftreeSearchWithOps t u).2 ≤ t.height + 1 := by
  rw [ftreeSearchWithOps_def]
  exact Data.TwoThreeTree.searchPrefixWithVisits_visits_le (domPred u) 1 t

/-- On balanced trees, `ftreeSearchWithOps` visits at most `Nat.clog 2 (t.size + 1) + 1` nodes. -/
theorem ftreeSearchWithOps_visits_le_clog {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (u : α) :
    (ftreeSearchWithOps t u).2 ≤ Nat.clog 2 (t.size + 1) + 1 := by
  rw [ftreeSearchWithOps_def]
  exact Data.TwoThreeTree.searchPrefixWithVisits_visits_le_clog (domPred u) 1 hb

/-- Exactness of `ftreeSearch` against `domBoundary t.toList u` on balanced, cache-valid trees. -/
theorem ftreeSearch_eq_domBoundary {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (u : α) :
    ftreeSearch t u = domBoundary t.toList u := by
  rw [ftreeSearch_eq, ftreeSearchWithOps_def]
  rw [Data.TwoThreeTree.searchPrefixWithVisits_fst_eq pairSummary (domPred_right_mono u) hb hv 1]
  exact findPrefixIdx_domPred_eq_domBoundary t.toList u

/-- Definition 7.10(b) (`\label{def:ftree}`, lines 1320–1325): structural split keeping the
surviving prefix `[(M_1, m_1), ..., (M_{i^*-1}, m_{i^*-1})]` and discarding dominated pairs in
$O(\log k)$ node visits without traversing the discarded suffix. -/
def ftreeSplitDomWithOps {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) :
    ExtremumTree α × ℕ :=
  Data.TwoThreeTree.takePrefixWithVisits (domPred u) 1 t

/-- Definitional expansion of `ftreeSplitDomWithOps`. -/
theorem ftreeSplitDomWithOps_def {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) :
    ftreeSplitDomWithOps t u = Data.TwoThreeTree.takePrefixWithVisits (domPred u) 1 t := by
  unfold ftreeSplitDomWithOps; rfl

/-- Definition 7.10(b): surviving prefix tree after discarding dominated pairs. -/
def ftreeSplitDom {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) : ExtremumTree α :=
  (ftreeSplitDomWithOps t u).1

/-- Characterization of `ftreeSplitDom`. -/
@[simp, grind =]
theorem ftreeSplitDom_eq {α : Type*} [LinearOrder α] (t : ExtremumTree α) (u : α) :
    ftreeSplitDom t u = (ftreeSplitDomWithOps t u).1 := by unfold ftreeSplitDom; rfl

/-- Complete specification for `ftreeSplitDomWithOps` on balanced, cache-valid trees. -/
theorem ftreeSplitDomWithOps_spec {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (u : α) :
    (ftreeSplitDom t u).toList = survivingPrefix t.toList u ∧
      (ftreeSplitDom t u).IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary (ftreeSplitDom t u) ∧
      (ftreeSplitDomWithOps t u).2 ≤ 4 * Nat.clog 2 (t.size + 1) + 2 := by
  have hspec := Data.TwoThreeTree.takePrefixWithVisits_spec pairSummary (domPred_right_mono u)
    hb hv 1
  have hclog := Data.TwoThreeTree.takePrefixWithVisits_visits_le_clog pairSummary
    (domPred_right_mono u) hb hv 1
  rw [ftreeSplitDom_eq, ftreeSplitDomWithOps_def]
  refine ⟨?_, hspec.2.1, hspec.2.2.1, hclog⟩
  rw [hspec.1, findPrefixIdx_domPred_eq_domBoundary, survivingPrefix_def]

/-- `ftreeSplitDom t u` stores `survivingPrefix t.toList u`. -/
theorem ftreeSplitDom_toList {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (u : α) :
    (ftreeSplitDom t u).toList = survivingPrefix t.toList u := (ftreeSplitDomWithOps_spec hb hv u).1

/-- `ftreeSplitDom` preserves `IsBalanced`. -/
theorem ftreeSplitDom_isBalanced {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (u : α) :
    (ftreeSplitDom t u).IsBalanced := (ftreeSplitDomWithOps_spec hb hv u).2.1

/-- `ftreeSplitDom` preserves `IsValidCache pairSummary`. -/
theorem ftreeSplitDom_isValidCache {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (u : α) :
    Data.TwoThreeTree.IsValidCache pairSummary (ftreeSplitDom t u) :=
  (ftreeSplitDomWithOps_spec hb hv u).2.2.1

/-- `ftreeSplitDomWithOps` visits at most `4 * Nat.clog 2 (t.size + 1) + 2` nodes. -/
theorem ftreeSplitDomWithOps_visits_le_clog {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (u : α) :
    (ftreeSplitDomWithOps t u).2 ≤ 4 * Nat.clog 2 (t.size + 1) + 2 :=
  (ftreeSplitDomWithOps_spec hb hv u).2.2.2

/-- Definition 7.10(c) (`\label{def:ftree}`, lines 1326–1327): insert one pair `(M, m)` at the
top of the finger tree in $O(1)$ amortized splits and $O(\log k)$ worst-case visits. -/
def ftreePushWithOps {α : Type*} [LinearOrder α] (t : ExtremumTree α) (p : α × α) :
    ExtremumTree α × ℕ :=
  let res := Data.TwoThreeTree.snocWithSplits pairSummary t p; (res.1, res.2.1)

/-- Definitional expansion of `ftreePushWithOps`. -/
theorem ftreePushWithOps_def {α : Type*} [LinearOrder α] (t : ExtremumTree α) (p : α × α) :
    ftreePushWithOps t p =
      let res := Data.TwoThreeTree.snocWithSplits pairSummary t p
      (res.1, res.2.1) := by unfold ftreePushWithOps; rfl

/-- Definition 7.10(c): updated tree after pushing `p`. -/
def ftreePush {α : Type*} [LinearOrder α] (t : ExtremumTree α) (p : α × α) : ExtremumTree α :=
  (ftreePushWithOps t p).1

/-- Characterization of `ftreePush`. -/
@[simp, grind =]
theorem ftreePush_eq {α : Type*} [LinearOrder α] (t : ExtremumTree α) (p : α × α) :
    ftreePush t p = (ftreePushWithOps t p).1 := by unfold ftreePush; rfl

/-- Complete worst-case and amortized specification for `ftreePushWithOps`. -/
theorem ftreePushWithOps_spec {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (p : α × α) :
    (ftreePush t p).toList = t.toList ++ [p] ∧
      (ftreePush t p).IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary (ftreePush t p) ∧
      (ftreePushWithOps t p).2 ≤ Nat.clog 2 (t.size + 1) + 2 ∧
      (Data.TwoThreeTree.snocWithSplits pairSummary t p).2.2 + (ftreePush t p).node3Count ≤
        t.node3Count + 2 := by
  have hspec := Data.TwoThreeTree.snocWithSplits_spec pairSummary hb hv p
  rw [ftreePush_eq, ftreePushWithOps_def]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1,
    hspec.2.2.2.1.trans (Nat.add_le_add_right hb.height_le_clog 2), hspec.2.2.2.2⟩

/-- `ftreePush` appends `[p]` to `t.toList`. -/
theorem ftreePush_toList {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (p : α × α) :
    (ftreePush t p).toList = t.toList ++ [p] := (ftreePushWithOps_spec hb hv p).1

/-- `ftreePush` preserves `IsBalanced`. -/
theorem ftreePush_isBalanced {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (p : α × α) :
    (ftreePush t p).IsBalanced := (ftreePushWithOps_spec hb hv p).2.1

/-- `ftreePush` preserves `IsValidCache pairSummary`. -/
theorem ftreePush_isValidCache {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (p : α × α) :
    Data.TwoThreeTree.IsValidCache pairSummary (ftreePush t p) :=
  (ftreePushWithOps_spec hb hv p).2.2.1

/-- `ftreePushWithOps` visits at most `Nat.clog 2 (t.size + 1) + 2` nodes. -/
theorem ftreePushWithOps_visits_le_clog {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (p : α × α) :
    (ftreePushWithOps t p).2 ≤ Nat.clog 2 (t.size + 1) + 2 :=
  (ftreePushWithOps_spec hb hv p).2.2.2.1

/-- Definition 7.10(d) (`\label{def:ftree}`, lines 1328–1329): inspect the bottom-end
(oldest) pair without removing it, returning `(head?, visitedNodes)` in $O(\log k)$ visits. -/
def ftreeViewFirstWithOps {α : Type*} (t : ExtremumTree α) : Option (α × α) × ℕ :=
  Data.TwoThreeTree.headLeafWithVisits t

/-- Definitional expansion of `ftreeViewFirstWithOps`. -/
theorem ftreeViewFirstWithOps_def {α : Type*} (t : ExtremumTree α) :
    ftreeViewFirstWithOps t = Data.TwoThreeTree.headLeafWithVisits t := by
  unfold ftreeViewFirstWithOps; rfl

/-- Definition 7.10(d) (`\label{def:ftree}`, lines 1328–1329): inspect the bottom-end (oldest)
pair `T.ViewFirst()` without removing it. -/
def ftreeViewFirst {α : Type*} (t : ExtremumTree α) : Option (α × α) := (ftreeViewFirstWithOps t).1

/-- Characterization of `ftreeViewFirst`. -/
@[simp, grind =]
theorem ftreeViewFirst_eq {α : Type*} (t : ExtremumTree α) :
    ftreeViewFirst t = (ftreeViewFirstWithOps t).1 := by unfold ftreeViewFirst; rfl

/-- `ftreeViewFirstWithOps` visits at most `Nat.clog 2 (t.size + 1) + 1` nodes on balanced
trees. -/
theorem ftreeViewFirstWithOps_visits_le_clog {α : Type*} {t : ExtremumTree α}
    (hb : t.IsBalanced) : (ftreeViewFirstWithOps t).2 ≤ Nat.clog 2 (t.size + 1) + 1 := by
  rw [ftreeViewFirstWithOps_def]
  exact (Data.TwoThreeTree.headLeafWithVisits_visits_le t).trans
    (Nat.add_le_add_right hb.height_le_clog 1)

/-- On balanced trees, `ftreeViewFirst t` equals `t.toList.head?`. -/
theorem ftreeViewFirst_eq_head? {α : Type*} {t : ExtremumTree α} (hb : t.IsBalanced) :
    ftreeViewFirst t = t.toList.head? := by
  rw [ftreeViewFirst_eq, ftreeViewFirstWithOps_def]
  exact Data.TwoThreeTree.headLeafWithVisits_fst_eq_head? hb

/-- Definition 7.10(d) (`\label{def:ftree}`, lines 1328–1329): inspect the top-end (newest)
pair without removing it, returning `(getLast?, visitedNodes)` in $O(\log k)$ visits. -/
def ftreeViewLastWithOps {α : Type*} (t : ExtremumTree α) : Option (α × α) × ℕ :=
  Data.TwoThreeTree.lastLeafWithVisits t

/-- Definitional expansion of `ftreeViewLastWithOps`. -/
theorem ftreeViewLastWithOps_def {α : Type*} (t : ExtremumTree α) :
    ftreeViewLastWithOps t = Data.TwoThreeTree.lastLeafWithVisits t := by
  unfold ftreeViewLastWithOps; rfl

/-- Definition 7.10(d) (`\label{def:ftree}`, lines 1328–1329): inspect the top-end (newest) pair
`T.ViewLast()` without removing it. -/
def ftreeViewLast {α : Type*} (t : ExtremumTree α) : Option (α × α) := (ftreeViewLastWithOps t).1

/-- Characterization of `ftreeViewLast`. -/
@[simp, grind =]
theorem ftreeViewLast_eq {α : Type*} (t : ExtremumTree α) :
    ftreeViewLast t = (ftreeViewLastWithOps t).1 := by unfold ftreeViewLast; rfl

/-- `ftreeViewLastWithOps` visits at most `Nat.clog 2 (t.size + 1) + 1` nodes on balanced
trees. -/
theorem ftreeViewLastWithOps_visits_le_clog {α : Type*} {t : ExtremumTree α}
    (hb : t.IsBalanced) : (ftreeViewLastWithOps t).2 ≤ Nat.clog 2 (t.size + 1) + 1 := by
  rw [ftreeViewLastWithOps_def]
  exact (Data.TwoThreeTree.lastLeafWithVisits_visits_le t).trans
    (Nat.add_le_add_right hb.height_le_clog 1)

/-- On balanced trees, `ftreeViewLast t` equals `t.toList.getLast?`. -/
theorem ftreeViewLast_eq_getLast? {α : Type*} {t : ExtremumTree α} (hb : t.IsBalanced) :
    ftreeViewLast t = t.toList.getLast? := by
  rw [ftreeViewLast_eq, ftreeViewLastWithOps_def]
  exact Data.TwoThreeTree.lastLeafWithVisits_fst_eq_getLast? hb

/-- Auxiliary $O(1)$ cached subtree minimum query over `ExtremumSummary`. -/
def ftreeFindMin {α : Type*} [LinearOrder α] (t : ExtremumTree α) : WithTop α :=
  t.cachedMeasure.minm

/-- Definitional expansion of `ftreeFindMin`. -/
theorem ftreeFindMin_def {α : Type*} [LinearOrder α] (t : ExtremumTree α) :
    ftreeFindMin t = t.cachedMeasure.minm := by unfold ftreeFindMin; rfl

/-- `ftreeFindMin` on an empty tree returns `⊤`. -/
@[simp, grind =]
theorem ftreeFindMin_empty {α : Type*} [LinearOrder α] :
    ftreeFindMin (.empty : ExtremumTree α) = ⊤ := by
  rw [ftreeFindMin_def, Data.TwoThreeTree.cachedMeasure_empty, ExtremumSummary.one_minm]

private lemma minm_prod_eq_head_snd {α : Type*} [LinearOrder α] :
    ∀ (p : α × α) (rest : List (α × α)),
      (p :: rest).IsChain (fun a b ↦ a.2 < b.2) →
      (((p :: rest).map pairSummary).prod).minm = (p.2 : WithTop α)
  | p, [], _ => by simp
  | p, q :: qs, hchain => by
    have hpq : p.2 < q.2 := (List.isChain_cons_cons.mp hchain).1
    have ih := minm_prod_eq_head_snd q qs (List.isChain_cons_cons.mp hchain).2
    change (pairSummary p * ((q :: qs).map pairSummary).prod).minm = (p.2 : WithTop α)
    rw [ExtremumSummary.mul_minm, pairSummary_minm, ih]
    exact min_eq_left (WithTop.coe_le_coe.mpr hpq.le)

/-- On any cache-valid tree whose leaf sequence has strictly increasing lower thresholds
$m_1 < m_2 < \cdots < m_k$, `ftreeFindMin t` returns `some p.2` ($m_1$, the oldest pair's
minimum). -/
theorem ftreeFindMin_eq_head_snd {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hv : Data.TwoThreeTree.IsValidCache pairSummary t)
    (hchain : t.toList.IsChain (fun p q ↦ p.2 < q.2))
    {p : α × α} {rest : List (α × α)} (ht : t.toList = p :: rest) :
    ftreeFindMin t = some p.2 := by
  rw [ftreeFindMin_def, hv.cachedMeasure_eq_prod, ht]
  rw [ht] at hchain; exact minm_prod_eq_head_snd p rest hchain

end Definition710Operations

section OnlineFingerTreeUpdate

/-- Genuine structural $O(\log k)$ online finger-tree stack update (Algorithm 2, lines
1332–1371), using only `lastLeafWithVisits`, `headLeafWithVisits`,
`mkLeaf`, `takePrefixWithVisits`, `splitWithVisits`, and `snocWithVisits` (never `toList` or
`ofList`). -/
def fingerTreeStepWithOps {α : Type*} [LinearOrder α] (t : ExtremumTree α) (x : α) :
    ExtremumTree α × ℕ :=
  let (optLast, v1) := Data.TwoThreeTree.lastLeafWithVisits t
  match optLast with
  | none => (Data.TwoThreeTree.mkLeaf pairSummary (x, x), v1 + 1)
  | some topPair =>
    if x = topPair.2 then
      (t, v1)
    else if topPair.2 < x then
      let (tPref, v2) := Data.TwoThreeTree.takePrefixWithVisits (wipePred x) 1 t
      let (tNew, v3) := Data.TwoThreeTree.snocWithVisits pairSummary tPref (x, x)
      (tNew, v1 + v2 + v3)
    else
      let (tPref, tRest, v2) := Data.TwoThreeTree.splitWithVisits (downPred x) 1 t
      let (optHead, v3) := Data.TwoThreeTree.headLeafWithVisits tRest
      let newM := match optHead with | some p => p.1 | none => x
      let (tNew, v4) := Data.TwoThreeTree.snocWithVisits pairSummary tPref (newM, x)
      (tNew, v1 + v2 + v3 + v4)

/-- Definitional expansion of `fingerTreeStepWithOps`. -/
theorem fingerTreeStepWithOps_def {α : Type*} [LinearOrder α] (t : ExtremumTree α) (x : α) :
    fingerTreeStepWithOps t x =
      let (optLast, v1) := Data.TwoThreeTree.lastLeafWithVisits t
      match optLast with
      | none => (Data.TwoThreeTree.mkLeaf pairSummary (x, x), v1 + 1)
      | some topPair =>
        if x = topPair.2 then
          (t, v1)
        else if topPair.2 < x then
          let (tPref, v2) := Data.TwoThreeTree.takePrefixWithVisits (wipePred x) 1 t
          let (tNew, v3) := Data.TwoThreeTree.snocWithVisits pairSummary tPref (x, x)
          (tNew, v1 + v2 + v3)
        else
          let (tPref, tRest, v2) := Data.TwoThreeTree.splitWithVisits (downPred x) 1 t
          let (optHead, v3) := Data.TwoThreeTree.headLeafWithVisits tRest
          let newM := match optHead with | some p => p.1 | none => x
          let (tNew, v4) := Data.TwoThreeTree.snocWithVisits pairSummary tPref (newM, x)
          (tNew, v1 + v2 + v3 + v4) := by
  unfold fingerTreeStepWithOps
  rfl

/-- Online finger-tree transition function discarding visit counts. -/
def fingerTreeStep {α : Type*} [LinearOrder α] (t : ExtremumTree α) (x : α) :
    ExtremumTree α := (fingerTreeStepWithOps t x).1

/-- Characterization of `fingerTreeStep`. -/
@[simp, grind =]
theorem fingerTreeStep_eq {α : Type*} [LinearOrder α] (t : ExtremumTree α) (x : α) :
    fingerTreeStep t x = (fingerTreeStepWithOps t x).1 := by unfold fingerTreeStep; rfl

/-- Number of structural 2-3 tree node visits performed by `fingerTreeStepWithOps t x`. -/
def fingerTreeStepOps {α : Type*} [LinearOrder α] (t : ExtremumTree α) (x : α) : ℕ :=
  (fingerTreeStepWithOps t x).2

/-- Characterization of `fingerTreeStepOps`. -/
@[simp, grind =]
theorem fingerTreeStepOps_eq {α : Type*} [LinearOrder α] (t : ExtremumTree α) (x : α) :
    fingerTreeStepOps t x = (fingerTreeStepWithOps t x).2 := by unfold fingerTreeStepOps; rfl

private lemma take_length_takeWhile {β : Type*} (q : β → Bool) (l : List β) :
    l.take (l.takeWhile q).length = l.takeWhile q := by
  conv_lhs => arg 2; rw [← List.takeWhile_append_dropWhile (p := q) (l := l)]
  exact List.take_left

private lemma drop_length_takeWhile {β : Type*} (q : β → Bool) (l : List β) :
    l.drop (l.takeWhile q).length = l.dropWhile q := by
  conv_lhs => arg 2; rw [← List.takeWhile_append_dropWhile (p := q) (l := l)]
  exact List.drop_left

/-- Complete single-step invariant theorem for `fingerTreeStepWithOps`: preserves exact list
representation of `ExtremumStack.step`, uniform 2-3 balance, cache validity, and the
$O(\log k)$ structural node-visit bound `10 * Nat.clog 2 (t.size + 1) + 6`. -/
theorem fingerTreeStepWithOps_spec {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    {s : ExtremumStack α} (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t)
    (hs : t.toList = s.pairs) (x : α) :
    (fingerTreeStep t x).toList = (s.step x).pairs ∧
      (fingerTreeStep t x).IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary (fingerTreeStep t x) ∧
      fingerTreeStepOps t x ≤ 10 * Nat.clog 2 (t.size + 1) + 6 := by
  have hne : t.toList ≠ [] := by rw [hs]; exact s.nonempty
  have hlast : (Data.TwoThreeTree.lastLeafWithVisits t).1 = some s.topPair := by
    rw [Data.TwoThreeTree.lastLeafWithVisits_fst_eq_getLast? hb,
      List.getLast?_eq_some_getLast hne, ExtremumStack.topPair_def]
    exact congrArg some (List.getLast_congr _ _ hs)
  have hv1 : (Data.TwoThreeTree.lastLeafWithVisits t).2 ≤ Nat.clog 2 (t.size + 1) + 1 :=
    (Data.TwoThreeTree.lastLeafWithVisits_visits_le t).trans
      (Nat.add_le_add_right hb.height_le_clog 1)
  rcases hres1 : Data.TwoThreeTree.lastLeafWithVisits t with ⟨optLast, v1⟩
  have hopt : optLast = some s.topPair := by rw [← hlast, hres1]
  have hv1' : v1 ≤ Nat.clog 2 (t.size + 1) + 1 := by rw [hres1] at hv1; exact hv1
  subst hopt
  rw [fingerTreeStep_eq, fingerTreeStepOps_eq, fingerTreeStepWithOps_def]
  simp only [hres1]
  rcases lt_trichotomy x s.currentLevel with hlt | heq | hgt
  · have hne_cur : x ≠ s.currentLevel := hlt.ne
    have hng_cur : ¬ s.currentLevel < x := not_lt.mpr hlt.le
    rw [← ExtremumStack.currentLevel_def]
    simp only [hne_cur, hng_cur, ↓reduceIte]
    have hsp := Data.TwoThreeTree.splitWithVisits_spec pairSummary (downPred_right_mono x) hb hv 1
    rcases hsr : Data.TwoThreeTree.splitWithVisits (downPred x) 1 t with ⟨tPref, tRest, v2⟩
    simp only [hsr] at hsp ⊢
    rcases hsp with ⟨hPrefList, hRestList, hPrefBal, hRestBal, hPrefVal, hRestVal, hv2⟩
    have hPrefEq : tPref.toList = s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) := by
      rw [hPrefList, findPrefixIdx_downPred_eq_takeWhile, hs, take_length_takeWhile]
    have hRestEq : tRest.toList = s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) := by
      rw [hRestList, findPrefixIdx_downPred_eq_takeWhile, hs, drop_length_takeWhile]
    obtain ⟨hrest, hStepPairs, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
    have hHead : (Data.TwoThreeTree.headLeafWithVisits tRest).1 =
        some ((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest) := by
      rw [Data.TwoThreeTree.headLeafWithVisits_fst_eq_head? hRestBal, hRestEq,
        List.head?_eq_some_head hrest]
    rcases hhd : Data.TwoThreeTree.headLeafWithVisits tRest with ⟨optHead, v3⟩
    have hOptHead : optHead = some ((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest) := by
      rw [← hHead, hhd]
    have hv3_raw : v3 ≤ tRest.height + 1 := by
      have := Data.TwoThreeTree.headLeafWithVisits_visits_le tRest; rw [hhd] at this; exact this
    have hRestSize : tRest.size ≤ t.size := by
      rw [← Data.TwoThreeTree.length_toList tRest, ← Data.TwoThreeTree.length_toList t, hRestList]
      exact (List.drop_suffix _ _).length_le
    have hv3 : v3 ≤ Nat.clog 2 (t.size + 1) + 1 := hv3_raw.trans (Nat.add_le_add_right
      (hRestBal.height_le_clog.trans (Nat.clog_mono_right 2 (by omega))) 1)
    subst hOptHead
    dsimp only
    set newM := ((s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest).1
    have hSnocList :=
      Data.TwoThreeTree.snocWithVisits_toList pairSummary hPrefBal hPrefVal (newM, x)
    have hSnocBal := Data.TwoThreeTree.snocWithVisits_isBalanced pairSummary hPrefBal hPrefVal
      (newM, x)
    have hSnocVal := Data.TwoThreeTree.snocWithVisits_isValidCache pairSummary hPrefBal hPrefVal
      (newM, x)
    have hv4_raw :=
      Data.TwoThreeTree.snocWithVisits_visits_le pairSummary hPrefBal hPrefVal (newM, x)
    have hPrefSize : tPref.size ≤ t.size := by
      rw [← Data.TwoThreeTree.length_toList tPref, ← Data.TwoThreeTree.length_toList t, hPrefList]
      exact (List.take_prefix _ _).length_le
    have hv4 : (Data.TwoThreeTree.snocWithVisits pairSummary tPref (newM, x)).2 ≤
        Nat.clog 2 (t.size + 1) + 2 := hv4_raw.trans (Nat.add_le_add_right
      (hPrefBal.height_le_clog.trans (Nat.clog_mono_right 2 (by omega))) 2)
    have hv2_clog : v2 ≤ 7 * Nat.clog 2 (t.size + 1) + 2 :=
      hv2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hb.height_le_clog) 2)
    refine ⟨?_, hSnocBal, hSnocVal, by omega⟩
    rw [hSnocList, hPrefEq, hStepPairs]
  · rw [← ExtremumStack.currentLevel_def]
    simp only [heq, ↓reduceIte]
    refine ⟨?_, hb, hv, by omega⟩
    rw [hs, ExtremumStack.step_currentLevel]
  · have hne_cur : x ≠ s.currentLevel := hgt.ne'
    rw [← ExtremumStack.currentLevel_def]
    simp only [hne_cur, hgt, ↓reduceIte]
    have htp := Data.TwoThreeTree.takePrefixWithVisits_spec pairSummary (wipePred_right_mono x)
      hb hv 1
    rcases hres2 : Data.TwoThreeTree.takePrefixWithVisits (wipePred x) 1 t with ⟨tPref, v2⟩
    simp only [hres2] at htp ⊢
    rcases htp with ⟨hPrefList, hPrefBal, hPrefVal, hv2⟩
    have hPrefEq : tPref.toList = s.pairs.takeWhile (fun p ↦ decide (x < p.1)) := by
      rw [hPrefList, findPrefixIdx_wipePred_eq_wipeBoundary, hs, wipeBoundary_def,
        take_length_takeWhile]
    have hStepPairs := (ExtremumStack.stepWithOps_of_gt hgt).1
    have hSnocList := Data.TwoThreeTree.snocWithVisits_toList pairSummary hPrefBal hPrefVal (x, x)
    have hSnocBal :=
      Data.TwoThreeTree.snocWithVisits_isBalanced pairSummary hPrefBal hPrefVal (x, x)
    have hSnocVal := Data.TwoThreeTree.snocWithVisits_isValidCache pairSummary hPrefBal hPrefVal
      (x, x)
    have hv3_raw := Data.TwoThreeTree.snocWithVisits_visits_le pairSummary hPrefBal hPrefVal (x, x)
    have hPrefSize : tPref.size ≤ t.size := by
      rw [← Data.TwoThreeTree.length_toList tPref, ← Data.TwoThreeTree.length_toList t, hPrefList]
      exact (List.take_prefix _ _).length_le
    have hv3 : (Data.TwoThreeTree.snocWithVisits pairSummary tPref (x, x)).2 ≤
        Nat.clog 2 (t.size + 1) + 2 := hv3_raw.trans (Nat.add_le_add_right
      (hPrefBal.height_le_clog.trans (Nat.clog_mono_right 2 (by omega))) 2)
    have hv2_clog : v2 ≤ 4 * Nat.clog 2 (t.size + 1) + 2 :=
      hv2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hb.height_le_clog) 2)
    refine ⟨?_, hSnocBal, hSnocVal, by omega⟩
    rw [hSnocList, hPrefEq, hStepPairs]

/-- `fingerTreeStep` maintains `ExtremumStack.step` at the list level. -/
theorem fingerTreeStep_toList {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    {s : ExtremumStack α} (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t)
    (hs : t.toList = s.pairs) (x : α) :
    (fingerTreeStep t x).toList = (s.step x).pairs := (fingerTreeStepWithOps_spec hb hv hs x).1

/-- `fingerTreeStep` preserves `IsBalanced`. -/
theorem fingerTreeStep_isBalanced {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    {s : ExtremumStack α} (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t)
    (hs : t.toList = s.pairs) (x : α) :
    (fingerTreeStep t x).IsBalanced := (fingerTreeStepWithOps_spec hb hv hs x).2.1

/-- `fingerTreeStep` preserves `IsValidCache pairSummary`. -/
theorem fingerTreeStep_isValidCache {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    {s : ExtremumStack α} (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t)
    (hs : t.toList = s.pairs) (x : α) :
    Data.TwoThreeTree.IsValidCache pairSummary (fingerTreeStep t x) :=
  (fingerTreeStepWithOps_spec hb hv hs x).2.2.1

/-- `fingerTreeStepOps` visits at most `10 * Nat.clog 2 (t.size + 1) + 6` tree nodes. -/
theorem fingerTreeStepOps_le_clog {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    {s : ExtremumStack α} (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t)
    (hs : t.toList = s.pairs) (x : α) :
    fingerTreeStepOps t x ≤ 10 * Nat.clog 2 (t.size + 1) + 6 :=
  (fingerTreeStepWithOps_spec hb hv hs x).2.2.2

/-- Online execution of `fingerTreeStep` on a nonempty input word `w`. -/
def fingerTreeRun {α : Type*} [LinearOrder α] (w : NonemptyWord α) : ExtremumTree α :=
  w.toList.tail.foldl fingerTreeStep
    (Data.TwoThreeTree.mkLeaf pairSummary (w.toList.head w.nonempty, w.toList.head w.nonempty))

/-- Definitional expansion of `fingerTreeRun`. -/
theorem fingerTreeRun_def {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    fingerTreeRun w =
      w.toList.tail.foldl fingerTreeStep
        (Data.TwoThreeTree.mkLeaf pairSummary
          (w.toList.head w.nonempty, w.toList.head w.nonempty)) := by
  unfold fingerTreeRun; rfl

/-- `fingerTreeRun` on a singleton word `NonemptyWord.singleton x`. -/
@[simp, grind =]
theorem fingerTreeRun_singleton {α : Type*} [LinearOrder α] (x : α) :
    fingerTreeRun (NonemptyWord.singleton x) = Data.TwoThreeTree.mkLeaf pairSummary (x, x) := by
  rw [fingerTreeRun_def]; rfl

/-- `fingerTreeRun` satisfies the online step recurrence `fingerTreeRun (w.snoc x) =
fingerTreeStep (fingerTreeRun w) x`. -/
@[simp, grind =]
theorem fingerTreeRun_snoc {α : Type*} [LinearOrder α] (w : NonemptyWord α) (x : α) :
    fingerTreeRun (w.snoc x) = fingerTreeStep (fingerTreeRun w) x := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a as => simp [fingerTreeRun_def, NonemptyWord.snoc_def]

/-- Full invariant theorem for `fingerTreeRun`: exactness against `(extremumStack w).pairs`,
2-3 balance, cache validity, and $O(k)$ node-count bound. -/
theorem fingerTreeRun_spec {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (fingerTreeRun w).toList = (extremumStack w).pairs ∧
      (fingerTreeRun w).IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary (fingerTreeRun w) ∧
      (fingerTreeRun w).nodeCount ≤ 2 * (extremumStack w).length := by
  induction w using NonemptyWord.snocInduction with
  | singleton x =>
    rw [fingerTreeRun_singleton, extremumStack_singleton,
      ExtremumStack.pairs_singleton, ExtremumStack.length_singleton]
    refine ⟨Data.TwoThreeTree.toList_mkLeaf _ _, ?_, Data.TwoThreeTree.IsValidCache.mkLeaf _ _, ?_⟩
    · rw [Data.TwoThreeTree.mkLeaf_def]; exact Data.TwoThreeTree.IsBalanced.leaf _ _
    · rw [Data.TwoThreeTree.mkLeaf_def, Data.TwoThreeTree.nodeCount_leaf]; omega
  | snoc w x ih =>
    rcases ih with ⟨hlist, hb, hv, _⟩
    have hstep := fingerTreeStepWithOps_spec hb hv hlist x
    rw [fingerTreeRun_snoc, extremumStack_snoc]
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
    have hnc := hstep.2.1.nodeCount_le_two_mul
    have hsz : (fingerTreeStep (fingerTreeRun w) x).size = ((extremumStack w).step x).length := by
      rw [← Data.TwoThreeTree.length_toList, hstep.1, ExtremumStack.length_def]
    omega

/-- Leaf list of `fingerTreeRun w` equals `(extremumStack w).pairs` exactly. -/
theorem fingerTreeRun_toList {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (fingerTreeRun w).toList = (extremumStack w).pairs := (fingerTreeRun_spec w).1

/-- `fingerTreeRun w` is always balanced. -/
theorem fingerTreeRun_isBalanced {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (fingerTreeRun w).IsBalanced := (fingerTreeRun_spec w).2.1

/-- `fingerTreeRun w` always has valid `pairSummary` caches. -/
theorem fingerTreeRun_isValidCache {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    Data.TwoThreeTree.IsValidCache pairSummary (fingerTreeRun w) := (fingerTreeRun_spec w).2.2.1

/-- Leaf count `(fingerTreeRun w).size` equals `(extremumStack w).length`. -/
@[simp, grind =]
theorem fingerTreeRun_size {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (fingerTreeRun w).size = (extremumStack w).length := by
  rw [← Data.TwoThreeTree.length_toList, fingerTreeRun_toList, ExtremumStack.length_def]

/-- `(fingerTreeRun w).toList` is compact (contains zero dead pairs). -/
theorem fingerTreeRun_isCompactPairs {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    IsCompactPairs (fingerTreeRun w).toList := by
  rw [fingerTreeRun_toList]; exact isCompactPairs_of_extremumStack (extremumStack w)

/-- `(fun w ↦ (fingerTreeRun w).toList)` is an $\mathcal{R}$-minimal representation over
$\mathcal{G}_L$. -/
theorem fingerTreeRun_toList_isRMinimalRepr (L : ℕ) :
    IsRMinimalRepr L (fun w ↦ (fingerTreeRun w).toList) (encodeGridPairList L) := by
  refine ⟨⟨id, Computable.id, fun u ↦ ?_⟩, ⟨0, fun u ↦ ?_⟩⟩
  · rw [id_eq, fingerTreeRun_toList u, encodeGridStack_def]
  · rw [fingerTreeRun_toList u, encodeGridStack_def]; exact Nat.le_refl _

/-- Genuine finger-tree online algorithm implementing `DeterministicOnlineCompactRepr L`
(Definition 7.2 and Theorem 7.11). -/
@[expose] def fingerTreeAlgo (L : ℕ) : DeterministicOnlineCompactRepr L where
  State := ExtremumTree (PreisachGrid L)
  init x := Data.TwoThreeTree.mkLeaf pairSummary (x, x)
  step := fingerTreeStep
  enc t := encodeGridPairList L t.toList
  stored t := t.toList.map (·, true)
  compact_dead _ := isCompactTagged_of_canonical _
  exact_active w := by
    change (activePairs ((w.toList.tail.foldl fingerTreeStep
      (Data.TwoThreeTree.mkLeaf pairSummary
        (w.toList.head w.nonempty, w.toList.head w.nonempty))).toList.map
          (·, true))).toFinset = (extremumStack w).pairs.toFinset
    rw [activePairs_of_canonical, ← fingerTreeRun_def, fingerTreeRun_toList]
  rMinimal := by
    refine ⟨⟨id, Computable.id, fun u ↦ ?_⟩, ⟨0, fun u ↦ ?_⟩⟩
    · change encodeGridPairList L (fingerTreeRun u).toList = encodeGridStack L (extremumStack u)
      rw [fingerTreeRun_toList, encodeGridStack_def]
    · change prefixComplexity (encodeGridPairList L (fingerTreeRun u).toList) ≤
        prefixComplexity (encodeGridStack L (extremumStack u)) + 0
      rw [fingerTreeRun_toList, encodeGridStack_def]; exact Nat.le_refl _

/-- Online execution of `fingerTreeAlgo L` coincides with `fingerTreeRun`. -/
@[simp, grind =]
theorem fingerTreeAlgo_run_eq (L : ℕ) (w : NonemptyWord (PreisachGrid L)) :
    (fingerTreeAlgo L).run w = fingerTreeRun w := by
  rw [DeterministicOnlineCompactRepr.run_def]; rfl

/-- General finger-tree online algorithm implementing `OnlineCompactAlgo α` over any linearly
ordered value domain `α` (Definition 7.2 and Theorem 7.11). -/
@[expose] def fingerTreeAlgoGeneral (α : Type*) [LinearOrder α] : OnlineCompactAlgo α where
  State := ExtremumTree α
  init x := Data.TwoThreeTree.mkLeaf pairSummary (x, x)
  step := fingerTreeStep
  stored t := t.toList.map (·, true)
  compact_dead _ := isCompactTagged_of_canonical _
  exact_active w := by
    change (activePairs ((w.toList.tail.foldl fingerTreeStep
      (Data.TwoThreeTree.mkLeaf pairSummary
        (w.toList.head w.nonempty, w.toList.head w.nonempty))).toList.map
          (·, true))).toFinset = (extremumStack w).pairs.toFinset
    rw [activePairs_of_canonical, ← fingerTreeRun_def, fingerTreeRun_toList]

/-- Online execution of `fingerTreeAlgoGeneral α` coincides with `fingerTreeRun`. -/
@[simp, grind =]
theorem fingerTreeAlgoGeneral_run_eq (α : Type*) [LinearOrder α] (w : NonemptyWord α) :
    (fingerTreeAlgoGeneral α).run w = fingerTreeRun w := by
  rw [OnlineCompactAlgo.run_def]; rfl

end OnlineFingerTreeUpdate

section V2Alg2ReversalNote

/-- Literal maximum-reversal block of `v2` Algorithm 2 (`\label{alg:ftree}`,
`preisach_unified_NN.tex`, lines 1346–1366): split `t` at `domPred ePrev`, take `mLast` from
`T_suf.ViewFirst().m` when `T_suf ≠ ∅`, else `T_pre.ViewLast().m` when `T_pre ≠ ∅` (else `ePrev`
on an empty stack), and push `(ePrev, mLast)` onto `T_pre`. -/
def printedV2Alg2Reversal {α : Type*} [LinearOrder α] (t : ExtremumTree α) (ePrev : α) :
    ExtremumTree α :=
  let (tPre, tSuf, _) := Data.TwoThreeTree.splitWithVisits (domPred ePrev) 1 t
  let mLast := match ftreeViewFirst tSuf with
    | some p => p.2
    | none => match ftreeViewLast tPre with | some q => q.2 | none => ePrev
  ftreePush tPre (ePrev, mLast)

/-- Definitional expansion of `printedV2Alg2Reversal`. -/
theorem printedV2Alg2Reversal_def {α : Type*} [LinearOrder α] (t : ExtremumTree α)
    (ePrev : α) :
    printedV2Alg2Reversal t ePrev =
      let (tPre, tSuf, _) := Data.TwoThreeTree.splitWithVisits (domPred ePrev) 1 t
      let mLast := match ftreeViewFirst tSuf with
        | some p => p.2
        | none => match ftreeViewLast tPre with | some q => q.2 | none => ePrev
      ftreePush tPre (ePrev, mLast) := by unfold printedV2Alg2Reversal; rfl

/-- Exact list-level semantics of `printedV2Alg2Reversal` on any balanced, cache-valid tree `t`. -/
theorem printedV2Alg2Reversal_toList {α : Type*} [LinearOrder α] {t : ExtremumTree α}
    (hb : t.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary t) (ePrev : α) :
    let iStar := domBoundary t.toList ePrev
    let lPre := t.toList.take iStar
    let lSuf := t.toList.drop iStar
    let mLast := match lSuf.head? with
      | some p => p.2
      | none => match lPre.getLast? with | some q => q.2 | none => ePrev
    (printedV2Alg2Reversal t ePrev).toList = lPre ++ [(ePrev, mLast)] := by
  have hsp := Data.TwoThreeTree.splitWithVisits_spec pairSummary (domPred_right_mono ePrev) hb hv 1
  rcases hsr : Data.TwoThreeTree.splitWithVisits (domPred ePrev) 1 t with ⟨tPre, tSuf, v⟩
  simp only [hsr] at hsp
  rcases hsp with ⟨hPreList, hSufList, hPreBal, hSufBal, hPreVal, _, _⟩
  rw [findPrefixIdx_domPred_eq_domBoundary] at hPreList hSufList
  rw [printedV2Alg2Reversal_def, hsr]; dsimp only
  rw [ftreeViewFirst_eq_head? hSufBal, ftreeViewLast_eq_getLast? hPreBal,
    ftreePush_toList hPreBal hPreVal, hPreList, hSufList]

/-- Valid 2-pair finger-tree stack `[(3/4, 0), (2/4, 1/4)]` on $\mathcal{G}_8$ witnessing the
`v2` `T_suf.ViewFirst().m` wipe fix. -/
def v2WipeInitTree : ExtremumTree (PreisachGrid 8) :=
  Data.TwoThreeTree.ofList pairSummary [(⟨6, by decide⟩, ⟨0, by decide⟩),
    (⟨4, by decide⟩, ⟨2, by decide⟩)]

/-- Confirmed local maximum `e_prev = 5/8` on $\mathcal{G}_8$ wiping `(2/4, 1/4)`. -/
def v2WipePrevExtremum : PreisachGrid 8 := ⟨5, by decide⟩

/-- `v2WipeInitTree` is balanced, cache-valid, stores `[(3/4, 0), (2/4, 1/4)]`, and satisfies
`IsStrictExtremumStack`. -/
theorem v2WipeInitTree_valid :
    v2WipeInitTree.IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary v2WipeInitTree ∧
      v2WipeInitTree.toList =
        [(⟨6, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩)] ∧
      IsStrictExtremumStack v2WipeInitTree.toList := by
  have hb := Data.TwoThreeTree.ofList_isBalanced pairSummary
    ([(⟨6, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩)] :
      List (PreisachGrid 8 × PreisachGrid 8))
  have hv := Data.TwoThreeTree.ofList_isValidCache pairSummary
    ([(⟨6, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩)] :
      List (PreisachGrid 8 × PreisachGrid 8))
  have hl : v2WipeInitTree.toList =
      [(⟨6, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩)] :=
    Data.TwoThreeTree.ofList_toList pairSummary _
  refine ⟨hb, hv, hl, ?_⟩
  rw [hl, isStrictExtremumStack_def]
  refine ⟨by simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt],
    by simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt], fun p hp ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

private lemma list_head_cons_ft {α : Type*} {l : List α} (h : l ≠ []) {a : α} {as : List α}
    (hl : l = a :: as) : l.head h = a := by subst hl; rfl

/-- `v2WipeInitTree.toList` is reachable from the concrete $\mathcal{G}_8$ word
`[3/4, 0, 2/4, 1/4]`. -/
theorem v2WipeInitTree_reachable :
    v2WipeInitTree.toList =
      (extremumStack (NonemptyWord.cons ⟨6, by decide⟩
        (NonemptyWord.cons ⟨0, by decide⟩
          (NonemptyWord.cons ⟨4, by decide⟩ (NonemptyWord.singleton ⟨2, by decide⟩))))).pairs := by
  let u6 : PreisachGrid 8 := ⟨6, by decide⟩; let u0 : PreisachGrid 8 := ⟨0, by decide⟩
  let u4 : PreisachGrid 8 := ⟨4, by decide⟩; let u2 : PreisachGrid 8 := ⟨2, by decide⟩
  let w1 : NonemptyWord (PreisachGrid 8) := (NonemptyWord.singleton u6).snoc u0
  let w2 : NonemptyWord (PreisachGrid 8) := w1.snoc u4
  have hw3 : NonemptyWord.cons u6 (NonemptyWord.cons u0
      (NonemptyWord.cons u4 (NonemptyWord.singleton u2))) = w2.snoc u2 := rfl
  obtain ⟨hr1, hs1, _⟩ := ExtremumStack.stepWithOps_of_lt (s := ExtremumStack.singleton u6)
    (x := u0) (by decide)
  have ht1 : (ExtremumStack.singleton u6).pairs.takeWhile (fun p ↦ decide (p.2 < u0)) = [] := by
    rw [ExtremumStack.pairs_singleton, List.takeWhile_cons]; decide
  have hd1 : (ExtremumStack.singleton u6).pairs.dropWhile (fun p ↦ decide (p.2 < u0)) =
      [(u6, u6)] := by rw [ExtremumStack.pairs_singleton, List.dropWhile_cons]; decide
  have hp1 : (extremumStack w1).pairs = [(u6, u0)] := by
    rw [extremumStack_snoc, extremumStack_singleton, hs1, ht1, list_head_cons_ft hr1 hd1]; rfl
  obtain ⟨hs2, _⟩ := ExtremumStack.stepWithOps_of_gt (s := extremumStack w1) (x := u4)
    (by rw [currentLevel_extremumStack]; change u0 < u4; decide)
  have ht2 : (extremumStack w1).pairs.takeWhile (fun p ↦ decide (u4 < p.1)) = [(u6, u0)] := by
    rw [hp1, List.takeWhile_cons]; decide
  have hp2 : (extremumStack w2).pairs = [(u6, u0), (u4, u4)] := by
    rw [extremumStack_snoc, hs2, ht2]; rfl
  obtain ⟨hr3, hs3, _⟩ := ExtremumStack.stepWithOps_of_lt (s := extremumStack w2) (x := u2)
    (by rw [currentLevel_extremumStack]; change u2 < u4; decide)
  have ht3 : (extremumStack w2).pairs.takeWhile (fun p ↦ decide (p.2 < u2)) = [(u6, u0)] := by
    rw [hp2, List.takeWhile_cons, List.takeWhile_cons]; decide
  have hd3 : (extremumStack w2).pairs.dropWhile (fun p ↦ decide (p.2 < u2)) = [(u4, u4)] := by
    rw [hp2, List.dropWhile_cons, List.dropWhile_cons]; decide
  rw [v2WipeInitTree_valid.2.2.1, hw3, extremumStack_snoc, hs3, ht3, list_head_cons_ft hr3 hd3]; rfl

/-- On `v2WipeInitTree` with `e_prev = 5/8`, `v2`'s wipe branch (`T_suf.ViewFirst().m = 1/4`)
produces `[(3/4, 0), (5/8, 1/4)]`. -/
theorem printedV2Alg2Reversal_wipe_toList :
    (printedV2Alg2Reversal v2WipeInitTree v2WipePrevExtremum).toList =
      [(⟨6, by decide⟩, ⟨0, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩)] := by
  have h := printedV2Alg2Reversal_toList v2WipeInitTree_valid.1 v2WipeInitTree_valid.2.1
    v2WipePrevExtremum
  rw [v2WipeInitTree_valid.2.2.1] at h
  have hi : domBoundary (α := PreisachGrid 8)
      [(⟨6, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩)]
      v2WipePrevExtremum = 1 := by
    rw [domBoundary_def]; simp [v2WipePrevExtremum, PreisachGrid.le_iff_index_le]
  dsimp only at h
  rw [hi] at h
  exact h

/-- Positive wipe confirmation: when a wipe occurs (`T_suf ≠ ∅`), `v2`'s `T_suf.ViewFirst().m`
rule produces a valid `IsStrictExtremumStack`, fixing the `T.FindMin()` wipe bug. -/
theorem isStrictExtremumStack_printedV2Alg2Reversal_wipe :
    IsStrictExtremumStack (printedV2Alg2Reversal v2WipeInitTree v2WipePrevExtremum).toList := by
  rw [printedV2Alg2Reversal_wipe_toList, isStrictExtremumStack_def]
  refine ⟨by simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt],
    by simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt], fun p hp ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

/-- Initial valid 1-pair finger-tree stack `[(3/4, 1/4)]` on $\mathcal{G}_4$ witnessing the
no-wipe duplication case in `v2` Algorithm 2. -/
def v2NoWipeInitTree : ExtremumTree (PreisachGrid 4) :=
  Data.TwoThreeTree.ofList pairSummary [(⟨3, by decide⟩, ⟨1, by decide⟩)]

/-- Confirmed local maximum `e_prev = 2/4` on $\mathcal{G}_4$ triggering the no-wipe branch. -/
def v2NoWipePrevExtremum : PreisachGrid 4 := ⟨2, by decide⟩

/-- `v2NoWipeInitTree` is balanced, cache-valid, represents `[(3/4, 1/4)]`, and satisfies
`IsStrictExtremumStack`. -/
theorem v2NoWipeInitTree_valid :
    v2NoWipeInitTree.IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary v2NoWipeInitTree ∧
      v2NoWipeInitTree.toList = [(⟨3, by decide⟩, ⟨1, by decide⟩)] ∧
      IsStrictExtremumStack v2NoWipeInitTree.toList := by
  have hb := Data.TwoThreeTree.ofList_isBalanced pairSummary
    ([(⟨3, by decide⟩, ⟨1, by decide⟩)] : List (PreisachGrid 4 × PreisachGrid 4))
  have hv := Data.TwoThreeTree.ofList_isValidCache pairSummary
    ([(⟨3, by decide⟩, ⟨1, by decide⟩)] : List (PreisachGrid 4 × PreisachGrid 4))
  have hl : v2NoWipeInitTree.toList = [(⟨3, by decide⟩, ⟨1, by decide⟩)] :=
    Data.TwoThreeTree.ofList_toList pairSummary _
  refine ⟨hb, hv, hl, ?_⟩; rw [hl, isStrictExtremumStack_singleton]; decide

/-- `v2NoWipeInitTree.toList` is reachable from the concrete $\mathcal{G}_4$ word `[3/4, 1/4]`. -/
theorem v2NoWipeInitTree_reachable :
    v2NoWipeInitTree.toList =
      (extremumStack (NonemptyWord.cons ⟨3, by decide⟩
        (NonemptyWord.singleton ⟨1, by decide⟩))).pairs := by
  let u3 : PreisachGrid 4 := ⟨3, by decide⟩; let u1 : PreisachGrid 4 := ⟨1, by decide⟩
  have hw : NonemptyWord.cons u3 (NonemptyWord.singleton u1) =
      (NonemptyWord.singleton u3).snoc u1 := rfl
  obtain ⟨hrest, hstep, _⟩ := ExtremumStack.stepWithOps_of_lt (s := ExtremumStack.singleton u3)
    (x := u1) (by decide)
  have htake : (ExtremumStack.singleton u3).pairs.takeWhile (fun p ↦ decide (p.2 < u1)) = [] := by
    rw [ExtremumStack.pairs_singleton, List.takeWhile_cons]; decide
  have hdrop : (ExtremumStack.singleton u3).pairs.dropWhile (fun p ↦ decide (p.2 < u1)) =
      [(u3, u3)] := by rw [ExtremumStack.pairs_singleton, List.dropWhile_cons]; decide
  rw [v2NoWipeInitTree_valid.2.2.1, hw, extremumStack_snoc, extremumStack_singleton, hstep, htake,
    list_head_cons_ft hrest hdrop]; rfl

/-- On `v2NoWipeInitTree` with `e_prev = 2/4`, no wipe occurs (`T_suf = ∅`) and `v2`'s
`m_last ← T_pre.ViewLast().m` branch produces `[(3/4, 1/4), (2/4, 1/4)]`. -/
theorem printedV2Alg2Reversal_noWipe_toList :
    (printedV2Alg2Reversal v2NoWipeInitTree v2NoWipePrevExtremum).toList =
      [(⟨3, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩)] := by
  have h := printedV2Alg2Reversal_toList v2NoWipeInitTree_valid.1 v2NoWipeInitTree_valid.2.1
    v2NoWipePrevExtremum
  rw [v2NoWipeInitTree_valid.2.2.1] at h
  have hi : domBoundary (α := PreisachGrid 4)
      [(⟨3, by decide⟩, ⟨1, by decide⟩)] v2NoWipePrevExtremum = 1 := by
    rw [domBoundary_def]; simp [v2NoWipePrevExtremum, PreisachGrid.le_iff_index_le]
  dsimp only at h
  rw [hi] at h
  exact h

/-- No-wipe duplication counterexample: when `T_suf = ∅` and `T_pre ≠ ∅`, `v2` Algorithm 2's
`m_last ← T_pre.ViewLast().m` rule duplicates $m_1 = 1/4$ and violates `IsStrictExtremumStack`
($1/4 \not< 1/4$). -/
theorem not_isStrictExtremumStack_printedV2Alg2Reversal_noWipe :
    ¬ IsStrictExtremumStack
      (printedV2Alg2Reversal v2NoWipeInitTree v2NoWipePrevExtremum).toList := by
  rw [printedV2Alg2Reversal_noWipe_toList, isStrictExtremumStack_def]
  intro ⟨_, hchain2, _⟩; exact absurd (List.isChain_cons_cons.mp hchain2).1 (by decide)

/-- Per-step `fingerTreeStep` avoids the no-wipe duplication: stepping `v2NoWipeInitTree` by
`v2NoWipePrevExtremum = 2/4` yields the compact pair list `[(3/4, 1/4), (2/4, 2/4)]` with
strictly increasing minima ($1/4 < 2/4$), and continuing to `1/4` yields `[(3/4, 1/4)]`,
preserving `IsStrictExtremumStack`. -/
theorem fingerTreeStep_noWipe_repair :
    let t1 := fingerTreeStep v2NoWipeInitTree v2NoWipePrevExtremum
    let t2 := fingerTreeStep t1 ⟨1, by decide⟩
    t1.toList = [(⟨3, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩)] ∧
      IsCompactPairs t1.toList ∧
      t2.toList = [(⟨3, by decide⟩, ⟨1, by decide⟩)] ∧
      IsStrictExtremumStack t2.toList := by
  let w4 : NonemptyWord (PreisachGrid 4) :=
    NonemptyWord.cons ⟨3, by decide⟩ (NonemptyWord.singleton ⟨1, by decide⟩)
  let s4 := extremumStack w4
  have hstep1 := fingerTreeStepWithOps_spec v2NoWipeInitTree_valid.1 v2NoWipeInitTree_valid.2.1
    v2NoWipeInitTree_reachable v2NoWipePrevExtremum
  obtain ⟨hgt, _⟩ := ExtremumStack.stepWithOps_of_gt (s := s4) (x := v2NoWipePrevExtremum)
    (by rw [currentLevel_extremumStack]; decide)
  have htake : s4.pairs.takeWhile (fun p ↦ decide (v2NoWipePrevExtremum < p.1)) =
      [(⟨3, by decide⟩, ⟨1, by decide⟩)] := by
    rw [← v2NoWipeInitTree_reachable, v2NoWipeInitTree_valid.2.2.1, List.takeWhile_cons]; decide
  have ht1 : (fingerTreeStep v2NoWipeInitTree v2NoWipePrevExtremum).toList =
      [(⟨3, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩)] := by
    rw [hstep1.1, hgt, htake]; rfl
  have hcomp1 : IsCompactPairs (fingerTreeStep v2NoWipeInitTree v2NoWipePrevExtremum).toList := by
    rw [hstep1.1]; exact isCompactPairs_of_extremumStack (s4.step v2NoWipePrevExtremum)
  have hstep2 := fingerTreeStepWithOps_spec hstep1.2.1 hstep1.2.2.1 hstep1.1 ⟨1, by decide⟩
  obtain ⟨hr2, hlt2, _⟩ := ExtremumStack.stepWithOps_of_lt (s := s4.step v2NoWipePrevExtremum)
    (x := (⟨1, by decide⟩ : PreisachGrid 4)) (by
      change (⟨1, by decide⟩ : PreisachGrid 4) <
        (extremumStack (w4.snoc v2NoWipePrevExtremum)).currentLevel
      rw [currentLevel_extremumStack]; decide)
  have htake2 : (s4.step v2NoWipePrevExtremum).pairs.takeWhile
      (fun p ↦ decide (p.2 < (⟨1, by decide⟩ : PreisachGrid 4))) = [] := by
    rw [← hstep1.1, ht1, List.takeWhile_cons]; decide
  have hdrop2 : (s4.step v2NoWipePrevExtremum).pairs.dropWhile
      (fun p ↦ decide (p.2 < (⟨1, by decide⟩ : PreisachGrid 4))) =
      [(⟨3, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩)] := by
    rw [← hstep1.1, ht1, List.dropWhile_cons]; decide
  have ht2 : (fingerTreeStep (fingerTreeStep v2NoWipeInitTree v2NoWipePrevExtremum)
      ⟨1, by decide⟩).toList = [(⟨3, by decide⟩, ⟨1, by decide⟩)] := by
    rw [hstep2.1, hlt2, htake2, list_head_cons_ft hr2 hdrop2]; rfl
  refine ⟨ht1, hcomp1, ht2, ?_⟩
  rw [ht2, isStrictExtremumStack_singleton]; decide

end V2Alg2ReversalNote

section Theorem711WorstCase

/-- Theorem 7.11, Part 1 (`\label{thm:ftree}`, lines 1378–1381): worst-case structural tree
visits per step are bounded by `10 * Nat.clog 2 ((fingerTreeRun w).size + 1) + 6` ($O(\log k)$). -/
theorem fingerTree_stepOps_le_clog {α : Type*} [LinearOrder α] (w : NonemptyWord α) (u : α) :
    fingerTreeStepOps (fingerTreeRun w) u ≤
      10 * Nat.clog 2 ((fingerTreeRun w).size + 1) + 6 :=
  fingerTreeStepOps_le_clog (fingerTreeRun_isBalanced w) (fingerTreeRun_isValidCache w)
    (fingerTreeRun_toList w) u

/-- Theorem 7.11, Part 1 in terms of current stack depth `k = (extremumStack w).length`. -/
theorem fingerTree_stepOps_le_clog_length {α : Type*} [LinearOrder α]
    (w : NonemptyWord α) (u : α) :
    fingerTreeStepOps (fingerTreeRun w) u ≤
      10 * Nat.clog 2 ((extremumStack w).length + 1) + 6 := by
  rw [← fingerTreeRun_size w]; exact fingerTree_stepOps_le_clog w u

/-- Theorem 7.11, Part 1 global-wipe consequence (`\label{thm:ftree}`, lines 1379–1381): even
when `u` dominates all $k$ pairs ($d = k$), `ftreeSplitDom` reduces the tree to size `0` while
`fingerTreeStepOps` remains $O(\log k)$. -/
theorem fingerTree_globalWipe_le_clog {α : Type*} [LinearOrder α]
    (w : NonemptyWord α) {u : α} (hwipe : ∀ p ∈ (extremumStack w).pairs, p.1 < u) :
    wipedPairCount (fingerTreeRun w).toList u = (extremumStack w).length ∧
      (stackDeactivatedPairs (extremumStack w) u).card = (extremumStack w).length ∧
      (ftreeSplitDom (fingerTreeRun w) u).size = 0 ∧
      fingerTreeStepOps (fingerTreeRun w) u ≤
        10 * Nat.clog 2 ((extremumStack w).length + 1) + 6 := by
  have hb := fingerTreeRun_isBalanced w; have hv := fingerTreeRun_isValidCache w
  have hl := fingerTreeRun_toList w
  have hwipe' : ∀ p ∈ (fingerTreeRun w).toList, p.1 < u := by rw [hl]; exact hwipe
  have hdom := domBoundary_eq_zero_of_forall_lt hwipe'
  have hsz : (ftreeSplitDom (fingerTreeRun w) u).size = 0 := by
    rw [← Data.TwoThreeTree.length_toList, ftreeSplitDom_toList hb hv u, survivingPrefix_def,
      hdom.1, List.take_zero, List.length_nil]
  refine ⟨?_, (stackOutputChange_of_forall_lt (extremumStack w) hwipe).1, hsz,
    fingerTree_stepOps_le_clog_length w u⟩
  rw [hdom.2, hl, ExtremumStack.length_def]

/-- Theorem 7.11, Part 2 (`\label{thm:ftree}`, lines 1382–1383): the surviving prefix size plus
the number of wiped pairs equals `T.size`, so `ftreeSplitDom T u` incurs exact $\Theta(d)$ output
changes `wipedPairCount T.toList u`. -/
theorem fingerTree_outputChanges_eq_wipedCount {α : Type*} [LinearOrder α] {T : ExtremumTree α}
    (hb : T.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary T) (u : α) :
    (ftreeSplitDom T u).size + wipedPairCount T.toList u = T.size ∧
      T.size - (ftreeSplitDom T u).size = wipedPairCount T.toList u := by
  have h1 : (ftreeSplitDom T u).size = (survivingPrefix T.toList u).length := by
    rw [← Data.TwoThreeTree.length_toList, ftreeSplitDom_toList hb hv u]
  have h2 := length_survivingPrefix_add_wipedPairCount T.toList u
  rw [Data.TwoThreeTree.length_toList T] at h2; rw [h1]; exact ⟨h2, by omega⟩

/-- Theorem 7.11, Part 2 (`\label{thm:ftree}`, lines 1382–1383) in the model-independent
output-change model of Definition 7.3: `fingerTreeAlgo L` incurs the exact
canonical deactivated-pair count `(stackDeactivatedPairs (extremumStack w) u).card` and
`stackOutputChangeCost (extremumStack w) u`, matching Theorem 7.4's lower bound. -/
theorem fingerTree_outputChanges_eq_deactivated (L : ℕ) (w : NonemptyWord (PreisachGrid L))
    (u : PreisachGrid L) :
    (deactivatedPairs (fingerTreeAlgo L) w u).card =
        (stackDeactivatedPairs (extremumStack w) u).card ∧
      onlineOutputChangeCost (fingerTreeAlgo L) w u =
        stackOutputChangeCost (extremumStack w) u := by
  have hoc := onlineOutputChangeCost_eq_canonical (fingerTreeAlgo L) w u
  exact ⟨congrArg Finset.card hoc.1, hoc.2.2⟩

/-- Theorem 7.11, Part 2 (`\label{thm:ftree}`, lines 1382–1383) over any linearly ordered domain
`α`: `fingerTreeAlgoGeneral α` incurs the exact canonical deactivated-pair count
`(stackDeactivatedPairs (extremumStack w) u).card` and `stackOutputChangeCost (extremumStack w)
u`, matching Theorem 7.4's lower bound. -/
theorem fingerTree_outputChanges_eq_deactivated_general (α : Type*) [LinearOrder α]
    (w : NonemptyWord α) (u : α) :
    (algoDeactivatedPairs (fingerTreeAlgoGeneral α) w u).card =
        (stackDeactivatedPairs (extremumStack w) u).card ∧
      algoOutputChangeCost (fingerTreeAlgoGeneral α) w u =
        stackOutputChangeCost (extremumStack w) u := by
  have hoc := algoOutputChangeCost_eq_canonical (fingerTreeAlgoGeneral α) w u
  exact ⟨congrArg Finset.card hoc.1, hoc.2.2⟩

/-- Theorem 7.11, Part 3 (`\label{thm:ftree}`, line 1384): total node space is linear in the
current stack depth $k = |(extremumStack w).pairs|$. -/
theorem fingerTreeRun_nodeCount_le {α : Type*} [LinearOrder α] (w : NonemptyWord α) :
    (fingerTreeRun w).nodeCount ≤ 2 * (extremumStack w).length := (fingerTreeRun_spec w).2.2.2

/-- Theorem 7.11 (`\label{thm:ftree}`, lines 1373–1388): `fingerTreeAlgo L` maintains an exact,
compact $\mathcal{R}$-minimal representation over $\mathcal{G}_L$ achieving $O(\log k)$ worst-case
visits per step (including global wipes), exact output-change counts matching Definition 7.3 and
Theorem 7.4, $O(k)$ node space, and zero approximation error. -/
theorem fingerTree_exact_worstCase (L : ℕ) :
    IsRMinimalRepr L (fun w ↦ ((fingerTreeAlgo L).run w).toList) (encodeGridPairList L) ∧
      (∀ w : NonemptyWord (PreisachGrid L),
        (fingerTreeAlgo L).deadCount ((fingerTreeAlgo L).run w) = 0 ∧
        (fingerTreeAlgo L).activeSet ((fingerTreeAlgo L).run w) =
          (extremumStack w).pairs.toFinset ∧
        ((fingerTreeAlgo L).run w).toList = (extremumStack w).pairs ∧
        ((fingerTreeAlgo L).run w).IsBalanced ∧
        Data.TwoThreeTree.IsValidCache pairSummary ((fingerTreeAlgo L).run w) ∧
        ((fingerTreeAlgo L).run w).nodeCount ≤ 2 * (extremumStack w).length ∧
        ∀ u : PreisachGrid L,
          fingerTreeStepOps ((fingerTreeAlgo L).run w) u ≤
            10 * Nat.clog 2 ((extremumStack w).length + 1) + 6 ∧
          (deactivatedPairs (fingerTreeAlgo L) w u).card =
            (stackDeactivatedPairs (extremumStack w) u).card ∧
          onlineOutputChangeCost (fingerTreeAlgo L) w u =
            stackOutputChangeCost (extremumStack w) u ∧
          (ftreeSplitDom ((fingerTreeAlgo L).run w) u).size +
              wipedPairCount ((fingerTreeAlgo L).run w).toList u = (extremumStack w).length ∧
          (extremumStack w).length - (ftreeSplitDom ((fingerTreeAlgo L).run w) u).size =
            wipedPairCount ((fingerTreeAlgo L).run w).toList u) := by
  refine ⟨by simpa [fingerTreeAlgo_run_eq] using fingerTreeRun_toList_isRMinimalRepr L, fun w ↦ ?_⟩
  have hspec := fingerTreeRun_spec w
  refine ⟨(fingerTreeAlgo L).deadCount_run_eq_zero w, (fingerTreeAlgo L).activeSet_run_eq w, ?_,
    ?_, ?_, ?_, fun u ↦ ?_⟩
  · rw [fingerTreeAlgo_run_eq]; exact hspec.1
  · rw [fingerTreeAlgo_run_eq]; exact hspec.2.1
  · rw [fingerTreeAlgo_run_eq]; exact hspec.2.2.1
  · rw [fingerTreeAlgo_run_eq]; exact hspec.2.2.2
  · have hoc := fingerTree_outputChanges_eq_wipedCount hspec.2.1 hspec.2.2.1 u
    have hde := fingerTree_outputChanges_eq_deactivated L w u
    rw [fingerTreeRun_size w] at hoc; rw [fingerTreeAlgo_run_eq]
    exact ⟨fingerTree_stepOps_le_clog_length w u, hde.1, hde.2, hoc.1, hoc.2⟩

/-- Theorem 7.11 (`\label{thm:ftree}`, lines 1373–1388) over any linearly ordered value domain
`α`: `fingerTreeAlgoGeneral α` maintains an exact compact representation with $O(\log k)$
worst-case visits per step, exact Definition 7.3 output changes, and $O(k)$ node space. -/
theorem fingerTree_exact_worstCase_general (α : Type*) [LinearOrder α] (w : NonemptyWord α) :
    (fingerTreeAlgoGeneral α).deadCount ((fingerTreeAlgoGeneral α).run w) = 0 ∧
      (fingerTreeAlgoGeneral α).activeSet ((fingerTreeAlgoGeneral α).run w) =
        (extremumStack w).pairs.toFinset ∧
      ((fingerTreeAlgoGeneral α).run w).toList = (extremumStack w).pairs ∧
      ((fingerTreeAlgoGeneral α).run w).IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary ((fingerTreeAlgoGeneral α).run w) ∧
      ((fingerTreeAlgoGeneral α).run w).nodeCount ≤ 2 * (extremumStack w).length ∧
      ∀ u : α,
        fingerTreeStepOps ((fingerTreeAlgoGeneral α).run w) u ≤
          10 * Nat.clog 2 ((extremumStack w).length + 1) + 6 ∧
        (algoDeactivatedPairs (fingerTreeAlgoGeneral α) w u).card =
          (stackDeactivatedPairs (extremumStack w) u).card ∧
        algoOutputChangeCost (fingerTreeAlgoGeneral α) w u =
          stackOutputChangeCost (extremumStack w) u := by
  have hspec := fingerTreeRun_spec w
  refine ⟨(fingerTreeAlgoGeneral α).deadCount_run_eq_zero w,
    (fingerTreeAlgoGeneral α).activeSet_run_eq w, ?_, ?_, ?_, ?_, fun u ↦ ?_⟩
  · rw [fingerTreeAlgoGeneral_run_eq]; exact hspec.1
  · rw [fingerTreeAlgoGeneral_run_eq]; exact hspec.2.1
  · rw [fingerTreeAlgoGeneral_run_eq]; exact hspec.2.2.1
  · rw [fingerTreeAlgoGeneral_run_eq]; exact hspec.2.2.2
  · have hde := fingerTree_outputChanges_eq_deactivated_general α w u
    rw [fingerTreeAlgoGeneral_run_eq]
    exact ⟨fingerTree_stepOps_le_clog_length w u, hde.1, hde.2⟩

end Theorem711WorstCase

section BufferComparisonRemark

/-- Lazy-propagation buffer stack state (Remark 7.12, lines 1439–1446): pairs a committed balanced
`ExtremumTree α` with a pending buffer `pending : List (α × α)` awaiting a flush. -/
structure LazyBufferStack (α : Type*) where
  /-- Committed 2-3 tree prefix of pairs. -/
  committed : ExtremumTree α
  /-- Unflushed buffered pairs. -/
  pending : List (α × α)

/-- Full logical pair sequence represented by a `LazyBufferStack α`. -/
def LazyBufferStack.logicalPairs {α : Type*} (B : LazyBufferStack α) : List (α × α) :=
  B.committed.toList ++ B.pending

/-- Definitional expansion of `LazyBufferStack.logicalPairs`. -/
theorem LazyBufferStack.logicalPairs_def {α : Type*} (B : LazyBufferStack α) :
    B.logicalPairs = B.committed.toList ++ B.pending := by unfold LazyBufferStack.logicalPairs; rfl

/-- Flushes all buffered pairs into `B.committed` using `ftreePush`, accumulating one buffer drain
step per element of `B.pending`. -/
def LazyBufferStack.flushAll {α : Type*} [LinearOrder α] (B : LazyBufferStack α) :
    ExtremumTree α × ℕ :=
  (B.pending.foldl ftreePush B.committed, B.pending.length)

/-- Definitional expansion of `LazyBufferStack.flushAll`. -/
theorem LazyBufferStack.flushAll_def {α : Type*} [LinearOrder α] (B : LazyBufferStack α) :
    B.flushAll = (B.pending.foldl ftreePush B.committed, B.pending.length) := by
  unfold LazyBufferStack.flushAll; rfl

/-- Flushing `B : LazyBufferStack α` produces a balanced, cache-valid `ExtremumTree α` storing
`B.logicalPairs` while requiring `B.pending.length` buffer-drain operations. -/
theorem LazyBufferStack.flushAll_spec {α : Type*} [LinearOrder α] {B : LazyBufferStack α}
    (hb : B.committed.IsBalanced) (hv : Data.TwoThreeTree.IsValidCache pairSummary B.committed) :
    B.flushAll.1.toList = B.logicalPairs ∧
      B.flushAll.1.IsBalanced ∧
      Data.TwoThreeTree.IsValidCache pairSummary B.flushAll.1 ∧
      B.flushAll.2 = B.pending.length := by
  have hfold : ∀ (l : List (α × α)) (t : ExtremumTree α),
      t.IsBalanced → Data.TwoThreeTree.IsValidCache pairSummary t →
      (l.foldl ftreePush t).toList = t.toList ++ l ∧
        (l.foldl ftreePush t).IsBalanced ∧
        Data.TwoThreeTree.IsValidCache pairSummary (l.foldl ftreePush t) := by
    intro l; induction l with
    | nil => intro t htb htv; exact ⟨by simp, htb, htv⟩
    | cons p ps ih =>
      intro t htb htv
      have hp := ftreePushWithOps_spec htb htv p
      obtain ⟨hl, hb', hv'⟩ := ih (ftreePush t p) hp.2.1 hp.2.2.1
      rw [List.foldl_cons, hl, hp.1, List.append_assoc]; exact ⟨rfl, hb', hv'⟩
  obtain ⟨hl, hb', hv'⟩ := hfold B.pending B.committed hb hv
  rw [flushAll_def, logicalPairs_def]; exact ⟨hl, hb', hv', rfl⟩

/-- Remark 7.12 (Comparison with buffer-based approaches, lines 1439–1446): when a
lazy-propagation buffer accumulates `k = (extremumStack w).length` pairs in `pending`
(`B.logicalPairs = (extremumStack w).pairs`), flushing on a dominating global maximum `u`
(`∀ p ∈ (extremumStack w).pairs, p.1 < u`) incurs `B.flushAll.2 = k` buffer flushes and
`k + 1` output changes (`k` deactivations), whereas `fingerTreeAlgo L` already maintains exact
`(extremumStack w).pairs` without buffered lag (`deadCount = 0`) and updates in
`≤ 10 * Nat.clog 2 (k + 1) + 6` structural tree visits. -/
theorem remark_buffer_comparison (L : ℕ) (w : NonemptyWord (PreisachGrid L))
    (u : PreisachGrid L) (hwipe : ∀ p ∈ (extremumStack w).pairs, p.1 < u) :
    let B : LazyBufferStack (PreisachGrid L) :=
      { committed := .empty, pending := (extremumStack w).pairs }
    B.logicalPairs = (extremumStack w).pairs ∧
      B.flushAll.2 = (extremumStack w).length ∧
      (stackDeactivatedPairs (extremumStack w) u).card = (extremumStack w).length ∧
      stackOutputChangeCost (extremumStack w) u = (extremumStack w).length + 1 ∧
      ((fingerTreeAlgo L).run w).toList = (extremumStack w).pairs ∧
      (fingerTreeAlgo L).deadCount ((fingerTreeAlgo L).run w) = 0 ∧
      fingerTreeStepOps ((fingerTreeAlgo L).run w) u ≤
        10 * Nat.clog 2 ((extremumStack w).length + 1) + 6 := by
  intro B
  have hgw := fingerTree_globalWipe_le_clog w hwipe
  have hoc := stackOutputChange_of_forall_lt (extremumStack w) hwipe
  refine ⟨by simp [B, LazyBufferStack.logicalPairs_def],
    by simp [B, LazyBufferStack.flushAll_def, ExtremumStack.length_def],
    hoc.1, hoc.2.2, ?_, (fingerTreeAlgo L).deadCount_run_eq_zero w, ?_⟩
  · rw [fingerTreeAlgo_run_eq, fingerTreeRun_toList]
  · rw [fingerTreeAlgo_run_eq]; exact hgw.2.2.2

end BufferComparisonRemark

end Papers.arxiv_2606_05245

end

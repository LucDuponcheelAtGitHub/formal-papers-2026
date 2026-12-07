module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Thomas, David Hidary, Arka Pal,
   "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling",
   arXiv:2602.16961 (v1), https://arxiv.org/abs/2602.16961. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import Papers.arxiv_2602_16961.VerificationDefs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Agnostic Linear Programs for Speculative Verification

This module formalizes bipartite transport feasibility, output-distribution characterizations of
prefix-matching and target-matching, and the information-agnostic linear programming
characterizations of valid multi-path and single-path verification algorithms under standard Lean
axioms.

## Main declarations

* `bipartite_transport_feasibility`, `prefixMatching_iff_bipartite`,
  `targetMatching_iff_sum_div_eq_one`, `exists_targetMatching_iff_sum_div_eq_one`,
  `targetMatching_iff_forall_nodeBudget_last_eq_zero`, `unsimplified_multiPath_lp`:
  bipartite transport feasibility, prefix-matching and target-matching characterizations, and the
  unsimplified output-distribution linear program.
* `MultiPathLPFeasible`, `SinglePathLPFeasible`, `singlePathLPFeasible_iff_multiPathLPFeasible_one`,
  `multiPathLPFeasible_of_validMultiPath`, `blockEfficiency_eq_sum_nodeBudget`,
  `exists_validMultiPath_of_multiPathLPFeasible`, `multiPathLPFeasible_iff_exists_validMultiPath`,
  `validMultiPath_iff_multiPathLPFeasible_of_prefixMatching`,
  `exists_isValidMultiPathAlg_of_multiPathLPFeasible`,
  `singlePathLPFeasible_of_validSinglePath`, `exists_validSinglePath_of_singlePathLPFeasible`,
  `singlePathLPFeasible_iff_exists_validSinglePath`,
  `validSinglePath_iff_singlePathLPFeasible_of_singlePrefixMatching`,
  `blockEfficiency_singlePath_eq_sum_nodeBudget`:
  the multi-path and single-path information-agnostic linear programming characterizations,
  realizability constructions, and fixed-rule equivalences among prefix-matching rules.
* `exists_not_validSinglePath_of_singlePathLPFeasible`,
  `exists_not_validMultiPath_of_multiPathLPFeasible`,
  `exists_not_prefixMatching_of_targetMatching_sum_eq_one`:
  explicit genuine-carrier counterexamples to the unquantified fixed-rule LP converse and to the
  literal wording of the target-matching appendix lemma.

## Source correspondence

Formalizes the linear programs and bipartite transport proofs (`\label{thm:single-lp}`, and the
unsimplified multi-path LP lemma) of Thomas, Hidary, and Pal,
"Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling"
(`arXiv:2602.16961v2`).

## Formalization Notes

* **Single-path and multi-path LP converse (`arXiv:2602.16961v2`, `\label{thm:single-lp}` and
  `\label{thm:multi-lp}`):** The source statements assert that a fixed verification rule `Φ` is
  valid if and only if its node budgets `D_Φ` are feasible in the corresponding linear program.
  Validity implies LP feasibility (`multiPathLPFeasible_of_validMultiPath`,
  `singlePathLPFeasible_of_validSinglePath`), every LP-feasible node-budget vector `D` is realized
  by some valid verification rule (`multiPathLPFeasible_iff_exists_validMultiPath`,
  `singlePathLPFeasible_iff_exists_validSinglePath`), and among prefix-matching rules LP
  feasibility is equivalent to validity
  (`validMultiPath_iff_multiPathLPFeasible_of_prefixMatching`,
  `validSinglePath_iff_singlePathLPFeasible_of_singlePrefixMatching`). However, the unquantified
  converse for an arbitrary fixed rule `Φ` fails because `nodeBudget` depends only on the marginal
  `outputDist`, as witnessed on `Bool` (`L = 1`, `K = 1`) by
  `exists_not_validSinglePath_of_singlePathLPFeasible` and
  `exists_not_validMultiPath_of_multiPathLPFeasible`.
* **Wording of target-matching lemma (`arXiv:2602.16961v2`):** The compiled
  statement writes "satisfies prefix-matching" instead of "satisfies target-matching" when stating
  the pathwise ratio-sum condition. The intended target-matching characterization holds as
  `targetMatching_iff_sum_div_eq_one` and `exists_targetMatching_iff_sum_div_eq_one`, whereas the
  literal prefix-matching wording fails on `Bool` (`L = 1`, `K = 1`) as witnessed by
  `exists_not_prefixMatching_of_targetMatching_sum_eq_one`.
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section AppendixALemmas

private lemma sum_filter_congr {α : Type*} [Fintype α]
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (f : α → ℝ) (h : ∀ x, P x ↔ Q x) :
    (∑ x ∈ Finset.univ.filter P, f x) = ∑ x ∈ Finset.univ.filter Q, f x :=
  Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h x)
    fun _ _ ↦ rfl

/-- **Bipartite transport feasibility.** Probability distributions `a` on `α` and `b` on `β` admit
a joint coupling supported on `R : α → β → Prop` if and only if every `S : Finset α` has `a`-mass
at most the `b`-mass of its `R`-neighborhood. -/
theorem bipartite_transport_feasibility {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R]
    (a : α → ℝ) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∑ x, a x = 1)
    (b : β → ℝ) (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∑ y, b y = 1) :
    (∃ π : α → β → ℝ,
      (∀ x y, 0 ≤ π x y) ∧ (∀ x y, ¬ R x y → π x y = 0) ∧
      (∀ x, ∑ y, π x y = a x) ∧ (∀ y, ∑ x, π x y = b y)) ↔
    ∀ S : Finset α, ∑ x ∈ S, a x ≤ ∑ y : β with (∃ x ∈ S, R x y), b y := by
  simp_rw [← TauCeti.isEdgeSupportedCoupling_iff R a b]
  rw [TauCeti.exists_isEdgeSupportedCoupling_iff ha0 hb0]
  refine ⟨fun ⟨_, hhall⟩ S ↦ ?_, fun h ↦ ⟨ha1.trans hb1.symm, fun A B hAB ↦ ?_⟩⟩
  · exact hhall S (Finset.univ.filter fun y : β ↦ ∃ x ∈ S, R x y)
      fun x hx y hR ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hx, hR⟩
  · refine (h A).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦ hb0 y)
    intro y hy; obtain ⟨_, x, hx, hR⟩ := Finset.mem_filter.mp hy; exact hAB x hx y hR

/-- Characterization of real-valued output distributions `R : NonemptySeq V L → ℝ` realizable by a
prefix-matching `K`-path verification rule `φ` when `1 ≤ K` and `V` is nonempty. -/
theorem prefixMatching_iff_bipartite {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K) (R : NonemptySeq V L → ℝ) :
    (∃ φ : MultiPathRule V L K,
      PrefixMatching φ ∧ ∀ u, (outputDist q c L K φ u).toReal = R u) ↔
    (∀ u, 0 ≤ R u) ∧ (∑ u, R u = 1) ∧
      ∀ S : Finset (NonemptySeq V L),
        ∑ u ∈ S, R u ≤
          ∑ X : Fin K → (Fin L → V) with
            (∃ u ∈ S, ∃ k : Fin K, IsPrefix (initNonempty u) (pathPrefix (X k) (Fin.last L))),
            (iidPaths q c L K X).toReal := by
  classical
  let Rel : NonemptySeq V L → (Fin K → (Fin L → V)) → Prop :=
    fun u X ↦ ∃ k : Fin K, initNonempty u ≤ pathPrefix (X k) (Fin.last L)
  let qX : (Fin K → (Fin L → V)) → ℝ := fun X ↦ (iidPaths q c L K X).toReal
  have hqX0 : ∀ X, 0 ≤ qX X := fun _ ↦ ENNReal.toReal_nonneg
  have hqX1 : ∑ X, qX X = 1 := PMF.sum_toReal_eq_one (iidPaths q c L K)
  constructor
  · rintro ⟨φ, hpref, hout⟩
    rw [prefixMatching_iff] at hpref
    have hR0 : ∀ u, 0 ≤ R u := fun u ↦ hout u ▸ ENNReal.toReal_nonneg
    have hR1 : ∑ u, R u = 1 := by simp_rw [← hout]; exact PMF.sum_toReal_eq_one _
    refine ⟨hR0, hR1, fun S ↦ ?_⟩
    have hbip := (bipartite_transport_feasibility Rel R hR0 hR1 qX hqX0 hqX1).mp
      ⟨fun u X ↦ qX X * (φ X u).toReal,
        fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        fun u X hnot ↦ by
          dsimp only
          have hzero : φ X u = 0 := by
            by_contra hne; exact hnot (hpref X u ((PMF.mem_support_iff (φ X) u).mpr hne))
          rw [hzero, ENNReal.toReal_zero, mul_zero],
        fun u ↦ by dsimp only [qX]; rw [← toReal_outputDist_apply, hout],
        fun X ↦ by dsimp only; rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]⟩ S
    exact hbip.trans_eq (sum_filter_congr _ fun _ ↦ Iff.rfl)
  · rintro ⟨hR0, hR1, hhall⟩
    have hhall' : ∀ S : Finset (NonemptySeq V L),
        ∑ u ∈ S, R u ≤ ∑ X : Fin K → (Fin L → V) with (∃ u ∈ S, Rel u X), qX X := fun S ↦
      (hhall S).trans_eq (sum_filter_congr _ fun _ ↦ Iff.rfl)
    obtain ⟨π, hπ0, hπsupp, hπleft, hπright⟩ :=
      (bipartite_transport_feasibility Rel R hR0 hR1 qX hqX0 hqX1).mpr hhall'
    let u₀ : NonemptySeq V L := ⟨0, Fin.snoc Fin.elim0 (Classical.arbitrary V)⟩
    have hu₀ : ∀ X : Fin K → (Fin L → V), Rel u₀ X := fun X ↦ ⟨⟨0, hK⟩, by
      have hinit : initNonempty u₀ = emptyBoundedSeq V L :=
        boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩
      rw [hinit]; exact emptyBoundedSeq_le _⟩
    let φ : MultiPathRule V L K := fun X ↦
      if hX : qX X = 0 then PMF.pure u₀
      else PMF.ofFintype (fun u ↦ ENNReal.ofReal (π u X / qX X)) (by
        have hqpos : 0 < qX X := lt_of_le_of_ne (hqX0 X) (Ne.symm hX)
        have hsum : (∑ u : NonemptySeq V L, π u X / qX X) = 1 := by
          rw [← Finset.sum_div, hπright X, div_self hX]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ div_nonneg (hπ0 u X) hqpos.le),
          hsum, ENNReal.ofReal_one])
    refine ⟨φ, (prefixMatching_iff φ).mpr fun X u hu ↦ ?_, fun u ↦ ?_⟩
    · dsimp only [φ] at hu; split_ifs at hu with hX
      · rw [PMF.mem_support_iff, PMF.pure_apply] at hu
        have heq : u = u₀ := by by_contra hne; exact hu (ite_eq_right hne)
        subst heq; exact hu₀ X
      · rw [PMF.mem_support_iff] at hu
        change ENNReal.ofReal (π u X / qX X) ≠ 0 at hu
        by_contra hnot; rw [hπsupp u X hnot, zero_div, ENNReal.ofReal_zero] at hu; exact hu rfl
    · rw [toReal_outputDist_apply]
      have hterm : ∀ X : Fin K → (Fin L → V),
          (iidPaths q c L K X).toReal * (φ X u).toReal = π u X := by
        intro X; change qX X * (φ X u).toReal = π u X; dsimp only [φ]; split_ifs with hX
        · rw [hX, zero_mul]
          have hle : π u X ≤ ∑ u' : NonemptySeq V L, π u' X :=
            Finset.single_le_sum (fun u' _ ↦ hπ0 u' X) (Finset.mem_univ u)
          rw [hπright X, hX] at hle; exact (le_antisymm hle (hπ0 u X)).symm
        · have hqpos : 0 < qX X := lt_of_le_of_ne (hqX0 X) (Ne.symm hX)
          change qX X * (ENNReal.ofReal (π u X / qX X)).toReal = π u X
          rw [ENNReal.toReal_ofReal (div_nonneg (hπ0 u X) hqpos.le), mul_div_cancel₀ _ hX]
      rw [Finset.sum_congr rfl fun X _ ↦ hterm X]; exact hπleft u

private lemma bind_extendNonempty_eq_iff_sum_div_eq_one {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (L : ℕ) (μ : PMF (NonemptySeq V L)) :
    μ.bind (fun u ↦ (arDist p (c ++ List.ofFn u.2) (L - u.1.1)).map (extendNonempty u)) =
        arDist p c (L + 1) ↔
      ∀ a : Fin (L + 1) → V,
        ∑ i : Fin (L + 1),
          (μ (fullPathPrefixNonempty a i)).toReal /
            (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1 := by
  rw [PMF.ext_iff]; refine forall_congr' fun a ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ a)]
  rw [bind_extendNonempty_apply, ENNReal.toReal_sum
    fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have hfull_pos : 0 < (arDist p c (L + 1) a).toReal := toReal_arDist_pos hp (L + 1) a
  have hterm : ∀ i : Fin (L + 1),
      (μ (fullPathPrefixNonempty a i) *
        arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
          (fullPathSuffix a i)).toReal =
      (arDist p c (L + 1) a).toReal *
        ((μ (fullPathPrefixNonempty a i)).toReal /
          (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal) := by
    intro i; rw [ENNReal.toReal_mul]
    have hfac := toReal_arDist_extendNonempty p c L
      (fullPathPrefixNonempty a i) (fullPathSuffix a i)
    rw [extendNonempty_fullPathPrefix_fullPathSuffix] at hfac
    have hfac' : (arDist p c (L + 1) a).toReal =
        (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal *
          (arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
            (fullPathSuffix a i)).toReal := hfac
    have hpi_pos : (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal ≠ 0 :=
      (toReal_arDist_pos hp _ _).ne'
    have hsuf :
        (arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
          (fullPathSuffix a i)).toReal =
        (arDist p c (L + 1) a).toReal /
          (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal :=
      eq_div_of_mul_eq hpi_pos (by rw [mul_comm, ← hfac'])
    rw [hsuf]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact ⟨fun h ↦ mul_left_cancel₀ hfull_pos.ne' (by simpa [mul_one] using h),
    fun h ↦ by rw [h, mul_one]⟩

/-- Characterization of `TargetMatching` under `FullSupportOn p c` via pathwise probability-ratio
sums. -/
theorem targetMatching_iff_sum_div_eq_one {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (q : List V → PMF V) (L K : ℕ) (φ : MultiPathRule V L K) :
    TargetMatching p q c L K φ ↔
      ∀ a : Fin (L + 1) → V,
        ∑ i : Fin (L + 1),
          (outputDist q c L K φ (fullPathPrefixNonempty a i)).toReal /
            (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1 := by
  rw [targetMatching_iff]
  exact bind_extendNonempty_eq_iff_sum_div_eq_one hp L (outputDist q c L K φ)

/-- Characterization of real-valued output distributions `R : NonemptySeq V L → ℝ` realizable by a
target-matching `K`-path verification rule `φ` under `FullSupportOn p c`. -/
theorem exists_targetMatching_iff_sum_div_eq_one {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (q : List V → PMF V) (L K : ℕ) (R : NonemptySeq V L → ℝ) :
    (∃ φ : MultiPathRule V L K,
      TargetMatching p q c L K φ ∧ ∀ u, (outputDist q c L K φ u).toReal = R u) ↔
    (∀ u, 0 ≤ R u) ∧ (∑ u, R u = 1) ∧
      ∀ a : Fin (L + 1) → V,
        ∑ i : Fin (L + 1),
          R (fullPathPrefixNonempty a i) /
            (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1 := by
  constructor
  · rintro ⟨φ, htarg, hout⟩
    refine ⟨fun u ↦ hout u ▸ ENNReal.toReal_nonneg, ?_, fun a ↦ ?_⟩
    · simp_rw [← hout]; exact PMF.sum_toReal_eq_one _
    · have ht := (targetMatching_iff_sum_div_eq_one hp q L K φ).mp htarg a
      simp_rw [← hout]; exact ht
  · rintro ⟨hR0, hR1, hsum⟩
    let μ : PMF (NonemptySeq V L) := PMF.ofFintype (fun u ↦ ENNReal.ofReal (R u)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hR0 u), hR1, ENNReal.ofReal_one])
    let φ : MultiPathRule V L K := fun _ ↦ μ
    have hout : ∀ u, (outputDist q c L K φ u).toReal = R u := fun u ↦ by
      have hbind : outputDist q c L K φ = μ := by
        rw [outputDist_def]; exact PMF.bind_const (iidPaths q c L K) μ
      rw [hbind]; exact ENNReal.toReal_ofReal (hR0 u)
    refine ⟨φ, (targetMatching_iff_sum_div_eq_one hp q L K φ).mpr fun a ↦ ?_, hout⟩
    simp_rw [hout]; exact hsum a

/-- Characterization of `TargetMatching` under `FullSupportOn p c` as vanishing of the terminal
node budgets along every length-`(L + 1)` path. -/
theorem targetMatching_iff_forall_nodeBudget_last_eq_zero {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (q : List V → PMF V) (L K : ℕ) (φ : MultiPathRule V L K) :
    TargetMatching p q c L K φ ↔
      ∀ a : Fin (L + 1) → V,
        nodeBudget p q c L K φ (pathPrefix a (Fin.last (L + 1))) = 0 := by
  rw [targetMatching_iff_sum_div_eq_one hp]
  refine forall_congr' fun a ↦ ?_
  rw [nodeBudget_pathPrefix_last, sub_eq_zero, eq_comm]

/-- Decomposition of the sum over `properExtensions T` into a double sum over elements of a prefix
antichain `T` and their strict nonempty extensions. -/
theorem sum_properExtensions_eq_sum_antichain {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) (R : NonemptySeq V L → ℝ) :
    ∑ u ∈ properExtensions T, R u =
      ∑ v ∈ T, ∑ u : NonemptySeq V L with IsPrefix v (initNonempty u), R u := by
  let fiber : BoundedSeq V L → Finset (NonemptySeq V L) :=
    fun v ↦ Finset.univ.filter (fun u : NonemptySeq V L ↦ IsPrefix v (initNonempty u))
  have hunion : properExtensions T = T.biUnion fiber := by ext u; simp [fiber]
  have hdisj : (T : Set (BoundedSeq V L)).PairwiseDisjoint fiber := by
    intro v₁ hv₁ v₂ hv₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hlt₁ : castSuccBounded v₁ < succBounded u :=
      (castSuccBounded_lt_succBounded_iff_le_initNonempty v₁ u).mpr (Finset.mem_filter.mp hu₁).2
    have hlt₂ : castSuccBounded v₂ < succBounded u :=
      (castSuccBounded_lt_succBounded_iff_le_initNonempty v₂ u).mpr (Finset.mem_filter.mp hu₂).2
    exact hne (unique_prefix_of_mem_properExtensions hT hv₁ hv₂ hlt₁ hlt₂)
  rw [hunion, Finset.sum_biUnion hdisj]

private lemma prefixMatching_bipartite_iff_antichain
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : List V → PMF V) (c : List V) (L K : ℕ)
    (R : NonemptySeq V L → ℝ) (hR0 : ∀ u, 0 ≤ R u) :
    (∀ S : Finset (NonemptySeq V L),
      ∑ u ∈ S, R u ≤
        ∑ X : Fin K → (Fin L → V) with
          (∃ u ∈ S, ∃ k : Fin K, IsPrefix (initNonempty u) (pathPrefix (X k) (Fin.last L))),
          (iidPaths q c L K X).toReal) ↔
    ∀ T : Finset (BoundedSeq V L), IsPrefixAntichain T →
      ∑ u ∈ properExtensions T, R u ≤
        1 - (1 - ∑ v ∈ T, (arDist q c v.1.1 v.2).toReal) ^ K := by
  classical
  have hneighborhood : ∀ S : Finset (NonemptySeq V L),
      (∑ X : Fin K → (Fin L → V) with
        (∃ u ∈ S, ∃ k : Fin K, IsPrefix (initNonempty u) (pathPrefix (X k) (Fin.last L))),
        (iidPaths q c L K X).toReal) =
      1 - (1 - ∑ v ∈ minimalSet (parentSet S), (arDist q c v.1.1 v.2).toReal) ^ K := by
    intro S
    have h1 := sum_toReal_iidPaths_exists_antichain q c L K
      (isPrefixAntichain_minimalSet (parentSet S))
    refine (sum_filter_congr _ fun X ↦ ?_).trans h1
    constructor
    · rintro ⟨u, huS, k, huk⟩
      exact ⟨k, (exists_mem_minimalSet_isPrefix_iff (parentSet S)
        (pathPrefix (X k) (Fin.last L))).mpr
        ⟨initNonempty u, (mem_parentSet S (initNonempty u)).mpr ⟨u, huS, rfl⟩, huk⟩⟩
    · rintro ⟨k, hmin⟩
      obtain ⟨v, hv, hvk⟩ :=
        (exists_mem_minimalSet_isPrefix_iff (parentSet S)
          (pathPrefix (X k) (Fin.last L))).mp hmin
      obtain ⟨u, huS, rfl⟩ := (mem_parentSet S v).mp hv
      exact ⟨u, huS, k, hvk⟩
  simp_rw [hneighborhood]
  constructor
  · intro hS T hT; have hspec := hS (properExtensions T)
    rwa [minimalSet_parentSet_properExtensions hT] at hspec
  · intro hT S
    let T : Finset (BoundedSeq V L) := minimalSet (parentSet S)
    have hsub : S ⊆ properExtensions T := by
      intro u huS; rw [mem_properExtensions_iff_exists_le_initNonempty]
      exact (exists_mem_minimalSet_isPrefix_iff (parentSet S) (initNonempty u)).mpr
        ⟨initNonempty u, (mem_parentSet S (initNonempty u)).mpr ⟨u, huS, rfl⟩,
          ⟨le_rfl, fun _ ↦ rfl⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hR0 u).trans
      (hT T (isPrefixAntichain_minimalSet (parentSet S)))

/-- **Unsimplified multi-path LP characterization.** Under `FullSupportOn p c`, `1 ≤ K`, and
`[Nonempty V]`, a distribution `R : NonemptySeq V L → ℝ` is realized as the output distribution
of a valid `K`-path verification rule `φ` if and only if `R` is nonnegative, sums to `1`, satisfies
the target-matching path-sum identities, and satisfies the antichain submodular inequalities. -/
theorem unsimplified_multiPath_lp {V : Type*} [Fintype V] [Nonempty V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (q : List V → PMF V) (L K : ℕ) (hK : 1 ≤ K) (R : NonemptySeq V L → ℝ) :
    (∃ φ : MultiPathRule V L K,
      ValidMultiPath p q c L K φ ∧ ∀ u, (outputDist q c L K φ u).toReal = R u) ↔
    (∀ u, 0 ≤ R u) ∧ (∑ u, R u = 1) ∧
    (∀ a : Fin (L + 1) → V,
      ∑ i : Fin (L + 1),
        R (fullPathPrefixNonempty a i) /
          (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1) ∧
    (∀ T : Finset (BoundedSeq V L), IsPrefixAntichain T →
      ∑ u ∈ properExtensions T, R u ≤
        1 - (1 - ∑ v ∈ T, (arDist q c v.1.1 v.2).toReal) ^ K) := by
  classical
  have hsplit :
      (∃ φ : MultiPathRule V L K,
        ValidMultiPath p q c L K φ ∧ ∀ u, (outputDist q c L K φ u).toReal = R u) ↔
      (∃ φ : MultiPathRule V L K,
        PrefixMatching φ ∧ ∀ u, (outputDist q c L K φ u).toReal = R u) ∧
      (∀ a : Fin (L + 1) → V,
        ∑ i : Fin (L + 1),
          R (fullPathPrefixNonempty a i) /
            (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1) := by
    constructor
    · rintro ⟨φ, hval, hout⟩; rw [validMultiPath_iff] at hval
      refine ⟨⟨φ, hval.1, hout⟩, fun a ↦ ?_⟩
      have ht := (targetMatching_iff_sum_div_eq_one hp q L K φ).mp hval.2 a
      simp_rw [← hout]; exact ht
    · rintro ⟨⟨φ, hpref, hout⟩, htarg⟩
      refine ⟨φ, (validMultiPath_iff p q c L K φ).mpr ⟨hpref, ?_⟩, hout⟩
      rw [targetMatching_iff_sum_div_eq_one hp]; intro a; simp_rw [hout]; exact htarg a
  rw [hsplit, prefixMatching_iff_bipartite q c L K hK R]
  exact ⟨fun ⟨⟨h0, h1, hb⟩, ht⟩ ↦
      ⟨h0, h1, ht, (prefixMatching_bipartite_iff_antichain q c L K R h0).mp hb⟩,
    fun ⟨h0, h1, ht, ha⟩ ↦
      ⟨⟨h0, h1, (prefixMatching_bipartite_iff_antichain q c L K R h0).mpr ha⟩, ht⟩⟩

/-- Whenever `(outputDist q c L K φ u).toReal = R u` for all `u`, the block efficiency of `φ`
equals `∑ u, R u * ((u.1.1 : ℝ) + 1)`. -/
theorem blockEfficiency_eq_sum_of_toReal_outputDist_eq {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K)
    {R : NonemptySeq V L → ℝ} (hR : ∀ u, (outputDist q c L K φ u).toReal = R u) :
    blockEfficiency q c L K φ = ∑ u : NonemptySeq V L, R u * ((u.1.1 : ℝ) + 1) := by
  rw [blockEfficiency_apply]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hR u]

end AppendixALemmas

section InformationAgnosticLPs

/-- Feasibility predicate for the multi-path information-agnostic linear program in node-budget
variables `D : BoundedSeq V (L + 1) → ℝ`. -/
def MultiPathLPFeasible {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (D : BoundedSeq V (L + 1) → ℝ) : Prop :=
  D (emptyBoundedSeq V (L + 1)) = 1 ∧
    (∀ (a : Fin (L + 1) → V) (i : Fin (L + 1)),
      D (pathPrefix a i.succ) ≤ D (pathPrefix a i.castSucc)) ∧
    (∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) ∧
    (∀ T : Finset (BoundedSeq V L), IsPrefixAntichain T →
      (1 - ∑ v ∈ T, (arDist q c v.1.1 v.2).toReal) ^ K ≤
        1 - ∑ v ∈ T, D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal)

/-- Definitional unfolding of `MultiPathLPFeasible`. -/
theorem multiPathLPFeasible_def {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V)
    (L K : ℕ) (D : BoundedSeq V (L + 1) → ℝ) :
    MultiPathLPFeasible p q c L K D ↔ D (emptyBoundedSeq V (L + 1)) = 1 ∧
      (∀ (a : Fin (L + 1) → V) (i : Fin (L + 1)),
        D (pathPrefix a i.succ) ≤ D (pathPrefix a i.castSucc)) ∧
      (∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) ∧
      (∀ T : Finset (BoundedSeq V L), IsPrefixAntichain T →
        (1 - ∑ v ∈ T, (arDist q c v.1.1 v.2).toReal) ^ K ≤
          1 - ∑ v ∈ T, D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal) := Iff.rfl

/-- Characterization of `MultiPathLPFeasible`. -/
@[simp, grind =]
theorem multiPathLPFeasible_iff {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V)
    (L K : ℕ) (D : BoundedSeq V (L + 1) → ℝ) :
    MultiPathLPFeasible p q c L K D ↔ D (emptyBoundedSeq V (L + 1)) = 1 ∧
      (∀ (a : Fin (L + 1) → V) (i : Fin (L + 1)),
        D (pathPrefix a i.succ) ≤ D (pathPrefix a i.castSucc)) ∧
      (∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) ∧
      (∀ T : Finset (BoundedSeq V L), IsPrefixAntichain T →
        (1 - ∑ v ∈ T, (arDist q c v.1.1 v.2).toReal) ^ K ≤
          1 - ∑ v ∈ T, D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal) := Iff.rfl

/-- Feasibility predicate for the single-path information-agnostic linear program in node-budget
variables `D : BoundedSeq V (L + 1) → ℝ`. -/
def SinglePathLPFeasible {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ) : Prop :=
  D (emptyBoundedSeq V (L + 1)) = 1 ∧
    (∀ (a : Fin (L + 1) → V) (i : Fin (L + 1)),
      D (pathPrefix a i.succ) ≤ D (pathPrefix a i.castSucc)) ∧
    (∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) ∧
    (∀ v : BoundedSeq V L,
      D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal ≤ (arDist q c v.1.1 v.2).toReal)

/-- Definitional unfolding of `SinglePathLPFeasible`. -/
theorem singlePathLPFeasible_def {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V)
    (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ) :
    SinglePathLPFeasible p q c L D ↔ D (emptyBoundedSeq V (L + 1)) = 1 ∧
      (∀ (a : Fin (L + 1) → V) (i : Fin (L + 1)),
        D (pathPrefix a i.succ) ≤ D (pathPrefix a i.castSucc)) ∧
      (∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) ∧
      (∀ v : BoundedSeq V L,
        D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal ≤
          (arDist q c v.1.1 v.2).toReal) := Iff.rfl

/-- Characterization of `SinglePathLPFeasible`. -/
@[simp, grind =]
theorem singlePathLPFeasible_iff {V : Type*} [Fintype V] (p q : List V → PMF V) (c : List V)
    (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ) :
    SinglePathLPFeasible p q c L D ↔ D (emptyBoundedSeq V (L + 1)) = 1 ∧
      (∀ (a : Fin (L + 1) → V) (i : Fin (L + 1)),
        D (pathPrefix a i.succ) ≤ D (pathPrefix a i.castSucc)) ∧
      (∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) ∧
      (∀ v : BoundedSeq V L,
        D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal ≤
          (arDist q c v.1.1 v.2).toReal) := Iff.rfl

/-- Equivalence between `SinglePathLPFeasible` and `MultiPathLPFeasible` at `K = 1`. -/
theorem singlePathLPFeasible_iff_multiPathLPFeasible_one {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ) :
    SinglePathLPFeasible p q c L D ↔ MultiPathLPFeasible p q c L 1 D := by
  rw [singlePathLPFeasible_iff, multiPathLPFeasible_iff]
  simp only [pow_one, sub_le_sub_iff_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hv T _ ↦ Finset.sum_le_sum fun v _ ↦ hv v, fun hT v ↦ ?_⟩
  have hsing : IsPrefixAntichain ({v} : Finset (BoundedSeq V L)) := by
    rw [isPrefixAntichain_iff]; intro x hx y hy _
    simp only [Finset.mem_singleton] at hx hy; rw [hx, hy]
  simpa using hT {v} hsing

private lemma castSuccBounded_initNonempty_fullPathPrefixNonempty {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) :
    castSuccBounded (initNonempty (fullPathPrefixNonempty a i)) = pathPrefix a i.castSucc :=
  boundedSeq_eq_iff.mpr ⟨rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma succBounded_fullPathPrefixNonempty {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) :
    succBounded (fullPathPrefixNonempty a i) = pathPrefix a i.succ :=
  boundedSeq_eq_iff.mpr ⟨rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma le_initNonempty_fullPathPrefixNonempty_iff {V : Type*} {L : ℕ}
    (v : BoundedSeq V L) (a : Fin (L + 1) → V) (i : Fin (L + 1)) :
    v ≤ initNonempty (fullPathPrefixNonempty a i) ↔
      v.1.1 ≤ i.1 ∧ castSuccBounded v ≤ pathPrefix a (Fin.last (L + 1)) := by
  rw [← isPrefix_iff_le, isPrefix_def, le_pathPrefix_last_iff]
  simp only [initNonempty_fst, fullPathPrefixNonempty_fst, initNonempty_snd,
    Fin.val_castSucc, castSuccBounded_fst, castSuccBounded_snd]
  exact ⟨fun ⟨h, hj⟩ ↦ ⟨h, hj⟩, fun ⟨h, hj⟩ ↦ ⟨h, hj⟩⟩

private noncomputable def pathBudgetAt {V : Type*} {L : ℕ}
    (D : BoundedSeq V (L + 1) → ℝ) (a : Fin (L + 1) → V) (m : ℕ) : ℝ :=
  if hm : m ≤ L + 1 then D (pathPrefix a ⟨m, Nat.lt_succ_of_le hm⟩) else 0

private lemma pathBudgetAt_eq_of_le {V : Type*} {L : ℕ}
    (D : BoundedSeq V (L + 1) → ℝ) (a : Fin (L + 1) → V) {m : ℕ} (hm : m ≤ L + 1) :
    pathBudgetAt D a m = D (pathPrefix a ⟨m, Nat.lt_succ_of_le hm⟩) := dite_eq_left hm

private lemma sum_pathPrefix_sub {V : Type*} {L : ℕ}
    (D : BoundedSeq V (L + 1) → ℝ) (a : Fin (L + 1) → V) (k : ℕ) (hk : k ≤ L + 1) :
    (∑ i : Fin (L + 1) with k ≤ i.1,
      (D (pathPrefix a i.castSucc) - D (pathPrefix a i.succ))) =
    D (pathPrefix a ⟨k, Nat.lt_succ_of_le hk⟩) - D (pathPrefix a (Fin.last (L + 1))) := by
  have hterm : ∀ i : Fin (L + 1), D (pathPrefix a i.castSucc) - D (pathPrefix a i.succ) =
      pathBudgetAt D a i.1 - pathBudgetAt D a (i.1 + 1) := fun i ↦ by
    have h1 : D (pathPrefix a i.castSucc) = pathBudgetAt D a i.1 :=
      (pathBudgetAt_eq_of_le D a (Nat.le_of_lt i.2)).symm
    have h2 : D (pathPrefix a i.succ) = pathBudgetAt D a (i.1 + 1) :=
      (pathBudgetAt_eq_of_le D a i.2).symm
    rw [h1, h2]
  have hbij :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ k ≤ i.1),
        (D (pathPrefix a i.castSucc) - D (pathPrefix a i.succ))) =
      ∑ m ∈ Finset.range (L + 1 - k),
        (pathBudgetAt D a (k + m) - pathBudgetAt D a (k + m + 1)) :=
    Finset.sum_bij (fun i _ ↦ i.1 - k)
      (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega))
      (fun m hm ↦ ⟨⟨k + m, by have hlt := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right k m⟩,
        Nat.add_sub_cancel_left k m⟩)
      (fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; have hadd : k + (i.1 - k) = i.1 := by omega
        rw [hterm i, hadd])
  rw [hbij]
  have hsub := Finset.sum_range_sub' (fun m ↦ pathBudgetAt D a (k + m)) (L + 1 - k)
  have hcongr : (∑ x ∈ Finset.range (L + 1 - k),
      (pathBudgetAt D a (k + x) - pathBudgetAt D a (k + (x + 1)))) =
      ∑ m ∈ Finset.range (L + 1 - k),
        (pathBudgetAt D a (k + m) - pathBudgetAt D a (k + m + 1)) :=
    Finset.sum_congr rfl fun m _ ↦ by ring_nf
  rw [add_zero, Nat.add_sub_of_le hk, hcongr] at hsub
  rw [hsub, pathBudgetAt_eq_of_le D a hk, pathBudgetAt_eq_of_le D a le_rfl]; rfl

private lemma sum_sub_mul_toReal_arDist_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ)
    (hlast : ∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0)
    (v : BoundedSeq V L) :
    (∑ u : NonemptySeq V L with IsPrefix v (initNonempty u),
      (D (castSuccBounded (initNonempty u)) - D (succBounded u)) *
        (arDist p c (u.1.1 + 1) u.2).toReal) =
    D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal := by
  let f : NonemptySeq V L → (Fin (L + 1) → V) → ℝ := fun u a ↦
    (D (castSuccBounded (initNonempty u)) - D (succBounded u)) * (arDist p c (L + 1) a).toReal
  have har : ∀ u : NonemptySeq V L, (arDist p c (u.1.1 + 1) u.2).toReal =
      ∑ a : Fin (L + 1) → V with fullPathPrefixNonempty a u.1 = u,
        (arDist p c (L + 1) a).toReal := fun u ↦ by
    have hfilt :
        (Finset.univ.filter fun a : Fin (L + 1) → V ↦ fullPathPrefixNonempty a u.1 = u) =
        Finset.univ.filter fun a : Fin (L + 1) → V ↦ ∀ j : Fin (u.1.1 + 1),
          a ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt u.1.2)⟩ = u.2 j := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonemptySeq_eq_iff,
        fullPathPrefixNonempty_fst, exists_true_left]; rfl
    rw [hfilt, sum_toReal_arDist_prefix p c (Nat.succ_le_of_lt u.1.2) u.2]
  simp_rw [har, Finset.mul_sum, Finset.sum_filter]
  have hite : ∀ u : NonemptySeq V L,
      (if IsPrefix v (initNonempty u) then
        ∑ a : Fin (L + 1) → V, if fullPathPrefixNonempty a u.1 = u then f u a else 0 else 0) =
      ∑ a : Fin (L + 1) → V,
        if IsPrefix v (initNonempty u) then
          if fullPathPrefixNonempty a u.1 = u then f u a else 0 else 0 :=
    fun u ↦ by
      by_cases hv : IsPrefix v (initNonempty u)
      · simp only [hv, ↓reduceIte]
      · rw [ite_eq_right hv]
        exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hv).symm
  rw [Finset.sum_congr rfl fun u _ ↦ hite u, Finset.sum_comm]
  have ha_sum : ∀ a : Fin (L + 1) → V,
      (∑ u : NonemptySeq V L,
        if IsPrefix v (initNonempty u) then
          if fullPathPrefixNonempty a u.1 = u then f u a else 0 else 0) =
      if IsPrefix (castSuccBounded v) (pathPrefix a (Fin.last (L + 1))) then
        D (castSuccBounded v) * (arDist p c (L + 1) a).toReal else 0 := by
    intro a; rw [Fintype.sum_sigma]
    have hi_sum : ∀ i : Fin (L + 1),
        (∑ b : Fin (i.1 + 1) → V,
          if IsPrefix v (initNonempty ⟨i, b⟩) then
            if fullPathPrefixNonempty a i = (⟨i, b⟩ : NonemptySeq V L) then f ⟨i, b⟩ a else 0
          else 0) =
        if IsPrefix v (initNonempty (fullPathPrefixNonempty a i)) then
          (D (pathPrefix a i.castSucc) - D (pathPrefix a i.succ)) *
            (arDist p c (L + 1) a).toReal else 0 := by
      intro i
      let b₀ : Fin (i.1 + 1) → V := fun j ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩
      have hb₀ : fullPathPrefixNonempty a i = ⟨i, b₀⟩ := nonemptySeq_eq_iff.mpr ⟨rfl, fun _ ↦ rfl⟩
      have heq_iff : ∀ b : Fin (i.1 + 1) → V,
          (fullPathPrefixNonempty a i = (⟨i, b⟩ : NonemptySeq V L)) ↔ b = b₀ := by
        intro b; rw [hb₀, nonemptySeq_eq_iff]; simp only [exists_true_left]
        exact ⟨fun h ↦ funext fun j ↦ (h j).symm, fun h j ↦ (congrFun h j).symm⟩
      simp_rw [heq_iff]; rw [Finset.sum_eq_single b₀]
      · simp only [↓reduceIte, ← hb₀]
        split_ifs
        · dsimp only [f]; rw [castSuccBounded_initNonempty_fullPathPrefixNonempty,
            succBounded_fullPathPrefixNonempty]
        · rfl
      · intro b _ hb; rw [ite_eq_right hb, ite_self]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hi_sum]
    have hle_iff : ∀ i : Fin (L + 1),
        IsPrefix v (initNonempty (fullPathPrefixNonempty a i)) ↔
          v.1.1 ≤ i.1 ∧ castSuccBounded v ≤ pathPrefix a (Fin.last (L + 1)) :=
      fun i ↦ (isPrefix_iff_le _ _).trans (le_initNonempty_fullPathPrefixNonempty_iff v a i)
    by_cases hva : IsPrefix (castSuccBounded v) (pathPrefix a (Fin.last (L + 1)))
    · rw [ite_eq_left hva]
      have hva' : castSuccBounded v ≤ pathPrefix a (Fin.last (L + 1)) :=
        (isPrefix_iff_le _ _).mp hva
      have hite_i : ∀ i : Fin (L + 1),
          (if IsPrefix v (initNonempty (fullPathPrefixNonempty a i)) then
            (D (pathPrefix a i.castSucc) - D (pathPrefix a i.succ)) *
              (arDist p c (L + 1) a).toReal else 0) =
          if v.1.1 ≤ i.1 then
            (D (pathPrefix a i.castSucc) - D (pathPrefix a i.succ)) *
              (arDist p c (L + 1) a).toReal else 0 := fun i ↦ by
        by_cases hi : v.1.1 ≤ i.1
        · rw [ite_eq_left ((hle_iff i).mpr ⟨hi, hva'⟩), ite_eq_left hi]
        · rw [ite_eq_right fun h ↦ hi ((hle_iff i).mp h).1, ite_eq_right hi]
      simp_rw [hite_i]
      have hfilt :
          (∑ x : Fin (L + 1), if v.1.1 ≤ x.1 then
            (D (pathPrefix a x.castSucc) - D (pathPrefix a x.succ)) *
              (arDist p c (L + 1) a).toReal else 0) =
          (∑ x ∈ Finset.univ.filter (fun x : Fin (L + 1) ↦ v.1.1 ≤ x.1),
            (D (pathPrefix a x.castSucc) - D (pathPrefix a x.succ))) *
            (arDist p c (L + 1) a).toReal := by
        rw [Finset.sum_mul]; exact (Finset.sum_filter _ _).symm
      rw [hfilt, sum_pathPrefix_sub D a v.1.1 (Nat.le_of_lt v.1.2), hlast a, sub_zero]
      congr 2
      exact boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ ((le_pathPrefix_last_iff _ _).mp hva' j).symm⟩
    · rw [ite_eq_right hva]
      exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right fun h ↦ hva ((isPrefix_iff_le _ _).mpr ((hle_iff i).mp h).2)
  simp_rw [ha_sum]
  rw [← Finset.sum_filter, ← Finset.mul_sum,
    sum_toReal_arDist_isPrefix p c (L + 1) (castSuccBounded v)]
  rfl

private lemma sum_properExtensions_sub_mul_toReal_arDist_eq {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ)
    (hlast : ∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0)
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) :
    (∑ u ∈ properExtensions T,
      (D (castSuccBounded (initNonempty u)) - D (succBounded u)) *
        (arDist p c (u.1.1 + 1) u.2).toReal) =
    ∑ v ∈ T, D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal := by
  let _ := Classical.decEq V
  rw [sum_properExtensions_eq_sum_antichain hT]
  exact Finset.sum_congr rfl fun v _ ↦ sum_sub_mul_toReal_arDist_eq p c L D hlast v

private lemma sum_sub_mul_toReal_arDist_univ {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ)
    (hlast : ∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) :
    (∑ u : NonemptySeq V L,
      (D (castSuccBounded (initNonempty u)) - D (succBounded u)) *
        (arDist p c (u.1.1 + 1) u.2).toReal) =
    D (emptyBoundedSeq V (L + 1)) := by
  let _ := Classical.decEq V
  have h := sum_sub_mul_toReal_arDist_eq p c L D hlast (emptyBoundedSeq V L)
  have hfilt :
      (Finset.univ.filter fun u : NonemptySeq V L ↦
        IsPrefix (emptyBoundedSeq V L) (initNonempty u)) =
      Finset.univ := Finset.filter_true_of_mem fun u _ ↦ emptyBoundedSeq_le (initNonempty u)
  have hemp : castSuccBounded (emptyBoundedSeq V L) = emptyBoundedSeq V (L + 1) :=
    boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩
  have har0 : (arDist p c (emptyBoundedSeq V L).1.1 (emptyBoundedSeq V L).2).toReal = 1 := by
    have h0 : (emptyBoundedSeq V L).1.1 = 0 := rfl
    have h1 : arDist p c (emptyBoundedSeq V L).1.1 (emptyBoundedSeq V L).2 = 1 := by
      rw [arDist_apply]; exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 (Fin.cast h0 i)
    rw [h1, ENNReal.toReal_one]
  rw [hfilt, hemp, har0, mul_one] at h; exact h

private lemma card_filter_le_initNonempty {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (u : NonemptySeq V L) :
    (Finset.univ.filter fun v : BoundedSeq V L ↦ IsPrefix v (initNonempty u)).card =
      u.1.1 + 1 := by
  rw [← Fintype.card_fin (u.1.1 + 1)]
  refine (Finset.card_bij
    (fun (j : Fin (u.1.1 + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (u.1.1 + 1)))) ↦
      (⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ (Fin.is_le u.1))⟩,
        fun r ↦ (initNonempty u).2 ⟨r.1, lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp j.2)⟩⟩ :
        BoundedSeq V L))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.2, fun _ ↦ rfl⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (fun w : BoundedSeq V L ↦ w.1.1) h))
    (fun v hv ↦ by
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨⟨v.1.1, Nat.lt_succ_of_le (length_le_of_le hv')⟩, Finset.mem_univ _, ?_⟩
      exact boundedSeq_eq_iff.mpr ⟨rfl, fun r ↦ (hv'.2 r).symm⟩)).symm

private lemma sum_sub_mul_toReal_arDist_mul_len {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (D : BoundedSeq V (L + 1) → ℝ)
    (hlast : ∀ a : Fin (L + 1) → V, D (pathPrefix a (Fin.last (L + 1))) = 0) :
    (∑ u : NonemptySeq V L,
      ((D (castSuccBounded (initNonempty u)) - D (succBounded u)) *
        (arDist p c (u.1.1 + 1) u.2).toReal) * ((u.1.1 : ℝ) + 1)) =
    ∑ v : BoundedSeq V L, D (castSuccBounded v) * (arDist p c v.1.1 v.2).toReal := by
  let _ := Classical.decEq V
  let R : NonemptySeq V L → ℝ := fun u ↦
    (D (castSuccBounded (initNonempty u)) - D (succBounded u)) *
      (arDist p c (u.1.1 + 1) u.2).toReal
  have hlen : ∀ u : NonemptySeq V L, R u * ((u.1.1 : ℝ) + 1) =
      ∑ v : BoundedSeq V L with IsPrefix v (initNonempty u), R u := fun u ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_le_initNonempty u, Nat.cast_add, Nat.cast_one,
      mul_comm]
  simp_rw [R] at hlen ⊢; simp_rw [hlen, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_filter]; exact sum_sub_mul_toReal_arDist_eq p c L D hlast v

/-- **Multi-path information-agnostic LP (forward direction).** Under `FullSupportOn p c`, the
node budgets of any valid `K`-path verification rule `φ` are feasible in
`MultiPathLPFeasible p q c L K`. -/
theorem multiPathLPFeasible_of_validMultiPath {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (hp : FullSupportOn p c) (φ : MultiPathRule V L K)
    (hφ : ValidMultiPath p q c L K φ) :
    MultiPathLPFeasible p q c L K (nodeBudget p q c L K φ) := by
  classical
  rw [validMultiPath_iff] at hφ; rcases hφ with ⟨hpref, htarg⟩
  rw [prefixMatching_iff] at hpref
  have hlast : ∀ a : Fin (L + 1) → V,
      nodeBudget p q c L K φ (pathPrefix a (Fin.last (L + 1))) = 0 :=
    (targetMatching_iff_forall_nodeBudget_last_eq_zero hp q L K φ).mp htarg
  rw [multiPathLPFeasible_iff]
  refine ⟨nodeBudget_empty p q c L K φ, fun a i ↦ ?_, hlast, fun T hT ↦ ?_⟩
  · rw [← castSuccBounded_initNonempty_fullPathPrefixNonempty,
      ← succBounded_fullPathPrefixNonempty]
    have hsub := toReal_outputDist_eq_nodeBudget_sub hp q L K φ (fullPathPrefixNonempty a i)
    have hpos : 0 < (arDist p c ((fullPathPrefixNonempty a i).1.1 + 1)
        (fullPathPrefixNonempty a i).2).toReal := toReal_arDist_pos hp _ _
    have hnonneg : 0 ≤ (outputDist q c L K φ (fullPathPrefixNonempty a i)).toReal :=
      ENNReal.toReal_nonneg
    rw [hsub, mul_nonneg_iff_of_pos_right hpos] at hnonneg
    exact sub_nonneg.mp hnonneg
  · have htele := sum_properExtensions_sub_mul_toReal_arDist_eq
      p c L (nodeBudget p q c L K φ) hlast hT
    have hcongr :
        (∑ u ∈ properExtensions T,
          (nodeBudget p q c L K φ (castSuccBounded (initNonempty u)) -
            nodeBudget p q c L K φ (succBounded u)) *
            (arDist p c (u.1.1 + 1) u.2).toReal) =
        ∑ u ∈ properExtensions T, (outputDist q c L K φ u).toReal :=
      Finset.sum_congr rfl fun u _ ↦ (toReal_outputDist_eq_nodeBudget_sub hp q L K φ u).symm
    rw [hcongr] at htele
    have hle :
        ∑ u ∈ properExtensions T, (outputDist q c L K φ u).toReal ≤
          1 - (1 - ∑ v ∈ T, (arDist q c v.1.1 v.2).toReal) ^ K := by
      simp_rw [toReal_outputDist_apply]
      rw [Finset.sum_comm, ← sum_toReal_iidPaths_exists_antichain q c L K hT, Finset.sum_filter]
      refine Finset.sum_le_sum fun X _ ↦ ?_
      rw [← Finset.mul_sum]; split_ifs with hX
      · calc
          (iidPaths q c L K X).toReal * ∑ u ∈ properExtensions T, (φ X u).toReal
            ≤ (iidPaths q c L K X).toReal * ∑ u : NonemptySeq V L, (φ X u).toReal :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg
          _ = (iidPaths q c L K X).toReal := by rw [PMF.sum_toReal_eq_one, mul_one]
      · have hzero : ∑ u ∈ properExtensions T, (φ X u).toReal = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hφ0 : φ X u = 0 := by
            by_contra hne
            obtain ⟨k, hk⟩ := hpref X u ((PMF.mem_support_iff (φ X) u).mpr hne)
            obtain ⟨v, hvT, hvu⟩ := (mem_properExtensions_iff_exists_le_initNonempty T u).mp hu
            exact hX ⟨k, v, hvT, le_trans hvu hk⟩
          simp [hφ0]
        rw [hzero, mul_zero]
    linarith

/-- **Multi-path information-agnostic LP objective identity.** Under `FullSupportOn p c`, the
block efficiency of any valid `K`-path verification rule `φ` equals the target-weighted sum of its
node budgets over `BoundedSeq V L`. -/
theorem blockEfficiency_eq_sum_nodeBudget {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (hp : FullSupportOn p c) (φ : MultiPathRule V L K)
    (hφ : ValidMultiPath p q c L K φ) :
    blockEfficiency q c L K φ =
      ∑ u : BoundedSeq V L,
        nodeBudget p q c L K φ (castSuccBounded u) * (arDist p c u.1.1 u.2).toReal := by
  have hlast : ∀ a : Fin (L + 1) → V,
      nodeBudget p q c L K φ (pathPrefix a (Fin.last (L + 1))) = 0 :=
    (targetMatching_iff_forall_nodeBudget_last_eq_zero hp q L K φ).mp
      ((validMultiPath_iff p q c L K φ).mp hφ).2
  rw [blockEfficiency_apply]
  have hcongr :
      (∑ u : NonemptySeq V L, (outputDist q c L K φ u).toReal * ((u.1.1 : ℝ) + 1)) =
      ∑ u : NonemptySeq V L,
        ((nodeBudget p q c L K φ (castSuccBounded (initNonempty u)) -
          nodeBudget p q c L K φ (succBounded u)) *
          (arDist p c (u.1.1 + 1) u.2).toReal) * ((u.1.1 : ℝ) + 1) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [toReal_outputDist_eq_nodeBudget_sub hp q L K φ u]
  rw [hcongr]; exact sum_sub_mul_toReal_arDist_mul_len p c L (nodeBudget p q c L K φ) hlast

private noncomputable def boundedPrefixBudgetAt {V : Type*} {L : ℕ}
    (D : BoundedSeq V (L + 1) → ℝ) (w : BoundedSeq V (L + 1)) (k : ℕ) : ℝ :=
  if hk : k ≤ w.1.1 then
    D ⟨⟨k, Nat.lt_of_le_of_lt hk w.1.2⟩, fun j ↦ w.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩⟩ else 0

private lemma boundedPrefixBudgetAt_eq_of_le {V : Type*} {L : ℕ}
    (D : BoundedSeq V (L + 1) → ℝ) (w : BoundedSeq V (L + 1)) {k : ℕ} (hk : k ≤ w.1.1) :
    boundedPrefixBudgetAt D w k =
      D ⟨⟨k, Nat.lt_of_le_of_lt hk w.1.2⟩, fun j ↦ w.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩⟩ :=
  dite_eq_left hk

/-- **Multi-path information-agnostic LP (realizability).** Under `FullSupportOn p c`, `1 ≤ K`,
and `[Nonempty V]`, every feasible node-budget vector `D` in `MultiPathLPFeasible p q c L K` is
realized as `nodeBudget p q c L K φ` for some valid `K`-path verification rule `φ`. -/
theorem exists_validMultiPath_of_multiPathLPFeasible {V : Type*} [Fintype V] [Nonempty V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (hp : FullSupportOn p c) (hK : 1 ≤ K)
    {D : BoundedSeq V (L + 1) → ℝ} (hD : MultiPathLPFeasible p q c L K D) :
    ∃ φ : MultiPathRule V L K,
      ValidMultiPath p q c L K φ ∧ nodeBudget p q c L K φ = D := by
  classical
  rw [multiPathLPFeasible_iff] at hD; rcases hD with ⟨h0, hmono, hlast, hant⟩
  let Δ : NonemptySeq V L → ℝ := fun u ↦
    D (castSuccBounded (initNonempty u)) - D (succBounded u)
  let R : NonemptySeq V L → ℝ := fun u ↦ Δ u * (arDist p c (u.1.1 + 1) u.2).toReal
  have hdiv_eq : ∀ u : NonemptySeq V L,
      R u / (arDist p c (u.1.1 + 1) u.2).toReal = Δ u := fun u ↦ by
    dsimp only [R]
    exact mul_div_cancel_right₀ _ (toReal_arDist_pos hp _ _).ne'
  have hR_unsimp :
      (∀ u, 0 ≤ R u) ∧ (∑ u, R u = 1) ∧
      (∀ a : Fin (L + 1) → V,
        ∑ i : Fin (L + 1),
          R (fullPathPrefixNonempty a i) /
            (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1) ∧
      (∀ T : Finset (BoundedSeq V L), IsPrefixAntichain T →
        ∑ u ∈ properExtensions T, R u ≤
          1 - (1 - ∑ v ∈ T, (arDist q c v.1.1 v.2).toReal) ^ K) := by
    refine ⟨fun u ↦ ?_, ?_, fun a ↦ ?_, fun T hT ↦ ?_⟩
    · let a : Fin (L + 1) → V := extendNonempty u (fun _ ↦ Classical.arbitrary V)
      have ha : fullPathPrefixNonempty a u.1 = u := fullPathPrefixNonempty_extendNonempty u _
      have hcast : castSuccBounded (initNonempty u) = pathPrefix a u.1.castSucc := by
        rw [← ha]; exact castSuccBounded_initNonempty_fullPathPrefixNonempty a u.1
      have hsucc : succBounded u = pathPrefix a u.1.succ := by
        rw [← ha]; exact succBounded_fullPathPrefixNonempty a u.1
      dsimp only [R, Δ]; rw [hcast, hsucc]
      exact mul_nonneg (sub_nonneg.mpr (hmono a u.1)) ENNReal.toReal_nonneg
    · rw [sum_sub_mul_toReal_arDist_univ p c L D hlast, h0]
    · have hterm : ∀ i : Fin (L + 1),
          R (fullPathPrefixNonempty a i) /
            (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal =
          D (pathPrefix a i.castSucc) - D (pathPrefix a i.succ) := fun i ↦ by
        refine (hdiv_eq (fullPathPrefixNonempty a i)).trans ?_
        dsimp only [Δ]
        rw [castSuccBounded_initNonempty_fullPathPrefixNonempty, succBounded_fullPathPrefixNonempty]
      simp_rw [hterm]
      have hsub := sum_pathPrefix_sub D a 0 (Nat.zero_le (L + 1))
      have hfilt : (Finset.univ.filter fun i : Fin (L + 1) ↦ 0 ≤ i.1) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ Nat.zero_le i.1
      have hzero : (⟨0, Nat.zero_lt_succ (L + 1)⟩ : Fin (L + 2)) = 0 := rfl
      rw [hfilt, hzero, pathPrefix_zero, h0, hlast a, sub_zero] at hsub; exact hsub
    · rw [sum_properExtensions_sub_mul_toReal_arDist_eq p c L D hlast hT]; linarith [hant T hT]
  obtain ⟨φ, hval, hout⟩ := (unsimplified_multiPath_lp hp q L K hK R).mpr hR_unsimp
  refine ⟨φ, hval, ?_⟩; funext w; rw [nodeBudget_def]
  have hterm : ∀ m : Fin w.1.1,
      (outputDist q c L K φ (prefixNonemptyAt w m)).toReal /
        (arDist p c (m.1 + 1) (prefixNonemptyAt w m).2).toReal =
      boundedPrefixBudgetAt D w m.1 - boundedPrefixBudgetAt D w (m.1 + 1) := by
    intro m; rw [hout (prefixNonemptyAt w m)]
    refine (hdiv_eq (prefixNonemptyAt w m)).trans ?_
    dsimp only [Δ]
    have h1 : castSuccBounded (initNonempty (prefixNonemptyAt w m)) =
        ⟨⟨m.1, Nat.lt_of_le_of_lt (Nat.le_of_lt m.2) w.1.2⟩,
          fun j ↦ w.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt m.2)⟩⟩ :=
      boundedSeq_eq_iff.mpr ⟨rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have h2 : succBounded (prefixNonemptyAt w m) =
        ⟨⟨m.1 + 1, Nat.lt_of_le_of_lt m.2 w.1.2⟩,
          fun j ↦ w.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 m.2⟩⟩ :=
      boundedSeq_eq_iff.mpr ⟨rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [boundedPrefixBudgetAt_eq_of_le D w (Nat.le_of_lt m.2),
      boundedPrefixBudgetAt_eq_of_le D w m.2, h1, h2]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ boundedPrefixBudgetAt D w k - boundedPrefixBudgetAt D w (k + 1))]
  have hsub := Finset.sum_range_sub' (fun k ↦ boundedPrefixBudgetAt D w k) w.1.1
  have hw0 : boundedPrefixBudgetAt D w 0 = 1 := by
    rw [boundedPrefixBudgetAt_eq_of_le D w (Nat.zero_le _)]
    have hemp : (⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le w.1.1) w.1.2⟩,
        fun j ↦ w.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.zero_le w.1.1)⟩⟩ :
        BoundedSeq V (L + 1)) = emptyBoundedSeq V (L + 1) :=
      boundedSeq_eq_iff.mpr ⟨rfl, fun j ↦ Fin.elim0 j⟩
    rw [hemp, h0]
  have hww : boundedPrefixBudgetAt D w w.1.1 = D w := boundedPrefixBudgetAt_eq_of_le D w le_rfl
  rw [hsub, hw0, hww]; ring

/-- **Multi-path information-agnostic LP characterization.** Under `FullSupportOn p c`, `1 ≤ K`,
and `[Nonempty V]`, a node-budget vector `D : BoundedSeq V (L + 1) → ℝ` is feasible in
`MultiPathLPFeasible p q c L K` if and only if it is realized by some valid `K`-path verification
rule `φ`. -/
theorem multiPathLPFeasible_iff_exists_validMultiPath {V : Type*} [Fintype V] [Nonempty V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (hp : FullSupportOn p c) (hK : 1 ≤ K) (D : BoundedSeq V (L + 1) → ℝ) :
    MultiPathLPFeasible p q c L K D ↔
      ∃ φ : MultiPathRule V L K, ValidMultiPath p q c L K φ ∧ nodeBudget p q c L K φ = D :=
  ⟨exists_validMultiPath_of_multiPathLPFeasible p q c L K hp hK,
    fun ⟨φ, hφ, hnb⟩ ↦ hnb ▸ multiPathLPFeasible_of_validMultiPath p q c L K hp φ hφ⟩

/-- Among prefix-matching `K`-path verification rules `φ`, validity under `FullSupportOn p c` is
equivalent to feasibility of `nodeBudget p q c L K φ` in `MultiPathLPFeasible p q c L K`. -/
theorem validMultiPath_iff_multiPathLPFeasible_of_prefixMatching {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (hp : FullSupportOn p c) {φ : MultiPathRule V L K} (hpref : PrefixMatching φ) :
    ValidMultiPath p q c L K φ ↔ MultiPathLPFeasible p q c L K (nodeBudget p q c L K φ) :=
  ⟨multiPathLPFeasible_of_validMultiPath p q c L K hp φ, fun hfeas ↦
    (validMultiPath_iff p q c L K φ).mpr ⟨hpref,
      (targetMatching_iff_forall_nodeBudget_last_eq_zero hp q L K φ).mpr
        ((multiPathLPFeasible_iff p q c L K _).mp hfeas).2.2.1⟩⟩

/-- Global-algorithm realization of any feasible node-budget vector `D` in
`MultiPathLPFeasible p₀ q₀ c₀ L₀ K`. -/
theorem exists_isValidMultiPathAlg_of_multiPathLPFeasible {V : Type*} [Fintype V] [Nonempty V]
    (p₀ q₀ : List V → PMF V) (c₀ : List V) (L₀ K : ℕ)
    (hp₀ : FullSupportOn p₀ c₀) (hK : 1 ≤ K)
    {D : BoundedSeq V (L₀ + 1) → ℝ} (hD : MultiPathLPFeasible p₀ q₀ c₀ L₀ K D) :
    ∃ Φ : GlobalMultiPathAlg V K,
      IsValidMultiPathAlg K Φ ∧ nodeBudget p₀ q₀ c₀ L₀ K (Φ p₀ q₀ c₀ L₀) = D := by
  obtain ⟨φ₀, hφ₀, hnb⟩ := exists_validMultiPath_of_multiPathLPFeasible p₀ q₀ c₀ L₀ K hp₀ hK hD
  obtain ⟨Φ, hΦ, hΦ₀⟩ := exists_isValidMultiPathAlg_of_validMultiPath hK hφ₀
  exact ⟨Φ, hΦ, by rw [hΦ₀, hnb]⟩

/-- **Single-path information-agnostic LP (forward direction).** Under `FullSupportOn p c`, the
node budgets of any valid single-path verification rule `ψ` are feasible in
`SinglePathLPFeasible p q c L`, deduced directly from the `K = 1` multi-path LP. -/
theorem singlePathLPFeasible_of_validSinglePath {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (hp : FullSupportOn p c) (ψ : SinglePathRule V L) (hψ : ValidSinglePath p q c L ψ) :
    SinglePathLPFeasible p q c L (nodeBudget p q c L 1 (singlePathEquivMultiPathOne V L ψ)) := by
  rw [singlePathLPFeasible_iff_multiPathLPFeasible_one]
  exact multiPathLPFeasible_of_validMultiPath p q c L 1 hp
    (singlePathEquivMultiPathOne V L ψ) ((validSinglePath_def p q c L ψ).mp hψ)

/-- **Single-path information-agnostic LP (realizability).** Under `FullSupportOn p c` and
`[Nonempty V]`, every feasible node-budget vector `D` in `SinglePathLPFeasible p q c L` is
realized by some valid single-path verification rule `ψ`, deduced from `K = 1`. -/
theorem exists_validSinglePath_of_singlePathLPFeasible {V : Type*} [Fintype V] [Nonempty V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (hp : FullSupportOn p c) {D : BoundedSeq V (L + 1) → ℝ} (hD : SinglePathLPFeasible p q c L D) :
    ∃ ψ : SinglePathRule V L,
      ValidSinglePath p q c L ψ ∧ nodeBudget p q c L 1 (singlePathEquivMultiPathOne V L ψ) = D := by
  rw [singlePathLPFeasible_iff_multiPathLPFeasible_one] at hD
  obtain ⟨φ, hφ, hnb⟩ := exists_validMultiPath_of_multiPathLPFeasible p q c L 1 hp le_rfl hD
  refine ⟨(singlePathEquivMultiPathOne V L).symm φ, ?_, ?_⟩
  · rw [validSinglePath_def, Equiv.apply_symm_apply]; exact hφ
  · rw [Equiv.apply_symm_apply]; exact hnb

/-- **Single-path information-agnostic LP characterization.** Under `FullSupportOn p c` and
`[Nonempty V]`, a node-budget vector `D : BoundedSeq V (L + 1) → ℝ` is feasible in
`SinglePathLPFeasible p q c L` if and only if it is realized by some valid single-path verification
rule `ψ`. -/
theorem singlePathLPFeasible_iff_exists_validSinglePath {V : Type*} [Fintype V] [Nonempty V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (hp : FullSupportOn p c) (D : BoundedSeq V (L + 1) → ℝ) :
    SinglePathLPFeasible p q c L D ↔
      ∃ ψ : SinglePathRule V L,
        ValidSinglePath p q c L ψ ∧
          nodeBudget p q c L 1 (singlePathEquivMultiPathOne V L ψ) = D :=
  ⟨exists_validSinglePath_of_singlePathLPFeasible p q c L hp,
    fun ⟨ψ, hψ, hnb⟩ ↦ hnb ▸ singlePathLPFeasible_of_validSinglePath p q c L hp ψ hψ⟩

/-- Among prefix-matching single-path verification rules `ψ`, validity under `FullSupportOn p c` is
equivalent to feasibility of the embedded node budgets in `SinglePathLPFeasible p q c L`. -/
theorem validSinglePath_iff_singlePathLPFeasible_of_singlePrefixMatching {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (hp : FullSupportOn p c) {ψ : SinglePathRule V L} (hpref : SinglePrefixMatching ψ) :
    ValidSinglePath p q c L ψ ↔
      SinglePathLPFeasible p q c L (nodeBudget p q c L 1 (singlePathEquivMultiPathOne V L ψ)) := by
  rw [validSinglePath_def, singlePathLPFeasible_iff_multiPathLPFeasible_one]
  exact validMultiPath_iff_multiPathLPFeasible_of_prefixMatching p q c L 1 hp
    ((prefixMatching_singlePathEquivMultiPathOne_iff ψ).mpr hpref)

/-- **Single-path information-agnostic LP objective identity.** Deduced from `K = 1`. -/
theorem blockEfficiency_singlePath_eq_sum_nodeBudget {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (hp : FullSupportOn p c) (ψ : SinglePathRule V L) (hψ : ValidSinglePath p q c L ψ) :
    blockEfficiency q c L 1 (singlePathEquivMultiPathOne V L ψ) =
      ∑ u : BoundedSeq V L,
        nodeBudget p q c L 1 (singlePathEquivMultiPathOne V L ψ) (castSuccBounded u) *
          (arDist p c u.1.1 u.2).toReal :=
  blockEfficiency_eq_sum_nodeBudget p q c L 1 hp
    (singlePathEquivMultiPathOne V L ψ) ((validSinglePath_def p q c L ψ).mp hψ)

private def boolPairSeq (b₀ b₁ : Bool) : NonemptySeq Bool 1 :=
  ⟨⟨1, by omega⟩, Fin.snoc (fun _ : Fin 1 ↦ b₀) b₁⟩

private lemma boolPairSeq_inj {b₀ b₁ c₀ c₁ : Bool} :
    boolPairSeq b₀ b₁ = boolPairSeq c₀ c₁ ↔ b₀ = c₀ ∧ b₁ = c₁ := by
  constructor
  · intro h
    have h1 := congrArg lastNonempty h
    have h0 := congrArg (fun u : NonemptySeq Bool 1 ↦ u.2 ⟨0, Nat.zero_lt_succ u.1.1⟩) h
    simp only [boolPairSeq, lastNonempty_def, Fin.snoc_last] at h0 h1
    have h0' : b₀ = c₀ := by simpa using h0
    exact ⟨h0', h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Explicit counterexample showing that LP feasibility of `nodeBudget` for a fixed single-path
rule `ψ` does not imply `ValidSinglePath`, even when `V = Bool`, `L = 1`, and `p = q` are uniform
with full support. -/
theorem exists_not_validSinglePath_of_singlePathLPFeasible :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (p q : List V → PMF V) (c : List V) (L : ℕ) (ψ : SinglePathRule V L),
      FullSupportOn p c ∧ FullSupportOn q c ∧
        SinglePathLPFeasible p q c L
          (nodeBudget p q c L 1 (singlePathEquivMultiPathOne V L ψ)) ∧
        ¬ ValidSinglePath p q c L ψ := by
  let unif : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)
  let p : List Bool → PMF Bool := fun _ ↦ unif
  let q : List Bool → PMF Bool := fun _ ↦ unif
  let ψ : SinglePathRule Bool 1 := fun x ↦ unif.map (boolPairSeq (!(x 0)))
  refine ⟨Bool, inferInstance, inferInstance, p, q, [], 1, ψ,
    fun _ _ ↦ by simp [p, unif], fun _ _ ↦ by simp [q, unif], ?_, ?_⟩
  · let φ : MultiPathRule Bool 1 1 := singlePathEquivMultiPathOne Bool 1 ψ
    have hout_eq : ∀ u : NonemptySeq Bool 1,
        (outputDist q [] 1 1 φ u).toReal = if u.1.1 = 1 then (1 : ℝ) / 4 else 0 := by
      intro u
      have hbind : outputDist q [] 1 1 φ = unif.bind (fun b₀ ↦ unif.map (boolPairSeq b₀)) := by
        dsimp only [φ]; rw [outputDist_singlePathEquivMultiPathOne]; ext v
        rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
        let e : Bool ≃ (Fin 1 → Bool) :=
          ⟨fun b _ ↦ !b, fun x ↦ !(x 0), fun b ↦ Bool.not_not b,
            fun x ↦ by ext i; fin_cases i; exact Bool.not_not _⟩
        refine (Fintype.sum_equiv e (fun b ↦ unif b * (unif.map (boolPairSeq b)) v)
          (fun x ↦ arDist q [] 1 x * ψ x v) fun b ↦ ?_).symm
        have har : arDist q [] 1 (e b) = (1 / 2 : ℝ≥0∞) := by
          rw [arDist_apply, Fin.prod_univ_one]; rfl
        have hmap : unif.map (boolPairSeq b) = ψ (e b) := by
          dsimp only [ψ]; have hb : (!e b 0 : Bool) = b := Bool.not_not b; rw [hb]
        rw [har, hmap]; rfl
      rw [hbind, PMF.bind_apply, tsum_fintype]
      simp_rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      rcases u with ⟨⟨len, hlen⟩, seq⟩
      have hcases : len = 0 ∨ len = 1 := by omega
      rcases hcases with rfl | rfl
      · have hne : ∀ b₀ b₁ : Bool,
            (⟨⟨0, hlen⟩, seq⟩ : NonemptySeq Bool 1) ≠ boolPairSeq b₀ b₁ :=
          fun b₀ b₁ h ↦ Nat.zero_ne_one (congrArg Fin.val (congrArg Sigma.fst h))
        rw [ite_eq_right (hne true true), ite_eq_right (hne true false),
          ite_eq_right (hne false true), ite_eq_right (hne false false)]; simp
      · simp only [↓reduceIte]
        have hseq : (⟨⟨1, hlen⟩, seq⟩ : NonemptySeq Bool 1) = boolPairSeq (seq 0) (seq 1) :=
          nonemptySeq_eq_iff.mpr ⟨rfl, fun j ↦ by fin_cases j <;> rfl⟩
        rw [hseq]; simp_rw [boolPairSeq_inj]
        cases h0 : seq 0 <;> cases h1 : seq 1 <;> simp [unif] <;> norm_num
    have har_eval : ∀ k : ℕ, ∀ a : Fin k → Bool,
        (arDist p [] k a).toReal = (1 / 2 : ℝ) ^ k := by
      intro k a; rw [toReal_arDist_apply]
      have hfac : ∀ i : Fin k, (p ([] ++ prefixList a i) (a i)).toReal = (1 / 2 : ℝ) :=
        fun i ↦ by simp [p, unif]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnb_eval : ∀ w : BoundedSeq Bool 2,
        nodeBudget p q [] 1 1 φ w = if w.1.1 = 2 then 0 else 1 := by
      intro w; rw [nodeBudget_def]
      rcases w with ⟨⟨len, hlen⟩, seq⟩
      have hcases : len = 0 ∨ len = 1 ∨ len = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp
      · simp only [OfNat.one_ne_ofNat, ↓reduceIte]
        have h0 : (prefixNonemptyAt ⟨⟨1, hlen⟩, seq⟩ 0).1.1 = 0 := rfl
        rw [Fin.sum_univ_one, hout_eq, h0]; norm_num
      · simp only [↓reduceIte]
        have h0 : (prefixNonemptyAt ⟨⟨2, hlen⟩, seq⟩ 0).1.1 = 0 := rfl
        have h1 : (prefixNonemptyAt ⟨⟨2, hlen⟩, seq⟩ 1).1.1 = 1 := rfl
        have har2 : (arDist p [] ((1 : Fin 2).1 + 1)
            (prefixNonemptyAt ⟨⟨2, hlen⟩, seq⟩ 1).2).toReal = (1 / 2 : ℝ) ^ 2 := har_eval 2 _
        rw [Fin.sum_univ_two, hout_eq, h0, hout_eq, h1, har2]; norm_num
    rw [singlePathLPFeasible_iff]
    refine ⟨by rw [hnb_eval]; simp, fun a i ↦ ?_, fun a ↦ by rw [hnb_eval]; simp, fun v ↦ ?_⟩
    · rw [hnb_eval, hnb_eval]; fin_cases i <;> simp
    · rw [hnb_eval, ite_eq_right (by have := v.1.2; change v.1.1 ≠ 2; omega), one_mul]
  · intro hval; rw [validSinglePath_iff, singlePrefixMatching_iff] at hval
    let x : Fin 1 → Bool := fun _ ↦ true
    let u : NonemptySeq Bool 1 := boolPairSeq false true
    have hu : u ∈ (ψ x).support := by
      rw [PMF.mem_support_map_iff]; exact ⟨true, by simp [unif], rfl⟩
    have h0 := (hval.1 x u hu).2 ⟨0, by decide⟩
    simp [u, boolPairSeq] at h0

/-- Explicit counterexample showing that LP feasibility of `nodeBudget` for a fixed `K`-path
rule `φ` does not imply `ValidMultiPath`. -/
theorem exists_not_validMultiPath_of_multiPathLPFeasible :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (p q : List V → PMF V) (c : List V) (L K : ℕ) (φ : MultiPathRule V L K),
      FullSupportOn p c ∧ FullSupportOn q c ∧ 1 ≤ K ∧
        MultiPathLPFeasible p q c L K (nodeBudget p q c L K φ) ∧
        ¬ ValidMultiPath p q c L K φ := by
  obtain ⟨V, instF, instN, p, q, c, L, ψ, hp, hq, hfeas, hnval⟩ :=
    exists_not_validSinglePath_of_singlePathLPFeasible
  refine ⟨V, instF, instN, p, q, c, L, 1, singlePathEquivMultiPathOne V L ψ, hp, hq, le_rfl,
    (singlePathLPFeasible_iff_multiPathLPFeasible_one p q c L _).mp hfeas, ?_⟩
  rwa [← validSinglePath_def]

/-- Explicit counterexample showing that nonnegativity, unit total mass, and the target-matching
pathwise probability-ratio sums characterize `TargetMatching` realizability rather than
`PrefixMatching` realizability, even on `Bool` with full-support `p` and `q`, `L = 1`, `K = 1`. -/
theorem exists_not_prefixMatching_of_targetMatching_sum_eq_one :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (p q : List V → PMF V) (c : List V) (L K : ℕ) (R : NonemptySeq V L → ℝ),
      FullSupportOn p c ∧ FullSupportOn q c ∧ 1 ≤ K ∧
        (∀ u, 0 ≤ R u) ∧ (∑ u, R u = 1) ∧
        (∀ a : Fin (L + 1) → V,
          ∑ i : Fin (L + 1),
            R (fullPathPrefixNonempty a i) /
              (arDist p c (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1) ∧
        (∃ φ : MultiPathRule V L K,
          TargetMatching p q c L K φ ∧ ∀ u, (outputDist q c L K φ u).toReal = R u) ∧
        ¬ ∃ φ : MultiPathRule V L K,
          PrefixMatching φ ∧ ∀ u, (outputDist q c L K φ u).toReal = R u := by
  let pDist : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then (3 / 4 : ℝ) else 1 / 4))
    (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let qDist : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then (1 / 4 : ℝ) else 3 / 4))
    (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let p : List Bool → PMF Bool := fun _ ↦ pDist
  let q : List Bool → PMF Bool := fun _ ↦ qDist
  have hp : FullSupportOn p [] := fun _ b ↦ by
    change 0 < ENNReal.ofReal (if b then (3 / 4 : ℝ) else 1 / 4)
    exact ENNReal.ofReal_pos.mpr (by cases b <;> norm_num)
  have hq : FullSupportOn q [] := fun _ b ↦ by
    change 0 < ENNReal.ofReal (if b then (1 / 4 : ℝ) else 3 / 4)
    exact ENNReal.ofReal_pos.mpr (by cases b <;> norm_num)
  let R : NonemptySeq Bool 1 → ℝ := fun u ↦
    if u.1.1 = 1 then (arDist p [] (u.1.1 + 1) u.2).toReal else 0
  have hR0 : ∀ u, 0 ≤ R u := fun u ↦ by
    dsimp only [R]; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hR1 : ∑ u : NonemptySeq Bool 1, R u = 1 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ y : Fin ((0 : Fin 2).1 + 1) → Bool, R ⟨0, y⟩) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    have h1 : (∑ y : Fin ((1 : Fin 2).1 + 1) → Bool, R ⟨1, y⟩) = 1 :=
      PMF.sum_toReal_eq_one (arDist p [] 2)
    rw [h0, h1, zero_add]
  have hsum : ∀ a : Fin 2 → Bool,
      ∑ i : Fin 2,
        R (fullPathPrefixNonempty a i) /
          (arDist p [] (i.1 + 1) (fullPathPrefixNonempty a i).2).toReal = 1 := fun a ↦ by
    rw [Fin.sum_univ_two]
    have h0 : R (fullPathPrefixNonempty a 0) = 0 := rfl
    have h1 : R (fullPathPrefixNonempty a 1) =
        (arDist p [] 2 (fullPathPrefixNonempty a 1).2).toReal := rfl
    have hpos : (arDist p [] 2 (fullPathPrefixNonempty a 1).2).toReal ≠ 0 :=
      (toReal_arDist_pos hp 2 _).ne'
    rw [h0, zero_div, zero_add]
    exact (congrArg (· / (arDist p [] 2 (fullPathPrefixNonempty a 1).2).toReal) h1).trans
      (div_self hpos)
  refine ⟨Bool, inferInstance, inferInstance, p, q, [], 1, 1, R, hp, hq, le_rfl,
    hR0, hR1, hsum,
    (exists_targetMatching_iff_sum_div_eq_one hp q 1 1 R).mpr ⟨hR0, hR1, hsum⟩, ?_⟩
  intro hpref_ex
  have hb := ((prefixMatching_iff_bipartite q [] 1 1 le_rfl R).mp hpref_ex).2.2
  have hant := (prefixMatching_bipartite_iff_antichain q [] 1 1 R hR0).mp hb
  let v₀ : BoundedSeq Bool 1 := ⟨1, fun _ ↦ true⟩
  have hv₀_ant : IsPrefixAntichain ({v₀} : Finset (BoundedSeq Bool 1)) := by
    rw [isPrefixAntichain_iff]; intro x hx y hy _
    simp only [Finset.mem_singleton] at hx hy; rw [hx, hy]
  have hle := hant {v₀} hv₀_ant
  let u₁ : NonemptySeq Bool 1 := ⟨1, fun _ ↦ true⟩
  have hu₁_mem : u₁ ∈ properExtensions {v₀} := by
    rw [mem_properExtensions_iff_exists_le_initNonempty]
    exact ⟨v₀, Finset.mem_singleton_self v₀, le_rfl, fun _ ↦ rfl⟩
  have hlow : R u₁ ≤ ∑ u ∈ properExtensions {v₀}, R u :=
    Finset.single_le_sum (fun u _ ↦ hR0 u) hu₁_mem
  have hp_true : ∀ c : List Bool, (p c true).toReal = (3 : ℝ) / 4 := fun _ ↦ by
    change (ENNReal.ofReal (3 / 4 : ℝ)).toReal = 3 / 4
    exact ENNReal.toReal_ofReal (by norm_num)
  have hq_true : ∀ c : List Bool, (q c true).toReal = (1 : ℝ) / 4 := fun _ ↦ by
    change (ENNReal.ofReal (1 / 4 : ℝ)).toReal = 1 / 4
    exact ENNReal.toReal_ofReal (by norm_num)
  have hRu₁ : R u₁ = (9 : ℝ) / 16 := by
    dsimp only [R, u₁]
    have hcond : ((1 : Fin 2).1 = 1) := rfl
    rw [ite_eq_left hcond, toReal_arDist_apply]
    simp_rw [hp_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hqv₀ : (arDist q [] v₀.1.1 v₀.2).toReal = (1 : ℝ) / 4 := by
    dsimp only [v₀]
    rw [toReal_arDist_apply]
    simp_rw [hq_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [Finset.sum_singleton, hqv₀, pow_one] at hle
  linarith

end InformationAgnosticLPs

end Papers.arxiv_2602_16961

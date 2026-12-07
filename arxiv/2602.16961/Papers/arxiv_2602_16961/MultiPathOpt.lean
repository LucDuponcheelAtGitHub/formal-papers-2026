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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_16961.BlockVerification
public import Papers.arxiv_2602_16961.BlockVerificationOpt
public import Papers.arxiv_2602_16961.PathDecomposition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Path Block Verification Optimization and Lower Bounds

This module formalizes the canonical path-selection + single-path block verification template
`bvMultiPathRule`, the nonlinear optimization objective over realizable skewed draft
distributions, unconditional optimality of `bvMultiPathRule` over arbitrary valid `K`-path
verification rules, compact-polytope existence of globally optimal skewed draft distributions and
path selection rules, and the likelihood-ratio-minimum lower bound (`(L + 1) * ε`) under
standard Lean axioms.

## Main declarations

* `bvMultiPathRule`, `validMultiPath_bvMultiPathRule`, `blockEfficiency_bvMultiPathRule`:
  composing a path selection rule `Γ` with single-path block verification against the induced
  context-shifted skewed draft model, together with unconditional validity and block efficiency.
* `multiPathOptObjective`, `blockEfficiency_bvMultiPathRule_eq_multiPathOptObjective`:
  the split-point minimum objective `∑ u, min_{0 ≤ k ≤ |u|} (r(u_{1:k}) * p(u_{k+1:|u|} | u_{1:k}))`
  and its exact identification with `blockEfficiency` of `bvMultiPathRule`.
* `blockEfficiency_le_bvMultiPathRule_exists`,
  `blockEfficiency_le_multiPathOptObjective_exists`:
  unconditional upper bound showing that any valid `K`-path verification rule is dominated in
  block efficiency by `bvMultiPathRule` for some path selection rule `Γ` and realizable `r`.
* `exists_optimal_realizableSkewedDraft`, `exists_optimal_validMultiPath`:
  compactness-based existence of global maximizers over realizable skewed draft distributions and
  over all valid `K`-path verification rules (via `bvMultiPathRule`).
* `blockEfficiency_bvMultiPathRule_ge_mul_ratio`,
  `multiPathOptObjective_ge_mul_min_ratio`, `multiPathOptObjective_arDist_self`:
  exact ratio-minimum lower bound `(L + 1) * ε` (with support-free cross-multiplied form) and
  attainment of the maximum `L + 1` efficiency when `arDist p c L` is realizable.

## Source correspondence

Formalizes the optimal valid multi-path verification characterization,
its appendix proof, and the ratio lower bound of Thomas, Hidary, and Pal, "Greedy
Multi-Path Block Verification for Faster Decoding in Speculative Sampling" (`arXiv:2602.16961v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section MultiPathOptimization

/-- The canonical multi-path block verification rule induced by path selection rule `Γ`:
first select one of the `K` i.i.d. draft blocks using `Γ`, then run single-path block verification
with target model `p` and the context-shifted skewed draft model induced by `skewedDraft q c L K Γ`.
-/
noncomputable def bvMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (Γ : PathSelectionRule V L K) : MultiPathRule V L K :=
  composedMultiPathRule Γ
    (blockVerificationRule p (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L)

/-- Definitional formula for `bvMultiPathRule`. -/
theorem bvMultiPathRule_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (Γ : PathSelectionRule V L K) :
    bvMultiPathRule p q c L K Γ =
      composedMultiPathRule Γ
        (blockVerificationRule p
          (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L) := by
  rfl

/-- Pointwise evaluation of `bvMultiPathRule`. -/
@[simp, grind =]
theorem bvMultiPathRule_apply {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (Γ : PathSelectionRule V L K) (X : Fin K → (Fin L → V)) :
    bvMultiPathRule p q c L K Γ X =
      (Γ X).bind (fun k ↦
        blockVerificationRule p
          (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c L (X k)) :=
  composedMultiPathRule_apply _ _ X

/-- For every path selection rule `Γ`, `bvMultiPathRule p q c L K Γ` is unconditionally a valid
`K`-path verification rule. -/
theorem validMultiPath_bvMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (Γ : PathSelectionRule V L K) :
    ValidMultiPath p q c L K (bvMultiPathRule p q c L K Γ) :=
  validMultiPath_composedMultiPathRule p q c L K Γ
    (validSinglePath_blockVerificationRule p _ c L)

/-- Block efficiency of `bvMultiPathRule p q c L K Γ` expressed in terms of `skewedBoundedMass`
and single-path `bvWeight` against the skewed draft conditional model. -/
theorem blockEfficiency_bvMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (Γ : PathSelectionRule V L K) :
    blockEfficiency q c L K (bvMultiPathRule p q c L K Γ) =
      ∑ u : BoundedSeq V L,
        skewedBoundedMass (skewedDraft q c L K Γ) u *
          bvWeight p (skewedConditionalModelAt q c L (skewedDraft q c L K Γ)) c u := by
  rw [bvMultiPathRule_def, blockEfficiency_composedMultiPathRule,
    blockEfficiency_blockVerificationRule]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [toReal_arDist_skewedConditionalModelAt_bounded]

/-- The multi-path block-verification optimization objective as a function of the target model `p`,
context `c`, horizon `L`, and a length-`L` draft path distribution `r : PMF (Fin L → V)`:
`∑ u : BoundedSeq V L, inf'_{0 ≤ k ≤ |u|} r(u_{1:k}) * p(u_{k+1:|u|} | c, u_{1:k})`. -/
noncomputable def multiPathOptObjective {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) : ℝ :=
  ∑ u : BoundedSeq V L,
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (u.1.1 + 1) ↦
      skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1))
        (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
      (arDist p
        (c ++ List.ofFn (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
        (u.1.1 - k.1) (fun j : Fin (u.1.1 - k.1) ↦ u.2 ⟨k.1 + j.1, by omega⟩)).toReal)

/-- Definitional formula for `multiPathOptObjective`. -/
theorem multiPathOptObjective_def {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) :
    multiPathOptObjective p c L r =
      ∑ u : BoundedSeq V L,
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (u.1.1 + 1) ↦
          skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1))
            (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
          (arDist p
            (c ++ List.ofFn (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            (u.1.1 - k.1)
            (fun j : Fin (u.1.1 - k.1) ↦ u.2 ⟨k.1 + j.1, by omega⟩)).toReal) := by
  rfl

/-- Closed-form identification of the block efficiency of `bvMultiPathRule p q c L K Γ` with
`multiPathOptObjective p c L (skewedDraft q c L K Γ)`. -/
theorem blockEfficiency_bvMultiPathRule_eq_multiPathOptObjective {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    (Γ : PathSelectionRule V L K) :
    blockEfficiency q c L K (bvMultiPathRule p q c L K Γ) =
      multiPathOptObjective p c L (skewedDraft q c L K Γ) := by
  rw [bvMultiPathRule_def, blockEfficiency_composedMultiPathRule,
    blockEfficiency_blockVerificationRule, multiPathOptObjective_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [arDist_mul_bvWeight_eq_inf']
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun k ↦ ?_)
  rw [toReal_arDist_skewedConditionalModelAt_prefix]

/-- For any single-path `Γ`-composed block verification against `r`, `multiPathOptObjective p c L r`
equals the single-path block efficiency of `blockVerificationRule` on
`skewedConditionalModelAt q c L r`. -/
theorem blockEfficiency_singlePath_bv_skewedModel {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) :
    blockEfficiency (skewedConditionalModelAt q c L r) c L 1
        (singlePathEquivMultiPathOne V L
          (blockVerificationRule p (skewedConditionalModelAt q c L r) c L)) =
      multiPathOptObjective p c L r := by
  rw [blockEfficiency_blockVerificationRule, multiPathOptObjective_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [arDist_mul_bvWeight_eq_inf']
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun k ↦ ?_)
  rw [toReal_arDist_skewedConditionalModelAt_prefix]

/-- Every valid `K`-path verification rule `φ` has block efficiency bounded above by
`bvMultiPathRule p q c L K Γ` for some path selection rule `Γ`. -/
theorem blockEfficiency_le_bvMultiPathRule_exists {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    {φ : MultiPathRule V L K} (hφ : ValidMultiPath p q c L K φ) :
    ∃ Γ : PathSelectionRule V L K,
      ValidMultiPath p q c L K (bvMultiPathRule p q c L K Γ) ∧
        blockEfficiency q c L K φ ≤ blockEfficiency q c L K (bvMultiPathRule p q c L K Γ) := by
  obtain ⟨Γ, ψ, hψ, _, _, hbe, _⟩ :=
    exists_pathSelection_validSinglePath_of_validMultiPath p q c L K hφ
  refine ⟨Γ, validMultiPath_bvMultiPathRule p q c L K Γ, ?_⟩
  rw [← hbe, blockEfficiency_composedMultiPathRule, bvMultiPathRule_def,
    blockEfficiency_composedMultiPathRule]
  exact blockEfficiency_le_blockVerificationRule p _ c L ψ hψ

/-- Every valid `K`-path verification rule `φ` has block efficiency bounded above by
`multiPathOptObjective p c L r` for some realizable skewed draft distribution `r`. -/
theorem blockEfficiency_le_multiPathOptObjective_exists {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    {φ : MultiPathRule V L K} (hφ : ValidMultiPath p q c L K φ) :
    ∃ r : PMF (Fin L → V),
      IsRealizableSkewedDraft q c L K r ∧
        blockEfficiency q c L K φ ≤ multiPathOptObjective p c L r := by
  obtain ⟨Γ, _, hle⟩ := blockEfficiency_le_bvMultiPathRule_exists p q c L K hφ
  refine ⟨skewedDraft q c L K Γ, ⟨Γ, rfl⟩, ?_⟩
  rwa [← blockEfficiency_bvMultiPathRule_eq_multiPathOptObjective]

/-- Conversely, for any realizable skewed draft distribution `r`, there exists a valid `K`-path
verification rule (specifically `bvMultiPathRule p q c L K Γ`) whose block efficiency equals
`multiPathOptObjective p c L r`. -/
theorem exists_validMultiPath_blockEfficiency_eq_multiPathOptObjective {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ)
    {r : PMF (Fin L → V)} (hr : IsRealizableSkewedDraft q c L K r) :
    ∃ Γ : PathSelectionRule V L K,
      skewedDraft q c L K Γ = r ∧
        ValidMultiPath p q c L K (bvMultiPathRule p q c L K Γ) ∧
        blockEfficiency q c L K (bvMultiPathRule p q c L K Γ) = multiPathOptObjective p c L r := by
  rcases hr with ⟨Γ, rfl⟩
  exact ⟨Γ, rfl, validMultiPath_bvMultiPathRule p q c L K Γ,
    blockEfficiency_bvMultiPathRule_eq_multiPathOptObjective p q c L K Γ⟩

end MultiPathOptimization

section CompactnessAndGlobalOptimality

private def realizableSkewedPolytope {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) : Set ((Fin L → V) → ℝ) :=
  { f : (Fin L → V) → ℝ |
    (∀ Q, 0 ≤ f Q) ∧ (∑ Q, f Q = 1) ∧
    (∀ S : Finset (Fin L → V),
      ∑ Q ∈ S, f Q ≤ 1 - (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K) }

private lemma continuous_realPrefixMass {V : Type*} [Fintype V] [DecidableEq V] {L i : ℕ}
    (hi : i ≤ L) (a : Fin i → V) :
    Continuous (fun f : (Fin L → V) → ℝ ↦
      ∑ Q : Fin L → V with (∀ j : Fin i, Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩ = a j), f Q) := by
  refine continuous_finsetSum _ fun Q _ ↦ ?_
  exact continuous_apply Q

private lemma continuous_multiPathOptFun {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) :
    Continuous (fun f : (Fin L → V) → ℝ ↦
      ∑ u : BoundedSeq V L,
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (u.1.1 + 1) ↦
          (let _ := Classical.decEq V
           ∑ Q : Fin L → V with
             (∀ j : Fin k.1, Q ⟨j.1, Nat.lt_of_lt_of_le j.2
               (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1))⟩ =
               u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩), f Q) *
          (arDist p
            (c ++ List.ofFn (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            (u.1.1 - k.1)
            (fun j : Fin (u.1.1 - k.1) ↦ u.2 ⟨k.1 + j.1, by omega⟩)).toReal)) := by
  classical
  refine continuous_finsetSum (Finset.univ : Finset (BoundedSeq V L)) fun u _ ↦ ?_
  refine Continuous.finset_inf'_apply (L := ℝ)
    (Finset.univ_nonempty (α := Fin (u.1.1 + 1))) fun k _ ↦ ?_
  refine Continuous.mul_const ?_ _
  exact continuous_realPrefixMass (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1)) _

private lemma isCompact_realizableSkewedPolytope {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) :
    IsCompact (realizableSkewedPolytope q c L K) := by
  let B : Set ((Fin L → V) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : realizableSkewedPolytope q c L K ⊆ B := by
    intro f ⟨hf0, hf1, _⟩ Q _
    refine ⟨hf0 Q, ?_⟩
    calc
      f Q ≤ ∑ P : Fin L → V, f P := Finset.single_le_sum (fun P _ ↦ hf0 P) (Finset.mem_univ Q)
      _ = 1 := hf1
  have hclosed_nonneg : IsClosed { f : (Fin L → V) → ℝ | ∀ Q, 0 ≤ f Q } := by
    rw [show { f : (Fin L → V) → ℝ | ∀ Q, 0 ≤ f Q } =
        ⋂ Q : Fin L → V, { f : (Fin L → V) → ℝ | (0 : ℝ) ≤ f Q } from by ext f; simp]
    exact isClosed_iInter fun Q ↦ isClosed_le continuous_const (continuous_apply Q)
  have hclosed_sum : IsClosed { f : (Fin L → V) → ℝ | ∑ Q, f Q = 1 } :=
    isClosed_eq (continuous_finsetSum Finset.univ fun Q _ ↦ continuous_apply Q) continuous_const
  have hclosed_sub : IsClosed { f : (Fin L → V) → ℝ | ∀ S : Finset (Fin L → V),
      ∑ Q ∈ S, f Q ≤ 1 - (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K } := by
    rw [show { f : (Fin L → V) → ℝ | ∀ S : Finset (Fin L → V),
        ∑ Q ∈ S, f Q ≤ 1 - (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K } =
        ⋂ S : Finset (Fin L → V), { f : (Fin L → V) → ℝ |
          ∑ Q ∈ S, f Q ≤ 1 - (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K } from by ext f; simp]
    exact isClosed_iInter fun S ↦
      isClosed_le (continuous_finsetSum S fun Q _ ↦ continuous_apply Q) continuous_const
  have hclosed : IsClosed (realizableSkewedPolytope q c L K) :=
    hclosed_nonneg.inter (hclosed_sum.inter hclosed_sub)
  exact hB.of_isClosed_subset hclosed hsub

private lemma realizableSkewedPolytope_nonempty {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (realizableSkewedPolytope q c L K).Nonempty := by
  refine ⟨fun Q ↦ (arDist q c L Q).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    PMF.sum_toReal_eq_one (arDist q c L), ?_⟩
  have hself :=
    (isRealizableSkewedDraft_iff_subset q c L hK (arDist q c L)).mp
      (isRealizableSkewedDraft_self q c L hK)
  exact hself

private lemma multiPathOptFun_eq_multiPathOptObjective {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) :
    (∑ u : BoundedSeq V L,
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (u.1.1 + 1) ↦
        (let _ := Classical.decEq V
         ∑ Q : Fin L → V with
           (∀ j : Fin k.1, Q ⟨j.1, Nat.lt_of_lt_of_le j.2
             (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1))⟩ =
             u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩), (r Q).toReal) *
        (arDist p
          (c ++ List.ofFn (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
          (u.1.1 - k.1)
          (fun j : Fin (u.1.1 - k.1) ↦ u.2 ⟨k.1 + j.1, by omega⟩)).toReal)) =
    multiPathOptObjective p c L r := by
  classical
  rw [multiPathOptObjective_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun k ↦ ?_)
  congr 1

/-- **Global maximizer existence over realizable skewed draft distributions.** For `1 ≤ K`, the
nonlinear optimization problem `multiPathOptObjective p c L r` attains its maximum on the set of
realizable skewed draft distributions `IsRealizableSkewedDraft q c L K`. -/
theorem exists_optimal_realizableSkewedDraft {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ rOpt : PMF (Fin L → V),
      IsRealizableSkewedDraft q c L K rOpt ∧
        ∀ r : PMF (Fin L → V), IsRealizableSkewedDraft q c L K r →
          multiPathOptObjective p c L r ≤ multiPathOptObjective p c L rOpt := by
  let obj : ((Fin L → V) → ℝ) → ℝ := fun f ↦
    ∑ u : BoundedSeq V L,
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (u.1.1 + 1) ↦
        (let _ := Classical.decEq V
         ∑ Q : Fin L → V with
           (∀ j : Fin k.1, Q ⟨j.1, Nat.lt_of_lt_of_le j.2
             (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1))⟩ =
             u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩), f Q) *
        (arDist p
          (c ++ List.ofFn (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
          (u.1.1 - k.1)
          (fun j : Fin (u.1.1 - k.1) ↦ u.2 ⟨k.1 + j.1, by omega⟩)).toReal)
  have hcomp := isCompact_realizableSkewedPolytope q c L K
  have hne := realizableSkewedPolytope_nonempty q c L hK
  have hcont : ContinuousOn obj (realizableSkewedPolytope q c L K) :=
    (continuous_multiPathOptFun p c L).continuousOn
  obtain ⟨fOpt, hfOpt_mem, hfOpt_max⟩ := hcomp.exists_isMaxOn hne hcont
  rcases hfOpt_mem with ⟨hf0, hf1, hfsub⟩
  let rOpt : PMF (Fin L → V) :=
    PMF.ofFintype (fun Q ↦ ENNReal.ofReal (fOpt Q)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun Q _ ↦ hf0 Q), hf1, ENNReal.ofReal_one])
  have hrOpt_eval : ∀ Q, (rOpt Q).toReal = fOpt Q := fun Q ↦ by
    change (ENNReal.ofReal (fOpt Q)).toReal = fOpt Q
    exact ENNReal.toReal_ofReal (hf0 Q)
  have hrOpt_real : IsRealizableSkewedDraft q c L K rOpt := by
    rw [isRealizableSkewedDraft_iff_subset q c L hK rOpt]
    intro S
    simp_rw [hrOpt_eval]
    exact hfsub S
  refine ⟨rOpt, hrOpt_real, fun r hr ↦ ?_⟩
  have hf_mem : (fun Q ↦ (r Q).toReal) ∈ realizableSkewedPolytope q c L K :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one r,
      (isRealizableSkewedDraft_iff_subset q c L hK r).mp hr⟩
  have hmax := hfOpt_max hf_mem
  have hobj_r : obj (fun Q ↦ (r Q).toReal) = multiPathOptObjective p c L r :=
    multiPathOptFun_eq_multiPathOptObjective p c L r
  have hobj_rOpt : obj fOpt = multiPathOptObjective p c L rOpt := by
    have hcongr : fOpt = fun Q ↦ (rOpt Q).toReal := funext fun Q ↦ (hrOpt_eval Q).symm
    conv_lhs => rw [hcongr]
    exact multiPathOptFun_eq_multiPathOptObjective p c L rOpt
  rwa [← hobj_r, ← hobj_rOpt]

/-- **Optimal valid multi-path verification theorem (`thm:opt-multipath`).** For every `1 ≤ K`,
there exists a path selection rule `ΓOpt` such that `bvMultiPathRule p q c L K ΓOpt` is valid,
achieves maximum block efficiency among all valid `K`-path verification rules `φ`, and its
induced skewed draft distribution maximizes `multiPathOptObjective p c L` over all realizable
skewed draft distributions. -/
theorem exists_optimal_validMultiPath {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ ΓOpt : PathSelectionRule V L K,
      ValidMultiPath p q c L K (bvMultiPathRule p q c L K ΓOpt) ∧
        (∀ φ : MultiPathRule V L K, ValidMultiPath p q c L K φ →
          blockEfficiency q c L K φ ≤ blockEfficiency q c L K (bvMultiPathRule p q c L K ΓOpt)) ∧
        (∀ r : PMF (Fin L → V), IsRealizableSkewedDraft q c L K r →
          multiPathOptObjective p c L r ≤
            multiPathOptObjective p c L (skewedDraft q c L K ΓOpt)) := by
  obtain ⟨rOpt, hrOpt_real, hrOpt_max⟩ := exists_optimal_realizableSkewedDraft p q c L hK
  obtain ⟨ΓOpt, hrOpt_eq, hval, hbe⟩ :=
    exists_validMultiPath_blockEfficiency_eq_multiPathOptObjective p q c L K hrOpt_real
  refine ⟨ΓOpt, hval, fun φ hφ ↦ ?_, fun r hr ↦ hrOpt_eq ▸ hrOpt_max r hr⟩
  obtain ⟨r, hr_real, hle⟩ := blockEfficiency_le_multiPathOptObjective_exists p q c L K hφ
  calc
    blockEfficiency q c L K φ ≤ multiPathOptObjective p c L r := hle
    _ ≤ multiPathOptObjective p c L rOpt := hrOpt_max r hr_real
    _ = blockEfficiency q c L K (bvMultiPathRule p q c L K ΓOpt) := hbe.symm

end CompactnessAndGlobalOptimality

section LowerBound

/-- Support-free cross-multiplied lower bound for `multiPathOptObjective`: if every prefix
`u : BoundedSeq V L` satisfies `ε * (arDist p c u.1.1 u.2).toReal ≤ skewedBoundedMass r u`, then
`(L + 1) * ε ≤ multiPathOptObjective p c L r`. -/
theorem mul_le_multiPathOptObjective_of_le_skewedBoundedMass {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (r : PMF (Fin L → V)) (ε : ℝ)
    (hε : ∀ u : BoundedSeq V L, ε * (arDist p c u.1.1 u.2).toReal ≤ skewedBoundedMass r u) :
    ((L : ℝ) + 1) * ε ≤ multiPathOptObjective p c L r := by
  rw [multiPathOptObjective_def]
  have hterm : ∀ u : BoundedSeq V L,
      ε * (arDist p c u.1.1 u.2).toReal ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (u.1.1 + 1) ↦
          skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1))
            (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
          (arDist p
            (c ++ List.ofFn (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            (u.1.1 - k.1)
            (fun j : Fin (u.1.1 - k.1) ↦ u.2 ⟨k.1 + j.1, by omega⟩)).toReal) := by
    intro u
    rw [Finset.le_inf'_iff]
    intro k _
    let pre : Fin k.1 → V := fun j ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩
    let suf : Fin (u.1.1 - k.1) → V := fun j ↦ u.2 ⟨k.1 + j.1, by omega⟩
    let u_k : BoundedSeq V L :=
      ⟨⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1))⟩, pre⟩
    have hfac : arDist p c u.1.1 u.2 =
        arDist p c k.1 pre * arDist p (c ++ List.ofFn pre) (u.1.1 - k.1) suf := by
      have hsum : k.1 + (u.1.1 - k.1) = u.1.1 := Nat.add_sub_of_le (Fin.is_le k)
      rw [arDist_apply, arDist_apply, arDist_apply]
      let e : Fin k.1 ⊕ Fin (u.1.1 - k.1) ≃ Fin u.1.1 := finSumFinEquiv.trans (finCongr hsum)
      have hprod :
          (∏ s : Fin k.1 ⊕ Fin (u.1.1 - k.1),
            p (c ++ prefixList u.2 (e s)) (u.2 (e s))) =
          ∏ i : Fin u.1.1, p (c ++ prefixList u.2 i) (u.2 i) :=
        Fintype.prod_equiv e _ _ fun _ ↦ rfl
      rw [← hprod, Fintype.prod_sum_type]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hej : e (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩ := rfl
        rw [hej]
        have hpref : prefixList u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩ = prefixList pre j := by
          simp only [prefixList_def, pre]
        rw [hpref]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hej : e (Sum.inr j) = ⟨k.1 + j.1, by omega⟩ := rfl
        rw [hej]
        have hpref : prefixList u.2 ⟨k.1 + j.1, by omega⟩ =
            List.ofFn pre ++ prefixList suf j := by
          refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
          simp only [prefixList_def, List.length_ofFn, List.getElem_append, List.getElem_ofFn]
            at hm1 hm2 ⊢
          split_ifs with hm
          · rfl
          · exact congrArg u.2 (Fin.ext (by dsimp; omega))
        rw [hpref, List.append_assoc]
    have htoReal : (arDist p c u.1.1 u.2).toReal =
        (arDist p c k.1 pre).toReal *
          (arDist p (c ++ List.ofFn pre) (u.1.1 - k.1) suf).toReal := by
      rw [hfac, ENNReal.toReal_mul]
    have hpre_le := hε u_k
    have hpre_mass : skewedBoundedMass r u_k =
        skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1)) pre := rfl
    have hpre_ar : (arDist p c u_k.1.1 u_k.2).toReal = (arDist p c k.1 pre).toReal := rfl
    rw [hpre_mass, hpre_ar] at hpre_le
    calc
      ε * (arDist p c u.1.1 u.2).toReal
        = (ε * (arDist p c k.1 pre).toReal) *
            (arDist p (c ++ List.ofFn pre) (u.1.1 - k.1) suf).toReal := by
          rw [htoReal]; ring
      _ ≤ skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le u.1)) pre *
            (arDist p (c ++ List.ofFn pre) (u.1.1 - k.1) suf).toReal :=
          mul_le_mul_of_nonneg_right hpre_le ENNReal.toReal_nonneg
  calc
    ((L : ℝ) + 1) * ε
      = (∑ u : BoundedSeq V L, (arDist p c u.1.1 u.2).toReal) * ε := by
        rw [Fintype.sum_sigma]
        simp_rw [PMF.sum_toReal_eq_one (arDist p c _), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    _ = ∑ u : BoundedSeq V L, ε * (arDist p c u.1.1 u.2).toReal := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    _ ≤ ∑ u : BoundedSeq V L, Finset.univ.inf' Finset.univ_nonempty _ :=
        Finset.sum_le_sum fun u _ ↦ hterm u

/-- **Ratio-minimum lower bound (`lem:lower-bound`).** Under `FullSupportOn p c`, let
`ε = min_{u ∈ BoundedSeq V L} skewedBoundedMass r u / (arDist p c u.1.1 u.2).toReal`. Then the
optimization objective `multiPathOptObjective p c L r` is lower bounded by `(L + 1) * ε`. -/
theorem multiPathOptObjective_ge_mul_min_ratio {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (L : ℕ) (r : PMF (Fin L → V)) :
    let ε := Finset.univ.inf' ⟨emptyBoundedSeq V L, Finset.mem_univ _⟩
      (fun u : BoundedSeq V L ↦ skewedBoundedMass r u / (arDist p c u.1.1 u.2).toReal)
    ((L : ℝ) + 1) * ε ≤ multiPathOptObjective p c L r := by
  intro ε
  refine mul_le_multiPathOptObjective_of_le_skewedBoundedMass p c L r ε fun u ↦ ?_
  have hpos : 0 < (arDist p c u.1.1 u.2).toReal := toReal_arDist_pos hp u.1.1 u.2
  have hle : ε ≤ skewedBoundedMass r u / (arDist p c u.1.1 u.2).toReal :=
    Finset.inf'_le _ (Finset.mem_univ u)
  exact (le_div_iff₀ hpos).mp hle

/-- Corollary for `bvMultiPathRule p q c L K Γ`: under `FullSupportOn p c`, its block efficiency
is lower bounded by `(L + 1) * min_u (skewedBoundedMass (skewedDraft q c L K Γ) u / p(u))`. -/
theorem blockEfficiency_bvMultiPathRule_ge_mul_ratio {V : Type*} [Fintype V]
    {p : List V → PMF V} {c : List V} (hp : FullSupportOn p c)
    (q : List V → PMF V) (L K : ℕ) (Γ : PathSelectionRule V L K) :
    let r := skewedDraft q c L K Γ
    let ε := Finset.univ.inf' ⟨emptyBoundedSeq V L, Finset.mem_univ _⟩
      (fun u : BoundedSeq V L ↦ skewedBoundedMass r u / (arDist p c u.1.1 u.2).toReal)
    ((L : ℝ) + 1) * ε ≤ blockEfficiency q c L K (bvMultiPathRule p q c L K Γ) := by
  rw [blockEfficiency_bvMultiPathRule_eq_multiPathOptObjective]
  exact multiPathOptObjective_ge_mul_min_ratio hp L (skewedDraft q c L K Γ)

/-- When the target block distribution `arDist p c L` itself is realizable as `q^Γ`, the
multi-path optimization objective attains its maximum possible value `L + 1`. -/
theorem multiPathOptObjective_arDist_self {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ) :
    multiPathOptObjective p c L (arDist p c L) = (L : ℝ) + 1 := by
  have hspec :=
    blockEfficiency_singlePath_bv_skewedModel p p c L (arDist p c L)
  rw [skewedConditionalModelAt_arDist_self, blockEfficiency_blockVerificationRule_self] at hspec
  exact hspec.symm

end LowerBound

end Papers.arxiv_2602_16961


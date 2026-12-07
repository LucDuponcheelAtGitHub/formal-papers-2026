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
public import Papers.arxiv_2602_16961.MultiPathOpt
public import Papers.arxiv_2602_16961.PathDecomposition
public import Papers.arxiv_2602_16961.TreeRanking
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
# Greedy Multi-Path Block Verification (GBV)

This module formalizes greedy multi-path verification algorithms, their canonical block-verification
realization `greedyMultiPathRule`, the greedy polymatroid LP feasibility connection, general
tree-based greedy algorithms using purely on-path skewed draft probabilities, the explicit
Greedy Multi-Path Block Verification algorithm `gbvRule` / `gbvAlg` (with lexicographic tie-breaking
along equal likelihood ratios), unconditional validity, on-path information restriction, reduction
to single-path block verification at `K = 1`, and concrete multi-path block-efficiency witnesses
under standard Lean axioms.

## Main declarations

* `greedyMultiPathRule`, `IsGreedyMultiPathRule`, `validMultiPath_greedyMultiPathRule`,
  `validMultiPath_of_isGreedyMultiPathRule`, `blockEfficiency_le_greedyMultiPathRule`,
  `nodeBudget_greedyMultiPathRule_multiPathLPFeasible`,
  `skewedDraft_greedyMultiPathRule_eq_greedyVec`, `IsTreeBasedRanking`,
  `isValidMultiPathAlg_and_informationRestrictedMulti_of_isTreeBasedRanking`:
  greedy multi-path verification rules induced by global path rankings, tree-based rankings,
  canonical block verification optimality, and the Edmonds greedy polymatroid / LP connection.
* `treeGreedyPrefixFormula_nonneg`, `sum_treeGreedyPrefixFormula_snoc`,
  `treeGreedyPrefixFormula_snoc`, `localTreeSkewedModel`, `treeGreedyRule`, `treeGreedyAlg`,
  `treeGreedyRule_eq_greedyMultiPathRule`, `validMultiPath_treeGreedyRule`,
  `isValidMultiPathAlg_treeGreedyAlg`, `informationRestrictedMulti_treeGreedyAlg`:
  one-step prefix recurrence, on-path local skewed draft computation via `treeGreedyPrefixFormula`,
  and unconditional validity plus on-path information restriction for arbitrary injective on-path
  tree scores.
* `gbvLocalSkewedModel`, `gbvRule`, `gbvAlg`, `gbvRule_eq_greedyMultiPathRule`,
  `gbvRule_eq_treeGreedyRule_of_injective`, `validMultiPath_gbvRule`, `isValidMultiPathAlg_gbvAlg`,
  `informationRestrictedMulti_gbvAlg`, `blockEfficiency_gbvRule_eq_multiPathOptObjective`,
  `gbvRule_one`, `blockEfficiency_gbvRule_one`:
  the Greedy Multi-Path Block Verification (GBV) algorithm, equivalence with tie-broken and
  (under injectivity) untied likelihood-ratio greedy multi-path verification, unconditional
  validity, on-path information restriction, and `K = 1` equivalence with block verification.
* `multiPathOptObjective_bool_one`, `exists_gbv_two_gt_bv_one`, `exists_gbv_two_lt_bv_one`:
  `L = 1` `Bool` objective formula and concrete full-support `Bool` witnesses illustrating strict
  multi-path block-efficiency gain (`7 / 4` to `2`) as well as non-monotonicity (`39 / 20` to
  `9 / 5`) between `K = 1` block verification and `K = 2` GBV.

## Source correspondence

Formalizes greedy multi-path verification, tree-based path rankings, the
cumulative sibling computation remark, the Greedy Multi-Path
Block Verification algorithm and its `K = 1` equivalence with block
verification, and the greedy polymatroid connection of Thomas,
Hidary, and Pal, "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling"
(`arXiv:2602.16961v2`).

## Formalization Notes

* **Non-injectivity of local likelihood-ratio scores (`arXiv:2602.16961v2`, `\label{alg:gmpbv}` and
  `\label{eqn:compute-greedy-q}`):** Algorithm 1 uses `p(· | X_{1:i}) / q(· | X_{1:i})` directly,
  assuming injectivity of each local scoring function. `gbvRule` and `gbvAlg` incorporate the
  lexicographic token tie-breaker `gbvLocalKey`, restoring unconditional validity and on-path
  information restriction while matching the untied score rule whenever `likelihoodRatio` is
  injective (`gbvRule_eq_treeGreedyRule_of_injective`).
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section GreedyMultiPathClass

/-- The canonical greedy multi-path block verification rule induced by a global path linear order
`ord : LinearOrder (Fin L → V)`: selects the highest-ranked path among `K` drafts using
`greedyPathSelection ord K hK`, then runs single-path block verification against the induced
context-shifted skewed draft model. -/
noncomputable def greedyMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K) : MultiPathRule V L K :=
  bvMultiPathRule p q c L K (greedyPathSelection ord K hK)

/-- Definitional formula for `greedyMultiPathRule`. -/
theorem greedyMultiPathRule_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K) :
    greedyMultiPathRule p q c L ord K hK =
      bvMultiPathRule p q c L K (greedyPathSelection ord K hK) := by
  rfl

/-- Pointwise evaluation of `greedyMultiPathRule`. -/
@[simp, grind =]
theorem greedyMultiPathRule_apply {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → (Fin L → V)) :
    greedyMultiPathRule p q c L ord K hK X =
      blockVerificationRule p
        (skewedConditionalModelAt q c L (skewedDraft q c L K (greedyPathSelection ord K hK)))
        c L (X (@greedySelectRule (Fin L → V) ord K hK X)) := by
  rw [greedyMultiPathRule_def, bvMultiPathRule_apply, greedyPathSelection_apply, PMF.pure_bind]

/-- For any global path ranking `ord`, `greedyMultiPathRule` is unconditionally valid. -/
theorem validMultiPath_greedyMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K) :
    ValidMultiPath p q c L K (greedyMultiPathRule p q c L ord K hK) :=
  validMultiPath_bvMultiPathRule p q c L K (greedyPathSelection ord K hK)

/-- A valid `K`-path verification rule `φ` belongs to the greedy multi-path class (`def:greedy`)
if it decomposes as `greedyPathSelection ord K hK` for some global path linear order `ord`
followed by a valid single-path verification rule against the induced skewed draft model. -/
def IsGreedyMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (φ : MultiPathRule V L K) : Prop :=
  ∃ (ord : LinearOrder (Fin L → V)) (ψ : SinglePathRule V L),
    ValidSinglePath p
      (skewedConditionalModelAt q c L (skewedDraft q c L K (greedyPathSelection ord K hK))) c L ψ ∧
      φ = composedMultiPathRule (greedyPathSelection ord K hK) ψ

/-- Definitional unfolding of `IsGreedyMultiPathRule`. -/
theorem isGreedyMultiPathRule_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (φ : MultiPathRule V L K) :
    IsGreedyMultiPathRule p q c L K hK φ ↔
      ∃ (ord : LinearOrder (Fin L → V)) (ψ : SinglePathRule V L),
        ValidSinglePath p
          (skewedConditionalModelAt q c L
            (skewedDraft q c L K (greedyPathSelection ord K hK))) c L ψ ∧
          φ = composedMultiPathRule (greedyPathSelection ord K hK) ψ :=
  Iff.rfl

/-- Every rule satisfying `IsGreedyMultiPathRule` is a valid `K`-path verification rule. -/
theorem validMultiPath_of_isGreedyMultiPathRule {V : Type*} [Fintype V]
    {p q : List V → PMF V} {c : List V} {L K : ℕ} {hK : 1 ≤ K}
    {φ : MultiPathRule V L K} (hφ : IsGreedyMultiPathRule p q c L K hK φ) :
    ValidMultiPath p q c L K φ := by
  rcases hφ with ⟨ord, ψ, hψ, rfl⟩
  exact validMultiPath_composedMultiPathRule p q c L K (greedyPathSelection ord K hK) hψ

/-- Every canonical rule `greedyMultiPathRule p q c L ord K hK` satisfies
`IsGreedyMultiPathRule`. -/
theorem isGreedyMultiPathRule_greedyMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K) :
    IsGreedyMultiPathRule p q c L K hK (greedyMultiPathRule p q c L ord K hK) :=
  ⟨ord, _, validSinglePath_blockVerificationRule p _ c L,
    by rw [greedyMultiPathRule_def, bvMultiPathRule_def]⟩

/-- For any fixed global path ranking `ord`, `greedyMultiPathRule p q c L ord K hK` achieves
maximal block efficiency among all valid single-path continuations `ψ`. -/
theorem blockEfficiency_le_greedyMultiPathRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K)
    {ψ : SinglePathRule V L}
    (hψ : ValidSinglePath p
      (skewedConditionalModelAt q c L (skewedDraft q c L K (greedyPathSelection ord K hK)))
      c L ψ) :
    blockEfficiency q c L K (composedMultiPathRule (greedyPathSelection ord K hK) ψ) ≤
      blockEfficiency q c L K (greedyMultiPathRule p q c L ord K hK) := by
  rw [blockEfficiency_composedMultiPathRule, greedyMultiPathRule_def, bvMultiPathRule_def,
    blockEfficiency_composedMultiPathRule]
  exact blockEfficiency_le_blockVerificationRule p _ c L ψ hψ

/-- Node budgets of `greedyMultiPathRule p q c L ord K hK` are feasible in the linearized
single-path LP with respect to the Edmonds greedy polymatroid skewed draft distribution, and hence
feasible in `MultiPathLPFeasible p q c L K` under `FullSupportOn p`. -/
theorem nodeBudget_greedyMultiPathRule_multiPathLPFeasible {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K)
    (hp : FullSupportOn p c) :
    MultiPathLPFeasible p q c L K
      (nodeBudget p q c L K (greedyMultiPathRule p q c L ord K hK)) := by
  have hval : ValidMultiPath p q c L K (greedyMultiPathRule p q c L ord K hK) :=
    validMultiPath_greedyMultiPathRule p q c L ord K hK
  exact multiPathLPFeasible_of_validMultiPath p q c L K hp _ hval

/-- Connection between `greedyMultiPathRule` and Edmonds' greedy polymatroid vector: for any
antitone enumeration `σ : Fin M ≃ (Fin L → V)` reversing `ord`, the induced skewed draft of the
path selection stage equals `greedyVec (powerComplementFn ... K) σ`. -/
theorem skewedDraft_greedyMultiPathRule_eq_greedyVec {V : Type*} [Fintype V] [DecidableEq V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K)
    {M : ℕ} (σ : Fin M ≃ (Fin L → V))
    (hσ : @Antitone (Fin M) (Fin L → V) _ ord.toPreorder σ) (P : Fin L → V) :
    (skewedDraft q c L K (greedyPathSelection ord K hK) P).toReal =
      greedyVec (powerComplementFn (fun Q ↦ (arDist q c L Q).toReal) K) σ P :=
  skewedDraft_greedyPathSelection_eq_greedyVec q c L ord hK σ hσ P

end GreedyMultiPathClass

section LocalTreeSkewedComputation

private lemma treeLowerMass_eq_of_eq {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L i i' : ℕ} (κ : BoundedSeq V L → V → α)
    (hi : i ≤ L) (hi' : i' ≤ L) (a : Fin i → V) (a' : Fin i' → V)
    (hlen : i = i') (hval : ∀ j : Fin i, a j = a' ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen⟩) :
    treeLowerMass q c κ hi a = treeLowerMass q c κ hi' a' := by
  subst hlen
  obtain rfl : a = a' := funext hval
  rfl

private lemma treeGreedyPrefixFormula_eq_of_eq {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L i i' : ℕ} (κ : BoundedSeq V L → V → α)
    (hi : i ≤ L) (hi' : i' ≤ L) (a : Fin i → V) (a' : Fin i' → V)
    (hlen : i = i') (hval : ∀ j : Fin i, a j = a' ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen⟩) :
    treeGreedyPrefixFormula q c K κ hi a = treeGreedyPrefixFormula q c K κ hi' a' := by
  subst hlen
  obtain rfl : a = a' := funext hval
  rfl

/-- Nonnegativity of `treeGreedyPrefixFormula q c K κ hi a`. -/
theorem treeGreedyPrefixFormula_nonneg {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L : ℕ}
    (κ : BoundedSeq V L → V → α) {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    0 ≤ treeGreedyPrefixFormula q c K κ hi a := by
  rw [treeGreedyPrefixFormula_apply]
  have hpow : (treeLowerMass q c κ hi a) ^ K ≤
      ((arDist q c i a).toReal + treeLowerMass q c κ hi a) ^ K :=
    pow_le_pow_left₀ (treeLowerMass_nonneg q c κ hi a)
      (le_add_of_nonneg_left ENNReal.toReal_nonneg) K
  exact sub_nonneg.mpr hpow

/-- Marginalizing `treeGreedyPrefixFormula q c K κ hlt (Fin.snoc b y)` over all next tokens
`y : V` recovers `treeGreedyPrefixFormula q c K κ hlt.le b` whenever `κ` is prefix-wise
injective. -/
theorem sum_treeGreedyPrefixFormula_snoc {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L i : ℕ}
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (hlt : i < L) (b : Fin i → V) :
    (∑ y : V, treeGreedyPrefixFormula q c K κ hlt (Fin.snoc b y)) =
      treeGreedyPrefixFormula q c K κ hlt.le b := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [treeGreedyPrefixFormula_apply]
  · rw [← skewedPrefixMass_greedy_treeLinearOrder_eq q c hK κ hκ hlt.le b,
      ← sum_skewedPrefixMass_succ _ hlt b]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact (skewedPrefixMass_greedy_treeLinearOrder_eq q c hK κ hκ hlt (Fin.snoc b y)).symm

/-- `ℝ≥0∞` normalization of `treeGreedyPrefixFormula` ratios over next tokens `y : V`. -/
theorem sum_ofReal_treeGreedyPrefixFormula_div {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L i : ℕ}
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (hlt : i < L) (a : Fin i → V)
    (hpos : 0 < treeGreedyPrefixFormula q c K κ hlt.le a) :
    (∑ y : V, ENNReal.ofReal
      (treeGreedyPrefixFormula q c K κ hlt (Fin.snoc a y) /
        treeGreedyPrefixFormula q c K κ hlt.le a)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      div_nonneg (treeGreedyPrefixFormula_nonneg q c K κ hlt (Fin.snoc a y)) hpos.le,
    ← Finset.sum_div, sum_treeGreedyPrefixFormula_snoc q c K κ hκ hlt a,
    div_self hpos.ne', ENNReal.ofReal_one]

/-- One-step cumulative sibling recurrence for `treeGreedyPrefixFormula` at `Fin.snoc b x`,
exhibiting that for fixed prefix `b`, all `|V|` extended prefix masses share `arDist q c i b` and
`treeLowerMass q c κ hlt.le b` and differ only in `(q (c ++ List.ofFn b) x).toReal` and the final
sibling sum. -/
theorem treeGreedyPrefixFormula_snoc {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L i : ℕ}
    (κ : BoundedSeq V L → V → α) (hlt : i < L) (b : Fin i → V) (x : V) :
    treeGreedyPrefixFormula q c K κ (Nat.succ_le_of_lt hlt) (Fin.snoc b x) =
      ((arDist q c i b).toReal * (q (c ++ List.ofFn b) x).toReal +
        (treeLowerMass q c κ hlt.le b +
          (arDist q c i b).toReal *
            ∑ t : V with κ ⟨⟨i, Nat.lt_succ_of_le hlt.le⟩, b⟩ t <
                κ ⟨⟨i, Nat.lt_succ_of_le hlt.le⟩, b⟩ x,
              (q (c ++ List.ofFn b) t).toReal)) ^ K -
      (treeLowerMass q c κ hlt.le b +
        (arDist q c i b).toReal *
          ∑ t : V with κ ⟨⟨i, Nat.lt_succ_of_le hlt.le⟩, b⟩ t <
              κ ⟨⟨i, Nat.lt_succ_of_le hlt.le⟩, b⟩ x,
            (q (c ++ List.ofFn b) t).toReal) ^ K := by
  rw [treeGreedyPrefixFormula_apply, arDist_snoc, ENNReal.toReal_mul,
    treeLowerMass_snoc q c κ hlt b x]

/-- Local skewed draft conditional model along a single path `x : Fin L → V` induced by a
prefix-wise injective tree key `κ : BoundedSeq V L → V → α`, computed directly along prefixes of
`x` via `treeGreedyPrefixFormula` without enumerating off-path sequences. -/
noncomputable def localTreeSkewedModel {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (L K : ℕ)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (x : Fin L → V) : List V → PMF V :=
  fun h : List V ↦
    let _ := Classical.decEq V
    if hc : c <+: h then
      if hlt : h.length - c.length < L then
        let a : Fin (h.length - c.length) → V :=
          fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
        if a = fun j ↦ x ⟨j.1, lt_trans j.2 hlt⟩ then
          if hpos : 0 < treeGreedyPrefixFormula q c K κ hlt.le a then
            PMF.ofFintype (fun y : V ↦ ENNReal.ofReal
                (treeGreedyPrefixFormula q c K κ hlt (Fin.snoc a y) /
                  treeGreedyPrefixFormula q c K κ hlt.le a))
              (sum_ofReal_treeGreedyPrefixFormula_div q c K κ hκ hlt a hpos)
          else q h
        else q h
      else q h
    else q h

/-- Definitional formula for `localTreeSkewedModel`. -/
theorem localTreeSkewedModel_def {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (L K : ℕ)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (x : Fin L → V) :
    localTreeSkewedModel q c L K κ hκ x = fun h : List V ↦
      let _ := Classical.decEq V
      if hc : c <+: h then
        if hlt : h.length - c.length < L then
          let a : Fin (h.length - c.length) → V :=
            fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
          if a = fun j ↦ x ⟨j.1, lt_trans j.2 hlt⟩ then
            if hpos : 0 < treeGreedyPrefixFormula q c K κ hlt.le a then
              PMF.ofFintype (fun y : V ↦ ENNReal.ofReal
                  (treeGreedyPrefixFormula q c K κ hlt (Fin.snoc a y) /
                    treeGreedyPrefixFormula q c K κ hlt.le a))
                (sum_ofReal_treeGreedyPrefixFormula_div q c K κ hκ hlt a hpos)
            else q h
          else q h
        else q h
      else q h := by
  rfl

/-- Evaluation of `localTreeSkewedModel` at an on-path history `c ++ List.ofFn (pathPrefix x i).2`
when `i.1 < L`. -/
theorem localTreeSkewedModel_apply_pathPrefix_lt {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (L K : ℕ)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (x : Fin L → V) {i : Fin (L + 1)} (hi : i.1 < L) :
    localTreeSkewedModel q c L K κ hκ x (c ++ List.ofFn (pathPrefix x i).2) =
      if hpos : 0 < treeGreedyPrefixFormula q c K κ hi.le (pathPrefix x i).2 then
        PMF.ofFintype (fun y : V ↦ ENNReal.ofReal
            (treeGreedyPrefixFormula q c K κ hi (Fin.snoc (pathPrefix x i).2 y) /
              treeGreedyPrefixFormula q c K κ hi.le (pathPrefix x i).2))
          (sum_ofReal_treeGreedyPrefixFormula_div q c K κ hκ hi (pathPrefix x i).2 hpos)
      else q (c ++ List.ofFn (pathPrefix x i).2) := by
  classical
  set h : List V := c ++ List.ofFn (pathPrefix x i).2
  have hc : c <+: h := List.prefix_append c (List.ofFn (pathPrefix x i).2)
  have hlen : h.length - c.length = i.1 := by
    rw [List.length_append, List.length_ofFn, pathPrefix_fst, Nat.add_sub_cancel_left]
  have hlt : h.length - c.length < L := hlen ▸ hi
  let a : Fin (h.length - c.length) → V :=
    fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
  let b₀ : Fin i.1 → V := (pathPrefix x i).2
  have ha_eq : ∀ j : Fin (h.length - c.length),
      a j = b₀ ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen⟩ := fun j ↦ by
    dsimp only [a, b₀, h]
    rw [List.getElem_append_right (Nat.le_add_right c.length j.1)]
    simp only [Nat.add_sub_cancel_left, List.getElem_ofFn]
    rfl
  have ha : a = fun j ↦ x ⟨j.1, lt_trans j.2 hlt⟩ := by
    ext j
    exact (ha_eq j).trans (pathPrefix_snd x i _)
  have hdenom :
      treeGreedyPrefixFormula q c K κ hlt.le a =
        treeGreedyPrefixFormula q c K κ hi.le b₀ :=
    treeGreedyPrefixFormula_eq_of_eq q c K κ hlt.le hi.le a b₀ hlen ha_eq
  have hnum : ∀ y : V,
      treeGreedyPrefixFormula q c K κ hlt (Fin.snoc a y) =
        treeGreedyPrefixFormula q c K κ hi (Fin.snoc b₀ y) := fun y ↦ by
    refine treeGreedyPrefixFormula_eq_of_eq q c K κ hlt hi (Fin.snoc a y)
      (Fin.snoc b₀ y) (congrArg Nat.succ hlen) fun j ↦ ?_
    by_cases hj : j.1 < h.length - c.length
    · have hj_lt : j.1 < i.1 := Nat.lt_of_lt_of_eq hj hlen
      have hL : Fin.snoc (α := fun _ ↦ V) a y j = a ⟨j.1, hj⟩ :=
        @Fin.snoc_castSucc (h.length - c.length) (fun _ ↦ V) y a ⟨j.1, hj⟩
      have hR : Fin.snoc (α := fun _ ↦ V) b₀ y
            ⟨j.1, Nat.lt_of_lt_of_eq j.2 (congrArg Nat.succ hlen)⟩ =
          b₀ ⟨j.1, hj_lt⟩ :=
        @Fin.snoc_castSucc i.1 (fun _ ↦ V) y b₀ ⟨j.1, hj_lt⟩
      exact hL.trans ((ha_eq ⟨j.1, hj⟩).trans hR.symm)
    · have hj_eq : j.1 = h.length - c.length := by have := j.2; omega
      have hL : Fin.snoc (α := fun _ ↦ V) a y j = y := by
        convert @Fin.snoc_last (h.length - c.length) (fun _ ↦ V) y a using 2
        exact Fin.ext hj_eq
      have hR : Fin.snoc (α := fun _ ↦ V) b₀ y
            ⟨j.1, Nat.lt_of_lt_of_eq j.2 (congrArg Nat.succ hlen)⟩ = y := by
        convert @Fin.snoc_last i.1 (fun _ ↦ V) y b₀ using 2
        exact Fin.ext (hj_eq.trans hlen)
      exact hL.trans hR.symm
  rw [localTreeSkewedModel_def]
  dsimp only
  rw [dite_eq_left hc, dite_eq_left hlt, ite_eq_left ha]
  change (if hpos : 0 < treeGreedyPrefixFormula q c K κ hlt.le a then
      PMF.ofFintype (fun y : V ↦ ENNReal.ofReal
          (treeGreedyPrefixFormula q c K κ hlt (Fin.snoc a y) /
            treeGreedyPrefixFormula q c K κ hlt.le a))
        (sum_ofReal_treeGreedyPrefixFormula_div q c K κ hκ hlt a hpos)
    else q h) = _
  by_cases hpos₁ : 0 < treeGreedyPrefixFormula q c K κ hlt.le a
  · have hpos₂ : 0 < treeGreedyPrefixFormula q c K κ hi.le b₀ := hdenom ▸ hpos₁
    rw [dite_eq_left hpos₁, dite_eq_left hpos₂]
    ext y
    rw [PMF.ofFintype_apply, PMF.ofFintype_apply, hnum y, hdenom]
  · have hpos₂ : ¬ 0 < treeGreedyPrefixFormula q c K κ hi.le b₀ :=
      fun h' ↦ hpos₁ (hdenom.symm ▸ h')
    rw [dite_eq_right hpos₁, dite_eq_right hpos₂]

/-- Along prefixes of `x : Fin L → V`, `localTreeSkewedModel` agrees with the global
context-shifted skewed draft model `skewedConditionalModelAt q c L` of
`greedyPathSelection (treeLinearOrder κ hκ) K hK`. -/
theorem localTreeSkewedModel_eq_skewedConditionalModelAt_pathPrefix {V α : Type*} [Fintype V]
    [LinearOrder α] (q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (x : Fin L → V) (i : Fin (L + 1)) :
    localTreeSkewedModel q c L K κ hκ x (c ++ List.ofFn (pathPrefix x i).2) =
      skewedConditionalModelAt q c L
        (skewedDraft q c L K (greedyPathSelection (treeLinearOrder κ hκ) K hK))
        (c ++ List.ofFn (pathPrefix x i).2) := by
  classical
  let r := skewedDraft q c L K (greedyPathSelection (treeLinearOrder κ hκ) K hK)
  set h : List V := c ++ List.ofFn (pathPrefix x i).2
  by_cases hi : i.1 < L
  · have hc : c <+: h := List.prefix_append c (List.ofFn (pathPrefix x i).2)
    have hlen : h.length - c.length = i.1 := by
      rw [List.length_append, List.length_ofFn, pathPrefix_fst, Nat.add_sub_cancel_left]
    have hlt : h.length - c.length < L := hlen ▸ hi
    let a : Fin (h.length - c.length) → V :=
      fun j ↦ h[c.length + j.1]'(by have := hc.length_le; omega)
    let b₀ : Fin i.1 → V := (pathPrefix x i).2
    have ha_eq : ∀ j : Fin (h.length - c.length),
        a j = b₀ ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen⟩ := fun j ↦ by
      dsimp only [a, b₀, h]
      rw [List.getElem_append_right (Nat.le_add_right c.length j.1)]
      simp only [Nat.add_sub_cancel_left, List.getElem_ofFn]
      rfl
    have hdenom_mass :
        skewedPrefixMass r hlt.le a =
          treeGreedyPrefixFormula q c K κ hi.le b₀ := by
      rw [skewedPrefixMass_congr r hlt.le hi.le a b₀ hlen ha_eq]
      exact skewedPrefixMass_greedy_treeLinearOrder_eq q c hK κ hκ hi.le b₀
    have hnum_mass : ∀ y : V,
        skewedPrefixMass r hlt (Fin.snoc a y) =
          treeGreedyPrefixFormula q c K κ hi (Fin.snoc b₀ y) := fun y ↦ by
      have hcongr : skewedPrefixMass r hlt (Fin.snoc a y) =
          skewedPrefixMass r hi (Fin.snoc b₀ y) := by
        refine skewedPrefixMass_congr r hlt hi (Fin.snoc a y)
          (Fin.snoc b₀ y) (congrArg Nat.succ hlen) fun j ↦ ?_
        by_cases hj : j.1 < h.length - c.length
        · have hj_lt : j.1 < i.1 := Nat.lt_of_lt_of_eq hj hlen
          have hL : Fin.snoc (α := fun _ ↦ V) a y j = a ⟨j.1, hj⟩ :=
            @Fin.snoc_castSucc (h.length - c.length) (fun _ ↦ V) y a ⟨j.1, hj⟩
          have hR : Fin.snoc (α := fun _ ↦ V) b₀ y
                ⟨j.1, Nat.lt_of_lt_of_eq j.2 (congrArg Nat.succ hlen)⟩ =
              b₀ ⟨j.1, hj_lt⟩ :=
            @Fin.snoc_castSucc i.1 (fun _ ↦ V) y b₀ ⟨j.1, hj_lt⟩
          exact hL.trans ((ha_eq ⟨j.1, hj⟩).trans hR.symm)
        · have hj_eq : j.1 = h.length - c.length := by have := j.2; omega
          have hL : Fin.snoc (α := fun _ ↦ V) a y j = y := by
            convert @Fin.snoc_last (h.length - c.length) (fun _ ↦ V) y a using 2
            exact Fin.ext hj_eq
          have hR : Fin.snoc (α := fun _ ↦ V) b₀ y
                ⟨j.1, Nat.lt_of_lt_of_eq j.2 (congrArg Nat.succ hlen)⟩ = y := by
            convert @Fin.snoc_last i.1 (fun _ ↦ V) y b₀ using 2
            exact Fin.ext (hj_eq.trans hlen)
          exact hL.trans hR.symm
      rw [hcongr]
      exact skewedPrefixMass_greedy_treeLinearOrder_eq q c hK κ hκ hi (Fin.snoc b₀ y)
    rw [localTreeSkewedModel_apply_pathPrefix_lt q c L K κ hκ x hi, skewedConditionalModelAt_def]
    dsimp only
    rw [dite_eq_left hc, dite_eq_left hlt]
    change (if hpos : 0 < treeGreedyPrefixFormula q c K κ hi.le b₀ then _ else _) =
      if hpos : 0 < skewedPrefixMass r hlt.le a then _ else _
    by_cases hpos₁ : 0 < treeGreedyPrefixFormula q c K κ hi.le b₀
    · have hpos₂ : 0 < skewedPrefixMass r hlt.le a := hdenom_mass.symm ▸ hpos₁
      rw [dite_eq_left hpos₁, dite_eq_left hpos₂]
      ext y
      rw [PMF.ofFintype_apply, PMF.ofFintype_apply, hnum_mass y, hdenom_mass]
    · have hpos₂ : ¬ 0 < skewedPrefixMass r hlt.le a := fun h' ↦ hpos₁ (hdenom_mass ▸ h')
      rw [dite_eq_right hpos₁, dite_eq_right hpos₂]
  · have hnot_lt : ¬ h.length - c.length < L := by
      rw [List.length_append, List.length_ofFn, pathPrefix_fst, Nat.add_sub_cancel_left]
      exact hi
    rw [localTreeSkewedModel_def, skewedConditionalModelAt_def]
    dsimp only
    by_cases hc : c <+: h
    · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_right hnot_lt, dite_eq_right hnot_lt]
    · rw [dite_eq_right hc, dite_eq_right hc]

/-- General on-path tree-based greedy multi-path block verification rule for any prefix-wise
injective local key `κ`: selects path `k₀` via `greedySelectRule` under `treeLinearOrder κ hκ`
and runs single-path `blockVerificationRule` against the purely on-path `localTreeSkewedModel`. -/
noncomputable def treeGreedyRule {V α : Type*} [Fintype V] [LinearOrder α]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u)) :
    MultiPathRule V L K :=
  fun X ↦
    let k₀ := @greedySelectRule (Fin L → V) (treeLinearOrder κ hκ) K hK X
    blockVerificationRule p (localTreeSkewedModel q c L K κ hκ (X k₀)) c L (X k₀)

/-- Definitional formula for `treeGreedyRule`. -/
theorem treeGreedyRule_def {V α : Type*} [Fintype V] [LinearOrder α]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u)) :
    treeGreedyRule p q c L K hK κ hκ = fun X ↦
      let k₀ := @greedySelectRule (Fin L → V) (treeLinearOrder κ hκ) K hK X
      blockVerificationRule p (localTreeSkewedModel q c L K κ hκ (X k₀)) c L (X k₀) := by
  rfl

/-- Pointwise evaluation of `treeGreedyRule`. -/
@[simp, grind =]
theorem treeGreedyRule_apply {V α : Type*} [Fintype V] [LinearOrder α]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (X : Fin K → (Fin L → V)) :
    treeGreedyRule p q c L K hK κ hκ X =
      let k₀ := @greedySelectRule (Fin L → V) (treeLinearOrder κ hκ) K hK X
      blockVerificationRule p (localTreeSkewedModel q c L K κ hκ (X k₀)) c L (X k₀) := by
  rfl

/-- Exact equivalence between the purely on-path `treeGreedyRule` and the global-model
`greedyMultiPathRule p q c L (treeLinearOrder κ hκ) K hK`. -/
theorem treeGreedyRule_eq_greedyMultiPathRule {V α : Type*} [Fintype V] [LinearOrder α]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u)) :
    treeGreedyRule p q c L K hK κ hκ =
      greedyMultiPathRule p q c L (treeLinearOrder κ hκ) K hK := by
  funext X
  rw [treeGreedyRule_apply, greedyMultiPathRule_apply]
  dsimp only
  rw [← blockVerificationAlg_apply, ← blockVerificationAlg_apply]
  have hinfo := (informationRestrictedSingle_iff (blockVerificationAlg (V := V))).mp
    informationRestrictedSingle_blockVerificationAlg
  refine hinfo p p (localTreeSkewedModel q c L K κ hκ _)
    (skewedConditionalModelAt q c L
      (skewedDraft q c L K (greedyPathSelection (treeLinearOrder κ hκ) K hK)))
    c L _ (fun _ ↦ rfl) fun i ↦ ?_
  exact localTreeSkewedModel_eq_skewedConditionalModelAt_pathPrefix q c L hK κ hκ _ i

/-- Unconditional validity of `treeGreedyRule` for every injective tree key `κ`. -/
theorem validMultiPath_treeGreedyRule {V α : Type*} [Fintype V] [LinearOrder α]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α) (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u)) :
    ValidMultiPath p q c L K (treeGreedyRule p q c L K hK κ hκ) := by
  rw [treeGreedyRule_eq_greedyMultiPathRule]
  exact validMultiPath_greedyMultiPathRule p q c L (treeLinearOrder κ hκ) K hK

/-- Global multi-path algorithm induced by a family of injective tree keys
`κ p q c L` parametrized by `(p, q, c, L)`. -/
noncomputable def treeGreedyAlg {V α : Type*} [Fintype V] [LinearOrder α] (K : ℕ) (hK : 1 ≤ K)
    (κ : (List V → PMF V) → (List V → PMF V) → List V → (L : ℕ) → BoundedSeq V L → V → α)
    (hκ : ∀ p q c L u, Function.Injective (κ p q c L u)) : GlobalMultiPathAlg V K :=
  fun p q c L ↦ treeGreedyRule p q c L K hK (κ p q c L) (hκ p q c L)

/-- Definitional formula for `treeGreedyAlg`. -/
theorem treeGreedyAlg_def {V α : Type*} [Fintype V] [LinearOrder α] (K : ℕ) (hK : 1 ≤ K)
    (κ : (List V → PMF V) → (List V → PMF V) → List V → (L : ℕ) → BoundedSeq V L → V → α)
    (hκ : ∀ p q c L u, Function.Injective (κ p q c L u)) :
    treeGreedyAlg K hK κ hκ = fun p q c L ↦
      treeGreedyRule p q c L K hK (κ p q c L) (hκ p q c L) := by
  rfl

/-- Pointwise evaluation of `treeGreedyAlg`. -/
@[simp, grind =]
theorem treeGreedyAlg_apply {V α : Type*} [Fintype V] [LinearOrder α] (K : ℕ) (hK : 1 ≤ K)
    (κ : (List V → PMF V) → (List V → PMF V) → List V → (L : ℕ) → BoundedSeq V L → V → α)
    (hκ : ∀ p q c L u, Function.Injective (κ p q c L u))
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    treeGreedyAlg K hK κ hκ p q c L =
      treeGreedyRule p q c L K hK (κ p q c L) (hκ p q c L) := by
  rfl

/-- `treeGreedyAlg` is unconditionally valid as a global multi-path verification algorithm. -/
theorem isValidMultiPathAlg_treeGreedyAlg {V α : Type*} [Fintype V] [LinearOrder α]
    (K : ℕ) (hK : 1 ≤ K)
    (κ : (List V → PMF V) → (List V → PMF V) → List V → (L : ℕ) → BoundedSeq V L → V → α)
    (hκ : ∀ p q c L u, Function.Injective (κ p q c L u)) :
    IsValidMultiPathAlg K (treeGreedyAlg K hK κ hκ) := by
  rw [isValidMultiPathAlg_iff]
  intro p q c L
  exact validMultiPath_treeGreedyRule p q c L K hK (κ p q c L) (hκ p q c L)

private lemma treeGreedyRule_onPathAgree {V α : Type*} [Fintype V] [LinearOrder α]
    (K : ℕ) (hK : 1 ≤ K) {L : ℕ}
    (κ₁ κ₂ : BoundedSeq V L → V → α)
    (hκ₁ : ∀ u : BoundedSeq V L, Function.Injective (κ₁ u))
    (hκ₂ : ∀ u : BoundedSeq V L, Function.Injective (κ₂ u))
    {p p' q q' : List V → PMF V} {c : List V} {X : Fin K → (Fin L → V)}
    (hp : OnPathAgree p p' c L K X) (hq : OnPathAgree q q' c L K X)
    (hloc : ∀ k : Fin K, ∀ i : Fin L,
      κ₁ (pathPrefix (X k) i.castSucc) = κ₂ (pathPrefix (X k) i.castSucc)) :
    treeGreedyRule p q c L K hK κ₁ hκ₁ X =
      treeGreedyRule p' q' c L K hK κ₂ hκ₂ X := by
  have hp' := (onPathAgree_iff p p' c L K X).mp hp
  have hq' := (onPathAgree_iff q q' c L K X).mp hq
  have hag : ∀ (k : Fin K) (j : Fin L),
      κ₁ (pathPrefix (X k) j.castSucc) (X k j) =
        κ₂ (pathPrefix (X k) j.castSucc) (X k j) := fun k j ↦
    congrFun (hloc k j) (X k j)
  have hsel :
      @greedySelectRule (Fin L → V) (treeLinearOrder κ₁ hκ₁) K hK X =
        @greedySelectRule (Fin L → V) (treeLinearOrder κ₂ hκ₂) K hK X := by
    refine greedySelectRule_congr_of_le_iff _ _ hK X fun k₁ k₂ ↦ ?_
    have ht₁ : treeKeyTuple κ₁ (X k₁) = treeKeyTuple κ₂ (X k₁) := by
      rw [← ofLex_inj]
      ext j
      rw [ofLex_treeKeyTuple_apply, ofLex_treeKeyTuple_apply]
      exact hag k₁ j
    have ht₂ : treeKeyTuple κ₁ (X k₂) = treeKeyTuple κ₂ (X k₂) := by
      rw [← ofLex_inj]
      ext j
      rw [ofLex_treeKeyTuple_apply, ofLex_treeKeyTuple_apply]
      exact hag k₂ j
    rw [treeLinearOrder_le_iff, treeLinearOrder_le_iff, ht₁, ht₂]
  rw [treeGreedyRule_apply, treeGreedyRule_apply]
  dsimp only
  rw [← hsel]
  let k₀ := @greedySelectRule (Fin L → V) (treeLinearOrder κ₁ hκ₁) K hK X
  have hinfo := (informationRestrictedSingle_iff (blockVerificationAlg (V := V))).mp
    informationRestrictedSingle_blockVerificationAlg
  rw [← blockVerificationAlg_apply, ← blockVerificationAlg_apply]
  refine hinfo p p'
    (localTreeSkewedModel q c L K κ₁ hκ₁ (X k₀))
    (localTreeSkewedModel q' c L K κ₂ hκ₂ (X k₀))
    c L (X k₀) (hp' k₀) fun i ↦ ?_
  by_cases hi : i.1 < L
  · rw [localTreeSkewedModel_apply_pathPrefix_lt q c L K κ₁ hκ₁ (X k₀) hi,
      localTreeSkewedModel_apply_pathPrefix_lt q' c L K κ₂ hκ₂ (X k₀) hi]
    have hq_pre : ∀ j : Fin i.1,
        q (c ++ List.ofFn (prefixBoundedAt hi.le (pathPrefix (X k₀) i).2 j).2) =
          q' (c ++ List.ofFn (prefixBoundedAt hi.le (pathPrefix (X k₀) i).2 j).2) := fun j ↦
      hq' k₀ ⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_trans j.2 hi))⟩
    have hκ_pre : ∀ j : Fin i.1,
        κ₁ (prefixBoundedAt hi.le (pathPrefix (X k₀) i).2 j) =
          κ₂ (prefixBoundedAt hi.le (pathPrefix (X k₀) i).2 j) := fun j ↦ by
      have hseq : prefixBoundedAt hi.le (pathPrefix (X k₀) i).2 j =
          pathPrefix (X k₀) (⟨j.1, Nat.lt_trans j.2 hi⟩ : Fin L).castSucc := by
        rw [boundedSeq_eq_iff]
        exact ⟨rfl, fun r ↦ rfl⟩
      rw [hseq]
      exact hloc k₀ ⟨j.1, Nat.lt_trans j.2 hi⟩
    let b₀ : Fin i.1 → V := (pathPrefix (X k₀) i).2
    have hdenom :
        treeGreedyPrefixFormula q c K κ₁ hi.le b₀ =
          treeGreedyPrefixFormula q' c K κ₂ hi.le b₀ :=
      treeGreedyPrefixFormula_congr K hi.le b₀ hq_pre hκ_pre
    have hnum : ∀ y : V,
        treeGreedyPrefixFormula q c K κ₁ hi (Fin.snoc b₀ y) =
          treeGreedyPrefixFormula q' c K κ₂ hi (Fin.snoc b₀ y) := fun y ↦ by
      refine treeGreedyPrefixFormula_congr K hi (Fin.snoc b₀ y) ?_ ?_
      · intro j
        have hlist : List.ofFn (prefixBoundedAt hi (Fin.snoc b₀ y) j).2 =
            List.ofFn (pathPrefix (X k₀) ⟨j.1, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.le_of_lt_succ j.2) hi.le)⟩).2 := by
          congr 1
          ext r
          exact @Fin.snoc_castSucc i.1 (fun _ ↦ V) y b₀
            ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_of_lt_succ j.2)⟩
        rw [hlist]
        exact hq' k₀ ⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.2) hi.le)⟩
      · intro j
        let jL : Fin L := ⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hi⟩
        have hseq : prefixBoundedAt hi (Fin.snoc b₀ y) j =
            pathPrefix (X k₀) jL.castSucc := by
          rw [boundedSeq_eq_iff]
          exact ⟨rfl, fun r ↦ @Fin.snoc_castSucc i.1 (fun _ ↦ V) y b₀
            ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_of_lt_succ j.2)⟩⟩
        rw [hseq]
        exact hloc k₀ jL
    by_cases hpos₁ : 0 < treeGreedyPrefixFormula q c K κ₁ hi.le b₀
    · have hpos₂ : 0 < treeGreedyPrefixFormula q' c K κ₂ hi.le b₀ :=
        hdenom ▸ hpos₁
      rw [dite_eq_left hpos₁, dite_eq_left hpos₂]
      ext y
      rw [PMF.ofFintype_apply, PMF.ofFintype_apply, hnum y, hdenom]
    · have hpos₂ : ¬ 0 < treeGreedyPrefixFormula q' c K κ₂ hi.le b₀ :=
        fun h' ↦ hpos₁ (hdenom.symm ▸ h')
      rw [dite_eq_right hpos₁, dite_eq_right hpos₂]
      exact hq' k₀ i
  · have hnot_lt : ¬ (c ++ List.ofFn (pathPrefix (X k₀) i).2).length - c.length < L := by
      rw [List.length_append, List.length_ofFn, pathPrefix_fst, Nat.add_sub_cancel_left]
      exact hi
    rw [localTreeSkewedModel_def, localTreeSkewedModel_def]
    dsimp only
    have hc : c <+: c ++ List.ofFn (pathPrefix (X k₀) i).2 := List.prefix_append _ _
    rw [dite_eq_left hc, dite_eq_left hc, dite_eq_right hnot_lt, dite_eq_right hnot_lt]
    exact hq' k₀ i

/-- Whenever a local tree key family `κ p q c L` depends on `(p, q)` at each prefix `u` only
through `p (c ++ List.ofFn u.2)` and `q (c ++ List.ofFn u.2)`, `treeGreedyAlg K hK κ hκ` is
information-restricted (`InformationRestrictedMulti`). -/
theorem informationRestrictedMulti_treeGreedyAlg {V α : Type*} [Fintype V] [LinearOrder α]
    (K : ℕ) (hK : 1 ≤ K)
    (κ : (List V → PMF V) → (List V → PMF V) → List V → (L : ℕ) → BoundedSeq V L → V → α)
    (hκ : ∀ p q c L u, Function.Injective (κ p q c L u))
    (hloc : ∀ (p p' q q' : List V → PMF V) (c : List V) (L : ℕ) (u : BoundedSeq V L),
      p (c ++ List.ofFn u.2) = p' (c ++ List.ofFn u.2) →
      q (c ++ List.ofFn u.2) = q' (c ++ List.ofFn u.2) →
      κ p q c L u = κ p' q' c L u) :
    InformationRestrictedMulti K (treeGreedyAlg K hK κ hκ) := by
  rw [informationRestrictedMulti_iff]
  intro p p' q q' c L X hp hq
  have hp' := (onPathAgree_iff p p' c L K X).mp hp
  have hq' := (onPathAgree_iff q q' c L K X).mp hq
  rw [treeGreedyAlg_apply, treeGreedyAlg_apply]
  exact treeGreedyRule_onPathAgree K hK (κ p q c L) (κ p' q' c L)
    (hκ p q c L) (hκ p' q' c L) hp hq fun k j ↦
    hloc p p' q q' c L _ (hp' k j.castSucc) (hq' k j.castSucc)

/-- A family of global path rankings `ord p q c` on `Fin L → V` is **tree-based** if there is an
on-path local real-valued score family `π` (`IsOnPathTreeScore π`) whose slice `π p q c` is
injective at every prefix (`IsInjectiveTreeScore`) and whose lexicographic score tuple
`treeScoreTuple (π p q c)` induces the exact comparison order of `ord p q c`. -/
def IsTreeBasedRanking {V : Type*} {L : ℕ}
    (ord : (List V → PMF V) → (List V → PMF V) → List V → LinearOrder (Fin L → V)) : Prop :=
  ∃ π : (List V → PMF V) → (List V → PMF V) → List V → BoundedSeq V L → V → ℝ,
    IsOnPathTreeScore π ∧
    ∀ p q c, IsInjectiveTreeScore (π p q c) ∧ ∀ P Q : Fin L → V,
      (ord p q c).le P Q ↔ treeScoreTuple (π p q c) P ≤ treeScoreTuple (π p q c) Q

/-- Definitional unfolding of `IsTreeBasedRanking`. -/
theorem isTreeBasedRanking_def {V : Type*} {L : ℕ}
    (ord : (List V → PMF V) → (List V → PMF V) → List V → LinearOrder (Fin L → V)) :
    IsTreeBasedRanking ord ↔
      ∃ π : (List V → PMF V) → (List V → PMF V) → List V → BoundedSeq V L → V → ℝ,
        IsOnPathTreeScore π ∧
        ∀ p q c, IsInjectiveTreeScore (π p q c) ∧ ∀ P Q : Fin L → V,
          (ord p q c).le P Q ↔ treeScoreTuple (π p q c) P ≤ treeScoreTuple (π p q c) Q :=
  Iff.rfl

/-- Every on-path injective real-valued tree score family `π` induces a tree-based ranking
`fun p q c ↦ treeScoreLinearOrder (π p q c) (hπ p q c)`. -/
theorem isTreeBasedRanking_treeScoreLinearOrder {V : Type*} {L : ℕ}
    (π : (List V → PMF V) → (List V → PMF V) → List V → BoundedSeq V L → V → ℝ)
    (hloc : IsOnPathTreeScore π)
    (hπ : ∀ p q c, IsInjectiveTreeScore (π p q c)) :
    IsTreeBasedRanking (fun p q c ↦ treeScoreLinearOrder (π p q c) (hπ p q c)) :=
  ⟨π, hloc, fun p q c ↦ ⟨hπ p q c, treeScoreLinearOrder_le_iff (π p q c) (hπ p q c)⟩⟩

/-- If `ord` is a tree-based family of global path rankings at each horizon `L`, then the induced
greedy multi-path block verification algorithm is both globally valid and information-restricted
(computable purely from on-path target and draft probabilities). -/
theorem isValidMultiPathAlg_and_informationRestrictedMulti_of_isTreeBasedRanking
    {V : Type*} [Fintype V] (K : ℕ) (hK : 1 ≤ K)
    (ord : (List V → PMF V) → (List V → PMF V) → List V → (L : ℕ) → LinearOrder (Fin L → V))
    (hord : ∀ L, IsTreeBasedRanking (fun p q c ↦ ord p q c L)) :
    let Φ : GlobalMultiPathAlg V K := fun p q c L ↦ greedyMultiPathRule p q c L (ord p q c L) K hK
    IsValidMultiPathAlg K Φ ∧ InformationRestrictedMulti K Φ := by
  intro Φ
  refine ⟨(isValidMultiPathAlg_iff K Φ).mpr fun p q c L ↦
    validMultiPath_greedyMultiPathRule p q c L (ord p q c L) K hK, ?_⟩
  rw [informationRestrictedMulti_iff]
  intro p p' q q' c L X hp hq
  obtain ⟨π, hloc, hπ_ord⟩ := hord L
  have hπ : ∀ p₁ q₁ c₁, IsInjectiveTreeScore (π p₁ q₁ c₁) :=
    fun p₁ q₁ c₁ ↦ (hπ_ord p₁ q₁ c₁).1
  have hord_eq : ∀ p₁ q₁ c₁,
      greedyMultiPathRule p₁ q₁ c₁ L (ord p₁ q₁ c₁ L) K hK =
        treeGreedyRule p₁ q₁ c₁ L K hK (π p₁ q₁ c₁)
          ((isInjectiveTreeScore_iff _).mp (hπ p₁ q₁ c₁)) := by
    intro p₁ q₁ c₁
    have hcmp := (hπ_ord p₁ q₁ c₁).2
    have hsel : greedyPathSelection (ord p₁ q₁ c₁ L) K hK =
        greedyPathSelection (treeScoreLinearOrder (π p₁ q₁ c₁) (hπ p₁ q₁ c₁)) K hK := by
      funext Y
      exact greedyPathSelection_congr_of_le_iff _ _ hK Y fun k₁ k₂ ↦ by
        rw [treeScoreLinearOrder_le_iff]
        exact hcmp (Y k₁) (Y k₂)
    rw [greedyMultiPathRule_def, hsel, treeGreedyRule_eq_greedyMultiPathRule,
      greedyMultiPathRule_def, treeScoreLinearOrder_def]
  have hp' := (onPathAgree_iff p p' c L K X).mp hp
  have hq' := (onPathAgree_iff q q' c L K X).mp hq
  dsimp only [Φ]
  rw [hord_eq p q c, hord_eq p' q' c]
  exact treeGreedyRule_onPathAgree K hK (π p q c) (π p' q' c)
    ((isInjectiveTreeScore_iff _).mp (hπ p q c))
    ((isInjectiveTreeScore_iff _).mp (hπ p' q' c)) hp hq fun k j ↦
    ((isOnPathTreeScore_iff π).mp hloc p p' q q' c _ (hp' k j.castSucc) (hq' k j.castSucc))

end LocalTreeSkewedComputation

section GBVAlgorithm

/-- On-path skewed draft conditional model computed by Greedy Multi-Path Block Verification (GBV)
along a selected draft path `x : Fin L → V`, using `localTreeSkewedModel` with the
lexicographically tie-broken likelihood-ratio key `gbvLocalKey p q c`. -/
noncomputable def gbvLocalSkewedModel {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (x : Fin L → V) : List V → PMF V :=
  localTreeSkewedModel q c L K (gbvLocalKey p q c) (gbvLocalKey_injective p q c) x

/-- Definitional formula for `gbvLocalSkewedModel`. -/
theorem gbvLocalSkewedModel_def {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (x : Fin L → V) :
    gbvLocalSkewedModel p q c L K x =
      localTreeSkewedModel q c L K (gbvLocalKey p q c) (gbvLocalKey_injective p q c) x := by
  rfl

/-- Along every prefix of `x`, `gbvLocalSkewedModel` matches the global context-shifted skewed
draft model of `greedyPathSelection (gbvLinearOrder p q c L) K hK`. -/
theorem gbvLocalSkewedModel_eq_skewedConditionalModelAt_pathPrefix {V : Type*} [Fintype V]
    [LinearOrder V] (p q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (x : Fin L → V) (i : Fin (L + 1)) :
    gbvLocalSkewedModel p q c L K x (c ++ List.ofFn (pathPrefix x i).2) =
      skewedConditionalModelAt q c L
        (skewedDraft q c L K (greedyPathSelection (gbvLinearOrder p q c L) K hK))
        (c ++ List.ofFn (pathPrefix x i).2) := by
  rw [gbvLocalSkewedModel_def, gbvLinearOrder_def]
  exact localTreeSkewedModel_eq_skewedConditionalModelAt_pathPrefix q c L hK
    (gbvLocalKey p q c) (gbvLocalKey_injective p q c) x i

/-- **Greedy Multi-Path Block Verification (GBV, `alg:gmpbv`):** ranks the `K` candidate draft
blocks via `gbvLinearOrder p q c L` (likelihood ratio `p/q` with lexicographic token tie-breaking),
selects the winning block `X k₀`, computes its on-path skewed draft model `gbvLocalSkewedModel`,
and runs single-path `blockVerificationRule`. -/
noncomputable def gbvRule {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K) : MultiPathRule V L K :=
  treeGreedyRule p q c L K hK (gbvLocalKey p q c) (gbvLocalKey_injective p q c)

/-- Definitional formula for `gbvRule`. -/
theorem gbvRule_def {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K) :
    gbvRule p q c L K hK =
      treeGreedyRule p q c L K hK (gbvLocalKey p q c) (gbvLocalKey_injective p q c) := by
  rfl

/-- Pointwise evaluation of `gbvRule`. -/
@[simp, grind =]
theorem gbvRule_apply {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → (Fin L → V)) :
    gbvRule p q c L K hK X =
      let k₀ := @greedySelectRule (Fin L → V) (gbvLinearOrder p q c L) K hK X
      blockVerificationRule p (gbvLocalSkewedModel p q c L K (X k₀)) c L (X k₀) := by
  rw [gbvRule_def, treeGreedyRule_apply]
  dsimp only
  rw [gbvLocalSkewedModel_def, gbvLinearOrder_def]

/-- Exact equivalence between the on-path GBV algorithm `gbvRule` and the canonical global
`greedyMultiPathRule` induced by `gbvLinearOrder p q c L`. -/
theorem gbvRule_eq_greedyMultiPathRule {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K) :
    gbvRule p q c L K hK = greedyMultiPathRule p q c L (gbvLinearOrder p q c L) K hK := by
  rw [gbvRule_def, treeGreedyRule_eq_greedyMultiPathRule, gbvLinearOrder_def]

/-- Whenever `likelihoodRatio p q c` is prefix-wise injective (`IsInjectiveTreeScore`), `gbvRule`
agrees identically with `treeGreedyRule` on the untied likelihood-ratio scores. -/
theorem gbvRule_eq_treeGreedyRule_of_injective {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K)
    (hπ : IsInjectiveTreeScore (L := L) (likelihoodRatio p q c)) :
    gbvRule p q c L K hK =
      treeGreedyRule p q c L K hK (likelihoodRatio p q c)
        ((isInjectiveTreeScore_iff _).mp hπ) := by
  rw [gbvRule_eq_greedyMultiPathRule, treeGreedyRule_eq_greedyMultiPathRule,
    greedyMultiPathRule_def, greedyMultiPathRule_def,
    greedyPathSelection_gbvLinearOrder_eq_of_injective p q c L hK hπ,
    treeScoreLinearOrder_def]

/-- Unconditional validity (`PrefixMatching` and `TargetMatching`) of `gbvRule` for arbitrary
models `p, q`, context `c`, horizon `L`, and path count `K ≥ 1`. -/
theorem validMultiPath_gbvRule {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K) :
    ValidMultiPath p q c L K (gbvRule p q c L K hK) :=
  validMultiPath_treeGreedyRule p q c L K hK (gbvLocalKey p q c) (gbvLocalKey_injective p q c)

/-- Global multi-path verification algorithm packaged for GBV. -/
noncomputable def gbvAlg {V : Type*} [Fintype V] [LinearOrder V]
    (K : ℕ) (hK : 1 ≤ K) : GlobalMultiPathAlg V K :=
  treeGreedyAlg K hK (fun p q c _ ↦ gbvLocalKey p q c) (fun p q c _ ↦ gbvLocalKey_injective p q c)

/-- Definitional formula for `gbvAlg`. -/
theorem gbvAlg_def {V : Type*} [Fintype V] [LinearOrder V]
    (K : ℕ) (hK : 1 ≤ K) :
    gbvAlg (V := V) K hK =
      treeGreedyAlg K hK (fun p q c _ ↦ gbvLocalKey p q c)
        (fun p q c _ ↦ gbvLocalKey_injective p q c) := by
  rfl

/-- Pointwise evaluation of `gbvAlg`. -/
@[simp, grind =]
theorem gbvAlg_apply {V : Type*} [Fintype V] [LinearOrder V]
    (K : ℕ) (hK : 1 ≤ K) (p q : List V → PMF V) (c : List V) (L : ℕ) :
    gbvAlg (V := V) K hK p q c L = gbvRule p q c L K hK := by
  rfl

/-- `gbvAlg K hK` is globally valid (`IsValidMultiPathAlg`). -/
theorem isValidMultiPathAlg_gbvAlg {V : Type*} [Fintype V] [LinearOrder V]
    (K : ℕ) (hK : 1 ≤ K) :
    IsValidMultiPathAlg K (gbvAlg (V := V) K hK) :=
  isValidMultiPathAlg_treeGreedyAlg K hK _ _

/-- `gbvAlg K hK` is strictly information-restricted (`InformationRestrictedMulti`), depending only
on target and draft next-token distributions along the `K` drafted blocks. -/
theorem informationRestrictedMulti_gbvAlg {V : Type*} [Fintype V] [LinearOrder V]
    (K : ℕ) (hK : 1 ≤ K) :
    InformationRestrictedMulti K (gbvAlg (V := V) K hK) := by
  refine informationRestrictedMulti_treeGreedyAlg K hK _ _ fun p p' q q' c L u hp hq ↦ ?_
  ext x
  rw [← ofLex_inj, ofLex_gbvLocalKey_apply, ofLex_gbvLocalKey_apply,
    likelihoodRatio_apply, likelihoodRatio_apply, hp, hq]

/-- Closed-form identification of the block efficiency of `gbvRule` with
`multiPathOptObjective p c L` evaluated at its skewed draft distribution. -/
theorem blockEfficiency_gbvRule_eq_multiPathOptObjective {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L K : ℕ) (hK : 1 ≤ K) :
    blockEfficiency q c L K (gbvRule p q c L K hK) =
      multiPathOptObjective p c L
        (skewedDraft q c L K (greedyPathSelection (gbvLinearOrder p q c L) K hK)) := by
  rw [gbvRule_eq_greedyMultiPathRule, greedyMultiPathRule_def,
    blockEfficiency_bvMultiPathRule_eq_multiPathOptObjective]

/-- At `K = 1`, `gbvRule` reduces identically to single-path block verification
`blockVerificationRule`. -/
theorem gbvRule_one {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    gbvRule p q c L 1 le_rfl =
      singlePathEquivMultiPathOne V L (blockVerificationRule p q c L) := by
  rw [gbvRule_eq_greedyMultiPathRule, greedyMultiPathRule_def, bvMultiPathRule_def,
    skewedDraft_greedyPathSelection_one, skewedConditionalModelAt_arDist_self,
    composedMultiPathRule_one]

/-- At `K = 1`, the block efficiency of `gbvRule` equals the single-path block verification
efficiency `blockEfficiency q c L 1 (singlePathEquivMultiPathOne V L (blockVerificationRule ...))`.
-/
theorem blockEfficiency_gbvRule_one {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    blockEfficiency q c L 1 (gbvRule p q c L 1 le_rfl) =
      blockEfficiency q c L 1
        (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L)) := by
  rw [gbvRule_one]

end GBVAlgorithm

section GBVEfficiencyWitnesses

/-- Closed-form formula for `multiPathOptObjective` on `Bool` at horizon `L = 1`:
`1 + ∑ b : Bool, min (r (fun _ ↦ b)).toReal (p c b).toReal`. -/
theorem multiPathOptObjective_bool_one (p : List Bool → PMF Bool) (c : List Bool)
    (r : PMF (Fin 1 → Bool)) :
    multiPathOptObjective p c 1 r =
      1 + ∑ b : Bool, min (r (fun _ ↦ b)).toReal (p c b).toReal := by
  rw [multiPathOptObjective_def, Fintype.sum_sigma, Fin.sum_univ_two]
  have h0 :
      (∑ a : Fin ((0 : Fin 2).1) → Bool,
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin ((0 : Fin 2).1 + 1) ↦
          skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le (0 : Fin 2)))
            (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
          (arDist p
            (c ++ List.ofFn (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            ((0 : Fin 2).1 - k.1)
            (fun j : Fin ((0 : Fin 2).1 - k.1) ↦ a ⟨k.1 + j.1, by omega⟩)).toReal)) = 1 := by
    have hsum0 :
        (∑ a : Fin ((0 : Fin 2).1) → Bool,
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin ((0 : Fin 2).1 + 1) ↦
            skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le (0 : Fin 2)))
              (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
            (arDist p
              (c ++ List.ofFn (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
              ((0 : Fin 2).1 - k.1)
              (fun j : Fin ((0 : Fin 2).1 - k.1) ↦ a ⟨k.1 + j.1, by omega⟩)).toReal)) =
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin ((0 : Fin 2).1 + 1) ↦
          skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le (0 : Fin 2)))
            (fun j : Fin k.1 ↦ Fin.elim0 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
          (arDist p
            (c ++ List.ofFn
              (fun j : Fin k.1 ↦ Fin.elim0 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            ((0 : Fin 2).1 - k.1)
            (fun j : Fin ((0 : Fin 2).1 - k.1) ↦ Fin.elim0 ⟨k.1 + j.1, by omega⟩)).toReal) := by
      let e₀ : Unit ≃ (Fin ((0 : Fin 2).1) → Bool) :=
        ⟨fun _ j ↦ Fin.elim0 j, fun _ ↦ (), fun _ ↦ rfl,
          fun a ↦ funext fun j ↦ Fin.elim0 j⟩
      rw [← Fintype.sum_equiv e₀ _ _ (fun _ ↦ rfl), Fintype.sum_unique]
      rfl
    have hk_one : ∀ k : Fin ((0 : Fin 2).1 + 1),
        skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le (0 : Fin 2)))
          (fun j : Fin k.1 ↦ Fin.elim0 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
        (arDist p
          (c ++ List.ofFn
            (fun j : Fin k.1 ↦ Fin.elim0 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
          ((0 : Fin 2).1 - k.1)
          (fun j : Fin ((0 : Fin 2).1 - k.1) ↦ Fin.elim0 ⟨k.1 + j.1, by omega⟩)).toReal = 1 := by
      intro k
      have hk0 : k.1 = 0 := Fin.ext_iff.mp (Fin.eq_zero k)
      have hsub0 : (0 : Fin 2).1 - k.1 = 0 := by omega
      have hpre :
          skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le (0 : Fin 2)))
            (fun j : Fin k.1 ↦ Fin.elim0 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) = 1 := by
        rw [skewedPrefixMass_congr r _ (Nat.zero_le 1) _ Fin.elim0 hk0
          (fun j ↦ Fin.elim0 ⟨j.1, hk0 ▸ j.2⟩), skewedPrefixMass_zero]
      have har :
          (arDist p
            (c ++ List.ofFn
              (fun j : Fin k.1 ↦ Fin.elim0 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            ((0 : Fin 2).1 - k.1)
            (fun j : Fin ((0 : Fin 2).1 - k.1) ↦
              Fin.elim0 ⟨k.1 + j.1, by omega⟩)).toReal = 1 := by
        rw [toReal_arDist_apply, Finset.prod_eq_one (fun j _ ↦ absurd j.2 (by omega))]
      rw [hpre, har, mul_one]
    rw [hsum0]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hk_one 0)
    · rw [Finset.le_inf'_iff]
      intro k _
      exact (hk_one k).ge
  have h1 :
      (∑ a : Fin ((1 : Fin 2).1) → Bool,
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin ((1 : Fin 2).1 + 1) ↦
          skewedPrefixMass r (Nat.le_trans (Fin.is_le k) (Fin.is_le (1 : Fin 2)))
            (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩) *
          (arDist p
            (c ++ List.ofFn (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            ((1 : Fin 2).1 - k.1)
            (fun j : Fin ((1 : Fin 2).1 - k.1) ↦ a ⟨k.1 + j.1, by omega⟩)).toReal)) =
        ∑ b : Bool, min (r (fun _ ↦ b)).toReal (p c b).toReal := by
    let e : Bool ≃ (Fin ((1 : Fin 2).1) → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hk0 :
        skewedPrefixMass r (Nat.le_trans (Fin.is_le (0 : Fin 2)) (Fin.is_le (1 : Fin 2)))
            (fun j : Fin (0 : Fin 2).1 ↦ e b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le (0 : Fin 2))⟩) *
          (arDist p
            (c ++ List.ofFn (fun j : Fin (0 : Fin 2).1 ↦
              e b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le (0 : Fin 2))⟩))
            ((1 : Fin 2).1 - (0 : Fin 2).1)
            (fun j : Fin ((1 : Fin 2).1 - (0 : Fin 2).1) ↦
              e b ⟨(0 : Fin 2).1 + j.1, by omega⟩)).toReal = (p c b).toReal := by
      have hpre0 : (fun j : Fin (0 : Fin 2).1 ↦
          e b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le (0 : Fin 2))⟩) = Fin.elim0 := by
        ext j; exact Fin.elim0 j
      rw [hpre0, skewedPrefixMass_zero, one_mul, List.ofFn_zero, List.append_nil]
      change (arDist p c 1 (fun _ ↦ b)).toReal = (p c b).toReal
      rw [toReal_arDist_apply, Fin.prod_univ_one, prefixList_zero, List.append_nil]
    have hk1 :
        skewedPrefixMass r (Nat.le_trans (Fin.is_le (1 : Fin 2)) (Fin.is_le (1 : Fin 2)))
            (fun j : Fin (1 : Fin 2).1 ↦ e b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le (1 : Fin 2))⟩) *
          (arDist p
            (c ++ List.ofFn (fun j : Fin (1 : Fin 2).1 ↦
              e b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le (1 : Fin 2))⟩))
            ((1 : Fin 2).1 - (1 : Fin 2).1)
            (fun j : Fin ((1 : Fin 2).1 - (1 : Fin 2).1) ↦
              e b ⟨(1 : Fin 2).1 + j.1, by omega⟩)).toReal = (r (fun _ ↦ b)).toReal := by
      have hpre1 : (fun j : Fin (1 : Fin 2).1 ↦
          e b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le (1 : Fin 2))⟩) = fun _ ↦ b := rfl
      have hsuf1 : (fun j : Fin ((1 : Fin 2).1 - (1 : Fin 2).1) ↦
          e b ⟨(1 : Fin 2).1 + j.1, by omega⟩) = Fin.elim0 := by
        ext j; exact Fin.elim0 j
      rw [hpre1, hsuf1, skewedPrefixMass_last]
      change (r (fun _ ↦ b)).toReal * (arDist p _ 0 Fin.elim0).toReal = (r (fun _ ↦ b)).toReal
      rw [arDist_zero, PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
    apply le_antisymm
    · exact le_min
        ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq hk1)
        ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq hk0)
    · rw [Finset.le_inf'_iff]
      intro k _
      have hk_cases : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
      rcases hk_cases with hk_0 | hk_1
      · have hk_eq : k = (0 : Fin 2) := Fin.ext hk_0
        subst hk_eq
        exact (min_le_right _ _).trans_eq hk0.symm
      · have hk_eq : k = (1 : Fin 2) := Fin.ext hk_1
        subst hk_eq
        exact (min_le_left _ _).trans_eq hk1.symm
  rw [h0, h1]

private noncomputable def boolPMF (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - a else a)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha1) ha0]
    norm_num)

private lemma fullSupport_const_boolPMF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    FullSupport (fun _ : List Bool ↦ boolPMF a ha0.le ha1.le) := by
  intro _ b
  change 0 < ENNReal.ofReal (if b then 1 - a else a)
  exact ENNReal.ofReal_pos.mpr (by cases b <;> [exact ha0; exact sub_pos.mpr ha1])

private lemma boolPMF_toReal_false {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (boolPMF a ha0 ha1 false).toReal = a := by
  change (ENNReal.ofReal (if false then 1 - a else a)).toReal = a
  exact ENNReal.toReal_ofReal ha0

private lemma boolPMF_toReal_true {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (boolPMF a ha0 ha1 true).toReal = 1 - a := by
  change (ENNReal.ofReal (if true then 1 - a else a)).toReal = 1 - a
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)

private lemma boolFin1_eq_cases (Q : Fin 1 → Bool) :
    Q = (fun _ : Fin 1 ↦ false) ∨ Q = (fun _ : Fin 1 ↦ true) := by
  cases h0 : Q 0
  · left; ext j; rw [Fin.eq_zero j]; exact h0
  · right; ext j; rw [Fin.eq_zero j]; exact h0

private lemma boolFin1_filter_le_false (ord : LinearOrder (Fin 1 → Bool))
    (hlt : ord.lt (fun _ ↦ false) (fun _ ↦ true))
    (dec : DecidablePred fun Q : Fin 1 → Bool ↦ ord.le Q (fun _ ↦ false)) :
    @Finset.filter (Fin 1 → Bool) (fun Q : Fin 1 → Bool ↦ ord.le Q (fun _ ↦ false))
      dec Finset.univ = {(fun _ : Fin 1 ↦ false)} := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hle
    rcases boolFin1_eq_cases Q with rfl | rfl
    · rfl
    · exact absurd hle (@not_le_of_gt (Fin 1 → Bool) ord.toPreorder _ _ hlt)
  · rintro rfl
    exact ord.le_refl _

private lemma boolFin1_filter_lt_false (ord : LinearOrder (Fin 1 → Bool))
    (hlt : ord.lt (fun _ ↦ false) (fun _ ↦ true))
    (dec : DecidablePred fun Q : Fin 1 → Bool ↦ ord.lt Q (fun _ ↦ false)) :
    @Finset.filter (Fin 1 → Bool) (fun Q : Fin 1 → Bool ↦ ord.lt Q (fun _ ↦ false))
      dec Finset.univ = ∅ := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hQ
  rcases boolFin1_eq_cases Q with rfl | rfl
  · exact @lt_irrefl (Fin 1 → Bool) ord.toPreorder _ hQ
  · exact @lt_asymm (Fin 1 → Bool) ord.toPreorder _ _ hlt hQ

private lemma boolFin1_filter_le_true (ord : LinearOrder (Fin 1 → Bool))
    (hlt : ord.lt (fun _ ↦ false) (fun _ ↦ true))
    (dec : DecidablePred fun Q : Fin 1 → Bool ↦ ord.le Q (fun _ ↦ true)) :
    @Finset.filter (Fin 1 → Bool) (fun Q : Fin 1 → Bool ↦ ord.le Q (fun _ ↦ true))
      dec Finset.univ = Finset.univ := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases boolFin1_eq_cases Q with rfl | rfl
  · exact @le_of_lt (Fin 1 → Bool) ord.toPreorder _ _ hlt
  · exact ord.le_refl _

private lemma boolFin1_filter_lt_true (ord : LinearOrder (Fin 1 → Bool))
    (hlt : ord.lt (fun _ ↦ false) (fun _ ↦ true))
    (dec : DecidablePred fun Q : Fin 1 → Bool ↦ ord.lt Q (fun _ ↦ true)) :
    @Finset.filter (Fin 1 → Bool) (fun Q : Fin 1 → Bool ↦ ord.lt Q (fun _ ↦ true))
      dec Finset.univ = {(fun _ : Fin 1 ↦ false)} := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hQ
    rcases boolFin1_eq_cases Q with rfl | rfl
    · rfl
    · exact absurd hQ (@lt_irrefl (Fin 1 → Bool) ord.toPreorder _)
  · rintro rfl
    exact hlt

/-- Concrete full-support `Bool` witness (`L = 1`, `p = (1 / 4, 3 / 4)`, `q = (1 / 2, 1 / 2)`)
demonstrating strict improvement from `K = 1` block verification (`7 / 4`) to `K = 2` GBV (`2`).
-/
theorem exists_gbv_two_gt_bv_one :
    ∃ (p q : List Bool → PMF Bool) (c : List Bool),
      FullSupport p ∧ FullSupport q ∧
      blockEfficiency q c 1 1 (gbvRule p q c 1 1 le_rfl) = 7 / 4 ∧
      blockEfficiency q c 1 2 (gbvRule p q c 1 2 (by omega)) = 2 ∧
      blockEfficiency q c 1 1 (singlePathEquivMultiPathOne Bool 1
        (blockVerificationRule p q c 1)) <
        blockEfficiency q c 1 2 (gbvRule p q c 1 2 (by omega)) := by
  let p : List Bool → PMF Bool := fun _ ↦ boolPMF (1 / 4) (by norm_num) (by norm_num)
  let q : List Bool → PMF Bool := fun _ ↦ boolPMF (1 / 2) (by norm_num) (by norm_num)
  have hp : FullSupport p := fullSupport_const_boolPMF (by norm_num) (by norm_num)
  have hq : FullSupport q := fullSupport_const_boolPMF (by norm_num) (by norm_num)
  have hp_f : (p [] false).toReal = 1 / 4 := boolPMF_toReal_false (by norm_num) (by norm_num)
  have hp_t : (p [] true).toReal = 3 / 4 := by
    rw [boolPMF_toReal_true]; norm_num
  have hq_f : (q [] false).toReal = 1 / 2 := boolPMF_toReal_false (by norm_num) (by norm_num)
  have hq_t : (q [] true).toReal = 1 / 2 := by
    rw [boolPMF_toReal_true]; norm_num
  have har_f : (arDist q [] 1 (fun _ : Fin 1 ↦ false)).toReal = 1 / 2 := by
    rw [toReal_arDist_apply, Fin.prod_univ_one]; exact hq_f
  have har_t : (arDist q [] 1 (fun _ : Fin 1 ↦ true)).toReal = 1 / 2 := by
    rw [toReal_arDist_apply, Fin.prod_univ_one]; exact hq_t
  have hlt_ft : (gbvLinearOrder p q [] 1).lt (fun _ ↦ false) (fun _ ↦ true) := by
    rw [gbvLinearOrder_def, treeLinearOrder_lt_iff_exists]
    refine ⟨0, fun m hm ↦ absurd hm (Fin.not_lt_zero m), ?_⟩
    rw [gbvLocalKey_lt_iff, likelihoodRatio_apply, likelihoodRatio_apply]
    left
    have h0 : List.ofFn (pathPrefix (fun _ : Fin 1 ↦ false) (0 : Fin 1).castSucc).2 = [] := rfl
    rw [h0, List.append_nil, hp_f, hp_t, hq_f, hq_t]
    norm_num
  have hr_f :
      (skewedDraft q [] 1 2 (greedyPathSelection (gbvLinearOrder p q [] 1) 2 (by omega))
        (fun _ ↦ false)).toReal = 1 / 4 := by
    rw [toReal_skewedDraft_greedyPathSelection,
      @greedySkewedMass_apply (Fin 1 → Bool) _ (gbvLinearOrder p q [] 1)]
    rw [boolFin1_filter_le_false (gbvLinearOrder p q [] 1) hlt_ft _,
      boolFin1_filter_lt_false (gbvLinearOrder p q [] 1) hlt_ft _,
      Finset.sum_singleton, Finset.sum_empty, har_f]
    norm_num
  have hr_t :
      (skewedDraft q [] 1 2 (greedyPathSelection (gbvLinearOrder p q [] 1) 2 (by omega))
        (fun _ ↦ true)).toReal = 3 / 4 := by
    rw [toReal_skewedDraft_greedyPathSelection,
      @greedySkewedMass_apply (Fin 1 → Bool) _ (gbvLinearOrder p q [] 1)]
    rw [boolFin1_filter_le_true (gbvLinearOrder p q [] 1) hlt_ft _,
      boolFin1_filter_lt_true (gbvLinearOrder p q [] 1) hlt_ft _,
      Finset.sum_singleton, PMF.sum_toReal_eq_one, har_f]
    norm_num
  have heff1 : blockEfficiency q [] 1 1 (gbvRule p q [] 1 1 le_rfl) = 7 / 4 := by
    rw [blockEfficiency_gbvRule_eq_multiPathOptObjective, skewedDraft_greedyPathSelection_one,
      multiPathOptObjective_bool_one, Fintype.sum_bool, har_t, har_f, hp_t, hp_f]
    norm_num
  have heff2 : blockEfficiency q [] 1 2 (gbvRule p q [] 1 2 (by omega)) = 2 := by
    rw [blockEfficiency_gbvRule_eq_multiPathOptObjective, multiPathOptObjective_bool_one,
      Fintype.sum_bool, hr_t, hr_f, hp_t, hp_f]
    norm_num
  refine ⟨p, q, [], hp, hq, heff1, heff2, ?_⟩
  rw [← blockEfficiency_gbvRule_one, heff1, heff2]
  norm_num

/-- Concrete full-support `Bool` witness (`L = 1`, `p = (9 / 20, 11 / 20)`, `q = (1 / 2, 1 / 2)`)
demonstrating that GBV block efficiency is not monotone in `K`: single-path block verification at
`K = 1` attains `39 / 20`, whereas `K = 2` GBV attains only `9 / 5 < 39 / 20`. -/
theorem exists_gbv_two_lt_bv_one :
    ∃ (p q : List Bool → PMF Bool) (c : List Bool),
      FullSupport p ∧ FullSupport q ∧
      blockEfficiency q c 1 1 (gbvRule p q c 1 1 le_rfl) = 39 / 20 ∧
      blockEfficiency q c 1 2 (gbvRule p q c 1 2 (by omega)) = 9 / 5 ∧
      blockEfficiency q c 1 2 (gbvRule p q c 1 2 (by omega)) <
        blockEfficiency q c 1 1 (singlePathEquivMultiPathOne Bool 1
          (blockVerificationRule p q c 1)) := by
  let p : List Bool → PMF Bool := fun _ ↦ boolPMF (9 / 20) (by norm_num) (by norm_num)
  let q : List Bool → PMF Bool := fun _ ↦ boolPMF (1 / 2) (by norm_num) (by norm_num)
  have hp : FullSupport p := fullSupport_const_boolPMF (by norm_num) (by norm_num)
  have hq : FullSupport q := fullSupport_const_boolPMF (by norm_num) (by norm_num)
  have hp_f : (p [] false).toReal = 9 / 20 := boolPMF_toReal_false (by norm_num) (by norm_num)
  have hp_t : (p [] true).toReal = 11 / 20 := by
    rw [boolPMF_toReal_true]; norm_num
  have hq_f : (q [] false).toReal = 1 / 2 := boolPMF_toReal_false (by norm_num) (by norm_num)
  have hq_t : (q [] true).toReal = 1 / 2 := by
    rw [boolPMF_toReal_true]; norm_num
  have har_f : (arDist q [] 1 (fun _ : Fin 1 ↦ false)).toReal = 1 / 2 := by
    rw [toReal_arDist_apply, Fin.prod_univ_one]; exact hq_f
  have har_t : (arDist q [] 1 (fun _ : Fin 1 ↦ true)).toReal = 1 / 2 := by
    rw [toReal_arDist_apply, Fin.prod_univ_one]; exact hq_t
  have hlt_ft : (gbvLinearOrder p q [] 1).lt (fun _ ↦ false) (fun _ ↦ true) := by
    rw [gbvLinearOrder_def, treeLinearOrder_lt_iff_exists]
    refine ⟨0, fun m hm ↦ absurd hm (Fin.not_lt_zero m), ?_⟩
    rw [gbvLocalKey_lt_iff, likelihoodRatio_apply, likelihoodRatio_apply]
    left
    have h0 : List.ofFn (pathPrefix (fun _ : Fin 1 ↦ false) (0 : Fin 1).castSucc).2 = [] := rfl
    rw [h0, List.append_nil, hp_f, hp_t, hq_f, hq_t]
    norm_num
  have hr_f :
      (skewedDraft q [] 1 2 (greedyPathSelection (gbvLinearOrder p q [] 1) 2 (by omega))
        (fun _ ↦ false)).toReal = 1 / 4 := by
    rw [toReal_skewedDraft_greedyPathSelection,
      @greedySkewedMass_apply (Fin 1 → Bool) _ (gbvLinearOrder p q [] 1)]
    rw [boolFin1_filter_le_false (gbvLinearOrder p q [] 1) hlt_ft _,
      boolFin1_filter_lt_false (gbvLinearOrder p q [] 1) hlt_ft _,
      Finset.sum_singleton, Finset.sum_empty, har_f]
    norm_num
  have hr_t :
      (skewedDraft q [] 1 2 (greedyPathSelection (gbvLinearOrder p q [] 1) 2 (by omega))
        (fun _ ↦ true)).toReal = 3 / 4 := by
    rw [toReal_skewedDraft_greedyPathSelection,
      @greedySkewedMass_apply (Fin 1 → Bool) _ (gbvLinearOrder p q [] 1)]
    rw [boolFin1_filter_le_true (gbvLinearOrder p q [] 1) hlt_ft _,
      boolFin1_filter_lt_true (gbvLinearOrder p q [] 1) hlt_ft _,
      Finset.sum_singleton, PMF.sum_toReal_eq_one, har_f]
    norm_num
  have heff1 : blockEfficiency q [] 1 1 (gbvRule p q [] 1 1 le_rfl) = 39 / 20 := by
    rw [blockEfficiency_gbvRule_eq_multiPathOptObjective, skewedDraft_greedyPathSelection_one,
      multiPathOptObjective_bool_one, Fintype.sum_bool, har_t, har_f, hp_t, hp_f]
    norm_num
  have heff2 : blockEfficiency q [] 1 2 (gbvRule p q [] 1 2 (by omega)) = 9 / 5 := by
    rw [blockEfficiency_gbvRule_eq_multiPathOptObjective, multiPathOptObjective_bool_one,
      Fintype.sum_bool, hr_t, hr_f, hp_t, hp_f]
    norm_num
  refine ⟨p, q, [], hp, hq, heff1, heff2, ?_⟩
  rw [← blockEfficiency_gbvRule_one, heff1, heff2]
  norm_num

end GBVEfficiencyWitnesses

end Papers.arxiv_2602_16961

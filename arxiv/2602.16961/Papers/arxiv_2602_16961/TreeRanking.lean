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
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2602_16961.Autoregressive
public import Papers.arxiv_2602_16961.SkewedDraft
public import Papers.arxiv_2602_16961.SubmodularGreedy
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
# Greedy Path Rankings, Tree-Based Lexicographic Orders, and Prefix Marginal Formulas

This module formalizes greedy path selection rules under global linear orderings on length-`L`
token paths, their polymatroid characterization, tree-based lexicographic path rankings induced by
local token keys or real-valued scores, the closed-form prefix marginal formula for tree-based
greedy skewed draft distributions, tie-broken likelihood-ratio keys, on-path invariance, and
counterexamples when untied likelihood ratios are non-injective, under standard Lean axioms.

## Main declarations

* `greedyPathSelection`, `toReal_skewedDraft_greedyPathSelection`,
  `skewedDraft_greedyPathSelection_one`, `skewedDraft_greedyPathSelection_div_le_div`,
  `skewedDraft_greedyPathSelection_mem_polymatroid`,
  `skewedDraft_greedyPathSelection_eq_greedyVec`,
  `skewedDraft_greedyPathSelection_edmonds_optimal`:
  greedy path selection along a global ranking `ord : LinearOrder (Fin L → V)`, closed-form path
  probabilities, ratio monotonicity, and the reversed-order Edmonds polymatroid identity.
* `treeKeyTuple`, `treeKeyTuple_injective`, `treeLinearOrder`, `IsInjectiveTreeScore`,
  `IsOnPathTreeScore`, `treeScoreTuple`, `treeScoreLinearOrder`:
  lexicographic global path rankings induced by injective local scoring keys and real-valued
  on-path tree scores.
* `prefixBoundedAt`, `treeLowerMass`, `treeLowerMass_snoc`, `treeGreedyPrefixFormula`,
  `skewedPrefixMass_greedy_treeLinearOrder_eq`, `skewedPrefixMass_greedy_treeScore_eq`:
  cumulative lower-sibling draft mass, one-step prefix recurrence, and the exact closed-form
  prefix marginal identity for tree-based greedy skewed draft distributions.
* `likelihoodRatio`, `gbvLocalKey`, `gbvLocalKey_injective`, `gbvLinearOrder`,
  `treeGreedyPrefixFormula_gbvLocalKey_eq_of_injective`,
  `greedyPathSelection_gbvLinearOrder_onPathAgree`,
  `treeGreedyPrefixFormula_gbvLocalKey_pathPrefix_congr`,
  `treeGreedyPrefixFormula_gbvLocalKey_snoc_pathPrefix_congr`:
  lexicographically tie-broken likelihood-ratio keys, agreement with untied likelihood ratios
  under injectivity, and on-path invariance across draft blocks and one-step prefix extensions.
* `exists_uniform_likelihoodRatio_tie_failure`,
  `exists_noninjective_likelihoodRatio_tie_failure`:
  explicit full-support genuine-carrier counterexamples showing that when local likelihood ratios
  tie, the untied strict-inequality prefix formula fails to normalize to `1`.

## Source correspondence

Formalizes greedy path selection, the closed-form skewed draft mass and likelihood-ratio
monotonicity, the polymatroid greedy connection, tree-based path rankings, local
likelihood-ratio scoring, and
the closed-form greedy prefix marginal identity of Thomas,
Hidary, and Pal, "Greedy Multi-Path Block Verification for Faster Decoding in Speculative
Sampling" (`arXiv:2602.16961v2`).

## Formalization Notes

* **Non-injectivity of local likelihood-ratio scores (`arXiv:2602.16961v2`, local likelihood-ratio
  scoring and `\label{eqn:compute-greedy-q}`):** Tree-based path rankings require each local
  scoring map `π_{a_{1:i}} : V → ℝ` to be injective, and the greedy algorithm sets
  `π_{a_{1:i}}(x) = p(x | a_{1:i}) / q(x | a_{1:i})` without specifying tie-breaking when two
  tokens share the same ratio (for instance when `p = q` or on tied token pairs with `p ≠ q`).
  When ties occur, the untied strict-inequality formula `\label{eqn:compute-greedy-q}` omits tied
  siblings and fails to sum to `1`, as witnessed on `Bool` (`p = q`, `L = 1`, `K = 2`, total mass
  `1 / 2`) by `exists_uniform_likelihoodRatio_tie_failure` and on `Fin 3` (`p ≠ q`, `L = 1`,
  `K = 2`, total mass `7 / 9`) by `exists_noninjective_likelihoodRatio_tie_failure`. Breaking
  ratio ties lexicographically by token (`gbvLocalKey`) restores unconditional injectivity
  (`gbvLocalKey_injective`) while matching the untied formula whenever `likelihoodRatio` is
  injective (`treeGreedyPrefixFormula_gbvLocalKey_eq_of_injective`).
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section GreedyPathSelection

/-- Deterministic path selection rule choosing the highest-ranked candidate path in
`X : Fin K → (Fin L → V)` under a global linear order `ord`, breaking ties among equal paths by
smallest candidate index in `Fin K`. -/
noncomputable def greedyPathSelection {V : Type*} {L : ℕ}
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K) :
    PathSelectionRule V L K :=
  @greedySelectPMF (Fin L → V) ord K hK

/-- Definitional formula for `greedyPathSelection`. -/
theorem greedyPathSelection_def {V : Type*} {L : ℕ}
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K) :
    greedyPathSelection ord K hK = @greedySelectPMF (Fin L → V) ord K hK := by
  rfl

/-- Pointwise evaluation of `greedyPathSelection` on a candidate tuple `X`. -/
@[simp, grind =]
theorem greedyPathSelection_apply {V : Type*} {L : ℕ}
    (ord : LinearOrder (Fin L → V)) (K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → (Fin L → V)) :
    greedyPathSelection ord K hK X =
      PMF.pure (@greedySelectRule (Fin L → V) ord K hK X) := by
  rfl

/-- If two linear orders agree on all pairwise comparisons among the entries of `X`, then
`greedySelectRule` selects the exact same index under both orders. -/
theorem greedySelectRule_congr_of_le_iff {Ω : Type*}
    (ord₁ ord₂ : LinearOrder Ω) {K : ℕ} (hK : 1 ≤ K) (X : Fin K → Ω)
    (hcmp : ∀ i j : Fin K, ord₁.le (X i) (X j) ↔ ord₂.le (X i) (X j)) :
    @greedySelectRule Ω ord₁ K hK X = @greedySelectRule Ω ord₂ K hK X := by
  let k₁ : Fin K := @greedySelectRule Ω ord₁ K hK X
  let k₂ : Fin K := @greedySelectRule Ω ord₂ K hK X
  have h₂₁ : ord₂.le (X k₂) (X k₁) :=
    (hcmp k₂ k₁).mp (@le_apply_greedySelectRule Ω ord₁ K hK X k₂)
  have h₁₂ : ord₂.le (X k₁) (X k₂) :=
    @le_apply_greedySelectRule Ω ord₂ K hK X k₁
  have hXeq : X k₁ = X k₂ := @le_antisymm Ω ord₂.toPartialOrder _ _ h₁₂ h₂₁
  have hk₁₂ : k₁ ≤ k₂ :=
    @greedySelectRule_le_of_eq Ω ord₁ K hK X k₂ hXeq.symm
  have hk₂₁ : k₂ ≤ k₁ :=
    @greedySelectRule_le_of_eq Ω ord₂ K hK X k₁ hXeq
  exact le_antisymm hk₁₂ hk₂₁

/-- Congruence of `greedyPathSelection` when two global path orders agree on `X`. -/
theorem greedyPathSelection_congr_of_le_iff {V : Type*} {L : ℕ}
    (ord₁ ord₂ : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K)
    (X : Fin K → (Fin L → V))
    (hcmp : ∀ i j : Fin K, ord₁.le (X i) (X j) ↔ ord₂.le (X i) (X j)) :
    greedyPathSelection ord₁ K hK X = greedyPathSelection ord₂ K hK X := by
  rw [greedyPathSelection_apply, greedyPathSelection_apply,
    greedySelectRule_congr_of_le_iff ord₁ ord₂ hK X hcmp]

/-- Expressing `skewedDraft` under `greedyPathSelection` as the pushforward of `iidPaths` along
`X ↦ X (greedySelectRule K hK X)`. -/
theorem skewedDraft_greedyPathSelection_eq_map {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K) :
    skewedDraft q c L K (greedyPathSelection ord K hK) =
      (iidPaths q c L K).map
        (fun X ↦ X (@greedySelectRule (Fin L → V) ord K hK X)) := by
  rw [skewedDraft_def]
  simp_rw [greedyPathSelection_apply, PMF.pure_map]
  rfl

/-- Under `greedyPathSelection ord K hK`, the skewed draft probability of any path `P` equals
`greedySkewedMass` with respect to `ord` and base weights `Q ↦ (arDist q c L Q).toReal`. -/
theorem toReal_skewedDraft_greedyPathSelection {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K) (P : Fin L → V) :
    (skewedDraft q c L K (greedyPathSelection ord K hK) P).toReal =
      @greedySkewedMass (Fin L → V) _ ord (fun Q ↦ (arDist q c L Q).toReal) K P := by
  let _ : LinearOrder (Fin L → V) := ord
  rw [skewedDraft_greedyPathSelection_eq_map]
  exact greedySelect_induced_dist_of_eq (arDist q c L) K hK (iidPaths q c L K)
    (iidPaths_apply q c L K) P

/-- Difference-of-powers cumulative formula for the skewed draft probability of `P` under
`greedyPathSelection`. -/
theorem toReal_skewedDraft_greedyPathSelection_eq_sub {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K) (P : Fin L → V) :
    (skewedDraft q c L K (greedyPathSelection ord K hK) P).toReal =
      (let _ : LinearOrder (Fin L → V) := ord
       (∑ Q : Fin L → V with Q ≤ P, (arDist q c L Q).toReal) ^ K -
         (∑ Q : Fin L → V with Q < P, (arDist q c L Q).toReal) ^ K) := by
  rw [toReal_skewedDraft_greedyPathSelection]
  rfl

/-- With a single candidate draft path (`K = 1`), `greedyPathSelection` leaves `arDist q c L`
unchanged. -/
@[simp]
theorem skewedDraft_greedyPathSelection_one {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) :
    skewedDraft q c L 1 (greedyPathSelection ord 1 le_rfl) = arDist q c L :=
  skewedDraft_one q c L (greedyPathSelection ord 1 le_rfl)

/-- Cross-multiplied ratio monotonicity of `skewedDraft` relative to `arDist` along `ord`. -/
theorem skewedDraft_greedyPathSelection_ratio_mul_le {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K)
    {P₁ P₂ : Fin L → V} (hP : ord.le P₁ P₂) :
    (skewedDraft q c L K (greedyPathSelection ord K hK) P₁).toReal *
        (arDist q c L P₂).toReal ≤
      (skewedDraft q c L K (greedyPathSelection ord K hK) P₂).toReal *
        (arDist q c L P₁).toReal := by
  let _ : LinearOrder (Fin L → V) := ord
  rw [toReal_skewedDraft_greedyPathSelection, toReal_skewedDraft_greedyPathSelection]
  exact greedySkewedMass_ratio_mul_le (fun _ ↦ ENNReal.toReal_nonneg) hK hP

/-- Monotonicity of the skewed-to-base ratio
`(skewedDraft ... P).toReal / (arDist q c L P).toReal` along the global path ordering `ord`. -/
theorem skewedDraft_greedyPathSelection_div_le_div {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K)
    {P₁ P₂ : Fin L → V} (hP : ord.le P₁ P₂)
    (hq₂ : 0 < (arDist q c L P₂).toReal) :
    (skewedDraft q c L K (greedyPathSelection ord K hK) P₁).toReal /
        (arDist q c L P₁).toReal ≤
      (skewedDraft q c L K (greedyPathSelection ord K hK) P₂).toReal /
        (arDist q c L P₂).toReal := by
  let _ : LinearOrder (Fin L → V) := ord
  rw [toReal_skewedDraft_greedyPathSelection, toReal_skewedDraft_greedyPathSelection]
  exact greedySkewedMass_div_le_div (fun _ ↦ ENNReal.toReal_nonneg) hK hP hq₂

/-- The real probability vector of `skewedDraft` under `greedyPathSelection` belongs to the
polymatroid of `powerComplementFn (fun P ↦ (arDist q c L P).toReal) K`. -/
theorem skewedDraft_greedyPathSelection_mem_polymatroid {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K) :
    (fun P ↦ (skewedDraft q c L K (greedyPathSelection ord K hK) P).toReal) ∈
      polymatroid (powerComplementFn (fun P ↦ (arDist q c L P).toReal) K) := by
  let _ : LinearOrder (Fin L → V) := ord
  have heq :
      (fun P ↦ (skewedDraft q c L K (greedyPathSelection ord K hK) P).toReal) =
        greedySkewedMass (fun P ↦ (arDist q c L P).toReal) K :=
    funext (toReal_skewedDraft_greedyPathSelection q c L ord hK)
  rw [heq]
  exact greedySkewedMass_mem_polymatroid
    (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one (arDist q c L)) hK

/-- For any antitone enumeration `σ : Fin M ≃ (Fin L → V)` with respect to `ord` (reversing the
global path ranking), `skewedDraft` under `greedyPathSelection ord K hK` coincides pointwise with
Edmonds' polymatroid greedy vector `greedyVec (powerComplementFn ...) σ`. -/
theorem skewedDraft_greedyPathSelection_eq_greedyVec {V : Type*} [Fintype V] [DecidableEq V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K)
    {M : ℕ} (σ : Fin M ≃ (Fin L → V))
    (hσ : @Antitone (Fin M) (Fin L → V) _ ord.toPreorder σ) (P : Fin L → V) :
    (skewedDraft q c L K (greedyPathSelection ord K hK) P).toReal =
      greedyVec (powerComplementFn (fun Q ↦ (arDist q c L Q).toReal) K) σ P := by
  let _ : LinearOrder (Fin L → V) := ord
  rw [toReal_skewedDraft_greedyPathSelection]
  exact greedySkewedMass_eq_greedyVec (fun Q ↦ (arDist q c L Q).toReal)
    (PMF.sum_toReal_eq_one (arDist q c L)) hK σ hσ P

/-- Among all realizable `K`-path skewed draft distributions `r`, `greedyPathSelection ord K hK`
maximizes the expected value of any nonnegative `ord`-monotone path weight `w`. -/
theorem skewedDraft_greedyPathSelection_edmonds_optimal {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L : ℕ)
    (ord : LinearOrder (Fin L → V)) {K : ℕ} (hK : 1 ≤ K)
    {w : (Fin L → V) → ℝ} (hw0 : ∀ P, 0 ≤ w P)
    (hw : @Monotone (Fin L → V) ℝ ord.toPreorder _ w)
    {r : PMF (Fin L → V)} (hr : IsRealizableSkewedDraft q c L K r) :
    ∑ P : Fin L → V, w P * (r P).toReal ≤
      ∑ P : Fin L → V,
        w P * (skewedDraft q c L K (greedyPathSelection ord K hK) P).toReal := by
  let _ : LinearOrder (Fin L → V) := ord
  have hr_sub := (isRealizableSkewedDraft_iff_subset q c L hK r).mp hr
  have hr_poly :
      (fun P ↦ (r P).toReal) ∈
        polymatroid (powerComplementFn (fun P ↦ (arDist q c L P).toReal) K) := by
    rw [mem_polymatroid_iff]
    exact ⟨fun _ ↦ ENNReal.toReal_nonneg, fun S ↦ by simpa using hr_sub S⟩
  have hopt := greedySkewedMass_edmonds_optimal
    (q := fun P ↦ (arDist q c L P).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one (arDist q c L)) hK
    hw0 hw (fun P ↦ (r P).toReal) hr_poly
  simpa only [toReal_skewedDraft_greedyPathSelection] using hopt

end GreedyPathSelection

section TreeBasedRankings

/-- Lexicographic key tuple `O(P) = (κ (P_{1:j}) (P_{j+1}))_{j < L}` assigned to a path
`P : Fin L → V` by a local prefix-indexed key `κ : BoundedSeq V L → V → α`. -/
def treeKeyTuple {V α : Type*} {L : ℕ}
    (κ : BoundedSeq V L → V → α) (P : Fin L → V) : Lex (Fin L → α) :=
  toLex (fun j : Fin L ↦ κ (pathPrefix P j.castSucc) (P j))

/-- Definitional formula for `treeKeyTuple`. -/
theorem treeKeyTuple_def {V α : Type*} {L : ℕ}
    (κ : BoundedSeq V L → V → α) :
    treeKeyTuple κ = fun P : Fin L → V ↦
      toLex (fun j : Fin L ↦ κ (pathPrefix P j.castSucc) (P j)) := by
  rfl

/-- Coordinatewise evaluation of `treeKeyTuple κ P`. -/
@[simp, grind =]
theorem treeKeyTuple_apply {V α : Type*} {L : ℕ}
    (κ : BoundedSeq V L → V → α) (P : Fin L → V) (j : Fin L) :
    treeKeyTuple κ P j = κ (pathPrefix P j.castSucc) (P j) := by
  rfl

/-- Coordinatewise evaluation of `ofLex (treeKeyTuple κ P)`. -/
theorem ofLex_treeKeyTuple_apply {V α : Type*} {L : ℕ}
    (κ : BoundedSeq V L → V → α) (P : Fin L → V) (j : Fin L) :
    ofLex (treeKeyTuple κ P) j = κ (pathPrefix P j.castSucc) (P j) := by
  rfl

private lemma pathPrefix_castSucc_eq_of_eq_before {V : Type*} {L : ℕ}
    {P Q : Fin L → V} (j : Fin L)
    (hPQ : ∀ r : Fin j.1, P ⟨r.1, lt_trans r.2 j.2⟩ = Q ⟨r.1, lt_trans r.2 j.2⟩) :
    pathPrefix P j.castSucc = pathPrefix Q j.castSucc := by
  rw [boundedSeq_eq_iff]
  refine ⟨rfl, fun r ↦ ?_⟩
  exact hPQ r

private lemma eq_before_of_treeKeyTuple_eq_before {V α : Type*} {L : ℕ}
    {κ : BoundedSeq V L → V → α}
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    {P Q : Fin L → V} {n : ℕ} (hn : n ≤ L)
    (heq : ∀ j : Fin L, j.1 < n → ofLex (treeKeyTuple κ P) j = ofLex (treeKeyTuple κ Q) j) :
    ∀ m : ℕ, (hm : m < n) →
      P ⟨m, Nat.lt_of_lt_of_le hm hn⟩ = Q ⟨m, Nat.lt_of_lt_of_le hm hn⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      let j : Fin L := ⟨m, Nat.lt_of_lt_of_le hm hn⟩
      have hpref : pathPrefix P j.castSucc = pathPrefix Q j.castSucc :=
        pathPrefix_castSucc_eq_of_eq_before j fun r ↦ ih r.1 r.2 (Nat.lt_trans r.2 hm)
      have hj := heq j hm
      rw [ofLex_treeKeyTuple_apply, ofLex_treeKeyTuple_apply, hpref] at hj
      exact hκ (pathPrefix Q j.castSucc) hj

/-- If `κ u : V → α` is injective at every prefix `u : BoundedSeq V L`, then `treeKeyTuple κ` is
injective on `Fin L → V`. -/
theorem treeKeyTuple_injective {V α : Type*} {L : ℕ}
    (κ : BoundedSeq V L → V → α)
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u)) :
    Function.Injective (treeKeyTuple κ) := by
  intro P Q hPQ
  have hcoord : ∀ j : Fin L, ofLex (treeKeyTuple κ P) j = ofLex (treeKeyTuple κ Q) j :=
    fun j ↦ congrFun (congrArg ofLex hPQ) j
  have hall := eq_before_of_treeKeyTuple_eq_before hκ le_rfl (fun j _ ↦ hcoord j)
  ext j
  exact hall j.1 j.2

/-- Tree-based global linear order on `Fin L → V` induced by lifting the lexicographic order on
`Lex (Fin L → α)` along `treeKeyTuple κ` for an injective local key `κ`. -/
@[instance_reducible]
noncomputable def treeLinearOrder {V α : Type*} [LinearOrder α] {L : ℕ}
    (κ : BoundedSeq V L → V → α)
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u)) :
    LinearOrder (Fin L → V) :=
  LinearOrder.lift' (treeKeyTuple κ) (treeKeyTuple_injective κ hκ)

/-- Definitional formula for `treeLinearOrder`. -/
theorem treeLinearOrder_def {V α : Type*} [LinearOrder α] {L : ℕ}
    (κ : BoundedSeq V L → V → α)
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u)) :
    treeLinearOrder κ hκ =
      LinearOrder.lift' (treeKeyTuple κ) (treeKeyTuple_injective κ hκ) := by
  rfl

/-- Characterization of `(treeLinearOrder κ hκ).le` via `treeKeyTuple`. -/
theorem treeLinearOrder_le_iff {V α : Type*} [LinearOrder α] {L : ℕ}
    (κ : BoundedSeq V L → V → α)
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (P Q : Fin L → V) :
    (treeLinearOrder κ hκ).le P Q ↔ treeKeyTuple κ P ≤ treeKeyTuple κ Q := by
  rfl

/-- Characterization of `(treeLinearOrder κ hκ).lt` via `treeKeyTuple`. -/
theorem treeLinearOrder_lt_iff {V α : Type*} [LinearOrder α] {L : ℕ}
    (κ : BoundedSeq V L → V → α)
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (P Q : Fin L → V) :
    (treeLinearOrder κ hκ).lt P Q ↔ treeKeyTuple κ P < treeKeyTuple κ Q := by
  rfl

/-- First-divergence characterization of strict inequality under `treeLinearOrder κ hκ`. -/
theorem treeLinearOrder_lt_iff_exists {V α : Type*} [LinearOrder α] {L : ℕ}
    (κ : BoundedSeq V L → V → α)
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    (P Q : Fin L → V) :
    (treeLinearOrder κ hκ).lt P Q ↔
      ∃ j : Fin L, (∀ m : Fin L, m < j → P m = Q m) ∧
        κ (pathPrefix P j.castSucc) (P j) < κ (pathPrefix P j.castSucc) (Q j) := by
  rw [treeLinearOrder_lt_iff]
  change Pi.Lex (· < ·) (· < ·) (ofLex (treeKeyTuple κ P)) (ofLex (treeKeyTuple κ Q)) ↔ _
  constructor
  · rintro ⟨j, hprev, hjlt⟩
    have hPQ : ∀ m : Fin L, m < j → P m = Q m := by
      intro m hm
      exact eq_before_of_treeKeyTuple_eq_before hκ (Nat.le_of_lt j.2)
        (fun r hr ↦ hprev r (Fin.lt_def.mpr hr)) m.1 (Fin.lt_def.mp hm)
    have hpref : pathPrefix P j.castSucc = pathPrefix Q j.castSucc :=
      pathPrefix_castSucc_eq_of_eq_before j fun r ↦
        hPQ ⟨r.1, lt_trans r.2 j.2⟩ (Fin.lt_def.mpr r.2)
    rw [ofLex_treeKeyTuple_apply, ofLex_treeKeyTuple_apply, ← hpref] at hjlt
    exact ⟨j, hPQ, hjlt⟩
  · rintro ⟨j, hPQ, hjlt⟩
    refine ⟨j, fun m hm ↦ ?_, ?_⟩
    · have hpref : pathPrefix P m.castSucc = pathPrefix Q m.castSucc :=
        pathPrefix_castSucc_eq_of_eq_before m fun r ↦
          hPQ ⟨r.1, lt_trans r.2 m.2⟩ (Fin.lt_def.mpr (lt_trans r.2 (Fin.lt_def.mp hm)))
      rw [ofLex_treeKeyTuple_apply, ofLex_treeKeyTuple_apply, hpref, hPQ m hm]
    · have hpref : pathPrefix P j.castSucc = pathPrefix Q j.castSucc :=
        pathPrefix_castSucc_eq_of_eq_before j fun r ↦
          hPQ ⟨r.1, lt_trans r.2 j.2⟩ (Fin.lt_def.mpr r.2)
      rw [ofLex_treeKeyTuple_apply, ofLex_treeKeyTuple_apply, ← hpref]
      exact hjlt

/-- If two injective local keys `κ₁` and `κ₂` agree along every prefix-token step of `X k` for
`k : Fin K`, then `greedyPathSelection` under their tree linear orders agrees at `X`. -/
theorem greedyPathSelection_treeLinearOrder_congr {V α : Type*} [LinearOrder α] {L : ℕ}
    (κ₁ κ₂ : BoundedSeq V L → V → α)
    (hκ₁ : ∀ u : BoundedSeq V L, Function.Injective (κ₁ u))
    (hκ₂ : ∀ u : BoundedSeq V L, Function.Injective (κ₂ u))
    {K : ℕ} (hK : 1 ≤ K) (X : Fin K → (Fin L → V))
    (hag : ∀ (k : Fin K) (j : Fin L),
      κ₁ (pathPrefix (X k) j.castSucc) (X k j) =
        κ₂ (pathPrefix (X k) j.castSucc) (X k j)) :
    greedyPathSelection (treeLinearOrder κ₁ hκ₁) K hK X =
      greedyPathSelection (treeLinearOrder κ₂ hκ₂) K hK X := by
  refine greedyPathSelection_congr_of_le_iff _ _ hK X fun k₁ k₂ ↦ ?_
  have ht₁ : treeKeyTuple κ₁ (X k₁) = treeKeyTuple κ₂ (X k₁) := by
    rw [← ofLex_inj]
    ext j
    exact hag k₁ j
  have ht₂ : treeKeyTuple κ₁ (X k₂) = treeKeyTuple κ₂ (X k₂) := by
    rw [← ofLex_inj]
    ext j
    exact hag k₂ j
  rw [treeLinearOrder_le_iff, treeLinearOrder_le_iff, ht₁, ht₂]

/-- Injectivity of a real-valued local tree score `π : BoundedSeq V L → V → ℝ` at every prefix. -/
def IsInjectiveTreeScore {V : Type*} {L : ℕ} (π : BoundedSeq V L → V → ℝ) : Prop :=
  ∀ u : BoundedSeq V L, Function.Injective (π u)

/-- Definitional formula for `IsInjectiveTreeScore`. -/
theorem isInjectiveTreeScore_def {V : Type*} {L : ℕ} (π : BoundedSeq V L → V → ℝ) :
    IsInjectiveTreeScore π ↔ ∀ u : BoundedSeq V L, Function.Injective (π u) := by
  rfl

/-- Characterization of `IsInjectiveTreeScore`. -/
@[simp, grind =]
theorem isInjectiveTreeScore_iff {V : Type*} {L : ℕ} (π : BoundedSeq V L → V → ℝ) :
    IsInjectiveTreeScore π ↔ ∀ u : BoundedSeq V L, Function.Injective (π u) := by
  rfl

/-- On-path locality of a family of real-valued tree scores parameterized by target model `p`,
draft model `q`, and context `c`: at any prefix `u : BoundedSeq V L`, `π p q c u` depends on `p`
and `q` only through `p (c ++ List.ofFn u.2)` and `q (c ++ List.ofFn u.2)`. -/
def IsOnPathTreeScore {V : Type*} {L : ℕ}
    (π : (List V → PMF V) → (List V → PMF V) → List V → BoundedSeq V L → V → ℝ) : Prop :=
  ∀ (p p' q q' : List V → PMF V) (c : List V) (u : BoundedSeq V L),
    p (c ++ List.ofFn u.2) = p' (c ++ List.ofFn u.2) →
    q (c ++ List.ofFn u.2) = q' (c ++ List.ofFn u.2) →
    π p q c u = π p' q' c u

/-- Definitional formula for `IsOnPathTreeScore`. -/
theorem isOnPathTreeScore_def {V : Type*} {L : ℕ}
    (π : (List V → PMF V) → (List V → PMF V) → List V → BoundedSeq V L → V → ℝ) :
    IsOnPathTreeScore π ↔
      ∀ (p p' q q' : List V → PMF V) (c : List V) (u : BoundedSeq V L),
        p (c ++ List.ofFn u.2) = p' (c ++ List.ofFn u.2) →
        q (c ++ List.ofFn u.2) = q' (c ++ List.ofFn u.2) →
        π p q c u = π p' q' c u := by
  rfl

/-- Characterization of `IsOnPathTreeScore`. -/
@[simp, grind =]
theorem isOnPathTreeScore_iff {V : Type*} {L : ℕ}
    (π : (List V → PMF V) → (List V → PMF V) → List V → BoundedSeq V L → V → ℝ) :
    IsOnPathTreeScore π ↔
      ∀ (p p' q q' : List V → PMF V) (c : List V) (u : BoundedSeq V L),
        p (c ++ List.ofFn u.2) = p' (c ++ List.ofFn u.2) →
        q (c ++ List.ofFn u.2) = q' (c ++ List.ofFn u.2) →
        π p q c u = π p' q' c u := by
  rfl

/-- Real-valued score tuple `O(P) = (π (P_{1:j}) (P_{j+1}))_{j < L}` in `Lex (Fin L → ℝ)`. -/
def treeScoreTuple {V : Type*} {L : ℕ}
    (π : BoundedSeq V L → V → ℝ) (P : Fin L → V) : Lex (Fin L → ℝ) :=
  treeKeyTuple π P

/-- Definitional formula for `treeScoreTuple`. -/
theorem treeScoreTuple_def {V : Type*} {L : ℕ} (π : BoundedSeq V L → V → ℝ) :
    treeScoreTuple π = treeKeyTuple π := by
  rfl

/-- Coordinatewise evaluation of `treeScoreTuple π P`. -/
@[simp, grind =]
theorem treeScoreTuple_apply {V : Type*} {L : ℕ}
    (π : BoundedSeq V L → V → ℝ) (P : Fin L → V) (j : Fin L) :
    treeScoreTuple π P j = π (pathPrefix P j.castSucc) (P j) := by
  rfl

/-- Coordinatewise evaluation of `ofLex (treeScoreTuple π P)`. -/
theorem ofLex_treeScoreTuple_apply {V : Type*} {L : ℕ}
    (π : BoundedSeq V L → V → ℝ) (P : Fin L → V) (j : Fin L) :
    ofLex (treeScoreTuple π P) j = π (pathPrefix P j.castSucc) (P j) := by
  rfl

/-- Injectivity of `treeScoreTuple π` when `IsInjectiveTreeScore π` holds. -/
theorem treeScoreTuple_injective {V : Type*} {L : ℕ}
    {π : BoundedSeq V L → V → ℝ} (hπ : IsInjectiveTreeScore π) :
    Function.Injective (treeScoreTuple π) :=
  treeKeyTuple_injective π ((isInjectiveTreeScore_iff π).mp hπ)

/-- Tree-based linear order on `Fin L → V` induced by an injective real-valued tree score `π`. -/
@[instance_reducible]
noncomputable def treeScoreLinearOrder {V : Type*} {L : ℕ}
    (π : BoundedSeq V L → V → ℝ) (hπ : IsInjectiveTreeScore π) :
    LinearOrder (Fin L → V) :=
  treeLinearOrder π ((isInjectiveTreeScore_iff π).mp hπ)

/-- Definitional formula for `treeScoreLinearOrder`. -/
theorem treeScoreLinearOrder_def {V : Type*} {L : ℕ}
    (π : BoundedSeq V L → V → ℝ) (hπ : IsInjectiveTreeScore π) :
    treeScoreLinearOrder π hπ = treeLinearOrder π ((isInjectiveTreeScore_iff π).mp hπ) := by
  rfl

/-- Characterization of `(treeScoreLinearOrder π hπ).le` via `treeScoreTuple`. -/
theorem treeScoreLinearOrder_le_iff {V : Type*} {L : ℕ}
    (π : BoundedSeq V L → V → ℝ) (hπ : IsInjectiveTreeScore π)
    (P Q : Fin L → V) :
    (treeScoreLinearOrder π hπ).le P Q ↔ treeScoreTuple π P ≤ treeScoreTuple π Q := by
  rfl

/-- Characterization of `(treeScoreLinearOrder π hπ).lt` via `treeScoreTuple`. -/
theorem treeScoreLinearOrder_lt_iff {V : Type*} {L : ℕ}
    (π : BoundedSeq V L → V → ℝ) (hπ : IsInjectiveTreeScore π)
    (P Q : Fin L → V) :
    (treeScoreLinearOrder π hπ).lt P Q ↔ treeScoreTuple π P < treeScoreTuple π Q := by
  rfl

/-- The length-`j` proper prefix of `a : Fin i → V` (`i ≤ L`, `j : Fin i`) viewed as an element
of `BoundedSeq V L`. -/
abbrev prefixBoundedAt {V : Type*} {L i : ℕ} (hi : i ≤ L) (a : Fin i → V) (j : Fin i) :
    BoundedSeq V L :=
  ⟨⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt j.2) hi)⟩,
    fun m : Fin j.1 ↦ a ⟨m.1, lt_trans m.2 j.2⟩⟩

/-- Definitional formula for `prefixBoundedAt`. -/
theorem prefixBoundedAt_def {V : Type*} {L i : ℕ} (hi : i ≤ L) (a : Fin i → V) (j : Fin i) :
    prefixBoundedAt hi a j =
      ⟨⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt j.2) hi)⟩,
        fun m : Fin j.1 ↦ a ⟨m.1, lt_trans m.2 j.2⟩⟩ := by
  rfl

/-- Cumulative draft probability mass of all paths diverging from `a : Fin i → V` (`i ≤ L`) at
some step `j < i` with a strictly smaller local key `κ (a_{1:j}) t < κ (a_{1:j}) (a_{j+1})`. -/
noncomputable def treeLowerMass {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) : ℝ :=
  ∑ j : Fin i,
    (arDist q c j.1 (prefixBoundedAt hi a j).2).toReal *
      ∑ t : V with κ (prefixBoundedAt hi a j) t < κ (prefixBoundedAt hi a j) (a j),
        (q (c ++ List.ofFn (prefixBoundedAt hi a j).2) t).toReal

/-- Definitional formula for `treeLowerMass`. -/
theorem treeLowerMass_def {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) :
    treeLowerMass q c κ hi = fun a : Fin i → V ↦
      ∑ j : Fin i,
        (arDist q c j.1 (prefixBoundedAt hi a j).2).toReal *
          ∑ t : V with κ (prefixBoundedAt hi a j) t < κ (prefixBoundedAt hi a j) (a j),
            (q (c ++ List.ofFn (prefixBoundedAt hi a j).2) t).toReal := by
  rfl

/-- Pointwise evaluation of `treeLowerMass`. -/
@[simp, grind =]
theorem treeLowerMass_apply {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    treeLowerMass q c κ hi a =
      ∑ j : Fin i,
        (arDist q c j.1 (prefixBoundedAt hi a j).2).toReal *
          ∑ t : V with κ (prefixBoundedAt hi a j) t < κ (prefixBoundedAt hi a j) (a j),
            (q (c ++ List.ofFn (prefixBoundedAt hi a j).2) t).toReal := by
  rfl

/-- Nonnegativity of `treeLowerMass`. -/
theorem treeLowerMass_nonneg {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    0 ≤ treeLowerMass q c κ hi a := by
  rw [treeLowerMass_apply]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- At the empty prefix (`i = 0`), `treeLowerMass` vanishes. -/
theorem treeLowerMass_zero {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L : ℕ} (κ : BoundedSeq V L → V → α)
    (h0 : 0 ≤ L) (a : Fin 0 → V) :
    treeLowerMass q c κ h0 a = 0 := by
  rw [treeLowerMass_apply]
  simp

/-- One-step prefix recurrence for `treeLowerMass` at `Fin.snoc b x`, isolating the shared prefix
term `treeLowerMass q c κ (Nat.le_of_lt hlt) b` and the single final-step sibling sum over `V`. -/
theorem treeLowerMass_snoc {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L i : ℕ} (κ : BoundedSeq V L → V → α)
    (hlt : i < L) (b : Fin i → V) (x : V) :
    treeLowerMass q c κ (Nat.succ_le_of_lt hlt) (Fin.snoc b x) =
      treeLowerMass q c κ (Nat.le_of_lt hlt) b +
        (arDist q c i b).toReal *
          ∑ t : V with κ ⟨⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩, b⟩ t <
              κ ⟨⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩, b⟩ x,
            (q (c ++ List.ofFn b) t).toReal := by
  rw [treeLowerMass_apply, treeLowerMass_apply, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfn :
        (fun m : Fin j.1 ↦ Fin.snoc (α := fun _ ↦ V) b x ⟨m.1, lt_trans m.2 j.castSucc.2⟩) =
          fun m : Fin j.1 ↦ b ⟨m.1, lt_trans m.2 j.2⟩ := by
      ext m
      exact @Fin.snoc_castSucc i (fun _ ↦ V) x b ⟨m.1, lt_trans m.2 j.2⟩
    have hpref :
        prefixBoundedAt (Nat.succ_le_of_lt hlt) (Fin.snoc b x) j.castSucc =
          prefixBoundedAt (Nat.le_of_lt hlt) b j := by
      rw [boundedSeq_eq_iff]
      exact ⟨rfl, fun m ↦ @Fin.snoc_castSucc i (fun _ ↦ V) x b ⟨m.1, lt_trans m.2 j.2⟩⟩
    have hval : Fin.snoc (α := fun _ ↦ V) b x j.castSucc = b j :=
      @Fin.snoc_castSucc i (fun _ ↦ V) x b j
    simp only [Fin.val_castSucc, hpref, hval, hfn]
  · have hlast_fn :
        (fun m : Fin i ↦ Fin.snoc (α := fun _ ↦ V) b x ⟨m.1, lt_trans m.2 (Fin.last i).2⟩) =
          b := by
      ext m
      exact @Fin.snoc_castSucc i (fun _ ↦ V) x b m
    have hlast_pref :
        prefixBoundedAt (Nat.succ_le_of_lt hlt) (Fin.snoc b x) (Fin.last i) =
          ⟨⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩, b⟩ := by
      rw [boundedSeq_eq_iff]
      exact ⟨rfl, fun m ↦ @Fin.snoc_castSucc i (fun _ ↦ V) x b m⟩
    have hlast_val : Fin.snoc (α := fun _ ↦ V) b x (Fin.last i) = x :=
      @Fin.snoc_last i (fun _ ↦ V) x b
    simp only [Fin.val_last, hlast_pref, hlast_val, hlast_fn]

/-- Closed-form prefix marginal expression
`((arDist q c i a).toReal + treeLowerMass q c κ hi a) ^ K - (treeLowerMass q c κ hi a) ^ K`
for `K`-path greedy selection under a local tree key `κ`. -/
noncomputable def treeGreedyPrefixFormula {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) : ℝ :=
  ((arDist q c i a).toReal + treeLowerMass q c κ hi a) ^ K -
    (treeLowerMass q c κ hi a) ^ K

/-- Definitional formula for `treeGreedyPrefixFormula`. -/
theorem treeGreedyPrefixFormula_def {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) :
    treeGreedyPrefixFormula q c K κ hi = fun a : Fin i → V ↦
      ((arDist q c i a).toReal + treeLowerMass q c κ hi a) ^ K -
        (treeLowerMass q c κ hi a) ^ K := by
  rfl

/-- Pointwise evaluation of `treeGreedyPrefixFormula`. -/
@[simp, grind =]
theorem treeGreedyPrefixFormula_apply {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) (K : ℕ) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    treeGreedyPrefixFormula q c K κ hi a =
      ((arDist q c i a).toReal + treeLowerMass q c κ hi a) ^ K -
        (treeLowerMass q c κ hi a) ^ K := by
  rfl

/-- At the empty prefix (`i = 0`) for `K ≥ 1`, `treeGreedyPrefixFormula` evaluates to `1`. -/
theorem treeGreedyPrefixFormula_zero {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {K L : ℕ} (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α) (h0 : 0 ≤ L) :
    treeGreedyPrefixFormula q c K κ h0 Fin.elim0 = 1 := by
  rw [treeGreedyPrefixFormula_apply, treeLowerMass_zero, arDist_zero, PMF.pure_apply_self,
    ENNReal.toReal_one, add_zero, one_pow, zero_pow (by omega), sub_zero]

/-- When `K = 1`, `treeGreedyPrefixFormula` simplifies to `(arDist q c i a).toReal`. -/
theorem treeGreedyPrefixFormula_one {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L : ℕ} (κ : BoundedSeq V L → V → α)
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    treeGreedyPrefixFormula q c 1 κ hi a = (arDist q c i a).toReal := by
  rw [treeGreedyPrefixFormula_apply, pow_one, pow_one, add_sub_cancel_right]

private lemma sum_greedySkewedMass_Iio {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (w : Ω → ℝ) {K : ℕ} (hK : 1 ≤ K) (x : Ω) :
    ∑ y : Ω with y < x, greedySkewedMass w K y = (∑ y : Ω with y < x, w y) ^ K := by
  have hfilt : ∀ f : Ω → ℝ,
      (∑ y : Ω with y ≤ x, f y) = (∑ y : Ω with y < x, f y) + f x := by
    intro f
    have hins : Finset.univ.filter (fun y : Ω ↦ y ≤ x) =
        insert x (Finset.univ.filter (fun y : Ω ↦ y < x)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hx : x ∉ Finset.univ.filter (fun y : Ω ↦ y < x) := by simp
    rw [hins, Finset.sum_insert hx, add_comm]
  have hIic := sum_greedySkewedMass_Iic w hK x
  rw [hfilt (greedySkewedMass w K), greedySkewedMass_apply] at hIic
  linarith

/-- **Closed-Form Prefix Marginal Formula for Tree-Based Greedy Selection**: for `K ≥ 1` and any
injective local key `κ : BoundedSeq V L → V → α`, the prefix marginal mass of `a : Fin i → V`
(`i ≤ L`) under `skewedDraft q c L K (greedyPathSelection (treeLinearOrder κ hκ) K hK)` equals
`treeGreedyPrefixFormula q c K κ hi a`. -/
theorem skewedPrefixMass_greedy_treeLinearOrder_eq {V α : Type*} [Fintype V] [LinearOrder α]
    (q : List V → PMF V) (c : List V) {L K : ℕ} (hK : 1 ≤ K)
    (κ : BoundedSeq V L → V → α)
    (hκ : ∀ u : BoundedSeq V L, Function.Injective (κ u))
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    skewedPrefixMass
        (skewedDraft q c L K (greedyPathSelection (treeLinearOrder κ hκ) K hK)) hi a =
      treeGreedyPrefixFormula q c K κ hi a := by
  classical
  let ord : LinearOrder (Fin L → V) := treeLinearOrder κ hκ
  let _ : LinearOrder (Fin L → V) := ord
  let w : (Fin L → V) → ℝ := fun Q ↦ (arDist q c L Q).toReal
  let Ext : Finset (Fin L → V) :=
    Finset.univ.filter (fun Q : Fin L → V ↦
      ∀ m : Fin i, Q ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩ = a m)
  have hLHS :
      skewedPrefixMass (skewedDraft q c L K (greedyPathSelection ord K hK)) hi a =
        ∑ Q ∈ Ext, greedySkewedMass w K Q := by
    rw [skewedPrefixMass_apply]
    exact Finset.sum_congr rfl fun Q _ ↦ toReal_skewedDraft_greedyPathSelection q c L ord hK Q
  rw [hLHS]
  obtain ⟨v₀, _⟩ := (q c).support_nonempty
  let Q₀ : Fin L → V := fun r : Fin L ↦ if hr : r.1 < i then a ⟨r.1, hr⟩ else v₀
  have hExt_ne : Ext.Nonempty := by
    refine ⟨Q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ ?_⟩⟩
    dsimp only [Q₀]
    split_ifs with hr
    · rfl
    · exact absurd m.2 hr
  let LowAt : Fin i → Finset (Fin L → V) := fun j ↦
    Finset.univ.filter (fun Q : Fin L → V ↦
      (∀ m : Fin j.1,
        Q ⟨m.1, Nat.lt_of_lt_of_le (lt_trans m.2 j.2) hi⟩ = a ⟨m.1, lt_trans m.2 j.2⟩) ∧
      κ (prefixBoundedAt hi a j) (Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩) <
        κ (prefixBoundedAt hi a j) (a j))
  let Low : Finset (Fin L → V) := Finset.univ.biUnion LowAt
  have hLowAt_disj : ((Finset.univ : Finset (Fin i)) : Set (Fin i)).PairwiseDisjoint LowAt := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    rw [Finset.mem_filter] at hQ₁ hQ₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq := hQ₂.2.1 ⟨j₁.1, hlt⟩
      have hlt_κ := hQ₁.2.2
      rw [heq] at hlt_κ
      exact lt_irrefl _ hlt_κ
    · have heq := hQ₁.2.1 ⟨j₂.1, hgt⟩
      have hlt_κ := hQ₂.2.2
      rw [heq] at hlt_κ
      exact lt_irrefl _ hlt_κ
  have hExt_mass : ∑ Q ∈ Ext, w Q = (arDist q c i a).toReal :=
    sum_toReal_arDist_prefix q c hi a
  have hLow_mass : ∑ Q ∈ Low, w Q = treeLowerMass q c κ hi a := by
    rw [Finset.sum_biUnion hLowAt_disj, treeLowerMass_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let S_j : Finset V := Finset.univ.filter (fun t : V ↦
      κ (prefixBoundedAt hi a j) t < κ (prefixBoundedAt hi a j) (a j))
    let Fib : V → Finset (Fin L → V) := fun t ↦
      Finset.univ.filter (fun Q : Fin L → V ↦
        (∀ m : Fin j.1,
          Q ⟨m.1, Nat.lt_of_lt_of_le (lt_trans m.2 j.2) hi⟩ = a ⟨m.1, lt_trans m.2 j.2⟩) ∧
        Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩ = t)
    have hLowAt_eq : LowAt j = S_j.biUnion Fib := by
      ext Q
      simp [LowAt, S_j, Fib, and_comm]
    have hFib_disj : (S_j : Set V).PairwiseDisjoint Fib := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Q hQ₁ hQ₂
      exact hne ((Finset.mem_filter.mp hQ₁).2.2.symm.trans (Finset.mem_filter.mp hQ₂).2.2)
    rw [hLowAt_eq, Finset.sum_biUnion hFib_disj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hj_succ : j.1 + 1 ≤ L := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le j.2 hi)
    have hFib_snoc : Fib t = Finset.univ.filter (fun Q : Fin L → V ↦
        ∀ m : Fin (j.1 + 1),
          Q ⟨m.1, Nat.lt_of_lt_of_le m.2 hj_succ⟩ =
            Fin.snoc (α := fun _ ↦ V) (prefixBoundedAt hi a j).2 t m) := by
      ext Q
      simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hlast⟩ m
        refine Fin.lastCases ?_ (fun r ↦ ?_) m
        · simpa only [Fin.val_last, Fin.snoc_last] using hlast
        · simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hm r
      · intro h
        refine ⟨fun r ↦ ?_, ?_⟩
        · simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using h r.castSucc
        · simpa only [Fin.val_last, Fin.snoc_last] using h (Fin.last j.1)
    rw [hFib_snoc]
    have hpref_sum := sum_toReal_arDist_prefix q c hj_succ
      (Fin.snoc (α := fun _ ↦ V) (prefixBoundedAt hi a j).2 t)
    rw [arDist_snoc, ENNReal.toReal_mul] at hpref_sum
    exact hpref_sum
  have hLow_lt_Ext : ∀ {Q₁ Q₂ : Fin L → V}, Q₁ ∈ Low → Q₂ ∈ Ext → Q₁ < Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂
    obtain ⟨j, _, hjQ₁⟩ := Finset.mem_biUnion.mp hQ₁
    rw [Finset.mem_filter] at hjQ₁ hQ₂
    let j' : Fin L := ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩
    rw [show (Q₁ < Q₂) ↔ (treeLinearOrder κ hκ).lt Q₁ Q₂ from Iff.rfl,
      treeLinearOrder_lt_iff_exists]
    refine ⟨j', fun m hm ↦ ?_, ?_⟩
    · have hmj : m.1 < j.1 := Fin.lt_def.mp hm
      exact (hjQ₁.2.1 ⟨m.1, hmj⟩).trans (hQ₂.2 ⟨m.1, lt_trans hmj j.2⟩).symm
    · have hpref₁ : pathPrefix Q₁ j'.castSucc = prefixBoundedAt hi a j := by
        rw [boundedSeq_eq_iff]
        exact ⟨rfl, fun m ↦ hjQ₁.2.1 m⟩
      rw [hpref₁, hQ₂.2 j]
      exact hjQ₁.2.2
  have hExt_lt_compl :
      ∀ {Q₁ Q₂ : Fin L → V}, Q₁ ∈ Ext → Q₂ ∉ Ext → Q₂ ∉ Low → Q₁ < Q₂ := by
    intro Q₁ Q₂ hQ₁ hnotExt hnotLow
    rw [Finset.mem_filter] at hQ₁ hnotExt
    have hdiff_ex : ∃ m : Fin i, Q₂ ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩ ≠ a m := by
      by_contra h
      push Not at h
      exact hnotExt ⟨Finset.mem_univ _, h⟩
    let S_diff : Finset (Fin i) :=
      Finset.univ.filter (fun m : Fin i ↦ Q₂ ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩ ≠ a m)
    have hS_ne : S_diff.Nonempty := by
      obtain ⟨m, hm⟩ := hdiff_ex
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    let j : Fin i := S_diff.min' hS_ne
    have hj_mem : j ∈ S_diff := Finset.min'_mem S_diff hS_ne
    have hj_ne : Q₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩ ≠ a j :=
      (Finset.mem_filter.mp hj_mem).2
    have hj_before : ∀ m : Fin j.1,
        Q₂ ⟨m.1, Nat.lt_of_lt_of_le (lt_trans m.2 j.2) hi⟩ = a ⟨m.1, lt_trans m.2 j.2⟩ := by
      intro m
      by_contra hne_m
      have hm_mem : (⟨m.1, lt_trans m.2 j.2⟩ : Fin i) ∈ S_diff :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_m⟩
      have hle_m : j ≤ ⟨m.1, lt_trans m.2 j.2⟩ := Finset.min'_le S_diff _ hm_mem
      exact (not_le_of_gt m.2) (Fin.le_iff_val_le_val.mp hle_m)
    have hκ_ne :
        κ (prefixBoundedAt hi a j) (Q₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩) ≠
          κ (prefixBoundedAt hi a j) (a j) :=
      (hκ (prefixBoundedAt hi a j)).ne hj_ne
    have hκ_gt :
        κ (prefixBoundedAt hi a j) (a j) <
          κ (prefixBoundedAt hi a j) (Q₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩) := by
      rcases lt_or_gt_of_ne hκ_ne with hlt_κ | hgt_κ
      · exfalso
        exact hnotLow (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_before, hlt_κ⟩⟩)
      · exact hgt_κ
    let j' : Fin L := ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩
    rw [show (Q₁ < Q₂) ↔ (treeLinearOrder κ hκ).lt Q₁ Q₂ from Iff.rfl,
      treeLinearOrder_lt_iff_exists]
    refine ⟨j', fun m hm ↦ ?_, ?_⟩
    · have hmj : m.1 < j.1 := Fin.lt_def.mp hm
      exact (hQ₁.2 ⟨m.1, lt_trans hmj j.2⟩).trans (hj_before ⟨m.1, hmj⟩).symm
    · have hpref₁ : pathPrefix Q₁ j'.castSucc = prefixBoundedAt hi a j := by
        rw [boundedSeq_eq_iff]
        exact ⟨rfl, fun m ↦ hQ₁.2 ⟨m.1, lt_trans m.2 j.2⟩⟩
      rw [hpref₁, hQ₁.2 j]
      exact hκ_gt
  have hDisj : Disjoint Low Ext := by
    rw [Finset.disjoint_left]
    intro Q hQL hQE
    exact lt_irrefl Q (hLow_lt_Ext hQL hQE)
  let Q_min : Fin L → V := Ext.min' hExt_ne
  let Q_max : Fin L → V := Ext.max' hExt_ne
  have hQmin_mem : Q_min ∈ Ext := Finset.min'_mem Ext hExt_ne
  have hQmax_mem : Q_max ∈ Ext := Finset.max'_mem Ext hExt_ne
  have hIic_eq : Finset.univ.filter (fun Q : Fin L → V ↦ Q ≤ Q_max) = Low ∪ Ext := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hle
      by_contra hnot
      rw [not_or] at hnot
      exact (not_lt_of_ge hle) (hExt_lt_compl hQmax_mem hnot.2 hnot.1)
    · rintro (hQL | hQE)
      · exact (hLow_lt_Ext hQL hQmax_mem).le
      · exact Finset.le_max' Ext Q hQE
  have hIio_eq : Finset.univ.filter (fun Q : Fin L → V ↦ Q < Q_min) = Low := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hnotL
      by_cases hQE : Q ∈ Ext
      · exact (not_le_of_gt hlt) (Finset.min'_le Ext Q hQE)
      · exact lt_asymm hlt (hExt_lt_compl hQmin_mem hQE hnotL)
    · intro hQL
      exact hLow_lt_Ext hQL hQmin_mem
  have hsdiff : (Low ∪ Ext) \ Low = Ext := Finset.union_sdiff_cancel_left hDisj
  have hsub : Low ⊆ Low ∪ Ext := Finset.subset_union_left
  calc
    ∑ Q ∈ Ext, greedySkewedMass w K Q
      = ∑ Q ∈ (Low ∪ Ext) \ Low, greedySkewedMass w K Q := by rw [hsdiff]
    _ = (∑ Q ∈ Low ∪ Ext, greedySkewedMass w K Q) -
          (∑ Q ∈ Low, greedySkewedMass w K Q) := Finset.sum_sdiff_eq_sub hsub
    _ = (∑ Q : Fin L → V with Q ≤ Q_max, greedySkewedMass w K Q) -
          (∑ Q : Fin L → V with Q < Q_min, greedySkewedMass w K Q) := by rw [hIic_eq, hIio_eq]
    _ = (∑ Q : Fin L → V with Q ≤ Q_max, w Q) ^ K -
          (∑ Q : Fin L → V with Q < Q_min, w Q) ^ K := by
          rw [sum_greedySkewedMass_Iic w hK Q_max, sum_greedySkewedMass_Iio w hK Q_min]
    _ = (∑ Q ∈ Low ∪ Ext, w Q) ^ K - (∑ Q ∈ Low, w Q) ^ K := by rw [hIic_eq, hIio_eq]
    _ = treeGreedyPrefixFormula q c K κ hi a := by
          rw [Finset.sum_union hDisj, add_comm, hExt_mass, hLow_mass,
            treeGreedyPrefixFormula_apply]

/-- Specialization of `skewedPrefixMass_greedy_treeLinearOrder_eq` to an injective real-valued
tree score `π : BoundedSeq V L → V → ℝ`. -/
theorem skewedPrefixMass_greedy_treeScore_eq {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) {L K : ℕ} (hK : 1 ≤ K)
    (π : BoundedSeq V L → V → ℝ) (hπ : IsInjectiveTreeScore π)
    {i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    skewedPrefixMass
        (skewedDraft q c L K (greedyPathSelection (treeScoreLinearOrder π hπ) K hK)) hi a =
      treeGreedyPrefixFormula q c K π hi a :=
  skewedPrefixMass_greedy_treeLinearOrder_eq q c hK π ((isInjectiveTreeScore_iff π).mp hπ) hi a

end TreeBasedRankings

section LikelihoodRatioAndErrata

/-- Local target-to-draft next-token likelihood ratio `p(x | c, u) / q(x | c, u)` at a prefix
`u : BoundedSeq V L`. -/
noncomputable def likelihoodRatio {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) (x : V) : ℝ :=
  (p (c ++ List.ofFn u.2) x).toReal / (q (c ++ List.ofFn u.2) x).toReal

/-- Definitional formula for `likelihoodRatio`. -/
theorem likelihoodRatio_def {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} :
    likelihoodRatio (L := L) p q c = fun (u : BoundedSeq V L) (x : V) ↦
      (p (c ++ List.ofFn u.2) x).toReal / (q (c ++ List.ofFn u.2) x).toReal := by
  rfl

/-- Pointwise evaluation of `likelihoodRatio`. -/
@[simp, grind =]
theorem likelihoodRatio_apply {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) (x : V) :
    likelihoodRatio p q c u x =
      (p (c ++ List.ofFn u.2) x).toReal / (q (c ++ List.ofFn u.2) x).toReal := by
  rfl

/-- Nonnegativity of `likelihoodRatio`. -/
theorem likelihoodRatio_nonneg {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) (x : V) :
    0 ≤ likelihoodRatio p q c u x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `likelihoodRatio` is an on-path local tree score family. -/
theorem isOnPathTreeScore_likelihoodRatio {V : Type*} {L : ℕ} :
    IsOnPathTreeScore (fun (p q : List V → PMF V) (c : List V) ↦
      likelihoodRatio (L := L) p q c) := by
  rw [isOnPathTreeScore_iff]
  intro p p' q q' c u hp hq
  ext x
  rw [likelihoodRatio_apply, likelihoodRatio_apply, hp, hq]

/-- Lexicographically tie-broken local likelihood-ratio key
`toLex (likelihoodRatio p q c u x, x) : ℝ ×ₗ V`. -/
noncomputable def gbvLocalKey {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) (x : V) : ℝ ×ₗ V :=
  toLex (likelihoodRatio p q c u x, x)

/-- Definitional formula for `gbvLocalKey`. -/
theorem gbvLocalKey_def {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} :
    gbvLocalKey (L := L) p q c = fun (u : BoundedSeq V L) (x : V) ↦
      toLex (likelihoodRatio p q c u x, x) := by
  rfl

/-- Unwrapping `ofLex (gbvLocalKey p q c u x)`. -/
@[simp, grind =]
theorem ofLex_gbvLocalKey_apply {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) (x : V) :
    ofLex (gbvLocalKey p q c u x) = (likelihoodRatio p q c u x, x) := by
  rfl

/-- Unconditional injectivity of `gbvLocalKey p q c u` on `V` at every prefix `u`. -/
theorem gbvLocalKey_injective {V : Type*}
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) :
    Function.Injective (gbvLocalKey p q c u) := by
  intro x y hxy
  have hpair := congrArg ofLex hxy
  rw [ofLex_gbvLocalKey_apply, ofLex_gbvLocalKey_apply] at hpair
  exact congrArg Prod.snd hpair

/-- Lexicographic comparison of `gbvLocalKey` values on a linearly ordered vocabulary `V`. -/
theorem gbvLocalKey_lt_iff {V : Type*} [LinearOrder V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) (t x : V) :
    gbvLocalKey p q c u t < gbvLocalKey p q c u x ↔
      likelihoodRatio p q c u t < likelihoodRatio p q c u x ∨
        (likelihoodRatio p q c u t = likelihoodRatio p q c u x ∧ t < x) := by
  rw [Prod.Lex.lt_iff, ofLex_gbvLocalKey_apply, ofLex_gbvLocalKey_apply]

/-- Whenever `likelihoodRatio p q c u t ≠ likelihoodRatio p q c u x`, `gbvLocalKey` compares `t`
and `x` strictly by their likelihood ratios. -/
theorem gbvLocalKey_lt_iff_of_ne {V : Type*} [LinearOrder V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) {t x : V}
    (hne : likelihoodRatio p q c u t ≠ likelihoodRatio p q c u x) :
    gbvLocalKey p q c u t < gbvLocalKey p q c u x ↔
      likelihoodRatio p q c u t < likelihoodRatio p q c u x := by
  rw [gbvLocalKey_lt_iff]
  exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h'.1 hne, Or.inl⟩

/-- When `likelihoodRatio p q c u` is injective on `V`, `gbvLocalKey p q c u` induces the exact
same strict ordering on `V` as `likelihoodRatio p q c u`. -/
theorem gbvLocalKey_lt_iff_of_injective {V : Type*} [LinearOrder V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} {u : BoundedSeq V L}
    (hinj : Function.Injective (likelihoodRatio p q c u)) (t x : V) :
    gbvLocalKey p q c u t < gbvLocalKey p q c u x ↔
      likelihoodRatio p q c u t < likelihoodRatio p q c u x := by
  by_cases htx : t = x
  · subst htx
    simp
  · exact gbvLocalKey_lt_iff_of_ne p q c u (hinj.ne htx)

/-- Canonical tree-based global linear order on `Fin L → V` induced by `gbvLocalKey p q c`. -/
@[instance_reducible]
noncomputable def gbvLinearOrder {V : Type*} [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) : LinearOrder (Fin L → V) :=
  treeLinearOrder (gbvLocalKey p q c) (gbvLocalKey_injective p q c)

/-- Definitional formula for `gbvLinearOrder`. -/
theorem gbvLinearOrder_def {V : Type*} [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    gbvLinearOrder p q c L =
      treeLinearOrder (gbvLocalKey p q c) (gbvLocalKey_injective p q c) := by
  rfl

/-- Under `OnPathAgree` for both `p, p'` and `q, q'` on `X : Fin K → (Fin L → V)`, greedy path
selection with `gbvLinearOrder` chooses the identical candidate distribution. -/
theorem greedyPathSelection_gbvLinearOrder_onPathAgree {V : Type*} [LinearOrder V]
    {p p' q q' : List V → PMF V} {c : List V} {L K : ℕ} (hK : 1 ≤ K)
    {X : Fin K → (Fin L → V)}
    (hp : OnPathAgree p p' c L K X) (hq : OnPathAgree q q' c L K X) :
    greedyPathSelection (gbvLinearOrder p q c L) K hK X =
      greedyPathSelection (gbvLinearOrder p' q' c L) K hK X := by
  have hp' := (onPathAgree_iff p p' c L K X).mp hp
  have hq' := (onPathAgree_iff q q' c L K X).mp hq
  rw [gbvLinearOrder_def, gbvLinearOrder_def]
  refine greedyPathSelection_treeLinearOrder_congr _ _ _ _ hK X fun k j ↦ ?_
  rw [← ofLex_inj, ofLex_gbvLocalKey_apply, ofLex_gbvLocalKey_apply,
    likelihoodRatio_apply, likelihoodRatio_apply, hp' k j.castSucc, hq' k j.castSucc]

/-- When `likelihoodRatio p q c` is injective at every prefix (`IsInjectiveTreeScore`),
`greedyPathSelection` under `gbvLinearOrder` equals `greedyPathSelection` under
`treeScoreLinearOrder (likelihoodRatio p q c)`. -/
theorem greedyPathSelection_gbvLinearOrder_eq_of_injective {V : Type*} [LinearOrder V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (hπ : IsInjectiveTreeScore (L := L) (likelihoodRatio p q c)) :
    greedyPathSelection (gbvLinearOrder p q c L) K hK =
      greedyPathSelection (treeScoreLinearOrder (likelihoodRatio p q c) hπ) K hK := by
  have hπ' := (isInjectiveTreeScore_iff _).mp hπ
  funext X
  refine greedyPathSelection_congr_of_le_iff _ _ hK X fun k₁ k₂ ↦ ?_
  have hlt : ∀ P Q : Fin L → V,
      (gbvLinearOrder p q c L).lt P Q ↔
        (treeScoreLinearOrder (likelihoodRatio p q c) hπ).lt P Q := by
    intro P Q
    rw [gbvLinearOrder_def, treeScoreLinearOrder_def,
      treeLinearOrder_lt_iff_exists, treeLinearOrder_lt_iff_exists]
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    exact gbvLocalKey_lt_iff_of_injective p q c (hπ' _) (P j) (Q j)
  let ord₁ := gbvLinearOrder p q c L
  let ord₂ := treeScoreLinearOrder (likelihoodRatio p q c) hπ
  have hnot₁ : ord₁.le (X k₁) (X k₂) ↔ ¬ ord₁.lt (X k₂) (X k₁) :=
    @not_lt (Fin L → V) ord₁ _ _ |>.symm
  have hnot₂ : ord₂.le (X k₁) (X k₂) ↔ ¬ ord₂.lt (X k₂) (X k₁) :=
    @not_lt (Fin L → V) ord₂ _ _ |>.symm
  rw [hnot₁, hnot₂, hlt]

/-- When `likelihoodRatio p q c` is injective at every proper prefix of `a : Fin i → V`,
`treeLowerMass` with `gbvLocalKey p q c` equals `treeLowerMass` with `likelihoodRatio p q c`. -/
theorem treeLowerMass_gbvLocalKey_eq_of_injective {V : Type*} [Fintype V] [LinearOrder V]
    (p q : List V → PMF V) (c : List V) {L i : ℕ} (hi : i ≤ L) (a : Fin i → V)
    (hinj : ∀ j : Fin i, Function.Injective (likelihoodRatio p q c (prefixBoundedAt hi a j))) :
    treeLowerMass q c (gbvLocalKey p q c) hi a =
      treeLowerMass q c (likelihoodRatio p q c) hi a := by
  rw [treeLowerMass_apply, treeLowerMass_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact gbvLocalKey_lt_iff_of_injective p q c (hinj j) t (a j)

/-- When `likelihoodRatio p q c` is injective at every proper prefix of `a : Fin i → V`,
`treeGreedyPrefixFormula` with `gbvLocalKey p q c` equals `treeGreedyPrefixFormula` with
`likelihoodRatio p q c`. -/
theorem treeGreedyPrefixFormula_gbvLocalKey_eq_of_injective {V : Type*} [Fintype V]
    [LinearOrder V] (p q : List V → PMF V) (c : List V) (K : ℕ) {L i : ℕ} (hi : i ≤ L)
    (a : Fin i → V)
    (hinj : ∀ j : Fin i, Function.Injective (likelihoodRatio p q c (prefixBoundedAt hi a j))) :
    treeGreedyPrefixFormula q c K (gbvLocalKey p q c) hi a =
      treeGreedyPrefixFormula q c K (likelihoodRatio p q c) hi a := by
  rw [treeGreedyPrefixFormula_apply, treeGreedyPrefixFormula_apply,
    treeLowerMass_gbvLocalKey_eq_of_injective p q c hi a hinj]

/-- Congruence of `arDist q c i a` when `q` and `q'` agree at every proper prefix of `a`. -/
theorem arDist_congr_prefixBoundedAt {V : Type*} [Fintype V]
    {q q' : List V → PMF V} {c : List V} {L i : ℕ} (hi : i ≤ L) (a : Fin i → V)
    (hq : ∀ j : Fin i,
      q (c ++ List.ofFn (prefixBoundedAt hi a j).2) =
        q' (c ++ List.ofFn (prefixBoundedAt hi a j).2)) :
    arDist q c i a = arDist q' c i a := by
  rw [arDist_apply, arDist_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hlist : prefixList a j = List.ofFn (prefixBoundedAt hi a j).2 := rfl
  rw [hlist, hq j]

/-- Congruence of `treeLowerMass` when draft models `q, q'` and local keys `κ, κ'` agree at every
proper prefix of `a`. -/
theorem treeLowerMass_congr {V α : Type*} [Fintype V] [LinearOrder α]
    {q q' : List V → PMF V} {c : List V} {L : ℕ}
    {κ κ' : BoundedSeq V L → V → α} {i : ℕ} (hi : i ≤ L) (a : Fin i → V)
    (hq : ∀ j : Fin i,
      q (c ++ List.ofFn (prefixBoundedAt hi a j).2) =
        q' (c ++ List.ofFn (prefixBoundedAt hi a j).2))
    (hκ : ∀ j : Fin i, κ (prefixBoundedAt hi a j) = κ' (prefixBoundedAt hi a j)) :
    treeLowerMass q c κ hi a = treeLowerMass q' c κ' hi a := by
  rw [treeLowerMass_apply, treeLowerMass_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have har :
      arDist q c j.1 (prefixBoundedAt hi a j).2 =
        arDist q' c j.1 (prefixBoundedAt hi a j).2 := by
    refine arDist_congr_prefixBoundedAt (Nat.le_trans (Nat.le_of_lt j.2) hi)
      (prefixBoundedAt hi a j).2 fun m ↦ ?_
    exact hq ⟨m.1, lt_trans m.2 j.2⟩
  rw [har, hκ j, hq j]

/-- Congruence of `treeGreedyPrefixFormula` when draft models `q, q'` and local keys `κ, κ'` agree
at every proper prefix of `a`. -/
theorem treeGreedyPrefixFormula_congr {V α : Type*} [Fintype V] [LinearOrder α]
    {q q' : List V → PMF V} {c : List V} (K : ℕ) {L : ℕ}
    {κ κ' : BoundedSeq V L → V → α} {i : ℕ} (hi : i ≤ L) (a : Fin i → V)
    (hq : ∀ j : Fin i,
      q (c ++ List.ofFn (prefixBoundedAt hi a j).2) =
        q' (c ++ List.ofFn (prefixBoundedAt hi a j).2))
    (hκ : ∀ j : Fin i, κ (prefixBoundedAt hi a j) = κ' (prefixBoundedAt hi a j)) :
    treeGreedyPrefixFormula q c K κ hi a = treeGreedyPrefixFormula q' c K κ' hi a := by
  rw [treeGreedyPrefixFormula_apply, treeGreedyPrefixFormula_apply,
    arDist_congr_prefixBoundedAt hi a hq, treeLowerMass_congr hi a hq hκ]

/-- On-path invariance of `treeLowerMass` with `gbvLocalKey` along the length-`i` prefix of `P`
whenever `p, p'` and `q, q'` agree on prefixes of `P` of length `< i`. -/
theorem treeLowerMass_gbvLocalKey_pathPrefix_congr {V : Type*} [Fintype V] [LinearOrder V]
    {p p' q q' : List V → PMF V} {c : List V} {L i : ℕ} (hi : i ≤ L) (P : Fin L → V)
    (hp : ∀ m : Fin i,
      p (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2) =
        p' (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2))
    (hq : ∀ m : Fin i,
      q (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2) =
        q' (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2)) :
    treeLowerMass q c (gbvLocalKey p q c) hi
        (fun m : Fin i ↦ P ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩) =
      treeLowerMass q' c (gbvLocalKey p' q' c) hi
        (fun m : Fin i ↦ P ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩) := by
  have hlist : ∀ j : Fin i,
      List.ofFn (prefixBoundedAt hi (fun m : Fin i ↦ P ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩) j).2 =
        List.ofFn (pathPrefix P ⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le j.2 hi))⟩).2 := fun _ ↦ rfl
  refine treeLowerMass_congr hi _ (fun j ↦ by rw [hlist j]; exact hq j) (fun j ↦ ?_)
  ext x
  rw [← ofLex_inj, ofLex_gbvLocalKey_apply, ofLex_gbvLocalKey_apply,
    likelihoodRatio_apply, likelihoodRatio_apply, hlist j, hp j, hq j]

/-- On-path invariance of `treeGreedyPrefixFormula` with `gbvLocalKey` along the length-`i` prefix
of `P` whenever `p, p'` and `q, q'` agree on prefixes of `P` of length `< i`. -/
theorem treeGreedyPrefixFormula_gbvLocalKey_pathPrefix_congr {V : Type*} [Fintype V]
    [LinearOrder V] {p p' q q' : List V → PMF V} {c : List V} (K : ℕ) {L i : ℕ}
    (hi : i ≤ L) (P : Fin L → V)
    (hp : ∀ m : Fin i,
      p (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2) =
        p' (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2))
    (hq : ∀ m : Fin i,
      q (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2) =
        q' (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le m.2 hi))⟩).2)) :
    treeGreedyPrefixFormula q c K (gbvLocalKey p q c) hi
        (fun m : Fin i ↦ P ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩) =
      treeGreedyPrefixFormula q' c K (gbvLocalKey p' q' c) hi
        (fun m : Fin i ↦ P ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩) := by
  have hlist : ∀ j : Fin i,
      List.ofFn (prefixBoundedAt hi (fun m : Fin i ↦ P ⟨m.1, Nat.lt_of_lt_of_le m.2 hi⟩) j).2 =
        List.ofFn (pathPrefix P ⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt
          (Nat.lt_of_lt_of_le j.2 hi))⟩).2 := fun _ ↦ rfl
  refine treeGreedyPrefixFormula_congr K hi _ (fun j ↦ by rw [hlist j]; exact hq j) (fun j ↦ ?_)
  ext x
  rw [← ofLex_inj, ofLex_gbvLocalKey_apply, ofLex_gbvLocalKey_apply,
    likelihoodRatio_apply, likelihoodRatio_apply, hlist j, hp j, hq j]

/-- On-path invariance of `treeGreedyPrefixFormula` with `gbvLocalKey` at any one-step extension
`Fin.snoc (P_{1:i}) x` (`i < L`, `x : V`) whenever `p, p'` and `q, q'` agree on prefixes of `P` of
length `≤ i`. -/
theorem treeGreedyPrefixFormula_gbvLocalKey_snoc_pathPrefix_congr {V : Type*} [Fintype V]
    [LinearOrder V] {p p' q q' : List V → PMF V} {c : List V} (K : ℕ) {L i : ℕ}
    (hlt : i < L) (P : Fin L → V) (x : V)
    (hp : ∀ m : Fin (i + 1),
      p (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt hlt))⟩).2) =
        p' (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt hlt))⟩).2))
    (hq : ∀ m : Fin (i + 1),
      q (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt hlt))⟩).2) =
        q' (c ++ List.ofFn (pathPrefix P ⟨m.1, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt hlt))⟩).2)) :
    treeGreedyPrefixFormula q c K (gbvLocalKey p q c) (Nat.succ_le_of_lt hlt)
        (Fin.snoc (fun m : Fin i ↦ P ⟨m.1, Nat.lt_trans m.2 hlt⟩) x) =
      treeGreedyPrefixFormula q' c K (gbvLocalKey p' q' c) (Nat.succ_le_of_lt hlt)
        (Fin.snoc (fun m : Fin i ↦ P ⟨m.1, Nat.lt_trans m.2 hlt⟩) x) := by
  let b : Fin i → V := fun m ↦ P ⟨m.1, Nat.lt_trans m.2 hlt⟩
  have hlist : ∀ j : Fin (i + 1),
      List.ofFn (prefixBoundedAt (Nat.succ_le_of_lt hlt) (Fin.snoc b x) j).2 =
        List.ofFn (pathPrefix P ⟨j.1, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.le_of_lt_succ j.2) (Nat.le_of_lt hlt))⟩).2 := by
    intro j
    congr 1
    ext r
    exact @Fin.snoc_castSucc i (fun _ ↦ V) x b
      ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_of_lt_succ j.2)⟩
  refine treeGreedyPrefixFormula_congr K (Nat.succ_le_of_lt hlt) _
    (fun j ↦ by rw [hlist j]; exact hq j) (fun j ↦ ?_)
  ext y
  rw [← ofLex_inj, ofLex_gbvLocalKey_apply, ofLex_gbvLocalKey_apply,
    likelihoodRatio_apply, likelihoodRatio_apply, hlist j, hp j, hq j]

/-- Genuine-carrier counterexample (`V = Bool`, `L = 1`, `K = 2`, `p = q` uniform):
`likelihoodRatio` ties on `false` and `true` (`¬ IsInjectiveTreeScore`), and the untied
strict-inequality prefix formula assigns mass `1 / 4` to each length-`1` path, summing to
`1 / 2 ≠ 1`. -/
theorem exists_uniform_likelihoodRatio_tie_failure :
    ∃ (p q : List Bool → PMF Bool) (c : List Bool),
      FullSupport p ∧ FullSupport q ∧ p = q ∧
      ¬ IsInjectiveTreeScore (L := 1) (likelihoodRatio p q c) ∧
      (∀ b : Bool,
        treeGreedyPrefixFormula q c 2 (likelihoodRatio p q c) le_rfl (fun _ : Fin 1 ↦ b) =
          1 / 4) ∧
      (∑ P : Fin 1 → Bool,
        treeGreedyPrefixFormula q c 2 (likelihoodRatio p q c) le_rfl P) = 1 / 2 := by
  let uDist : PMF Bool := PMF.ofFintype
    (fun _ : Bool ↦ ENNReal.ofReal (1 / 2 : ℝ))
    (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let p : List Bool → PMF Bool := fun _ ↦ uDist
  have hp : FullSupport p := fun _ _ ↦ by
    change 0 < ENNReal.ofReal (1 / 2 : ℝ)
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hu_val : ∀ b : Bool, (uDist b).toReal = 1 / 2 := fun _ ↦ by
    change (ENNReal.ofReal (1 / 2 : ℝ)).toReal = 1 / 2
    exact ENNReal.toReal_ofReal (by norm_num)
  have hratio : ∀ (u : BoundedSeq Bool 1) (b : Bool), likelihoodRatio p p [] u b = 1 := by
    intro u b
    rw [likelihoodRatio_apply]
    change (uDist b).toReal / (uDist b).toReal = 1
    rw [hu_val b]
    norm_num
  have hnot_inj : ¬ IsInjectiveTreeScore (L := 1) (likelihoodRatio p p []) := by
    rw [isInjectiveTreeScore_iff]
    intro hinj
    have h := hinj (emptyBoundedSeq Bool 1) (by rw [hratio, hratio] :
      likelihoodRatio p p [] (emptyBoundedSeq Bool 1) false =
        likelihoodRatio p p [] (emptyBoundedSeq Bool 1) true)
    exact Bool.false_ne_true h
  have hval : ∀ b : Bool,
      treeGreedyPrefixFormula p [] 2 (likelihoodRatio p p []) le_rfl (fun _ : Fin 1 ↦ b) =
        1 / 4 := by
    intro b
    have har : (arDist p [] 1 (fun _ : Fin 1 ↦ b)).toReal = 1 / 2 := by
      rw [toReal_arDist_apply, Fin.prod_univ_one]
      exact hu_val b
    have hlow : treeLowerMass p [] (likelihoodRatio p p []) le_rfl (fun _ : Fin 1 ↦ b) = 0 := by
      rw [treeLowerMass_apply, Fin.sum_univ_one, Finset.sum_filter, Fintype.sum_bool]
      simp only [hratio, lt_irrefl, ↓reduceIte, add_zero, mul_zero]
    rw [treeGreedyPrefixFormula_apply, har, hlow]
    norm_num
  have hsum :
      (∑ P : Fin 1 → Bool,
        treeGreedyPrefixFormula p [] 2 (likelihoodRatio p p []) le_rfl P) = 1 / 2 := by
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    change treeGreedyPrefixFormula p [] 2 (likelihoodRatio p p []) le_rfl (fun _ ↦ true) +
      treeGreedyPrefixFormula p [] 2 (likelihoodRatio p p []) le_rfl (fun _ ↦ false) = 1 / 2
    rw [hval true, hval false]
    norm_num
  exact ⟨p, p, [], hp, hp, rfl, hnot_inj, hval, hsum⟩

/-- Genuine-carrier counterexample with `p ≠ q` (`V = Fin 3`, `L = 1`, `K = 2`): full-support
models `p = (1 / 6, 1 / 6, 2 / 3)` and `q = (1 / 3, 1 / 3, 1 / 3)` tie in `likelihoodRatio` on
tokens `0` and `1` (`1 / 2 = 1 / 2`), causing the untied strict-inequality prefix formula to sum
to `7 / 9 ≠ 1`. -/
theorem exists_noninjective_likelihoodRatio_tie_failure :
    ∃ (p q : List (Fin 3) → PMF (Fin 3)) (c : List (Fin 3)),
      FullSupport p ∧ FullSupport q ∧ p ≠ q ∧
      ¬ IsInjectiveTreeScore (L := 1) (likelihoodRatio p q c) ∧
      (∑ P : Fin 1 → Fin 3,
        treeGreedyPrefixFormula q c 2 (likelihoodRatio p q c) le_rfl P) = 7 / 9 ∧
      (∑ P : Fin 1 → Fin 3,
        treeGreedyPrefixFormula q c 2 (likelihoodRatio p q c) le_rfl P) ≠ 1 := by
  let pFun : Fin 3 → ℝ := ![1 / 6, 1 / 6, 2 / 3]
  let qFun : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  let pDist : PMF (Fin 3) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (pFun x)) (by
    rw [Fin.sum_univ_three]
    dsimp only [pFun]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)
  let qDist : PMF (Fin 3) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (qFun x)) (by
    rw [Fin.sum_univ_three]
    dsimp only [qFun]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)
  let p : List (Fin 3) → PMF (Fin 3) := fun _ ↦ pDist
  let q : List (Fin 3) → PMF (Fin 3) := fun _ ↦ qDist
  have hp : FullSupport p := fun _ x ↦ by
    change 0 < ENNReal.ofReal (pFun x)
    exact ENNReal.ofReal_pos.mpr (by fin_cases x <;> simp [pFun])
  have hq : FullSupport q := fun _ x ↦ by
    change 0 < ENNReal.ofReal (qFun x)
    exact ENNReal.ofReal_pos.mpr (by fin_cases x <;> simp [qFun])
  have hp_val : ∀ x : Fin 3, (pDist x).toReal = pFun x := fun x ↦ by
    change (ENNReal.ofReal (pFun x)).toReal = pFun x
    exact ENNReal.toReal_ofReal (by fin_cases x <;> dsimp [pFun] <;> norm_num)
  have hq_val : ∀ x : Fin 3, (qDist x).toReal = 1 / 3 := fun x ↦ by
    change (ENNReal.ofReal (qFun x)).toReal = 1 / 3
    have hx : qFun x = 1 / 3 := by fin_cases x <;> rfl
    rw [hx]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hpq_ne : p ≠ q := by
    intro heq
    have h2 : (p [] 2).toReal = (q [] 2).toReal := by rw [heq]
    change (pDist 2).toReal = (qDist 2).toReal at h2
    rw [hp_val 2, hq_val 2] at h2
    dsimp [pFun] at h2
    norm_num at h2
  have hratio0 : ∀ u : BoundedSeq (Fin 3) 1, likelihoodRatio p q [] u 0 = 1 / 2 := fun u ↦ by
    rw [likelihoodRatio_apply]
    change (pDist 0).toReal / (qDist 0).toReal = 1 / 2
    rw [hp_val 0, hq_val 0]; dsimp [pFun]; norm_num
  have hratio1 : ∀ u : BoundedSeq (Fin 3) 1, likelihoodRatio p q [] u 1 = 1 / 2 := fun u ↦ by
    rw [likelihoodRatio_apply]
    change (pDist 1).toReal / (qDist 1).toReal = 1 / 2
    rw [hp_val 1, hq_val 1]; dsimp [pFun]; norm_num
  have hratio2 : ∀ u : BoundedSeq (Fin 3) 1, likelihoodRatio p q [] u 2 = 2 := fun u ↦ by
    rw [likelihoodRatio_apply]
    change (pDist 2).toReal / (qDist 2).toReal = 2
    rw [hp_val 2, hq_val 2]; dsimp [pFun]; norm_num
  have hnot_inj : ¬ IsInjectiveTreeScore (L := 1) (likelihoodRatio p q []) := by
    rw [isInjectiveTreeScore_iff]
    intro hinj
    have h := hinj (emptyBoundedSeq (Fin 3) 1) (by rw [hratio0, hratio1] :
      likelihoodRatio p q [] (emptyBoundedSeq (Fin 3) 1) 0 =
        likelihoodRatio p q [] (emptyBoundedSeq (Fin 3) 1) 1)
    exact absurd h (by decide)
  have har : ∀ x : Fin 3, (arDist q [] 1 (fun _ : Fin 1 ↦ x)).toReal = 1 / 3 := fun x ↦ by
    rw [toReal_arDist_apply, Fin.prod_univ_one]
    exact hq_val x
  have hsnoc1 : ∀ x : Fin 3, (fun _ : Fin 1 ↦ x) = Fin.snoc (Fin.elim0 : Fin 0 → Fin 3) x := by
    intro x; ext j; fin_cases j; rfl
  have hval0 :
      treeGreedyPrefixFormula q [] 2 (likelihoodRatio p q []) le_rfl (fun _ : Fin 1 ↦ 0) =
        1 / 9 := by
    have hlow : treeLowerMass q [] (likelihoodRatio p q []) le_rfl (fun _ : Fin 1 ↦ 0) = 0 := by
      rw [hsnoc1 0, treeLowerMass_snoc q [] _ Nat.zero_lt_one Fin.elim0 0, treeLowerMass_zero,
        zero_add, Finset.sum_filter, Fin.sum_univ_three, hratio0, hratio1, hratio2]
      norm_num
    rw [treeGreedyPrefixFormula_apply, har, hlow]; norm_num
  have hval1 :
      treeGreedyPrefixFormula q [] 2 (likelihoodRatio p q []) le_rfl (fun _ : Fin 1 ↦ 1) =
        1 / 9 := by
    have hlow : treeLowerMass q [] (likelihoodRatio p q []) le_rfl (fun _ : Fin 1 ↦ 1) = 0 := by
      rw [hsnoc1 1, treeLowerMass_snoc q [] _ Nat.zero_lt_one Fin.elim0 1, treeLowerMass_zero,
        zero_add, Finset.sum_filter, Fin.sum_univ_three, hratio0, hratio1, hratio2]
      norm_num
    rw [treeGreedyPrefixFormula_apply, har, hlow]; norm_num
  have hval2 :
      treeGreedyPrefixFormula q [] 2 (likelihoodRatio p q []) le_rfl (fun _ : Fin 1 ↦ 2) =
        5 / 9 := by
    have hlow :
        treeLowerMass q [] (likelihoodRatio p q []) le_rfl (fun _ : Fin 1 ↦ 2) = 2 / 3 := by
      rw [hsnoc1 2, treeLowerMass_snoc q [] _ Nat.zero_lt_one Fin.elim0 2, treeLowerMass_zero,
        zero_add, arDist_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        Finset.sum_filter, Fin.sum_univ_three, hratio0, hratio1, hratio2]
      change (if (1 / 2 : ℝ) < 2 then (qDist 0).toReal else 0) +
        (if (1 / 2 : ℝ) < 2 then (qDist 1).toReal else 0) +
        (if (2 : ℝ) < 2 then (qDist 2).toReal else 0) = 2 / 3
      rw [hq_val 0, hq_val 1, hq_val 2]
      norm_num
    rw [treeGreedyPrefixFormula_apply, har, hlow]; norm_num
  have hsum :
      (∑ P : Fin 1 → Fin 3,
        treeGreedyPrefixFormula q [] 2 (likelihoodRatio p q []) le_rfl P) = 7 / 9 := by
    let e : Fin 3 ≃ (Fin 1 → Fin 3) := (Equiv.funUnique (Fin 1) (Fin 3)).symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    change treeGreedyPrefixFormula q [] 2 (likelihoodRatio p q []) le_rfl (fun _ ↦ 0) +
      treeGreedyPrefixFormula q [] 2 (likelihoodRatio p q []) le_rfl (fun _ ↦ 1) +
      treeGreedyPrefixFormula q [] 2 (likelihoodRatio p q []) le_rfl (fun _ ↦ 2) = 7 / 9
    rw [hval0, hval1, hval2]
    norm_num
  refine ⟨p, q, [], hp, hq, hpq_ne, hnot_inj, hsum, ?_⟩
  rw [hsum]
  norm_num

end LikelihoodRatioAndErrata

end Papers.arxiv_2602_16961

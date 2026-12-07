module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16838.Defs
public import Papers.arxiv_2608_16838.Estimators
public import Papers.arxiv_2608_16838.PolynomialCharacterization
public import PaperLib.Statistics.Estimation.ProperScore.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scoring-Rule-Based Mutual Informations and Fixed-Sample Impossibility

Section 4.2 and Appendix E.1 of Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner,
"Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `IsProperScoringRule`, `isProperScoringRule_iff`, `isProperScoringRule_iff_isProperLoss`,
  `IsStrictlyProperScoringRule`, `isStrictlyProperScoringRule_iff`,
  `isStrictlyProperScoringRule_iff_isStrictlyProperLoss`: proper and strictly proper reward scoring
  rules and bridges to `Statistics.IsProperLoss` and
  `Statistics.IsStrictlyProperLoss`.
* `colPriorVec`, `rowPosteriorVec`, `isProbDist_colPriorVec`, `isProbDist_rowPosteriorVec`,
  `rowMarginal_mul_rowPosteriorVec`, `sum_rowMarginal_mul_rowPosteriorVec`: column prior and
  row-conditional posterior probability vectors.
* `expectedScoringReward`, `valueOfInfo`, `valueOfInfo_eq_sub_expectedScoringReward`: expected
  scoring reward and value of information.
* `nonindependent_implies_changed_posterior`, `garbling_prior`, `garbling_posterior`: posterior
  characterization of non-independence
  and invariance / conditional expectation of priors and posteriors under row garbling.
* `convexOn_expectedScoringReward`, `strictConvexOn_expectedScoringReward`: McCarthy (1956) and
  Savage (1971) convexity and strict convexity of expected reward on the probability simplex.
* `scoringRuleMI_isRowMutualInformation`: `valueOfInfo R` is a row mutual information for every
  proper scoring rule `R`.
* `no_fixed_sample_scoring_rule_mi`: no nontrivial scoring-rule-based row mutual information
  admits a fixed-sample unbiased estimator.
* `IsStrictRowGarbling`, `IsStrictRowMutualInformation`, `valueOfInfo_rowGarble_lt_of_strict`,
  `scoringRuleMI_isStrictRowMutualInformation`: strict row garblings, strict row mutual
  information, and strict data processing inequality for strictly proper
  scoring rules.

## Source correspondence

* `arxiv-main.tex`: Section 4.2, `Proposition 36`.
* `app-ex-ante-lemmas.tex`: Appendix E.1, and omitted proofs of
  `Theorem 34` and `Proposition 36`.

All proofs rely solely on standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal Matrix
open Filter MvPolynomial PaperLib ProbabilityTheory Topology

public section

/-! ### Proper and Strictly Proper Scoring Rules -/

section ProperScoringRules

/-- A reward scoring rule `R : (Fin m → ℝ) → Fin m → ℝ` is proper if
truthful reporting maximizes expected reward under every true distribution `p` on `Fin m`. -/
def IsProperScoringRule {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  ∀ p r : Fin m → ℝ, IsProbDist p → IsProbDist r →
    ∑ j : Fin m, p j * R r j ≤ ∑ j : Fin m, p j * R p j

lemma isProperScoringRule_def {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) :
    IsProperScoringRule R =
      (∀ p r : Fin m → ℝ, IsProbDist p → IsProbDist r →
        ∑ j : Fin m, p j * R r j ≤ ∑ j : Fin m, p j * R p j) :=
  (rfl)

lemma isProperScoringRule_iff {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) :
    IsProperScoringRule R ↔
      ∀ p r : Fin m → ℝ, IsProbDist p → IsProbDist r →
        ∑ j : Fin m, p j * R r j ≤ ∑ j : Fin m, p j * R p j :=
  Iff.rfl

/-- Bridge between reward-oriented `IsProperScoringRule R` and loss-oriented
`Statistics.IsProperLoss (fun r o ↦ - R r o)`. -/
theorem isProperScoringRule_iff_isProperLoss {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) :
    IsProperScoringRule R ↔ Statistics.IsProperLoss (fun r o ↦ - R r o) := by
  rw [isProperScoringRule_iff, Statistics.isProperLoss_iff]
  simp only [Statistics.generalizedEntropy_def, Statistics.expectedScore_def, mul_neg,
    Finset.sum_neg_distrib, neg_le_neg_iff]
  exact ⟨fun h r p hr hp ↦ h p r hp hr, fun h p r hp hr ↦ h r p hr hp⟩

/-- A reward scoring rule `R : (Fin m → ℝ) → Fin m → ℝ` is strictly proper if it is proper and
truthful reporting strictly maximizes expected
reward over every distinct report `r ≠ p`. -/
def IsStrictlyProperScoringRule {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  IsProperScoringRule R ∧
    ∀ p r : Fin m → ℝ, IsProbDist p → IsProbDist r → r ≠ p →
      ∑ j : Fin m, p j * R r j < ∑ j : Fin m, p j * R p j

lemma isStrictlyProperScoringRule_def {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) :
    IsStrictlyProperScoringRule R =
      (IsProperScoringRule R ∧
        ∀ p r : Fin m → ℝ, IsProbDist p → IsProbDist r → r ≠ p →
          ∑ j : Fin m, p j * R r j < ∑ j : Fin m, p j * R p j) :=
  (rfl)

lemma isStrictlyProperScoringRule_iff {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) :
    IsStrictlyProperScoringRule R ↔
      IsProperScoringRule R ∧
        ∀ p r : Fin m → ℝ, IsProbDist p → IsProbDist r → r ≠ p →
          ∑ j : Fin m, p j * R r j < ∑ j : Fin m, p j * R p j :=
  Iff.rfl

lemma isStrictlyProperScoringRule_iff_forall_ne {m : ℕ} (R : (Fin m → ℝ) → Fin m → ℝ) :
    IsStrictlyProperScoringRule R ↔
      ∀ p r : Fin m → ℝ, IsProbDist p → IsProbDist r → r ≠ p →
        ∑ j : Fin m, p j * R r j < ∑ j : Fin m, p j * R p j := by
  rw [isStrictlyProperScoringRule_iff, isProperScoringRule_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun p r hp hr ↦ ?_, h⟩⟩
  by_cases hrp : r = p
  · subst hrp
    exact le_rfl
  · exact (h p r hp hr hrp).le

lemma IsStrictlyProperScoringRule.isProperScoringRule {m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsStrictlyProperScoringRule R) : IsProperScoringRule R :=
  hR.1

lemma IsStrictlyProperScoringRule.lt_of_ne {m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsStrictlyProperScoringRule R) {p r : Fin m → ℝ} (hp : IsProbDist p)
    (hr : IsProbDist r) (hne : r ≠ p) :
    ∑ j : Fin m, p j * R r j < ∑ j : Fin m, p j * R p j :=
  hR.2 p r hp hr hne

/-- Bridge between reward-oriented `IsStrictlyProperScoringRule R` and loss-oriented
`Statistics.IsStrictlyProperLoss (fun r o ↦ - R r o)`. -/
theorem isStrictlyProperScoringRule_iff_isStrictlyProperLoss {m : ℕ}
    (R : (Fin m → ℝ) → Fin m → ℝ) :
    IsStrictlyProperScoringRule R ↔ Statistics.IsStrictlyProperLoss (fun r o ↦ - R r o) := by
  rw [isStrictlyProperScoringRule_iff, Statistics.isStrictlyProperLoss_iff,
    isProperScoringRule_iff_isProperLoss]
  refine and_congr_right fun hproper ↦ ?_
  have hpropR : IsProperScoringRule R := (isProperScoringRule_iff_isProperLoss R).mpr hproper
  simp only [Statistics.expectedScore_def, Statistics.generalizedEntropy_def, mul_neg,
    Finset.sum_neg_distrib, neg_inj]
  constructor
  · intro hstrict r p hr hp heq
    by_contra hne
    exact (hstrict p r hp hr hne).ne heq
  · intro hstrict p r hp hr hne
    refine lt_of_le_of_ne (hpropR p r hp hr) fun heq ↦ hne (hstrict r p hr hp heq)

end ProperScoringRules

/-! ### Column Priors, Row Posteriors, Garbling Identities, and Value of Information -/

section ValueOfInformation

variable {n m : ℕ}

/-- Real-valued column marginal prior vector `p(j) = (colMarginal F j).toReal`. -/
def colPriorVec (F : PMF (Fin n × Fin m)) : Fin m → ℝ :=
  fun j ↦ (colMarginal F j).toReal

lemma colPriorVec_def (F : PMF (Fin n × Fin m)) :
    colPriorVec F = fun j ↦ (colMarginal F j).toReal :=
  (rfl)

@[simp, grind =]
lemma colPriorVec_apply (F : PMF (Fin n × Fin m)) (j : Fin m) :
    colPriorVec F j = (colMarginal F j).toReal :=
  (rfl)

/-- Real-valued row-conditional posterior vector `p_i(j) = (condCol F i j).toReal`. -/
def rowPosteriorVec (F : PMF (Fin n × Fin m)) (i : Fin n) : Fin m → ℝ :=
  fun j ↦ (condCol F i j).toReal

lemma rowPosteriorVec_def (F : PMF (Fin n × Fin m)) (i : Fin n) :
    rowPosteriorVec F i = fun j ↦ (condCol F i j).toReal :=
  (rfl)

@[simp, grind =]
lemma rowPosteriorVec_apply (F : PMF (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    rowPosteriorVec F i j = (condCol F i j).toReal :=
  (rfl)

lemma isProbDist_colPriorVec (F : PMF (Fin n × Fin m)) : IsProbDist (colPriorVec F) :=
  (colMarginal F).isProbDist_toProbDist

lemma isProbDist_rowPosteriorVec (F : PMF (Fin n × Fin m)) (i : Fin n) :
    IsProbDist (rowPosteriorVec F i) :=
  (condCol F i).isProbDist_toProbDist

lemma rowMarginal_mul_rowPosteriorVec (F : PMF (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    (rowMarginal F i).toReal * rowPosteriorVec F i j = jointMatrix F i j :=
  rowMarginal_mul_condCol_toReal F i j

lemma sum_rowMarginal_mul_rowPosteriorVec (F : PMF (Fin n × Fin m)) (j : Fin m) :
    ∑ i : Fin n, (rowMarginal F i).toReal * rowPosteriorVec F i j = colPriorVec F j :=
  sum_rowMarginal_mul_condCol F j

lemma sum_rowMarginal_smul_rowPosteriorVec (F : PMF (Fin n × Fin m)) :
    ∑ i : Fin n, (rowMarginal F i).toReal • rowPosteriorVec F i = colPriorVec F := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_rowMarginal_mul_rowPosteriorVec]

private lemma sum_rowMarginal_toReal (F : PMF (Fin n × Fin m)) :
    ∑ i : Fin n, (rowMarginal F i).toReal = 1 := by
  simp_rw [rowMarginal_toReal]
  exact sum_jointMatrix F

/-- Expected reward `∑ j, p j * R p j` of truthful prediction under belief `p` and scoring rule
`R`. -/
def expectedScoringReward (R : (Fin m → ℝ) → Fin m → ℝ) (p : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, p j * R p j

lemma expectedScoringReward_def (R : (Fin m → ℝ) → Fin m → ℝ) (p : Fin m → ℝ) :
    expectedScoringReward R p = ∑ j : Fin m, p j * R p j :=
  (rfl)

lemma expectedScoringReward_eq_neg_generalizedEntropy (R : (Fin m → ℝ) → Fin m → ℝ)
    (p : Fin m → ℝ) :
    expectedScoringReward R p = - Statistics.generalizedEntropy (fun r o ↦ - R r o) p := by
  simp [expectedScoringReward_def, Statistics.generalizedEntropy_def, Statistics.expectedScore_def]

/-- Value of information: expected scoring-rule gain from
observing the row action `I` before predicting the column action `J`. -/
def valueOfInfo (R : (Fin m → ℝ) → Fin m → ℝ) (F : PMF (Fin n × Fin m)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * R (rowPosteriorVec F i) j) -
    (∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * R (colPriorVec F) j)

lemma valueOfInfo_def (R : (Fin m → ℝ) → Fin m → ℝ) (F : PMF (Fin n × Fin m)) :
    valueOfInfo R F =
      (∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * R (rowPosteriorVec F i) j) -
        (∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * R (colPriorVec F) j) :=
  (rfl)

/-- Express `valueOfInfo R F` as `𝔼_{i ~ F}[φ(p_i)] - φ(p)`, where `φ = expectedScoringReward R`.
-/
theorem valueOfInfo_eq_sub_expectedScoringReward (R : (Fin m → ℝ) → Fin m → ℝ)
    (F : PMF (Fin n × Fin m)) :
    valueOfInfo R F =
      (∑ i : Fin n, (rowMarginal F i).toReal * expectedScoringReward R (rowPosteriorVec F i)) -
        expectedScoringReward R (colPriorVec F) := by
  rw [valueOfInfo_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectedScoringReward_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, rowMarginal_mul_rowPosteriorVec]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← colMarginal_toReal, ← colPriorVec_apply, expectedScoringReward_def]

/-- If `F` is not generated by independent play, then some positive-probability row `i` has a
posterior distinct from the column prior.
-/
theorem nonindependent_implies_changed_posterior {F : PMF (Fin n × Fin m)}
    (hF : ¬ IsIndependentPlay F) :
    ∃ i : Fin n, rowMarginal F i ≠ 0 ∧ rowPosteriorVec F i ≠ colPriorVec F := by
  by_contra! h
  apply hF
  rw [isIndependentPlay_iff_prod_marginals]
  intro i j
  rw [← rowMarginal_mul_rowPosteriorVec F i j]
  by_cases hi : rowMarginal F i = 0
  · simp [hi]
  · rw [h i hi, colPriorVec_apply]

/-- For any scoring rule `R`, `valueOfInfo R` vanishes on independent play. -/
lemma valueOfInfo_eq_zero_of_isIndependentPlay (R : (Fin m → ℝ) → Fin m → ℝ)
    {F : PMF (Fin n × Fin m)} (hF : IsIndependentPlay F) :
    valueOfInfo R F = 0 := by
  have hprod := (isIndependentPlay_iff_prod_marginals F).mp hF
  have hpost : ∀ i : Fin n, rowMarginal F i ≠ 0 → rowPosteriorVec F i = colPriorVec F := by
    intro i hi
    ext j
    have hi' : (rowMarginal F i).toReal ≠ 0 :=
      (ENNReal.toReal_pos hi ((rowMarginal F).apply_ne_top i)).ne'
    rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hi, hprod i j, mul_div_cancel_left₀ _ hi',
      colPriorVec_apply]
  rw [valueOfInfo_eq_sub_expectedScoringReward]
  have hterm :
      ∀ i : Fin n,
        (rowMarginal F i).toReal * expectedScoringReward R (rowPosteriorVec F i) =
          (rowMarginal F i).toReal * expectedScoringReward R (colPriorVec F) := by
    intro i
    by_cases hi : rowMarginal F i = 0
    · simp [hi]
    · rw [hpost i hi]
  simp_rw [hterm, ← Finset.sum_mul]
  rw [sum_rowMarginal_toReal, one_mul, sub_self]

/-- Row garbling preserves the column marginal prior. -/
theorem garbling_prior {k' : ℕ} (S : Matrix (Fin k') (Fin n) ℝ) (hS : IsColStochasticRect S)
    (F : PMF (Fin n × Fin m)) :
    colPriorVec (rowGarble S hS F) = colPriorVec F := by
  rcases (isColStochasticRect_iff S).mp hS with ⟨_, hSsum⟩
  ext j
  rw [colPriorVec_apply, colPriorVec_apply, colMarginal_toReal, colMarginal_toReal,
    jointMatrix_rowGarble]
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hSsum, one_mul]

/-- After row garbling by `S`, the posterior conditioned on a positive-probability garbled row `i'`
is the conditional expectation of the original row posteriors.
-/
theorem garbling_posterior {k' : ℕ} {S : Matrix (Fin k') (Fin n) ℝ} (hS : IsColStochasticRect S)
    {F : PMF (Fin n × Fin m)} {i' : Fin k'}
    (hi' : (rowMarginal (rowGarble S hS F) i').toReal ≠ 0) (j : Fin m) :
    rowPosteriorVec (rowGarble S hS F) i' j =
      ∑ i : Fin n,
        ((rowMarginal F i).toReal * S i' i / (rowMarginal (rowGarble S hS F) i').toReal) *
          rowPosteriorVec F i j := by
  have hne : rowMarginal (rowGarble S hS F) i' ≠ 0 := fun h0 ↦ hi' (by simp [h0])
  rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hne, jointMatrix_rowGarble,
    Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← rowMarginal_mul_rowPosteriorVec F i j]
  ring

private lemma rowMarginal_rowGarble_toReal {k' : ℕ} (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) (F : PMF (Fin n × Fin m)) (i' : Fin k') :
    (rowMarginal (rowGarble S hS F) i').toReal =
      ∑ i : Fin n, (rowMarginal F i).toReal * S i' i := by
  rw [rowMarginal_toReal]
  simp_rw [jointMatrix_rowGarble, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← rowMarginal_toReal, mul_comm]

private lemma garbling_weights_prop {k' : ℕ} {S : Matrix (Fin k') (Fin n) ℝ}
    (hS : IsColStochasticRect S) {F : PMF (Fin n × Fin m)} {i' : Fin k'}
    (hi' : (rowMarginal (rowGarble S hS F) i').toReal ≠ 0) :
    let w : Fin n → ℝ :=
      fun i ↦ (rowMarginal F i).toReal * S i' i / (rowMarginal (rowGarble S hS F) i').toReal
    (∀ i : Fin n, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
      (∑ i : Fin n, w i • rowPosteriorVec F i = rowPosteriorVec (rowGarble S hS F) i') := by
  intro w
  rcases (isColStochasticRect_iff S).mp hS with ⟨hSnonneg, _⟩
  refine ⟨fun i ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' i))
    ENNReal.toReal_nonneg, ?_, ?_⟩
  · dsimp only [w]
    rw [← Finset.sum_div, ← rowMarginal_rowGarble_toReal S hS F i', div_self hi']
  · ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (garbling_posterior hS hi' j).symm

end ValueOfInformation

/-! ### Convexity of Expected Scoring Reward and Row Mutual Information -/

section ConvexityAndRowMI

private lemma convex_setOf_isProbDist (m : ℕ) :
    Convex ℝ {p : Fin m → ℝ | IsProbDist p} := by
  intro x hx y hy a b ha hb hab
  change IsProbDist x at hx
  change IsProbDist y at hy
  change IsProbDist (a • x + b • y)
  rw [isProbDist_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    linarith

/-- McCarthy (1956) and Savage (1971) theorem: for any proper
scoring rule `R`, the expected reward `p ↦ expectedScoringReward R p` is convex on the
probability simplex `{p : Fin m → ℝ | IsProbDist p}`. -/
theorem convexOn_expectedScoringReward {m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsProperScoringRule R) :
    ConvexOn ℝ {p : Fin m → ℝ | IsProbDist p} (expectedScoringReward R) := by
  refine ⟨convex_setOf_isProbDist m, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : IsProbDist (a • x + b • y) := convex_setOf_isProbDist m hx hy ha hb hab
  rw [expectedScoringReward_def, expectedScoringReward_def, expectedScoringReward_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  have hxle : ∑ j : Fin m, x j * R (a • x + b • y) j ≤ ∑ j : Fin m, x j * R x j :=
    hR x (a • x + b • y) hx hxy
  have hyle : ∑ j : Fin m, y j * R (a • x + b • y) j ≤ ∑ j : Fin m, y j * R y j :=
    hR y (a • x + b • y) hy hxy
  exact add_le_add (mul_le_mul_of_nonneg_left hxle ha) (mul_le_mul_of_nonneg_left hyle hb)

/-- Strict convexity of expected reward on the probability simplex
for any strictly proper scoring rule `R`. -/
theorem strictConvexOn_expectedScoringReward {m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsStrictlyProperScoringRule R) :
    StrictConvexOn ℝ {p : Fin m → ℝ | IsProbDist p} (expectedScoringReward R) := by
  refine ⟨convex_setOf_isProbDist m, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hxy : IsProbDist (a • x + b • y) := convex_setOf_isProbDist m hx hy ha.le hb.le hab
  have hzx : a • x + b • y ≠ x := by
    intro heq
    have hbx : b • y = b • x := by
      have h1 : a • x + b • y = (a + b) • x := by simpa [hab] using heq
      rw [add_smul] at h1
      exact add_left_cancel h1
    exact hne ((smul_right_injective (Fin m → ℝ) hb.ne') hbx).symm
  have hzy : a • x + b • y ≠ y := by
    intro heq
    have hay : a • x = a • y := by
      have h1 : a • x + b • y = (a + b) • y := by simpa [hab] using heq
      rw [add_smul] at h1
      exact add_right_cancel h1
    exact hne ((smul_right_injective (Fin m → ℝ) ha.ne') hay)
  rw [expectedScoringReward_def, expectedScoringReward_def, expectedScoringReward_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  have hxlt : ∑ j : Fin m, x j * R (a • x + b • y) j < ∑ j : Fin m, x j * R x j :=
    hR.lt_of_ne hx hxy hzx
  have hylt : ∑ j : Fin m, y j * R (a • x + b • y) j < ∑ j : Fin m, y j * R y j :=
    hR.lt_of_ne hy hxy hzy
  exact add_lt_add (mul_lt_mul_of_pos_left hxlt ha) (mul_lt_mul_of_pos_left hylt hb)

private lemma rowGarble_term_le {k' n m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsProperScoringRule R) (F : PMF (Fin n × Fin m)) (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) (i' : Fin k') :
    (rowMarginal (rowGarble S hS F) i').toReal *
        expectedScoringReward R (rowPosteriorVec (rowGarble S hS F) i') ≤
      ∑ i : Fin n,
        ((rowMarginal F i).toReal * S i' i) * expectedScoringReward R (rowPosteriorVec F i) := by
  let F' := rowGarble S hS F
  rcases (isColStochasticRect_iff S).mp hS with ⟨hSnonneg, _⟩
  by_cases hi' : (rowMarginal F' i').toReal = 0
  · have hsum0 : (∑ i : Fin n, (rowMarginal F i).toReal * S i' i) = 0 := by
      rw [← rowMarginal_rowGarble_toReal S hS F i', hi']
    have hterm0 : ∀ i : Fin n, (rowMarginal F i).toReal * S i' i = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' i))] at hsum0
      exact fun i ↦ hsum0 i (Finset.mem_univ i)
    have hzero :
        (∑ i : Fin n,
          ((rowMarginal F i).toReal * S i' i) * expectedScoringReward R (rowPosteriorVec F i)) =
          0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hterm0 i, zero_mul]
    change (rowMarginal F' i').toReal * expectedScoringReward R (rowPosteriorVec F' i') ≤ _
    rw [hi', zero_mul, hzero]
  · rcases garbling_weights_prop hS hi' with ⟨hw0, hw1, hwsum⟩
    let w : Fin n → ℝ :=
      fun i ↦ (rowMarginal F i).toReal * S i' i / (rowMarginal F' i').toReal
    have hjensen :
        expectedScoringReward R (rowPosteriorVec F' i') ≤
          ∑ i : Fin n, w i * expectedScoringReward R (rowPosteriorVec F i) := by
      rw [← hwsum]
      exact (convexOn_expectedScoringReward hR).map_sum_le
        (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ isProbDist_rowPosteriorVec F i)
    have hpos : 0 < (rowMarginal F' i').toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi')
    have hmul := mul_le_mul_of_nonneg_left hjensen hpos.le
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp only [w]
    field_simp [hi']

/-- Row data processing inequality for `valueOfInfo R` under rectangular column-stochastic row
garblings. -/
theorem valueOfInfo_rowGarble_le {k' n m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsProperScoringRule R) (F : PMF (Fin n × Fin m)) (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) :
    valueOfInfo R (rowGarble S hS F) ≤ valueOfInfo R F := by
  rcases (isColStochasticRect_iff S).mp hS with ⟨_, hSsum⟩
  rw [valueOfInfo_eq_sub_expectedScoringReward, valueOfInfo_eq_sub_expectedScoringReward,
    garbling_prior]
  refine sub_le_sub_right ?_ _
  have hsum :
      (∑ i' : Fin k',
        (rowMarginal (rowGarble S hS F) i').toReal *
          expectedScoringReward R (rowPosteriorVec (rowGarble S hS F) i')) ≤
      ∑ i' : Fin k', ∑ i : Fin n,
        ((rowMarginal F i).toReal * S i' i) * expectedScoringReward R (rowPosteriorVec F i) :=
    Finset.sum_le_sum fun i' _ ↦ rowGarble_term_le hR F S hS i'
  refine hsum.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hSsum i, mul_one]

/-- For any proper scoring rule `R`, `F ↦ valueOfInfo R F` is a row mutual information. -/
theorem scoringRuleMI_isRowMutualInformation {n m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsProperScoringRule R) :
    IsRowMutualInformation (fun F : PMF (Fin n × Fin m) ↦ valueOfInfo R F) := by
  rw [isRowMutualInformation_iff]
  exact ⟨fun F S hS ↦ valueOfInfo_rowGarble_le hR F S hS,
    fun F hF ↦ valueOfInfo_eq_zero_of_isIndependentPlay R hF⟩

end ConvexityAndRowMI

/-! ### Impossibility of Fixed-Sample Unbiased Estimation -/

section NoFixedSampleEstimator

private lemma line_polynomial_coeff_one {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (x dir : σ → ℝ) :
    (MvPolynomial.aeval
      (fun p ↦ Polynomial.C (x p) + Polynomial.C (dir p) * Polynomial.X) P).coeff 1 =
      ∑ p : σ, dir p * MvPolynomial.eval x (MvPolynomial.pderiv p P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p q hp =>
    have hX :
        MvPolynomial.aeval (fun r ↦ Polynomial.C (x r) + Polynomial.C (dir r) * Polynomial.X)
          (MvPolynomial.X q : MvPolynomial σ ℝ) =
            Polynomial.C (x q) + Polynomial.C (dir q) * Polynomial.X := by
      simp
    rw [map_mul, hX, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, line_polynomial_coeff_zero p x dir, hp]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.eval_X]
    have hsum :
        (∑ r : σ, dir r * (MvPolynomial.eval x (MvPolynomial.pderiv r p) * x q +
          MvPolynomial.eval x p * MvPolynomial.eval x (if q = r then 1 else 0))) =
        (∑ r : σ, dir r * MvPolynomial.eval x (MvPolynomial.pderiv r p)) * x q +
          MvPolynomial.eval x p * dir q := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hterm :
          ∀ r : σ,
            dir r * MvPolynomial.eval x p * MvPolynomial.eval x (if q = r then 1 else 0) =
              if r = q then MvPolynomial.eval x p * dir q else 0 := by
        intro r
        by_cases hrq : r = q
        · subst hrq; simp [mul_comm]
        · have hqr : q ≠ r := fun h ↦ hrq h.symm
          simp [hrq, hqr]
      simp_rw [hterm]
      simp
    rw [hsum]

private lemma tendsto_poly_eval_div_self (Q : Polynomial ℝ) (hQ0 : Q.coeff 0 = 0) :
    Filter.Tendsto (fun δ : ℝ ↦ Q.eval δ / δ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Q.coeff 1)) := by
  have hcont : Continuous (fun δ : ℝ ↦ Q.divX.eval δ) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have ht0 : Filter.Tendsto (fun δ : ℝ ↦ Q.divX.eval δ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Q.coeff 1)) := by
    rw [← Polynomial.coeff_divX, Polynomial.coeff_zero_eq_eval_zero]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine ht0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_)
  dsimp only
  have hQeq : Q.eval δ = δ * Q.divX.eval δ := by
    have h := congrArg (Polynomial.eval δ) (Polynomial.X_mul_divX_add Q)
    simpa [hQ0] using h.symm
  rw [hQeq, mul_div_cancel_left₀ _ hδ.ne']

private def twoRowMixMat {n m : ℕ} (u v : Fin m → ℝ) (δ : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ if i.1 = 0 then δ * u j else if i.1 = 1 then (1 - δ) * v j else 0

private lemma isJointMatrix_twoRowMixMat {n m : ℕ} (hn : 2 ≤ n) {u v : Fin m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    IsJointMatrix (twoRowMixMat (n := n) u v δ) := by
  rw [isJointMatrix_iff]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · dsimp only [twoRowMixMat]
    split_ifs
    · exact mul_nonneg hδ.1 (hu.nonneg j)
    · exact mul_nonneg (sub_nonneg.mpr hδ.2) (hv.nonneg j)
    · exact le_rfl
  · have hcol : ∀ j : Fin m,
        (∑ i : Fin n, twoRowMixMat (n := n) u v δ i j) = δ * u j + (1 - δ) * v j := by
      intro j
      have hsplit : ∀ i : Fin n,
          twoRowMixMat (n := n) u v δ i j =
            (if i = i₀ then δ * u j else 0) + (if i = i₁ then (1 - δ) * v j else 0) := by
        intro i
        by_cases h0 : i = i₀
        · subst h0
          simp [twoRowMixMat, i₀, hne]
        · by_cases h1 : i = i₁
          · subst h1
            have h0val : i₁.1 ≠ 0 := by simp [i₁]
            simp [twoRowMixMat, i₁, h0, h0val]
          · have h0val : i.1 ≠ 0 := fun hv0 ↦ h0 (Fin.ext hv0)
            have h1val : i.1 ≠ 1 := fun hv1 ↦ h1 (Fin.ext hv1)
            simp [twoRowMixMat, h0, h1, h0val, h1val]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    trans (∑ j : Fin m, ∑ i : Fin n, twoRowMixMat (n := n) u v δ i j)
    · exact Finset.sum_comm
    · simp_rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum, hu.sum_eq_one, hv.sum_eq_one]
      ring

private lemma valueOfInfo_twoRowMixPMF_zero {n m : ℕ} (hn : 2 ≤ n)
    (R : (Fin m → ℝ) → Fin m → ℝ) {u v : Fin m → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) :
    let F0 := ofJointMatrix (twoRowMixMat (n := n) u v 0)
      (isJointMatrix_twoRowMixMat hn hu hv ⟨le_rfl, zero_le_one⟩)
    valueOfInfo R F0 = 0 := by
  intro F0
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hprior : colPriorVec F0 = v := by
    ext j
    rw [colPriorVec_apply, colMarginal_toReal, jointMatrix_ofJointMatrix]
    have hsplit : ∀ i : Fin n,
        twoRowMixMat (n := n) u v 0 i j = if i = i₁ then v j else 0 := by
      intro i
      by_cases h1 : i = i₁
      · subst h1; simp [twoRowMixMat, i₁]
      · have h1val : i.1 ≠ 1 := fun hv1 ↦ h1 (Fin.ext hv1)
        dsimp only [twoRowMixMat]
        split_ifs <;> simp
    simp_rw [hsplit, Finset.sum_ite_eq']
    simp
  have hrow1 : (rowMarginal F0 i₁).toReal = 1 := by
    rw [rowMarginal_toReal, jointMatrix_ofJointMatrix]
    simp [twoRowMixMat, i₁, hv.sum_eq_one]
  have hrow_other : ∀ i : Fin n, i ≠ i₁ → (rowMarginal F0 i).toReal = 0 := by
    intro i hi
    have h1val : i.1 ≠ 1 := fun hv1 ↦ hi (Fin.ext hv1)
    rw [rowMarginal_toReal, jointMatrix_ofJointMatrix]
    dsimp only [twoRowMixMat]
    split_ifs <;> simp
  have hpost1 : rowPosteriorVec F0 i₁ = v := by
    ext j
    have hne1 : rowMarginal F0 i₁ ≠ 0 := fun h0 ↦ by simp [h0] at hrow1
    rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hne1, jointMatrix_ofJointMatrix, hrow1]
    simp [twoRowMixMat, i₁]
  rw [valueOfInfo_eq_sub_expectedScoringReward]
  have hsum :
      (∑ i : Fin n, (rowMarginal F0 i).toReal * expectedScoringReward R (rowPosteriorVec F0 i)) =
        expectedScoringReward R v := by
    rw [Finset.sum_eq_single i₁]
    · rw [hrow1, one_mul, hpost1]
    · intro i _ hi
      rw [hrow_other i hi, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i₁) hmem
  rw [hsum, hprior, sub_self]

private lemma valueOfInfo_twoRowMixPMF_Ioo {n m : ℕ} (hn : 2 ≤ n)
    (R : (Fin m → ℝ) → Fin m → ℝ) {u v : Fin m → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let Fδ := ofJointMatrix (twoRowMixMat (n := n) u v δ)
      (isJointMatrix_twoRowMixMat hn hu hv ⟨hδ.1.le, hδ.2.le⟩)
    valueOfInfo R Fδ =
      δ * expectedScoringReward R u + (1 - δ) * expectedScoringReward R v -
        expectedScoringReward R ((1 - δ) • v + δ • u) := by
  intro Fδ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hprior : colPriorVec Fδ = (1 - δ) • v + δ • u := by
    ext j
    rw [colPriorVec_apply, colMarginal_toReal, jointMatrix_ofJointMatrix]
    have hsplit : ∀ i : Fin n,
        twoRowMixMat (n := n) u v δ i j =
          (if i = i₀ then δ * u j else 0) + (if i = i₁ then (1 - δ) * v j else 0) := by
      intro i
      by_cases h0 : i = i₀
      · subst h0; simp [twoRowMixMat, i₀, hne]
      · by_cases h1 : i = i₁
        · subst h1
          have h0val : i₁.1 ≠ 0 := by simp [i₁]
          simp [twoRowMixMat, i₁, h0, h0val]
        · have h0val : i.1 ≠ 0 := fun hv0 ↦ h0 (Fin.ext hv0)
          have h1val : i.1 ≠ 1 := fun hv1 ↦ h1 (Fin.ext hv1)
          simp [twoRowMixMat, h0, h1, h0val, h1val]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrow0 : (rowMarginal Fδ i₀).toReal = δ := by
    rw [rowMarginal_toReal, jointMatrix_ofJointMatrix]
    simp [twoRowMixMat, i₀, ← Finset.mul_sum, hu.sum_eq_one]
  have hrow1 : (rowMarginal Fδ i₁).toReal = 1 - δ := by
    rw [rowMarginal_toReal, jointMatrix_ofJointMatrix]
    simp [twoRowMixMat, i₁, ← Finset.mul_sum, hv.sum_eq_one]
  have hrow_other : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → (rowMarginal Fδ i).toReal = 0 := by
    intro i h0 h1
    have h0val : i.1 ≠ 0 := fun hv0 ↦ h0 (Fin.ext hv0)
    have h1val : i.1 ≠ 1 := fun hv1 ↦ h1 (Fin.ext hv1)
    rw [rowMarginal_toReal, jointMatrix_ofJointMatrix]
    simp [twoRowMixMat, h0val, h1val]
  have hpost0 : rowPosteriorVec Fδ i₀ = u := by
    ext j
    have hne0 : rowMarginal Fδ i₀ ≠ 0 := fun h0 ↦ by simp [h0] at hrow0; linarith [hδ.1]
    rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hne0, jointMatrix_ofJointMatrix, hrow0]
    simp [twoRowMixMat, i₀, mul_div_cancel_left₀ _ hδ.1.ne']
  have hpost1 : rowPosteriorVec Fδ i₁ = v := by
    ext j
    have hne1 : rowMarginal Fδ i₁ ≠ 0 := fun h0 ↦ by simp [h0] at hrow1; linarith [hδ.2]
    rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hne1, jointMatrix_ofJointMatrix, hrow1]
    simp [twoRowMixMat, i₁, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hδ.2.ne')]
  rw [valueOfInfo_eq_sub_expectedScoringReward]
  have hsum :
      (∑ i : Fin n, (rowMarginal Fδ i).toReal * expectedScoringReward R (rowPosteriorVec Fδ i)) =
        δ * expectedScoringReward R u + (1 - δ) * expectedScoringReward R v := by
    have hsplit : ∀ i : Fin n,
        (rowMarginal Fδ i).toReal * expectedScoringReward R (rowPosteriorVec Fδ i) =
          (if i = i₀ then δ * expectedScoringReward R u else 0) +
            (if i = i₁ then (1 - δ) * expectedScoringReward R v else 0) := by
      intro i
      by_cases h0 : i = i₀
      · subst h0; simp [hrow0, hpost0, hne]
      · by_cases h1 : i = i₁
        · subst h1; simp [hrow1, hpost1, h0]
        · simp [hrow_other i h0 h1, h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hsum, hprior]

private lemma expectedScoringReward_affine_Ioo_of_unbiased {n m : ℕ} (hn : 2 ≤ n)
    (R : (Fin m → ℝ) → Fin m → ℝ) (P : MvPolynomial (Fin n × Fin m) ℝ)
    (hP : ∀ F : PMF (Fin n × Fin m), valueOfInfo R F = evalJointPoly P F)
    {u v : Fin m → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    expectedScoringReward R ((1 - t) • v + t • u) =
      (1 - t) * expectedScoringReward R v + t * expectedScoringReward R u := by
  let x : Fin n × Fin m → ℝ := fun p ↦ if p.1.1 = 1 then v p.2 else 0
  let dir : (Fin m → ℝ) → Fin n × Fin m → ℝ :=
    fun w p ↦ if p.1.1 = 0 then w p.2 else if p.1.1 = 1 then - v p.2 else 0
  let Q : (Fin m → ℝ) → Polynomial ℝ := fun w ↦
    MvPolynomial.aeval (fun p ↦ Polynomial.C (x p) + Polynomial.C (dir w p) * Polynomial.X) P
  have hQ_eval : ∀ (w : Fin m → ℝ) (hw : IsProbDist w) (δ : ℝ)
      (hδ : δ ∈ Set.Icc (0 : ℝ) 1),
      (Q w).eval δ =
        valueOfInfo R (ofJointMatrix (twoRowMixMat (n := n) w v δ)
          (isJointMatrix_twoRowMixMat hn hw hv hδ)) := by
    intro w hw δ hδ
    rw [hP, evalJointPoly_def, jointMatrix_ofJointMatrix]
    have hline : (fun p : Fin n × Fin m ↦ twoRowMixMat (n := n) w v δ p.1 p.2) =
        fun p ↦ x p + δ * dir w p := by
      ext ⟨i, j⟩
      by_cases h0 : (i : ℕ) = 0
      · have h1 : (i : ℕ) ≠ 1 := by omega
        simp [twoRowMixMat, x, dir, h0]
      · by_cases h1 : (i : ℕ) = 1
        · simp [twoRowMixMat, x, dir, h1]
          ring
        · simp [twoRowMixMat, x, dir, h0, h1]
    rw [hline]
    exact (eval_line_eq_polynomial_eval P x (dir w) δ).symm
  have hQ0 : ∀ (w : Fin m → ℝ) (hw : IsProbDist w), (Q w).coeff 0 = 0 := by
    intro w hw
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ_eval w hw 0 ⟨le_rfl, zero_le_one⟩]
    exact valueOfInfo_twoRowMixPMF_zero hn R hw hv
  have hQ1 : ∀ w : Fin m → ℝ,
      (Q w).coeff 1 =
        (∑ j : Fin m, w j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩, j) P)) -
          (∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨1, by omega⟩, j) P)) := by
    intro w
    rw [line_polynomial_coeff_one P x (dir w), Fintype.sum_prod_type]
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin m, dir w (i, j) * MvPolynomial.eval x (MvPolynomial.pderiv (i, j) P)) =
          (if i = i₀ then
            ∑ j : Fin m, w j * MvPolynomial.eval x (MvPolynomial.pderiv (i₀, j) P) else 0) +
          (if i = i₁ then
            - ∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (i₁, j) P) else 0) := by
      intro i
      by_cases h0 : i = i₀
      · subst h0
        simp [dir, i₀, hne]
      · by_cases h1 : i = i₁
        · subst h1
          have h0val : i₁.1 ≠ 0 := by simp [i₁]
          simp [dir, i₁, h0, h0val, Finset.sum_neg_distrib]
        · have h0val : i.1 ≠ 0 := fun hv0 ↦ h0 (Fin.ext hv0)
          have h1val : i.1 ≠ 1 := fun hv1 ↦ h1 (Fin.ext hv1)
          simp [dir, h0, h1, h0val, h1val]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [i₀, i₁, sub_eq_add_neg]
  have hIoi : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  have hIio : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Iio (1 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hmem : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Ioo (0 : ℝ) 1 :=
    hIoi.and hIio
  have hQv1 : (Q v).coeff 1 = 0 := by
    have ht1 : Filter.Tendsto (fun δ : ℝ ↦ (Q v).eval δ / δ)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((Q v).coeff 1)) :=
      tendsto_poly_eval_div_self (Q v) (hQ0 v hv)
    have ht0 : Filter.Tendsto (fun δ : ℝ ↦ (Q v).eval δ / δ)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' (Filter.Eventually.mono hmem fun δ hδ ↦ ?_)
      dsimp only
      rw [hQ_eval v hv δ ⟨hδ.1.le, hδ.2.le⟩, valueOfInfo_twoRowMixPMF_Ioo hn R hv hv hδ]
      have hvv : (1 - δ) • v + δ • v = v := by ext j; simp; ring
      rw [hvv]
      have hnum : δ * expectedScoringReward R v + (1 - δ) * expectedScoringReward R v -
          expectedScoringReward R v = 0 := by ring
      rw [hnum, zero_div]
    exact tendsto_nhds_unique ht1 ht0
  let u_t : Fin m → ℝ := (1 - t) • v + t • u
  have hu_t : IsProbDist u_t :=
    convex_setOf_isProbDist m hv hu (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hQut1 : (Q u_t).coeff 1 = t * (Q u).coeff 1 := by
    have hsum_ut :
        (∑ j : Fin m, u_t j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩, j) P)) =
          (1 - t) *
            (∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩, j) P)) +
          t *
            (∑ j : Fin m, u j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩,
              j) P)) := by
      simp only [u_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
    calc (Q u_t).coeff 1
        = (1 - t) *
            (∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩, j) P)) +
          t *
            (∑ j : Fin m, u j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩, j) P)) -
          (∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨1, by omega⟩, j) P)) := by
          rw [hQ1 u_t, hsum_ut]
      _ = t *
            ((∑ j : Fin m, u j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩, j) P)) -
             (∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨1, by omega⟩, j) P))) +
          (1 - t) *
            ((∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨0, by omega⟩, j) P)) -
             (∑ j : Fin m, v j * MvPolynomial.eval x (MvPolynomial.pderiv (⟨1, by omega⟩,
               j) P))) := by
          ring
      _ = t * (Q u).coeff 1 := by
          rw [← hQ1 u, ← hQ1 v, hQv1, mul_zero, add_zero]
  have ht_ut : Filter.Tendsto (fun δ : ℝ ↦ (Q u_t).eval δ / δ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((Q u_t).coeff 1)) :=
    tendsto_poly_eval_div_self (Q u_t) (hQ0 u_t hu_t)
  have ht_mul : Filter.Tendsto (fun δ : ℝ ↦ δ * t)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Filter.Tendsto (fun δ : ℝ ↦ δ * t) (nhds (0 : ℝ)) (nhds (0 * t)) :=
        (continuous_id.mul continuous_const).tendsto 0
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ mul_pos hδ ht.1
  have ht_u : Filter.Tendsto (fun δ : ℝ ↦ t * ((Q u).eval (δ * t) / (δ * t)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (t * (Q u).coeff 1)) :=
    ((tendsto_poly_eval_div_self (Q u) (hQ0 u hu)).comp ht_mul).const_mul t
  have ht_diff :
      Filter.Tendsto (fun δ : ℝ ↦ (Q u_t).eval δ / δ - t * ((Q u).eval (δ * t) / (δ * t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have h0 : (Q u_t).coeff 1 - t * (Q u).coeff 1 = 0 := sub_eq_zero.mpr hQut1
    simpa [h0] using ht_ut.sub ht_u
  have hconst :
      Filter.Tendsto (fun δ : ℝ ↦ (Q u_t).eval δ / δ - t * ((Q u).eval (δ * t) / (δ * t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (expectedScoringReward R u_t -
          ((1 - t) * expectedScoringReward R v + t * expectedScoringReward R u))) := by
    refine tendsto_const_nhds.congr' (Filter.Eventually.mono hmem fun δ hδ ↦ ?_)
    dsimp only
    have hδt : δ * t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hδ.1 ht.1, by nlinarith [hδ.1, hδ.2, ht.1, ht.2]⟩
    rw [hQ_eval u_t hu_t δ ⟨hδ.1.le, hδ.2.le⟩,
      valueOfInfo_twoRowMixPMF_Ioo hn R hu_t hv hδ,
      hQ_eval u hu (δ * t) ⟨hδt.1.le, hδt.2.le⟩,
      valueOfInfo_twoRowMixPMF_Ioo hn R hu hv hδt]
    have hmix : (1 - δ) • v + δ • u_t = (1 - δ * t) • v + (δ * t) • u := by
      ext j
      simp only [u_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmix]
    have hδne : δ ≠ 0 := hδ.1.ne'
    have htne : t ≠ 0 := ht.1.ne'
    field_simp [hδne, htne]
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique hconst ht_diff)

private lemma expectedScoringReward_affine_two_of_unbiased {n m : ℕ} (hn : 2 ≤ n)
    (R : (Fin m → ℝ) → Fin m → ℝ) (P : MvPolynomial (Fin n × Fin m) ℝ)
    (hP : ∀ F : PMF (Fin n × Fin m), valueOfInfo R F = evalJointPoly P F)
    {u v : Fin m → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    expectedScoringReward R (a • u + b • v) =
      a * expectedScoringReward R u + b * expectedScoringReward R v := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simp [ha0, hb1]
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simp [ha1, hb0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have ha_lt : a < 1 := by linarith
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq, add_comm (a • u) ((1 - a) • v),
        expectedScoringReward_affine_Ioo_of_unbiased hn R P hP hu hv ⟨ha_pos, ha_lt⟩]
      ring

private lemma expectedScoringReward_affine_fin_of_unbiased {n m : ℕ} (hn : 2 ≤ n)
    (R : (Fin m → ℝ) → Fin m → ℝ) (P : MvPolynomial (Fin n × Fin m) ℝ)
    (hP : ∀ F : PMF (Fin n × Fin m), valueOfInfo R F = evalJointPoly P F)
    (k : ℕ) :
    ∀ (w : Fin k → ℝ) (p : Fin k → Fin m → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i : Fin k, w i = 1) → (∀ i, IsProbDist (p i)) →
      expectedScoringReward R (∑ i : Fin k, w i • p i) =
        ∑ i : Fin k, w i * expectedScoringReward R (p i) := by
  induction k with
  | zero =>
    intro w p _ hw _
    simp at hw
  | succ k ih =>
    intro w p hw0 hw1 hp
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    set rest : ℝ := ∑ i : Fin k, w i.succ
    have hrest0 : 0 ≤ rest := Finset.sum_nonneg fun i _ ↦ hw0 i.succ
    have hsum_eq : w 0 + rest = 1 := by
      simpa [rest, Fin.sum_univ_succ] using hw1
    by_cases hrest : rest = 0
    · have hwsucc0 : ∀ i : Fin k, w i.succ = 0 := by
        have hzero : (∑ i : Fin k, w i.succ) = 0 := hrest
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hw0 i.succ)] at hzero
        exact fun i ↦ hzero i (Finset.mem_univ i)
      have hw01 : w 0 = 1 := by linarith
      simp [hw01, hwsucc0]
    · have hrest_pos : 0 < rest := lt_of_le_of_ne hrest0 (Ne.symm hrest)
      let w' : Fin k → ℝ := fun i ↦ w i.succ / rest
      have hw'0 : ∀ i : Fin k, 0 ≤ w' i := fun i ↦ div_nonneg (hw0 i.succ) hrest0
      have hw'1 : ∑ i : Fin k, w' i = 1 := by
        dsimp only [w']
        rw [← Finset.sum_div]
        exact div_self hrest
      let q : Fin m → ℝ := ∑ i : Fin k, w' i • p i.succ
      have hq : IsProbDist q :=
        (convex_setOf_isProbDist m).sum_mem (fun i _ ↦ hw'0 i) hw'1 (fun i _ ↦ hp i.succ)
      have hcomb : (∑ i : Fin k, w i.succ • p i.succ) = rest • q := by
        dsimp only [q, w']
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hrest]
      rw [hcomb, expectedScoringReward_affine_two_of_unbiased hn R P hP (hp 0) hq
        (hw0 0) hrest0 hsum_eq, ih w' (fun i ↦ p i.succ) hw'0 hw'1 (fun i ↦ hp i.succ),
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w']
      rw [← mul_assoc, mul_div_cancel₀ _ hrest]

private lemma pos_left_of_pmf {n m : ℕ} (F : PMF (Fin n × Fin m)) : 0 < n := by
  by_contra! h0
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
  subst hn0
  have hsum := sum_jointMatrix F
  simp at hsum

private lemma isIndependentPlay_fin_one {m : ℕ} (F : PMF (Fin 1 × Fin m)) :
    IsIndependentPlay F := by
  rw [isIndependentPlay_iff_prod_marginals]
  intro i j
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have hrow : (rowMarginal F 0).toReal = 1 := by
    have h1 := sum_rowMarginal_toReal F
    simpa using h1
  have hcol : (colMarginal F j).toReal = jointMatrix F 0 j := by
    rw [colMarginal_toReal]
    simp
  rw [hrow, one_mul, hcol]

/-- No nontrivial scoring-rule-based row mutual information admits a fixed-sample unbiased
estimator. -/
theorem no_fixed_sample_scoring_rule_mi {n m k : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (_hR : IsProperScoringRule R)
    (hest : ∃ g : (Fin k → Fin n × Fin m) → ℝ,
      IsUnbiasedEstimator g (fun F : PMF (Fin n × Fin m) ↦ valueOfInfo R F))
    (F : PMF (Fin n × Fin m)) :
    valueOfInfo R F = 0 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := Nat.lt_one_iff.mp hn0
    subst hn_eq
    exact absurd (pos_left_of_pmf F) (lt_irrefl 0)
  · exact valueOfInfo_eq_zero_of_isIndependentPlay R (isIndependentPlay_fin_one F)
  · rcases (exists_unbiasedEstimator_iff_exists_mvPolynomial
      (fun F : PMF (Fin n × Fin m) ↦ valueOfInfo R F)).mp hest with ⟨P, _, hP⟩
    have hP' : ∀ F' : PMF (Fin n × Fin m), valueOfInfo R F' = evalJointPoly P F' := hP
    rw [valueOfInfo_eq_sub_expectedScoringReward, ← sum_rowMarginal_smul_rowPosteriorVec F]
    rw [expectedScoringReward_affine_fin_of_unbiased hn2 R P hP' n
      (fun i ↦ (rowMarginal F i).toReal) (rowPosteriorVec F)
      (fun _ ↦ ENNReal.toReal_nonneg) (sum_rowMarginal_toReal F)
      (isProbDist_rowPosteriorVec F), sub_self]

end NoFixedSampleEstimator

/-! ### Strict Row Garblings and Strict Row Mutual Information -/

section StrictRowMutualInformation

/-- A row garbling `S` is strict for `F` if the posterior distribution
of the column action given the original row differs with positive probability from the posterior
distribution given the garbled row. -/
def IsStrictRowGarbling {k' n m : ℕ} (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) (F : PMF (Fin n × Fin m)) : Prop :=
  ∃ (i' : Fin k') (i : Fin n),
    (rowMarginal F i).toReal * S i' i ≠ 0 ∧
      rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i'

lemma isStrictRowGarbling_def {k' n m : ℕ} (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) (F : PMF (Fin n × Fin m)) :
    IsStrictRowGarbling S hS F =
      (∃ (i' : Fin k') (i : Fin n),
        (rowMarginal F i).toReal * S i' i ≠ 0 ∧
          rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i') :=
  (rfl)

lemma isStrictRowGarbling_iff {k' n m : ℕ} (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) (F : PMF (Fin n × Fin m)) :
    IsStrictRowGarbling S hS F ↔
      ∃ (i' : Fin k') (i : Fin n),
        (rowMarginal F i).toReal * S i' i ≠ 0 ∧
          rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i' :=
  Iff.rfl

lemma isStrictRowGarbling_iff_pos_prob {k' n m : ℕ} (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) (F : PMF (Fin n × Fin m)) :
    IsStrictRowGarbling S hS F ↔
      0 < ∑ i' : Fin k', ∑ i : Fin n,
        if rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i' then
          (rowMarginal F i).toReal * S i' i
        else 0 := by
  classical
  rcases (isColStochasticRect_iff S).mp hS with ⟨hSnonneg, _⟩
  have hnonneg :
      ∀ (i' : Fin k') (i : Fin n),
        0 ≤ if rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i' then
          (rowMarginal F i).toReal * S i' i else 0 := by
    intro i' i
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' i)
    · exact le_rfl
  constructor
  · rintro ⟨i', i, hprob, hne⟩
    have hpos :
        0 < if rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i' then
          (rowMarginal F i).toReal * S i' i else 0 := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
      exact lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' i)) (Ne.symm hprob)
    have hle1 :
        (if rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i' then
          (rowMarginal F i).toReal * S i' i else 0) ≤
        ∑ j : Fin n,
          if rowPosteriorVec F j ≠ rowPosteriorVec (rowGarble S hS F) i' then
            (rowMarginal F j).toReal * S i' j else 0 :=
      Finset.single_le_sum (fun j _ ↦ hnonneg i' j) (Finset.mem_univ i)
    have hle2 :
        (∑ j : Fin n,
          if rowPosteriorVec F j ≠ rowPosteriorVec (rowGarble S hS F) i' then
            (rowMarginal F j).toReal * S i' j else 0) ≤
        ∑ j' : Fin k', ∑ j : Fin n,
          if rowPosteriorVec F j ≠ rowPosteriorVec (rowGarble S hS F) j' then
            (rowMarginal F j).toReal * S j' j else 0 :=
      Finset.single_le_sum
        (fun j' _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg j' j) (Finset.mem_univ i')
    linarith
  · intro hsum_pos
    by_contra hnot
    have hterm0 : ∀ (i' : Fin k') (i : Fin n),
        rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i' →
          (rowMarginal F i).toReal * S i' i = 0 := by
      intro i' i hne
      by_contra hprob
      exact hnot ⟨i', i, hprob, hne⟩
    have hzero :
        (∑ i' : Fin k', ∑ i : Fin n,
          if rowPosteriorVec F i ≠ rowPosteriorVec (rowGarble S hS F) i' then
            (rowMarginal F i).toReal * S i' i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hne
      · exact hterm0 i' i hne
      · rfl
    linarith

/-- A row mutual information `G` is strict if the row data processing
inequality holds strictly for every strict row garbling. -/
def IsStrictRowMutualInformation {n m : ℕ} (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  IsRowMutualInformation G ∧
    ∀ (F : PMF (Fin n × Fin m)) (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsColStochasticRect S),
      IsStrictRowGarbling S hS F → G (rowGarble S hS F) < G F

lemma isStrictRowMutualInformation_def {n m : ℕ} (G : PMF (Fin n × Fin m) → ℝ) :
    IsStrictRowMutualInformation G =
      (IsRowMutualInformation G ∧
        ∀ (F : PMF (Fin n × Fin m)) (S : Matrix (Fin n) (Fin n) ℝ)
          (hS : IsColStochasticRect S),
          IsStrictRowGarbling S hS F → G (rowGarble S hS F) < G F) :=
  (rfl)

lemma isStrictRowMutualInformation_iff {n m : ℕ} (G : PMF (Fin n × Fin m) → ℝ) :
    IsStrictRowMutualInformation G ↔
      IsRowMutualInformation G ∧
        ∀ (F : PMF (Fin n × Fin m)) (S : Matrix (Fin n) (Fin n) ℝ)
          (hS : IsColStochasticRect S),
          IsStrictRowGarbling S hS F → G (rowGarble S hS F) < G F :=
  Iff.rfl

/-- Strict row data processing inequality for `valueOfInfo R` when `R` is strictly proper and `S`
is a strict row garbling for `F`. -/
theorem valueOfInfo_rowGarble_lt_of_strict {k' n m : ℕ} {R : (Fin m → ℝ) → Fin m → ℝ}
    (hR : IsStrictlyProperScoringRule R) {F : PMF (Fin n × Fin m)}
    {S : Matrix (Fin k') (Fin n) ℝ} (hS : IsColStochasticRect S)
    (hStrict : IsStrictRowGarbling S hS F) :
    valueOfInfo R (rowGarble S hS F) < valueOfInfo R F := by
  classical
  rcases (isColStochasticRect_iff S).mp hS with ⟨hSnonneg, hSsum⟩
  rcases hStrict with ⟨i'₀, i₀, hprob0, hne0⟩
  let F' := rowGarble S hS F
  have hprob0_pos : 0 < (rowMarginal F i₀).toReal * S i'₀ i₀ :=
    lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg (hSnonneg i'₀ i₀)) (Ne.symm hprob0)
  have hi'₀_pos : 0 < (rowMarginal F' i'₀).toReal := by
    rw [rowMarginal_rowGarble_toReal S hS F i'₀]
    have hle : (rowMarginal F i₀).toReal * S i'₀ i₀ ≤
        ∑ i : Fin n, (rowMarginal F i).toReal * S i'₀ i :=
      Finset.single_le_sum
        (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hSnonneg i'₀ i)) (Finset.mem_univ i₀)
    linarith
  rcases garbling_weights_prop hS hi'₀_pos.ne' with ⟨hw0, hw1, hwsum⟩
  let w : Fin n → ℝ :=
    fun i ↦ (rowMarginal F i).toReal * S i'₀ i / (rowMarginal F' i'₀).toReal
  have hw1' : ∑ i : Fin n, w i = 1 := hw1
  have hwsum' : ∑ i : Fin n, w i • rowPosteriorVec F i = rowPosteriorVec F' i'₀ := hwsum
  let supp : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ (rowMarginal F i).toReal * S i'₀ i ≠ 0
  have hi₀_supp : i₀ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hprob0⟩
  have hw_supp_pos : ∀ i ∈ supp, 0 < w i := by
    intro i hi
    have hne : (rowMarginal F i).toReal * S i'₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    refine lt_of_le_of_ne (hw0 i) fun h0 ↦ hne ?_
    dsimp only [w] at h0
    exact (div_eq_zero_iff.mp h0.symm).resolve_right hi'₀_pos.ne'
  have hw_not_supp : ∀ i : Fin n, i ∉ supp → w i = 0 := by
    intro i hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    dsimp only [w]
    rw [hi, zero_div]
  have hw1_supp : ∑ i ∈ supp, w i = 1 := by
    rw [← hw1']
    exact Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ hw_not_supp i hi
  have hwsum_supp : ∑ i ∈ supp, w i • rowPosteriorVec F i = rowPosteriorVec F' i'₀ := by
    rw [← hwsum']
    refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_
    rw [hw_not_supp i hi, zero_smul]
  have htwo : ∃ i₁ ∈ supp, ∃ i₂ ∈ supp, rowPosteriorVec F i₁ ≠ rowPosteriorVec F i₂ := by
    by_contra! hsame
    have hconst : ∑ i ∈ supp, w i • rowPosteriorVec F i = rowPosteriorVec F i₀ := by
      have hpt : ∀ i ∈ supp, w i • rowPosteriorVec F i = w i • rowPosteriorVec F i₀ :=
        fun i hi ↦ by rw [hsame i hi i₀ hi₀_supp]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_smul, hw1_supp, one_smul]
    rw [hwsum_supp] at hconst
    exact hne0 hconst.symm
  have hjensen_lt :
      expectedScoringReward R (rowPosteriorVec F' i'₀) <
        ∑ i ∈ supp, w i * expectedScoringReward R (rowPosteriorVec F i) := by
    rw [← hwsum_supp]
    exact (strictConvexOn_expectedScoringReward hR).map_sum_lt
      hw_supp_pos hw1_supp (fun i _ ↦ isProbDist_rowPosteriorVec F i) htwo
  have hterm_lt :
      (rowMarginal F' i'₀).toReal * expectedScoringReward R (rowPosteriorVec F' i'₀) <
        ∑ i : Fin n,
          ((rowMarginal F i).toReal * S i'₀ i) * expectedScoringReward R (rowPosteriorVec F i) := by
    have hmul := mul_lt_mul_of_pos_left hjensen_lt hi'₀_pos
    rw [Finset.mul_sum] at hmul
    have hsub :
        (∑ i ∈ supp,
          (rowMarginal F' i'₀).toReal * (w i * expectedScoringReward R (rowPosteriorVec F i))) =
        ∑ i : Fin n,
          ((rowMarginal F i).toReal * S i'₀ i) * expectedScoringReward R (rowPosteriorVec F i) := by
      have hpt :
          ∀ i : Fin n,
            (rowMarginal F' i'₀).toReal * (w i * expectedScoringReward R (rowPosteriorVec F i)) =
              ((rowMarginal F i).toReal * S i'₀ i) *
                expectedScoringReward R (rowPosteriorVec F i) := by
        intro i
        dsimp only [w]
        field_simp [hi'₀_pos.ne']
      simp_rw [hpt]
      refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, zero_mul]
    exact hmul.trans_eq hsub
  rw [valueOfInfo_eq_sub_expectedScoringReward, valueOfInfo_eq_sub_expectedScoringReward,
    garbling_prior]
  refine sub_lt_sub_right ?_ _
  have hsum_lt :
      (∑ i' : Fin k',
        (rowMarginal F' i').toReal * expectedScoringReward R (rowPosteriorVec F' i')) <
      ∑ i' : Fin k', ∑ i : Fin n,
        ((rowMarginal F i).toReal * S i' i) * expectedScoringReward R (rowPosteriorVec F i) :=
    Finset.sum_lt_sum
      (fun i' _ ↦ rowGarble_term_le hR.isProperScoringRule F S hS i')
      ⟨i'₀, Finset.mem_univ i'₀, hterm_lt⟩
  refine hsum_lt.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hSsum i, mul_one]

/-- For any strictly proper scoring rule `R`, `F ↦ valueOfInfo R F` is a strict row mutual
information. -/
theorem scoringRuleMI_isStrictRowMutualInformation {n m : ℕ}
    {R : (Fin m → ℝ) → Fin m → ℝ} (hR : IsStrictlyProperScoringRule R) :
    IsStrictRowMutualInformation (fun F : PMF (Fin n × Fin m) ↦ valueOfInfo R F) :=
  ⟨scoringRuleMI_isRowMutualInformation hR.isProperScoringRule,
    fun _ _ hS hStrict ↦ valueOfInfo_rowGarble_lt_of_strict hR hS hStrict⟩

/-- Nontrivial separation witness on `Fin 2 × Fin 2` for negative multiclass Brier score:
exhibits a strictly proper scoring rule `R`, a joint distribution `F`, and a strict row garbling
`S` with `valueOfInfo R (rowGarble S hS F) < valueOfInfo R F`. -/
theorem exists_strictRowGarbling_valueOfInfo_lt :
    ∃ (R : (Fin 2 → ℝ) → Fin 2 → ℝ) (F : PMF (Fin 2 × Fin 2))
      (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsColStochasticRect S),
      IsStrictlyProperScoringRule R ∧
        IsStrictRowGarbling S hS F ∧
          valueOfInfo R (rowGarble S hS F) < valueOfInfo R F := by
  let R : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p j ↦ - Statistics.multiclassBrierLoss p j
  have hR : IsStrictlyProperScoringRule R := by
    rw [isStrictlyProperScoringRule_iff_isStrictlyProperLoss]
    simpa [R] using Statistics.isStrictlyProperLoss_multiclassBrierLoss (𝒴 := Fin 2)
  let Fmat : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  have hFmat : IsJointMatrix Fmat := by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Fmat]
    · simp [Fin.sum_univ_two, Fmat]
      norm_num
  let F : PMF (Fin 2 × Fin 2) := ofJointMatrix Fmat hFmat
  let S : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 2
  have hS : IsColStochasticRect S := by
    rw [isColStochasticRect_iff]
    refine ⟨fun _ _ ↦ by norm_num, fun _ ↦ ?_⟩
    simp [S]
  have hStrict : IsStrictRowGarbling S hS F := by
    refine ⟨0, 0, ?_, ?_⟩
    · have hrow0 : (rowMarginal F 0).toReal = 1 / 2 := by
        rw [rowMarginal_toReal, Fin.sum_univ_two, jointMatrix_ofJointMatrix]
        simp [Fmat]
      rw [hrow0]
      norm_num
    · intro heq
      have h0 := congrFun heq 0
      have hrow0 : (rowMarginal F 0).toReal = 1 / 2 := by
        rw [rowMarginal_toReal, Fin.sum_univ_two, jointMatrix_ofJointMatrix]
        simp [Fmat]
      have hne0 : rowMarginal F 0 ≠ 0 := fun h0' ↦ by simp [h0'] at hrow0
      have hpost0 : rowPosteriorVec F 0 0 = 1 := by
        rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hne0, jointMatrix_ofJointMatrix, hrow0]
        simp [Fmat]
      have hrowG0 : (rowMarginal (rowGarble S hS F) 0).toReal = 1 / 2 := by
        rw [rowMarginal_rowGarble_toReal, Fin.sum_univ_two]
        have hrow1 : (rowMarginal F 1).toReal = 1 / 2 := by
          rw [rowMarginal_toReal, Fin.sum_univ_two, jointMatrix_ofJointMatrix]
          simp [Fmat]
        rw [hrow0, hrow1]
        norm_num [S]
      have hneG0 : rowMarginal (rowGarble S hS F) 0 ≠ 0 := fun h0' ↦ by simp [h0'] at hrowG0
      have hpostG0 : rowPosteriorVec (rowGarble S hS F) 0 0 = 1 / 2 := by
        rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hneG0, jointMatrix_rowGarble,
          Matrix.mul_apply, Fin.sum_univ_two, jointMatrix_ofJointMatrix, hrowG0]
        simp [Fmat, S]
      linarith
  exact ⟨R, F, S, hS, hR, hStrict, valueOfInfo_rowGarble_lt_of_strict hR hS hStrict⟩

end StrictRowMutualInformation

end

end Papers.arxiv_2608_16838

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phalguni Nanda, Zaiwei Chen, "Natural
   Policy Gradient as Doubly Smoothed Policy Iteration: A Bellman-Operator Framework",
   arXiv:2605.10671 (v1), https://arxiv.org/abs/2605.10671. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Papers.arxiv_2605_10671.DiscountedMDP

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Natural Policy Gradient and Doubly Smoothed Policy Iteration with Linear Function Approximation

Formalization of natural policy gradient (NPG) and doubly smoothed policy iteration (DSPI) under
linear function approximation for discounted Markov decision processes, their exact
policy-sequence equivalence, almost-monotonic policy improvement, almost-contractive value
recursion, and distribution-free global geometric finite-time convergence bounds.

## Main declarations

- `linEval`, `logLinearPolicy`, `toReal_logLinearPolicy_apply`, `visitationDist`,
  `visitationDist_nonneg`, `visitationDist_pos`, `sum_visitationDist_eq_one`, `lfaRegressionLoss`,
  `IsLFARegressionMin`, `lfaMinWeight`, `isLFARegressionMin_lfaMinWeight`,
  `exists_isLFARegressionMin`, `eq_of_isLFARegressionMin`: linear feature evaluation, log-linear
  policy parameterization, discounted state visitation distribution, weighted least-squares
  regression loss, constructive Moore–Penrose attainment, and uniqueness under full-column-rank
  features.
- `lfaWbar`, `IsQNPG`, `isQNPG_iff_logLinearPolicy`, `qnpgSeq`, `isQNPG_qnpgSeq`,
  `IsDSPILFAExplicit`, `IsDSPILFABellman`, `isDSPILFABellman_of_isDSPILFAExplicit`,
  `IsDSPILFAAlg`, `isDSPILFAExplicit_of_isQNPG`, `isQNPG_of_isDSPILFAExplicit_shannon`,
  `eq_of_isDSPILFAExplicit_shannon_of_isQNPG`: NPG and DSPI algorithms with linear function
  approximation and their exact policy-sequence equivalence.
- `qFunc_le_bellmanQ_add_lfa`, `lfa_qFunc_almost_mono`, `lfaDelta`, `lfaWbar_le_qFunc_add_delta`,
  `norm_qStar_sub_lfaWbar_succ_le`, `norm_vStar_sub_vFunc_succ_le_lfaWbar`,
  `norm_qStar_sub_lfaWbar_one_le`, `norm_vStar_sub_vFunc_le_of_isDSPILFAExplicit`,
  `norm_vStar_sub_vFunc_le_of_isDSPILFAAlg`, `norm_vStar_sub_vFunc_le_of_isQNPG`,
  `norm_vStar_sub_vFunc_le_xi_add_of_isQNPG`: technical lemmas and finite-time convergence rates
  and iteration complexity bounds for DSPI and NPG with linear function approximation.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`),
:
- Log-linear policy parameterization and discounted state visitation distribution:
  `linEval`, `logLinearPolicy`, `toReal_logLinearPolicy_apply`, `visitationDist`,
  `visitationDist_nonneg`, `visitationDist_pos`, `sum_visitationDist_eq_one`.
- : `lfaRegressionLoss`, `IsLFARegressionMin`, `lfaMinWeight`,
  `isLFARegressionMin_lfaMinWeight`, `exists_isLFARegressionMin`, `eq_of_isLFARegressionMin`,
  `IsQNPG`, `isQNPG_iff_logLinearPolicy`, `qnpgSeq`, `isQNPG_qnpgSeq`.
- : `lfaWbar`, `IsDSPILFAExplicit`, `IsDSPILFABellman`, `IsDSPILFAAlg`.
- : `isDSPILFAExplicit_of_isQNPG`,
  `isQNPG_of_isDSPILFAExplicit_shannon`, `linEval_theta_succ_eq_sum`,
  `theta_succ_eq_of_injective_linEval`, `eq_of_isDSPILFAExplicit_shannon_of_isQNPG`.
- : `qFunc_le_bellmanQ_add_lfa`,
  `lfa_qFunc_almost_mono`.
- : `lfaDelta`,
  `lfaWbar_le_qFunc_add_delta`.
- :
  `norm_qStar_sub_lfaWbar_succ_le`.
- :
  `norm_vStar_sub_vFunc_succ_le_lfaWbar`, `norm_qStar_sub_lfaWbar_one_le`.
- :
  `norm_vStar_sub_vFunc_le_of_isDSPILFAExplicit`, `norm_vStar_sub_vFunc_le_of_isDSPILFAAlg`.
- : `norm_vStar_sub_vFunc_le_of_isQNPG`,
  `norm_vStar_sub_vFunc_le_xi_add_of_isQNPG`.

## Formalization Notes

None. All finite-time bounds hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_10671

section Helpers

private lemma abs_apply_le_norm2_lfa {S A : Type*} [Fintype S] [Fintype A] (f : S → A → ℝ)
    (s : S) (a : A) : |f s a| ≤ ‖f‖ := by
  have h1 := norm_le_pi_norm f s
  have h2 := norm_le_pi_norm (f s) a
  rw [Real.norm_eq_abs] at h2
  exact h2.trans h1

private lemma sum_pmf_mul_const_lfa {ι : Type*} [Fintype ι] (p : PMF ι) (c : ℝ) :
    ∑ i : ι, (p i).toReal * c = c := by
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma sum_pmf_mul_le_lfa {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, f i ≤ C) : ∑ i : ι, (p i).toReal * f i ≤ C :=
  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg).trans_eq
    (sum_pmf_mul_const_lfa p C)

private lemma bddAbove_smooth_range_lfa {A : Type*} [Fintype A] {ν : PMF A → ℝ} {η : ℝ}
    (hη₀ : 0 ≤ η) (hν : BddAbove (Set.range ν)) (q : A → ℝ) :
    BddAbove (Set.range fun μ : PMF A ↦ (∑ a : A, (μ a).toReal * q a) + η * ν μ) := by
  obtain ⟨C, hC⟩ := hν
  refine ⟨(∑ a : A, |q a|) + η * C, fun x ⟨μ, hx⟩ ↦ ?_⟩
  rw [← hx]
  have h1 : ∑ a : A, (μ a).toReal * q a ≤ ∑ a : A, |q a| := Finset.sum_le_sum fun a _ ↦
    (mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg).trans
      ((mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one a))
        (abs_nonneg _)).trans_eq (one_mul _))
  linarith [mul_le_mul_of_nonneg_left (hC ⟨μ, rfl⟩) hη₀]

end Helpers

/-! ### Linear Feature Map, Log-Linear Policies, Visitation Distribution, and Regression -/

section FeatureAndRegression

variable {S A ι : Type*}

/-- Linear feature evaluation $[\Phi w](s, a) = \sum_{j \in \iota} \Phi(s, a, j)\,w(j)$. -/
def linEval [Fintype ι] (Φ : S → A → ι → ℝ) (w : ι → ℝ) (s : S) (a : A) : ℝ :=
  ∑ j : ι, Φ s a j * w j

/-- Definitional unfolding of `linEval`. -/
lemma linEval_def [Fintype ι] (Φ : S → A → ι → ℝ) (w : ι → ℝ) :
    linEval Φ w = fun s a ↦ ∑ j : ι, Φ s a j * w j := (rfl)

/-- Pointwise evaluation formula for `linEval`. -/
@[simp, grind =]
lemma linEval_apply [Fintype ι] (Φ : S → A → ι → ℝ) (w : ι → ℝ) (s : S) (a : A) :
    linEval Φ w s a = ∑ j : ι, Φ s a j * w j := (rfl)

/-- Evaluating `linEval Φ` at `0` gives the zero state-action function. -/
@[simp, grind =]
lemma linEval_zero [Fintype ι] (Φ : S → A → ι → ℝ) : linEval Φ 0 = 0 := by
  ext s a; simp [linEval_apply]

/-- Additivity of `linEval Φ` in the parameter vector. -/
lemma linEval_add [Fintype ι] (Φ : S → A → ι → ℝ) (w₁ w₂ : ι → ℝ) :
    linEval Φ (w₁ + w₂) = linEval Φ w₁ + linEval Φ w₂ := by
  ext s a; simp [linEval_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `linEval Φ` in the parameter vector. -/
lemma linEval_smul [Fintype ι] (Φ : S → A → ι → ℝ) (c : ℝ) (w : ι → ℝ) :
    linEval Φ (c • w) = c • linEval Φ w := by
  ext s a
  simp only [linEval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Log-linear (Boltzmann–Gibbs) policy $\pi_\theta(\cdot \mid s)$ induced by feature map $\Phi$
and parameter vector $\theta \in \mathbb{R}^\iota$. -/
def logLinearPolicy [Fintype A] [Nonempty A] [Fintype ι] (Φ : S → A → ι → ℝ) (θ : ι → ℝ)
    (s : S) : PMF A :=
  ProbabilityTheory.gibbsPMF 1 (linEval Φ θ s)

/-- Definitional unfolding of `logLinearPolicy`. -/
lemma logLinearPolicy_def [Fintype A] [Nonempty A] [Fintype ι] (Φ : S → A → ι → ℝ) (θ : ι → ℝ) :
    logLinearPolicy Φ θ = fun s ↦ ProbabilityTheory.gibbsPMF 1 (linEval Φ θ s) := (rfl)

/-- State-level evaluation formula for `logLinearPolicy`. -/
@[simp, grind =]
lemma logLinearPolicy_apply [Fintype A] [Nonempty A] [Fintype ι] (Φ : S → A → ι → ℝ) (θ : ι → ℝ)
    (s : S) :
    logLinearPolicy Φ θ s = ProbabilityTheory.gibbsPMF 1 (linEval Φ θ s) := (rfl)

/-- Real probability mass formula
$\pi_\theta(a \mid s) = \exp(\phi_{s, a}^\top \theta) / \sum_{a'} \exp(\phi_{s, a'}^\top \theta)$
for `logLinearPolicy`. -/
@[grind =]
theorem toReal_logLinearPolicy_apply [Fintype A] [Nonempty A] [Fintype ι] (Φ : S → A → ι → ℝ)
    (θ : ι → ℝ) (s : S) (a : A) :
    (logLinearPolicy Φ θ s a).toReal =
      Real.exp (∑ j : ι, Φ s a j * θ j) / ∑ a' : A, Real.exp (∑ j : ι, Φ s a' j * θ j) := by
  rw [logLinearPolicy_apply, ProbabilityTheory.toReal_gibbsPMF_apply,
    ProbabilityTheory.gibbsWeight_def]
  simp [linEval_apply]

/-- Discounted state visitation distribution $d_\rho^\pi(s) = (1 - \gamma)\,\rho_\pi(s)$ with
initial state distribution $\rho \in \Delta(S)$. -/
def visitationDist [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) (s : S) : ℝ :=
  (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun u ↦ (ρ u).toReal) π s

/-- Definitional unfolding of `visitationDist`. -/
lemma visitationDist_def [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) :
    visitationDist P hγ₀ hγ₁ ρ π = fun s ↦
      (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun u ↦ (ρ u).toReal) π s := (rfl)

/-- Pointwise evaluation formula for `visitationDist`. -/
@[simp, grind =]
lemma visitationDist_apply [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) (s : S) :
    visitationDist P hγ₀ hγ₁ ρ π s =
      (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun u ↦ (ρ u).toReal) π s := (rfl)

/-- Nonnegativity $0 \le d_\rho^\pi(s)$ of the discounted state visitation distribution. -/
theorem visitationDist_nonneg [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) (s : S) :
    0 ≤ visitationDist P hγ₀ hγ₁ ρ π s :=
  mul_nonneg (sub_pos.mpr hγ₁).le
    (ProbabilityTheory.stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s)

/-- Strict positivity $d_\rho^\pi(s) > 0$ of the discounted state visitation distribution whenever
the initial state distribution $\rho$ has full support (`∀ s, 0 < ρ s`). -/
theorem visitationDist_pos [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {ρ : PMF S} (hρ : ∀ s, 0 < ρ s) (π : S → PMF A) (s : S) :
    0 < visitationDist P hγ₀ hγ₁ ρ π s := by
  have hflow := ProbabilityTheory.stateOccupancy_flow_eq P hγ₀ hγ₁ (fun u ↦ (ρ u).toReal) π s
  have hsum_nn : 0 ≤ γ * ∑ s' : S, ∑ a : A,
      ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun u ↦ (ρ u).toReal) π s' *
        (π s' a).toReal * (P s' a s).toReal :=
    mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (mul_nonneg
        (ProbabilityTheory.stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s')
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  have hρ_pos : 0 < (ρ s).toReal := ENNReal.toReal_pos (hρ s).ne' (PMF.apply_ne_top ρ s)
  rw [visitationDist_apply]
  exact mul_pos (sub_pos.mpr hγ₁) (by linarith)

/-- Normalization $\sum_{s \in S} d_\rho^\pi(s) = 1$ of the discounted state visitation
distribution. -/
@[grind =]
theorem sum_visitationDist_eq_one [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) :
    ∑ s : S, visitationDist P hγ₀ hγ₁ ρ π s = 1 := by
  let occ := ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun u ↦ (ρ u).toReal) π
  have hflow : ∑ s' : S, (occ s' -
      γ * ∑ s : S, ∑ a : A, occ s * (π s a).toReal * (P s a s').toReal) = 1 :=
    (Finset.sum_congr rfl fun s' _ ↦
      ProbabilityTheory.stateOccupancy_flow_eq P hγ₀ hγ₁ (fun u ↦ (ρ u).toReal) π s').trans
      (PMF.sum_toReal_eq_one ρ)
  have htrans : ∑ s' : S, ∑ s : S, ∑ a : A, occ s * (π s a).toReal * (P s a s').toReal =
      ∑ s : S, occ s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htrans] at hflow
  have hsum_v : ∑ s : S, visitationDist P hγ₀ hγ₁ ρ π s = (1 - γ) * ∑ s : S, occ s :=
    (Finset.mul_sum Finset.univ occ (1 - γ)).symm
  linarith

/-- Weighted least-squares $Q$-regression objective
$\mathbb{E}_{s \sim d_\rho^\pi,\,a \sim \pi(\cdot \mid s)}[(Q^\pi(s, a) - \phi_{s, a}^\top w)^2]$.
-/
def lfaRegressionLoss [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (π : S → PMF A)
    (w : ι → ℝ) : ℝ :=
  ∑ s : S, ∑ a : A, visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal *
    (qFunc P r hγ₀ hγ₁ π s a - linEval Φ w s a) ^ 2

/-- Definitional unfolding of `lfaRegressionLoss`. -/
lemma lfaRegressionLoss_def [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S)
    (π : S → PMF A) :
    lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π = fun w ↦
      ∑ s : S, ∑ a : A, visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal *
        (qFunc P r hγ₀ hγ₁ π s a - linEval Φ w s a) ^ 2 := (rfl)

/-- Evaluation formula for `lfaRegressionLoss` at `w`. -/
@[simp, grind =]
lemma lfaRegressionLoss_apply [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S)
    (π : S → PMF A) (w : ι → ℝ) :
    lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π w =
      ∑ s : S, ∑ a : A, visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal *
        (qFunc P r hγ₀ hγ₁ π s a - linEval Φ w s a) ^ 2 := (rfl)

/-- Nonnegativity of `lfaRegressionLoss`. -/
theorem lfaRegressionLoss_nonneg [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S)
    (π : S → PMF A) (w : ι → ℝ) :
    0 ≤ lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π w :=
  Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (visitationDist_nonneg P hγ₀ hγ₁ ρ π s) ENNReal.toReal_nonneg)
      (sq_nonneg _)

/-- Predicate expressing that `wStar` minimizes `lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π`. -/
def IsLFARegressionMin [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (π : S → PMF A)
    (wStar : ι → ℝ) : Prop :=
  ∀ w : ι → ℝ, lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π wStar ≤ lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π w

/-- Definitional unfolding of `IsLFARegressionMin`. -/
lemma isLFARegressionMin_def [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S)
    (π : S → PMF A) (wStar : ι → ℝ) :
    IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ π wStar =
      (∀ w : ι → ℝ, lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π wStar ≤
        lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π w) := (rfl)

/-- Simplification characterization of `IsLFARegressionMin`. -/
@[simp, grind =]
lemma isLFARegressionMin_iff [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S)
    (π : S → PMF A) (wStar : ι → ℝ) :
    IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ π wStar ↔
      ∀ w : ι → ℝ,
        lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π wStar ≤ lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π w :=
  Iff.rfl

private def lfaWeightMatrix [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (π : S → PMF A) : Matrix (S × A) ι ℝ :=
  fun sa j ↦
    Real.sqrt (visitationDist P hγ₀ hγ₁ ρ π sa.1 * (π sa.1 sa.2).toReal) * Φ sa.1 sa.2 j

private def lfaWeightTarget [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A) : EuclideanSpace ℝ (S × A) :=
  WithLp.toLp 2 fun sa ↦
    Real.sqrt (visitationDist P hγ₀ hγ₁ ρ π sa.1 * (π sa.1 sa.2).toReal) *
      qFunc P r hγ₀ hγ₁ π sa.1 sa.2

private lemma norm_lfaWeightMatrix_sub_sq [Fintype S] [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Φ : S → A → ι → ℝ) (ρ : PMF S) (π : S → PMF A) (w : ι → ℝ) :
    ‖(lfaWeightMatrix P hγ₀ hγ₁ Φ ρ π).toEuclideanLin (WithLp.toLp 2 w) -
        lfaWeightTarget P r hγ₀ hγ₁ ρ π‖ ^ 2 =
      lfaRegressionLoss P r hγ₀ hγ₁ Φ ρ π w := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, lfaRegressionLoss_apply]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hμ : 0 ≤ visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal :=
    mul_nonneg (visitationDist_nonneg P hγ₀ hγ₁ ρ π s) ENNReal.toReal_nonneg
  have hcoord : ((lfaWeightMatrix P hγ₀ hγ₁ Φ ρ π).toEuclideanLin (WithLp.toLp 2 w) -
      lfaWeightTarget P r hγ₀ hγ₁ ρ π) (s, a) =
      Real.sqrt (visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal) *
        (linEval Φ w s a - qFunc P r hγ₀ hγ₁ π s a) := by
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, lfaWeightMatrix, lfaWeightTarget, linEval_apply]
    have hsum : ∑ j : ι,
        Real.sqrt (visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal) * Φ s a j * w j =
        ∑ j : ι, Real.sqrt (visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal) *
          (Φ s a j * w j) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, ← Finset.mul_sum]
    ring
  rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hμ]
  ring

/-- Canonical minimum-Euclidean-norm minimizer $w^* = (A^\dagger b)$ of `lfaRegressionLoss`
constructed via the Moore–Penrose pseudoinverse. -/
def lfaMinWeight [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (π : S → PMF A) :
    ι → ℝ := by
  classical
  exact ((lfaWeightMatrix P hγ₀ hγ₁ Φ ρ π).pinv.toEuclideanLin
    (lfaWeightTarget P r hγ₀ hγ₁ ρ π)).ofLp

/-- Constructive Moore–Penrose attainment: `lfaMinWeight` minimizes `lfaRegressionLoss` for every
feature map $\Phi$, initial distribution $\rho$, and policy $\pi$. -/
theorem isLFARegressionMin_lfaMinWeight [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S)
    (π : S → PMF A) :
    IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ π (lfaMinWeight P r hγ₀ hγ₁ Φ ρ π) := by
  classical
  intro w
  rw [← norm_lfaWeightMatrix_sub_sq P r hγ₀ hγ₁ Φ ρ π (lfaMinWeight P r hγ₀ hγ₁ Φ ρ π),
    ← norm_lfaWeightMatrix_sub_sq P r hγ₀ hγ₁ Φ ρ π w]
  have hw : WithLp.toLp 2 (lfaMinWeight P r hγ₀ hγ₁ Φ ρ π) =
      (lfaWeightMatrix P hγ₀ hγ₁ Φ ρ π).pinv.toEuclideanLin
        (lfaWeightTarget P r hγ₀ hγ₁ ρ π) := rfl
  rw [hw]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.isLeastSquaresSol_pinv (lfaWeightMatrix P hγ₀ hγ₁ Φ ρ π)
      (lfaWeightTarget P r hγ₀ hγ₁ ρ π) (WithLp.toLp 2 w)) 2

/-- Existence of a minimizer $w^* \in \mathbb{R}^\iota$ for `lfaRegressionLoss`. -/
theorem exists_isLFARegressionMin [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S)
    (π : S → PMF A) :
    ∃ wStar : ι → ℝ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ π wStar :=
  ⟨lfaMinWeight P r hγ₀ hγ₁ Φ ρ π, isLFARegressionMin_lfaMinWeight P r hγ₀ hγ₁ Φ ρ π⟩

/-- Uniqueness of the `IsLFARegressionMin` solution when `linEval Φ` is injective (linearly
independent feature columns) and every state-action pair has positive visitation weight. -/
theorem eq_of_isLFARegressionMin [Fintype S] [Fintype A] [Fintype ι] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Φ : S → A → ι → ℝ}
    (hΦ : Function.Injective (linEval Φ)) {ρ : PMF S} {π : S → PMF A}
    (hpos : ∀ s a, 0 < visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal)
    {w₁ w₂ : ι → ℝ} (hw₁ : IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ π w₁)
    (hw₂ : IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ π w₂) :
    w₁ = w₂ := by
  classical
  let M := lfaWeightMatrix P hγ₀ hγ₁ Φ ρ π
  let b := lfaWeightTarget P r hγ₀ hγ₁ ρ π
  have hls₁ : M.IsLeastSquaresSol b (WithLp.toLp 2 w₁) := fun y ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy : WithLp.toLp 2 y.ofLp = y := rfl
    rw [← hy, norm_lfaWeightMatrix_sub_sq, norm_lfaWeightMatrix_sub_sq]
    exact hw₁ y.ofLp
  have hls₂ : M.IsLeastSquaresSol b (WithLp.toLp 2 w₂) := fun y ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy : WithLp.toLp 2 y.ofLp = y := rfl
    rw [← hy, norm_lfaWeightMatrix_sub_sq, norm_lfaWeightMatrix_sub_sq]
    exact hw₂ y.ofLp
  have heqM : M.toEuclideanLin (WithLp.toLp 2 w₁) = M.toEuclideanLin (WithLp.toLp 2 w₂) :=
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls₁).trans
      (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls₂).symm
  refine hΦ ?_
  ext s a
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v (s, a)) heqM
  have heval : ∀ w : ι → ℝ, (M.toEuclideanLin (WithLp.toLp 2 w)) (s, a) =
      Real.sqrt (visitationDist P hγ₀ hγ₁ ρ π s * (π s a).toReal) * linEval Φ w s a := fun w ↦ by
    simp only [M, lfaWeightMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, linEval_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heval w₁, heval w₂] at hcoord
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hpos s a)).ne' hcoord

end FeatureAndRegression

/-! ### Algorithms Q-NPG and DSPI-LFA and Their Equivalence -/

section AlgorithmsAndEquivalence

variable {S A ι : Type*}

/-- Running weighted average $\bar{W}_k$ of state-action approximations $W_k^*$:
$\bar{W}_0 = 0$ and $\bar{W}_{k+1} = (1 - \beta_k)\bar{W}_k + \beta_k W_k^*$. -/
def lfaWbar (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => 0
  | k + 1 => fun s a ↦ (1 - β k) * lfaWbar β WStar k s a + β k * WStar k s a

/-- Definitional unfolding of `lfaWbar`. -/
lemma lfaWbar_def (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) :
    lfaWbar β WStar 0 = 0 ∧ ∀ k s a,
      lfaWbar β WStar (k + 1) s a = (1 - β k) * lfaWbar β WStar k s a + β k * WStar k s a :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- Zero-step initialization $\bar{W}_0 = 0$ of `lfaWbar`. -/
@[simp, grind =]
lemma lfaWbar_zero (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) : lfaWbar β WStar 0 = 0 := (rfl)

/-- Step-`(k + 1)` evaluation formula for `lfaWbar`. -/
@[simp, grind =]
lemma lfaWbar_apply (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) (k : ℕ) (s : S) (a : A) :
    lfaWbar β WStar (k + 1) s a = (1 - β k) * lfaWbar β WStar k s a + β k * WStar k s a := (rfl)

/-- Function-level recursion step for `lfaWbar`. -/
lemma lfaWbar_succ (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) (k : ℕ) :
    lfaWbar β WStar (k + 1) =
      fun s a ↦ (1 - β k) * lfaWbar β WStar k s a + β k * WStar k s a := (rfl)

section FintypeSA
variable [Fintype S] [Fintype A]

/-- Natural Policy Gradient with Linear Function Approximation (Q-NPG) iterate predicate. -/
def IsQNPG [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) (θ wStar : ℕ → ι → ℝ) (π : ℕ → S → PMF A) :
    Prop :=
  (θ 0 = 0) ∧
    (∀ (s : S) (μ : PMF A),
      InformationTheory.pmfShannonEntropyReal μ ≤
        InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧
    (∀ k : ℕ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ (π k) (wStar k)) ∧
    (∀ (k : ℕ) (j : ι), θ (k + 1) j = θ k j + α k * wStar k j) ∧
    (∀ (k : ℕ) (s : S) (μ : PMF A),
      (∑ a : A, (μ a).toReal * linEval Φ (θ (k + 1)) s a) +
          InformationTheory.pmfShannonEntropyReal μ ≤
        (∑ a : A, (π (k + 1) s a).toReal * linEval Φ (θ (k + 1)) s a) +
          InformationTheory.pmfShannonEntropyReal (π (k + 1) s))

/-- Definitional unfolding of `IsQNPG`. -/
lemma isQNPG_def [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) (θ wStar : ℕ → ι → ℝ)
    (π : ℕ → S → PMF A) :
    IsQNPG P r hγ₀ hγ₁ Φ ρ α θ wStar π =
      ((θ 0 = 0) ∧
        (∀ (s : S) (μ : PMF A),
          InformationTheory.pmfShannonEntropyReal μ ≤
            InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧
        (∀ k : ℕ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ (π k) (wStar k)) ∧
        (∀ (k : ℕ) (j : ι), θ (k + 1) j = θ k j + α k * wStar k j) ∧
        (∀ (k : ℕ) (s : S) (μ : PMF A),
          (∑ a : A, (μ a).toReal * linEval Φ (θ (k + 1)) s a) +
              InformationTheory.pmfShannonEntropyReal μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * linEval Φ (θ (k + 1)) s a) +
              InformationTheory.pmfShannonEntropyReal (π (k + 1) s))) := (rfl)

/-- Simplification characterization of `IsQNPG`. -/
@[simp, grind =]
lemma isQNPG_iff [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) (θ wStar : ℕ → ι → ℝ)
    (π : ℕ → S → PMF A) :
    IsQNPG P r hγ₀ hγ₁ Φ ρ α θ wStar π ↔
      (θ 0 = 0) ∧
        (∀ (s : S) (μ : PMF A),
          InformationTheory.pmfShannonEntropyReal μ ≤
            InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧
        (∀ k : ℕ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ (π k) (wStar k)) ∧
        (∀ (k : ℕ) (j : ι), θ (k + 1) j = θ k j + α k * wStar k j) ∧
        (∀ (k : ℕ) (s : S) (μ : PMF A),
          (∑ a : A, (μ a).toReal * linEval Φ (θ (k + 1)) s a) +
              InformationTheory.pmfShannonEntropyReal μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * linEval Φ (θ (k + 1)) s a) +
              InformationTheory.pmfShannonEntropyReal (π (k + 1) s)) := Iff.rfl

/-- Exact log-linear Boltzmann–Gibbs characterization of `IsQNPG`: $\pi_0$ is the uniform policy
and $\pi_{k+1} = \pi_{\theta_{k+1}}$ (`logLinearPolicy Φ (θ (k + 1))`). -/
theorem isQNPG_iff_logLinearPolicy [Nonempty A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ)
    (θ wStar : ℕ → ι → ℝ) (π : ℕ → S → PMF A) :
    IsQNPG P r hγ₀ hγ₁ Φ ρ α θ wStar π ↔
      (θ 0 = 0) ∧
        (∀ s : S, π 0 s = PMF.uniformFintype A) ∧
        (∀ k : ℕ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ (π k) (wStar k)) ∧
        (∀ (k : ℕ) (j : ι), θ (k + 1) j = θ k j + α k * wStar k j) ∧
        (∀ (k : ℕ) (s : S), π (k + 1) s = logLinearPolicy Φ (θ (k + 1)) s) := by
  have hinit : ∀ p : PMF A, (∀ μ : PMF A, InformationTheory.pmfShannonEntropyReal μ ≤
      InformationTheory.pmfShannonEntropyReal p) ↔ p = PMF.uniformFintype A := fun p ↦ ⟨fun h ↦ by
    have h1 := h (PMF.uniformFintype A)
    rw [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl] at h1
    exact (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).mp
      (le_antisymm (InformationTheory.pmfShannonEntropyReal_le_log_card p) h1),
    fun hp μ ↦ by
      rw [hp, (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
      exact InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
  have hstep : ∀ (q : A → ℝ) (p : PMF A), (∀ μ : PMF A,
      (∑ a : A, (μ a).toReal * q a) + InformationTheory.pmfShannonEntropyReal μ ≤
        (∑ a : A, (p a).toReal * q a) + InformationTheory.pmfShannonEntropyReal p) ↔
      p = ProbabilityTheory.gibbsPMF 1 q := fun q p ↦ by
    have hsoft : ∀ μ : PMF A, (∑ a : A, (μ a).toReal * q a) +
        InformationTheory.pmfShannonEntropyReal μ ≤ ProbabilityTheory.softMax 1 q := fun μ ↦ by
      simpa [InformationTheory.pmfShannonEntropyReal_def] using
        ProbabilityTheory.expectation_add_entropy_le_softMax zero_lt_one q μ
    have hg : (∑ a : A, (ProbabilityTheory.gibbsPMF 1 q a).toReal * q a) +
        InformationTheory.pmfShannonEntropyReal (ProbabilityTheory.gibbsPMF 1 q) =
        ProbabilityTheory.softMax 1 q := by
      have h0 := (ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
        zero_lt_one q (ProbabilityTheory.gibbsPMF 1 q)).mpr rfl
      simp only [InformationTheory.pmfShannonEntropyReal_def] at *; linarith
    refine ⟨fun hmax ↦ ?_, fun hp μ ↦ by rw [hp, hg]; exact hsoft μ⟩
    have h1 := hmax (ProbabilityTheory.gibbsPMF 1 q); rw [hg] at h1
    have h2 := hsoft p
    exact (ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
      zero_lt_one q p).mp (by
        simp only [InformationTheory.pmfShannonEntropyReal_def] at h1 h2; linarith)
  simp only [isQNPG_iff, logLinearPolicy_apply]
  exact ⟨fun ⟨hθ0, h0, hw, hθs, hs⟩ ↦
      ⟨hθ0, fun s ↦ (hinit _).mp (h0 s), hw, hθs, fun k s ↦ (hstep _ _).mp (hs k s)⟩,
    fun ⟨hθ0, h0, hw, hθs, hs⟩ ↦
      ⟨hθ0, fun s ↦ (hinit _).mpr (h0 s), hw, hθs, fun k s ↦ (hstep _ _).mpr (hs k s)⟩⟩

/-- Canonical constructive Q-NPG iterate sequence `k ↦ (θ_k, π_k)` using `lfaMinWeight` at each
iteration. -/
def qnpgSeq [Nonempty A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) :
    ℕ → (ι → ℝ) × (S → PMF A)
  | 0 => (0, fun _ ↦ PMF.uniformFintype A)
  | k + 1 =>
      let prev := qnpgSeq P r hγ₀ hγ₁ Φ ρ α k
      let wk := lfaMinWeight P r hγ₀ hγ₁ Φ ρ prev.2
      let θnext : ι → ℝ := fun j ↦ prev.1 j + α k * wk j
      (θnext, logLinearPolicy Φ θnext)

/-- Definitional unfolding of `qnpgSeq`. -/
lemma qnpgSeq_def [Nonempty A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) :
    qnpgSeq P r hγ₀ hγ₁ Φ ρ α 0 = (0, fun _ ↦ PMF.uniformFintype A) ∧ ∀ k,
      qnpgSeq P r hγ₀ hγ₁ Φ ρ α (k + 1) =
        let prev := qnpgSeq P r hγ₀ hγ₁ Φ ρ α k
        let wk := lfaMinWeight P r hγ₀ hγ₁ Φ ρ prev.2
        let θnext : ι → ℝ := fun j ↦ prev.1 j + α k * wk j
        (θnext, logLinearPolicy Φ θnext) := ⟨rfl, fun _ ↦ rfl⟩

/-- Initial iterate of `qnpgSeq`. -/
@[simp, grind =]
lemma qnpgSeq_zero [Nonempty A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) :
    qnpgSeq P r hγ₀ hγ₁ Φ ρ α 0 = (0, fun _ ↦ PMF.uniformFintype A) := (rfl)

/-- Step-`(k + 1)` formula for `qnpgSeq`. -/
@[simp, grind =]
lemma qnpgSeq_apply [Nonempty A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) (k : ℕ) :
    qnpgSeq P r hγ₀ hγ₁ Φ ρ α (k + 1) =
      let prev := qnpgSeq P r hγ₀ hγ₁ Φ ρ α k
      let wk := lfaMinWeight P r hγ₀ hγ₁ Φ ρ prev.2
      let θnext : ι → ℝ := fun j ↦ prev.1 j + α k * wk j
      (θnext, logLinearPolicy Φ θnext) := (rfl)

/-- The constructive sequence `qnpgSeq` satisfies `IsQNPG`. -/
theorem isQNPG_qnpgSeq [Nonempty A] [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (α : ℕ → ℝ) :
    IsQNPG P r hγ₀ hγ₁ Φ ρ α
      (fun k ↦ (qnpgSeq P r hγ₀ hγ₁ Φ ρ α k).1)
      (fun k ↦ lfaMinWeight P r hγ₀ hγ₁ Φ ρ (qnpgSeq P r hγ₀ hγ₁ Φ ρ α k).2)
      (fun k ↦ (qnpgSeq P r hγ₀ hγ₁ Φ ρ α k).2) := by
  rw [isQNPG_iff_logLinearPolicy]
  exact ⟨rfl, fun _ ↦ rfl, fun k ↦ isLFARegressionMin_lfaMinWeight P r hγ₀ hγ₁ Φ ρ _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

omit [Fintype S] in
/-- Explicit regularized greedy DSPI update predicate with general state-action approximations
`WStar : ℕ → S → A → ℝ`. -/
def IsDSPILFAExplicit (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ)
    (π : ℕ → S → PMF A) : Prop :=
  (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
    ∀ (k : ℕ) (s : S) (μ : PMF A),
      (∑ a : A, (μ a).toReal * lfaWbar β WStar (k + 1) s a) + dspiEta τ β k * ν μ ≤
        (∑ a : A, (π (k + 1) s a).toReal * lfaWbar β WStar (k + 1) s a) +
          dspiEta τ β k * ν (π (k + 1) s)

omit [Fintype S] in
/-- Definitional unfolding of `IsDSPILFAExplicit`. -/
lemma isDSPILFAExplicit_def (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ)
    (π : ℕ → S → PMF A) :
    IsDSPILFAExplicit ν τ β WStar π =
      ((∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ (k : ℕ) (s : S) (μ : PMF A),
          (∑ a : A, (μ a).toReal * lfaWbar β WStar (k + 1) s a) + dspiEta τ β k * ν μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * lfaWbar β WStar (k + 1) s a) +
              dspiEta τ β k * ν (π (k + 1) s)) := (rfl)

omit [Fintype S] in
/-- Simplification characterization of `IsDSPILFAExplicit`. -/
@[simp, grind =]
lemma isDSPILFAExplicit_iff (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ)
    (π : ℕ → S → PMF A) :
    IsDSPILFAExplicit ν τ β WStar π ↔
      (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ (k : ℕ) (s : S) (μ : PMF A),
          (∑ a : A, (μ a).toReal * lfaWbar β WStar (k + 1) s a) + dspiEta τ β k * ν μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * lfaWbar β WStar (k + 1) s a) +
              dspiEta τ β k * ν (π (k + 1) s) := Iff.rfl

/-- Smoothed Bellman-operator DSPI update predicate with general state-action approximations
`WStar : ℕ → S → A → ℝ`. -/
def IsDSPILFABellman (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) (π : ℕ → S → PMF A) : Prop :=
  (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
    ∀ k : ℕ,
      smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 1)) (lfaWbar β WStar (k + 1)) =
        smoothOptBellmanQ P r γ ν (dspiEta τ β k) (lfaWbar β WStar (k + 1))

/-- Definitional unfolding of `IsDSPILFABellman`. -/
lemma isDSPILFABellman_def (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) (π : ℕ → S → PMF A) :
    IsDSPILFABellman P r γ ν τ β WStar π =
      ((∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ k : ℕ,
          smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 1)) (lfaWbar β WStar (k + 1)) =
            smoothOptBellmanQ P r γ ν (dspiEta τ β k) (lfaWbar β WStar (k + 1))) := (rfl)

/-- Simplification characterization of `IsDSPILFABellman`. -/
@[simp, grind =]
lemma isDSPILFABellman_iff (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (WStar : ℕ → S → A → ℝ) (π : ℕ → S → PMF A) :
    IsDSPILFABellman P r γ ν τ β WStar π ↔
      (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ k : ℕ,
          smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 1)) (lfaWbar β WStar (k + 1)) =
            smoothOptBellmanQ P r γ ν (dspiEta τ β k) (lfaWbar β WStar (k + 1)) := Iff.rfl

/-- Explicit regularized greedy DSPI with approximations `WStar` implies `IsDSPILFABellman`. -/
theorem isDSPILFABellman_of_isDSPILFAExplicit (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    {ν : PMF A → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ j, β j ≤ 1)
    (hν : BddAbove (Set.range ν)) {WStar : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hdspi : IsDSPILFAExplicit ν τ β WStar π) :
    IsDSPILFABellman P r γ ν τ β WStar π := by
  refine ⟨hdspi.1, fun k ↦ ?_⟩
  ext s a
  rw [smoothBellmanQ_apply, smoothOptBellmanQ_apply]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ congr_arg _ (le_antisymm ?_ ?_).symm
  · exact csSup_le ⟨_, ⟨π (k + 1) s', rfl⟩⟩ fun y ⟨μ, hμ⟩ ↦ hμ ▸ hdspi.2 k s' μ
  · exact le_csSup (bddAbove_smooth_range_lfa (dspiEta_nonneg hτ hβ k) hν
      (lfaWbar β WStar (k + 1) s')) ⟨π (k + 1) s', rfl⟩

/-- Doubly Smoothed Policy Iteration with Linear Function Approximation (DSPI-LFA): combines
least-squares feature regression `IsLFARegressionMin` with `IsDSPILFAExplicit` for
$W_k^* = \Phi w_k^*$. -/
def IsDSPILFAAlg [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (wStar : ℕ → ι → ℝ) (π : ℕ → S → PMF A) : Prop :=
  (∀ k : ℕ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ (π k) (wStar k)) ∧
    IsDSPILFAExplicit ν τ β (fun k ↦ linEval Φ (wStar k)) π

/-- Definitional unfolding of `IsDSPILFAAlg`. -/
lemma isDSPILFAAlg_def [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (wStar : ℕ → ι → ℝ) (π : ℕ → S → PMF A) :
    IsDSPILFAAlg P r hγ₀ hγ₁ Φ ρ ν τ β wStar π =
      ((∀ k : ℕ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ (π k) (wStar k)) ∧
        IsDSPILFAExplicit ν τ β (fun k ↦ linEval Φ (wStar k)) π) := (rfl)

/-- Simplification characterization of `IsDSPILFAAlg`. -/
@[simp, grind =]
lemma isDSPILFAAlg_iff [Fintype ι] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (Φ : S → A → ι → ℝ) (ρ : PMF S) (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (wStar : ℕ → ι → ℝ) (π : ℕ → S → PMF A) :
    IsDSPILFAAlg P r hγ₀ hγ₁ Φ ρ ν τ β wStar π ↔
      (∀ k : ℕ, IsLFARegressionMin P r hγ₀ hγ₁ Φ ρ (π k) (wStar k)) ∧
        IsDSPILFAExplicit ν τ β (fun k ↦ linEval Φ (wStar k)) π := Iff.rfl

private lemma sum_alpha_pos_lfa {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) (k : ℕ) :
    0 < ∑ i ∈ Finset.range (k + 1), α i := by
  induction k with
  | zero => simpa using hα₀
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hα (k + 1)]

omit [Fintype S] [Fintype A] in
/-- Feature-space expansion $\Phi \theta_{k+1} = \sum_{i=0}^k \alpha_i (\Phi w_i^*)$ for any
parameter sequence satisfying $\theta_0 = 0$ and $\theta_{k+1} = \theta_k + \alpha_k w_k^*$. -/
theorem linEval_theta_succ_eq_sum [Fintype ι] (Φ : S → A → ι → ℝ) {α : ℕ → ℝ}
    {θ wStar : ℕ → ι → ℝ} (hθ0 : θ 0 = 0)
    (hθs : ∀ (k : ℕ) (j : ι), θ (k + 1) j = θ k j + α k * wStar k j)
    (k : ℕ) (s : S) (a : A) :
    linEval Φ (θ (k + 1)) s a = ∑ i ∈ Finset.range (k + 1), α i * linEval Φ (wStar i) s a := by
  induction k with
  | zero =>
    have h1 : θ 1 = α 0 • wStar 0 := by ext j; simp [hθs 0 j, hθ0]
    rw [h1, linEval_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_range_one]
  | succ k ih =>
    have hstep : θ (k + 2) = θ (k + 1) + α (k + 1) • wStar (k + 1) := by
      ext j; simp [hθs (k + 1) j]
    rw [show k + 1 + 1 = k + 2 from rfl, hstep, linEval_add, linEval_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ, ih]

omit [Fintype S] [Fintype A] in
/-- Converse parameter-recursion characterization: when `linEval Φ` is injective (linearly
independent columns of $\Phi$), the feature-space recursion
$\Phi \theta_{k+1} = \Phi \theta_k + \alpha_k (\Phi w_k^*)$ implies
$\theta_{k+1} = \theta_k + \alpha_k w_k^*$. -/
theorem theta_succ_eq_of_injective_linEval [Fintype ι] {Φ : S → A → ι → ℝ}
    (hΦ : Function.Injective (linEval Φ)) {α : ℕ → ℝ} {θ wStar : ℕ → ι → ℝ}
    (hΘ : ∀ (k : ℕ) (s : S) (a : A),
      linEval Φ (θ (k + 1)) s a = linEval Φ (θ k) s a + α k * linEval Φ (wStar k) s a) :
    ∀ (k : ℕ) (j : ι), θ (k + 1) j = θ k j + α k * wStar k j := fun k j ↦ by
  have heq : linEval Φ (θ (k + 1)) = linEval Φ (θ k + α k • wStar k) := by
    ext s a
    rw [linEval_add, linEval_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, hΘ k s a]
  exact congr_fun (hΦ heq) j

omit [Fintype S] [Fintype A] in
private lemma lfa_alpha_identities {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k)
    (WStar : ℕ → S → A → ℝ) :
    (∀ (k : ℕ) (s : S) (a : A),
      lfaWbar (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i) WStar (k + 1) s a =
        (∑ i ∈ Finset.range (k + 1), α i * WStar i s a) / ∑ i ∈ Finset.range (k + 1), α i) ∧
    (∀ k : ℕ, dspiEta (α 0)⁻¹ (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i) k =
        (∑ i ∈ Finset.range (k + 1), α i)⁻¹) := by
  have hS : ∀ k, 0 < ∑ i ∈ Finset.range (k + 1), α i := sum_alpha_pos_lfa hα₀ hα
  have h1β : ∀ k, 1 - α (k + 1) / ∑ i ∈ Finset.range (k + 2), α i =
      (∑ i ∈ Finset.range (k + 1), α i) / ∑ i ∈ Finset.range (k + 2), α i := fun k ↦ by
    have hne := (hS (k + 1)).ne'
    field_simp [hne]; rw [Finset.sum_range_succ α (k + 1)]; ring
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · induction k with
    | zero =>
      intro s a
      simp [lfaWbar_apply, div_self hα₀.ne', mul_div_cancel_left₀ _ hα₀.ne']
    | succ k ih =>
      intro s a
      rw [lfaWbar_apply, ih s a, show k + 1 + 1 = k + 2 from rfl, h1β k]
      have h1 := (hS k).ne'
      have h2 := (hS (k + 1)).ne'
      rw [Finset.sum_range_succ (fun i ↦ α i * WStar i s a) (k + 1)]
      field_simp [h1, h2]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [dspiEta_succ, ih, show k + 1 + 1 = k + 2 from rfl, h1β k]
      have h1 := (hS k).ne'
      have h2 := (hS (k + 1)).ne'
      field_simp [h1, h2]

omit [Fintype S] in
private lemma lfa_scale_eq {k : ℕ} {s : S} {α : ℕ → ℝ} {Θ Wbar : S → A → ℝ} {η : ℝ}
    (hW : ∀ a, Wbar s a = Θ s a / ∑ i ∈ Finset.range (k + 1), α i)
    (hη : η = (∑ i ∈ Finset.range (k + 1), α i)⁻¹) (ν : PMF A → ℝ) (p : PMF A) :
    (∑ i ∈ Finset.range (k + 1), α i)⁻¹ * ((∑ a : A, (p a).toReal * Θ s a) + ν p) =
      (∑ a : A, (p a).toReal * Wbar s a) + η * ν p := by
  rw [hη, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hW a]; ring

/-- **DSPI-LFA / Q-NPG Equivalence (forward direction)**: every Q-NPG sequence with $\alpha_0 > 0$
and $\alpha_k \ge 0$ satisfies `IsDSPILFAAlg` (hence `IsDSPILFAExplicit`) with
$\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i$, $\tau = \alpha_0^{-1}$, and $\nu = h$. -/
theorem isDSPILFAExplicit_of_isQNPG [Fintype ι] {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ}
    {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {Φ : S → A → ι → ℝ} {ρ : PMF S} {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {θ wStar : ℕ → ι → ℝ} {π : ℕ → S → PMF A}
    (hqnpg : IsQNPG P r hγ₀ hγ₁ Φ ρ α θ wStar π) :
    IsDSPILFAAlg P r hγ₀ hγ₁ Φ ρ InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) wStar π := by
  obtain ⟨hW, hη⟩ := lfa_alpha_identities hα₀ hα (fun k ↦ linEval Φ (wStar k))
  have hWΘ : ∀ k s a,
      lfaWbar (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i)
        (fun j ↦ linEval Φ (wStar j)) (k + 1) s a =
      linEval Φ (θ (k + 1)) s a / ∑ i ∈ Finset.range (k + 1), α i := fun k s a ↦ by
    rw [hW k s a, ← linEval_theta_succ_eq_sum Φ hqnpg.1 hqnpg.2.2.2.1 k s a]
  refine ⟨hqnpg.2.2.1, hqnpg.2.1, fun k s μ ↦ ?_⟩
  have hS := sum_alpha_pos_lfa hα₀ hα k
  have hm := mul_le_mul_of_nonneg_left (hqnpg.2.2.2.2 k s μ) (inv_nonneg.mpr hS.le)
  rwa [lfa_scale_eq (hWΘ k s) (hη k) _ μ, lfa_scale_eq (hWΘ k s) (hη k) _ (π (k + 1) s)] at hm

/-- **DSPI-LFA / Q-NPG Equivalence (converse direction)**: every `IsDSPILFAAlg` sequence with
Shannon entropy, $\tau = \alpha_0^{-1}$, and $\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i$, paired
with $\theta_0 = 0$ and $\theta_{k+1} = \theta_k + \alpha_k w_k^*$, satisfies `IsQNPG`. -/
theorem isQNPG_of_isDSPILFAExplicit_shannon [Fintype ι] {P : S → A → PMF S} {r : S → A → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {Φ : S → A → ι → ℝ} {ρ : PMF S} {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {θ wStar : ℕ → ι → ℝ} {π : ℕ → S → PMF A}
    (hθ0 : θ 0 = 0)
    (hθs : ∀ (k : ℕ) (j : ι), θ (k + 1) j = θ k j + α k * wStar k j)
    (hdspi : IsDSPILFAAlg P r hγ₀ hγ₁ Φ ρ InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) wStar π) :
    IsQNPG P r hγ₀ hγ₁ Φ ρ α θ wStar π := by
  obtain ⟨hW, hη⟩ := lfa_alpha_identities hα₀ hα (fun k ↦ linEval Φ (wStar k))
  have hWΘ : ∀ k s a,
      lfaWbar (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i)
        (fun j ↦ linEval Φ (wStar j)) (k + 1) s a =
      linEval Φ (θ (k + 1)) s a / ∑ i ∈ Finset.range (k + 1), α i := fun k s a ↦ by
    rw [hW k s a, ← linEval_theta_succ_eq_sum Φ hθ0 hθs k s a]
  refine ⟨hθ0, hdspi.2.1, hdspi.1, hθs, fun k s μ ↦ ?_⟩
  have hS := sum_alpha_pos_lfa hα₀ hα k
  have hm := mul_le_mul_of_nonneg_left (hdspi.2.2 k s μ) hS.le
  rw [← lfa_scale_eq (hWΘ k s) (hη k) _ μ, ← lfa_scale_eq (hWΘ k s) (hη k) _ (π (k + 1) s)] at hm
  simpa [← mul_assoc, mul_inv_cancel₀ hS.ne'] using hm

/-- **Policy-sequence coincidence for DSPI-LFA and Q-NPG**: when `Φ` has linearly independent
columns (`Function.Injective (linEval Φ)`) and the initial state distribution `ρ` has full support
(`∀ s, 0 < ρ s`), `IsDSPILFAAlg` with Shannon entropy, $\tau = \alpha_0^{-1}$, and
$\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i$ generates the exact same policy sequence as `IsQNPG`.
-/
theorem eq_of_isDSPILFAExplicit_shannon_of_isQNPG [Nonempty A] [Fintype ι] {P : S → A → PMF S}
    {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {Φ : S → A → ι → ℝ}
    (hΦ : Function.Injective (linEval Φ)) {ρ : PMF S} (hρ : ∀ s, 0 < ρ s)
    {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k)
    {wStar wStar' θ' : ℕ → ι → ℝ} {π π' : ℕ → S → PMF A}
    (hdspi : IsDSPILFAAlg P r hγ₀ hγ₁ Φ ρ InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) wStar π)
    (hqnpg : IsQNPG P r hγ₀ hγ₁ Φ ρ α θ' wStar' π') :
    π = π' := by
  let θ : ℕ → ι → ℝ := Nat.rec 0 fun k θk j ↦ θk j + α k * wStar k j
  have hqnpg1 : IsQNPG P r hγ₀ hγ₁ Φ ρ α θ wStar π :=
    isQNPG_of_isDSPILFAExplicit_shannon hα₀ hα rfl (fun _ _ ↦ rfl) hdspi
  rw [isQNPG_iff_logLinearPolicy] at hqnpg1 hqnpg
  have hπ_pos : ∀ k s a, 0 < (π k s a).toReal := fun k s a ↦ by
    cases k with
    | zero =>
      rw [hqnpg1.2.1 s, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    | succ k =>
      rw [hqnpg1.2.2.2.2 k s, toReal_logLinearPolicy_apply]
      exact div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => ext s : 1; exact (hqnpg1.2.1 s).trans (hqnpg.2.1 s).symm
    | succ k =>
      have hΘeq : linEval Φ (θ (k + 1)) = linEval Φ (θ' (k + 1)) := by
        ext s a
        rw [linEval_theta_succ_eq_sum Φ hqnpg1.1 hqnpg1.2.2.2.1 k s a,
          linEval_theta_succ_eq_sum Φ hqnpg.1 hqnpg.2.2.2.1 k s a]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_eq : π i = π' i := ih i (Finset.mem_range.mp hi)
        have hw_i : wStar i = wStar' i := eq_of_isLFARegressionMin P r hγ₀ hγ₁ hΦ
          (fun s' a' ↦ mul_pos (visitationDist_pos P hγ₀ hγ₁ hρ (π i) s') (hπ_pos i s' a'))
          (hqnpg1.2.2.1 i) (hi_eq ▸ hqnpg.2.2.1 i)
        rw [hw_i]
      ext s : 1
      rw [hqnpg1.2.2.2.2 k s, hqnpg.2.2.2.2 k s, logLinearPolicy_apply, logLinearPolicy_apply,
        hΘeq]

end FintypeSA
end AlgorithmsAndEquivalence

/-! ### Finite-Time Convergence Analysis of DSPI-LFA and Q-NPG -/

section FiniteTimeAnalysis

/-- Accumulated function-approximation error shift
$\delta_k = \frac{1 + \gamma}{1 - \gamma}\,\varepsilon \sum_{i=0}^{k-1} (1 - \beta)^i$. -/
def lfaDelta (γ ε β : ℝ) (k : ℕ) : ℝ :=
  ((1 + γ) / (1 - γ)) * ε * ∑ i ∈ Finset.range k, (1 - β) ^ i

/-- Definitional unfolding of `lfaDelta`. -/
lemma lfaDelta_def (γ ε β : ℝ) :
    lfaDelta γ ε β = fun k ↦ ((1 + γ) / (1 - γ)) * ε * ∑ i ∈ Finset.range k, (1 - β) ^ i :=
  (rfl)

/-- Evaluation formula for `lfaDelta` at `k`. -/
@[grind =]
lemma lfaDelta_apply (γ ε β : ℝ) (k : ℕ) :
    lfaDelta γ ε β k = ((1 + γ) / (1 - γ)) * ε * ∑ i ∈ Finset.range k, (1 - β) ^ i := (rfl)

/-- At `k = 0`, `lfaDelta γ ε β 0 = 0`. -/
@[simp]
lemma lfaDelta_zero (γ ε β : ℝ) : lfaDelta γ ε β 0 = 0 := by simp [lfaDelta_apply]

private lemma lfaDelta_le_div {γ ε β : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε : 0 ≤ ε)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (k : ℕ) :
    lfaDelta γ ε β k ≤ (1 + γ) * ε / (β * (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hsum : β * ∑ i ∈ Finset.range k, (1 - β) ^ i = 1 - (1 - β) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  have hsum_le' : ∑ i ∈ Finset.range k, (1 - β) ^ i ≤ 1 / β := by
    rw [le_div_iff₀' hβ₀, hsum]; linarith [pow_nonneg (sub_nonneg.mpr hβ₁) k]
  rw [lfaDelta_apply]
  have hc : 0 ≤ (1 + γ) / (1 - γ) * ε := mul_nonneg (div_nonneg (by linarith) h1γ.le) hε
  calc ((1 + γ) / (1 - γ)) * ε * ∑ i ∈ Finset.range k, (1 - β) ^ i
      ≤ ((1 + γ) / (1 - γ)) * ε * (1 / β) := mul_le_mul_of_nonneg_left hsum_le' hc
    _ = (1 + γ) * ε / (β * (1 - γ)) := by field_simp [h1γ.ne', hβ₀.ne']

section MonotoneAndContraction
variable {S A ι : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

omit P r in
private lemma abs_sub_le_of_norm_le {f g : S → A → ℝ} {ε : ℝ} (h : ‖f - g‖ ≤ ε) (s : S) (a : A) :
    |f s a - g s a| ≤ ε := by
  have h1 := abs_apply_le_norm2_lfa (f - g) s a
  rw [Pi.sub_apply, Pi.sub_apply] at h1
  exact h1.trans h

private lemma bellmanQ_lfaWbar_ident (γ : ℝ) (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (WStar : ℕ → S → A → ℝ) (π' : S → PMF A) (m : ℕ) (s : S) (a : A) :
    β (m + 1) * bellmanQ P r γ π' (WStar (m + 1)) s a =
      smoothBellmanQ P r γ ν (dspiEta τ β (m + 1)) π' (lfaWbar β WStar (m + 2)) s a -
        (1 - β (m + 1)) *
          smoothBellmanQ P r γ ν (dspiEta τ β m) π' (lfaWbar β WStar (m + 1)) s a := by
  have haff := congr_fun (congr_fun
    (smoothBellmanQ_affine P r γ ν 0 π' (β (m + 1)) (lfaWbar β WStar (m + 1)) (WStar (m + 1)))
    s) a
  simp only [smoothBellmanQ_eq_bellmanQ_add, zero_mul, add_zero] at haff
  rw [smoothBellmanQ_eq_bellmanQ_add, smoothBellmanQ_eq_bellmanQ_add, dspiEta_succ]
  change bellmanQ P r γ π' (lfaWbar β WStar (m + 2)) s a = _ at haff
  linarith

/-- One-step approximate Bellman improvement
$Q^{\pi_k} \le \mathcal{H}^{\pi_{k+1}}(Q^{\pi_k}) + 2\gamma\varepsilon\mathbf{1}$ under
`IsDSPILFABellman` and uniform approximation error $\|W_k^* - Q^{\pi_k}\|_\infty \le \varepsilon$.
-/
theorem qFunc_le_bellmanQ_add_lfa {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ν : PMF A → ℝ}
    (hν : BddAbove (Set.range ν)) {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ0 : β 0 = 1)
    (hβ : ∀ k, 0 < β k ∧ β k ≤ 1) {WStar : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hdspi : IsDSPILFABellman P r γ ν τ β WStar π) {ε : ℝ}
    (hW : ∀ k, ‖WStar k - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) (k : ℕ) (s : S) (a : A) :
    qFunc P r hγ₀ hγ₁ (π k) s a ≤
      bellmanQ P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) s a + 2 * γ * ε := by
  have hQ_le_W : qFunc P r hγ₀ hγ₁ (π k) ≤ fun s' a' ↦ WStar k s' a' + ε := fun s' a' ↦ by
    linarith [(abs_le.mp (abs_sub_le_of_norm_le (hW k) s' a')).1]
  have hW_le_Q : WStar k ≤ fun s' a' ↦ qFunc P r hγ₀ hγ₁ (π k) s' a' + ε := fun s' a' ↦ by
    linarith [(abs_le.mp (abs_sub_le_of_norm_le (hW k) s' a')).2]
  have hleft : qFunc P r hγ₀ hγ₁ (π k) s a ≤ bellmanQ P r γ (π k) (WStar k) s a + γ * ε := by
    have h1 := bellmanQ_mono P r hγ₀ (π k) hQ_le_W s a
    rw [bellmanQ_qFunc, bellmanQ_add_const] at h1; exact h1
  have hright : bellmanQ P r γ (π (k + 1)) (WStar k) s a ≤
      bellmanQ P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) s a + γ * ε := by
    have h1 := bellmanQ_mono P r hγ₀ (π (k + 1)) hW_le_Q s a
    rw [bellmanQ_add_const] at h1; exact h1
  have hmid : bellmanQ P r γ (π k) (WStar k) s a ≤ bellmanQ P r γ (π (k + 1)) (WStar k) s a := by
    cases k with
    | zero =>
      have hW1 : lfaWbar β WStar 1 = WStar 0 := by ext s' a'; simp [lfaWbar_apply, hβ0]
      have hsm_le := smoothBellmanQ_le_smoothOptBellmanQ P r hγ₀
        (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) 0) hν (π 0) (lfaWbar β WStar 1) s a
      rw [← hdspi.2 0, smoothBellmanQ_eq_bellmanQ_add, smoothBellmanQ_eq_bellmanQ_add, hW1]
        at hsm_le
      have hreg : smoothRegField P γ ν (π 1) s a ≤ smoothRegField P γ ν (π 0) s a := by
        rw [smoothRegField_apply, smoothRegField_apply]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hdspi.1 s' (π 1 s')) ENNReal.toReal_nonneg) hγ₀
      linarith [mul_le_mul_of_nonneg_left hreg (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) 0)]
    | succ m =>
      have hid1 := bellmanQ_lfaWbar_ident P r γ ν τ β WStar (π (m + 1)) m s a
      have hid2 := bellmanQ_lfaWbar_ident P r γ ν τ β WStar (π (m + 2)) m s a
      have hsm1 : smoothBellmanQ P r γ ν (dspiEta τ β (m + 1)) (π (m + 1))
            (lfaWbar β WStar (m + 2)) s a ≤
          smoothBellmanQ P r γ ν (dspiEta τ β (m + 1)) (π (m + 2))
            (lfaWbar β WStar (m + 2)) s a := by
        have hle := smoothBellmanQ_le_smoothOptBellmanQ P r hγ₀
          (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) (m + 1)) hν (π (m + 1))
          (lfaWbar β WStar (m + 2)) s a
        rwa [← hdspi.2 (m + 1)] at hle
      have hsm2 : smoothBellmanQ P r γ ν (dspiEta τ β m) (π (m + 2))
            (lfaWbar β WStar (m + 1)) s a ≤
          smoothBellmanQ P r γ ν (dspiEta τ β m) (π (m + 1))
            (lfaWbar β WStar (m + 1)) s a := by
        have hle := smoothBellmanQ_le_smoothOptBellmanQ P r hγ₀
          (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) m) hν (π (m + 2))
          (lfaWbar β WStar (m + 1)) s a
        rwa [← hdspi.2 m] at hle
      have hmul : β (m + 1) * bellmanQ P r γ (π (m + 1)) (WStar (m + 1)) s a ≤
          β (m + 1) * bellmanQ P r γ (π (m + 2)) (WStar (m + 1)) s a := by
        linarith [mul_le_mul_of_nonneg_left hsm2 (sub_nonneg.mpr (hβ (m + 1)).2)]
      exact le_of_mul_le_mul_left hmul (hβ (m + 1)).1
  linarith

/-- **Almost monotonic policy improvement**:
$Q^{\pi_k} \le Q^{\pi_{k+1}} + \frac{2\gamma\varepsilon}{1 - \gamma}\mathbf{1}$ for all $k \ge 0$.
-/
theorem lfa_qFunc_almost_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ν : PMF A → ℝ}
    (hν : BddAbove (Set.range ν)) {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ0 : β 0 = 1)
    (hβ : ∀ k, 0 < β k ∧ β k ≤ 1) {WStar : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hdspi : IsDSPILFABellman P r γ ν τ β WStar π) {ε : ℝ}
    (hW : ∀ k, ‖WStar k - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) (k : ℕ) (s : S) (a : A) :
    qFunc P r hγ₀ hγ₁ (π k) s a ≤
      qFunc P r hγ₀ hγ₁ (π (k + 1)) s a + 2 * γ * ε / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  let Qshift : S → A → ℝ := fun s' a' ↦ qFunc P r hγ₀ hγ₁ (π k) s' a' + -(2 * γ * ε / (1 - γ))
  have hsub : Qshift ≤ bellmanQ P r γ (π (k + 1)) Qshift := fun s' a' ↦ by
    have hstep := qFunc_le_bellmanQ_add_lfa P r hγ₀ hγ₁ hν hτ hβ0 hβ hdspi hW k s' a'
    have hbell := congr_fun (congr_fun
      (bellmanQ_add_const P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) (-(2 * γ * ε / (1 - γ))))
      s') a'
    dsimp only [Qshift] at hbell ⊢
    rw [hbell]
    have hid : 2 * γ * ε + γ * (2 * γ * ε / (1 - γ)) = 2 * γ * ε / (1 - γ) := by
      field_simp [h1γ]; ring
    linarith
  have hle := le_qFunc_of_le_bellmanQ P r hγ₀ hγ₁ (π (k + 1)) hsub s a
  dsimp only [Qshift] at hle; linarith

private lemma beta_seq_bounds {β_seq : ℕ → ℝ} {β : ℝ} (hβ0 : β_seq 0 = 1)
    (hβs : ∀ k ≥ 1, β_seq k = β) (hβ : 0 < β ∧ β ≤ 1) (k : ℕ) :
    0 < β_seq k ∧ β_seq k ≤ 1 := by
  cases k with
  | zero => rw [hβ0]; exact ⟨zero_lt_one, le_rfl⟩
  | succ m => rw [hβs (m + 1) (Nat.succ_pos m)]; exact hβ

/-- Upper bound $\bar{W}_k \le Q^{\pi_k} + \delta_k \mathbf{1}$ for all $k \ge 1$ under
constant stepsize $\beta_0 = 1$ and $\beta_k = \beta \in (0, 1]$ ($k \ge 1$). -/
theorem lfaWbar_le_qFunc_add_delta {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ν : PMF A → ℝ}
    (hν : BddAbove (Set.range ν)) {τ : ℝ} (hτ : 0 ≤ τ) {β_seq : ℕ → ℝ} {β : ℝ}
    (hβ0 : β_seq 0 = 1) (hβs : ∀ k ≥ 1, β_seq k = β) (hβ : 0 < β ∧ β ≤ 1)
    {WStar : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hdspi : IsDSPILFABellman P r γ ν τ β_seq WStar π) {ε : ℝ}
    (hW : ∀ k, ‖WStar k - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) {k : ℕ} (hk : 1 ≤ k) (s : S) (a : A) :
    lfaWbar β_seq WStar k s a ≤ qFunc P r hγ₀ hγ₁ (π k) s a + lfaDelta γ ε β k := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hW 0)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hβ_all := beta_seq_bounds hβ0 hβs hβ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have hW0 : WStar 0 s a ≤ qFunc P r hγ₀ hγ₁ (π 0) s a + ε := by
      linarith [(abs_le.mp (abs_sub_le_of_norm_le (hW 0) s a)).2]
    have hmono := lfa_qFunc_almost_mono P r hγ₀ hγ₁ hν hτ hβ0 hβ_all hdspi hW 0 s a
    have hWbar1 : lfaWbar β_seq WStar 1 s a = WStar 0 s a := by simp [lfaWbar_apply, hβ0]
    have hdel1 : lfaDelta γ ε β 1 = 2 * γ * ε / (1 - γ) + ε := by
      rw [lfaDelta_apply, Finset.sum_range_one, pow_zero, mul_one]; field_simp [h1γ.ne']; ring
    linarith
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hWn : WStar (n + 1) s a ≤ qFunc P r hγ₀ hγ₁ (π (n + 1)) s a + ε := by
      linarith [(abs_le.mp (abs_sub_le_of_norm_le (hW (n + 1)) s a)).2]
    have hmono := lfa_qFunc_almost_mono P r hγ₀ hγ₁ hν hτ hβ0 hβ_all hdspi hW (n + 1) s a
    have hstep1 : lfaWbar β_seq WStar (n + 2) s a ≤
        qFunc P r hγ₀ hγ₁ (π (n + 1)) s a + (1 - β) * lfaDelta γ ε β (n + 1) + β * ε := by
      rw [show n + 2 = (n + 1) + 1 from rfl, lfaWbar_apply, hβs (n + 1) hn1]
      linarith [mul_le_mul_of_nonneg_left (ih hn1) (sub_nonneg.mpr hβ.2),
        mul_le_mul_of_nonneg_left hWn hβ.1.le]
    have hdel_rec : lfaDelta γ ε β (n + 2) =
        (1 - β) * lfaDelta γ ε β (n + 1) + ((1 + γ) / (1 - γ)) * ε := by
      rw [lfaDelta_apply, lfaDelta_apply, show n + 2 = (n + 1) + 1 from rfl,
        Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ', ← Finset.mul_sum]; ring
    have hid : ((1 + γ) / (1 - γ)) * ε - (2 * γ * ε / (1 - γ) + β * ε) = ε * (1 - β) := by
      field_simp [h1γ.ne']; ring
    linarith [mul_nonneg hε (sub_nonneg.mpr hβ.2)]

section OptimalAnalysis
variable [Nonempty A]

/-- **Almost one-step contractive recursion**: for all $k \ge 1$,
$\|Q^* - \bar{W}_{k+1}\|_\infty \le (1 - \beta(1 - \gamma))\|Q^* - \bar{W}_k\|_\infty
  + \beta\gamma\nu_{\max}\eta_{k-1} + \beta\gamma\delta_k + \beta\varepsilon$. -/
theorem norm_qStar_sub_lfaWbar_succ_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ν : PMF A → ℝ}
    (hν₀ : ∀ μ, 0 ≤ ν μ) {ν_max : ℝ} (hν_max : ∀ μ, ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β_seq : ℕ → ℝ} {β : ℝ} (hβ0 : β_seq 0 = 1) (hβs : ∀ k ≥ 1, β_seq k = β)
    (hβ : 0 < β ∧ β ≤ 1) {WStar : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hdspi : IsDSPILFABellman P r γ ν τ β_seq WStar π) {ε : ℝ}
    (hW : ∀ k, ‖WStar k - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar (k + 1)‖ ≤
      (1 - β * (1 - γ)) * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
        β * γ * ν_max * dspiEta τ β_seq (k - 1) + β * γ * lfaDelta γ ε β k + β * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hW 0)
  have hν_bdd : BddAbove (Set.range ν) := ⟨ν_max, fun _ ⟨μ, hμ⟩ ↦ hμ ▸ hν_max μ⟩
  have hν_max_nn : 0 ≤ ν_max := (hν₀ (PMF.pure (Classical.arbitrary A))).trans (hν_max _)
  have hβ_all := beta_seq_bounds hβ0 hβs hβ
  have hstep1 : ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar (k + 1)‖ ≤
      (1 - β) * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
        β * ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)‖ + β * ε := by
    have hrhs_nn : 0 ≤ (1 - β) * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
        β * ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)‖ + β * ε :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2) (norm_nonneg _))
        (mul_nonneg hβ.1.le (norm_nonneg _))) (mul_nonneg hβ.1.le hε)
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦
      (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun a ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, lfaWbar_apply, hβs k hk, Real.norm_eq_abs]
    have hdecomp : qStar P r hγ₀ hγ₁ s a -
          ((1 - β) * lfaWbar β_seq WStar k s a + β * WStar k s a) =
        (1 - β) * (qStar P r hγ₀ hγ₁ s a - lfaWbar β_seq WStar k s a) +
          β * (qStar P r hγ₀ hγ₁ s a - qFunc P r hγ₀ hγ₁ (π k) s a) -
          β * (WStar k s a - qFunc P r hγ₀ hγ₁ (π k) s a) := by ring
    rw [hdecomp]
    have hb1 := abs_sub_le_of_norm_le (le_refl ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖) s a
    have hb2 := abs_sub_le_of_norm_le (le_refl ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)‖) s a
    have hb3 := abs_sub_le_of_norm_le (hW k) s a
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ.2)]
      exact mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr hβ.2)
    · rw [abs_mul, abs_of_nonneg hβ.1.le]
      exact mul_le_mul_of_nonneg_left hb2 hβ.1.le
    · rw [abs_mul, abs_of_nonneg hβ.1.le]
      exact mul_le_mul_of_nonneg_left hb3 hβ.1.le
  have hQgap : ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)‖ ≤
      γ * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
        γ * ν_max * dspiEta τ β_seq (k - 1) + γ * lfaDelta γ ε β k := by
    have hη_nn : 0 ≤ dspiEta τ β_seq (k - 1) :=
      dspiEta_nonneg hτ (fun j ↦ (hβ_all j).2) (k - 1)
    have hdel_nn : 0 ≤ lfaDelta γ ε β k := by
      rw [lfaDelta_apply]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (sub_pos.mpr hγ₁).le) hε)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sub_nonneg.mpr hβ.2) _)
    have hrhs_nn : 0 ≤ γ * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
        γ * ν_max * dspiEta τ β_seq (k - 1) + γ * lfaDelta γ ε β k := by positivity
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦
      (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun a ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (qFunc_le_qStar P r hγ₀ hγ₁ (π k) s a))]
    have hcoro : (fun s' a' ↦ lfaWbar β_seq WStar k s' a' + -lfaDelta γ ε β k) ≤
        qFunc P r hγ₀ hγ₁ (π k) := fun s' a' ↦ by
      linarith [lfaWbar_le_qFunc_add_delta P r hγ₀ hγ₁ hν_bdd hτ hβ0 hβs hβ hdspi hW hk s' a']
    have hbell_coro := bellmanQ_mono P r hγ₀ (π k) hcoro s a
    rw [bellmanQ_qFunc, bellmanQ_add_const] at hbell_coro
    dsimp only at hbell_coro
    have hdspi_k := congr_fun (congr_fun (hdspi.2 (k - 1)) s) a
    rw [Nat.sub_add_cancel hk, smoothBellmanQ_eq_bellmanQ_add] at hdspi_k
    have hopt_le := optBellmanQ_le_smoothOptBellmanQ P r hγ₀ hη_nn hν₀ hν_bdd
      (lfaWbar β_seq WStar k) s a
    have hreg_le : smoothRegField P γ ν (π k) s a ≤ γ * ν_max := by
      rw [smoothRegField_apply]
      exact mul_le_mul_of_nonneg_left (sum_pmf_mul_le_lfa (P s a) fun s' ↦ hν_max (π k s')) hγ₀
    have hopt_lip : qStar P r hγ₀ hγ₁ s a - optBellmanQ P r γ (lfaWbar β_seq WStar k) s a ≤
        γ * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ := by
      have h1 : qStar P r hγ₀ hγ₁ s a = optBellmanQ P r γ (qStar P r hγ₀ hγ₁) s a := by
        rw [optBellmanQ_qStar]
      rw [h1]
      exact (le_abs_self _).trans
        (abs_sub_le_of_norm_le (norm_optBellmanQ_sub_le P r hγ₀ _ _) s a)
    linarith [mul_le_mul_of_nonneg_left hreg_le hη_nn]
  have hmul := mul_le_mul_of_nonneg_left hQgap hβ.1.le
  have halg : (1 - β) * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
      β * (γ * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
        γ * ν_max * dspiEta τ β_seq (k - 1) + γ * lfaDelta γ ε β k) + β * ε =
      (1 - β * (1 - γ)) * ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar k‖ +
        β * γ * ν_max * dspiEta τ β_seq (k - 1) + β * γ * lfaDelta γ ε β k + β * ε := by ring
  linarith

/-- **Value-gap translation bound (Part 1)**: for every $k \ge 0$,
$\|V^* - V^{\pi_{k+1}}\|_\infty \le \|Q^* - \bar{W}_{k+1}\|_\infty + \eta_k \nu_{\max}
  + \delta_{k+1}$. -/
theorem norm_vStar_sub_vFunc_succ_le_lfaWbar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ν : PMF A → ℝ} (hν₀ : ∀ μ, 0 ≤ ν μ) {ν_max : ℝ} (hν_max : ∀ μ, ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β_seq : ℕ → ℝ} {β : ℝ} (hβ0 : β_seq 0 = 1)
    (hβs : ∀ k ≥ 1, β_seq k = β) (hβ : 0 < β ∧ β ≤ 1) {WStar : ℕ → S → A → ℝ}
    {π : ℕ → S → PMF A} (hdspi : IsDSPILFAExplicit ν τ β_seq WStar π) {ε : ℝ}
    (hW : ∀ k, ‖WStar k - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) (k : ℕ) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (k + 1))‖ ≤
      ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar (k + 1)‖ +
        dspiEta τ β_seq k * ν_max + lfaDelta γ ε β (k + 1) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hW 0)
  have hν_bdd : BddAbove (Set.range ν) := ⟨ν_max, fun _ ⟨μ, hμ⟩ ↦ hμ ▸ hν_max μ⟩
  have hν_max_nn : 0 ≤ ν_max := (hν₀ (PMF.pure (Classical.arbitrary A))).trans (hν_max _)
  have hβ_all := beta_seq_bounds hβ0 hβs hβ
  have hbell := isDSPILFABellman_of_isDSPILFAExplicit P r γ hτ (fun j ↦ (hβ_all j).2) hν_bdd hdspi
  have hη_nn : 0 ≤ dspiEta τ β_seq k := dspiEta_nonneg hτ (fun j ↦ (hβ_all j).2) k
  have hdel_nn : 0 ≤ lfaDelta γ ε β (k + 1) := by
    rw [lfaDelta_apply]
    exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (sub_pos.mpr hγ₁).le) hε)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sub_nonneg.mpr hβ.2) _)
  have hrhs_nn : 0 ≤ ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar (k + 1)‖ +
      dspiEta τ β_seq k * ν_max + lfaDelta γ ε β (k + 1) := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (vFunc_le_vStar P r hγ₀ hγ₁ (π (k + 1)) s)),
    vStar_eq_sup'_qStar, vFunc_eq_sum_qFunc]
  obtain ⟨aStar, -, haStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (qStar P r hγ₀ hγ₁ s)
  rw [haStar]
  have hcoro : ∑ a : A, (π (k + 1) s a).toReal * lfaWbar β_seq WStar (k + 1) s a -
      lfaDelta γ ε β (k + 1) ≤
      ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π (k + 1)) s a := by
    have hsum : ∑ a : A, (π (k + 1) s a).toReal *
          (lfaWbar β_seq WStar (k + 1) s a - lfaDelta γ ε β (k + 1)) ≤
        ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π (k + 1)) s a :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
        linarith [lfaWbar_le_qFunc_add_delta P r hγ₀ hγ₁ hν_bdd hτ hβ0 hβs hβ hbell hW
          (Nat.succ_pos k) s a]) ENNReal.toReal_nonneg
    simp only [mul_sub, Finset.sum_sub_distrib, sum_pmf_mul_const_lfa] at hsum; exact hsum
  have hexp := hdspi.2 k s (PMF.pure aStar)
  have hpure : ∑ a : A, ((PMF.pure aStar) a).toReal * lfaWbar β_seq WStar (k + 1) s a =
      lfaWbar β_seq WStar (k + 1) s aStar := by
    classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  rw [hpure] at hexp
  have hq_norm : qStar P r hγ₀ hγ₁ s aStar - lfaWbar β_seq WStar (k + 1) s aStar ≤
      ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar (k + 1)‖ :=
    (le_abs_self _).trans
      (abs_sub_le_of_norm_le (le_refl ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar (k + 1)‖) s aStar)
  linarith [mul_nonneg hη_nn (hν₀ (PMF.pure aStar)),
    mul_le_mul_of_nonneg_left (hν_max (π (k + 1) s)) hη_nn]

/-- **Initial approximation gap bound (Part 2)**: when $\beta_0 = 1$,
$\|Q^* - \bar{W}_1\|_\infty \le \gamma \|V^* - V^{\pi_0}\|_\infty + \varepsilon$. -/
theorem norm_qStar_sub_lfaWbar_one_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {β_seq : ℕ → ℝ}
    (hβ0 : β_seq 0 = 1) {WStar : ℕ → S → A → ℝ} {π : ℕ → S → PMF A} {ε : ℝ}
    (hW0 : ‖WStar 0 - qFunc P r hγ₀ hγ₁ (π 0)‖ ≤ ε) :
    ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar 1‖ ≤
      γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + ε := by
  have hW1 : lfaWbar β_seq WStar 1 = WStar 0 := by ext s a; simp [lfaWbar_apply, hβ0]
  rw [hW1, show qStar P r hγ₀ hγ₁ - WStar 0 =
    (qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π 0)) - (WStar 0 - qFunc P r hγ₀ hγ₁ (π 0)) by abel]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_qStar_sub_qFunc_le P r hγ₀ hγ₁ (π 0)) hW0)

private lemma dspiEta_const_eq {τ : ℝ} {β_seq : ℕ → ℝ} {β : ℝ}
    (hβs : ∀ k ≥ 1, β_seq k = β) (m : ℕ) :
    dspiEta τ β_seq m = τ * (1 - β) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [dspiEta_succ, ih, hβs (m + 1) (Nat.succ_pos m), pow_succ']; ring

/-- **Finite-time convergence of DSPI with function approximation**: for constant stepsize
$\beta_0 = 1$, $\beta_k = \beta \in (0, 1]$ ($k \ge 1$) and uniform approximation error
$\|W_k^* - Q^{\pi_k}\|_\infty \le \varepsilon$, every $k \ge 1$ satisfies
$\|V^* - V^{\pi_k}\|_\infty \le (1 - \beta(1 - \gamma))^{k-1}
  (\gamma \|V^* - V^{\pi_0}\|_\infty + \tau\nu_{\max}) +
  \frac{2\varepsilon}{\beta(1 - \gamma)^2}$. -/
theorem norm_vStar_sub_vFunc_le_of_isDSPILFAExplicit {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ν : PMF A → ℝ} (hν₀ : ∀ μ, 0 ≤ ν μ) {ν_max : ℝ} (hν_max : ∀ μ, ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β_seq : ℕ → ℝ} {β : ℝ} (hβ0 : β_seq 0 = 1)
    (hβs : ∀ k ≥ 1, β_seq k = β) (hβ : 0 < β ∧ β ≤ 1) {WStar : ℕ → S → A → ℝ}
    {π : ℕ → S → PMF A} (hdspi : IsDSPILFAExplicit ν τ β_seq WStar π) {ε : ℝ}
    (hW : ∀ k, ‖WStar k - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      (1 - β * (1 - γ)) ^ (k - 1) *
          (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + τ * ν_max) +
        2 * ε / (β * (1 - γ) ^ 2) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hW 0)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1pγ : 0 ≤ 1 + γ := by linarith
  have hν_bdd : BddAbove (Set.range ν) := ⟨ν_max, fun _ ⟨μ, hμ⟩ ↦ hμ ▸ hν_max μ⟩
  have hβ_all := beta_seq_bounds hβ0 hβs hβ
  have hbell := isDSPILFABellman_of_isDSPILFAExplicit P r γ hτ (fun j ↦ (hβ_all j).2) hν_bdd hdspi
  let q : ℝ := 1 - β * (1 - γ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    linarith [mul_le_mul hβ.2 (show 1 - γ ≤ 1 by linarith) h1γ.le zero_le_one]
  let Cε : ℝ := ε / (1 - γ) + γ * (1 + γ) * ε / (β * (1 - γ) ^ 2)
  have hrec : ∀ m : ℕ, ‖qStar P r hγ₀ hγ₁ - lfaWbar β_seq WStar (m + 1)‖ ≤
      q ^ m * (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖) +
        τ * ν_max * (q ^ m - (1 - β) ^ m) + Cε := fun m ↦ by
    induction m with
    | zero =>
      have hbase := norm_qStar_sub_lfaWbar_one_le P r hγ₀ hγ₁ hβ0 (hW 0)
      have h1 : ε ≤ ε / (1 - γ) := by rw [le_div_iff₀ h1γ]; nlinarith
      have h2 : 0 ≤ γ * (1 + γ) * ε / (β * (1 - γ) ^ 2) :=
        div_nonneg (mul_nonneg (mul_nonneg hγ₀ h1pγ) hε) (mul_pos hβ.1 (sq_pos_of_pos h1γ)).le
      dsimp only [Cε]; simp only [pow_zero, one_mul, sub_self, mul_zero, add_zero]; linarith
    | succ m ih =>
      have hstep := norm_qStar_sub_lfaWbar_succ_le P r hγ₀ hγ₁ hν₀ hν_max hτ hβ0 hβs hβ hbell
        hW (k := m + 1) (Nat.succ_pos m)
      rw [Nat.add_sub_cancel, dspiEta_const_eq hβs m] at hstep
      have hdel := lfaDelta_le_div hγ₀ hγ₁ hε hβ.1 hβ.2 (m + 1)
      have hmul_ih := mul_le_mul_of_nonneg_left ih hq_nn
      have hmul_del := mul_le_mul_of_nonneg_left hdel (mul_nonneg hβ.1.le hγ₀)
      have halg_ν : q * (τ * ν_max * (q ^ m - (1 - β) ^ m)) +
          β * γ * ν_max * (τ * (1 - β) ^ m) =
          τ * ν_max * (q ^ (m + 1) - (1 - β) ^ (m + 1)) := by
        dsimp only [q]; rw [pow_succ', pow_succ']; ring
      have halg_ε : q * Cε + β * γ * ((1 + γ) * ε / (β * (1 - γ))) + β * ε = Cε := by
        dsimp only [q, Cε]; field_simp [h1γ.ne', hβ.1.ne']; ring
      have halg_v : q * (q ^ m * (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖)) =
          q ^ (m + 1) * (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖) := by
        rw [pow_succ']; ring
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have htrans := norm_vStar_sub_vFunc_succ_le_lfaWbar P r hγ₀ hγ₁ hν₀ hν_max hτ hβ0 hβs hβ
    hdspi hW m
  rw [dspiEta_const_eq hβs m] at htrans
  have hdel := lfaDelta_le_div hγ₀ hγ₁ hε hβ.1 hβ.2 (m + 1)
  have herr_sum : Cε + (1 + γ) * ε / (β * (1 - γ)) ≤ 2 * ε / (β * (1 - γ) ^ 2) := by
    dsimp only [Cε]
    have hdiff : 2 * ε / (β * (1 - γ) ^ 2) -
        (ε / (1 - γ) + γ * (1 + γ) * ε / (β * (1 - γ) ^ 2) + (1 + γ) * ε / (β * (1 - γ))) =
        (1 - β) * ε / (β * (1 - γ)) := by field_simp [h1γ.ne', hβ.1.ne']; ring
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2) hε) (mul_pos hβ.1 h1γ).le]
  linarith [hrec m]

/-- **Finite-time convergence of DSPI-LFA (`IsDSPILFAAlg`)**: specialization of
`norm_vStar_sub_vFunc_le_of_isDSPILFAExplicit` to least-squares feature approximations
$W_k^* = \Phi w_k^*$. -/
theorem norm_vStar_sub_vFunc_le_of_isDSPILFAAlg [Fintype ι] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Φ : S → A → ι → ℝ} {ρ : PMF S} {ν : PMF A → ℝ} (hν₀ : ∀ μ, 0 ≤ ν μ)
    {ν_max : ℝ} (hν_max : ∀ μ, ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ) {β_seq : ℕ → ℝ} {β : ℝ}
    (hβ0 : β_seq 0 = 1) (hβs : ∀ k ≥ 1, β_seq k = β) (hβ : 0 < β ∧ β ≤ 1)
    {wStar : ℕ → ι → ℝ} {π : ℕ → S → PMF A}
    (hdspi : IsDSPILFAAlg P r hγ₀ hγ₁ Φ ρ ν τ β_seq wStar π) {ε : ℝ}
    (hW : ∀ k, ‖linEval Φ (wStar k) - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      (1 - β * (1 - γ)) ^ (k - 1) *
          (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + τ * ν_max) +
        2 * ε / (β * (1 - γ) ^ 2) :=
  norm_vStar_sub_vFunc_le_of_isDSPILFAExplicit P r hγ₀ hγ₁ hν₀ hν_max hτ hβ0 hβs hβ hdspi.2 hW hk

/-- **Distribution-free global geometric convergence of Q-NPG**: with $\alpha_0 = \log |A|$ and
$\alpha_k = \beta \alpha_0 / (1 - \beta)^k$ ($k \ge 1$, $\beta \in (0, 1)$), every Q-NPG policy
sequence satisfies
$\|V^* - V^{\pi_k}\|_\infty \le (1 - \beta(1 - \gamma))^{k-1}
  (\gamma \|V^* - V^{\pi_0}\|_\infty + 1) + \frac{2\varepsilon}{\beta(1 - \gamma)^2}$
for all $k \ge 1$. -/
theorem norm_vStar_sub_vFunc_le_of_isQNPG [Fintype ι] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Φ : S → A → ι → ℝ} {ρ : PMF S} {α : ℕ → ℝ} {β : ℝ} (hβ : 0 < β ∧ β < 1)
    (hα0 : α 0 = Real.log (Fintype.card A))
    (hαs : ∀ k ≥ 1, α k = β * α 0 / (1 - β) ^ k)
    {θ wStar : ℕ → ι → ℝ} {π : ℕ → S → PMF A}
    (hqnpg : IsQNPG P r hγ₀ hγ₁ Φ ρ α θ wStar π) {ε : ℝ}
    (hW : ∀ k, ‖linEval Φ (wStar k) - qFunc P r hγ₀ hγ₁ (π k)‖ ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      (1 - β * (1 - γ)) ^ (k - 1) *
          (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + 1) +
        2 * ε / (β * (1 - γ) ^ 2) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hW 0)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := A))) with hcard1 | hcard2
  · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hcard1.symm.le
    let a₀ : A := Classical.arbitrary A
    have huniv : (Finset.univ : Finset A) = {a₀} := by ext a; simp [Subsingleton.elim a a₀]
    have hv_eq : vFunc P r hγ₀ hγ₁ (π k) = vStar P r hγ₀ hγ₁ := by
      refine ProbabilityTheory.optValue_unique P r hγ₀ hγ₁ ?_
      ext s
      rw [ProbabilityTheory.optBellmanOp_apply, vFunc_eq_sum_qFunc P r hγ₀ hγ₁ (π k) s]
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (ProbabilityTheory.bellmanActionVal P r γ (vFunc P r hγ₀ hγ₁ (π k)) s) =
          qFunc P r hγ₀ hγ₁ (π k) s a₀ :=
        le_antisymm
          (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
            rw [Subsingleton.elim a a₀, qFunc_apply])
          (by rw [qFunc_apply]; exact Finset.le_sup' _ (Finset.mem_univ a₀))
      have hpmf1 : (π k s a₀).toReal = 1 := by
        have hs := PMF.sum_toReal_eq_one (π k s)
        rwa [huniv, Finset.sum_singleton] at hs
      rw [hsup, huniv, Finset.sum_singleton, hpmf1, one_mul]
    rw [hv_eq, sub_self, norm_zero]
    have hq_nn : 0 ≤ 1 - β * (1 - γ) := by
      linarith [mul_le_mul hβ.2.le (show 1 - γ ≤ 1 by linarith) h1γ.le zero_le_one]
    have ht1 : 0 ≤ (1 - β * (1 - γ)) ^ (k - 1) *
        (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + 1) :=
      mul_nonneg (pow_nonneg hq_nn _) (add_nonneg (mul_nonneg hγ₀ (norm_nonneg _)) zero_le_one)
    have ht2 : 0 ≤ 2 * ε / (β * (1 - γ) ^ 2) :=
      div_nonneg (by linarith) (mul_pos hβ.1 (sq_pos_of_pos h1γ)).le
    linarith
  · have hα0_pos : 0 < α 0 := by rw [hα0]; exact Real.log_pos (by exact_mod_cast hcard2)
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
      cases j with
      | zero => exact hα0_pos.le
      | succ j =>
        rw [hαs (j + 1) (Nat.succ_pos j)]
        exact div_nonneg (mul_nonneg hβ.1.le hα0_pos.le) (pow_nonneg (sub_nonneg.mpr hβ.2.le) _)
    have hdspi := isDSPILFAExplicit_of_isQNPG hα0_pos hα_nn hqnpg
    have hβ0_eq : (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i) 0 = 1 := by
      simp [div_self hα0_pos.ne']
    have hβs_eq : ∀ j ≥ 1,
        (fun m ↦ α m / ∑ i ∈ Finset.range (m + 1), α i) j = β := fun j hj ↦
      alpha_schedule_beta_eq hα0_pos.ne' hβ.2.ne hαs hj
    have hbound := norm_vStar_sub_vFunc_le_of_isDSPILFAAlg P r hγ₀ hγ₁
      InformationTheory.pmfShannonEntropyReal_nonneg
      InformationTheory.pmfShannonEntropyReal_le_log_card
      (inv_nonneg.mpr hα0_pos.le) hβ0_eq hβs_eq ⟨hβ.1, hβ.2.le⟩ hdspi hW hk
    have hτν : (α 0)⁻¹ * Real.log (Fintype.card A) = 1 := by
      rw [← hα0]; exact inv_mul_cancel₀ hα0_pos.ne'
    rwa [hτν] at hbound

/-- **Explicit iteration complexity of Q-NPG at $\beta = 1/2$**: in any discounted MDP with
rewards in $[0, 1]$, choosing $\alpha_0 = \log |A|$ and
$\alpha_k = \frac{1}{2} \alpha_0 / (1 - \frac{1}{2})^k$ ($k \ge 1$) achieves
$\|V^* - V^{\pi_k}\|_\infty \le \xi + \frac{4\varepsilon}{(1 - \gamma)^2}$ for every $\xi > 0$
whenever $k \ge 1 + 2(1 - \gamma)^{-1}\log(\xi^{-1}(1 - \gamma)^{-1})$. -/
theorem norm_vStar_sub_vFunc_le_xi_add_of_isQNPG [Fintype ι] {γ : ℝ}
    (hmdp : IsDiscountedMDP P r γ) {Φ : S → A → ι → ℝ} {ρ : PMF S} {α : ℕ → ℝ}
    (hα0 : α 0 = Real.log (Fintype.card A))
    (hαs : ∀ j ≥ 1, α j = (1 / 2 : ℝ) * α 0 / (1 - 1 / 2) ^ j)
    {θ wStar : ℕ → ι → ℝ} {π : ℕ → S → PMF A}
    (hqnpg : IsQNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one Φ ρ α θ wStar π) {ε : ℝ}
    (hW : ∀ j,
      ‖linEval Φ (wStar j) - qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π j)‖ ≤ ε)
    {ξ : ℝ} (hξ : 0 < ξ) {k : ℕ}
    (hk : 1 + 2 * (1 - γ)⁻¹ * Real.log (ξ⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ)) :
    ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
        vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ ≤
      ξ + 4 * ε / (1 - γ) ^ 2 := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hW 0)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hmdp.gamma_lt_one
  by_cases hξ_big : (1 - γ)⁻¹ ≤ ξ
  · linarith [norm_vStar_sub_vFunc_le P r hmdp (π k),
      div_nonneg (show 0 ≤ 4 * ε by linarith) (sq_pos_of_pos h1γ).le]
  · push Not at hξ_big
    have hprod_pos : 0 < ξ * (1 - γ) := mul_pos hξ h1γ
    have hprod_lt : ξ * (1 - γ) < 1 :=
      (mul_lt_mul_of_pos_right hξ_big h1γ).trans_eq (inv_mul_cancel₀ h1γ.ne')
    have hinv_eq : ξ⁻¹ * (1 - γ)⁻¹ = (ξ * (1 - γ))⁻¹ := (mul_inv ξ (1 - γ)).symm
    have hlog_pos : 0 < Real.log (ξ⁻¹ * (1 - γ)⁻¹) := by
      rw [hinv_eq]; exact Real.log_pos (one_lt_inv_iff₀.mpr ⟨hprod_pos, hprod_lt⟩)
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      subst hkz
      have hpos : 0 < 2 * (1 - γ)⁻¹ * Real.log (ξ⁻¹ * (1 - γ)⁻¹) := by positivity
      norm_num at hk; linarith
    have hrate := norm_vStar_sub_vFunc_le_of_isQNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one
      (β := 1 / 2) ⟨by norm_num, by norm_num⟩ hα0 hαs hqnpg hW hk1
    have hv0 : γ * ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ + 1 ≤ (1 - γ)⁻¹ := by
      have hb0 := mul_le_mul_of_nonneg_left (norm_vStar_sub_vFunc_le P r hmdp (π 0))
        hmdp.gamma_nonneg
      have hid : γ * (1 - γ)⁻¹ + 1 = (1 - γ)⁻¹ := by field_simp [h1γ.ne']; ring
      linarith
    have hq_nn : 0 ≤ 1 - (1 / 2 : ℝ) * (1 - γ) := by linarith [hmdp.gamma_nonneg]
    have hq_exp : (1 - (1 / 2 : ℝ) * (1 - γ)) ^ (k - 1) ≤
        Real.exp (((k - 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ) * (1 - γ))) := by
      have h1 : 1 - (1 / 2 : ℝ) * (1 - γ) ≤ Real.exp (-(1 / 2 : ℝ) * (1 - γ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * (1 - γ))]
      exact (pow_le_pow_left₀ hq_nn h1 (k - 1)).trans_eq
        (Real.exp_nat_mul (-(1 / 2 : ℝ) * (1 - γ)) (k - 1)).symm
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
    have hexp_arg : ((k - 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ) * (1 - γ)) ≤
        Real.log (ξ * (1 - γ)) := by
      have h2 : 2 * (1 - γ)⁻¹ * Real.log (ξ⁻¹ * (1 - γ)⁻¹) ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [hkm1]; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (1 / 2) * (1 - γ) by positivity)
      have hsimp : 2 * (1 - γ)⁻¹ * Real.log (ξ⁻¹ * (1 - γ)⁻¹) * ((1 / 2 : ℝ) * (1 - γ)) =
          -Real.log (ξ * (1 - γ)) := by
        rw [hinv_eq, Real.log_inv]; field_simp [h1γ.ne']
      rw [hsimp] at h3; linarith
    have hexp_le : Real.exp (((k - 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ) * (1 - γ))) ≤ ξ * (1 - γ) :=
      (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hprod_pos)
    have hterm1 : (1 - (1 / 2 : ℝ) * (1 - γ)) ^ (k - 1) *
        (γ * ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ + 1) ≤ ξ := by
      calc (1 - (1 / 2 : ℝ) * (1 - γ)) ^ (k - 1) *
            (γ * ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
              vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ + 1)
          ≤ (1 - (1 / 2 : ℝ) * (1 - γ)) ^ (k - 1) * (1 - γ)⁻¹ :=
            mul_le_mul_of_nonneg_left hv0 (pow_nonneg hq_nn _)
        _ ≤ (ξ * (1 - γ)) * (1 - γ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hq_exp.trans hexp_le) (inv_nonneg.mpr h1γ.le)
        _ = ξ := by field_simp [h1γ.ne']
    have herr_eq : 2 * ε / ((1 / 2 : ℝ) * (1 - γ) ^ 2) = 4 * ε / (1 - γ) ^ 2 := by
      field_simp [h1γ.ne']; ring
    rw [herr_eq] at hrate; linarith

end OptimalAnalysis
end MonotoneAndContraction
end FiniteTimeAnalysis

end Papers.arxiv_2605_10671

end
end

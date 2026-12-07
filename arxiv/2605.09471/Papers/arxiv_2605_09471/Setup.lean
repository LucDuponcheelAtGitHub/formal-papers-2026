module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubgaussianTail
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Independence.Basic

/-!
# Multi-Source Transfer Learning Setup, Oracle Minimax Rate, and Benchmarks

Formalizes the multi-source parametric transfer learning problem formulation, the bias parameter
classes, the centered sub-Gaussian estimator distribution class and moment API, the oracle minimax
rate, the intrinsic cost of adaptation, and the normal-mean and linear-regression Gaussian
benchmarks.

## Main declarations

- **Bias parameter spaces**:
  `uniformBiasBall`, `mem_uniformBiasBall_iff`, `biasBall`, `mem_biasBall_iff`,
  `uniformBiasBall_subset_biasBall`, `biasBall_mono`, `const_mem_biasBall`,
  `padBias`, `padBias_zero`, `padBias_succ`, `padBias_nonneg`.
- **Transfer distribution class and moment API**:
  `targetMean`, `transferClass`, `mem_transferClass_iff`,
  `isProbabilityMeasure_of_mem_transferClass`, `iIndepFun_of_mem_transferClass`,
  `integral_mem_biasBall_of_mem_transferClass`, `targetMean_eq_of_mem_transferClass`,
  `integrable_coord_of_mem_transferClass`, `hasCenteredSubgaussianTail_inner_of_mem_transferClass`,
  `integrable_norm_sub_sq_of_mem_transferClass`, `integral_norm_sub_sq_le_of_mem_transferClass`,
  `integrable_norm_sub_pow_four_of_mem_transferClass`,
  `integral_norm_sub_pow_four_le_of_mem_transferClass`, `transferClass_mono_bias`,
  `transferClass_mono_Cτ`, `transferClass_mono_τ`, `multivariateGaussian_pi_mem_transferClass`.
- **Oracle rate, risk, and adaptation cost**:
  `sourceSubsets`, `mem_sourceSubsets_iff`, `sourceSubsets_nonempty`, `oracleRateTerm`,
  `oracleRate`, `oracleRate_le`, `le_oracleRate`, `oracleRate_nonneg`, `oracleRate_pos`,
  `oracleRate_le_targetOnly`, `oracleRate_ge_allPooled`, `oracleRate_mono_bias`,
  `oracleRate_fin_one`, `oracleRate_uniformBiasBall`, `transferSqRisk`, `transferRiskReal`,
  `transferSqRisk_eq_ofReal_transferRiskReal`, `oracleMinimaxERisk`, `adaptationCost`,
  `worstCaseRisk_le_adaptationCost_mul_oracleRate`, `intrinsicCost`.
- **Gaussian benchmarks**:
  `normalMeanEstimator_law`, `normalMeanEstimator_mem_transferClass`,
  `normalMeanEstimator_mem_transferClass_of_eigenvalues₀`, `linearRegressionOLS`,
  `measurable_linearRegressionOLS`, `linearRegressionOLS_law`,
  `linearRegressionOLS_mem_transferClass`.

## Source correspondence

- `JMLR-sections/intro.tex`:
  - Eq. (1.1): `uniformBiasBall`, `uniformBiasBall_def`,
    `mem_uniformBiasBall_iff`.
  - Eq. (1.2): `biasBall`, `biasBall_def`, `mem_biasBall_iff`,
    `uniformBiasBall_subset_biasBall`.
- `JMLR-sections/setup_v3.tex`:
  - Eq. (2.1) and Definition 1: `targetMean`, `transferClass`,
    `transferClass_def`, `mem_transferClass_iff`, `isProbabilityMeasure_of_mem_transferClass`,
    `iIndepFun_of_mem_transferClass`, `targetMean_eq_of_mem_transferClass`,
    `hasCenteredSubgaussianTail_inner_of_mem_transferClass`,
    `integrable_coord_of_mem_transferClass`, `integrable_norm_sub_sq_of_mem_transferClass`,
    `integral_norm_sub_sq_le_of_mem_transferClass`,
    `integrable_norm_sub_pow_four_of_mem_transferClass`,
    `integral_norm_sub_pow_four_le_of_mem_transferClass`, `transferClass_mono_bias`,
    `transferClass_mono_Cτ`, `transferClass_mono_τ`,
    `multivariateGaussian_pi_mem_transferClass`.
  - Example 1: `normalMeanEstimator_law`,
    `normalMeanEstimator_mem_transferClass`,
    `normalMeanEstimator_mem_transferClass_of_eigenvalues₀`.
  - Example 2: `linearRegressionOLS`, `linearRegressionOLS_law`,
    `linearRegressionOLS_mem_transferClass`.
  - Eq. (2.2): `padBias`, `sourceSubsets`, `oracleRateTerm`, `oracleRate`,
    `oracleRate_fin_one`, `oracleRate_uniformBiasBall`.
  - Definition 5: `transferSqRisk`, `transferRiskReal`, `oracleMinimaxERisk`,
    `adaptationCost`, `intrinsicCost`.

## Formalization notes

Two refinements to `def:setup` in `arXiv:2605.09471` are built into the setup definitions here,
with full counterexamples proving necessity deferred to `OracleRate`:
1. `transferClass` makes explicit the centering requirement $\mathbb{E}_P[\widetilde{\theta}_k] =
   \theta_k^\star$ (so the target parameter $\theta_0^\star$ is uniquely determined by $P$).
2. `multivariateGaussian_pi_mem_transferClass` uses the sharp Gaussian tail prefactor hypothesis
   $C_\tau \ge 1/2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Bias Parameter Spaces -/

section BiasSpaces

/-- Uniform-bias parameter class $\Theta_0(h, \mathcal{A}, \|\cdot\|_2)$ consisting of local
parameter tuples $(\theta_0, \dots, \theta_m)$ in $\mathbb{R}^d$ satisfying
$\|\theta_{k+1} - \theta_0\|_2 \le h$ for every informative source index $k \in \mathcal{A}$. -/
@[expose] def uniformBiasBall (d m : ℕ) (h : ℝ) (A : Set (Fin m)) :
    Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
  {θ | ∀ k ∈ A, ‖θ k.succ - θ 0‖ ≤ h}

lemma uniformBiasBall_def (d m : ℕ) (h : ℝ) (A : Set (Fin m)) :
    uniformBiasBall d m h A = {θ | ∀ k ∈ A, ‖θ k.succ - θ 0‖ ≤ h} := rfl

@[simp, grind =]
theorem mem_uniformBiasBall_iff (d m : ℕ) (h : ℝ) (A : Set (Fin m))
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    θ ∈ uniformBiasBall d m h A ↔ ∀ k ∈ A, ‖θ k.succ - θ 0‖ ≤ h := Iff.rfl

/-- Heterogeneous bias ball $\Theta(\mathbf{h}, \|\cdot\|_2)$ consisting of local parameter
tuples $(\theta_0, \dots, \theta_m)$ in $\mathbb{R}^d$ satisfying
$\|\theta_{k+1} - \theta_0\|_2 \le h_k$ for every source domain $k \in \{0, \dots, m - 1\}$. -/
@[expose] def biasBall (d m : ℕ) (h : Fin m → ℝ) :
    Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
  {θ | ∀ k : Fin m, ‖θ k.succ - θ 0‖ ≤ h k}

lemma biasBall_def (d m : ℕ) (h : Fin m → ℝ) :
    biasBall d m h = {θ | ∀ k : Fin m, ‖θ k.succ - θ 0‖ ≤ h k} := rfl

@[simp, grind =]
theorem mem_biasBall_iff (d m : ℕ) (h : Fin m → ℝ)
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    θ ∈ biasBall d m h ↔ ∀ k : Fin m, ‖θ k.succ - θ 0‖ ≤ h k := Iff.rfl

/-- When all source indices are active ($\mathcal{A} = \mathrm{univ}$) and $h \le h'_k$ entrywise,
the uniform bias ball embeds into the heterogeneous bias ball `biasBall d m h'`. -/
theorem uniformBiasBall_subset_biasBall (d m : ℕ) {h : ℝ} {h' : Fin m → ℝ}
    (hh : ∀ k, h ≤ h' k) :
    uniformBiasBall d m h Set.univ ⊆ biasBall d m h' := fun _ hθ k ↦
  (hθ k (Set.mem_univ k)).trans (hh k)

/-- Monotonicity of `biasBall` in the bias configuration vector. -/
theorem biasBall_mono (d m : ℕ) {h h' : Fin m → ℝ} (hh : ∀ k, h k ≤ h' k) :
    biasBall d m h ⊆ biasBall d m h' := fun _ hθ k ↦
  (hθ k).trans (hh k)

/-- Constant tuples lie in `biasBall d m h` whenever every bias bound is nonnegative. -/
theorem const_mem_biasBall {d m : ℕ} {h : Fin m → ℝ} (hh : ∀ k, 0 ≤ h k)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fun _ : Fin (m + 1) ↦ v) ∈ biasBall d m h := fun k ↦ by
  simpa only [sub_self, norm_zero] using hh k

/-- Extension of a source bias vector `h : Fin m → ℝ` by `0` at the target index `0 : Fin (m + 1)`.
-/
@[expose] def padBias {m : ℕ} (h : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases 0 h

lemma padBias_def {m : ℕ} (h : Fin m → ℝ) : padBias h = Fin.cases 0 h := rfl

@[simp]
theorem padBias_zero {m : ℕ} (h : Fin m → ℝ) : padBias h 0 = 0 := rfl

@[simp]
theorem padBias_succ {m : ℕ} (h : Fin m → ℝ) (k : Fin m) : padBias h k.succ = h k := rfl

/-- Nonnegativity of `padBias` whenever all source bias bounds are nonnegative. -/
theorem padBias_nonneg {m : ℕ} {h : Fin m → ℝ} (hh : ∀ k, 0 ≤ h k) (k : Fin (m + 1)) :
    0 ≤ padBias h k :=
  Fin.cases le_rfl hh k

end BiasSpaces

/-! ### 2. Domain-Specific Transfer Distribution Class and Moment API -/

section TransferClass

/-- The target mean $\theta_0^\star(P) := \int \omega_0 \, dP$ of a joint estimator law $P$ on
$(\mathbb{R}^d)^{m+1}$. -/
@[expose] def targetMean {d m : ℕ}
    (P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, ω 0 ∂P

lemma targetMean_def {d m : ℕ}
    (P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))) :
    targetMean P = ∫ ω, ω 0 ∂P := rfl

/-- The centered multi-source transfer probability class $\mathcal{P}(\mathbf{h}, \mathbf{n}, \tau,
C_\tau)$: probability distributions $P$ on $(\mathbb{R}^d)^{m+1}$ with $0 < \tau$, $0 < C_\tau$,
$1 \le n_k$, mutually independent coordinate estimators $\omega \mapsto \omega_k$, and a centering
mean tuple $\theta \in \Theta(\mathbf{h}, \|\cdot\|_2)$ ($\mathbb{E}_P[\omega_k] = \theta_k$)
satisfying the directional sub-Gaussian tail bound
$P\{\langle a, \omega_k - \theta_k\rangle > t\} \le C_\tau e^{-n_k t^2 / (2 \tau^2)}$ for every
unit direction $a$, domain $k$, and $t > 0$. -/
@[expose] def transferClass (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) :
    Set (Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))) :=
  {P | IsProbabilityMeasure P ∧ 0 < τ ∧ 0 < Cτ ∧ (∀ k, 1 ≤ n k) ∧
    iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P ∧
    ∃ θ ∈ biasBall d m h, (∀ k, ∫ ω, ω k ∂P = θ k) ∧
      ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 → ∀ t > 0,
        P.real {ω | t < ⟪a, ω k - θ k⟫_ℝ} ≤ Cτ * Real.exp (-(n k : ℝ) * t ^ 2 / (2 * τ ^ 2))}

lemma transferClass_def (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) :
    transferClass d m h n τ Cτ =
      {P | IsProbabilityMeasure P ∧ 0 < τ ∧ 0 < Cτ ∧ (∀ k, 1 ≤ n k) ∧
        iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P ∧
        ∃ θ ∈ biasBall d m h, (∀ k, ∫ ω, ω k ∂P = θ k) ∧
          ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 → ∀ t > 0,
            P.real {ω | t < ⟪a, ω k - θ k⟫_ℝ} ≤
              Cτ * Real.exp (-(n k : ℝ) * t ^ 2 / (2 * τ ^ 2))} := rfl

@[simp, grind =]
theorem mem_transferClass_iff (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ)
    (P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))) :
    P ∈ transferClass d m h n τ Cτ ↔
      IsProbabilityMeasure P ∧ 0 < τ ∧ 0 < Cτ ∧ (∀ k, 1 ≤ n k) ∧
        iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P ∧
        ∃ θ ∈ biasBall d m h, (∀ k, ∫ ω, ω k ∂P = θ k) ∧
          ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 → ∀ t > 0,
            P.real {ω | t < ⟪a, ω k - θ k⟫_ℝ} ≤
              Cτ * Real.exp (-(n k : ℝ) * t ^ 2 / (2 * τ ^ 2)) := Iff.rfl

section TransferClassAPI

variable {d m : ℕ} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
  {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}

/-- Every distribution in `transferClass` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_transferClass
    (hP : P ∈ transferClass d m h n τ Cτ) : IsProbabilityMeasure P := hP.1

/-- Coordinate estimators under a distribution in `transferClass` are mutually independent. -/
theorem iIndepFun_of_mem_transferClass (hP : P ∈ transferClass d m h n τ Cτ) :
    iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P := hP.2.2.2.2.1

/-- The vector of coordinate means of any distribution in `transferClass d m h n τ Cτ` belongs to
`biasBall d m h`. -/
theorem integral_mem_biasBall_of_mem_transferClass (hP : P ∈ transferClass d m h n τ Cτ) :
    (fun k ↦ ∫ ω, ω k ∂P) ∈ biasBall d m h := by
  obtain ⟨_, _, _, _, _, θ, hθ_ball, hθ_mean, _⟩ := hP
  simpa only [funext hθ_mean] using hθ_ball

/-- At any domain index `k` whose padded bias vanishes, the coordinate mean of a distribution in
`transferClass` equals `targetMean P`. -/
theorem targetMean_eq_of_mem_transferClass (hP : P ∈ transferClass d m h n τ Cτ)
    {k : Fin (m + 1)} (hk : padBias h k = 0) : targetMean P = ∫ ω, ω k ∂P := by
  have hball := integral_mem_biasBall_of_mem_transferClass hP
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
      have hj : h j = 0 := by simpa only [padBias_succ] using hk
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp (hj ▸ hball j))).symm

private lemma integrable_inner_sub_of_tail {k : Fin (m + 1)}
    {X : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hP : IsProbabilityMeasure P) (hX : AEStronglyMeasurable X P)
    (hC : 0 < Cτ) (hσ : 0 < τ) (hnk : 1 ≤ n k)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, X ω⟫_ℝ} ≤ Cτ * Real.exp (-(n k : ℝ) * t ^ 2 / (2 * τ ^ 2)))
    {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) :
    Integrable (fun ω ↦ ⟪a, X ω⟫_ℝ) P := by
  let Z : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦ ⟪a, X ω⟫_ℝ
  have hZ_meas : AEStronglyMeasurable Z P :=
    (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
  let σ : ℝ := τ / Real.sqrt (n k)
  have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hnk
  have hσ_pos : 0 < σ := div_pos hσ (Real.sqrt_pos.mpr hnk_pos)
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
  have hσ2_eq : σ ^ 2 = τ ^ 2 / (n k : ℝ) := by
    dsimp only [σ]; rw [div_pow, Real.sq_sqrt hnk_pos.le]
  have hZ_abs : ∀ t > 0, P.real {ω | t < |Z ω|} ≤ 2 * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
    intro t ht
    have hset : {ω | t < |Z ω|} = {ω | t < Z ω} ∪ {ω | t < ⟪-a, X ω⟫_ℝ} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, inner_neg_left, Z]
    have hneg_a : ‖-a‖ = 1 := by simpa only [norm_neg] using ha
    have hexp : -(n k : ℝ) * t ^ 2 / (2 * τ ^ 2) = -t ^ 2 / (2 * σ ^ 2) := by
      rw [hσ2_eq]; field_simp [hnk_pos.ne', hσ.ne']
    rw [hset]
    calc
      P.real ({ω | t < Z ω} ∪ {ω | t < ⟪-a, X ω⟫_ℝ})
          ≤ P.real {ω | t < Z ω} + P.real {ω | t < ⟪-a, X ω⟫_ℝ} := measureReal_union_le _ _
      _ ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) + Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
            rw [← hexp]; exact add_le_add (htail a ha t ht) (htail (-a) hneg_a t ht)
      _ = 2 * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by ring
  refine ⟨hZ_meas, ?_⟩
  have hlint : ∫⁻ ω, ‖Z ω‖ₑ ∂P = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < |Z ω|} := by
    rw [show (∫⁻ ω, ‖Z ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal |Z ω| ∂P from
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal_abs (Z ω)]
    exact lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun ω ↦ abs_nonneg (Z ω))
      hZ_meas.norm.aemeasurable
  let K₀ : ℝ := 2 * Cτ * Real.exp (1 / (2 * σ ^ 2))
  have hmono :
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < |Z ω|} ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (K₀ * Real.exp (-(σ ^ 2)⁻¹ * t)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    rw [← ofReal_measureReal (measure_ne_top P _)]
    refine (ENNReal.ofReal_le_ofReal (hZ_abs t (Set.mem_Ioi.mp ht))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hexp_arg : -t ^ 2 / (2 * σ ^ 2) ≤ 1 / (2 * σ ^ 2) + -(σ ^ 2)⁻¹ * t := by
      have hnum : -t ^ 2 ≤ 1 - 2 * t := by linarith [sq_nonneg (t - 1)]
      calc
        -t ^ 2 / (2 * σ ^ 2) ≤ (1 - 2 * t) / (2 * σ ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / (2 * σ ^ 2) + -(σ ^ 2)⁻¹ * t := by field_simp [hσ2_pos.ne']; ring
    calc
      2 * Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2))
          ≤ 2 * Cτ * Real.exp (1 / (2 * σ ^ 2) + -(σ ^ 2)⁻¹ * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
      _ = K₀ * Real.exp (-(σ ^ 2)⁻¹ * t) := by dsimp only [K₀]; rw [Real.exp_add]; ring
  have hint_exp :
      IntegrableOn (fun t : ℝ ↦ K₀ * Real.exp (-(σ ^ 2)⁻¹ * t)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (inv_pos.mpr hσ2_pos)).const_mul K₀
  rw [hasFiniteIntegral_def, hlint]
  refine hmono.trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by dsimp only [K₀]; positivity)]
  exact ENNReal.ofReal_lt_top

/-- Each coordinate estimator $\omega \mapsto \omega_k$ is Bochner integrable under any
distribution in `transferClass`. -/
theorem integrable_coord_of_mem_transferClass (hP : P ∈ transferClass d m h n τ Cτ)
    (k : Fin (m + 1)) :
    Integrable (fun ω ↦ ω k) P := by
  obtain ⟨hprob, hτ, hCτ, hn, _, θ, _, _, htail⟩ := hP
  have hmeas_sub : AEStronglyMeasurable (fun ω ↦ ω k - θ k) P :=
    ((measurable_pi_apply k).sub measurable_const).aestronglyMeasurable
  have hint_comp : ∀ i : Fin d,
      Integrable (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), ω k - θ k⟫_ℝ •
        EuclideanSpace.single i (1 : ℝ)) P := fun i ↦
    (integrable_inner_sub_of_tail hprob hmeas_sub hCτ hτ (hn k) (htail k)
      (EuclideanSpace.orthonormal_single.1 i)).smul_const _
  have hsum : (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ ω k - θ k) =
      fun ω ↦ ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), ω k - θ k⟫_ℝ •
        EuclideanSpace.single i (1 : ℝ) := by
    funext ω
    ext j
    simp [EuclideanSpace.inner_single_left, Finset.sum_apply, Pi.single_apply]
  have hint_sub : Integrable (fun ω ↦ ω k - θ k) P := by
    rw [hsum]; exact integrable_finsetSum Finset.univ fun i _ ↦ hint_comp i
  have hadd : Integrable (fun ω ↦ (ω k - θ k) + θ k) P :=
    hint_sub.add (integrable_const (θ k))
  simpa only [sub_add_cancel] using hadd

private lemma directional_tail_of_mem_transferClass
    (hP : P ∈ transferClass d m h n τ Cτ) (k : Fin (m + 1)) :
    let σ : ℝ := τ / Real.sqrt (n k)
    IsProbabilityMeasure P ∧ 0 < Cτ ∧ 0 < σ ∧
      AEStronglyMeasurable (fun ω ↦ ω k - ∫ ω', ω' k ∂P) P ∧
      ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
        (∫ ω, ⟪a, ω k - ∫ ω', ω' k ∂P⟫_ℝ ∂P = 0) ∧
        ∀ t : ℝ, 0 < t →
          P.real {ω | t < ⟪a, ω k - ∫ ω', ω' k ∂P⟫_ℝ} ≤
            Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hint_k : Integrable (fun ω ↦ ω k) P := integrable_coord_of_mem_transferClass hP k
  rcases hP with ⟨hprob, hτ, hCτ, hn, _, θ, _, hmean, htail⟩
  have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hσ_pos : 0 < τ / Real.sqrt (n k) := div_pos hτ (Real.sqrt_pos.mpr hnk_pos)
  have hint : Integrable (fun ω ↦ ω k - ∫ ω', ω' k ∂P) P := hint_k.sub (integrable_const _)
  refine ⟨hprob, hCτ, hσ_pos, hint.aestronglyMeasurable, fun a ha ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · have hcomm := (innerSL ℝ a).integral_comp_comm hint
    have hmean_sub : ∫ ω, (ω k - ∫ ω', ω' k ∂P) ∂P = 0 := by
      simp [integral_sub hint_k (integrable_const _)]
    simpa only [coe_innerSL_apply, hmean_sub, inner_zero_right] using hcomm
  · have hexp : -(n k : ℝ) * t ^ 2 / (2 * τ ^ 2) = -t ^ 2 / (2 * (τ / Real.sqrt (n k)) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hnk_pos.le]; field_simp [hnk_pos.ne', hτ.ne']
    rw [hmean k, ← hexp]; exact htail k a ha t ht

/-- Directional projection $\omega \mapsto \langle a, \omega_k - \int \omega'_k \, dP \rangle$
satisfies `HasCenteredSubgaussianTail` with prefactor `Cτ` and scale `τ / √(n k)` for every
unit direction `a`. -/
theorem hasCenteredSubgaussianTail_inner_of_mem_transferClass
    (hP : P ∈ transferClass d m h n τ Cτ) (k : Fin (m + 1))
    {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) :
    HasCenteredSubgaussianTail (fun ω ↦ ⟪a, ω k - ∫ ω', ω' k ∂P⟫_ℝ) Cτ
      (τ / Real.sqrt (n k)) P :=
  let ⟨_, hCτ, hσ, hmeas, hdir⟩ := directional_tail_of_mem_transferClass hP k
  hasCenteredSubgaussianTail_inner_of_directional_tail hmeas hCτ hσ hdir ha

/-- Squared centered Euclidean norm `ω ↦ ‖ω k - ∫ ω', ω' k ∂P‖ ^ 2` is integrable for every
distribution in `transferClass`. -/
theorem integrable_norm_sub_sq_of_mem_transferClass
    (hP : P ∈ transferClass d m h n τ Cτ) (k : Fin (m + 1)) :
    Integrable (fun ω ↦ ‖ω k - ∫ ω', ω' k ∂P‖ ^ 2) P :=
  let ⟨_, hCτ, hσ, hmeas, hdir⟩ := directional_tail_of_mem_transferClass hP k
  integrable_norm_sq_of_directional_tail hmeas hCτ hσ hdir

/-- Second-moment Euclidean norm bound for a distribution in `transferClass`:
$\int \|\omega_k - \int \omega'_k \, dP\|_2^2 \, dP \le 4 C_\tau d \tau^2 / n_k$. -/
theorem integral_norm_sub_sq_le_of_mem_transferClass
    (hP : P ∈ transferClass d m h n τ Cτ) (k : Fin (m + 1)) :
    ∫ ω, ‖ω k - ∫ ω', ω' k ∂P‖ ^ 2 ∂P ≤ 4 * Cτ * d * τ ^ 2 / (n k : ℝ) := by
  obtain ⟨_, hCτ, hσ, hmeas, hdir⟩ := directional_tail_of_mem_transferClass hP k
  have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hP.2.2.2.1 k
  have hbound := integral_norm_sq_le_of_directional_tail hmeas hCτ hσ hdir
  rw [show (τ / Real.sqrt (n k)) ^ 2 = τ ^ 2 / (n k : ℝ) by
    rw [div_pow, Real.sq_sqrt hnk_pos.le]] at hbound
  linarith [show 4 * Cτ * d * (τ ^ 2 / (n k : ℝ)) = 4 * Cτ * d * τ ^ 2 / (n k : ℝ) by ring]

/-- Fourth-power centered Euclidean norm `ω ↦ ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4` is integrable for
every distribution in `transferClass`. -/
theorem integrable_norm_sub_pow_four_of_mem_transferClass
    (hP : P ∈ transferClass d m h n τ Cτ) (k : Fin (m + 1)) :
    Integrable (fun ω ↦ ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4) P :=
  let ⟨_, hCτ, hσ, hmeas, hdir⟩ := directional_tail_of_mem_transferClass hP k
  integrable_norm_pow_four_of_directional_tail hmeas hCτ hσ hdir

/-- Fourth-moment Euclidean norm bound for a distribution in `transferClass`:
$\int \|\omega_k - \int \omega'_k \, dP\|_2^4 \, dP \le 32 C_\tau d^2 (\tau^2 / n_k)^2$. -/
theorem integral_norm_sub_pow_four_le_of_mem_transferClass
    (hP : P ∈ transferClass d m h n τ Cτ) (k : Fin (m + 1)) :
    ∫ ω, ‖ω k - ∫ ω', ω' k ∂P‖ ^ 4 ∂P ≤
      32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n k : ℝ)) ^ 2 := by
  obtain ⟨_, hCτ, hσ, hmeas, hdir⟩ := directional_tail_of_mem_transferClass hP k
  have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hP.2.2.2.1 k
  have hbound := integral_norm_pow_four_le_of_directional_tail hmeas hCτ hσ hdir
  have hpow : (τ / Real.sqrt (n k)) ^ 4 = (τ ^ 2 / (n k : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, show Real.sqrt (n k) ^ 4 = (Real.sqrt (n k) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hnk_pos.le]; ring
  rwa [hpow] at hbound

private lemma integral_Ioi_exp_neg_div_from {a T : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u / a)) (Set.Ioi T) ∧
      ∫ u in Set.Ioi T, Real.exp (-u / a) = a * Real.exp (-T / a) := by
  let F : ℝ → ℝ := fun u ↦ -a * Real.exp (-u / a)
  have h1 : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ -x / a) (-1 / a) u := fun u ↦ by
    simpa [div_eq_mul_inv] using (hasDerivAt_id u).neg.mul_const a⁻¹
  have hderiv : ∀ u : ℝ, HasDerivAt F (Real.exp (-u / a)) u := fun u ↦
    ((h1 u).exp.const_mul (-a)).congr_deriv (by field_simp [ha.ne'])
  have htend : Tendsto F atTop (𝓝 0) := by
    have hneg : Tendsto (fun u : ℝ ↦ -u / a) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ha)).congr fun u ↦ by
        simp [neg_div]
    simpa [F] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-a)
  have hcont : ContinuousWithinAt F (Set.Ici T) T :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.neg.div_const a))).continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont
    (fun u _ ↦ hderiv u) (fun _ _ ↦ Real.exp_nonneg _) htend
  exact ⟨hint, (integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hderiv u) hint htend).trans
    (by simp [F])⟩

/-- Tail-set second-moment bound for the target estimator under `transferClass`: if `1 ≤ d`,
`0 < δ < 1`, `(d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1`, and `P.real E ≤ δ`, then
`∫ ω in E, ‖ω 0 - targetMean P‖ ^ 2 ∂P ≤ (24 + 32 * Cτ) * δ * max 1 (Real.log (1 / δ))`. -/
theorem setIntegral_target_norm_sq_le_of_mem_transferClass {d m : ℕ} (hd : 1 ≤ d)
    {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ)
    {E : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (hPE : P.real E ≤ δ) :
    ∫ ω in E, ‖ω 0 - targetMean P‖ ^ 2 ∂P ≤
      (24 + 32 * Cτ) * δ * max 1 (Real.log (1 / δ)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hP.2.2.2.1 0
  let Z := fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ ω 0 - targetMean P
  let σ₀ : ℝ := τ / Real.sqrt (n 0 : ℝ); have hσ₀_pos : 0 < σ₀ := by positivity
  have hσ₀_sq : σ₀ ^ 2 = τ ^ 2 / (n 0 : ℝ) := by rw [div_pow, Real.sq_sqrt hn0_pos.le]
  have hσ₀_sq_le : σ₀ ^ 2 ≤ 1 := hσ₀_sq ▸
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd : (1 : ℝ) ≤ d)).trans
      (by simpa [mul_div_assoc] using hqual)
  let σ' : ℝ := 2 * σ₀; have hσ'_sq : σ' ^ 2 = 4 * σ₀ ^ 2 := by dsimp [σ']; ring
  have hnorm_tail : ∀ t : ℝ, 0 < t →
      P.real {ω | t < ‖Z ω‖} ≤ Cτ * (5 : ℝ) ^ d * Real.exp (-t ^ 2 / (2 * σ' ^ 2)) := by
    have hdir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
        P.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) :=
      fun a ha t ht ↦ by simpa only [Z, targetMean_def] using
        (hasCenteredSubgaussianTail_inner_of_mem_transferClass hP 0
          (a := a) ha).measureReal_gt_le ht
    refine fun t ht ↦ ((measureReal_norm_gt_le_euclideanSpace hd hCτ hdir (ε := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) ht).trans_eq (by
        rw [show (1 : ℝ) + 2 / (1 / 2 : ℝ) = 5 by norm_num]; congr 2; rw [hσ'_sq]; ring))
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  let L : ℝ := max 1 (Real.log (1 / δ))
  let T₀ : ℝ := σ' * Real.sqrt (2 * (2 * (d : ℝ) + Real.log (1 / δ)))
  have hT₀_pos : 0 < T₀ := by have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; positivity
  have hT₀_sq : T₀ ^ 2 = 8 * σ₀ ^ 2 * (2 * (d : ℝ) + Real.log (1 / δ)) := by
    dsimp [T₀]; rw [mul_pow, Real.sq_sqrt (by positivity), hσ'_sq]; ring
  have hT₀_sq_le : T₀ ^ 2 ≤ 24 * L := by
    have h1 : 8 * σ₀ ^ 2 * (2 * (d : ℝ)) ≤ 16 := by
      rw [show 8 * σ₀ ^ 2 * (2 * (d : ℝ)) = 16 * ((d : ℝ) * σ₀ ^ 2) by ring, hσ₀_sq,
        ← mul_div_assoc]; linarith
    have h2 := mul_le_mul hσ₀_sq_le (le_max_right 1 (Real.log (1 / δ))) hlog_nn zero_le_one
    linarith [hT₀_sq, le_max_left 1 (Real.log (1 / δ))]
  have h5_exp : (5 : ℝ) ^ d * Real.exp (-T₀ ^ 2 / (2 * σ' ^ 2)) ≤ δ := by
    have h5d : (5 : ℝ) ^ d ≤ Real.exp (2 * (d : ℝ)) := by
      have h5 : (5 : ℝ) ≤ Real.exp 2 := by
        have : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      exact (pow_le_pow_left₀ (by norm_num) h5 d).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have hexp_eq : Real.exp (-T₀ ^ 2 / (2 * σ' ^ 2)) = Real.exp (-(2 * (d : ℝ))) * δ := by
      rw [show -T₀ ^ 2 / (2 * σ' ^ 2) = -(2 * (d : ℝ)) + -Real.log (1 / δ) by
          rw [hT₀_sq, hσ'_sq]; field_simp [hσ₀_pos.ne']; ring, Real.exp_add]
      congr 1; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
    exact (mul_le_mul h5d hexp_eq.le (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq
      (by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
  have hZ_meas : Measurable Z := (measurable_pi_apply 0).sub measurable_const
  let Fset : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := {ω | T₀ < ‖Z ω‖}
  have hF_meas : MeasurableSet Fset := measurableSet_lt measurable_const hZ_meas.norm
  have hPF_le : P.real Fset ≤ Cτ * δ := (hnorm_tail T₀ hT₀_pos).trans (by rw [mul_assoc]; gcongr)
  have hint_Z2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
    simpa only [Z, targetMean_def] using integrable_norm_sub_sq_of_mem_transferClass hP 0
  let g : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → ℝ := Fset.indicator (fun ω ↦ ‖Z ω‖ ^ 2)
  have hint_g : Integrable g P := hint_Z2.indicator hF_meas
  have hmono_int : ∫ ω in E, ‖Z ω‖ ^ 2 ∂P ≤ T₀ ^ 2 * P.real E + ∫ ω, g ω ∂P := by
    have hpt : ∀ ω, E.indicator (fun ω ↦ ‖Z ω‖ ^ 2) ω ≤
        ((fun ω ↦ T₀ ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω) + g) ω := fun ω ↦ by
      by_cases hωE : ω ∈ E <;> by_cases hωF : ω ∈ Fset <;>
        simp only [Pi.add_apply, g, hωE, hωF, Set.indicator_of_mem, Set.indicator_of_notMem,
          not_false_eq_true, mul_one, mul_zero, add_zero, zero_add, le_refl]
      · exact le_add_of_nonneg_of_le (by positivity) le_rfl
      · exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hωF) 2
      · positivity
    rw [← integral_indicator hE]
    refine (integral_mono (hint_Z2.indicator hE)
      ((((integrable_const (1 : ℝ)).indicator hE).const_mul _).add hint_g) hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (((integrable_const (1 : ℝ)).indicator hE).const_mul _) hint_g,
      integral_const_mul, show E.indicator (fun _ ↦ (1 : ℝ)) = E.indicator 1 from rfl,
      integral_indicator_one hE]
  have hlayer_g : ∫ ω, g ω ∂P ≤ Cτ * δ * T₀ ^ 2 + 8 * Cτ * δ * σ₀ ^ 2 := by
    have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
    have hlayer := lintegral_eq_lintegral_meas_lt P (ae_of_all _ hg_nn)
      ((hZ_meas.norm.pow_const 2).indicator hF_meas).aemeasurable
    rw [(ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg_nn)).symm] at hlayer
    have hpart1 : ∫⁻ u in Set.Ioc (0 : ℝ) (T₀ ^ 2), P {ω | u < g ω} ≤
        ENNReal.ofReal (Cτ * δ * T₀ ^ 2) := by
      refine (setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_).trans (by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by positivity),
          mul_comm])
      have hsub : {ω | u < g ω} ⊆ Fset := fun ω hω ↦ by
        have hω' : u < Fset.indicator (fun ω ↦ ‖Z ω‖ ^ 2) ω := hω
        by_contra hnot; rw [Set.indicator_of_notMem hnot] at hω'; linarith [hu.1]
      rw [← ofReal_measureReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub (measure_ne_top P _)).trans hPF_le)
    have hpart2 : ∫⁻ u in Set.Ioi (T₀ ^ 2), P {ω | u < g ω} ≤
        ENNReal.ofReal (8 * Cτ * δ * σ₀ ^ 2) := by
      obtain ⟨hint_tail, hval_tail⟩ := integral_Ioi_exp_neg_div_from
        (T := T₀ ^ 2) (by positivity : 0 < 2 * σ' ^ 2)
      have hle_pt : ∀ u ∈ Set.Ioi (T₀ ^ 2), P {ω | u < g ω} ≤
          ENNReal.ofReal (Cτ * (5 : ℝ) ^ d) * ENNReal.ofReal (Real.exp (-u / (2 * σ' ^ 2))) :=
        fun u hu ↦ by
          have hu_pos : 0 < u := (sq_nonneg T₀).trans_lt hu
          have hsub : {ω | u < g ω} ⊆ {ω | Real.sqrt u < ‖Z ω‖} := fun ω hω ↦ by
            have hω' : u < Fset.indicator (fun ω ↦ ‖Z ω‖ ^ 2) ω := hω
            by_cases hωF : ω ∈ Fset
            · rw [Set.indicator_of_mem hωF] at hω'
              exact show Real.sqrt u < ‖Z ω‖ from lt_of_not_ge fun hle ↦ by
                linarith [pow_le_pow_left₀ (norm_nonneg (Z ω)) hle 2, Real.sq_sqrt hu_pos.le]
            · rw [Set.indicator_of_notMem hωF] at hω'; linarith
          rw [← ofReal_measureReal (measure_ne_top P _), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (((measureReal_mono hsub (measure_ne_top P _)).trans
            (hnorm_tail (Real.sqrt u) (Real.sqrt_pos.mpr hu_pos))).trans_eq
              (by rw [Real.sq_sqrt hu_pos.le]))
      calc ∫⁻ u in Set.Ioi (T₀ ^ 2), P {ω | u < g ω}
          ≤ ∫⁻ u in Set.Ioi (T₀ ^ 2), ENNReal.ofReal (Cτ * (5 : ℝ) ^ d) *
              ENNReal.ofReal (Real.exp (-u / (2 * σ' ^ 2))) :=
            setLIntegral_mono' measurableSet_Ioi hle_pt
        _ = ENNReal.ofReal (Cτ * (5 : ℝ) ^ d) *
              ∫⁻ u in Set.Ioi (T₀ ^ 2), ENNReal.ofReal (Real.exp (-u / (2 * σ' ^ 2))) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const _)))
        _ = ENNReal.ofReal (Cτ * (5 : ℝ) ^ d *
              (2 * σ' ^ 2 * Real.exp (-T₀ ^ 2 / (2 * σ' ^ 2)))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
              (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hval_tail,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (8 * Cτ * δ * σ₀ ^ 2) := ENNReal.ofReal_le_ofReal (by
            nlinarith [mul_le_mul_of_nonneg_left h5_exp (by positivity : 0 ≤ 2 * Cτ * σ' ^ 2),
              hσ'_sq])
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by
      rw [hlayer, ← Set.Ioc_union_Ioi_eq_Ioi (sq_nonneg T₀),
        lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
      exact (add_le_add hpart1 hpart2).trans_eq
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have : T₀ ^ 2 * P.real E ≤ 24 * L * δ :=
    mul_le_mul hT₀_sq_le hPE measureReal_nonneg (by positivity)
  have : Cτ * δ * T₀ ^ 2 ≤ Cτ * δ * (24 * L) := by gcongr
  have : 8 * Cτ * δ * σ₀ ^ 2 ≤ 8 * Cτ * δ * L := by
    have : σ₀ ^ 2 ≤ L := hσ₀_sq_le.trans (le_max_left 1 _); gcongr
  dsimp only [L] at *; linarith [hmono_int, hlayer_g]

/-- Monotonicity of `transferClass` in the bias configuration `h`. -/
theorem transferClass_mono_bias {h' : Fin m → ℝ} (hh : ∀ k, h k ≤ h' k) :
    transferClass d m h n τ Cτ ⊆ transferClass d m h' n τ Cτ :=
  fun _ ⟨hp, hτ, hC, hn, hind, θ, hb, hm, ht⟩ ↦
    ⟨hp, hτ, hC, hn, hind, θ, biasBall_mono d m hh hb, hm, ht⟩

/-- Monotonicity of `transferClass` in the tail prefactor `Cτ`. -/
theorem transferClass_mono_Cτ {Cτ' : ℝ} (hC : Cτ ≤ Cτ') :
    transferClass d m h n τ Cτ ⊆ transferClass d m h n τ Cτ' :=
  fun _ ⟨hp, hτ, hCτ, hn, hind, θ, hb, hm, ht⟩ ↦ ⟨hp, hτ, hCτ.trans_le hC, hn, hind, θ, hb, hm,
    fun k a ha t ht' ↦ (ht k a ha t ht').trans (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _))⟩

/-- Monotonicity of `transferClass` in the sub-Gaussian scale `τ`. -/
theorem transferClass_mono_τ {τ' : ℝ} (hτ : τ ≤ τ') :
    transferClass d m h n τ Cτ ⊆ transferClass d m h n τ' Cτ := by
  rintro P ⟨hprob, hτ0, hCτ, hn, hindep, θ, hθ_ball, hmean, htail⟩
  refine ⟨hprob, hτ0.trans_le hτ, hCτ, hn, hindep, θ, hθ_ball, hmean, fun k a ha t ht ↦
    (htail k a ha t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCτ.le)⟩
  simp only [neg_mul, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg t))
    (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0.le hτ 2) zero_le_two)

end TransferClassAPI

private lemma gaussianReal_measureReal_Ioi_add_le {m v c : ℝ} (hv : 0 ≤ v)
    (hvc : v ≤ c) {t : ℝ} (ht : 0 < t) :
    (gaussianReal m ⟨v, hv⟩).real (Set.Ioi (m + t)) ≤
      (1 / 2 : ℝ) * Real.exp (-t ^ 2 / (2 * c)) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · have h0 : (⟨0, hv⟩ : ℝ≥0) = (0 : ℝ≥0) := rfl
    rw [h0, gaussianReal_zero_var, Measure.real, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith : m ∉ Set.Ioi (m + t))]
    simp only [ENNReal.toReal_zero]; positivity
  · have hmap : gaussianReal m ⟨v, hv⟩ = (gaussianReal 0 1).map (fun x ↦ m + Real.sqrt v * x) := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1; · ring
      · ext; simp [Real.sq_sqrt hv]; rfl
    have hpre : (fun x : ℝ ↦ m + Real.sqrt v * x) ⁻¹' Set.Ioi (m + t) =
        Set.Ioi (t / Real.sqrt v) := by
      ext x; have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hs]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre,
      ← gaussianQ_eq_measureReal_Ioi]
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_pos ht (Real.sqrt_pos.mpr hv_pos)).le).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [neg_div, neg_div, neg_le_neg_iff, div_pow, Real.sq_sqrt hv,
      show t ^ 2 / v / 2 = t ^ 2 / (2 * v) by field_simp [hv_pos.ne']]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)

private theorem multivariateGaussian_pi_mem_transferClass_of_posSemidef
    {d m : ℕ} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ biasBall d m h)
    {S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k, (S k).PosSemidef) (hS_norm : ∀ k, ‖S k‖ ≤ τ ^ 2 / (n k : ℝ))
    (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) (hn : ∀ k, 1 ≤ n k) :
    Measure.pi (fun k ↦ multivariateGaussian (θ k) (S k)) ∈ transferClass d m h n τ Cτ := by
  refine ⟨inferInstance, hτ, lt_of_lt_of_le (by norm_num) hCτ, hn,
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id, θ, hθ, fun k ↦ ?_,
    fun k a ha t ht ↦ ?_⟩
  · have hmp := measurePreserving_eval (fun j ↦ multivariateGaussian (θ j) (S j)) k
    have heq : (∫ ω, ω k ∂Measure.pi fun j ↦ multivariateGaussian (θ j) (S j)) =
        ∫ x, x ∂(Measure.pi fun j ↦ multivariateGaussian (θ j) (S j)).map (Function.eval k) :=
      (integral_map (μ := Measure.pi fun j ↦ multivariateGaussian (θ j) (S j))
        (φ := Function.eval k) (f := id)
        (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id).symm
    rw [heq, hmp.map_eq]; exact integral_id_multivariateGaussian
  · have hmp := measurePreserving_eval (fun j ↦ multivariateGaussian (θ j) (S j)) k
    have hm_sub : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | t < ⟪a, x - θ k⟫_ℝ} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [show {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | t < ⟪a, ω k - θ k⟫_ℝ} =
        Function.eval k ⁻¹' {x | t < ⟪a, x - θ k⟫_ℝ} from rfl,
      hmp.measureReal_preimage hm_sub.nullMeasurableSet,
      show {x : EuclideanSpace ℝ (Fin d) | t < ⟪a, x - θ k⟫_ℝ} =
        (fun x ↦ ⟪a, x⟫_ℝ) ⁻¹' Set.Ioi (⟪a, θ k⟫_ℝ + t) by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, inner_sub_right]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
      TauCeti.Probability.map_inner_multivariateGaussian (θ k) a (hS k)]
    set v : ℝ := ⟪a, (S k).toEuclideanLin a⟫_ℝ
    have hv_nn : 0 ≤ v := by
      simpa [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, dotProduct_comm] using (hS k).dotProduct_mulVec_nonneg a.ofLp
    have hv_le : v ≤ τ ^ 2 / (n k : ℝ) :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (by
        simpa [Matrix.toLpLin_apply] using (S k).l2_opNorm_mulVec a) (norm_nonneg a)).trans
        (by rw [ha, one_mul, mul_one]; exact hS_norm k))
    have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hn k
    have hq := gaussianReal_measureReal_Ioi_add_le (m := ⟪a, θ k⟫_ℝ) hv_nn hv_le ht
    have hNN : (⟨v, hv_nn⟩ : ℝ≥0) = v.toNNReal := by ext; simp [Real.coe_toNNReal v hv_nn]
    rw [← hNN]
    refine hq.trans ?_
    rw [show -t ^ 2 / (2 * (τ ^ 2 / (n k : ℝ))) = -(n k : ℝ) * t ^ 2 / (2 * τ ^ 2) by
      field_simp [hnk_pos.ne', hτ.ne']]
    exact mul_le_mul_of_nonneg_right hCτ (Real.exp_nonneg _)

/-- Product of independent multivariate Gaussian distributions with mean tuple
$\theta \in \Theta(\mathbf{h}, \|\cdot\|_2)$ and covariances $(\tau^2 / n_k) I_d$ belongs to
`transferClass d m h n τ Cτ` whenever $\tau > 0$, $C_\tau \ge 1/2$, and $n_k \ge 1$. -/
theorem multivariateGaussian_pi_mem_transferClass
    {d m : ℕ} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ biasBall d m h)
    (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) (hn : ∀ k, 1 ≤ n k) :
    Measure.pi (fun k ↦ multivariateGaussian (θ k)
      ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∈
        transferClass d m h n τ Cτ := by
  refine multivariateGaussian_pi_mem_transferClass_of_posSemidef hθ
    (fun k ↦ Matrix.PosSemidef.one.smul (div_nonneg (sq_nonneg τ) (Nat.cast_nonneg _)))
    (fun k ↦ ?_) hτ hCτ hn
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
  have hnn : 0 ≤ τ ^ 2 / (n k : ℝ) := div_nonneg (sq_nonneg τ) (Nat.cast_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg hnn]; exact mul_le_of_le_one_right hnn h1

end TransferClass

/-! ### 3. Oracle Rate, Risk, and Adaptation Cost Definitions -/

section OracleRate

/-- All subsets $S \subseteq \{0, \dots, m\}$ containing the target index `0`. -/
@[expose] def sourceSubsets (m : ℕ) : Finset (Finset (Fin (m + 1))) :=
  (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun S ↦ (0 : Fin (m + 1)) ∈ S)

lemma sourceSubsets_def (m : ℕ) :
    sourceSubsets m =
      (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun S ↦ (0 : Fin (m + 1)) ∈ S) := rfl

@[simp, grind =]
theorem mem_sourceSubsets_iff (m : ℕ) (S : Finset (Fin (m + 1))) :
    S ∈ sourceSubsets m ↔ (0 : Fin (m + 1)) ∈ S := by
  simp [sourceSubsets_def]

/-- The target singleton `{0}` belongs to `sourceSubsets m`. -/
theorem singleton_zero_mem_sourceSubsets (m : ℕ) :
    ({0} : Finset (Fin (m + 1))) ∈ sourceSubsets m := by simp

/-- The full domain finset `Finset.univ` belongs to `sourceSubsets m`. -/
theorem univ_mem_sourceSubsets (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))) ∈ sourceSubsets m := by simp

/-- `sourceSubsets m` is nonempty (witnessed by `{0}`). -/
theorem sourceSubsets_nonempty (m : ℕ) : (sourceSubsets m).Nonempty :=
  ⟨{0}, singleton_zero_mem_sourceSubsets m⟩

/-- Bias-variance objective $d \tau^2 / N_S + h_S^2$ associated with an integration subset
$S \subseteq \{0, \dots, m\}$ containing `0`. -/
@[expose] def oracleRateTerm (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (S : Finset (Fin (m + 1))) : ℝ :=
  (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) +
    ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)) ^ 2

lemma oracleRateTerm_def (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (S : Finset (Fin (m + 1))) :
    oracleRateTerm d m h n τ S =
      (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) +
        ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)) ^ 2 := rfl

/-- Every `oracleRateTerm` is nonnegative. -/
theorem oracleRateTerm_nonneg (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (S : Finset (Fin (m + 1))) : 0 ≤ oracleRateTerm d m h n τ S := by
  unfold oracleRateTerm; positivity

@[simp]
theorem oracleRateTerm_singleton_zero (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    oracleRateTerm d m h n τ {0} = (d : ℝ) * τ ^ 2 / (n 0 : ℝ) := by
  simp [oracleRateTerm]

/-- Evaluation of `oracleRateTerm` when all source bias bounds vanish. -/
theorem oracleRateTerm_zero_bias (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (S : Finset (Fin (m + 1))) :
    oracleRateTerm d m 0 n τ S = (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) := by
  have hsup : (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias (0 : Fin m → ℝ)) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · cases k using Fin.cases <;> simp
    · exact Finset.le_sup' (padBias (0 : Fin m → ℝ)) (Finset.mem_insert_self 0 S)
  simp [oracleRateTerm, hsup]

/-- Oracle minimax rate $\mathfrak{R}(\mathbf{h}, \mathbf{n}, \tau) :=
\min_{\{0\} \subseteq S \subseteq \{0, \dots, m\}} (d \tau^2 / N_S + h_S^2)$. -/
@[expose] def oracleRate (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ) : ℝ :=
  (sourceSubsets m).inf' (sourceSubsets_nonempty m) (oracleRateTerm d m h n τ)

lemma oracleRate_def (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    oracleRate d m h n τ =
      (sourceSubsets m).inf' (sourceSubsets_nonempty m) (oracleRateTerm d m h n τ) := rfl

section OracleRateAPI

variable (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ)

/-- Upper bound on `oracleRate` by evaluating at any subset `S ∈ sourceSubsets m`. -/
theorem oracleRate_le {S : Finset (Fin (m + 1))} (hS : S ∈ sourceSubsets m) :
    oracleRate d m h n τ ≤ oracleRateTerm d m h n τ S :=
  Finset.inf'_le (oracleRateTerm d m h n τ) hS

/-- Lower bound on `oracleRate` from a uniform lower bound across all `S ∈ sourceSubsets m`. -/
theorem le_oracleRate {r : ℝ} (hr : ∀ S ∈ sourceSubsets m, r ≤ oracleRateTerm d m h n τ S) :
    r ≤ oracleRate d m h n τ :=
  (Finset.le_inf'_iff (sourceSubsets_nonempty m) (oracleRateTerm d m h n τ)).mpr hr

/-- `oracleRate` is always nonnegative. -/
theorem oracleRate_nonneg : 0 ≤ oracleRate d m h n τ :=
  le_oracleRate d m h n τ fun S _ ↦ oracleRateTerm_nonneg d m h n τ S

/-- `oracleRate` never exceeds the target-only variance rate $d \tau^2 / n_0$. -/
theorem oracleRate_le_targetOnly : oracleRate d m h n τ ≤ (d : ℝ) * τ ^ 2 / (n 0 : ℝ) :=
  (oracleRate_le d m h n τ (singleton_zero_mem_sourceSubsets m)).trans_eq
    (oracleRateTerm_singleton_zero d m h n τ)

end OracleRateAPI

/-- `oracleRate` is strictly positive whenever `1 ≤ d`, `0 < τ`, and `1 ≤ n k` for all `k`. -/
theorem oracleRate_pos {d m : ℕ} (hd : 1 ≤ d) (h : Fin m → ℝ) {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) : 0 < oracleRate d m h n τ := by
  refine (Finset.lt_inf'_iff (sourceSubsets_nonempty m)).mpr fun S hS ↦ ?_
  have h0S : (0 : Fin (m + 1)) ∈ S := (mem_sourceSubsets_iff m S).mp hS
  have hNS_pos : 0 < ∑ k ∈ S, (n k : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hn 0)
      (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n k)) h0S)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm_pos : 0 < (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) := by positivity
  linarith [sq_nonneg ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)),
    show oracleRateTerm d m h n τ S = _ from oracleRateTerm_def d m h n τ S]

/-- `oracleRate` is bounded below by the fully pooled variance rate
$d \tau^2 / \sum_{k=0}^m n_k$ whenever `1 ≤ n k` for all `k`. -/
theorem oracleRate_ge_allPooled (d m : ℕ) (h : Fin m → ℝ) {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) (τ : ℝ) :
    (d : ℝ) * τ ^ 2 / (∑ k : Fin (m + 1), (n k : ℝ)) ≤ oracleRate d m h n τ := by
  refine le_oracleRate d m h n τ fun S hS ↦ ?_
  have h0S : (0 : Fin (m + 1)) ∈ S := (mem_sourceSubsets_iff m S).mp hS
  have hNS_pos : 0 < ∑ k ∈ S, (n k : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hn 0)
      (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n k)) h0S)
  have hNS_le : ∑ k ∈ S, (n k : ℝ) ≤ ∑ k : Fin (m + 1), (n k : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ Nat.cast_nonneg (n k)
  have hdiv : (d : ℝ) * τ ^ 2 / (∑ k : Fin (m + 1), (n k : ℝ)) ≤
      (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) hNS_pos hNS_le
  linarith [sq_nonneg ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)),
    show oracleRateTerm d m h n τ S = _ from oracleRateTerm_def d m h n τ S]

/-- `oracleRate` is monotone in the bias vector `h`. -/
theorem oracleRate_mono_bias (d m : ℕ) {h h' : Fin m → ℝ} (hh : ∀ k, h k ≤ h' k)
    (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    oracleRate d m h n τ ≤ oracleRate d m h' n τ := by
  refine le_oracleRate d m h' n τ fun S hS ↦ (oracleRate_le d m h n τ hS).trans ?_
  have hpad : ∀ k : Fin (m + 1), padBias h k ≤ padBias h' k := Fin.cases le_rfl hh
  have hsup_nn : 0 ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) := by
    simpa only [padBias_zero] using
      Finset.le_sup' (padBias h) (Finset.mem_insert_self 0 S)
  have hsup_le : (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) ≤
      (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h') :=
    Finset.sup'_le _ _ fun k hk ↦ (hpad k).trans (Finset.le_sup' (padBias h') hk)
  rw [oracleRateTerm_def, oracleRateTerm_def]
  gcongr

/-- Closed-form evaluation of `oracleRate` for a single source domain ($m = 1$) when $h_0 \ge 0$:
$\mathfrak{R}(\mathbf{h}, \mathbf{n}, \tau) =
\min(d\tau^2 / (n_0 + n_1) + h_0^2, d\tau^2 / n_0)$. -/
theorem oracleRate_fin_one (d : ℕ) {h : Fin 1 → ℝ} (hh : 0 ≤ h 0) (n : Fin 2 → ℕ) (τ : ℝ) :
    oracleRate d 1 h n τ =
      min ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) + h 0 ^ 2) ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) := by
  have hsup_univ : (insert 0 (Finset.univ : Finset (Fin 2))).sup'
      (Finset.insert_nonempty 0 Finset.univ) (padBias h) = h 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
      (Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem (Finset.mem_univ (1 : Fin 2))))
    cases k using Fin.cases with
    | zero => rw [padBias_zero]; exact hh
    | succ j => rw [padBias_succ, Fin.eq_zero j]
  apply le_antisymm
  · refine le_min ?_ (oracleRate_le_targetOnly d 1 h n τ)
    have hterm : oracleRateTerm d 1 h n τ Finset.univ =
        (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) + h 0 ^ 2 := by
      rw [oracleRateTerm_def, hsup_univ, Fin.sum_univ_two]
    rw [← hterm]; exact oracleRate_le d 1 h n τ (univ_mem_sourceSubsets 1)
  · refine le_oracleRate d 1 h n τ fun S hS ↦ ?_
    have h0S : (0 : Fin 2) ∈ S := (mem_sourceSubsets_iff 1 S).mp hS
    by_cases h1S : (1 : Fin 2) ∈ S
    · have hSuniv : S = Finset.univ := by ext k; fin_cases k <;> simp [h0S, h1S]
      rw [hSuniv, oracleRateTerm_def, hsup_univ, Fin.sum_univ_two]; exact min_le_left _ _
    · have hS0 : S = {0} := by ext k; fin_cases k <;> simp [h0S, h1S]
      rw [hS0, oracleRateTerm_singleton_zero]; exact min_le_right _ _

/-- Closed-form evaluation of `oracleRate` under a uniform-bias configuration
$h_k = h \cdot \mathbf{1}_{k \in \mathcal{A}} + 1 \cdot \mathbf{1}_{k \notin \mathcal{A}}$
when $0 \le h$ and $d \tau^2 / n_0 \le 1$. -/
theorem oracleRate_uniformBiasBall {d m : ℕ} {h : ℝ} (hh : 0 ≤ h) (A : Finset (Fin m))
    {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ}
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    oracleRate d m (fun k ↦ if k ∈ A then h else 1) n τ =
      min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ))
        ((d : ℝ) * τ ^ 2 / (∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ)) + h ^ 2) := by
  let hv : Fin m → ℝ := fun k ↦ if k ∈ A then h else 1
  let SA : Finset (Fin (m + 1)) := insert 0 (A.image Fin.succ)
  have hSA_mem : SA ∈ sourceSubsets m := by simp [SA]
  apply le_antisymm
  · refine le_min (oracleRate_le_targetOnly d m hv n τ) ?_
    refine (oracleRate_le d m hv n τ hSA_mem).trans ?_
    dsimp only [oracleRateTerm]
    have hsup_le : (insert 0 SA).sup' (Finset.insert_nonempty 0 SA) (padBias hv) ≤ h := by
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self 0 _)] at hk
      rcases Finset.mem_insert.mp hk with rfl | hkA
      · rw [padBias_zero]; exact hh
      · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hkA
        rw [padBias_succ]; simp [hv, hjA]
    have hsup_nn : 0 ≤ (insert 0 SA).sup' (Finset.insert_nonempty 0 SA) (padBias hv) := by
      have h0 := Finset.le_sup' (padBias hv) (Finset.mem_insert_self 0 SA)
      rwa [padBias_zero] at h0
    have hSA_eq : ∑ k ∈ SA, (n k : ℝ) = ∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ) := rfl
    rw [hSA_eq]; gcongr
  · refine le_oracleRate d m hv n τ fun S hS ↦ ?_
    have h0S : (0 : Fin (m + 1)) ∈ S := (mem_sourceSubsets_iff m S).mp hS
    by_cases hout : ∃ j : Fin m, j.succ ∈ S ∧ j ∉ A
    · obtain ⟨j, hjS, hjA⟩ := hout
      have h1_le : 1 ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias hv) := by
        have hle := Finset.le_sup' (padBias hv)
          (Finset.mem_insert_of_mem (b := (0 : Fin (m + 1))) hjS)
        simpa only [padBias_succ, hv, hjA, ↓reduceIte] using hle
      have hsq_le : 1 ≤ ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias hv)) ^ 2 := by
        nlinarith
      have hterm_ge : 1 ≤ oracleRateTerm d m hv n τ S := by
        rw [oracleRateTerm_def]
        have hd_nn : 0 ≤ (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) := by positivity
        linarith
      exact (min_le_left _ _).trans (hqual.trans hterm_ge)
    · push Not at hout
      by_cases hS0 : S = {0}
      · rw [hS0, oracleRateTerm_singleton_zero]; exact min_le_left _ _
      · have hsub : S ⊆ SA := by
          intro k hkS
          cases k using Fin.cases with
          | zero => exact Finset.mem_insert_self 0 _
          | succ j => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ (hout j hkS))
        have hex_src : ∃ j : Fin m, j.succ ∈ S := by
          by_contra hnone
          apply hS0; ext k
          cases k using Fin.cases with
          | zero => simp [h0S]
          | succ j =>
              simp only [Finset.mem_singleton, Fin.succ_ne_zero, iff_false]
              exact fun hkS ↦ hnone ⟨j, hkS⟩
        obtain ⟨j₀, hj₀S⟩ := hex_src
        have hh_le : h ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias hv) := by
          have hle := Finset.le_sup' (padBias hv)
            (Finset.mem_insert_of_mem (b := (0 : Fin (m + 1))) hj₀S)
          simpa only [padBias_succ, hv, hout j₀ hj₀S, ↓reduceIte] using hle
        have hNS_pos : 0 < ∑ k ∈ S, (n k : ℝ) :=
          lt_of_lt_of_le (by exact_mod_cast hn 0)
            (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n k)) h0S)
        have hNS_le : ∑ k ∈ S, (n k : ℝ) ≤ ∑ k ∈ SA, (n k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
        have hdiv : (d : ℝ) * τ ^ 2 / (∑ k ∈ SA, (n k : ℝ)) ≤
            (d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hNS_pos hNS_le
        have hsq : h ^ 2 ≤ ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias hv)) ^ 2 :=
          pow_le_pow_left₀ hh hh_le 2
        exact (min_le_right _ _).trans (by rw [oracleRateTerm_def]; exact add_le_add hdiv hsq)

end OracleRate

/-! ### 4. Risk, Minimax Risk, and Intrinsic Cost of Adaptation -/

section RiskAndCost

section RiskDefs

variable {d m : ℕ}
  (est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
  (θ₀ : EuclideanSpace ℝ (Fin d))
  (P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)))

/-- Extended-real mean squared error $\mathbb{E}_P[\|\widehat{\theta}_0 - \theta_0\|_2^2]$ of an
estimator `est` for estimating a target parameter `θ₀` under distribution `P`. -/
@[expose] def transferSqRisk : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (‖est ω - θ₀‖ ^ 2) ∂P

lemma transferSqRisk_def :
    transferSqRisk est θ₀ P = ∫⁻ ω, ENNReal.ofReal (‖est ω - θ₀‖ ^ 2) ∂P := rfl

/-- Real-valued Bochner mean squared error $\mathbb{E}_P[\|\widehat{\theta}_0 - \theta_0\|_2^2]$.
-/
@[expose] def transferRiskReal : ℝ :=
  ∫ ω, ‖est ω - θ₀‖ ^ 2 ∂P

lemma transferRiskReal_def :
    transferRiskReal est θ₀ P = ∫ ω, ‖est ω - θ₀‖ ^ 2 ∂P := rfl

/-- `transferRiskReal` is nonnegative. -/
theorem transferRiskReal_nonneg : 0 ≤ transferRiskReal est θ₀ P :=
  integral_nonneg fun _ ↦ sq_nonneg _

end RiskDefs

section RiskAPI

variable {d m : ℕ}
  {est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
  {θ₀ : EuclideanSpace ℝ (Fin d)}
  {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}

/-- Whenever `ω ↦ ‖est ω - θ₀‖ ^ 2` is Bochner integrable under `P`, `transferSqRisk` equals
`ENNReal.ofReal (transferRiskReal est θ₀ P)`. -/
theorem transferSqRisk_eq_ofReal_transferRiskReal
    (hint : Integrable (fun ω ↦ ‖est ω - θ₀‖ ^ 2) P) :
    transferSqRisk est θ₀ P = ENNReal.ofReal (transferRiskReal est θ₀ P) :=
  (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

/-- Upper bound on `transferSqRisk` from a pointwise a.e. bound on the squared error. -/
theorem transferSqRisk_le {g : _ → ℝ≥0∞}
    (hle : ∀ᵐ ω ∂P, ENNReal.ofReal (‖est ω - θ₀‖ ^ 2) ≤ g ω) :
    transferSqRisk est θ₀ P ≤ ∫⁻ ω, g ω ∂P :=
  lintegral_mono_ae hle

/-- Lower bound on `transferSqRisk` from a pointwise a.e. lower bound on the squared error. -/
theorem le_transferSqRisk {g : _ → ℝ≥0∞}
    (hle : ∀ᵐ ω ∂P, g ω ≤ ENNReal.ofReal (‖est ω - θ₀‖ ^ 2)) :
    ∫⁻ ω, g ω ∂P ≤ transferSqRisk est θ₀ P :=
  lintegral_mono_ae hle

end RiskAPI

/-- Oracle minimax extended-real risk
$\inf_{\widehat{\theta}_{0,\mathbf{h}}} \sup_{P \in \mathcal{P}(\mathbf{h}, \mathbf{n}, \tau,
C_\tau)} \mathbb{E}_P[\|\widehat{\theta}_{0,\mathbf{h}} - \theta_0^\star(P)\|_2^2]$
over measurable estimators. -/
@[expose]
def oracleMinimaxERisk (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) : ℝ≥0∞ :=
  ⨅ est : {f : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) //
      Measurable f},
    ⨆ P : transferClass d m h n τ Cτ, transferSqRisk est.1 (targetMean P.1) P.1

lemma oracleMinimaxERisk_def (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) :
    oracleMinimaxERisk d m h n τ Cτ =
      ⨅ est : {f : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) //
          Measurable f},
        ⨆ P : transferClass d m h n τ Cτ, transferSqRisk est.1 (targetMean P.1) P.1 := rfl

section MinimaxAPI

variable {d m : ℕ} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}

/-- Upper bound on `oracleMinimaxERisk` via a specific measurable estimator. -/
theorem oracleMinimaxERisk_le
    {est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hest : Measurable est) :
    oracleMinimaxERisk d m h n τ Cτ ≤
      ⨆ P : transferClass d m h n τ Cτ, transferSqRisk est (targetMean P.1) P.1 := by
  let g : {f : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) //
      Measurable f} → ℝ≥0∞ :=
    fun f ↦ ⨆ P : transferClass d m h n τ Cτ, transferSqRisk f.1 (targetMean P.1) P.1
  exact iInf_le g ⟨est, hest⟩

/-- Lower bound on `oracleMinimaxERisk` from a uniform lower bound on all measurable estimators. -/
theorem le_oracleMinimaxERisk {r : ℝ≥0∞}
    (hr : ∀ est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
      Measurable est →
      r ≤ ⨆ P : transferClass d m h n τ Cτ, transferSqRisk est (targetMean P.1) P.1) :
    r ≤ oracleMinimaxERisk d m h n τ Cτ :=
  le_iInf fun est ↦ hr est.1 est.2

end MinimaxAPI

/-- Adaptation cost $\mathfrak{C}(\widehat{\theta}_0, \mathcal{H}) :=
\sup_{\mathbf{h} \in \mathcal{H}} \frac{\sup_{P \in \mathcal{P}(\mathbf{h}, \mathbf{n}, \tau,
C_\tau)} \mathbb{E}_P[\|\widehat{\theta}_0 - \theta_0^\star(P)\|_2^2]}
{\mathfrak{R}(\mathbf{h}, \mathbf{n}, \tau)}$ of an estimator `est` over a class `H` of bias
configurations. -/
@[expose] def adaptationCost (d m : ℕ) (H : Set (Fin m → ℝ)) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ)
    (est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ h : H,
    (⨆ P : transferClass d m h.1 n τ Cτ, transferSqRisk est (targetMean P.1) P.1) /
      ENNReal.ofReal (oracleRate d m h.1 n τ)

lemma adaptationCost_def (d m : ℕ) (H : Set (Fin m → ℝ)) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ)
    (est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    adaptationCost d m H n τ Cτ est =
      ⨆ h : H,
        (⨆ P : transferClass d m h.1 n τ Cτ, transferSqRisk est (targetMean P.1) P.1) /
          ENNReal.ofReal (oracleRate d m h.1 n τ) := rfl

/-- Intrinsic cost of adaptation $\mathfrak{C}^\star(\mathcal{H}) :=
\inf_{\widehat{\theta}_0} \mathfrak{C}(\widehat{\theta}_0, \mathcal{H})$ over measurable
estimators. -/
@[expose]
def intrinsicCost (d m : ℕ) (H : Set (Fin m → ℝ)) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) : ℝ≥0∞ :=
  ⨅ est : {f : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) //
      Measurable f},
    adaptationCost d m H n τ Cτ est.1

lemma intrinsicCost_def (d m : ℕ) (H : Set (Fin m → ℝ)) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) :
    intrinsicCost d m H n τ Cτ =
      ⨅ est : {f : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) //
          Measurable f},
        adaptationCost d m H n τ Cτ est.1 := rfl

section AdaptationAPI

variable {d m : ℕ} {H : Set (Fin m → ℝ)} {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}

/-- Upper bound on `adaptationCost` from a uniform normalized risk bound across `H`. -/
theorem adaptationCost_le
    {est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0∞}
    (hc : ∀ h ∈ H,
      (⨆ P : transferClass d m h n τ Cτ, transferSqRisk est (targetMean P.1) P.1) /
        ENNReal.ofReal (oracleRate d m h n τ) ≤ c) :
    adaptationCost d m H n τ Cτ est ≤ c :=
  iSup_le fun h ↦ hc h.1 h.2

/-- Lower bound on `adaptationCost` by evaluating at a single configuration `h ∈ H`. -/
theorem le_adaptationCost
    {est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {h : Fin m → ℝ} (hh : h ∈ H) :
    (⨆ P : transferClass d m h n τ Cτ, transferSqRisk est (targetMean P.1) P.1) /
        ENNReal.ofReal (oracleRate d m h n τ) ≤
      adaptationCost d m H n τ Cτ est :=
  le_iSup (fun b : H ↦
    (⨆ P : transferClass d m b.1 n τ Cτ, transferSqRisk est (targetMean P.1) P.1) /
      ENNReal.ofReal (oracleRate d m b.1 n τ)) ⟨h, hh⟩

/-- Any distribution `P ∈ transferClass d m h n τ Cτ` with `h ∈ H` has MSE bounded by
`adaptationCost d m H n τ Cτ est * ENNReal.ofReal (oracleRate d m h n τ)` whenever
`0 < oracleRate d m h n τ`. -/
theorem worstCaseRisk_le_adaptationCost_mul_oracleRate
    {est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {h : Fin m → ℝ} (hh : h ∈ H) (hr : 0 < oracleRate d m h n τ)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) :
    transferSqRisk est (targetMean P) P ≤
      adaptationCost d m H n τ Cτ est * ENNReal.ofReal (oracleRate d m h n τ) := by
  have h1 : transferSqRisk est (targetMean P) P ≤
      ⨆ Q : transferClass d m h n τ Cτ, transferSqRisk est (targetMean Q.1) Q.1 :=
    le_iSup (fun Q : transferClass d m h n τ Cτ ↦ transferSqRisk est (targetMean Q.1) Q.1)
      ⟨P, hP⟩
  have hdiv : (⨆ Q : transferClass d m h n τ Cτ, transferSqRisk est (targetMean Q.1) Q.1) /
      ENNReal.ofReal (oracleRate d m h n τ) ≤ adaptationCost d m H n τ Cτ est :=
    le_adaptationCost hh
  have hne0 : ENNReal.ofReal (oracleRate d m h n τ) ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  exact h1.trans ((ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mp hdiv)

/-- Upper bound on `intrinsicCost` via a specific measurable estimator. -/
theorem intrinsicCost_le
    {est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hest : Measurable est) :
    intrinsicCost d m H n τ Cτ ≤ adaptationCost d m H n τ Cτ est := by
  let g : {f : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) //
      Measurable f} → ℝ≥0∞ :=
    fun f ↦ adaptationCost d m H n τ Cτ f.1
  exact iInf_le g ⟨est, hest⟩

/-- Lower bound on `intrinsicCost` from a uniform lower bound on all measurable estimators. -/
theorem le_intrinsicCost {c : ℝ≥0∞}
    (hc : ∀ est : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
      Measurable est → c ≤ adaptationCost d m H n τ Cτ est) :
    c ≤ intrinsicCost d m H n τ Cτ :=
  le_iInf fun est ↦ hc est.1 est.2

end AdaptationAPI

end RiskAndCost

/-! ### 5. Gaussian Benchmarks: Normal Mean Estimation and Linear Regression OLS -/

section GaussianBenchmarks

section GaussianHelpers

private lemma iIndepFun_sigma_snd {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ : ι → Type*} {E : Type*} [MeasurableSpace E]
    {Z : (i : ι) → κ i → Ω → E}
    (hindep : iIndepFun (fun (p : (i : ι) × κ i) (ω : Ω) ↦ Z p.1 p.2 ω) P) (i : ι) :
    iIndepFun (Z i) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro t sets hsets
  have hinj : Function.Injective (Sigma.mk i : κ i → (k : ι) × κ k) := fun _ _ h ↦ by
    cases h; rfl
  let sets' : (p : (k : ι) × κ k) → Set E := fun p ↦
    if h : p.1 = i then sets (h ▸ p.2) else Set.univ
  have hsets' : ∀ p ∈ t.image (Sigma.mk i), MeasurableSet (sets' p) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    simpa only [sets', dite_true] using hsets j hj
  have hmeas_eq := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
    (t.image (Sigma.mk i)) (sets := sets') hsets'
  have hinter : ⋂ p ∈ t.image (Sigma.mk i), (fun ω ↦ Z p.1 p.2 ω) ⁻¹' sets' p =
      ⋂ j ∈ t, Z i j ⁻¹' sets j := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_image, Set.mem_preimage]
    constructor
    · intro h j hj
      simpa only [sets', dite_true] using h ⟨i, j⟩ ⟨j, hj, rfl⟩
    · rintro h p ⟨j, hj, rfl⟩
      simpa only [sets', dite_true] using h j hj
  have hprod : ∏ p ∈ t.image (Sigma.mk i), P ((fun ω ↦ Z p.1 p.2 ω) ⁻¹' sets' p) =
      ∏ j ∈ t, P (Z i j ⁻¹' sets j) := by
    rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [sets', dite_true]
  rwa [hinter, hprod] at hmeas_eq

private lemma pi_map_piCurry {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {E : Type*} [MeasurableSpace E] (μ : ∀ (i : ι), κ i → Measure E)
    [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi fun p : (i : ι) × κ i ↦ μ p.1 p.2).map
        (MeasurableEquiv.piCurry (fun _ _ ↦ E)) =
      Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j := by
  have hsymm :
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j).map
          (MeasurableEquiv.piCurry (fun _ _ ↦ E)).symm =
        Measure.pi fun p : (i : ι) × κ i ↦ μ p.1 p.2 := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [MeasurableEquiv.map_apply]
    have hpre : (MeasurableEquiv.piCurry (fun _ _ ↦ E)).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ s ⟨i, j⟩ := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Sigma.forall]
      rfl
    rw [hpre, Measure.pi_pi, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Measure.pi_pi]
  exact ((MeasurableEquiv.piCurry (fun _ _ ↦ E)).map_apply_eq_iff_map_symm_apply_eq).mpr
    hsymm.symm

private lemma map_block_eval_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {Z : (i : ι) → κ i → Ω → E}
    (hindep : iIndepFun (fun (p : (i : ι) × κ i) (ω : Ω) ↦ Z p.1 p.2 ω) P)
    (hZ : ∀ i j, Measurable (Z i j))
    (g : (i : ι) → (κ i → E) → F) (hg : ∀ i, Measurable (g i)) :
    P.map (fun ω i ↦ g i (fun j ↦ Z i j ω)) =
      Measure.pi fun i ↦ P.map (fun ω ↦ g i (fun j ↦ Z i j ω)) := by
  have _ : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hpi : P.map (fun ω (p : (i : ι) × κ i) ↦ Z p.1 p.2 ω) =
      Measure.pi fun p : (i : ι) × κ i ↦ P.map (Z p.1 p.2) :=
    hindep.map_fun_eq_pi_map fun p ↦ (hZ p.1 p.2).aemeasurable
  have hcurried : P.map (fun ω i j ↦ Z i j ω) =
      Measure.pi fun i ↦ Measure.pi fun j ↦ P.map (Z i j) := by
    have hcomp2 : (fun ω i j ↦ Z i j ω) =
        (MeasurableEquiv.piCurry (fun _ _ ↦ E)) ∘
          (fun ω (p : (i : ι) × κ i) ↦ Z p.1 p.2 ω) := by
      ext ω i j; rfl
    have _ : ∀ i j, IsProbabilityMeasure (P.map (Z i j)) := fun i j ↦
      ⟨by rw [Measure.map_apply_of_aemeasurable (hZ i j).aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    rw [hcomp2, ← Measure.map_map (MeasurableEquiv.piCurry _).measurable (by fun_prop), hpi]
    exact pi_map_piCurry fun i j ↦ P.map (Z i j)
  have hmarg : ∀ i, P.map (fun ω ↦ g i (fun j ↦ Z i j ω)) =
      (Measure.pi fun j ↦ P.map (Z i j)).map (g i) := by
    intro i
    have hind_i : iIndepFun (Z i) P := iIndepFun_sigma_snd hindep i
    have hpi_i : P.map (fun ω j ↦ Z i j ω) = Measure.pi fun j ↦ P.map (Z i j) :=
      hind_i.map_fun_eq_pi_map fun j ↦ (hZ i j).aemeasurable
    rw [← hpi_i, Measure.map_map (hg i) (by fun_prop)]
    rfl
  have hcomp3 : (fun ω i ↦ g i (fun j ↦ Z i j ω)) =
      (fun f i ↦ g i (f i)) ∘ (fun ω i j ↦ Z i j ω) := rfl
  rw [hcomp3, ← Measure.map_map (by fun_prop) (by fun_prop), hcurried,
    Measure.pi_map_pi fun i ↦ (hg i).aemeasurable]
  simp_rw [hmarg]

private lemma hasLaw_fin_sum_multivariateGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype κ] [DecidableEq κ] {Z : ι → Ω → EuclideanSpace ℝ κ}
    {m : ι → EuclideanSpace ℝ κ} {S : ι → Matrix κ κ ℝ} (hindep : iIndepFun Z P)
    (s : Finset ι) (hZ : ∀ i ∈ s, HasLaw (Z i) (multivariateGaussian (m i) (S i)) P)
    (hS : ∀ i ∈ s, (S i).PosSemidef) :
    HasLaw (∑ i ∈ s, Z i) (multivariateGaussian (∑ i ∈ s, m i) (∑ i ∈ s, S i)) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : iIndepFun (fun i : s ↦ Z i) P := hindep.precomp Subtype.val_injective
  have hsublaw : ∀ i : s, HasLaw (Z i) (multivariateGaussian (m i) (S i)) P := fun i ↦ hZ i i.2
  have key : ∀ t : Finset s,
      HasLaw (∑ i ∈ t, Z (i : ι))
        (multivariateGaussian (∑ i ∈ t, m (i : ι)) (∑ i ∈ t, S (i : ι))) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, TauCeti.Probability.multivariateGaussian_zero_right]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i t hi ih =>
        have hind : IndepFun (∑ j ∈ t, Z (j : ι)) (Z (i : ι)) P :=
          hsub.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hsublaw j).aemeasurable) hi
        have hSt : (∑ j ∈ t, S (j : ι)).PosSemidef :=
          Matrix.posSemidef_sum t fun j _ ↦ hS j j.2
        have hadd := hind.symm.hasLaw_add (hsublaw i) ih
        rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
          (m i) (∑ j ∈ t, m j) (hS i i.2) hSt] at hadd
        simpa only [Finset.sum_insert hi] using hadd
  have hfun : (∑ i ∈ s, Z i) = ∑ i : s, Z (i : ι) := (Finset.sum_coe_sort s Z).symm
  rw [hfun, ← Finset.sum_coe_sort s m, ← Finset.sum_coe_sort s S]
  exact key Finset.univ

end GaussianHelpers

/-- **Normal mean estimator law**: if $n \ge 1$ and
$Z_0, \dots, Z_{n-1}$ are i.i.d.\ $\mathcal{N}(\theta, \Sigma)$ on $\mathbb{R}^d$ with $\Sigma$
positive semidefinite, then the sample mean $n^{-1} \sum_{i=0}^{n-1} Z_i$ has law
$\mathcal{N}(\theta, n^{-1} \Sigma)$. -/
theorem normalMeanEstimator_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (multivariateGaussian θ S) P) :
    HasLaw (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω)
      (multivariateGaussian θ ((n : ℝ)⁻¹ • S)) P := by
  have hsum := hasLaw_fin_sum_multivariateGaussian hindep Finset.univ (fun i _ ↦ hZ i)
    (fun _ _ ↦ hS)
  have hsum_θ : ∑ _ : Fin n, θ = (n : ℝ) • θ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ n]
  have hsum_S : ∑ _ : Fin n, S = (n : ℝ) • S := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ n]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have haff := TauCeti.Probability.map_add_smul_multivariateGaussian ((n : ℝ) • θ)
    (hS.smul (Nat.cast_nonneg (α := ℝ) n)) 0 (n : ℝ)⁻¹
  rw [show (0 : EuclideanSpace ℝ (Fin d)) + (n : ℝ)⁻¹ • ((n : ℝ) • θ) = θ by
      rw [zero_add, smul_smul, inv_mul_cancel₀ hn0, one_smul],
    show ((n : ℝ)⁻¹) ^ 2 • ((n : ℝ) • S) = (n : ℝ)⁻¹ • S by
      rw [smul_smul]; congr 1; field_simp [hn0]] at haff
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (0 : EuclideanSpace ℝ (Fin d)) + (n : ℝ)⁻¹ • z) := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω) =
      (fun z ↦ (0 : EuclideanSpace ℝ (Fin d)) + (n : ℝ)⁻¹ • z) ∘ (∑ i : Fin n, Z i) by
        ext ω; simp,
    ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hsum.aemeasurable,
    hsum.map_eq, hsum_θ, hsum_S, haff]

section NormalMeanBenchmarks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {d m : ℕ} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ : ℝ}
  {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}

/-- Joint law of the multi-source normal sample means belongs to `transferClass d m h n τ 1`
whenever the local covariance matrices satisfy $S_k \succeq 0$ and $\|S_k\|_2 \le \tau^2$.
-/
theorem normalMeanEstimator_mem_transferClass (hθ : θ ∈ biasBall d m h)
    {S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ k, (S k).PosSemidef)
    (hS_norm : ∀ k, ‖S k‖ ≤ τ ^ 2) (hτ : 0 < τ) (hn : ∀ k, 1 ≤ n k)
    {Z : (k : Fin (m + 1)) → Fin (n k) → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : ∀ k i, Measurable (Z k i))
    (hindep : iIndepFun (fun (p : (k : Fin (m + 1)) × Fin (n k)) (ω : Ω) ↦ Z p.1 p.2 ω) P)
    (hZ : ∀ k i, HasLaw (Z k i) (multivariateGaussian (θ k) (S k)) P) :
    P.map (fun ω k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Z k i ω) ∈
      transferClass d m h n τ 1 := by
  let g : (k : Fin (m + 1)) → (Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun k f ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), f i
  have hpi := map_block_eval_eq_pi hindep hZ_meas g fun k ↦ by dsimp [g]; fun_prop
  have hmarg : ∀ k, P.map (fun ω ↦ g k (fun i ↦ Z k i ω)) =
      multivariateGaussian (θ k) ((n k : ℝ)⁻¹ • S k) := fun k ↦
    (normalMeanEstimator_law (hn k) (hS k) (iIndepFun_sigma_snd hindep k) (hZ k)).map_eq
  change P.map (fun ω k ↦ g k (fun i ↦ Z k i ω)) ∈ transferClass d m h n τ 1
  rw [hpi]; simp_rw [hmarg]
  refine multivariateGaussian_pi_mem_transferClass_of_posSemidef hθ
    (fun k ↦ (hS k).smul (inv_nonneg.mpr (Nat.cast_nonneg _))) (fun k ↦ ?_) hτ (by norm_num) hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hS_norm k) (Nat.cast_nonneg _)

/-- Eigenvalue version of `normalMeanEstimator_mem_transferClass` for `1 ≤ d`: bounding the
largest eigenvalue `(hS k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ τ ^ 2` places the
joint sample-mean law in `transferClass d m h n τ 1`. -/
theorem normalMeanEstimator_mem_transferClass_of_eigenvalues₀ (hd : 1 ≤ d) (hθ : θ ∈ biasBall d m h)
    {S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ k, (S k).PosSemidef)
    (hS_eig : ∀ k, (hS k).isHermitian.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ τ ^ 2)
    (hτ : 0 < τ) (hn : ∀ k, 1 ≤ n k)
    {Z : (k : Fin (m + 1)) → Fin (n k) → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : ∀ k i, Measurable (Z k i))
    (hindep : iIndepFun (fun (p : (k : Fin (m + 1)) × Fin (n k)) (ω : Ω) ↦ Z p.1 p.2 ω) P)
    (hZ : ∀ k i, HasLaw (Z k i) (multivariateGaussian (θ k) (S k)) P) :
    P.map (fun ω k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Z k i ω) ∈
      transferClass d m h n τ 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine normalMeanEstimator_mem_transferClass hθ hS (fun k ↦ ?_) hτ hn hZ_meas hindep hZ
  rw [(hS k).l2_opNorm_eq_eigenvalues₀_zero]
  exact hS_eig k

end NormalMeanBenchmarks

/-- Ordinary least-squares estimator
$\widetilde{\theta} := \widehat{\Sigma}^{-1} (n^{-1} X^\top y)$ for fixed design
$X \in \mathbb{R}^{n \times d}$ and response vector $y \in \mathbb{R}^n$, where
$\widehat{\Sigma} := n^{-1} X^\top X$. -/
@[expose]
def linearRegressionOLS {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  (((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ * ((n : ℝ)⁻¹ • Xᵀ)).toEuclideanLin y

lemma linearRegressionOLS_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    linearRegressionOLS X y =
      (((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ * ((n : ℝ)⁻¹ • Xᵀ)).toEuclideanLin y := rfl

/-- Measurability of `linearRegressionOLS` in the response vector `y`. -/
@[fun_prop]
theorem measurable_linearRegressionOLS {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (linearRegressionOLS X) := by
  rw [funext (linearRegressionOLS_def X)]; fun_prop

/-- **Linear regression OLS law**: under the linear model
$Y = X \theta + \varepsilon$ with $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_n)$ and positive
definite scaled Gram matrix $\widehat{\Sigma} = n^{-1} X^\top X$, the OLS estimator satisfies
$\widetilde{\theta} \sim \mathcal{N}(\theta, (\sigma^2 / n) \widehat{\Sigma}^{-1})$. -/
theorem linearRegressionOLS_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (hgram : ((n : ℝ)⁻¹ • (Xᵀ * X)).PosDef) (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    HasLaw (fun ω ↦ linearRegressionOLS X (X.toEuclideanLin θ + ε ω))
      (multivariateGaussian θ ((σ ^ 2 / (n : ℝ)) • ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹)) P := by
  let Sgram : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • (Xᵀ * X)
  let L : Matrix (Fin d) (Fin n) ℝ := Sgram⁻¹ * ((n : ℝ)⁻¹ • Xᵀ)
  have hdet : IsUnit Sgram.det := (Matrix.isUnit_iff_isUnit_det Sgram).mp hgram.isUnit
  have hLX : L * X = 1 := by
    dsimp only [L, Sgram]
    rw [Matrix.mul_assoc, Matrix.smul_mul]
    exact Matrix.nonsing_inv_mul _ hdet
  have hL_X_θ : L.toEuclideanLin (X.toEuclideanLin θ) = θ := by
    apply WithLp.ofLp_injective 2
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hLX,
      Matrix.one_mulVec]
  have hfun : (fun ω ↦ linearRegressionOLS X (X.toEuclideanLin θ + ε ω)) =
      (fun z ↦ L.toEuclideanLin z + θ) ∘ ε := by
    ext ω; dsimp only [Function.comp_apply]
    rw [linearRegressionOLS_def, map_add, hL_X_θ, add_comm]
  have hS := Matrix.PosSemidef.one (R := ℝ) (n := Fin n) |>.smul (sq_nonneg σ)
  have hSinv_symm : Sgram⁻¹ᵀ = Sgram⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hgram.inv.isHermitian
  have hcov : L * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * L.transpose =
      (σ ^ 2 / (n : ℝ)) • Sgram⁻¹ := by
    have hLT : L.transpose = ((n : ℝ)⁻¹ • X) * Sgram⁻¹ := by
      dsimp only [L]
      rw [Matrix.transpose_mul, hSinv_symm, Matrix.transpose_smul, Matrix.transpose_transpose]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hLT]
    have hmul : L * (((n : ℝ)⁻¹ • X) * Sgram⁻¹) = (n : ℝ)⁻¹ • Sgram⁻¹ := by
      calc L * (((n : ℝ)⁻¹ • X) * Sgram⁻¹)
          = (L * ((n : ℝ)⁻¹ • X)) * Sgram⁻¹ := (Matrix.mul_assoc L ((n : ℝ)⁻¹ • X) Sgram⁻¹).symm
        _ = (n : ℝ)⁻¹ • Sgram⁻¹ := by rw [Matrix.mul_smul, hLX, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul, smul_smul, div_eq_mul_inv]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian 0 hS L θ
  rw [map_zero, zero_add, hcov] at hmap
  have hg : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin z + θ) := by fun_prop
  refine ⟨by rw [hfun]; exact hg.comp_aemeasurable hε.aemeasurable, ?_⟩
  rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hε.aemeasurable, hε.map_eq, hmap]

/-- Joint law of the multi-source linear-regression OLS estimators belongs to
`transferClass d m h n τ 1` when each scaled Gram matrix is positive definite and
$\|\sigma_k^2 \widehat{\Sigma}_k^{-1}\|_2 \le \tau^2$. -/
theorem linearRegressionOLS_mem_transferClass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ : ℝ}
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ biasBall d m h)
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ)
    (hgram : ∀ k, ((n k : ℝ)⁻¹ • ((X k)ᵀ * X k)).PosDef) (σ : Fin (m + 1) → ℝ)
    (hnorm : ∀ k, ‖(σ k) ^ 2 • ((n k : ℝ)⁻¹ • ((X k)ᵀ * X k))⁻¹‖ ≤ τ ^ 2)
    (hτ : 0 < τ) (hn : ∀ k, 1 ≤ n k) {ε : (k : Fin (m + 1)) → Ω → EuclideanSpace ℝ (Fin (n k))}
    (hε_meas : ∀ k, Measurable (ε k)) (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) (multivariateGaussian 0 ((σ k) ^ 2 • 1)) P) :
    P.map (fun ω k ↦ linearRegressionOLS (X k) ((X k).toEuclideanLin (θ k) + ε k ω)) ∈
      transferClass d m h n τ 1 := by
  let g : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin (n k)) → EuclideanSpace ℝ (Fin d) :=
    fun k z ↦ linearRegressionOLS (X k) ((X k).toEuclideanLin (θ k) + z)
  have hindep_g : iIndepFun (fun k ω ↦ g k (ε k ω)) P :=
    hindep.comp g fun k ↦ by dsimp [g]; fun_prop
  have hpi : P.map (fun ω k ↦ g k (ε k ω)) = Measure.pi fun k ↦ P.map (fun ω ↦ g k (ε k ω)) :=
    hindep_g.map_fun_eq_pi_map fun k ↦
      ((by dsimp [g]; fun_prop : Measurable (g k)).comp (hε_meas k)).aemeasurable
  have hmarg : ∀ k, P.map (fun ω ↦ g k (ε k ω)) =
      multivariateGaussian (θ k) ((σ k ^ 2 / (n k : ℝ)) • ((n k : ℝ)⁻¹ • ((X k)ᵀ * X k))⁻¹) :=
    fun k ↦ (linearRegressionOLS_law (X k) (hgram k) (θ k) (σ k) (hε k)).map_eq
  change P.map (fun ω k ↦ g k (ε k ω)) ∈ transferClass d m h n τ 1
  rw [hpi]; simp_rw [hmarg]
  refine multivariateGaussian_pi_mem_transferClass_of_posSemidef hθ
    (fun k ↦ (hgram k).inv.posSemidef.smul (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
    (fun k ↦ ?_) hτ (by norm_num) hn
  rw [show (σ k ^ 2 / (n k : ℝ)) • ((n k : ℝ)⁻¹ • ((X k)ᵀ * X k))⁻¹ =
        (n k : ℝ)⁻¹ • ((σ k) ^ 2 • ((n k : ℝ)⁻¹ • ((X k)ᵀ * X k))⁻¹) by
      rw [smul_smul, div_eq_inv_mul], norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hnorm k) (Nat.cast_nonneg _)

end GaussianBenchmarks

end Papers.arxiv_2605_09471

end

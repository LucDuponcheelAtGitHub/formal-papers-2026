module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.HasLaw

/-!
# Core Definitions and Regularity Assumptions for Makeham Boundary Inference

Core definitions, likelihood-ratio test statistic, regularity conditions `(A1)`–`(A4)`, normalized
score, Fisher information matrix, Schur-complement efficient information, weighted least-squares
projection objective, and limiting half-chi-squared mixture distribution for Makeham mortality
models.

## Main declarations

* `Papers.arxiv_2610_03685.MakehamModel`: parametric age-specific mortality model
  `κ + h(x_i, θ)` with baseline exposures `e_bar i > 0` and parameter space `[0, κ_bar] × 𝒯`.
* `Papers.arxiv_2610_03685.totalHazard`, `Papers.arxiv_2610_03685.poissonExperiment`,
  `Papers.arxiv_2610_03685.logLik`, `Papers.arxiv_2610_03685.lrtStat`: population force of
  mortality, independent Poisson count law under proportional exposure growth `e_{i,n} = n e_bar i`,
  log-likelihood, and likelihood-ratio statistic `T`.
* `Papers.arxiv_2610_03685.gradH`, `Papers.arxiv_2610_03685.scoreBasis`,
  `Papers.arxiv_2610_03685.normScore`, `Papers.arxiv_2610_03685.fisherInfoMatrix`,
  `Papers.arxiv_2610_03685.infoKappaKappa`, `Papers.arxiv_2610_03685.infoThetaKappa`,
  `Papers.arxiv_2610_03685.infoThetaTheta`, `Papers.arxiv_2610_03685.efficientInfo`,
  `Papers.arxiv_2610_03685.wlsProjectionObj`: score vector, normalized Fisher information matrix,
  block partitions, Schur-complement efficient information `j_eff`, and weighted least-squares
  projection form.
* `Papers.arxiv_2610_03685.AssumptionsA1toA4`: standing regularity assumptions `(A1)`–`(A4)`.
* `Papers.arxiv_2610_03685.halfChiSqOneMeasure`, `Papers.arxiv_2610_03685.makehamPValue`:
  equal mixture `(1/2) δ_0 + (1/2) χ²_1` and asymptotic right-tailed `p`-value.

## Source correspondence

* Section 2 and Appendix A in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-- Parametric Makeham mortality model on `m` age intervals with `p`-dimensional nuisance
parameter vector `θ`, age-dependent hazard component `h i θ`, positive baseline exposures
`eBar i > 0`, Makeham upper bound `kappaBar > 0`, nuisance parameter set `paramSet`, and true
null nuisance parameter `theta0`. -/
@[ext]
structure MakehamModel (m p : ℕ) where
  /-- Age-dependent hazard component `h(x_i, θ)` at age index `i`. -/
  h : Fin m → EuclideanSpace ℝ (Fin p) → ℝ
  /-- Baseline exposure `e_bar_i > 0` in age interval `i`. -/
  eBar : Fin m → ℝ
  /-- Positivity of baseline exposures. -/
  eBar_pos : ∀ i : Fin m, 0 < eBar i
  /-- Upper bound `κ_bar > 0` on the Makeham parameter space `[0, κ_bar]`. -/
  kappaBar : ℝ
  /-- Positivity of the Makeham parameter upper bound. -/
  kappaBar_pos : 0 < kappaBar
  /-- Fitted nuisance parameter set `𝒯 ⊆ ℝ^p`. -/
  paramSet : Set (EuclideanSpace ℝ (Fin p))
  /-- True nuisance parameter `θ_0` under the null hypothesis `κ = 0`. -/
  theta0 : EuclideanSpace ℝ (Fin p)

section CoreDefinitions

variable {m p : ℕ}

/-- Population force of mortality `μ_bar(x_i; κ, θ) = κ + h(x_i, θ)` at age index `i`. -/
def totalHazard (M : MakehamModel m p) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin m) : ℝ :=
  κ + M.h i θ

theorem totalHazard_def (M : MakehamModel m p) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (i : Fin m) : totalHazard M κ θ i = κ + M.h i θ := by
  unfold totalHazard; rfl

@[simp]
theorem totalHazard_zero (M : MakehamModel m p) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    totalHazard M 0 θ i = M.h i θ := by
  rw [totalHazard_def, zero_add]

/-- Nonnegative Poisson rate `n * e_bar_i * max (κ + h_i(θ)) 0` at exposure scale `n`. -/
def poissonRate (M : MakehamModel m p) (n : ℕ) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (i : Fin m) : ℝ≥0 :=
  ⟨(n : ℝ) * M.eBar i * max (totalHazard M κ θ i) 0,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (M.eBar_pos i).le) (le_max_right _ _)⟩

theorem poissonRate_coe_of_nonneg (M : MakehamModel m p) (n : ℕ) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin m) (hnonneg : 0 ≤ totalHazard M κ θ i) :
    (poissonRate M n κ θ i : ℝ) = (n : ℝ) * M.eBar i * totalHazard M κ θ i := by
  change (n : ℝ) * M.eBar i * max (totalHazard M κ θ i) 0 = _
  rw [max_eq_left hnonneg]

/-- Joint distribution of independent Poisson death counts
`D_{i,n} ~ Poisson(n * e_bar_i * (κ + h_i(θ)))` across `i : Fin m`. -/
def poissonExperiment (M : MakehamModel m p) (n : ℕ) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    Measure (Fin m → ℕ) :=
  Measure.pi fun i : Fin m ↦ poissonMeasure (poissonRate M n κ θ i)

theorem poissonExperiment_def (M : MakehamModel m p) (n : ℕ) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    poissonExperiment M n κ θ =
      Measure.pi fun i : Fin m ↦ poissonMeasure (poissonRate M n κ θ i) := by
  unfold poissonExperiment; rfl

instance instIsProbabilityMeasurePoissonExperiment (M : MakehamModel m p) (n : ℕ) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : IsProbabilityMeasure (poissonExperiment M n κ θ) := by
  unfold poissonExperiment; infer_instance

/-- Log-likelihood `ℓ_n(κ, θ) = ∑_i (D_i log(κ + h_i(θ)) - n e_bar_i (κ + h_i(θ)))` up to
parameter-free factorial constants. -/
def logLik (M : MakehamModel m p) (n : ℕ) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (d : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m,
    ((d i : ℝ) * Real.log (totalHazard M κ θ i) - (n : ℝ) * M.eBar i * totalHazard M κ θ i)

theorem logLik_def (M : MakehamModel m p) (n : ℕ) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (d : Fin m → ℕ) :
    logLik M n κ θ d = ∑ i : Fin m,
      ((d i : ℝ) * Real.log (totalHazard M κ θ i) - (n : ℝ) * M.eBar i * totalHazard M κ θ i) := by
  unfold logLik; rfl

/-- Likelihood-ratio test statistic `T = 2 (ℓ_n(κ_hat, θ_hat) - ℓ_n(0, θ0_hat))`. -/
def lrtStat (M : MakehamModel m p) (n : ℕ) (kappa_hat : ℝ)
    (theta_hat θ0_hat : EuclideanSpace ℝ (Fin p)) (d : Fin m → ℕ) : ℝ :=
  2 * (logLik M n kappa_hat theta_hat d - logLik M n 0 θ0_hat d)

theorem lrtStat_def (M : MakehamModel m p) (n : ℕ) (kappa_hat : ℝ)
    (theta_hat θ0_hat : EuclideanSpace ℝ (Fin p)) (d : Fin m → ℕ) :
    lrtStat M n kappa_hat theta_hat θ0_hat d =
      2 * (logLik M n kappa_hat theta_hat d - logLik M n 0 θ0_hat d) := by
  unfold lrtStat; rfl

/-- Gradient vector `r_i = ∇_θ h_i(θ_0) ∈ ℝ^p` of the age-dependent hazard at the null truth. -/
def gradH (M : MakehamModel m p) (i : Fin m) : EuclideanSpace ℝ (Fin p) :=
  gradient (M.h i) M.theta0

theorem gradH_def (M : MakehamModel m p) (i : Fin m) :
    gradH M i = gradient (M.h i) M.theta0 := by
  unfold gradH; rfl

/-- Augmented derivative vector `b_i = (1, r_i^⊤)^⊤ ∈ ℝ^{p+1}` for `(κ, θ)`. -/
def scoreBasis (M : MakehamModel m p) (i : Fin m) : EuclideanSpace ℝ (Fin (p + 1)) :=
  (WithLp.equiv 2 (Fin (p + 1) → ℝ)).symm (Fin.cons 1 fun j : Fin p ↦ gradH M i j)

@[simp]
theorem scoreBasis_zero (M : MakehamModel m p) (i : Fin m) : scoreBasis M i 0 = 1 := by
  unfold scoreBasis; rfl

@[simp]
theorem scoreBasis_succ (M : MakehamModel m p) (i : Fin m) (j : Fin p) :
    scoreBasis M i j.succ = gradH M i j := by
  unfold scoreBasis; rfl

/-- Normalized random score vector `S_n = ∑_i ((D_{i,n} - n e_bar_i h_i) / (√n h_i)) b_i`. -/
def normScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  ∑ i : Fin m,
    (((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
      (Real.sqrt (n : ℝ) * M.h i M.theta0)) • scoreBasis M i

theorem normScore_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) :
    normScore M n d = ∑ i : Fin m,
      (((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
        (Real.sqrt (n : ℝ) * M.h i M.theta0)) • scoreBasis M i := by
  unfold normScore; rfl

/-- Normalized Fisher information matrix `I = ∑_i (e_bar_i / h_i) b_i b_i^⊤`. -/
def fisherInfoMatrix (M : MakehamModel m p) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  ∑ i : Fin m,
    (M.eBar i / M.h i M.theta0) •
      Matrix.vecMulVec (scoreBasis M i).ofLp (scoreBasis M i).ofLp

theorem fisherInfoMatrix_def (M : MakehamModel m p) :
    fisherInfoMatrix M = ∑ i : Fin m,
      (M.eBar i / M.h i M.theta0) •
        Matrix.vecMulVec (scoreBasis M i).ofLp (scoreBasis M i).ofLp := by
  unfold fisherInfoMatrix; rfl

/-- Scalar `(κ, κ)` entry `i_{κκ}` of the normalized Fisher information matrix. -/
def infoKappaKappa (M : MakehamModel m p) : ℝ :=
  fisherInfoMatrix M 0 0

theorem infoKappaKappa_def (M : MakehamModel m p) :
    infoKappaKappa M = fisherInfoMatrix M 0 0 := by
  unfold infoKappaKappa; rfl

/-- Cross-information vector `i_{θκ} ∈ ℝ^p` of the normalized Fisher information matrix. -/
def infoThetaKappa (M : MakehamModel m p) : EuclideanSpace ℝ (Fin p) :=
  (WithLp.equiv 2 (Fin p → ℝ)).symm fun j : Fin p ↦ fisherInfoMatrix M j.succ 0

@[simp]
theorem infoThetaKappa_apply (M : MakehamModel m p) (j : Fin p) :
    infoThetaKappa M j = fisherInfoMatrix M j.succ 0 := by
  unfold infoThetaKappa; rfl

/-- Nuisance-parameter block `I_{θθ} ∈ ℝ^{p × p}` of the normalized Fisher information matrix. -/
def infoThetaTheta (M : MakehamModel m p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k : Fin p ↦ fisherInfoMatrix M j.succ k.succ

@[simp]
theorem infoThetaTheta_apply (M : MakehamModel m p) (j k : Fin p) :
    infoThetaTheta M j k = fisherInfoMatrix M j.succ k.succ := by
  unfold infoThetaTheta; rfl

/-- Normalized efficient information `j_eff = i_{κκ} - i_{θκ}^⊤ I_{θθ}^{-1} i_{θκ}`. -/
def efficientInfo (M : MakehamModel m p) : ℝ :=
  infoKappaKappa M -
    ⟪infoThetaKappa M, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)⟫

theorem efficientInfo_def (M : MakehamModel m p) :
    efficientInfo M =
      infoKappaKappa M -
        ⟪infoThetaKappa M,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)⟫ := by
  unfold efficientInfo; rfl

/-- Weighted least-squares projection objective `∑_i (e_bar_i / h_i) (1 - r_i^⊤ q)^2`. -/
def wlsProjectionObj (M : MakehamModel m p) (q : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin m, (M.eBar i / M.h i M.theta0) * (1 - ⟪gradH M i, q⟫) ^ 2

theorem wlsProjectionObj_def (M : MakehamModel m p) (q : EuclideanSpace ℝ (Fin p)) :
    wlsProjectionObj M q =
      ∑ i : Fin m, (M.eBar i / M.h i M.theta0) * (1 - ⟪gradH M i, q⟫) ^ 2 := by
  unfold wlsProjectionObj; rfl

/-- Standing regularity assumptions `(A1)`–`(A4)` for a Makeham model `M` and approximate
maximum likelihood estimators `(θ0_hat, kappa_hat, theta_hat)`. -/
structure AssumptionsA1toA4 (M : MakehamModel m p)
    (kappa_hat : ℕ → (Fin m → ℕ) → ℝ)
    (theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)) : Prop where
  /-- `(A1)`: Compactness of the nuisance parameter space `𝒯`. -/
  paramSet_compact : IsCompact M.paramSet
  /-- `(A1)`: The true null nuisance parameter `θ_0` lies in the interior of `𝒯`. -/
  theta0_mem_interior : M.theta0 ∈ interior M.paramSet
  /-- `(A2)`: Continuity of each `h_i(θ)` on `𝒯`. -/
  h_continuousOn : ∀ i : Fin m, ContinuousOn (M.h i) M.paramSet
  /-- `(A2)`: Global parameter identification on `[0, κ_bar] × 𝒯`. -/
  identifiable : ∀ κ₁ ∈ Set.Icc 0 M.kappaBar, ∀ θ₁ ∈ M.paramSet,
    ∀ κ₂ ∈ Set.Icc 0 M.kappaBar, ∀ θ₂ ∈ M.paramSet,
    (∀ i : Fin m, totalHazard M κ₁ θ₁ i = totalHazard M κ₂ θ₂ i) → κ₁ = κ₂ ∧ θ₁ = θ₂
  /-- `(A2)`: Uniform strictly positive lower bound `ε > 0` on `κ + h_i(θ)`. -/
  hazard_pos_lower : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m,
    ∀ κ ∈ Set.Icc 0 M.kappaBar, ∀ θ ∈ M.paramSet, ε ≤ totalHazard M κ θ i
  /-- `(A3)`: Three-times continuous differentiability of `h_i` near `θ_0`. -/
  h_contDiff : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U
  /-- `(A3)`: Positive definiteness of the normalized Fisher information matrix `I`. -/
  fisherInfo_posDef : (fisherInfoMatrix M).PosDef
  /-- `(A4)`: Measurability of the restricted estimator `θ0_hat n`. -/
  θ0_hat_measurable : ∀ n : ℕ, Measurable (θ0_hat n)
  /-- `(A4)`: Range membership `θ0_hat n d ∈ 𝒯`. -/
  θ0_hat_mem : ∀ (n : ℕ) (d : Fin m → ℕ), θ0_hat n d ∈ M.paramSet
  /-- `(A4)`: `o_P(1)` approximate maximization of `ℓ_n(0, ·)` over `𝒯` by `θ0_hat n`. -/
  θ0_hat_approxMax : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ θ ∈ M.paramSet, logLik M n 0 (θ0_hat n d) d + ε ≤ logLik M n 0 θ d})
      atTop (𝓝 0)
  /-- `(A4)`: Measurability of the unrestricted Makeham estimator `kappa_hat n`. -/
  kappa_hat_measurable : ∀ n : ℕ, Measurable (kappa_hat n)
  /-- `(A4)`: Measurability of the unrestricted nuisance estimator `theta_hat n`. -/
  theta_hat_measurable : ∀ n : ℕ, Measurable (theta_hat n)
  /-- `(A4)`: Range membership `kappa_hat n d ∈ [0, κ_bar]`. -/
  kappa_hat_mem : ∀ (n : ℕ) (d : Fin m → ℕ), kappa_hat n d ∈ Set.Icc 0 M.kappaBar
  /-- `(A4)`: Range membership `theta_hat n d ∈ 𝒯`. -/
  theta_hat_mem : ∀ (n : ℕ) (d : Fin m → ℕ), theta_hat n d ∈ M.paramSet
  /-- `(A4)`: `o_P(1)` approximate maximization of `ℓ_n` over `[0, κ_bar] × 𝒯` by
  `(kappa_hat n, theta_hat n)`. -/
  full_hat_approxMax : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ κ ∈ Set.Icc 0 M.kappaBar, ∃ θ ∈ M.paramSet,
        logLik M n (kappa_hat n d) (theta_hat n d) d + ε ≤ logLik M n κ θ d})
      atTop (𝓝 0)

/-- Equal mixture `(1 / 2) δ_0 + (1 / 2) χ²_1` of a point mass at zero and a one-degree-of-freedom
chi-squared distribution. -/
def halfChiSqOneMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • chiSquaredMeasure 1

theorem halfChiSqOneMeasure_def :
    halfChiSqOneMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • chiSquaredMeasure 1 := by
  unfold halfChiSqOneMeasure; rfl

/-- Asymptotic right-tailed `p`-value `p(t)` for the Makeham boundary likelihood-ratio statistic:
`1` at `t = 0` and `(1 / 2) P(V ≥ t)` for `t > 0` where `V ~ χ²_1`. -/
def makehamPValue (t : ℝ) : ℝ :=
  if 0 < t then (1 / 2) * (chiSquaredMeasure 1).real (Set.Ici t) else 1

theorem makehamPValue_of_pos {t : ℝ} (ht : 0 < t) :
    makehamPValue t = (1 / 2) * (chiSquaredMeasure 1).real (Set.Ici t) := by
  dsimp only [makehamPValue]; simp [ht]

@[simp]
theorem makehamPValue_zero : makehamPValue 0 = 1 := by
  dsimp only [makehamPValue]; simp

end CoreDefinitions

end Papers.arxiv_2610_03685

end

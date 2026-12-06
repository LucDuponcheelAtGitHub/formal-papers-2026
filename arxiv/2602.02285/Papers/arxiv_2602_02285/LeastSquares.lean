module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v1), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02285.CoveringNumbers
public import Papers.arxiv_2602_02285.GaussianAnalysis
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Nonparametric Least-Squares Regression via Localized Empirical Processes

Formalization of the nonparametric least-squares regression model, empirical risk minimization,
star-shaped localization, localized Gaussian complexity, the critical inequality, monotonicity of
rescaled Gaussian complexity, one-step metric-net discretization, bad-event probability control via
Gaussian Lipschitz concentration, Wainwright's master error bound, and localized Gaussian complexity
control via Dudley's entropy integral under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02285.RegressionModel`, `Papers.arxiv_2602_02285.RegressionModel.response`,
  `Papers.arxiv_2602_02285.isLeastSquaresEstimator`, `Papers.arxiv_2602_02285.shiftedClass`,
  `Papers.arxiv_2602_02285.IsStarShaped`: nonparametric regression model, empirical least-squares
  estimator property, shifted hypothesis class $\mathcal{F}^*$, and star-shapedness.
- `Papers.arxiv_2602_02285.empiricalNorm`, `Papers.arxiv_2602_02285.empiricalMetricImage`,
  `Papers.arxiv_2602_02285.localizedBall`, `Papers.arxiv_2602_02285.empiricalSphere`,
  `Papers.arxiv_2602_02285.empiricalProcess`, `Papers.arxiv_2602_02285.innerProductProcess`,
  `Papers.arxiv_2602_02285.LocalGaussianComplexity`,
  `Papers.arxiv_2602_02285.satisfiesCriticalInequality`: empirical $L^2(\mathbb{P}_n)$ norm,
  localized balls and spheres, empirical and inner-product Gaussian processes, localized Gaussian
  complexity $\mathcal{G}_n(\mathcal{F}(\delta))$, and the critical inequality.
- `Papers.arxiv_2602_02285.gaussian_complexity_monotone`,
  `Papers.arxiv_2602_02285.one_step_discretization`,
  `Papers.arxiv_2602_02285.bad_event_probability_bound`,
  `Papers.arxiv_2602_02285.master_error_bound`,
  `Papers.arxiv_2602_02285.local_gaussian_complexity_bound`: star-shaped rescaling monotonicity,
  one-step discretization, bad-event concentration bound, master prediction error bound, and Dudley
  capacity bound for localized Gaussian complexity.

## Source correspondence

Corresponds to `main/pathway.tex` (Section 4), `app/leancode.tex`, and `app/docs.tex`:
- Section 4 & `\label{app:lean-ls}`: `RegressionModel`, `isLeastSquaresEstimator`, `shiftedClass`,
  `IsStarShaped`, `empiricalNorm`, `empiricalMetricImage`, `localizedBall`, `empiricalSphere`,
  `empiricalProcess`, `innerProductProcess`, `LocalGaussianComplexity`,
  `satisfiesCriticalInequality`, `master_error_bound`, `local_gaussian_complexity_bound`.
- `\label{tab:list}`: `one_step_discretization`, `local_gaussian_complexity_bound`,
  `master_error_bound`, `gaussian_complexity_monotone`, `bad_event_probability_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_02285

/-! ### 1. Nonparametric Regression Setup and Star-Shaped Localization -/

/-- Nonparametric Gaussian regression model $y_i = f^*(x_i) + \sigma w_i$ ($i = 1, \dots, n$) with
fixed design points $x : \mathrm{Fin}\ n \to X$, ground-truth function $f^* : X \to \mathbb{R}$,
noise level $\sigma > 0$, and default standard Gaussian noise distribution `stdGaussianPi n`. -/
structure RegressionModel (n : ℕ) (X : Type*) where
  /-- Fixed design points $x_1, \dots, x_n \in X$. -/
  x : Fin n → X
  /-- Ground-truth regression function $f^* : X \to \mathbb{R}$. -/
  f_star : X → ℝ
  /-- Noise standard deviation $\sigma$. -/
  σ : ℝ
  /-- Strict positivity of the noise standard deviation $\sigma > 0$. -/
  hσ_pos : 0 < σ
  /-- Noise measure on $\mathbb{R}^n$, defaulting to `stdGaussianPi n`. -/
  noiseDistribution : Measure (Fin n → ℝ) := stdGaussianPi n

/-- Observed response vector $y_i = f^*(x_i) + \sigma w_i$ under noise realization
$w : \mathrm{Fin}\ n \to \mathbb{R}$. -/
@[expose] noncomputable def RegressionModel.response {n : ℕ} {X : Type*}
    (M : RegressionModel n X) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ M.f_star (M.x i) + M.σ * w i

/-- Definitional expansion of `RegressionModel.response`. -/
@[simp, grind =] theorem RegressionModel.response_def {n : ℕ} {X : Type*}
    (M : RegressionModel n X) (w : Fin n → ℝ) :
    M.response w = fun i ↦ M.f_star (M.x i) + M.σ * w i := rfl

/-- Coordinate evaluation of `RegressionModel.response`. -/
@[simp, grind =] theorem RegressionModel.response_apply {n : ℕ} {X : Type*}
    (M : RegressionModel n X) (w : Fin n → ℝ) (i : Fin n) :
    M.response w i = M.f_star (M.x i) + M.σ * w i := rfl

/-- Empirical least-squares estimator predicate: $\hat{f} \in F$ minimizes the empirical sum of
squared residuals $\sum_{i=1}^n (y_i - f(x_i))^2$ over all $f \in F$. -/
@[expose] def isLeastSquaresEstimator {n : ℕ} {X : Type*}
    (y : Fin n → ℝ) (F : Set (X → ℝ)) (x : Fin n → X) (f_hat : X → ℝ) : Prop :=
  f_hat ∈ F ∧ ∀ f ∈ F, ∑ i : Fin n, (y i - f_hat (x i)) ^ 2 ≤ ∑ i : Fin n, (y i - f (x i)) ^ 2

/-- Definitional expansion of `isLeastSquaresEstimator`. -/
@[simp, grind =] theorem isLeastSquaresEstimator_def {n : ℕ} {X : Type*}
    (y : Fin n → ℝ) (F : Set (X → ℝ)) (x : Fin n → X) (f_hat : X → ℝ) :
    isLeastSquaresEstimator y F x f_hat ↔
      f_hat ∈ F ∧
        ∀ f ∈ F, ∑ i : Fin n, (y i - f_hat (x i)) ^ 2 ≤ ∑ i : Fin n, (y i - f (x i)) ^ 2 :=
  Iff.rfl

/-- Shifted function class $\mathcal{F}^* := \{f - f^* : f \in F\}$ centered at $f^*$. -/
@[expose] def shiftedClass {X : Type*} (F : Set (X → ℝ)) (f_star : X → ℝ) : Set (X → ℝ) :=
  {h | ∃ f ∈ F, h = fun x ↦ f x - f_star x}

/-- Definitional expansion of `shiftedClass`. -/
@[grind =] theorem shiftedClass_def {X : Type*} (F : Set (X → ℝ)) (f_star : X → ℝ) :
    shiftedClass F f_star = {h | ∃ f ∈ F, h = fun x ↦ f x - f_star x} := rfl

/-- Membership characterization for `shiftedClass`. -/
@[simp, grind =] theorem mem_shiftedClass_iff {X : Type*} {F : Set (X → ℝ)} {f_star h : X → ℝ} :
    h ∈ shiftedClass F f_star ↔ ∃ f ∈ F, h = fun x ↦ f x - f_star x := Iff.rfl

/-- A function class $H \subseteq (X \to \mathbb{R})$ is star-shaped (around $0$) if $0 \in H$ and
$\alpha h \in H$ for all $h \in H$ and $\alpha \in [0, 1]$. -/
@[expose] def IsStarShaped {X : Type*} (H : Set (X → ℝ)) : Prop :=
  (0 : X → ℝ) ∈ H ∧ ∀ h ∈ H, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → (fun x ↦ α * h x) ∈ H

/-- Definitional expansion of `IsStarShaped`. -/
@[simp, grind =] theorem isStarShaped_def {X : Type*} (H : Set (X → ℝ)) :
    IsStarShaped H ↔
      (0 : X → ℝ) ∈ H ∧ ∀ h ∈ H, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → (fun x ↦ α * h x) ∈ H := Iff.rfl

/-- Empirical $L^2(\mathbb{P}_n)$ norm $\|v\|_n := \sqrt{\frac{1}{n} \sum_{i=1}^n v_i^2}$ on
`Fin n → ℝ`. -/
@[expose] noncomputable def empiricalNorm (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2)

/-- Definitional expansion of `empiricalNorm`. -/
@[grind =] theorem empiricalNorm_def (n : ℕ) (v : Fin n → ℝ) :
    empiricalNorm n v = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2) := rfl

/-- Nonnegativity of `empiricalNorm`. -/
theorem empiricalNorm_nonneg (n : ℕ) (v : Fin n → ℝ) : 0 ≤ empiricalNorm n v :=
  Real.sqrt_nonneg _

/-- Squaring `empiricalNorm n v` recovers $\frac{1}{n} \sum_{i=1}^n v_i^2$. -/
theorem empiricalNorm_sq (n : ℕ) (v : Fin n → ℝ) :
    (empiricalNorm n v) ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)))

/-- At the zero vector, `empiricalNorm` vanishes. -/
@[simp] theorem empiricalNorm_zero (n : ℕ) : empiricalNorm n (0 : Fin n → ℝ) = 0 := by
  simp [empiricalNorm]

/-- Positive homogeneity of `empiricalNorm` under scalar multiplication for $\alpha \ge 0$. -/
theorem empiricalNorm_const_mul_of_nonneg (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (v : Fin n → ℝ) :
    empiricalNorm n (fun i ↦ α * v i) = α * empiricalNorm n v := by
  rw [empiricalNorm_def, empiricalNorm_def,
    show (n : ℝ)⁻¹ * ∑ i : Fin n, (α * v i) ^ 2 =
      α ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2) by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring,
    Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- Embedding of a function $g : X \to \mathbb{R}$ into `EmpiricalSpace n` by evaluation at the
design points scaled by $1 / \sqrt{n}$: $(g(x_1)/\sqrt{n}, \dots, g(x_n)/\sqrt{n})$. -/
@[expose] noncomputable def empiricalMetricImage (n : ℕ) {X : Type*} (x : Fin n → X)
    (g : X → ℝ) : EmpiricalSpace n :=
  fun i ↦ (1 / Real.sqrt n) * g (x i)

/-- Definitional expansion of `empiricalMetricImage`. -/
@[grind =] theorem empiricalMetricImage_def (n : ℕ) {X : Type*} (x : Fin n → X)
    (g : X → ℝ) :
    empiricalMetricImage n x g = fun i ↦ (1 / Real.sqrt n) * g (x i) := rfl

/-- Coordinate evaluation of `empiricalMetricImage`. -/
@[simp, grind =] theorem empiricalMetricImage_apply (n : ℕ) {X : Type*} (x : Fin n → X)
    (g : X → ℝ) (i : Fin n) :
    empiricalMetricImage n x g i = (1 / Real.sqrt n) * g (x i) := rfl

/-- `empiricalMetricImage` maps the zero function to `0 : EmpiricalSpace n`. -/
@[simp] theorem empiricalMetricImage_zero (n : ℕ) {X : Type*} (x : Fin n → X) :
    empiricalMetricImage n x (0 : X → ℝ) = 0 := by
  ext i
  simp [empiricalMetricImage]

/-- Distance from `empiricalMetricImage n x g` to `0` in `EmpiricalSpace n` equals
`empiricalNorm n (fun i ↦ g (x i))` when $n > 0$. -/
theorem dist_empiricalMetricImage_zero {n : ℕ} (hn : 0 < n) {X : Type*} (x : Fin n → X)
    (g : X → ℝ) :
    dist (empiricalMetricImage n x g) 0 = empiricalNorm n (fun i ↦ g (x i)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : dist (empiricalMetricImage n x g) 0 ^ 2 =
      empiricalNorm n (fun i ↦ g (x i)) ^ 2 := by
    rw [EmpiricalSpace.dist_sq, empiricalNorm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [empiricalMetricImage_apply, EmpiricalSpace.zero_apply, sub_zero,
      mul_pow, one_div]
    rw [inv_pow, Real.sq_sqrt hn_pos.le]
  nlinarith [dist_nonneg (x := empiricalMetricImage n x g) (y := 0),
    empiricalNorm_nonneg n (fun i ↦ g (x i))]

/-- Localized hypothesis ball
$\mathcal{H}(\delta) := \{g \in H : \|g\|_n \le \delta\}$. -/
@[expose] def localizedBall {n : ℕ} {X : Type*} (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) :
    Set (X → ℝ) :=
  {g | g ∈ H ∧ empiricalNorm n (fun i ↦ g (x i)) ≤ δ}

/-- Definitional expansion of `localizedBall`. -/
@[grind =] theorem localizedBall_def {n : ℕ} {X : Type*} (H : Set (X → ℝ)) (δ : ℝ)
    (x : Fin n → X) :
    localizedBall H δ x = {g | g ∈ H ∧ empiricalNorm n (fun i ↦ g (x i)) ≤ δ} := rfl

/-- Membership characterization for `localizedBall`. -/
@[simp, grind =] theorem mem_localizedBall_iff {n : ℕ} {X : Type*} {H : Set (X → ℝ)} {δ : ℝ}
    {x : Fin n → X} {g : X → ℝ} :
    g ∈ localizedBall H δ x ↔ g ∈ H ∧ empiricalNorm n (fun i ↦ g (x i)) ≤ δ := Iff.rfl

/-- Monotonicity of `localizedBall` in the radius $\delta$. -/
theorem localizedBall_mono {n : ℕ} {X : Type*} (H : Set (X → ℝ)) {δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂)
    (x : Fin n → X) : localizedBall H δ₁ x ⊆ localizedBall H δ₂ x :=
  fun _ hg ↦ ⟨hg.1, hg.2.trans hle⟩

/-- For a star-shaped class $H$ and $\delta \ge 0$, the zero function lies in
`localizedBall H δ x`. -/
theorem zero_mem_localizedBall {n : ℕ} {X : Type*} {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → X) : (0 : X → ℝ) ∈ localizedBall H δ x :=
  ⟨hH.1, by simpa [empiricalNorm_def] using hδ⟩

/-- Empirical hypothesis sphere $\{g \in H : \|g\|_n = \delta\}$ at radius $\delta$. -/
@[expose] def empiricalSphere (n : ℕ) {X : Type*} (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) :
    Set (X → ℝ) :=
  {g | g ∈ H ∧ empiricalNorm n (fun i ↦ g (x i)) = δ}

/-- Definitional expansion of `empiricalSphere`. -/
@[grind =] theorem empiricalSphere_def (n : ℕ) {X : Type*} (H : Set (X → ℝ)) (δ : ℝ)
    (x : Fin n → X) :
    empiricalSphere n H δ x = {g | g ∈ H ∧ empiricalNorm n (fun i ↦ g (x i)) = δ} := rfl

/-- Membership characterization for `empiricalSphere`. -/
@[simp, grind =] theorem mem_empiricalSphere_iff {n : ℕ} {X : Type*} {H : Set (X → ℝ)} {δ : ℝ}
    {x : Fin n → X} {g : X → ℝ} :
    g ∈ empiricalSphere n H δ x ↔ g ∈ H ∧ empiricalNorm n (fun i ↦ g (x i)) = δ := Iff.rfl

/-- Every element of `empiricalSphere n H δ x` belongs to `localizedBall H δ x`. -/
theorem empiricalSphere_subset_localizedBall (n : ℕ) {X : Type*} (H : Set (X → ℝ)) (δ : ℝ)
    (x : Fin n → X) : empiricalSphere n H δ x ⊆ localizedBall H δ x :=
  fun _ hg ↦ ⟨hg.1, hg.2.le⟩

/-- Normalized empirical Gaussian process
$w \mapsto \frac{1}{n} \sum_{i=1}^n w_i g(x_i)$. -/
@[expose] noncomputable def empiricalProcess (n : ℕ) {X : Type*} (x : Fin n → X)
    (g : X → ℝ) (w : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)

/-- Definitional expansion of `empiricalProcess`. -/
@[simp, grind =] theorem empiricalProcess_def (n : ℕ) {X : Type*} (x : Fin n → X)
    (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g w = (n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i) := rfl

/-- Canonical Gaussian inner-product process $w \mapsto \sum_{i=1}^n w_i v_i$ indexed by
$v \in \mathrm{EmpiricalSpace}\ n$. -/
@[expose] noncomputable def innerProductProcess (n : ℕ) (v : EmpiricalSpace n)
    (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * v i

/-- Definitional expansion of `innerProductProcess`. -/
@[grind =] theorem innerProductProcess_def (n : ℕ) (v : EmpiricalSpace n)
    (w : Fin n → ℝ) :
    innerProductProcess n v w = ∑ i : Fin n, w i * v i := rfl

/-- At $v = 0$, `innerProductProcess n 0 w = 0`. -/
@[simp] theorem innerProductProcess_zero (n : ℕ) (w : Fin n → ℝ) :
    innerProductProcess n 0 w = 0 := by
  simp [innerProductProcess]

/-- Relation between `empiricalProcess` and `innerProductProcess` on `empiricalMetricImage`:
for $n > 0$, $\mathrm{empiricalProcess}\ n\ x\ g\ w =
\frac{1}{\sqrt{n}} \mathrm{innerProductProcess}\ n\ (\mathrm{empiricalMetricImage}\ n\ x\ g)\ w$. -/
theorem empiricalProcess_eq_div_sqrt_mul_innerProductProcess {n : ℕ} (hn : 0 < n) {X : Type*}
    (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g w =
      (1 / Real.sqrt n) * innerProductProcess n (empiricalMetricImage n x g) w := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (1 / Real.sqrt n) * (1 / Real.sqrt n) = (n : ℝ)⁻¹ := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hn_pos.le, one_div]
  simp only [empiricalProcess_def, innerProductProcess_def, empiricalMetricImage_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (n : ℝ)⁻¹ * (w i * g (x i))
    _ = ((1 / Real.sqrt n) * (1 / Real.sqrt n)) * (w i * g (x i)) := by rw [hsq]
    _ = 1 / Real.sqrt n * (w i * (1 / Real.sqrt n * g (x i))) := by ring

/-- Localized Gaussian complexity
$\mathcal{G}_n(H(\delta)) := \mathbb{E}_w[\sup_{h \in H(\delta)}
|\frac{1}{n} \sum_{i=1}^n w_i h(x_i)|]$. -/
@[expose] noncomputable def LocalGaussianComplexity (n : ℕ) {X : Type*}
    (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) : ℝ :=
  ∫ w, (⨆ h ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|) ∂(stdGaussianPi n)

/-- Definitional expansion of `LocalGaussianComplexity`. -/
@[simp, grind =] theorem LocalGaussianComplexity_def (n : ℕ) {X : Type*}
    (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) :
    LocalGaussianComplexity n H δ x =
      ∫ w, (⨆ h ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|)
        ∂(stdGaussianPi n) := rfl

/-- Critical inequality $\mathcal{G}_n(H(\delta)) / \delta \le \delta / (2 \sigma)$ governing the
localization radius $\delta$. -/
@[expose] def satisfiesCriticalInequality (n : ℕ) {X : Type*}
    (σ δ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : Prop :=
  LocalGaussianComplexity n H δ x / δ ≤ δ / (2 * σ)

/-- Definitional expansion of `satisfiesCriticalInequality`. -/
@[simp, grind =] theorem satisfiesCriticalInequality_def (n : ℕ) {X : Type*}
    (σ δ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) :
    satisfiesCriticalInequality n σ δ H x ↔
      LocalGaussianComplexity n H δ x / δ ≤ δ / (2 * σ) := Iff.rfl

/-! ### 2. Boundedness, Star-Shaped Monotonicity, and One-Step Discretization -/

private lemma iSup_prop_true {p : Prop} (hp : p) (a : ℝ) :
    (⨆ (_ : p), a) = a := by
  change sSup (Set.range (fun _ : p ↦ a)) = a
  have hr : Set.range (fun _ : p ↦ a) = {a} := by ext z; simp [hp]
  rw [hr, csSup_singleton]

private lemma iSup_prop_false {p : Prop} (hp : ¬ p) (a : ℝ) :
    (⨆ (_ : p), a) = 0 := by
  change sSup (Set.range (fun _ : p ↦ a)) = 0
  have hr : Set.range (fun _ : p ↦ a) = ∅ := by ext z; simp [hp]
  rw [hr, Real.sSup_empty]

private lemma biSup_eq_sSup_setOf {α : Type*} {S : Set α} {h₀ : α} (hh₀ : h₀ ∈ S)
    {f : α → ℝ} (hf₀ : f h₀ = 0) :
    (⨆ h ∈ S, f h) = sSup {y : ℝ | ∃ h ∈ S, y = f h} := by
  change sSup (Set.range (fun h : α ↦ ⨆ (_ : h ∈ S), f h)) = sSup {y : ℝ | ∃ h ∈ S, y = f h}
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, rfl⟩
    by_cases hh : h ∈ S
    · exact ⟨h, hh, iSup_prop_true hh (f h)⟩
    · exact ⟨h₀, hh₀, (iSup_prop_false hh (f h)).trans hf₀.symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, iSup_prop_true hh (f h)⟩

private lemma le_biSup_of_mem {α : Type*} {S : Set α} {h₀ : α} (hh₀ : h₀ ∈ S)
    {f : α → ℝ} (hf₀ : f h₀ = 0) (hbdd : BddAbove {y : ℝ | ∃ h ∈ S, y = f h})
    {h : α} (hh : h ∈ S) :
    f h ≤ ⨆ g ∈ S, f g := by
  rw [biSup_eq_sSup_setOf hh₀ hf₀]
  exact le_csSup hbdd ⟨h, hh, rfl⟩

private lemma biSup_le_of_forall {α : Type*} {S : Set α} {h₀ : α} (hh₀ : h₀ ∈ S)
    {f : α → ℝ} (hf₀ : f h₀ = 0) {B : ℝ} (hB : ∀ h ∈ S, f h ≤ B) :
    (⨆ h ∈ S, f h) ≤ B := by
  rw [biSup_eq_sSup_setOf hh₀ hf₀]
  refine csSup_le ⟨0, h₀, hh₀, hf₀.symm⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  exact hB h hh

private lemma empiricalProcess_sub_le {n : ℕ} (hn : 0 < n) {X : Type*} (x : Fin n → X)
    (h : X → ℝ) (w₁ w₂ : E n) :
    |empiricalProcess n x h w₁.ofLp - empiricalProcess n x h w₂.ofLp| ≤
      (empiricalNorm n (fun i ↦ h (x i)) / Real.sqrt n) * dist w₁ w₂ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let vh : E n := WithLp.toLp 2 (fun i : Fin n ↦ h (x i))
  have hdiff : empiricalProcess n x h w₁.ofLp - empiricalProcess n x h w₂.ofLp =
      (n : ℝ)⁻¹ * @inner ℝ (E n) _ (w₁ - w₂) vh := by
    simp only [empiricalProcess_def, vh, PiLp.inner_apply, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hvh_norm : ‖vh‖ = Real.sqrt n * empiricalNorm n (fun i ↦ h (x i)) := by
    rw [EuclideanSpace.norm_eq, empiricalNorm_def, ← Real.sqrt_mul hn_pos.le,
      mul_inv_cancel_left₀ hn_pos.ne']
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (h (x i)) ▸ sq_abs (h (x i))
  calc |empiricalProcess n x h w₁.ofLp - empiricalProcess n x h w₂.ofLp|
    _ = (n : ℝ)⁻¹ * |@inner ℝ (E n) _ (w₁ - w₂) vh| := by
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    _ ≤ (n : ℝ)⁻¹ * (‖w₁ - w₂‖ * ‖vh‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (w₁ - w₂) vh) (inv_nonneg.mpr hn_pos.le)
    _ = (empiricalNorm n (fun i ↦ h (x i)) / Real.sqrt n) * dist w₁ w₂ := by
      have hn_inv : (n : ℝ)⁻¹ = (Real.sqrt n ^ 2)⁻¹ := by rw [Real.sq_sqrt hn_pos.le]
      rw [hvh_norm, ← dist_eq_norm, hn_inv]
      have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsqrt_ne]

private lemma abs_empiricalProcess_sub_le {n : ℕ} (hn : 0 < n) {X : Type*} (x : Fin n → X)
    (h : X → ℝ) (w₁ w₂ : E n) :
    |(|(n : ℝ)⁻¹ * ∑ i : Fin n, w₁.ofLp i * h (x i)| -
      |(n : ℝ)⁻¹ * ∑ i : Fin n, w₂.ofLp i * h (x i)|)| ≤
      (empiricalNorm n (fun i ↦ h (x i)) / Real.sqrt n) * dist w₁ w₂ :=
  (abs_abs_sub_abs_le_abs_sub _ _).trans (empiricalProcess_sub_le hn x h w₁ w₂)

private lemma abs_empiricalProcess_le {n : ℕ} (hn : 0 < n) {X : Type*} (x : Fin n → X)
    (h : X → ℝ) (w : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)| ≤
      (empiricalNorm n (fun i ↦ h (x i)) / Real.sqrt n) * ‖WithLp.toLp 2 w‖ := by
  have hdiff := abs_empiricalProcess_sub_le hn x h (WithLp.toLp 2 w) 0
  have h0 : (0 : E n).ofLp = 0 := rfl
  simpa only [WithLp.ofLp_toLp, h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, abs_zero, sub_zero, abs_abs, dist_zero_right] using hdiff

private lemma bddAbove_abs_empiricalProcess {n : ℕ} (hn : 0 < n) {X : Type*}
    (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) (w : Fin n → ℝ) :
    BddAbove {y | ∃ h ∈ localizedBall H δ x,
      y = |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|} := by
  refine ⟨(δ / Real.sqrt n) * ‖WithLp.toLp 2 w‖, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact (abs_empiricalProcess_le hn x h w).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh.2 (Real.sqrt_nonneg n)) (norm_nonneg _))

private lemma bddAbove_empiricalProcess {n : ℕ} (hn : 0 < n) {X : Type*}
    (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) (w : Fin n → ℝ) :
    BddAbove {y | ∃ h ∈ localizedBall H δ x, y = empiricalProcess n x h w} := by
  refine ⟨(δ / Real.sqrt n) * ‖WithLp.toLp 2 w‖, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact (le_abs_self _).trans ((abs_empiricalProcess_le hn x h w).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh.2 (Real.sqrt_nonneg n)) (norm_nonneg _)))

private lemma bddAbove_neg_empiricalProcess {n : ℕ} (hn : 0 < n) {X : Type*}
    (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) (w : Fin n → ℝ) :
    BddAbove {y | ∃ h ∈ localizedBall H δ x, y = -empiricalProcess n x h w} := by
  refine ⟨(δ / Real.sqrt n) * ‖WithLp.toLp 2 w‖, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact (neg_le_abs _).trans ((abs_empiricalProcess_le hn x h w).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh.2 (Real.sqrt_nonneg n)) (norm_nonneg _)))

private lemma lipschitzWith_biSup {n : ℕ} {α : Type*} {S : Set α} {h₀ : α} (hh₀ : h₀ ∈ S)
    {L : ℝ} (hL : 0 ≤ L) {F : α → (Fin n → ℝ) → ℝ} (hF₀ : ∀ w, F h₀ w = 0)
    (hF_lip : ∀ h ∈ S, ∀ w₁ w₂ : E n, |F h w₁.ofLp - F h w₂.ofLp| ≤ L * dist w₁ w₂)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ S, y = F h w}) :
    LipschitzWith (Real.toNNReal L) (fun w : E n ↦ ⨆ h ∈ S, F h w.ofLp) := by
  let Z : E n → ℝ := fun w ↦ ⨆ h ∈ S, F h w.ofLp
  have hstep : ∀ w₁ w₂ : E n, Z w₁ ≤ Z w₂ + L * dist w₁ w₂ := fun w₁ w₂ ↦ by
    refine biSup_le_of_forall hh₀ (hF₀ w₁.ofLp) fun h hh ↦ ?_
    have h1 : F h w₁.ofLp - F h w₂.ofLp ≤ L * dist w₁ w₂ :=
      (le_abs_self _).trans (hF_lip h hh w₁ w₂)
    have h2 : F h w₂.ofLp ≤ Z w₂ :=
      le_biSup_of_mem hh₀ (hF₀ w₂.ofLp) (hbdd w₂.ofLp) hh
    linarith
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal L hL, Real.dist_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have h := hstep w₂ w₁
    rw [dist_comm] at h
    linarith
  · linarith [hstep w₁ w₂]

private lemma integrable_of_lipschitzWith {n : ℕ} {K : ℝ≥0} {f : (Fin n → ℝ) → ℝ}
    (hf : LipschitzWith K (fun w : E n ↦ f w.ofLp)) :
    Integrable f (stdGaussianPi n) := by
  have hsub :=
    ProbabilityTheory.hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith
      (ι := Fin n) (K := K) (f := f) hf
  rw [← stdGaussianPi_def] at hsub
  have hadd := hsub.integrable.add (integrable_const (∫ y, f y ∂stdGaussianPi n))
  have heq : f = (fun x ↦ f x - ∫ y, f y ∂stdGaussianPi n) +
      fun _ ↦ ∫ y, f y ∂stdGaussianPi n := by
    funext w
    exact (sub_add_cancel (f w) _).symm
  rwa [heq]

private lemma lipschitzWith_localizedSup {n : ℕ} (hn : 0 < n) {X : Type*}
    {H : Set (X → ℝ)} (hH_star : IsStarShaped H) {u : ℝ} (hu : 0 ≤ u) (x : Fin n → X) :
    LipschitzWith (Real.toNNReal (u / Real.sqrt n))
      (fun w : E n ↦ ⨆ h ∈ localizedBall H u x,
        |(n : ℝ)⁻¹ * ∑ i : Fin n, w.ofLp i * h (x i)|) :=
  lipschitzWith_biSup (F := fun h w ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|)
    (zero_mem_localizedBall hH_star hu x)
    (div_nonneg hu (Real.sqrt_nonneg n)) (fun _ ↦ by simp)
    (fun h hh w₁ w₂ ↦ (abs_empiricalProcess_sub_le hn x h w₁ w₂).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hh.2 (Real.sqrt_nonneg n)) dist_nonneg))
    (bddAbove_abs_empiricalProcess hn H u x)

private lemma integrable_biSup_abs_empiricalProcess {n : ℕ} (hn : 0 < n) {X : Type*}
    {H : Set (X → ℝ)} (hH_star : IsStarShaped H) {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → X) :
    Integrable
      (fun w ↦ ⨆ h ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|)
      (stdGaussianPi n) :=
  integrable_of_lipschitzWith (lipschitzWith_localizedSup hn hH_star hδ x)

private lemma integrable_biSup_empiricalProcess {n : ℕ} (hn : 0 < n) {X : Type*}
    {H : Set (X → ℝ)} (hH_star : IsStarShaped H) {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → X) :
    Integrable (fun w ↦ ⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w)
      (stdGaussianPi n) :=
  integrable_of_lipschitzWith <|
    lipschitzWith_biSup (F := fun g w ↦ empiricalProcess n x g w)
      (zero_mem_localizedBall hH_star hδ x)
      (div_nonneg hδ (Real.sqrt_nonneg n)) (fun _ ↦ by simp [empiricalProcess])
      (fun h hh w₁ w₂ ↦ (empiricalProcess_sub_le hn x h w₁ w₂).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hh.2 (Real.sqrt_nonneg n)) dist_nonneg))
      (bddAbove_empiricalProcess hn H δ x)

private lemma integrable_biSup_neg_empiricalProcess {n : ℕ} (hn : 0 < n) {X : Type*}
    {H : Set (X → ℝ)} (hH_star : IsStarShaped H) {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → X) :
    Integrable (fun w ↦ ⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w)
      (stdGaussianPi n) :=
  integrable_of_lipschitzWith <|
    lipschitzWith_biSup (F := fun g w ↦ -empiricalProcess n x g w)
      (zero_mem_localizedBall hH_star hδ x)
      (div_nonneg hδ (Real.sqrt_nonneg n)) (fun _ ↦ by simp [empiricalProcess])
      (fun h hh w₁ w₂ ↦ by
        rw [neg_sub_neg, abs_sub_comm]
        exact (empiricalProcess_sub_le hn x h w₁ w₂).trans
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hh.2 (Real.sqrt_nonneg n)) dist_nonneg))
      (bddAbove_neg_empiricalProcess hn H δ x)

/-- Monotonicity of rescaled localized Gaussian complexity (`\label{tab:list}`
`gaussian_complexity_monotone`, Wainwright Lemma 13.6): for a star-shaped class $H$ and radii
$0 < \delta_1 \le \delta_2$,
$\mathcal{G}_n(H(\delta_2)) / \delta_2 \le \mathcal{G}_n(H(\delta_1)) / \delta_1$. -/
theorem gaussian_complexity_monotone {X : Type*} (n : ℕ)
    (H : Set (X → ℝ)) (hH_star : IsStarShaped H)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂)
    (x : Fin n → X) :
    LocalGaussianComplexity n H δ₂ x / δ₂ ≤ LocalGaussianComplexity n H δ₁ x / δ₁ := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hle
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LocalGaussianComplexity_def]
  have hint₁ := integrable_biSup_abs_empiricalProcess hn hH_star hδ₁.le x
  have hint₂ := integrable_biSup_abs_empiricalProcess hn hH_star hδ₂.le x
  have hbdd := bddAbove_abs_empiricalProcess hn H δ₁ x
  let α : ℝ := δ₁ / δ₂
  have hα_pos : 0 < α := div_pos hδ₁ hδ₂
  have hα_le_one : α ≤ 1 := (div_le_one hδ₂).mpr hle
  have h0_mem₁ : (0 : X → ℝ) ∈ localizedBall H δ₁ x := zero_mem_localizedBall hH_star hδ₁.le x
  have h0_mem₂ : (0 : X → ℝ) ∈ localizedBall H δ₂ x := zero_mem_localizedBall hH_star hδ₂.le x
  have hpt : ∀ w : Fin n → ℝ,
      (⨆ h ∈ localizedBall H δ₂ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|) ≤
        (δ₂ / δ₁) * (⨆ g ∈ localizedBall H δ₁ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)|) :=
    fun w ↦ by
      refine biSup_le_of_forall h0_mem₂ (by simp) fun h hh ↦ ?_
      let g : X → ℝ := fun z ↦ α * h z
      have hg_H : g ∈ H := hH_star.2 h hh.1 α hα_pos.le hα_le_one
      have hg_norm : empiricalNorm n (fun i ↦ g (x i)) ≤ δ₁ := by
        dsimp only [g]
        rw [empiricalNorm_const_mul_of_nonneg n hα_pos.le]
        calc α * empiricalNorm n (fun i ↦ h (x i))
          _ ≤ (δ₁ / δ₂) * δ₂ := mul_le_mul_of_nonneg_left hh.2 hα_pos.le
          _ = δ₁ := div_mul_cancel₀ δ₁ hδ₂.ne'
      have hg_mem : g ∈ localizedBall H δ₁ x := ⟨hg_H, hg_norm⟩
      have hg_le := le_biSup_of_mem h0_mem₁ (by simp) (hbdd w) hg_mem
      have hscale : |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)| =
          α * |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)| := by
        dsimp only [g]
        have hsum : (n : ℝ)⁻¹ * (∑ i : Fin n, w i * (α * h (x i))) =
            α * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)) := by
          simp_rw [show ∀ i, w i * (α * h (x i)) = α * (w i * h (x i)) from fun _ ↦ by ring,
            ← Finset.mul_sum]
          ring
        rw [hsum, abs_mul, abs_of_pos hα_pos]
      rw [hscale] at hg_le
      have hmul := mul_le_mul_of_nonneg_left hg_le (div_pos hδ₂ hδ₁).le
      have hcancel : (δ₂ / δ₁) * α = 1 := by
        dsimp only [α]
        field_simp [hδ₁.ne', hδ₂.ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hint_le : LocalGaussianComplexity n H δ₂ x ≤
      (δ₂ / δ₁) * LocalGaussianComplexity n H δ₁ x := by
    rw [LocalGaussianComplexity_def, LocalGaussianComplexity_def]
    exact (integral_mono hint₂ (hint₁.const_mul (δ₂ / δ₁)) hpt).trans_eq
      (integral_const_mul (δ₂ / δ₁) _)
  rw [div_le_iff₀ hδ₂]
  calc LocalGaussianComplexity n H δ₂ x
    _ ≤ (δ₂ / δ₁) * LocalGaussianComplexity n H δ₁ x := hint_le
    _ = LocalGaussianComplexity n H δ₁ x / δ₁ * δ₂ := by ring

/-- One-step metric-net discretization for the Gaussian inner-product process
(`\label{tab:list}` `one_step_discretization`, Wainwright Proposition 5.17): if $T$ is a nonempty
finite $\varepsilon$-net of $s \subseteq \mathrm{EmpiricalSpace}\ n$, then for all $v \in s$ and
$w \in \mathbb{R}^n$,
$\langle w, v \rangle \le \max_{u \in T} \langle w, u \rangle + \varepsilon \|w\|_2$. -/
theorem one_step_discretization {n : ℕ} {s : Set (EmpiricalSpace n)}
    {T : Finset (EmpiricalSpace n)} {ε : ℝ} (ht : IsENet T ε s) (hT : T.Nonempty)
    (w : Fin n → ℝ) :
    ∀ v ∈ s, innerProductProcess n v w ≤
      T.sup' hT (fun u ↦ innerProductProcess n u w) + ε * ‖WithLp.toLp 2 w‖ := by
  intro v hv
  obtain ⟨u, hu, hdist⟩ := isENet_iff.mp ht v hv
  have hdiff : innerProductProcess n v w - innerProductProcess n u w =
      @inner ℝ (E n) _ (WithLp.toLp 2 w)
        (empiricalToEuclidean n v - empiricalToEuclidean n u) := by
    simp only [innerProductProcess_def, ← Finset.sum_sub_distrib, PiLp.inner_apply,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial, empiricalToEuclidean_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcs : innerProductProcess n v w - innerProductProcess n u w ≤
      ε * ‖WithLp.toLp 2 w‖ := by
    rw [hdiff]
    calc @inner ℝ (E n) _ (WithLp.toLp 2 w)
          (empiricalToEuclidean n v - empiricalToEuclidean n u)
      _ ≤ ‖WithLp.toLp 2 w‖ *
            ‖empiricalToEuclidean n v - empiricalToEuclidean n u‖ :=
        real_inner_le_norm _ _
      _ = dist v u * ‖WithLp.toLp 2 w‖ := by
        rw [← dist_eq_norm, mul_comm]
        rfl
      _ ≤ ε * ‖WithLp.toLp 2 w‖ :=
        mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
  have hsup : innerProductProcess n u w ≤ T.sup' hT (fun u' ↦ innerProductProcess n u' w) :=
    Finset.le_sup' (fun u' ↦ innerProductProcess n u' w) hu
  linarith

/-! ### 3. Bad-Event Concentration Bound and Master Error Bound -/

/-- Bad-event probability bound (`\label{tab:list}` `bad_event_probability_bound`, Wainwright
Lemma 13.12): for a star-shaped class $H$ satisfying the critical inequality at radius
$\delta_* > 0$ and any $t \ge \delta_*$, setting $u := \sqrt{t \delta_*}$,
$\mathbb{P}(\sup_{h \in H(u)} |\frac{1}{n} \sum_{i=1}^n w_i h(x_i)| \ge 2 t \delta_* / \sigma) \le
\exp(-n t \delta_* / (2 \sigma^2))$. -/
theorem bad_event_probability_bound {n : ℕ} {X : Type*} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ)
    {H : Set (X → ℝ)} (hH_star : IsStarShaped H)
    {δ_star : ℝ} (hδ : 0 < δ_star)
    (x : Fin n → X)
    (hCI : satisfiesCriticalInequality n σ δ_star H x)
    {t : ℝ} (ht : δ_star ≤ t) :
    (stdGaussianPi n
      {w | 2 * t * δ_star / σ ≤
        ⨆ h ∈ localizedBall H (Real.sqrt (t * δ_star)) x,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|}).toReal ≤
      Real.exp (-n * t * δ_star / (2 * σ ^ 2)) := by
  let u : ℝ := Real.sqrt (t * δ_star)
  have ht_pos : 0 < t := hδ.trans_le ht
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos ht_pos hδ)
  have hu_sq : u ^ 2 = t * δ_star := Real.sq_sqrt (mul_pos ht_pos hδ).le
  have hδ_le_u : δ_star ≤ u := by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hmono := gaussian_complexity_monotone n H hH_star hδ hδ_le_u x
  have hmean_le : LocalGaussianComplexity n H u x ≤ t * δ_star / σ := by
    have h1 : LocalGaussianComplexity n H u x / u ≤ δ_star / (2 * σ) :=
      hmono.trans hCI
    have h2 : LocalGaussianComplexity n H u x ≤ (δ_star / (2 * σ)) * u :=
      (div_le_iff₀ hu_pos).mp h1
    have h3 : (δ_star / (2 * σ)) * u ≤ (u / (2 * σ)) * u :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hδ_le_u (by positivity)) hu_pos.le
    have h4 : (u / (2 * σ)) * u = t * δ_star / (2 * σ) := by
      calc (u / (2 * σ)) * u = u ^ 2 / (2 * σ) := by ring
        _ = t * δ_star / (2 * σ) := by rw [hu_sq]
    have h5 : t * δ_star / (2 * σ) ≤ t * δ_star / σ := by
      have hpos_td : 0 ≤ t * δ_star := (mul_pos ht_pos hδ).le
      rw [div_le_div_iff₀ (by positivity) hσ]
      nlinarith
    exact ((h2.trans h3).trans_eq h4).trans h5
  let Z : (Fin n → ℝ) → ℝ := fun w ↦
    ⨆ h ∈ localizedBall H u x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (x i)|
  let K : ℝ≥0 := Real.toNNReal (u / Real.sqrt n)
  have hlip : LipschitzWith K (fun w : E n ↦ Z w.ofLp) :=
    lipschitzWith_localizedSup hn hH_star hu_pos.le x
  let ε : ℝ := t * δ_star / σ
  have hε_nonneg : 0 ≤ ε := by dsimp [ε]; positivity
  have hsub_event : {w | 2 * t * δ_star / σ ≤ Z w} ⊆
      {w | ε ≤ Z w - ∫ y, Z y ∂(stdGaussianPi n)} := fun w hw ↦ by
    change ε ≤ Z w - LocalGaussianComplexity n H u x
    change 2 * t * δ_star / σ ≤ Z w at hw
    have h2ε : 2 * t * δ_star / σ = 2 * ε := by dsimp [ε]; ring
    linarith
  have htail :=
    ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
      (ι := Fin n) hlip hε_nonneg
  have htail' :
      (stdGaussianPi n {w | ε ≤ Z w - ∫ y, Z y ∂(stdGaussianPi n)}).toReal ≤
        Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
    simpa only [stdGaussianPi_def, Measure.real] using htail
  have hmono_meas : (stdGaussianPi n {w | 2 * t * δ_star / σ ≤ Z w}).toReal ≤
      (stdGaussianPi n {w | ε ≤ Z w - ∫ y, Z y ∂(stdGaussianPi n)}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_event)
  refine (hmono_meas.trans htail').trans_eq ?_
  congr 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hK_coe : (K : ℝ) = u / Real.sqrt n :=
    Real.coe_toNNReal _ (div_nonneg hu_pos.le (Real.sqrt_nonneg n))
  have hK_sq : (K : ℝ) ^ 2 = t * δ_star / n := by
    rw [hK_coe, div_pow, hu_sq, Real.sq_sqrt hn_pos.le]
  rw [hK_sq]
  dsimp [ε]
  have htd_ne : t * δ_star ≠ 0 := (mul_pos ht_pos hδ).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [htd_ne, hσ_ne, hn_ne]

/-- Master prediction error bound for nonparametric least-squares regression
(`\label{thm:meb}`, Table 1 `master_error_bound`, Wainwright Theorem 13.5):
if the shifted class $\mathcal{F}^*$ is star-shaped and $\delta_* > 0$ satisfies the critical
inequality, then for any $t \ge \delta_*$ and any least-squares estimator $\hat{f}$,
$\mathbb{P}(\|\hat{f} - f^*\|_n^2 \le 16 t \delta_*) \ge 1 - \exp(-n t \delta_* / (2 \sigma^2))$. -/
theorem master_error_bound {n : ℕ} {X : Type*} (hn : 0 < n)
    (M : RegressionModel n X) (F : Set (X → ℝ)) (hF_star : M.f_star ∈ F)
    (δ_star : ℝ) (hδ : 0 < δ_star)
    (hCI : satisfiesCriticalInequality n M.σ δ_star (shiftedClass F M.f_star) M.x)
    (hH_star : IsStarShaped (shiftedClass F M.f_star))
    (t : ℝ) (ht : δ_star ≤ t) (f_hat : (Fin n → ℝ) → (X → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) F M.x (f_hat w)) :
    (stdGaussianPi n
      {w | (empiricalNorm n (fun i ↦ f_hat w (M.x i) - M.f_star (M.x i))) ^ 2 ≤
        16 * t * δ_star}).toReal ≥
      1 - Real.exp (-n * t * δ_star / (2 * M.σ ^ 2)) := by
  let H : Set (X → ℝ) := shiftedClass F M.f_star
  let u : ℝ := Real.sqrt (t * δ_star)
  have ht_pos : 0 < t := hδ.trans_le ht
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos ht_pos hδ)
  have hu_sq : u ^ 2 = t * δ_star := Real.sq_sqrt (mul_pos ht_pos hδ).le
  have h0_mem : (0 : X → ℝ) ∈ localizedBall H u M.x :=
    zero_mem_localizedBall hH_star hu_pos.le M.x
  let Z : (Fin n → ℝ) → ℝ := fun w ↦
    ⨆ h ∈ localizedBall H u M.x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h (M.x i)|
  let Bad : Set (Fin n → ℝ) := {w | 2 * t * δ_star / M.σ ≤ Z w}
  let Good : Set (Fin n → ℝ) :=
    {w | (empiricalNorm n (fun i ↦ f_hat w (M.x i) - M.f_star (M.x i))) ^ 2 ≤ 16 * t * δ_star}
  have hBad_meas : MeasurableSet Bad := by
    have hlip := lipschitzWith_localizedSup hn hH_star hu_pos.le M.x
    have hZ_meas : Measurable Z :=
      hlip.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
    exact isClosed_Ici.measurableSet.preimage hZ_meas
  have hCompl_sub : Badᶜ ⊆ Good := by
    intro w hw
    by_contra hnot_good
    have hgt : 16 * t * δ_star <
        (empiricalNorm n (fun i ↦ f_hat w (M.x i) - M.f_star (M.x i))) ^ 2 :=
      lt_of_not_ge hnot_good
    let h_hat : X → ℝ := fun z ↦ f_hat w z - M.f_star z
    have hh_hat_H : h_hat ∈ H := ⟨f_hat w, (hf_hat w).1, rfl⟩
    let Nw : ℝ := empiricalNorm n (fun i ↦ h_hat (M.x i))
    have hNw_nonneg : 0 ≤ Nw := empiricalNorm_nonneg n _
    have h4u_lt : 4 * u < Nw := by
      have hsq_lt : (4 * u) ^ 2 < Nw ^ 2 := by
        calc (4 * u) ^ 2 = 16 * u ^ 2 := by ring
          _ = 16 * t * δ_star := by rw [hu_sq]; ring
          _ < Nw ^ 2 := hgt
      nlinarith
    have hNw_pos : 0 < Nw := (by positivity : 0 < 4 * u).trans h4u_lt
    have hbasic_sum : (∑ i : Fin n, (h_hat (M.x i)) ^ 2) ≤
        2 * M.σ * ∑ i : Fin n, w i * h_hat (M.x i) := by
      have hls := (hf_hat w).2 M.f_star hF_star
      have hLHS : (∑ i : Fin n, (M.response w i - f_hat w (M.x i)) ^ 2) =
          (∑ i : Fin n, (M.σ * w i) ^ 2) -
            2 * M.σ * (∑ i : Fin n, w i * h_hat (M.x i)) +
            ∑ i : Fin n, (h_hat (M.x i)) ^ 2 := by
        simp_rw [RegressionModel.response_apply,
          show ∀ i, (M.f_star (M.x i) + M.σ * w i - f_hat w (M.x i)) ^ 2 =
            (M.σ * w i) ^ 2 - 2 * M.σ * (w i * h_hat (M.x i)) + (h_hat (M.x i)) ^ 2
            from fun i ↦ by dsimp [h_hat]; ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hRHS : (∑ i : Fin n, (M.response w i - M.f_star (M.x i)) ^ 2) =
          ∑ i : Fin n, (M.σ * w i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [RegressionModel.response_apply]
      linarith
    have hbasic : Nw ^ 2 ≤
        2 * M.σ * |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h_hat (M.x i)| := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
      have hmul := mul_le_mul_of_nonneg_left hbasic_sum hn_nonneg
      have h1 : Nw ^ 2 ≤ 2 * M.σ * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i * h_hat (M.x i)) := by
        calc Nw ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (h_hat (M.x i)) ^ 2 := empiricalNorm_sq n _
          _ ≤ (n : ℝ)⁻¹ * (2 * M.σ * ∑ i : Fin n, w i * h_hat (M.x i)) := hmul
          _ = 2 * M.σ * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i * h_hat (M.x i)) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [M.hσ_pos]))
    let α : ℝ := u / Nw
    have hα_pos : 0 < α := div_pos hu_pos hNw_pos
    have hα_le_one : α ≤ 1 := (div_le_one hNw_pos).mpr (by linarith)
    let g : X → ℝ := fun z ↦ α * h_hat z
    have hg_H : g ∈ H := hH_star.2 h_hat hh_hat_H α hα_pos.le hα_le_one
    have hg_norm : empiricalNorm n (fun i ↦ g (M.x i)) ≤ u := by
      dsimp only [g]
      rw [empiricalNorm_const_mul_of_nonneg n hα_pos.le]
      change (u / Nw) * Nw ≤ u
      rw [div_mul_cancel₀ u hNw_pos.ne']
    have hg_mem : g ∈ localizedBall H u M.x := ⟨hg_H, hg_norm⟩
    have hg_le_Z : |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (M.x i)| ≤ Z w :=
      le_biSup_of_mem h0_mem (by simp) (bddAbove_abs_empiricalProcess hn H u M.x w) hg_mem
    have hg_scale : |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (M.x i)| =
        α * |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h_hat (M.x i)| := by
      dsimp only [g]
      have hsum : (n : ℝ)⁻¹ * (∑ i : Fin n, w i * (α * h_hat (M.x i))) =
          α * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i * h_hat (M.x i)) := by
        simp_rw [show ∀ i, w i * (α * h_hat (M.x i)) = α * (w i * h_hat (M.x i))
          from fun _ ↦ by ring, ← Finset.mul_sum]
        ring
      rw [hsum, abs_mul, abs_of_pos hα_pos]
    have hNw_u_le : u * Nw ≤ 2 * M.σ * Z w := by
      calc u * Nw = α * Nw ^ 2 := by
            dsimp [α]; field_simp [hNw_pos.ne']
        _ ≤ α * (2 * M.σ * |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h_hat (M.x i)|) :=
            mul_le_mul_of_nonneg_left hbasic hα_pos.le
        _ = 2 * M.σ * (α * |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * h_hat (M.x i)|) := by ring
        _ = 2 * M.σ * |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (M.x i)| := by rw [← hg_scale]
        _ ≤ 2 * M.σ * Z w := mul_le_mul_of_nonneg_left hg_le_Z (by linarith [M.hσ_pos])
    have h4u_sq : 4 * (t * δ_star) ≤ 2 * M.σ * Z w := by
      calc 4 * (t * δ_star) = u * (4 * u) := by rw [← hu_sq]; ring
        _ ≤ u * Nw := mul_le_mul_of_nonneg_left h4u_lt.le hu_pos.le
        _ ≤ 2 * M.σ * Z w := hNw_u_le
    have hZ_ge : 2 * t * δ_star / M.σ ≤ Z w := by
      rw [div_le_iff₀ M.hσ_pos]
      linarith
    exact hw hZ_ge
  have hbad_prob := bad_event_probability_bound hn M.hσ_pos hH_star hδ M.x hCI ht
  have hcompl_eq : (stdGaussianPi n Badᶜ).toReal = 1 - (stdGaussianPi n Bad).toReal := by
    simpa only [Measure.real] using probReal_compl_eq_one_sub hBad_meas
  have hmono_good : (stdGaussianPi n Badᶜ).toReal ≤ (stdGaussianPi n Good).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hCompl_sub)
  linarith

/-! ### 4. Localized Gaussian Complexity Bound via Dudley's Entropy Integral -/

private lemma lipschitzWith_innerProductProcess_sub {n : ℕ} (u v : EmpiricalSpace n) :
    LipschitzWith (nndist u v)
      (fun w : E n ↦ innerProductProcess n u w.ofLp - innerProductProcess n v w.ofLp) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [coe_nndist, Real.dist_eq]
  have hdiff : (innerProductProcess n u w₁.ofLp - innerProductProcess n v w₁.ofLp) -
      (innerProductProcess n u w₂.ofLp - innerProductProcess n v w₂.ofLp) =
      @inner ℝ (E n) _ (w₁ - w₂)
        (empiricalToEuclidean n u - empiricalToEuclidean n v) := by
    simp only [innerProductProcess_def, ← Finset.sum_sub_distrib, PiLp.inner_apply,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial, empiricalToEuclidean_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  calc |@inner ℝ (E n) _ (w₁ - w₂)
        (empiricalToEuclidean n u - empiricalToEuclidean n v)|
    _ ≤ ‖w₁ - w₂‖ * ‖empiricalToEuclidean n u - empiricalToEuclidean n v‖ :=
      abs_real_inner_le_norm _ _
    _ = dist u v * dist w₁ w₂ := by
      rw [← dist_eq_norm, ← dist_eq_norm, mul_comm]
      rfl

private lemma integral_innerProductProcess_sub_eq_zero {n : ℕ} (u v : EmpiricalSpace n) :
    ∫ w, (innerProductProcess n u w - innerProductProcess n v w) ∂(stdGaussianPi n) = 0 := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
    have hlsi := ProbabilityTheory.logSobolevInequality_gaussianReal_zero_one
    have hsub := hlsi.hasSubgaussianMGF_sub_integral_of_lipschitzWith (C := 1) LipschitzWith.id
    simpa only [id_eq, integral_id_gaussianReal, sub_zero] using hsub.integrable
  have hcoord_int : ∀ i : Fin n,
      Integrable (fun w : Fin n → ℝ ↦ w i * (u i - v i)) (stdGaussianPi n) := fun i ↦ by
    rw [stdGaussianPi_def]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    exact (hmp.integrable_comp_of_integrable hid).mul_const (u i - v i)
  have hcoord_zero : ∀ i : Fin n,
      ∫ w : Fin n → ℝ, w i * (u i - v i) ∂(stdGaussianPi n) = 0 := fun i ↦ by
    rw [integral_mul_const]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    have hmean : ∫ w : Fin n → ℝ, w i ∂(stdGaussianPi n) =
        ∫ z : ℝ, z ∂(gaussianReal 0 1) := by
      rw [stdGaussianPi_def]
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [hmean, integral_id_gaussianReal, zero_mul]
  have heq : (fun w : Fin n → ℝ ↦ innerProductProcess n u w - innerProductProcess n v w) =
      fun w ↦ ∑ i : Fin n, w i * (u i - v i) := by
    ext w
    simp only [innerProductProcess_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
  exact Finset.sum_eq_zero fun i _ ↦ hcoord_zero i

private lemma hasSubgaussianMGF_innerProductProcess_sub {n : ℕ} (u v : EmpiricalSpace n) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun w ↦ innerProductProcess n u w - innerProductProcess n v w)
      ((nndist u v) ^ 2) (stdGaussianPi n) := by
  have hsub :=
    ProbabilityTheory.hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith
      (ι := Fin n) (K := nndist u v)
      (f := fun y : Fin n → ℝ ↦ innerProductProcess n u y - innerProductProcess n v y)
      (lipschitzWith_innerProductProcess_sub u v)
  rw [← stdGaussianPi_def, integral_innerProductProcess_sub_eq_zero u v] at hsub
  simpa only [sub_zero] using hsub

private lemma isSubGaussianProcess_innerProductProcess (n : ℕ) :
    IsSubGaussianProcess (stdGaussianPi n) (innerProductProcess n) 1 := by
  intro u v l
  have hmgf := (hasSubgaussianMGF_innerProductProcess_sub u v).mgf_le l
  refine hmgf.trans_eq ?_
  congr 1
  push_cast
  ring

private lemma isSubGaussianProcess_neg_innerProductProcess (n : ℕ) :
    IsSubGaussianProcess (stdGaussianPi n)
      (fun v w ↦ -innerProductProcess n v w) 1 := by
  intro u v l
  have heq : (fun w ↦ Real.exp (l * (-innerProductProcess n u w - -innerProductProcess n v w))) =
      fun w ↦ Real.exp (l * (innerProductProcess n v w - innerProductProcess n u w)) := by
    ext w; congr 1; ring
  rw [heq]
  exact (isSubGaussianProcess_innerProductProcess n v u l).trans_eq (by rw [dist_comm])

private lemma biSup_image_const_mul {α β : Type*} {S : Set α} {h₀ : α} (hh₀ : h₀ ∈ S)
    (φ : α → β) {f : β → ℝ} (hf₀ : f (φ h₀) = 0) {c : ℝ} (hc : 0 ≤ c) :
    (⨆ g ∈ S, c * f (φ g)) = c * (⨆ v ∈ φ '' S, f v) := by
  have h1 : (⨆ g ∈ S, c * f (φ g)) = ⨆ v ∈ φ '' S, c * f v := by
    rw [biSup_eq_sSup_setOf hh₀ (by simp [hf₀]),
      biSup_eq_sSup_setOf (Set.mem_image_of_mem φ hh₀) (by simp [hf₀])]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨φ g, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
  rw [h1, biSup_eq_sSup_setOf (Set.mem_image_of_mem φ hh₀) (by simp [hf₀]),
    biSup_eq_sSup_setOf (Set.mem_image_of_mem φ hh₀) hf₀, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg hc]
  congr 1
  ext y
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

private def euclideanToEmpirical (n : ℕ) (u : E n) : EmpiricalSpace n :=
  u.ofLp

private lemma isometry_euclideanToEmpirical (n : ℕ) :
    Isometry (euclideanToEmpirical n) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [← (isometry_empiricalToEuclidean n).dist_eq]
    have hinv : ∀ w : E n, empiricalToEuclidean n (euclideanToEmpirical n w) = w := fun w ↦ by
      ext i
      rfl
    rw [hinv u, hinv v]

private lemma empiricalMetricImage_localizedBall_subset_image_euclideanBall {n : ℕ} (hn : 0 < n)
    {X : Type*} (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) :
    empiricalMetricImage n x '' localizedBall H δ x ⊆
      euclideanToEmpirical n '' (euclideanBall δ : Set (E n)) := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨empiricalToEuclidean n (empiricalMetricImage n x g), ?_, rfl⟩
  rw [mem_euclideanBall_iff, ← dist_zero_right]
  have h0 : (0 : E n) = empiricalToEuclidean n 0 := rfl
  rw [h0, (isometry_empiricalToEuclidean n).dist_eq, dist_empiricalMetricImage_zero hn]
  exact hg.2

private lemma totallyBounded_empiricalMetricImage_localizedBall {n : ℕ} (hn : 0 < n)
    {X : Type*} (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) :
    TotallyBounded (empiricalMetricImage n x '' localizedBall H δ x) :=
  ((euclideanBall_totallyBounded δ).image
    (isometry_euclideanToEmpirical n).uniformContinuous).subset
    (empiricalMetricImage_localizedBall_subset_image_euclideanBall hn H δ x)

private lemma continuous_innerProductProcess (n : ℕ) (w : Fin n → ℝ) :
    Continuous (fun v : EmpiricalSpace n ↦ innerProductProcess n v w) := by
  have heq : (fun v : EmpiricalSpace n ↦ innerProductProcess n v w) =
      fun v ↦ @inner ℝ (E n) _ (WithLp.toLp 2 w) (empiricalToEuclidean n v) := by
    ext v
    simp only [innerProductProcess_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      empiricalToEuclidean_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq]
  exact continuous_const.inner (isometry_empiricalToEuclidean n).continuous

private lemma entropyIntegralENNReal_empiricalMetricImage_localizedBall_ne_top {n : ℕ} (hn : 0 < n)
    {X : Type*} (H : Set (X → ℝ)) {δ : ℝ} (hδ : 0 < δ) (x : Fin n → X) :
    entropyIntegralENNReal (empiricalMetricImage n x '' localizedBall H δ x) (2 * δ) ≠ ⊤ := by
  let s : Set (EmpiricalSpace n) := empiricalMetricImage n x '' localizedBall H δ x
  let C : ℝ := Real.sqrt (2 * δ * n)
  let g : ℝ → ℝ := fun eps ↦ C * eps ^ (-(1 / 2 : ℝ))
  have hpt : ∀ eps ∈ Set.Ioc 0 (2 * δ), ENNReal.ofReal (sqrtEntropy eps s) ≤ ‖g eps‖ₑ := by
    intro eps heps
    have heps_pos : 0 < eps := heps.1
    have hcov_le : coveringNumber eps s ≤ coveringNumber eps (euclideanBall δ : Set (E n)) := by
      refine (coveringNumber_subset eps
        (empiricalMetricImage_localizedBall_subset_image_euclideanBall hn H δ x)).trans ?_
      exact coveringNumber_image_le_of_dist_le
        (fun u v ↦ ((isometry_euclideanToEmpirical n).dist_eq u v).le) eps _
    have hfin_ball : coveringNumber eps (euclideanBall δ : Set (E n)) < ⊤ :=
      coveringNumber_lt_top_of_totallyBounded heps_pos (euclideanBall_totallyBounded δ)
    have hfin_s : coveringNumber eps s < ⊤ := hcov_le.trans_lt hfin_ball
    let Ns : ℕ := (coveringNumber eps s).untop hfin_s.ne
    let Nb : ℕ := (coveringNumber eps (euclideanBall δ : Set (E n))).untop hfin_ball.ne
    have hNs_eq : coveringNumber eps s = (Ns : ℕ) := (WithTop.coe_untop _ hfin_s.ne).symm
    have hNb_eq : coveringNumber eps (euclideanBall δ : Set (E n)) = (Nb : ℕ) :=
      (WithTop.coe_untop _ hfin_ball.ne).symm
    have hNs_le_Nb : Ns ≤ Nb := by
      have h1 : (Ns : WithTop ℕ) ≤ (Nb : WithTop ℕ) := by
        rwa [← hNs_eq, ← hNb_eq]
      exact WithTop.coe_le_coe.mp h1
    have hNb_le : (Nb : ℝ) ≤ (1 + 2 * δ / eps) ^ n := by
      simpa only [Fintype.card_fin] using
        coveringNumber_euclideanBall_le (ι := Fin n) hδ.le heps_pos
    have hNs_le : (Ns : ℝ) ≤ (1 + 2 * δ / eps) ^ n :=
      (Nat.cast_le.mpr hNs_le_Nb).trans hNb_le
    have hent_le : metricEntropy eps s ≤ (n : ℝ) * (2 * δ / eps) := by
      rw [metricEntropy_eq_log_of_coe hNs_eq]
      rcases Nat.eq_zero_or_pos Ns with hNs0 | hNs_pos
      · rw [hNs0, Nat.cast_zero, Real.log_zero]
        positivity
      · have hlog1 : Real.log (Ns : ℝ) ≤ Real.log ((1 + 2 * δ / eps) ^ n) :=
          Real.log_le_log (by exact_mod_cast hNs_pos) hNs_le
        have hlog2 : Real.log (1 + 2 * δ / eps) ≤ 2 * δ / eps := by
          have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * δ / eps)
          linarith
        calc Real.log (Ns : ℝ)
          _ ≤ Real.log ((1 + 2 * δ / eps) ^ n) := hlog1
          _ = (n : ℝ) * Real.log (1 + 2 * δ / eps) := Real.log_pow _ _
          _ ≤ (n : ℝ) * (2 * δ / eps) :=
            mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)
    have hsqrt_le : sqrtEntropy eps s ≤ g eps := by
      rw [sqrtEntropy_def]
      calc Real.sqrt (metricEntropy eps s)
        _ ≤ Real.sqrt ((n : ℝ) * (2 * δ / eps)) := Real.sqrt_le_sqrt hent_le
        _ = Real.sqrt ((2 * δ * n) * eps⁻¹) := by congr 1; ring
        _ = C * Real.sqrt eps⁻¹ := Real.sqrt_mul (by positivity) _
        _ = g eps := by
          dsimp only [g]
          congr 1
          rw [Real.sqrt_eq_rpow, Real.inv_rpow heps_pos.le, Real.rpow_neg heps_pos.le]
    have hg_nonneg : 0 ≤ g eps := by
      dsimp only [g, C]
      positivity
    rw [Real.eNorm_eq_ofReal hg_nonneg]
    exact ENNReal.ofReal_le_ofReal hsqrt_le
  have hint_rpow : IntervalIntegrable (fun eps : ℝ ↦ eps ^ (-(1 / 2 : ℝ))) volume 0 (2 * δ) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_g : IntegrableOn g (Set.Ioc 0 (2 * δ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp (hint_rpow.const_mul C)
  have hlt : entropyIntegralENNReal s (2 * δ) < ⊤ := by
    rw [entropyIntegralENNReal_def]
    refine (MeasureTheory.lintegral_mono_ae ?_).trans_lt hint_g.hasFiniteIntegral
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with eps heps
    exact hpt eps heps
  exact hlt.ne

/-- Localized Gaussian complexity bound via Dudley's entropy integral (`\label{thm:dudleyapp}`,
Table 1 `local_gaussian_complexity_bound`, Wainwright Eq. (5.48)):
for any star-shaped class $H$ and radius $\delta > 0$,
$\mathcal{G}_n(H(\delta)) \le \frac{24\sqrt{2}}{\sqrt{n}} \int_0^{2\delta}
\sqrt{\log N(\varepsilon, H(\delta), \|\cdot\|_n)}\,d\varepsilon$. -/
theorem local_gaussian_complexity_bound {X : Type*} (n : ℕ) (hn : 0 < n)
    (H : Set (X → ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (x : Fin n → X)
    (hH_star : IsStarShaped H) :
    LocalGaussianComplexity n H δ x ≤
      (24 * Real.sqrt 2) / Real.sqrt n *
        entropyIntegral (empiricalMetricImage n x '' localizedBall H δ x) (2 * δ) := by
  let s : Set (EmpiricalSpace n) := empiricalMetricImage n x '' localizedBall H δ x
  have hH_tb : TotallyBounded s :=
    totallyBounded_empiricalMetricImage_localizedBall hn H δ x
  have hfinite : entropyIntegralENNReal s (2 * δ) ≠ ⊤ :=
    entropyIntegralENNReal_empiricalMetricImage_localizedBall_ne_top hn H hδ x
  have hcont : ∀ w, Continuous (fun (v : ↥s) ↦ innerProductProcess n v.1 w) :=
    fun w ↦ (continuous_innerProductProcess n w).comp continuous_subtype_val
  have hint_pos := integrable_biSup_empiricalProcess hn hH_star hδ.le x
  have hint_neg := integrable_biSup_neg_empiricalProcess hn hH_star hδ.le x
  have h0_ball : (0 : X → ℝ) ∈ localizedBall H δ x := zero_mem_localizedBall hH_star hδ.le x
  have h0_s : (0 : EmpiricalSpace n) ∈ s :=
    ⟨0, h0_ball, empiricalMetricImage_zero n x⟩
  have hdiam : Metric.diam s ≤ 2 * δ := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
    rcases hu with ⟨g₁, hg₁, rfl⟩
    rcases hv with ⟨g₂, hg₂, rfl⟩
    have hd₁ : dist (empiricalMetricImage n x g₁) 0 ≤ δ := by
      rw [dist_empiricalMetricImage_zero hn]
      exact hg₁.2
    have hd₂ : dist (empiricalMetricImage n x g₂) 0 ≤ δ := by
      rw [dist_empiricalMetricImage_zero hn]
      exact hg₂.2
    linarith [dist_triangle_right (empiricalMetricImage n x g₁)
      (empiricalMetricImage n x g₂) 0]
  have hmeas_pos : ∀ v : EmpiricalSpace n, Measurable (innerProductProcess n v) := fun v ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
  have hmeas_neg : ∀ v : EmpiricalSpace n,
      Measurable (fun w ↦ -innerProductProcess n v w) := fun v ↦ (hmeas_pos v).neg
  have hint_exp_pos : ∀ u v : EmpiricalSpace n, ∀ l : ℝ,
      Integrable (fun w ↦ Real.exp (l * (innerProductProcess n u w -
        innerProductProcess n v w))) (stdGaussianPi n) :=
    fun u v l ↦ (hasSubgaussianMGF_innerProductProcess_sub u v).integrable_exp_mul l
  have hint_exp_neg : ∀ u v : EmpiricalSpace n, ∀ l : ℝ,
      Integrable (fun w ↦ Real.exp (l * (-innerProductProcess n u w -
        -innerProductProcess n v w))) (stdGaussianPi n) := fun u v l ↦ by
    have heq : (fun w ↦ Real.exp (l * (-innerProductProcess n u w -
        -innerProductProcess n v w))) =
        fun w ↦ Real.exp (l * (innerProductProcess n v w - innerProductProcess n u w)) := by
      ext w; congr 1; ring
    rw [heq]
    exact hint_exp_pos v u l
  have hdudley_pos := dudley zero_lt_one (isSubGaussianProcess_innerProductProcess n)
    hH_tb (by positivity : 0 < 2 * δ) hdiam 0 h0_s (innerProductProcess_zero n)
    hmeas_pos hint_exp_pos hfinite hcont
  have hdudley_neg := dudley zero_lt_one (isSubGaussianProcess_neg_innerProductProcess n)
    hH_tb (by positivity : 0 < 2 * δ) hdiam 0 h0_s
    (fun w ↦ by simp [innerProductProcess]) hmeas_neg hint_exp_neg hfinite
    (fun w ↦ (hcont w).neg)
  have hpos_eq : ∀ w : Fin n → ℝ,
      (⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w) =
        (1 / Real.sqrt n) * (⨆ v ∈ s, innerProductProcess n v w) := fun w ↦ by
    simp_rw [empiricalProcess_eq_div_sqrt_mul_innerProductProcess hn]
    exact biSup_image_const_mul h0_ball (empiricalMetricImage n x)
      (f := fun v ↦ innerProductProcess n v w)
      (by rw [empiricalMetricImage_zero, innerProductProcess_zero]) (by positivity)
  have hneg_eq : ∀ w : Fin n → ℝ,
      (⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w) =
        (1 / Real.sqrt n) * (⨆ v ∈ s, -innerProductProcess n v w) := fun w ↦ by
    simp_rw [empiricalProcess_eq_div_sqrt_mul_innerProductProcess hn,
      show ∀ g : X → ℝ,
        -((1 / Real.sqrt n) * innerProductProcess n (empiricalMetricImage n x g) w) =
        (1 / Real.sqrt n) * (-innerProductProcess n (empiricalMetricImage n x g) w)
        from fun _ ↦ by ring]
    exact biSup_image_const_mul h0_ball (empiricalMetricImage n x)
      (f := fun v ↦ -innerProductProcess n v w)
      (by rw [empiricalMetricImage_zero, innerProductProcess_zero, neg_zero]) (by positivity)
  have hint_pos_le :
      ∫ w, (⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w) ∂(stdGaussianPi n) ≤
        (12 * Real.sqrt 2) / Real.sqrt n * entropyIntegral s (2 * δ) := by
    simp_rw [hpos_eq]
    rw [integral_const_mul]
    calc (1 / Real.sqrt n) * ∫ w, (⨆ v ∈ s, innerProductProcess n v w) ∂(stdGaussianPi n)
      _ ≤ (1 / Real.sqrt n) * ((12 * Real.sqrt 2) * 1 * entropyIntegral s (2 * δ)) :=
        mul_le_mul_of_nonneg_left hdudley_pos (by positivity)
      _ = (12 * Real.sqrt 2) / Real.sqrt n * entropyIntegral s (2 * δ) := by ring
  have hint_neg_le :
      ∫ w, (⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w) ∂(stdGaussianPi n) ≤
        (12 * Real.sqrt 2) / Real.sqrt n * entropyIntegral s (2 * δ) := by
    simp_rw [hneg_eq]
    rw [integral_const_mul]
    calc (1 / Real.sqrt n) * ∫ w, (⨆ v ∈ s, -innerProductProcess n v w) ∂(stdGaussianPi n)
      _ ≤ (1 / Real.sqrt n) * ((12 * Real.sqrt 2) * 1 * entropyIntegral s (2 * δ)) :=
        mul_le_mul_of_nonneg_left hdudley_neg (by positivity)
      _ = (12 * Real.sqrt 2) / Real.sqrt n * entropyIntegral s (2 * δ) := by ring
  have hbdd_abs := bddAbove_abs_empiricalProcess hn H δ x
  have hbdd_pos := bddAbove_empiricalProcess hn H δ x
  have hbdd_neg := bddAbove_neg_empiricalProcess hn H δ x
  have hpt_abs : ∀ w : Fin n → ℝ,
      0 ≤ (⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)|) ∧
        (⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)|) ≤
          (⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w) +
            (⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w) := fun w ↦ by
    have hpos0 : 0 ≤ ⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w := by
      have h := le_biSup_of_mem h0_ball (by simp [empiricalProcess]) (hbdd_pos w) h0_ball
      simpa [empiricalProcess] using h
    have hneg0 : 0 ≤ ⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w := by
      have h := le_biSup_of_mem h0_ball (by simp [empiricalProcess]) (hbdd_neg w) h0_ball
      simpa [empiricalProcess] using h
    have hle : (⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)|) ≤
        (⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w) +
          (⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w) := by
      refine biSup_le_of_forall h0_ball (by simp) fun g hg ↦ ?_
      change |empiricalProcess n x g w| ≤ _
      rcases le_total 0 (empiricalProcess n x g w) with hge | hle0
      · rw [abs_of_nonneg hge]
        have h1 := le_biSup_of_mem h0_ball (by simp [empiricalProcess]) (hbdd_pos w) hg
        linarith
      · rw [abs_of_nonpos hle0]
        have h1 := le_biSup_of_mem h0_ball (by simp [empiricalProcess]) (hbdd_neg w) hg
        linarith
    have h0_le : 0 ≤ ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)| := by
      have h := le_biSup_of_mem h0_ball (by simp) (hbdd_abs w) h0_ball
      simpa using h
    exact ⟨h0_le, hle⟩
  rw [LocalGaussianComplexity_def]
  calc ∫ w, (⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)|)
        ∂(stdGaussianPi n)
    _ ≤ ∫ w, ((⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w) +
          (⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w)) ∂(stdGaussianPi n) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun w ↦ (hpt_abs w).1)
        (Integrable.add hint_pos hint_neg) (Filter.Eventually.of_forall fun w ↦ (hpt_abs w).2)
    _ = ∫ w, (⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w) ∂(stdGaussianPi n) +
          ∫ w, (⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w) ∂(stdGaussianPi n) :=
      integral_add hint_pos hint_neg
    _ ≤ (12 * Real.sqrt 2) / Real.sqrt n * entropyIntegral s (2 * δ) +
          (12 * Real.sqrt 2) / Real.sqrt n * entropyIntegral s (2 * δ) :=
      add_le_add hint_pos_le hint_neg_le
    _ = (24 * Real.sqrt 2) / Real.sqrt n * entropyIntegral s (2 * δ) := by ring

end Papers.arxiv_2602_02285

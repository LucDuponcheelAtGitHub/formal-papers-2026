module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauri Kale, Rahul Vishwakarma, Holly
   Diamond, Ava Hedayatipour, Amin Rezaei, "Horizon-Constrained Rashomon Sets for Chaotic
   Forecasting", arXiv:2605.05218 (v1), https://arxiv.org/abs/2605.05218, DOI:
   https://doi.org/10.1063/5.0325059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.SimpleOLS
public import PaperLib.Statistics.RidgeRegression.Basic
public import Papers.arxiv_2605_05218.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Methodology: Reservoir Computing, Ridge Readout, and Rosenstein Estimation

Formalization under standard Lean axioms of the algorithmic methodology for constructing
horizon-constrained Rashomon sets via leaky echo state networks, estimating maximum Lyapunov
exponents via Rosenstein's algorithm, and optimizing differentiable downstream decision utilities.

## Main declarations

- `Papers.arxiv_2605_05218.reservoirStep`, `Papers.arxiv_2605_05218.reservoirTrajectory`,
  `Papers.arxiv_2605_05218.abs_tanh_lt_one`,
  `Papers.arxiv_2605_05218.abs_tanh_sub_tanh_le`,
  `Papers.arxiv_2605_05218.reservoirStep_bound_one`,
  `Papers.arxiv_2605_05218.reservoirTrajectory_bound_one`,
  `Papers.arxiv_2605_05218.reservoirStep_contraction_linfty`,
  `Papers.arxiv_2605_05218.reservoirTrajectory_contraction`,
  `Papers.arxiv_2605_05218.reservoirTrajectory_tendsto_zero`: leaky reservoir step and
  trajectory recurrence, global $1$-Lipschitz and $(-1, 1)$ bounds on `Real.tanh`, unit-cube
  state invariance, and Echo State Property exponential contraction under the $\ell^\infty$
  row-sum operator condition.
- `Papers.arxiv_2605_05218.scaleSpectralRadius`, `Papers.arxiv_2605_05218.ReservoirConfig`,
  `Papers.arxiv_2605_05218.gridNr`, `Papers.arxiv_2605_05218.gridRho`,
  `Papers.arxiv_2605_05218.gridDensity`, `Papers.arxiv_2605_05218.gridAlpha`,
  `Papers.arxiv_2605_05218.card_reservoirGrid`: spectral-radius rescaling (with eigenvector
  eigenvalue scaling and scalar homogeneity) and the $1080$-point architectural grid.
- `Papers.arxiv_2605_05218.reservoirReadout`, `Papers.arxiv_2605_05218.paperRidgeLambda`,
  `Papers.arxiv_2605_05218.reservoirReadout_posDef`,
  `Papers.arxiv_2605_05218.reservoirReadout_normalEq`,
  `Papers.arxiv_2605_05218.reservoirReadout_col_unique_min`: multi-output Tikhonov--ridge
  readout estimator with $\lambda = 10^{-6}$, unconditional positive definiteness, normal
  equations, and columnwise variational uniqueness.
- `Papers.arxiv_2605_05218.lossRange`, `Papers.arxiv_2605_05218.adaptiveThreshold`,
  `Papers.arxiv_2605_05218.rashomonFinset_eq_univ_of_adaptiveThreshold`,
  `Papers.arxiv_2605_05218.adaptiveThreshold_le_mul_exp`: empirical loss range, adaptive
  horizon tolerance schedule, full-pool saturation criterion, and exponential envelope matching
  contraction theory.
- `Papers.arxiv_2605_05218.delayEmbed`, `Papers.arxiv_2605_05218.theilerPairValid`,
  `Papers.arxiv_2605_05218.rosensteinDivergence`,
  `Papers.arxiv_2605_05218.rosensteinLyapunovEstimate`,
  `Papers.arxiv_2605_05218.rosensteinLyapunovEstimate_exact_linear`,
  `Papers.arxiv_2605_05218.rosensteinLyapunovEstimate_of_exp`,
  `Papers.arxiv_2605_05218.rosensteinLyapunovEstimate_one_of_exp`,
  `Papers.arxiv_2605_05218.rosensteinLyapunovEstimate_unscaled_of_exp`: time-delay phase-space
  embedding, Theiler temporal exclusion window, average logarithmic divergence, and OLS
  Lyapunov exponent estimator (together with time-step scaling under exponential divergence).
- `Papers.arxiv_2605_05218.gradientAscentStep`,
  `Papers.arxiv_2605_05218.gradientAscentStep_fixed_point_iff`: gradient ascent update for
  differentiable decision utilities and fixed-point optimality characterization.

## Source correspondence

From Section 5 ("Methodology", equations `(10)`–`(17)`) and Appendices A.9–A.11 (equations
`(A1)`–`(A3)`) of `main.tex` (`arXiv:2605.05218v1`):

- Equations `(10)` and `(A1)`: `reservoirStep`, `reservoirTrajectory`.
- Equation `(11)`: `scaleSpectralRadius`.
- Section 5 hyperparameter grid: `ReservoirConfig`, `gridNr`, `gridRho`, `gridDensity`,
  `gridAlpha`, `card_reservoirGrid`.
- Equation `(12)`: `reservoirReadout`, `paperRidgeLambda`, `reservoirReadout_posDef`,
  `reservoirReadout_normalEq`, `reservoirReadout_col_unique_min`.
- Equations `(13)`–`(14)`: `lossRange`, `adaptiveThreshold`,
  `rashomonFinset_eq_univ_of_adaptiveThreshold`, `adaptiveThreshold_le_mul_exp`.
- Equations `(15)`–`(17)` and `(A2)`: `delayEmbed`, `theilerPairValid`,
  `rosensteinDivergence`, `rosensteinLyapunovEstimate`,
  `rosensteinLyapunovEstimate_exact_linear`, `rosensteinLyapunovEstimate_of_exp`,
  `rosensteinLyapunovEstimate_one_of_exp`, `rosensteinLyapunovEstimate_unscaled_of_exp`.
- Equation `(A3)`: `gradientAscentStep`, `gradientAscentStep_fixed_point_iff`.
- See `README.md ## Formalization Notes` for the $\Delta t$ scaling note comparing equations
  `(16)`–`(17)` and `(A2)`.
-/

public section

namespace Papers.arxiv_2605_05218

open scoped Matrix NNReal Topology

/-! ### Leaky Reservoir Computer Recurrence and Echo State Contraction -/

/-- One leaky-integrator reservoir step
$(1 - \alpha) r_i + \alpha \tanh((W_{\mathrm{res}} r)_i + (W_{\mathrm{in}} x)_i + b_i)$
at coordinate `i`. -/
@[nolint defsWithUnderscore]
noncomputable def reservoirStep {nr d : ℕ} (alpha : ℝ)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) (r : Fin nr → ℝ) (x : Fin d → ℝ) (i : Fin nr) : ℝ :=
  (1 - alpha) * r i + alpha * Real.tanh ((W_res *ᵥ r) i + (W_in *ᵥ x) i + b i)

theorem reservoirStep_def {nr d : ℕ} (alpha : ℝ)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) (r : Fin nr → ℝ) (x : Fin d → ℝ) :
    reservoirStep alpha W_res W_in b r x = fun i ↦
      (1 - alpha) * r i + alpha * Real.tanh ((W_res *ᵥ r) i + (W_in *ᵥ x) i + b i) := by
  rfl

@[simp, grind =]
theorem reservoirStep_apply {nr d : ℕ} (alpha : ℝ)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) (r : Fin nr → ℝ) (x : Fin d → ℝ) (i : Fin nr) :
    reservoirStep alpha W_res W_in b r x i =
      (1 - alpha) * r i + alpha * Real.tanh ((W_res *ᵥ r) i + (W_in *ᵥ x) i + b i) := by
  rfl

/-- Reservoir state trajectory $\mathbf{r}_t$ starting from $\mathbf{r}_0$ and driven by input
sequence `x : ℕ → Fin d → ℝ`, updating at step `t + 1` using `x (t + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def reservoirTrajectory {nr d : ℕ} (alpha : ℝ)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) (r₀ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) : ℕ → Fin nr → ℝ
  | 0 => r₀
  | t + 1 =>
    reservoirStep alpha W_res W_in b
      (reservoirTrajectory alpha W_res W_in b r₀ x t) (x (t + 1))

@[simp, grind =]
theorem reservoirTrajectory_zero {nr d : ℕ} (alpha : ℝ)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) (r₀ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) :
    reservoirTrajectory alpha W_res W_in b r₀ x 0 = r₀ := by
  rfl

@[simp, grind =]
theorem reservoirTrajectory_succ {nr d : ℕ} (alpha : ℝ)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) (r₀ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) (t : ℕ) :
    reservoirTrajectory alpha W_res W_in b r₀ x (t + 1) =
      reservoirStep alpha W_res W_in b
        (reservoirTrajectory alpha W_res W_in b r₀ x t) (x (t + 1)) := by
  rfl

theorem reservoirTrajectory_def {nr d : ℕ} (alpha : ℝ)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) (r₀ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) (t : ℕ) :
    reservoirTrajectory alpha W_res W_in b r₀ x t =
      Nat.rec r₀ (fun k r ↦ reservoirStep alpha W_res W_in b r (x (k + 1))) t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [reservoirTrajectory_succ, ih]

/-- Strict unit bound $|\tanh z| < 1$ on `ℝ`. -/
theorem abs_tanh_lt_one (z : ℝ) : |Real.tanh z| < 1 :=
  Real.abs_tanh_lt_one z

private lemma abs_tanh_le_one (z : ℝ) : |Real.tanh z| ≤ 1 :=
  (abs_tanh_lt_one z).le

/-- Derivative of `Real.tanh` at any real number `z`: $\tanh'(z) = \cosh(z)^{-2}$. -/
theorem hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh ((Real.cosh z)⁻¹ ^ 2) z := by
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2) z :=
    (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne'
  have hfun : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh (x := t)).symm
  rw [hfun] at hdiv
  have hnum : Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z = 1 := by
    calc
      Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z
          = Real.cosh z ^ 2 - Real.sinh z ^ 2 := by ring
      _ = 1 := Real.cosh_sq_sub_sinh_sq z
  rw [hnum, one_div, ← inv_pow] at hdiv
  exact hdiv

/-- Global `1`-Lipschitz property of `Real.tanh`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hasDerivAt_tanh z).differentiableAt) ?_
  intro z
  rw [(hasDerivAt_tanh z).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one]
  have hpos : 0 ≤ (Real.cosh z)⁻¹ ^ 2 := sq_nonneg _
  have hinv0 : 0 ≤ (Real.cosh z)⁻¹ := inv_nonneg.mpr (Real.cosh_pos z).le
  have hinv : (Real.cosh z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh z)
  have hsq : (Real.cosh z)⁻¹ ^ 2 ≤ 1 := by nlinarith
  rwa [abs_of_nonneg hpos]

/-- `Real.tanh` is globally `1`-Lipschitz: $|\tanh a - \tanh b| \le |a - b|$. -/
theorem abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul a b

/-- Unit-cube forward invariance for a single leaky reservoir step: if $0 \le \alpha \le 1$ and
$|r_j| \le 1$ for every coordinate, then $|\mathrm{reservoirStep}(\dots)_i| \le 1$ everywhere. -/
theorem reservoirStep_bound_one {nr d : ℕ} {alpha : ℝ} (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    {W_res : Matrix (Fin nr) (Fin nr) ℝ} {W_in : Matrix (Fin nr) (Fin d) ℝ}
    {b : Fin nr → ℝ} {r : Fin nr → ℝ} (hr : ∀ i, |r i| ≤ 1) (x : Fin d → ℝ) :
    ∀ i, |reservoirStep alpha W_res W_in b r x i| ≤ 1 := by
  intro i
  rw [reservoirStep_apply]
  have htri := abs_add_le ((1 - alpha) * r i)
    (alpha * Real.tanh ((W_res *ᵥ r) i + (W_in *ᵥ x) i + b i))
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0] at htri
  have hleft : (1 - alpha) * |r i| ≤ 1 - alpha := by nlinarith [hr i]
  have hright : alpha * |Real.tanh ((W_res *ᵥ r) i + (W_in *ᵥ x) i + b i)| ≤ alpha := by
    nlinarith [abs_tanh_le_one ((W_res *ᵥ r) i + (W_in *ᵥ x) i + b i)]
  linarith

/-- Unit-cube forward invariance along the entire reservoir trajectory when $0 \le \alpha \le 1$
and $|r_{0,i}| \le 1$ for all $i$. -/
theorem reservoirTrajectory_bound_one {nr d : ℕ} {alpha : ℝ} (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (W_res : Matrix (Fin nr) (Fin nr) ℝ) (W_in : Matrix (Fin nr) (Fin d) ℝ)
    (b : Fin nr → ℝ) {r₀ : Fin nr → ℝ} (hr₀ : ∀ i, |r₀ i| ≤ 1) (x : ℕ → Fin d → ℝ) :
    ∀ t i, |reservoirTrajectory alpha W_res W_in b r₀ x t i| ≤ 1 := by
  intro t
  induction t with
  | zero => exact hr₀
  | succ t ih => exact reservoirStep_bound_one h0 h1 ih (x (t + 1))

/-- Coordinatewise $\ell^\infty$ contraction bound for one leaky reservoir step driven by the
same input `x` under a row-sum bound $\sum_j |W_{\mathrm{res},ij}| \le C_{\mathrm{res}}$. -/
theorem reservoirStep_contraction_linfty {nr d : ℕ} {alpha C_res : ℝ} (h0 : 0 ≤ alpha)
    {W_res : Matrix (Fin nr) (Fin nr) ℝ}
    (hW : ∀ i, ∑ j : Fin nr, |W_res i j| ≤ C_res)
    (W_in : Matrix (Fin nr) (Fin d) ℝ) (b : Fin nr → ℝ)
    (r₁ r₂ : Fin nr → ℝ) (x : Fin d → ℝ) (i : Fin nr) :
    |reservoirStep alpha W_res W_in b r₁ x i -
      reservoirStep alpha W_res W_in b r₂ x i| ≤
      (|1 - alpha| + alpha * C_res) * ‖r₁ - r₂‖ := by
  rw [reservoirStep_apply, reservoirStep_apply]
  have hsplit :
      (1 - alpha) * r₁ i + alpha * Real.tanh ((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
        ((1 - alpha) * r₂ i +
          alpha * Real.tanh ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i)) =
        (1 - alpha) * (r₁ i - r₂ i) +
          alpha * (Real.tanh ((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
            Real.tanh ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i)) := by
    ring
  rw [hsplit]
  have htri := abs_add_le ((1 - alpha) * (r₁ i - r₂ i))
    (alpha * (Real.tanh ((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
      Real.tanh ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i)))
  rw [abs_mul, abs_mul, abs_of_nonneg h0] at htri
  have hcoord : |r₁ i - r₂ i| ≤ ‖r₁ - r₂‖ := by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (r₁ - r₂) i
  have hdiff :
      ((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
        ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i) =
        ∑ j : Fin nr, W_res i j * (r₁ j - r₂ j) := by
    have hmul : (W_res *ᵥ r₁) i - (W_res *ᵥ r₂) i = (W_res *ᵥ (r₁ - r₂)) i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    change _ = (W_res *ᵥ (r₁ - r₂)) i
    linarith [hmul]
  have hlin :
      |Real.tanh ((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
        Real.tanh ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i)| ≤
        C_res * ‖r₁ - r₂‖ := by
    calc
      |Real.tanh ((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
          Real.tanh ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i)|
          ≤ |((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
              ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i)| :=
        abs_tanh_sub_tanh_le _ _
      _ = |∑ j : Fin nr, W_res i j * (r₁ j - r₂ j)| := by rw [hdiff]
      _ ≤ ∑ j : Fin nr, |W_res i j * (r₁ j - r₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin nr, |W_res i j| * |r₁ j - r₂ j| := by simp only [abs_mul]
      _ ≤ ∑ j : Fin nr, |W_res i j| * ‖r₁ - r₂‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : |r₁ j - r₂ j| ≤ ‖r₁ - r₂‖ := by
          simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (r₁ - r₂) j
        exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
      _ = (∑ j : Fin nr, |W_res i j|) * ‖r₁ - r₂‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ C_res * ‖r₁ - r₂‖ := mul_le_mul_of_nonneg_right (hW i) (norm_nonneg _)
  have h1 : |1 - alpha| * |r₁ i - r₂ i| ≤ |1 - alpha| * ‖r₁ - r₂‖ :=
    mul_le_mul_of_nonneg_left hcoord (abs_nonneg _)
  have h2 : alpha * |Real.tanh ((W_res *ᵥ r₁) i + (W_in *ᵥ x) i + b i) -
      Real.tanh ((W_res *ᵥ r₂) i + (W_in *ᵥ x) i + b i)| ≤ alpha * (C_res * ‖r₁ - r₂‖) :=
    mul_le_mul_of_nonneg_left hlin h0
  linarith

/-- Full $\ell^\infty$-norm contraction for one leaky reservoir step when `0 ≤ C_res`. -/
theorem norm_reservoirStep_sub_le {nr d : ℕ} {alpha C_res : ℝ} (h0 : 0 ≤ alpha)
    (hC : 0 ≤ C_res) {W_res : Matrix (Fin nr) (Fin nr) ℝ}
    (hW : ∀ i, ∑ j : Fin nr, |W_res i j| ≤ C_res)
    (W_in : Matrix (Fin nr) (Fin d) ℝ) (b : Fin nr → ℝ)
    (r₁ r₂ : Fin nr → ℝ) (x : Fin d → ℝ) :
    ‖reservoirStep alpha W_res W_in b r₁ x - reservoirStep alpha W_res W_in b r₂ x‖ ≤
      (|1 - alpha| + alpha * C_res) * ‖r₁ - r₂‖ := by
  have hrhs : 0 ≤ (|1 - alpha| + alpha * C_res) * ‖r₁ - r₂‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun i ↦ ?_
  simpa [Real.norm_eq_abs, Pi.sub_apply] using
    reservoirStep_contraction_linfty h0 hW W_in b r₁ r₂ x i

/-- Echo State Property exponential decay in $\ell^\infty$ norm for trajectories driven by the
same input `x` when `0 ≤ alpha ≤ 1` and `0 ≤ C_res`. -/
theorem norm_reservoirTrajectory_sub_le {nr d : ℕ} {alpha C_res : ℝ} (h0 : 0 ≤ alpha)
    (h1 : alpha ≤ 1) (hC : 0 ≤ C_res) {W_res : Matrix (Fin nr) (Fin nr) ℝ}
    (hW : ∀ i, ∑ j : Fin nr, |W_res i j| ≤ C_res)
    (W_in : Matrix (Fin nr) (Fin d) ℝ) (b : Fin nr → ℝ)
    (r₁ r₂ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) (t : ℕ) :
    ‖reservoirTrajectory alpha W_res W_in b r₁ x t -
      reservoirTrajectory alpha W_res W_in b r₂ x t‖ ≤
      ((1 - alpha) + alpha * C_res) ^ t * ‖r₁ - r₂‖ := by
  have hq : 0 ≤ (1 - alpha) + alpha * C_res := by nlinarith
  induction t with
  | zero => simp
  | succ t ih =>
    rw [reservoirTrajectory_succ, reservoirTrajectory_succ, pow_succ', mul_assoc]
    have hstep := norm_reservoirStep_sub_le h0 hC hW W_in b
      (reservoirTrajectory alpha W_res W_in b r₁ x t)
      (reservoirTrajectory alpha W_res W_in b r₂ x t) (x (t + 1))
    rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hq)

/-- Coordinatewise Echo State Property exponential decay for two trajectories driven by the same
input `x` when `0 ≤ alpha ≤ 1`. -/
theorem reservoirTrajectory_contraction {nr d : ℕ} {alpha C_res : ℝ} (h0 : 0 ≤ alpha)
    (h1 : alpha ≤ 1) {W_res : Matrix (Fin nr) (Fin nr) ℝ}
    (hW : ∀ i, ∑ j : Fin nr, |W_res i j| ≤ C_res)
    (W_in : Matrix (Fin nr) (Fin d) ℝ) (b : Fin nr → ℝ)
    (r₁ r₂ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) :
    ∀ t i, |reservoirTrajectory alpha W_res W_in b r₁ x t i -
      reservoirTrajectory alpha W_res W_in b r₂ x t i| ≤
      ((1 - alpha) + alpha * C_res) ^ t * ‖r₁ - r₂‖ := by
  intro t i
  have hC : 0 ≤ C_res := (Finset.sum_nonneg fun j _ ↦ abs_nonneg (W_res i j)).trans (hW i)
  have hcoord : |reservoirTrajectory alpha W_res W_in b r₁ x t i -
      reservoirTrajectory alpha W_res W_in b r₂ x t i| ≤
      ‖reservoirTrajectory alpha W_res W_in b r₁ x t -
        reservoirTrajectory alpha W_res W_in b r₂ x t‖ := by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm
      (reservoirTrajectory alpha W_res W_in b r₁ x t -
        reservoirTrajectory alpha W_res W_in b r₂ x t) i
  exact hcoord.trans (norm_reservoirTrajectory_sub_le h0 h1 hC hW W_in b r₁ r₂ x t)

/-- Echo State Property convergence: when `(1 - alpha) + alpha * C_res < 1` and `0 ≤ alpha ≤ 1`,
the $\ell^\infty$ distance between any two trajectories driven by the same input `x` converges
to `0`. -/
theorem reservoirTrajectory_tendsto_zero {nr d : ℕ} {alpha C_res : ℝ} (h0 : 0 ≤ alpha)
    (h1 : alpha ≤ 1) {W_res : Matrix (Fin nr) (Fin nr) ℝ}
    (hW : ∀ i, ∑ j : Fin nr, |W_res i j| ≤ C_res)
    (hcontr : (1 - alpha) + alpha * C_res < 1)
    (W_in : Matrix (Fin nr) (Fin d) ℝ) (b : Fin nr → ℝ)
    (r₁ r₂ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) :
    Filter.Tendsto
      (fun t ↦ ‖reservoirTrajectory alpha W_res W_in b r₁ x t -
        reservoirTrajectory alpha W_res W_in b r₂ x t‖)
      Filter.atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty (Fin nr) with hnr | ⟨⟨i₀⟩⟩
  · have hzero : ∀ t, ‖reservoirTrajectory alpha W_res W_in b r₁ x t -
        reservoirTrajectory alpha W_res W_in b r₂ x t‖ = 0 := fun t ↦ by
      have : reservoirTrajectory alpha W_res W_in b r₁ x t -
          reservoirTrajectory alpha W_res W_in b r₂ x t = 0 := by
        ext i; exact hnr.elim i
      rw [this, norm_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hC : 0 ≤ C_res := (Finset.sum_nonneg fun j _ ↦ abs_nonneg (W_res i₀ j)).trans (hW i₀)
    have hq : 0 ≤ (1 - alpha) + alpha * C_res := by nlinarith
    have hpow : Filter.Tendsto (fun t : ℕ ↦ ((1 - alpha) + alpha * C_res) ^ t * ‖r₁ - r₂‖)
        Filter.atTop (𝓝 (0 * ‖r₁ - r₂‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hcontr).mul_const _
    rw [zero_mul] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_reservoirTrajectory_sub_le h0 h1 hC hW W_in b r₁ r₂ x t)

/-- Coordinatewise Echo State Property convergence under `(1 - alpha) + alpha * C_res < 1`. -/
theorem reservoirTrajectory_coord_tendsto_zero {nr d : ℕ} {alpha C_res : ℝ} (h0 : 0 ≤ alpha)
    (h1 : alpha ≤ 1) {W_res : Matrix (Fin nr) (Fin nr) ℝ}
    (hW : ∀ i, ∑ j : Fin nr, |W_res i j| ≤ C_res)
    (hcontr : (1 - alpha) + alpha * C_res < 1)
    (W_in : Matrix (Fin nr) (Fin d) ℝ) (b : Fin nr → ℝ)
    (r₁ r₂ : Fin nr → ℝ) (x : ℕ → Fin d → ℝ) (i : Fin nr) :
    Filter.Tendsto
      (fun t ↦ reservoirTrajectory alpha W_res W_in b r₁ x t i -
        reservoirTrajectory alpha W_res W_in b r₂ x t i)
      Filter.atTop (𝓝 0) := by
  have hnorm := reservoirTrajectory_tendsto_zero h0 h1 hW hcontr W_in b r₁ r₂ x
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
    (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
  simpa [Pi.sub_apply] using norm_le_pi_norm
    (reservoirTrajectory alpha W_res W_in b r₁ x t -
      reservoirTrajectory alpha W_res W_in b r₂ x t) i

/-! ### Spectral-Radius Scaling and Architectural Hyperparameter Grid -/

/-- Spectral-radius rescaling $(\rho / \lambda_1) W$ of a recurrent weight matrix `W`. -/
@[nolint defsWithUnderscore]
noncomputable def scaleSpectralRadius {nr : ℕ} (rho lam₁ : ℝ)
    (W : Matrix (Fin nr) (Fin nr) ℝ) : Matrix (Fin nr) (Fin nr) ℝ :=
  (rho / lam₁) • W

theorem scaleSpectralRadius_def {nr : ℕ} (rho lam₁ : ℝ) (W : Matrix (Fin nr) (Fin nr) ℝ) :
    scaleSpectralRadius rho lam₁ W = (rho / lam₁) • W := by
  rfl

@[simp, grind =]
theorem scaleSpectralRadius_apply {nr : ℕ} (rho lam₁ : ℝ) (W : Matrix (Fin nr) (Fin nr) ℝ)
    (i j : Fin nr) :
    scaleSpectralRadius rho lam₁ W i j = (rho / lam₁) * W i j := by
  rfl

/-- If `v` is an eigenvector of `W` with nonzero eigenvalue `lam₁`, then `v` is an eigenvector
of `scaleSpectralRadius rho lam₁ W` with eigenvalue `rho`. -/
theorem scaleSpectralRadius_eigenvector {nr : ℕ} {rho lam₁ : ℝ}
    {W : Matrix (Fin nr) (Fin nr) ℝ} {v : Fin nr → ℝ}
    (hv : W *ᵥ v = lam₁ • v) (hlam : lam₁ ≠ 0) :
    scaleSpectralRadius rho lam₁ W *ᵥ v = rho • v := by
  rw [scaleSpectralRadius_def, Matrix.smul_mulVec, hv, smul_smul, div_mul_cancel₀ _ hlam]

/-- Scaling homogeneity: multiplying both `W` and its dominant eigenvalue `lam₁` by a nonzero
scalar `c` leaves `scaleSpectralRadius` invariant. -/
theorem scaleSpectralRadius_smul_invariant {nr : ℕ} (rho lam₁ : ℝ) {c : ℝ} (hc : c ≠ 0)
    (W : Matrix (Fin nr) (Fin nr) ℝ) :
    scaleSpectralRadius rho (c * lam₁) (c • W) = scaleSpectralRadius rho lam₁ W := by
  ext i j
  simp only [scaleSpectralRadius_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- Row-sum operator bound propagates linearly under nonnegative spectral-radius rescaling. -/
theorem scaleSpectralRadius_rowSum {nr : ℕ} {rho lam₁ C : ℝ} (hrho : 0 ≤ rho)
    (hlam : 0 < lam₁) {W : Matrix (Fin nr) (Fin nr) ℝ}
    (hW : ∀ i, ∑ j : Fin nr, |W i j| ≤ C) :
    ∀ i, ∑ j : Fin nr, |scaleSpectralRadius rho lam₁ W i j| ≤ (rho / lam₁) * C := by
  intro i
  have hfac : 0 ≤ rho / lam₁ := div_nonneg hrho hlam.le
  simp_rw [scaleSpectralRadius_apply, abs_mul, abs_of_nonneg hfac, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hW i) hfac

/-- Discretized architectural hyperparameter grid $\Theta = N_r \times \rho \times p \times \alpha$
indexed by `Fin 6 × Fin 6 × Fin 5 × Fin 6`. -/
@[nolint defsWithUnderscore]
abbrev ReservoirConfig : Type := Fin 6 × Fin 6 × Fin 5 × Fin 6

/-- Grid values for reservoir neuron count $N_r \in \{100, 200, 400, 600, 800, 1000\}$. -/
@[nolint defsWithUnderscore]
def gridNr : Fin 6 → ℕ := ![100, 200, 400, 600, 800, 1000]

theorem gridNr_def : gridNr = ![100, 200, 400, 600, 800, 1000] := by rfl

/-- Grid values for spectral radius $\rho \in \{0.5, 0.7, 0.9, 1.1, 1.3, 1.5\}$. -/
@[nolint defsWithUnderscore]
def gridRho : Fin 6 → ℝ := ![0.5, 0.7, 0.9, 1.1, 1.3, 1.5]

theorem gridRho_def : gridRho = ![0.5, 0.7, 0.9, 1.1, 1.3, 1.5] := by rfl

/-- Grid values for sparsity density $p \in \{0.1, 0.3, 0.5, 0.7, 0.9\}$. -/
@[nolint defsWithUnderscore]
def gridDensity : Fin 5 → ℝ := ![0.1, 0.3, 0.5, 0.7, 0.9]

theorem gridDensity_def : gridDensity = ![0.1, 0.3, 0.5, 0.7, 0.9] := by rfl

/-- Grid values for leak rate $\alpha \in \{0.1, 0.3, 0.5, 0.7, 0.9, 1.0\}$. -/
@[nolint defsWithUnderscore]
def gridAlpha : Fin 6 → ℝ := ![0.1, 0.3, 0.5, 0.7, 0.9, 1.0]

theorem gridAlpha_def : gridAlpha = ![0.1, 0.3, 0.5, 0.7, 0.9, 1.0] := by rfl

/-- Neuron count $N_r(\theta)$ of a grid configuration. -/
@[nolint defsWithUnderscore]
def configNr (θ : ReservoirConfig) : ℕ := gridNr θ.1

theorem configNr_def (θ : ReservoirConfig) : configNr θ = gridNr θ.1 := by rfl

/-- Spectral radius $\rho(\theta)$ of a grid configuration. -/
@[nolint defsWithUnderscore]
def configRho (θ : ReservoirConfig) : ℝ := gridRho θ.2.1

theorem configRho_def (θ : ReservoirConfig) : configRho θ = gridRho θ.2.1 := by rfl

/-- Recurrent density $p(\theta)$ of a grid configuration. -/
@[nolint defsWithUnderscore]
def configDensity (θ : ReservoirConfig) : ℝ := gridDensity θ.2.2.1

theorem configDensity_def (θ : ReservoirConfig) : configDensity θ = gridDensity θ.2.2.1 := by rfl

/-- Leak rate $\alpha(\theta)$ of a grid configuration. -/
@[nolint defsWithUnderscore]
def configAlpha (θ : ReservoirConfig) : ℝ := gridAlpha θ.2.2.2

theorem configAlpha_def (θ : ReservoirConfig) : configAlpha θ = gridAlpha θ.2.2.2 := by rfl

/-- Total cardinality of the architectural hyperparameter grid: $|\Theta| = 1080$. -/
theorem card_reservoirGrid : Fintype.card ReservoirConfig = 1080 := by norm_num [Fintype.card_prod]

theorem gridNr_bounds (i : Fin 6) : 100 ≤ gridNr i ∧ gridNr i ≤ 1000 := by
  fin_cases i <;> norm_num [gridNr]

theorem gridRho_bounds (i : Fin 6) : 0.5 ≤ gridRho i ∧ gridRho i ≤ 1.5 := by
  fin_cases i <;> norm_num [gridRho]

theorem gridDensity_bounds (i : Fin 5) : 0.1 ≤ gridDensity i ∧ gridDensity i ≤ 0.9 := by
  fin_cases i <;> norm_num [gridDensity]

theorem gridAlpha_bounds (i : Fin 6) : 0.1 ≤ gridAlpha i ∧ gridAlpha i ≤ 1.0 := by
  fin_cases i <;> norm_num [gridAlpha]

/-- Every configuration in `ReservoirConfig` has a valid leak rate in `(0, 1]`. -/
theorem configAlpha_mem_Ioc (θ : ReservoirConfig) : 0 < configAlpha θ ∧ configAlpha θ ≤ 1 := by
  have hb := gridAlpha_bounds θ.2.2.2; rw [configAlpha]; exact ⟨by linarith, by linarith⟩

/-- The four hyperparameter lookup maps separate all `1080` configurations in `ReservoirConfig`.
-/
theorem config_params_injective {θ₁ θ₂ : ReservoirConfig}
    (h₁ : configNr θ₁ = configNr θ₂) (h₂ : configRho θ₁ = configRho θ₂)
    (h₃ : configDensity θ₁ = configDensity θ₂) (h₄ : configAlpha θ₁ = configAlpha θ₂) :
    θ₁ = θ₂ := by
  rcases θ₁ with ⟨a₁, b₁, c₁, d₁⟩; rcases θ₂ with ⟨a₂, b₂, c₂, d₂⟩
  have ha : a₁ = a₂ := by fin_cases a₁ <;> fin_cases a₂ <;> simp_all [configNr, gridNr]
  have hb : b₁ = b₂ := by
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all [configRho, gridRho] <;> norm_num at h₂
  have hc : c₁ = c₂ := by
    fin_cases c₁ <;> fin_cases c₂ <;> simp_all [configDensity, gridDensity] <;> norm_num at h₃
  have hd : d₁ = d₂ := by
    fin_cases d₁ <;> fin_cases d₂ <;> simp_all [configAlpha, gridAlpha] <;> norm_num at h₄
  subst ha hb hc hd; rfl

/-! ### Ridge Regression Readout Training -/

/-- Closed-form ridge regression readout matrix
$W_{\mathrm{out}} = (R^\top R + \lambda I)^{-1} R^\top Y$
mapping reservoir state matrix `R` and target matrix `Y` to output weights. -/
@[nolint defsWithUnderscore]
noncomputable def reservoirReadout {T nr d : ℕ} (R : Matrix (Fin T) (Fin nr) ℝ)
    (Y : Matrix (Fin T) (Fin d) ℝ) (lam : ℝ) : Matrix (Fin nr) (Fin d) ℝ :=
  ProbabilityTheory.ridgeMatrixEstimate R Y lam

theorem reservoirReadout_def {T nr d : ℕ} (R : Matrix (Fin T) (Fin nr) ℝ)
    (Y : Matrix (Fin T) (Fin d) ℝ) (lam : ℝ) :
    reservoirReadout R Y lam = ProbabilityTheory.ridgeMatrixEstimate R Y lam := by
  rfl

@[simp, grind =]
theorem reservoirReadout_apply {T nr d : ℕ} (R : Matrix (Fin T) (Fin nr) ℝ)
    (Y : Matrix (Fin T) (Fin d) ℝ) (lam : ℝ) (j : Fin nr) (m : Fin d) :
    reservoirReadout R Y lam j m = ProbabilityTheory.ridgeMatrixEstimate R Y lam j m := by
  rfl

/-- Default Tikhonov regularization constant $\lambda = 10^{-6}$ for readout training. -/
@[nolint defsWithUnderscore]
def paperRidgeLambda : ℝ := 1e-6

theorem paperRidgeLambda_def : paperRidgeLambda = 1e-6 := by rfl

theorem paperRidgeLambda_pos : 0 < paperRidgeLambda := by norm_num [paperRidgeLambda]

/-- Unconditional positive definiteness of the reservoir ridge Gram matrix `Rᵀ R + lam • 1` for
any `0 < lam`. -/
theorem reservoirReadout_posDef {T nr : ℕ} (R : Matrix (Fin T) (Fin nr) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : (ProbabilityTheory.ridgeMatrix R lam).PosDef :=
  ProbabilityTheory.ridgeMatrix_posDef R hlam

/-- For any `0 < lam`, `reservoirReadout R Y lam` satisfies the matrix ridge normal equations. -/
theorem reservoirReadout_normalEq {T nr d : ℕ} (R : Matrix (Fin T) (Fin nr) ℝ)
    (Y : Matrix (Fin T) (Fin d) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ProbabilityTheory.ridgeMatrix R lam * reservoirReadout R Y lam = Rᵀ * Y :=
  ProbabilityTheory.ridgeMatrix_mul_ridgeMatrixEstimate R Y hlam

/-- Column `m` of `reservoirReadout R Y lam` equals the vector ridge estimator for target column
`fun t ↦ Y t m`. -/
theorem reservoirReadout_col_eq_ridgeEstimate {T nr d : ℕ} (R : Matrix (Fin T) (Fin nr) ℝ)
    (Y : Matrix (Fin T) (Fin d) ℝ) (lam : ℝ) (m : Fin d) :
    (fun j ↦ reservoirReadout R Y lam j m) =
      ProbabilityTheory.ridgeEstimate R (fun t ↦ Y t m) lam :=
  ProbabilityTheory.ridgeMatrixEstimate_col_eq_ridgeEstimate R Y lam m

/-- Columnwise strict global optimality: for `0 < lam`, a weight vector `w` minimizes the ridge
objective for output coordinate `m` if and only if `w` equals column `m` of
`reservoirReadout R Y lam`. -/
theorem reservoirReadout_col_unique_min {T nr d : ℕ} (R : Matrix (Fin T) (Fin nr) ℝ)
    (Y : Matrix (Fin T) (Fin d) ℝ) {lam : ℝ} (hlam : 0 < lam) (m : Fin d) (w : Fin nr → ℝ) :
    IsMinOn (ProbabilityTheory.ridgeObjective R (fun t ↦ Y t m) lam) Set.univ w ↔
      w = fun j ↦ reservoirReadout R Y lam j m := by
  rw [ProbabilityTheory.isMinOn_ridgeObjective_iff_eq_ridgeEstimate R _ hlam w,
    reservoirReadout_col_eq_ridgeEstimate]

/-! ### Adaptive Threshold Schedule and Rashomon Pool Saturation -/

/-- Empirical performance range $\Delta = \max_{h \in S} L(h) - \min_{h \in S} L(h)$ over a
nonempty finite hypothesis pool `S`. -/
@[nolint defsWithUnderscore]
noncomputable def lossRange {H : Type*} (L : H → ℝ) (S : Finset H) (hS : S.Nonempty) : ℝ :=
  (S.image L).max' (hS.image L) - (S.image L).min' (hS.image L)

theorem lossRange_def {H : Type*} (L : H → ℝ) (S : Finset H) (hS : S.Nonempty) :
    lossRange L S hS = (S.image L).max' (hS.image L) - (S.image L).min' (hS.image L) := by
  rfl

/-- Nonnegativity of `lossRange`. -/
theorem lossRange_nonneg {H : Type*} (L : H → ℝ) {S : Finset H} (hS : S.Nonempty) :
    0 ≤ lossRange L S hS := by
  obtain ⟨h, hh⟩ := id hS
  have hmem : L h ∈ S.image L := Finset.mem_image_of_mem L hh
  have hle : (S.image L).min' (hS.image L) ≤ (S.image L).max' (hS.image L) :=
    (Finset.min'_le _ _ hmem).trans (Finset.le_max' _ _ hmem)
  rw [lossRange_def]
  linarith

/-- Excess loss over `optimalLoss` on a nonempty finite pool `S` is bounded above by `lossRange`.
-/
theorem loss_sub_optimalLoss_le_lossRange {H : Type*} {L : H → ℝ} {S : Finset H}
    (hS : S.Nonempty) {h : H} (hh : h ∈ S) :
    L h - optimalLoss L (S : Set H) ≤ lossRange L S hS := by
  rw [optimalLoss_eq_min_of_finset L hS, lossRange_def]
  exact sub_le_sub_right (Finset.le_max' _ _ (Finset.mem_image_of_mem L hh)) _

/-- Adaptive horizon-dependent Rashomon tolerance
$\epsilon_k = \alpha \Delta (1 + \beta \exp(\gamma k))$. -/
@[nolint defsWithUnderscore]
noncomputable def adaptiveThreshold (alpha beta gamma Delta : ℝ) (k : ℕ) : ℝ :=
  alpha * Delta * (1 + beta * Real.exp (gamma * k))

theorem adaptiveThreshold_def (alpha beta gamma Delta : ℝ) (k : ℕ) :
    adaptiveThreshold alpha beta gamma Delta k =
      alpha * Delta * (1 + beta * Real.exp (gamma * k)) := by
  rfl

/-- Nonnegativity of `adaptiveThreshold` for nonnegative parameters and empirical loss range. -/
theorem adaptiveThreshold_nonneg {alpha beta gamma Delta : ℝ}
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hDelta : 0 ≤ Delta) (k : ℕ) :
    0 ≤ adaptiveThreshold alpha beta gamma Delta k := by
  rw [adaptiveThreshold_def]
  exact mul_nonneg (mul_nonneg halpha hDelta)
    (add_nonneg zero_le_one (mul_nonneg hbeta (Real.exp_pos _).le))

/-- Monotonicity of `adaptiveThreshold` in horizon `k` whenever `0 ≤ alpha * Delta * beta` and
`0 ≤ gamma`. -/
theorem adaptiveThreshold_mono {alpha beta gamma Delta : ℝ}
    (hcoeff : 0 ≤ alpha * Delta * beta) (hgamma : 0 ≤ gamma) :
    Monotone (adaptiveThreshold alpha beta gamma Delta) := by
  intro k₁ k₂ hk
  rw [adaptiveThreshold_def, adaptiveThreshold_def]
  have hexp : Real.exp (gamma * k₁) ≤ Real.exp (gamma * k₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hgamma)
  have hdiff : alpha * Delta * (1 + beta * Real.exp (gamma * k₂)) -
      alpha * Delta * (1 + beta * Real.exp (gamma * k₁)) =
      (alpha * Delta * beta) * (Real.exp (gamma * k₂) - Real.exp (gamma * k₁)) := by
    ring
  linarith [mul_nonneg hcoeff (sub_nonneg.mpr hexp)]

/-- Pool saturation: whenever the adaptive multiplier reaches at least `1`, every hypothesis in `S`
belongs to `rashomonFinset L S (adaptiveThreshold ...)`. -/
theorem rashomonFinset_eq_univ_of_adaptiveThreshold {H : Type*} (L : H → ℝ) {S : Finset H}
    (hS : S.Nonempty) {alpha beta gamma : ℝ} {k : ℕ}
    (hsat : 1 ≤ alpha * (1 + beta * Real.exp (gamma * k))) :
    rashomonFinset L S (adaptiveThreshold alpha beta gamma (lossRange L S hS) k) = S := by
  refine Finset.Subset.antisymm (rashomonFinset_subset _ _ _) fun h hh ↦ ?_
  rw [mem_rashomonFinset]
  refine ⟨hh, ?_⟩
  have hrng : L h - optimalLoss L (S : Set H) ≤ lossRange L S hS :=
    loss_sub_optimalLoss_le_lossRange hS hh
  have hmul : lossRange L S hS ≤
      adaptiveThreshold alpha beta gamma (lossRange L S hS) k := by
    rw [adaptiveThreshold_def]
    calc
      lossRange L S hS = 1 * lossRange L S hS := (one_mul _).symm
      _ ≤ alpha * (1 + beta * Real.exp (gamma * k)) * lossRange L S hS :=
        mul_le_mul_of_nonneg_right hsat (lossRange_nonneg L hS)
      _ = alpha * lossRange L S hS * (1 + beta * Real.exp (gamma * k)) := by ring
  linarith

/-- Exponential growth envelope matching contraction theory with effective tolerance growth rate
$\alpha' = \gamma$: for `0 ≤ alpha * Delta` and `0 ≤ gamma`,
$\epsilon_k \le \alpha \Delta (1 + \beta) \exp(\gamma k)$. -/
theorem adaptiveThreshold_le_mul_exp {alpha beta gamma Delta : ℝ}
    (hcoeff : 0 ≤ alpha * Delta) (hgamma : 0 ≤ gamma) (k : ℕ) :
    adaptiveThreshold alpha beta gamma Delta k ≤
      (alpha * Delta * (1 + beta)) * Real.exp (gamma * k) := by
  rw [adaptiveThreshold_def]
  have hexp : 1 ≤ Real.exp (gamma * k) :=
    Real.one_le_exp (mul_nonneg hgamma (Nat.cast_nonneg k))
  have hdiff : (alpha * Delta * (1 + beta)) * Real.exp (gamma * k) -
      alpha * Delta * (1 + beta * Real.exp (gamma * k)) =
      (alpha * Delta) * (Real.exp (gamma * k) - 1) := by
    ring
  linarith [mul_nonneg hcoeff (sub_nonneg.mpr hexp)]

/-! ### Rosenstein Delay Embedding and OLS Lyapunov Exponent Estimator -/

/-- Time-delay phase-space embedding vector
$\mathbf{y}_i = [\mathbf{x}_i, \mathbf{x}_{i+\tau}, \dots, \mathbf{x}_{i+(m-1)\tau}]$
in `Fin m → Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
def delayEmbed {d m : ℕ} (x : ℕ → Fin d → ℝ) (tau i : ℕ) : Fin m → Fin d → ℝ :=
  fun j ↦ x (i + j.val * tau)

theorem delayEmbed_def {d m : ℕ} (x : ℕ → Fin d → ℝ) (tau i : ℕ) :
    delayEmbed (m := m) x tau i = fun j ↦ x (i + j.val * tau) := by rfl

@[simp, grind =]
theorem delayEmbed_apply {d m : ℕ} (x : ℕ → Fin d → ℝ) (tau i : ℕ) (j : Fin m) :
    delayEmbed x tau i j = x (i + j.val * tau) := by rfl

/-- Theiler temporal separation condition $|i - j| > 10 \tau$ excluding temporally autocorrelated
neighbor pairs. -/
@[nolint defsWithUnderscore]
def theilerPairValid (tau i j : ℕ) : Prop := 10 * tau < Int.natAbs ((i : ℤ) - (j : ℤ))

theorem theilerPairValid_def (tau i j : ℕ) :
    theilerPairValid tau i j ↔ 10 * tau < Int.natAbs ((i : ℤ) - (j : ℤ)) := by rfl

theorem theilerPairValid_symm (tau i j : ℕ) :
    theilerPairValid tau i j ↔ theilerPairValid tau j i := by
  rw [theilerPairValid_def, theilerPairValid_def]; omega

theorem not_theilerPairValid_self (tau i : ℕ) : ¬ theilerPairValid tau i i := by
  simp [theilerPairValid]

theorem theilerPairValid_iff_add_lt (tau i j : ℕ) :
    theilerPairValid tau i j ↔ i + 10 * tau < j ∨ j + 10 * tau < i := by
  rw [theilerPairValid_def]; omega

/-- Average logarithmic neighbor divergence
$d(j) = \frac{1}{M \Delta t} \sum_{i=1}^M \log(\mathrm{distAt}(i, j))$
over `M` reference trajectories at discrete lag `j`. -/
@[nolint defsWithUnderscore]
noncomputable def rosensteinDivergence (M : ℕ) (dt : ℝ) (distAt : Fin M → ℕ → ℝ) (j : ℕ) :
    ℝ :=
  ((M : ℝ) * dt)⁻¹ * ∑ i : Fin M, Real.log (distAt i j)

theorem rosensteinDivergence_def (M : ℕ) (dt : ℝ) (distAt : Fin M → ℕ → ℝ) :
    rosensteinDivergence M dt distAt =
      fun j ↦ ((M : ℝ) * dt)⁻¹ * ∑ i : Fin M, Real.log (distAt i j) := by
  rfl

@[simp, grind =]
theorem rosensteinDivergence_apply (M : ℕ) (dt : ℝ) (distAt : Fin M → ℕ → ℝ) (j : ℕ) :
    rosensteinDivergence M dt distAt j =
      ((M : ℝ) * dt)⁻¹ * ∑ i : Fin M, Real.log (distAt i j) := by
  rfl

theorem rosensteinDivergence_eq_sum_div (M : ℕ) (dt : ℝ) (distAt : Fin M → ℕ → ℝ) (j : ℕ) :
    rosensteinDivergence M dt distAt j =
      (∑ i : Fin M, Real.log (distAt i j)) / ((M : ℝ) * dt) := by
  rw [rosensteinDivergence_apply, div_eq_inv_mul]

/-- OLS slope estimate of the maximum Lyapunov exponent from a divergence sequence `divSeq`
evaluated over linear-region time indices `idx : ι → ℕ` against elapsed time `(idx s : ℝ) * dt`.
-/
@[nolint defsWithUnderscore]
noncomputable def rosensteinLyapunovEstimate {ι : Type*} [Fintype ι] (dt : ℝ) (idx : ι → ℕ)
    (divSeq : ℕ → ℝ) : ℝ :=
  ProbabilityTheory.olsSlope (fun s ↦ (idx s : ℝ) * dt) (fun s ↦ divSeq (idx s))

theorem rosensteinLyapunovEstimate_def {ι : Type*} [Fintype ι] (dt : ℝ) (idx : ι → ℕ)
    (divSeq : ℕ → ℝ) :
    rosensteinLyapunovEstimate dt idx divSeq =
      ProbabilityTheory.olsSlope (fun s ↦ (idx s : ℝ) * dt) (fun s ↦ divSeq (idx s)) := by
  rfl

/-- Variational characterization: whenever the predictor times `(idx s : ℝ) * dt` have positive
sample variance, `rosensteinLyapunovEstimate dt idx divSeq` is the unique slope component
minimizing the affine sum of squared residuals over all `(c, lam)`. -/
private theorem rosensteinLyapunovEstimate_isMinOn_rss {ι : Type*} [Fintype ι] {dt : ℝ}
    {idx : ι → ℕ} (hvar : 0 < ProbabilityTheory.sampleVariance (fun s ↦ (idx s : ℝ) * dt))
    (divSeq : ℕ → ℝ) (c lam : ℝ) :
    ProbabilityTheory.olsRSS (fun s ↦ (idx s : ℝ) * dt) (fun s ↦ divSeq (idx s)) ≤
      ∑ s : ι, (divSeq (idx s) - (c + lam * ((idx s : ℝ) * dt))) ^ 2 :=
  ProbabilityTheory.olsRSS_le_sum_sq_affine hvar (fun s ↦ divSeq (idx s)) c lam

/-- Exact affine recovery: if `divSeq (idx s) = lam_true * ((idx s : ℝ) * dt) + c` on `ι` and
`0 < sampleVariance (fun s ↦ (idx s : ℝ) * dt)`, then `rosensteinLyapunovEstimate` equals
`lam_true`. -/
theorem rosensteinLyapunovEstimate_exact_linear {ι : Type*} [Fintype ι] {dt lam_true c : ℝ}
    {idx : ι → ℕ} (hvar : 0 < ProbabilityTheory.sampleVariance (fun s ↦ (idx s : ℝ) * dt))
    {divSeq : ℕ → ℝ} (hlin : ∀ s : ι, divSeq (idx s) = lam_true * ((idx s : ℝ) * dt) + c) :
    rosensteinLyapunovEstimate dt idx divSeq = lam_true := by
  let x : ι → ℝ := fun s ↦ (idx s : ℝ) * dt
  let y : ι → ℝ := fun s ↦ divSeq (idx s)
  have hsum : ∑ s : ι, (y s - (c + lam_true * x s)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      simp only [y, x, hlin s]
      ring
  have hle := ProbabilityTheory.olsRSS_le_sum_sq_affine hvar y c lam_true
  have hnonneg := ProbabilityTheory.olsRSS_nonneg x y
  have hrss : ProbabilityTheory.olsRSS x y = ∑ s : ι, (y s - (c + lam_true * x s)) ^ 2 := by
    linarith
  exact ((ProbabilityTheory.olsRSS_eq_sum_sq_affine_iff hvar y c lam_true).mp hrss).2.symm

/-- Exact affine recovery under explicit nonzero sampling interval `dt ≠ 0` and two distinct lag
indices `idx s₁ ≠ idx s₂`. -/
theorem rosensteinLyapunovEstimate_exact_linear_of_ne {ι : Type*} [Fintype ι]
    {dt lam_true c : ℝ} (hdt : dt ≠ 0) {idx : ι → ℕ} {s₁ s₂ : ι} (hne : idx s₁ ≠ idx s₂)
    {divSeq : ℕ → ℝ} (hlin : ∀ s : ι, divSeq (idx s) = lam_true * ((idx s : ℝ) * dt) + c) :
    rosensteinLyapunovEstimate dt idx divSeq = lam_true := by
  have hvar : 0 < ProbabilityTheory.sampleVariance (fun s ↦ (idx s : ℝ) * dt) := by
    rw [ProbabilityTheory.sampleVariance_pos_iff]
    refine ⟨s₁, s₂, ?_⟩
    intro h
    exact hne (Nat.cast_injective (mul_right_cancel₀ hdt h))
  exact rosensteinLyapunovEstimate_exact_linear hvar hlin

/-- Exact form of `rosensteinDivergence` under exponential neighbor divergence
$\mathrm{distAt}(i, j) = d_{0,i} \exp(\lambda_{\mathrm{true}} j \Delta t)$. -/
theorem rosensteinDivergence_of_exp {M : ℕ} (hM : 0 < M) {dt : ℝ} (hdt : dt ≠ 0)
    (lam_true : ℝ) {d₀ : Fin M → ℝ} (hd₀ : ∀ i, 0 < d₀ i) {distAt : Fin M → ℕ → ℝ}
    (hdist : ∀ i j, distAt i j = d₀ i * Real.exp (lam_true * (j : ℝ) * dt)) (j : ℕ) :
    rosensteinDivergence M dt distAt j =
      ((M : ℝ) * dt)⁻¹ * (∑ i : Fin M, Real.log (d₀ i)) + lam_true * (j : ℝ) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hlog : ∀ i : Fin M, Real.log (distAt i j) = Real.log (d₀ i) + lam_true * (j : ℝ) * dt :=
    fun i ↦ by
      rw [hdist i j, Real.log_mul (hd₀ i).ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [rosensteinDivergence_apply]
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_add]
  congr 1
  have hMdt : (M : ℝ) * dt ≠ 0 := mul_ne_zero hM' hdt
  field_simp

/-- Under exact exponential divergence with `dt ≠ 0`, regressing `rosensteinDivergence M dt`
against elapsed time `(idx s : ℝ) * dt` yields `lam_true / dt`, and equals `lam_true` when
`dt = 1`. -/
theorem rosensteinLyapunovEstimate_of_exp {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {dt : ℝ} (hdt : dt ≠ 0) (lam_true : ℝ) {d₀ : Fin M → ℝ} (hd₀ : ∀ i, 0 < d₀ i)
    {distAt : Fin M → ℕ → ℝ}
    (hdist : ∀ i j, distAt i j = d₀ i * Real.exp (lam_true * (j : ℝ) * dt))
    {idx : ι → ℕ} {s₁ s₂ : ι} (hne : idx s₁ ≠ idx s₂) :
    rosensteinLyapunovEstimate dt idx (rosensteinDivergence M dt distAt) = lam_true / dt := by
  refine rosensteinLyapunovEstimate_exact_linear_of_ne hdt hne (lam_true := lam_true / dt)
    (c := ((M : ℝ) * dt)⁻¹ * ∑ i : Fin M, Real.log (d₀ i)) fun s ↦ ?_
  rw [rosensteinDivergence_of_exp hM hdt lam_true hd₀ hdist]
  field_simp
  ring

/-- Regressing `rosensteinDivergence M dt` against discrete step index `idx s` (`dt := 1` in the
regressor) recovers `lam_true` identically for every nonzero sampling interval `dt`. -/
theorem rosensteinLyapunovEstimate_one_of_exp {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {dt : ℝ} (hdt : dt ≠ 0) (lam_true : ℝ) {d₀ : Fin M → ℝ} (hd₀ : ∀ i, 0 < d₀ i)
    {distAt : Fin M → ℕ → ℝ}
    (hdist : ∀ i j, distAt i j = d₀ i * Real.exp (lam_true * (j : ℝ) * dt))
    {idx : ι → ℕ} {s₁ s₂ : ι} (hne : idx s₁ ≠ idx s₂) :
    rosensteinLyapunovEstimate 1 idx (rosensteinDivergence M dt distAt) = lam_true := by
  refine rosensteinLyapunovEstimate_exact_linear_of_ne one_ne_zero hne (lam_true := lam_true)
    (c := ((M : ℝ) * dt)⁻¹ * ∑ i : Fin M, Real.log (d₀ i)) fun s ↦ ?_
  rw [rosensteinDivergence_of_exp hM hdt lam_true hd₀ hdist, mul_one, add_comm]

/-- Omitting the extra `1 / dt` divisor in the average log-divergence formula
(`rosensteinDivergence M 1 distAt`) and regressing against elapsed time `(idx s : ℝ) * dt` also
recovers `lam_true` identically for every `dt ≠ 0`. -/
theorem rosensteinLyapunovEstimate_unscaled_of_exp {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {dt : ℝ} (hdt : dt ≠ 0) (lam_true : ℝ) {d₀ : Fin M → ℝ} (hd₀ : ∀ i, 0 < d₀ i)
    {distAt : Fin M → ℕ → ℝ}
    (hdist : ∀ i j, distAt i j = d₀ i * Real.exp (lam_true * (j : ℝ) * dt))
    {idx : ι → ℕ} {s₁ s₂ : ι} (hne : idx s₁ ≠ idx s₂) :
    rosensteinLyapunovEstimate dt idx (rosensteinDivergence M 1 distAt) = lam_true := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine rosensteinLyapunovEstimate_exact_linear_of_ne hdt hne (lam_true := lam_true)
    (c := (M : ℝ)⁻¹ * ∑ i : Fin M, Real.log (d₀ i)) fun s ↦ ?_
  have hdist' : ∀ i j, distAt i j = d₀ i * Real.exp ((lam_true * dt) * (j : ℝ) * 1) := by
    intro i j
    rw [hdist i j]
    congr 2
    ring
  rw [rosensteinDivergence_of_exp hM one_ne_zero (lam_true * dt) hd₀ hdist', mul_one, add_comm]
  congr 1
  ring

/-! ### Gradient Ascent for Differentiable Decision Utilities -/

/-- One gradient ascent step $a^{(t+1)} = a^{(t)} + \eta \nabla_a u(\hat{\mathbf{x}}, a^{(t)})$
for continuous action spaces and differentiable decision utilities. -/
@[nolint defsWithUnderscore]
def gradientAscentStep {d : ℕ} (eta : ℝ) (grad_a : (Fin d → ℝ) → Fin d → ℝ)
    (a : Fin d → ℝ) : Fin d → ℝ :=
  a + eta • grad_a a

theorem gradientAscentStep_def {d : ℕ} (eta : ℝ) (grad_a : (Fin d → ℝ) → Fin d → ℝ)
    (a : Fin d → ℝ) :
    gradientAscentStep eta grad_a a = a + eta • grad_a a := by
  rfl

@[simp, grind =]
theorem gradientAscentStep_apply {d : ℕ} (eta : ℝ) (grad_a : (Fin d → ℝ) → Fin d → ℝ)
    (a : Fin d → ℝ) (i : Fin d) :
    gradientAscentStep eta grad_a a i = a i + eta * grad_a a i := by
  rfl

/-- Fixed-point characterization: for any nonzero learning rate `eta ≠ 0`, `a` is a fixed point
of `gradientAscentStep eta grad_a` if and only if `grad_a a = 0`. -/
theorem gradientAscentStep_fixed_point_iff {d : ℕ} {eta : ℝ} (heta : eta ≠ 0)
    (grad_a : (Fin d → ℝ) → Fin d → ℝ) (a : Fin d → ℝ) :
    gradientAscentStep eta grad_a a = a ↔ grad_a a = 0 := by
  rw [gradientAscentStep_def, add_eq_left, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left heta, fun h ↦ Or.inr h⟩

/-- Directional inner-product identity for `gradientAscentStep`: the step displacement aligns with
`grad_a a` with inner product $\eta \|\nabla_a\|_2^2$. -/
theorem gradientAscentStep_dotProduct {d : ℕ} (eta : ℝ) (grad_a : (Fin d → ℝ) → Fin d → ℝ)
    (a : Fin d → ℝ) :
    grad_a a ⬝ᵥ (gradientAscentStep eta grad_a a - a) = eta * ∑ i : Fin d, grad_a a i ^ 2 := by
  rw [gradientAscentStep_def, add_sub_cancel_left, dotProduct_smul, smul_eq_mul, dotProduct]
  simp_rw [sq]

/-- First-order optimality link: any unconstrained global maximizer `a_star` of a differentiable
utility `U` whose directional derivatives agree with `grad_a a_star ⬝ᵥ v` is a fixed point of
`gradientAscentStep`. -/
theorem gradientAscentStep_fixed_point_of_isMaxOn {d : ℕ} (eta : ℝ)
    {U : (Fin d → ℝ) → ℝ} {grad_a : (Fin d → ℝ) → Fin d → ℝ} {a_star : Fin d → ℝ}
    (hmax : IsMaxOn U Set.univ a_star)
    (hderiv : ∀ v : Fin d → ℝ,
      HasDerivAt (fun t : ℝ ↦ U (a_star + t • v)) (grad_a a_star ⬝ᵥ v) 0) :
    gradientAscentStep eta grad_a a_star = a_star := by
  have hloc : IsLocalMax (fun t : ℝ ↦ U (a_star + t • grad_a a_star)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa using hmax (Set.mem_univ (a_star + t • grad_a a_star))
  have hzero : grad_a a_star ⬝ᵥ grad_a a_star = 0 :=
    hloc.hasDerivAt_eq_zero (hderiv (grad_a a_star))
  have hsum : ∑ i : Fin d, grad_a a_star i ^ 2 = 0 := by
    simpa [dotProduct, sq] using hzero
  have hgrad0 : grad_a a_star = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (grad_a a_star j)).mp
      hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  rw [gradientAscentStep_def, hgrad0, smul_zero, add_zero]

/-! ### Non-Vacuous Benchmark Witnesses -/

/-- Concrete `2`-neuron leaky reservoir witness verifying spectral-radius rescaling, eigenvector
preservation, unit-cube invariance, and Echo State Property convergence with rate `4 / 5`. -/
theorem reservoir_esp_contraction_witness :
    let W_tilde : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    let W_res := scaleSpectralRadius (3 / 5) (3 / 2) W_tilde
    let W_in : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 2; -(1 / 2)]
    let b : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
    let x : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let r₁ : Fin 2 → ℝ := ![1, -(1 / 2)]
    let r₂ : Fin 2 → ℝ := ![-(1 / 2), 1]
    W_res *ᵥ ![1, 1] = (3 / 5 : ℝ) • ![1, 1] ∧
      (∀ i, ∑ j : Fin 2, |W_res i j| ≤ 3 / 5) ∧
      (∀ t i, |reservoirTrajectory (1 / 2) W_res W_in b r₁ x t i| ≤ 1) ∧
      (∀ t i, |reservoirTrajectory (1 / 2) W_res W_in b r₁ x t i -
        reservoirTrajectory (1 / 2) W_res W_in b r₂ x t i| ≤ (4 / 5) ^ t * ‖r₁ - r₂‖) ∧
      Filter.Tendsto
        (fun t ↦ ‖reservoirTrajectory (1 / 2) W_res W_in b r₁ x t -
          reservoirTrajectory (1 / 2) W_res W_in b r₂ x t‖)
        Filter.atTop (𝓝 0) := by
  intro W_tilde W_res W_in b x r₁ r₂
  have heig_tilde : W_tilde *ᵥ ![1, 1] = (3 / 2 : ℝ) • ![1, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W_tilde] <;> norm_num
  have heig : W_res *ᵥ ![1, 1] = (3 / 5 : ℝ) • ![1, 1] :=
    scaleSpectralRadius_eigenvector heig_tilde (by norm_num)
  have hrow_tilde : ∀ i : Fin 2, ∑ j : Fin 2, |W_tilde i j| ≤ 3 / 2 := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_two, W_tilde] <;> norm_num
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |W_res i j| ≤ 3 / 5 := by
    intro i
    have hs := scaleSpectralRadius_rowSum (rho := 3 / 5) (lam₁ := 3 / 2)
      (by norm_num) (by norm_num) hrow_tilde i
    exact hs.trans_eq (by norm_num)
  have hr₁ : ∀ i : Fin 2, |r₁ i| ≤ 1 := fun i ↦ by fin_cases i <;> simp [r₁]; norm_num
  have hrate : (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * (3 / 5 : ℝ) = 4 / 5 := by norm_num
  refine ⟨heig, hrow,
    reservoirTrajectory_bound_one (alpha := 1 / 2) (by norm_num) (by norm_num) W_res W_in b hr₁ x,
    fun t i ↦ ?_, ?_⟩
  · simpa only [hrate] using reservoirTrajectory_contraction (alpha := 1 / 2)
      (by norm_num) (by norm_num) hrow W_in b r₁ r₂ x t i
  · exact reservoirTrajectory_tendsto_zero (by norm_num) (by norm_num) hrow
      (by norm_num) W_in b r₁ r₂ x

/-- Concrete rank-deficient readout witness at `paperRidgeLambda = 1e-6`, verifying positive
definiteness of the regularized Gram matrix, normal equations, and unique columnwise optimality. -/
theorem reservoirReadout_paperRidgeLambda_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 2, 4]
    (ProbabilityTheory.ridgeMatrix R paperRidgeLambda).PosDef ∧
      ProbabilityTheory.ridgeMatrix R paperRidgeLambda *
        reservoirReadout R Y paperRidgeLambda = Rᵀ * Y ∧
      ∀ m : Fin 2, ∀ w : Fin 2 → ℝ,
        IsMinOn (ProbabilityTheory.ridgeObjective R (fun t ↦ Y t m) paperRidgeLambda)
          Set.univ w ↔ w = fun j ↦ reservoirReadout R Y paperRidgeLambda j m :=
  ⟨reservoirReadout_posDef _ paperRidgeLambda_pos,
    reservoirReadout_normalEq _ _ paperRidgeLambda_pos,
    fun m w ↦ reservoirReadout_col_unique_min _ _ paperRidgeLambda_pos m w⟩

/-- Concrete adaptive threshold witness over a `Fin 4` model pool showing strict partial
inclusion at `k = 0` (`card = 2`) alongside the exponential growth envelope for `gamma = 1 / 10`.
-/
theorem adaptiveThreshold_witness :
    let S : Finset (Fin 4) := Finset.univ
    let hS : S.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let L : Fin 4 → ℝ := ![1, 2, 5, 9]
    let Delta := lossRange L S hS
    Delta = 8 ∧
      adaptiveThreshold (1 / 4) (1 / 2) (1 / 10) Delta 0 = 3 ∧
      (rashomonFinset L S (adaptiveThreshold (1 / 4) (1 / 2) (1 / 10) Delta 0)).card = 2 ∧
      ∀ k : ℕ, adaptiveThreshold (1 / 4) (1 / 2) (1 / 10) Delta k ≤
        3 * Real.exp ((1 / 10 : ℝ) * k) := by
  intro S hS L Delta
  have hmax : (S.image L).max' (hS.image L) = 9 := by
    refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem L (Finset.mem_univ 3)))
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    fin_cases i <;> norm_num [L]
  have hmin : (S.image L).min' (hS.image L) = 1 := by
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem L (Finset.mem_univ 0))) ?_
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    fin_cases i <;> norm_num [L]
  have hDelta : Delta = 8 := by dsimp [Delta, lossRange]; rw [hmax, hmin]; norm_num
  have hthresh0 : adaptiveThreshold (1 / 4) (1 / 2) (1 / 10) Delta 0 = 3 := by
    rw [adaptiveThreshold_def, hDelta]; simp only [Nat.cast_zero, mul_zero, Real.exp_zero]; norm_num
  have hopt : optimalLoss L (S : Set (Fin 4)) = 1 := by
    rw [optimalLoss_eq_min_of_finset L hS, hmin]
  have hset : rashomonFinset L S 3 = {0, 1} := by
    ext i; rw [mem_rashomonFinset, hopt]; fin_cases i <;> simp [S, L] <;> norm_num
  have hcard : (rashomonFinset L S (adaptiveThreshold (1 / 4) (1 / 2) (1 / 10) Delta 0)).card =
      2 := by
    rw [hthresh0, hset]; decide
  refine ⟨hDelta, hthresh0, hcard, fun k ↦ ?_⟩
  have hle := adaptiveThreshold_le_mul_exp (alpha := 1 / 4) (beta := 1 / 2) (gamma := 1 / 10)
    (Delta := Delta) (by rw [hDelta]; norm_num) (by norm_num) k
  have hcoef : (1 / 4 : ℝ) * Delta * (1 + 1 / 2) = 3 := by rw [hDelta]; norm_num
  rwa [hcoef] at hle

/-- Concrete Rosenstein witness validating Theiler separation, exact logarithmic divergence
under exponential growth `lam_true = 2` with `dt = 1 / 2`, and exact Lyapunov recovery. -/
theorem rosenstein_fin_three_witness :
    let distAt : Fin 2 → ℕ → ℝ := fun _ j ↦ Real.exp (2 * (j : ℝ) * (1 / 2))
    let idx : Fin 3 → ℕ := ![1, 2, 3]
    theilerPairValid 1 0 11 ∧
      ¬ theilerPairValid 1 0 10 ∧
      rosensteinLyapunovEstimate 1 idx (rosensteinDivergence 2 (1 / 2) distAt) = 2 ∧
      rosensteinLyapunovEstimate (1 / 2) idx (rosensteinDivergence 2 (1 / 2) distAt) = 4 := by
  intro distAt idx
  have hth1 : theilerPairValid 1 0 11 := by simp [theilerPairValid]
  have hth0 : ¬ theilerPairValid 1 0 10 := by simp [theilerPairValid]
  have hne : idx 0 ≠ idx 1 := by decide
  have h1 := rosensteinLyapunovEstimate_one_of_exp (M := 2) (by norm_num)
    (dt := 1 / 2) (by norm_num) (lam_true := 2) (d₀ := fun _ ↦ 1) (fun _ ↦ by norm_num)
    (fun _ j ↦ (one_mul _).symm) hne
  have hhalf := rosensteinLyapunovEstimate_of_exp (M := 2) (by norm_num)
    (dt := 1 / 2) (by norm_num) (lam_true := 2) (d₀ := fun _ ↦ 1) (fun _ ↦ by norm_num)
    (fun _ j ↦ (one_mul _).symm) hne
  norm_num at hhalf
  exact ⟨hth1, hth0, h1, hhalf⟩

end Papers.arxiv_2605_05218

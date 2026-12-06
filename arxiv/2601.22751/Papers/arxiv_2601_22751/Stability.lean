module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks",
   arXiv:2601.22751 (v1), https://arxiv.org/abs/2601.22751. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2601_22751.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Stability Quantities, Gram Matrices, and Two-Interval Curvature for Müntz-Szász Networks

This module formalizes the stability quantities, power and log-power Gram matrices, exact
empirical-loss score and Gauss-Newton Hessian derivatives, and two-interval well-spread curvature
lower bounds of Gnankan Landry Regis N'guessan and Bum Jun Kim, *Discovering Scaling Exponents
with Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`), under standard Lean axioms.

Stochastic noise concentration, repaired M-estimator and nonlinear local-minimizer stability bounds,
and sharpness counterexamples are proved in `StabilityBounds.lean` and `StabilitySharpness.lean`.

## Main declarations

* `Papers.arxiv_2601_22751.minExponentSeparation`,
  `Papers.arxiv_2601_22751.minAbsCoeff`,
  `Papers.arxiv_2601_22751.permMaxExponentError`: exponent separation $\Delta$, minimum
  coefficient magnitude $c_{\min}$, and permutation-invariant maximum exponent error.
* `Papers.arxiv_2601_22751.powerGramMatrix`,
  `Papers.arxiv_2601_22751.posSemidef_powerGramMatrix`,
  `Papers.arxiv_2601_22751.posDef_powerGramMatrix_two`,
  `Papers.arxiv_2601_22751.det_powerGramMatrix_two_tendsto_zero`: power-law Gram matrix,
  positive definiteness for distinct exponents on two distinct positive nodes, and Rayleigh-limit
  determinant degeneracy as $\alpha_2 \to \alpha_1$.
* `Papers.arxiv_2601_22751.logPowerBasisVec`,
  `Papers.arxiv_2601_22751.logPowerGramMatrix`,
  `Papers.arxiv_2601_22751.gaussNewtonExponentHessian`,
  `Papers.arxiv_2601_22751.empiricalExponentScore`: sensitivity basis $\phi_i$, Gram matrix
  $\widetilde{G}$, Gauss-Newton exponent Hessian $H_{\mu\mu}$, and score vector $g$.
* `Papers.arxiv_2601_22751.hasDerivAt_msnEmpiricalLoss_mu_at_true`,
  `Papers.arxiv_2601_22751.hasDerivAt_deriv_msnEmpiricalLoss_mu_noiseless`: exact first partial
  derivative at $(\alpha, c^*)$ and exact noiseless second partial derivative matching
  `gaussNewtonExponentHessian`.
* `Papers.arxiv_2601_22751.IsTwoIntervalWellSpread`,
  `Papers.arxiv_2601_22751.two_exponent_logPowerGram_lower_bound`,
  `Papers.arxiv_2601_22751.posDef_logPowerGramMatrix_two`,
  `Papers.arxiv_2601_22751.posDef_gaussNewtonExponentHessian_two`: uniform $\Omega(\Delta^2)$
  quadratic lower bound and positive definiteness on two-interval well-spread sampling grids.

## Source correspondence

* `msn_pinn_arxiv.tex`, Theorem 4.5 (lines 575–586), Remark 4.6
  (lines 589–592), and Appendix D (lines 880–924): stability quantities,
  exact empirical-loss score and Gauss-Newton Hessian, and two-interval curvature lower bound.
* `msn_pinn_arxiv.tex`, Appendix I.6, Rayleigh Limit discussion (lines 1214–1224):
  `powerGramMatrix`, `posDef_powerGramMatrix_two`, `det_powerGramMatrix_two_tendsto_zero`.

## Formalization Notes

None in this module; see `StabilityBounds.lean`, `StabilitySharpness.lean`, and
`README.md#formalization-notes` for the stochastic-noise and three-exponent curvature notes.
-/

public section

namespace Papers.arxiv_2601_22751

open Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Core Stability Quantities and Power / Log-Power Gram Matrices -/

section CoreQuantities

/-- Minimum pairwise separation $\Delta = \min_{j \neq k} |\alpha_j - \alpha_k|$ among $K \ge 2$
real exponents. -/
@[nolint defsWithUnderscore]
noncomputable def minExponentSeparation {K : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin K)).offDiag.inf'
    (⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun h ↦ by simpa using congrArg Fin.val h⟩⟩)
    fun p ↦ |α p.1 - α p.2|

/-- Definitional expansion of `minExponentSeparation`. -/
theorem minExponentSeparation_def {K : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ) :
    minExponentSeparation hK α =
      (Finset.univ : Finset (Fin K)).offDiag.inf'
        (⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            fun h ↦ by simpa using congrArg Fin.val h⟩⟩)
        (fun p ↦ |α p.1 - α p.2|) := by
  rfl

/-- Every distinct pair of indices has exponent distance at least `minExponentSeparation`. -/
theorem minExponentSeparation_le {K : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ) {j k : Fin K}
    (hjk : j ≠ k) : minExponentSeparation hK α ≤ |α j - α k| := by
  unfold minExponentSeparation
  exact Finset.inf'_le (f := fun p : Fin K × Fin K ↦ |α p.1 - α p.2|)
    (b := (j, k)) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩)

/-- Nonnegativity of `minExponentSeparation`. -/
theorem minExponentSeparation_nonneg {K : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ) :
    0 ≤ minExponentSeparation hK α := by
  unfold minExponentSeparation
  exact Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _

/-- Strictly positive minimum separation is equivalent to injectivity of the exponent vector. -/
theorem minExponentSeparation_pos_iff {K : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ) :
    0 < minExponentSeparation hK α ↔ Function.Injective α := by
  unfold minExponentSeparation
  refine (Finset.lt_inf'_iff _).trans ⟨?_, ?_⟩
  · intro h j k hjk
    by_contra hne
    have hpos : 0 < |α j - α k| :=
      h (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hne⟩)
    simp [hjk] at hpos
  · intro hinj p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hne (hinj heq))

/-- Closed form $|\alpha_0 - \alpha_1|$ for `minExponentSeparation` when $K = 2$. -/
theorem minExponentSeparation_fin_two (α : Fin 2 → ℝ) :
    minExponentSeparation (le_refl 2) α = |α 0 - α 1| := by
  refine le_antisymm (minExponentSeparation_le (le_refl 2) α (by decide)) ?_
  unfold minExponentSeparation
  refine Finset.le_inf' _ _ ?_
  rintro ⟨j, k⟩ hp
  have hne : j ≠ k := (Finset.mem_offDiag.mp hp).2.2
  fin_cases j <;> fin_cases k <;> simp_all [abs_sub_comm]

/-- Minimum coefficient magnitude $c_{\min} = \min_k |c_k^*|$ for a nonempty coefficient vector. -/
@[nolint defsWithUnderscore]
noncomputable def minAbsCoeff {K : ℕ} [NeZero K] (cStar : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ |cStar k|

/-- Definitional expansion of `minAbsCoeff`. -/
theorem minAbsCoeff_def {K : ℕ} [NeZero K] (cStar : Fin K → ℝ) :
    minAbsCoeff cStar = Finset.univ.inf' Finset.univ_nonempty fun k ↦ |cStar k| := by
  rfl

/-- Every coordinate magnitude $|c_k^*|$ is bounded below by `minAbsCoeff cStar`. -/
theorem minAbsCoeff_le {K : ℕ} [NeZero K] (cStar : Fin K → ℝ) (k : Fin K) :
    minAbsCoeff cStar ≤ |cStar k| :=
  Finset.inf'_le (fun j ↦ |cStar j|) (Finset.mem_univ k)

/-- Nonnegativity of `minAbsCoeff`. -/
theorem minAbsCoeff_nonneg {K : ℕ} [NeZero K] (cStar : Fin K → ℝ) :
    0 ≤ minAbsCoeff cStar := by
  rw [minAbsCoeff_def, Finset.le_inf'_iff]
  intro k _
  exact abs_nonneg _

/-- Positivity of `minAbsCoeff cStar` is equivalent to all coordinates of `cStar` being nonzero. -/
theorem minAbsCoeff_pos_iff {K : ℕ} [NeZero K] (cStar : Fin K → ℝ) :
    0 < minAbsCoeff cStar ↔ ∀ k, cStar k ≠ 0 := by
  rw [minAbsCoeff_def, Finset.lt_inf'_iff]
  simp [abs_pos]

/-- Permutation-invariant maximum exponent estimation error
$\min_{\pi \in S_K} \max_{k} |\hat{\mu}_k - \alpha_{\pi(k)}|$. -/
@[nolint defsWithUnderscore]
noncomputable def permMaxExponentError {K : ℕ} [NeZero K] (μHat α : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin K) ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ |μHat k - α (π k)|

/-- Definitional expansion of `permMaxExponentError`. -/
theorem permMaxExponentError_def {K : ℕ} [NeZero K] (μHat α : Fin K → ℝ) :
    permMaxExponentError μHat α =
      Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin K) ↦
        Finset.univ.sup' Finset.univ_nonempty fun k ↦ |μHat k - α (π k)| := by
  rfl

/-- Nonnegativity of `permMaxExponentError`. -/
theorem permMaxExponentError_nonneg {K : ℕ} [NeZero K] (μHat α : Fin K → ℝ) :
    0 ≤ permMaxExponentError μHat α := by
  rw [permMaxExponentError_def, Finset.le_inf'_iff]
  intro π _
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun k ↦ |μHat k - α (π k)|) (Finset.mem_univ 0))

/-- Coordinatewise proximity $|\hat{\mu}_k - \alpha_k| \le B$ bounds `permMaxExponentError` via
the identity permutation. -/
theorem permMaxExponentError_le_of_forall {K : ℕ} [NeZero K] {μHat α : Fin K → ℝ} {B : ℝ}
    (hB : ∀ k, |μHat k - α k| ≤ B) : permMaxExponentError μHat α ≤ B := by
  rw [permMaxExponentError_def]
  refine le_trans (Finset.inf'_le
    (fun π : Equiv.Perm (Fin K) ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ |μHat k - α (π k)|)
    (Finset.mem_univ (1 : Equiv.Perm (Fin K)))) ?_
  rw [Finset.sup'_le_iff]
  intro k _
  simpa using hB k

/-- Empirical power-law Gram matrix $G_{jk} = \frac{1}{N} \sum_{i=1}^N x_i^{\alpha_j + \alpha_k}$.
When $N = 0$, real division totalizes entries to $0$; meaningful averages use `0 < N`. -/
@[nolint defsWithUnderscore]
noncomputable def powerGramMatrix {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦ (∑ i : Fin N, x i ^ (α j + α k)) / (N : ℝ)

/-- Definitional expansion of `powerGramMatrix`. -/
theorem powerGramMatrix_def {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) :
    powerGramMatrix x α =
      Matrix.of fun j k ↦ (∑ i : Fin N, x i ^ (α j + α k)) / (N : ℝ) := by
  rfl

@[simp]
theorem powerGramMatrix_apply {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) (j k : Fin K) :
    powerGramMatrix x α j k = (∑ i : Fin N, x i ^ (α j + α k)) / (N : ℝ) := by
  rfl

/-- Quadratic form identity $v^\top G v = \frac{1}{N} \sum_{i=1}^N (\sum_k v_k x_i^{\alpha_k})^2$
for `powerGramMatrix` on positive sampling nodes. -/
theorem powerGramMatrix_quadForm {N K : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    (α : Fin K → ℝ) (v : Fin K → ℝ) :
    star v ⬝ᵥ (powerGramMatrix x α *ᵥ v) =
      (∑ i : Fin N, (∑ k : Fin K, v k * x i ^ α k) ^ 2) / (N : ℝ) := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, powerGramMatrix_apply]
  trans (∑ j : Fin K, ∑ k : Fin K, ∑ i : Fin N,
      (v j * x i ^ α j) * (v k * x i ^ α k)) / (N : ℝ)
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : v j * (((∑ i : Fin N, x i ^ (α j + α k)) / (N : ℝ)) * v k) =
        ((v j * v k) * ∑ i : Fin N, x i ^ (α j + α k)) / (N : ℝ) := by ring
    rw [hmul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_add (hx i)]
    ring
  · congr 1
    calc
      ∑ j : Fin K, ∑ k : Fin K, ∑ i : Fin N, (v j * x i ^ α j) * (v k * x i ^ α k)
          = ∑ j : Fin K, ∑ i : Fin N, ∑ k : Fin K,
              (v j * x i ^ α j) * (v k * x i ^ α k) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin K, ∑ k : Fin K,
            (v j * x i ^ α j) * (v k * x i ^ α k) := Finset.sum_comm
      _ = ∑ i : Fin N, (∑ k : Fin K, v k * x i ^ α k) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Finset.sum_mul_sum]

/-- On positive nodes, `powerGramMatrix` is positive semidefinite. -/
theorem posSemidef_powerGramMatrix {N K : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    (α : Fin K → ℝ) : (powerGramMatrix x α).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext j k
    simp [Matrix.conjTranspose_apply, powerGramMatrix_apply, add_comm]
  · rw [powerGramMatrix_quadForm hx]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- For two distinct exponents on a positive sample containing at least two distinct nodes,
`powerGramMatrix` is strictly positive definite. -/
theorem posDef_powerGramMatrix_two {N : ℕ} {x : Fin N → ℝ} {α : Fin 2 → ℝ}
    (hx : ∀ i, 0 < x i) (hα : α 0 ≠ α 1) (hpt : ∃ i₁ i₂ : Fin N, x i₁ ≠ x i₂) :
    (powerGramMatrix x α).PosDef := by
  rcases hpt with ⟨i₁, i₂, hne⟩
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i₁)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_powerGramMatrix hx α).isHermitian, fun v hv ↦ ?_⟩
  rw [powerGramMatrix_quadForm hx]
  refine div_pos ?_ hNpos
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ hv ?_
  have hterm : ∀ i : Fin N, ∑ k : Fin 2, v k * x i ^ α k = 0 := fun i ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero.symm
      i (Finset.mem_univ i))
  have hratio : ∀ i : Fin N, v 0 + v 1 * x i ^ (α 1 - α 0) = 0 := fun i ↦ by
    have h0 := hterm i
    rw [Fin.sum_univ_two] at h0
    have hpow : x i ^ α 1 = x i ^ α 0 * x i ^ (α 1 - α 0) := by
      rw [← Real.rpow_add (hx i), add_sub_cancel]
    have hpos : 0 < x i ^ α 0 := Real.rpow_pos_of_pos (hx i) _
    have hmul : x i ^ α 0 * (v 0 + v 1 * x i ^ (α 1 - α 0)) = 0 := by
      rw [mul_add, ← mul_assoc, mul_comm (x i ^ α 0) (v 0), mul_comm (x i ^ α 0) (v 1),
        mul_assoc (v 1), ← hpow]
      exact h0
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  have hdiff : v 1 * (x i₁ ^ (α 1 - α 0) - x i₂ ^ (α 1 - α 0)) = 0 := by
    linarith [hratio i₁, hratio i₂]
  have hpowNe : x i₁ ^ (α 1 - α 0) ≠ x i₂ ^ (α 1 - α 0) := by
    intro heq
    have hlog := congrArg Real.log heq
    rw [Real.log_rpow (hx i₁), Real.log_rpow (hx i₂)] at hlog
    have hlogEq : Real.log (x i₁) = Real.log (x i₂) :=
      mul_left_cancel₀ (sub_ne_zero.mpr hα.symm) hlog
    exact hne (Real.log_injOn_pos (hx i₁) (hx i₂) hlogEq)
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hpowNe)
  have hv0 : v 0 = 0 := by
    have := hratio i₁
    rw [hv1, zero_mul, add_zero] at this
    exact this
  ext k
  fin_cases k <;> simp [hv0, hv1]

private lemma continuous_sum_fin {N : ℕ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ i : Fin N, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ ∑ i : Fin N, f i t) := by
  classical
  suffices ∀ s : Finset (Fin N), Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

/-- Rayleigh-limit degeneracy: as $\alpha_2 \to \alpha_1$, the determinant of the $2 \times 2$
power-law Gram matrix converges to $0$. -/
theorem det_powerGramMatrix_two_tendsto_zero {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 < x i)
    (α₁ : ℝ) :
    Tendsto (fun α₂ : ℝ ↦ (powerGramMatrix x ![α₁, α₂]).det) (𝓝 α₁) (𝓝 0) := by
  have hcont_entry : ∀ a : ℝ, Continuous fun t : ℝ ↦ (∑ i : Fin N, x i ^ (a + t)) / (N : ℝ) := by
    intro a
    refine Continuous.div_const ?_ _
    refine continuous_sum_fin fun i ↦ ?_
    have hfun : (fun t : ℝ ↦ x i ^ (a + t)) = fun t ↦ Real.exp (Real.log (x i) * (a + t)) := by
      ext t
      exact Real.rpow_def_of_pos (hx i) (a + t)
    rw [hfun]
    fun_prop
  have hcont_diag : Continuous fun t : ℝ ↦ (∑ i : Fin N, x i ^ (t + t)) / (N : ℝ) := by
    refine Continuous.div_const ?_ _
    refine continuous_sum_fin fun i ↦ ?_
    have hfun : (fun t : ℝ ↦ x i ^ (t + t)) = fun t ↦ Real.exp (Real.log (x i) * (t + t)) := by
      ext t
      exact Real.rpow_def_of_pos (hx i) (t + t)
    rw [hfun]
    fun_prop
  have hdet_eq : (fun α₂ : ℝ ↦ (powerGramMatrix x ![α₁, α₂]).det) =
      fun α₂ ↦ ((∑ i : Fin N, x i ^ (α₁ + α₁)) / (N : ℝ)) *
          ((∑ i : Fin N, x i ^ (α₂ + α₂)) / (N : ℝ)) -
        ((∑ i : Fin N, x i ^ (α₁ + α₂)) / (N : ℝ)) *
          ((∑ i : Fin N, x i ^ (α₁ + α₂)) / (N : ℝ)) := by
    ext α₂
    simp [Matrix.det_fin_two, powerGramMatrix_apply, add_comm]
  have hcont : Continuous fun α₂ : ℝ ↦ (powerGramMatrix x ![α₁, α₂]).det := by
    rw [hdet_eq]
    exact (continuous_const.mul hcont_diag).sub ((hcont_entry α₁).mul (hcont_entry α₁))
  exact hcont.tendsto' α₁ 0 (by simp [Matrix.det_fin_two, powerGramMatrix_apply])

/-- Log-power exponent sensitivity vector $\phi(x) \in \mathbb{R}^K$ with coordinates
$\phi_k(x) = x^{\alpha_k} \log x$. -/
@[nolint defsWithUnderscore]
noncomputable def logPowerBasisVec {K : ℕ} (α : Fin K → ℝ) (xi : ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ xi ^ α k * Real.log xi

/-- Definitional expansion of `logPowerBasisVec`. -/
theorem logPowerBasisVec_def {K : ℕ} (α : Fin K → ℝ) (xi : ℝ) :
    logPowerBasisVec α xi = WithLp.toLp 2 fun k ↦ xi ^ α k * Real.log xi := by
  rfl

@[simp]
theorem logPowerBasisVec_apply {K : ℕ} (α : Fin K → ℝ) (xi : ℝ) (k : Fin K) :
    logPowerBasisVec α xi k = xi ^ α k * Real.log xi := by
  rfl

/-- Empirical log-power Gram matrix
$\widetilde{G}_{jk} = \frac{1}{N} \sum_{i=1}^N \phi_j(x_i) \phi_k(x_i)$. -/
@[nolint defsWithUnderscore]
noncomputable def logPowerGramMatrix {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦
    (∑ i : Fin N, logPowerBasisVec α (x i) j * logPowerBasisVec α (x i) k) / (N : ℝ)

/-- Definitional expansion of `logPowerGramMatrix`. -/
theorem logPowerGramMatrix_def {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) :
    logPowerGramMatrix x α = Matrix.of fun j k ↦
      (∑ i : Fin N, logPowerBasisVec α (x i) j * logPowerBasisVec α (x i) k) / (N : ℝ) := by
  rfl

@[simp]
theorem logPowerGramMatrix_apply {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) (j k : Fin K) :
    logPowerGramMatrix x α j k =
      (∑ i : Fin N, logPowerBasisVec α (x i) j * logPowerBasisVec α (x i) k) / (N : ℝ) := by
  rfl

/-- Gauss-Newton exponent Hessian block $H_{\mu\mu} = 2 D \widetilde{G} D$ where
$D = \mathrm{diag}(c^*)$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussNewtonExponentHessian {N K : ℕ} (x : Fin N → ℝ) (α cStar : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦ 2 * cStar j * logPowerGramMatrix x α j k * cStar k

/-- Definitional expansion of `gaussNewtonExponentHessian`. -/
theorem gaussNewtonExponentHessian_def {N K : ℕ} (x : Fin N → ℝ) (α cStar : Fin K → ℝ) :
    gaussNewtonExponentHessian x α cStar =
      Matrix.of fun j k ↦ 2 * cStar j * logPowerGramMatrix x α j k * cStar k := by
  rfl

@[simp]
theorem gaussNewtonExponentHessian_apply {N K : ℕ} (x : Fin N → ℝ) (α cStar : Fin K → ℝ)
    (j k : Fin K) :
    gaussNewtonExponentHessian x α cStar j k =
      2 * cStar j * logPowerGramMatrix x α j k * cStar k := by
  rfl

/-- Empirical exponent score vector $g \in \mathbb{R}^K$ with coordinates
$g_k = -\frac{2}{N} \sum_{i=1}^N \epsilon_i x_i^{\alpha_k} \log x_i$. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalExponentScore {N K : ℕ} (x ε : Fin N → ℝ) (α : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ -(2 / (N : ℝ)) * ∑ i : Fin N, ε i * logPowerBasisVec α (x i) k

/-- Definitional expansion of `empiricalExponentScore`. -/
theorem empiricalExponentScore_def {N K : ℕ} (x ε : Fin N → ℝ) (α : Fin K → ℝ) :
    empiricalExponentScore x ε α =
      WithLp.toLp 2 fun k ↦ -(2 / (N : ℝ)) * ∑ i : Fin N, ε i * logPowerBasisVec α (x i) k := by
  rfl

@[simp]
theorem empiricalExponentScore_apply {N K : ℕ} (x ε : Fin N → ℝ) (α : Fin K → ℝ) (k : Fin K) :
    empiricalExponentScore x ε α k =
      -(2 / (N : ℝ)) * ∑ i : Fin N, ε i * logPowerBasisVec α (x i) k := by
  rfl

/-- Quadratic form identity
$v^\top \widetilde{G} v = \frac{1}{N} \sum_{i=1}^N (\sum_k v_k \phi_k(x_i))^2$
for `logPowerGramMatrix`. -/
theorem logPowerGramMatrix_quadForm {N K : ℕ} (x : Fin N → ℝ) (α v : Fin K → ℝ) :
    ∑ j : Fin K, ∑ k : Fin K, v j * logPowerGramMatrix x α j k * v k =
      (∑ i : Fin N, (∑ k : Fin K, v k * logPowerBasisVec α (x i) k) ^ 2) / (N : ℝ) := by
  simp only [logPowerGramMatrix_apply]
  trans (∑ j : Fin K, ∑ k : Fin K, ∑ i : Fin N,
      (v j * logPowerBasisVec α (x i) j) * (v k * logPowerBasisVec α (x i) k)) / (N : ℝ)
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : v j * ((∑ i : Fin N,
          logPowerBasisVec α (x i) j * logPowerBasisVec α (x i) k) / (N : ℝ)) * v k =
        ((v j * v k) * ∑ i : Fin N,
          logPowerBasisVec α (x i) j * logPowerBasisVec α (x i) k) / (N : ℝ) := by ring
    rw [hmul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    calc
      ∑ j : Fin K, ∑ k : Fin K, ∑ i : Fin N,
            (v j * logPowerBasisVec α (x i) j) * (v k * logPowerBasisVec α (x i) k)
          = ∑ j : Fin K, ∑ i : Fin N, ∑ k : Fin K,
              (v j * logPowerBasisVec α (x i) j) * (v k * logPowerBasisVec α (x i) k) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin K, ∑ k : Fin K,
            (v j * logPowerBasisVec α (x i) j) * (v k * logPowerBasisVec α (x i) k) :=
          Finset.sum_comm
      _ = ∑ i : Fin N, (∑ k : Fin K, v k * logPowerBasisVec α (x i) k) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Finset.sum_mul_sum]

end CoreQuantities

/-! ### 2. Exact Empirical-Loss Score and Gauss-Newton Hessian Derivatives -/

section EmpiricalDerivatives

private lemma hasDerivAt_const_rpow_id {xi : ℝ} (hxi : 0 < xi) (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ xi ^ t) (xi ^ p * Real.log xi) p :=
  ((hasDerivAt_id p).const_rpow hxi).congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_msnAnsatz_mu {K : ℕ} (μ c : Fin K → ℝ) (k : Fin K) {xi : ℝ}
    (hxi : 0 < xi) :
    HasDerivAt (fun t : ℝ ↦ msnAnsatz (Function.update μ k t) c xi)
      (c k * (xi ^ μ k * Real.log xi)) (μ k) := by
  have hfun : (fun t : ℝ ↦ msnAnsatz (Function.update μ k t) c xi) =
      fun t ↦ ∑ j : Fin K, c j * xi ^ Function.update μ k t j := by
    ext t
    simp [msnAnsatz_apply]
  rw [hfun]
  have hterm : ∀ j : Fin K, HasDerivAt (fun t : ℝ ↦ c j * xi ^ Function.update μ k t j)
      (if j = k then c k * (xi ^ μ k * Real.log xi) else 0) (μ k) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      exact (hasDerivAt_const_rpow_id hxi (μ j)).const_mul (c j)
    · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
      exact hasDerivAt_const (μ k) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  simpa using hsum

/-- Exact coordinate partial derivative of `μ ↦ msnEmpiricalLoss x y μ cStar` at an arbitrary
exponent vector `μ` on positive sampling nodes. -/
theorem hasDerivAt_msnEmpiricalLoss_mu {N K : ℕ} {x y : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    (μ cStar : Fin K → ℝ) (k : Fin K) :
    HasDerivAt (fun t : ℝ ↦ msnEmpiricalLoss x y (Function.update μ k t) cStar)
      (-(2 / (N : ℝ)) * ∑ i : Fin N,
        (y i - msnAnsatz μ cStar (x i)) * (cStar k * logPowerBasisVec μ (x i) k)) (μ k) := by
  have hfun : (fun t : ℝ ↦ msnEmpiricalLoss x y (Function.update μ k t) cStar) =
      fun t ↦ (∑ i : Fin N, (y i - msnAnsatz (Function.update μ k t) cStar (x i)) ^ 2) /
        (N : ℝ) := by
    ext t
    simp [msnEmpiricalLoss_eq_sum]
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin N, (y i - msnAnsatz (Function.update μ k t) cStar (x i)) ^ 2)
      (∑ i : Fin N,
        2 * (y i - msnAnsatz μ cStar (x i)) * (-(cStar k * (x i ^ μ k * Real.log (x i)))))
      (μ k) := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hsub : HasDerivAt (fun t : ℝ ↦ y i - msnAnsatz (Function.update μ k t) cStar (x i))
        (-(cStar k * (x i ^ μ k * Real.log (x i)))) (μ k) := by
      exact ((hasDerivAt_const (μ k) (y i)).sub
        (hasDerivAt_msnAnsatz_mu μ cStar k (hx i))).congr_deriv (zero_sub _)
    have hsq : HasDerivAt
        (fun t : ℝ ↦ (y i - msnAnsatz (Function.update μ k t) cStar (x i)) *
          (y i - msnAnsatz (Function.update μ k t) cStar (x i)))
        (2 * (y i - msnAnsatz μ cStar (x i)) * (-(cStar k * (x i ^ μ k * Real.log (x i)))))
        (μ k) := by
      refine (hsub.mul hsub).congr_deriv ?_
      simp only [Function.update_eq_self]
      ring
    simpa only [sq] using hsq
  convert hsum.div_const (N : ℝ) using 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [logPowerBasisVec_apply]
  ring

/-- At the true parameter pair `(α, cStar)` with noisy observations
$y_i = u_{\alpha, c^*}(x_i) + \epsilon_i$, the $\mu_k$-partial derivative of the empirical loss
equals $c_k^* g_k$, where $g$ is `empiricalExponentScore x ε α`. -/
theorem hasDerivAt_msnEmpiricalLoss_mu_at_true {N K : ℕ} {x ε : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (α cStar : Fin K → ℝ) (k : Fin K) :
    HasDerivAt
      (fun t : ℝ ↦ msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i)
        (Function.update α k t) cStar)
      (cStar k * empiricalExponentScore x ε α k) (α k) := by
  convert hasDerivAt_msnEmpiricalLoss_mu hx α cStar k
    (y := fun i ↦ msnAnsatz α cStar (x i) + ε i) using 1
  simp only [empiricalExponentScore_apply, add_sub_cancel_left]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- At the noiseless target $y_i = u_{\alpha, c^*}(x_i)$, the mixed second partial derivative
$\frac{\partial^2}{\partial \mu_j \partial \mu_k} \hat{\mathcal{L}}(\alpha, c^*)$ equals entry
`(j, k)` of `gaussNewtonExponentHessian x α cStar`. -/
theorem hasDerivAt_deriv_msnEmpiricalLoss_mu_noiseless {N K : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (α cStar : Fin K → ℝ) (j k : Fin K) :
    HasDerivAt
      (fun s : ℝ ↦
        deriv (fun t : ℝ ↦
          msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i))
            (Function.update (Function.update α j s) k t) cStar)
          (Function.update α j s k))
      (gaussNewtonExponentHessian x α cStar j k) (α j) := by
  have hfun : (fun s : ℝ ↦
      deriv (fun t : ℝ ↦
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i))
          (Function.update (Function.update α j s) k t) cStar)
        (Function.update α j s k)) =
      fun s ↦ -(2 / (N : ℝ)) * ∑ i : Fin N,
        (msnAnsatz α cStar (x i) - msnAnsatz (Function.update α j s) cStar (x i)) *
          (cStar k * logPowerBasisVec (Function.update α j s) (x i) k) := by
    ext s
    exact (hasDerivAt_msnEmpiricalLoss_mu hx (Function.update α j s) cStar k).deriv
  rw [hfun]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin N,
        (msnAnsatz α cStar (x i) - msnAnsatz (Function.update α j s) cStar (x i)) *
          (cStar k * logPowerBasisVec (Function.update α j s) (x i) k))
      (∑ i : Fin N,
        (-(cStar j * (x i ^ α j * Real.log (x i)))) *
          (cStar k * logPowerBasisVec α (x i) k)) (α j) := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasDerivAt
        (fun s : ℝ ↦ msnAnsatz α cStar (x i) - msnAnsatz (Function.update α j s) cStar (x i))
        (-(cStar j * (x i ^ α j * Real.log (x i)))) (α j) :=
      ((hasDerivAt_const (α j) (msnAnsatz α cStar (x i))).sub
        (hasDerivAt_msnAnsatz_mu α cStar j (hx i))).congr_deriv (zero_sub _)
    have h2 : ∃ d : ℝ, HasDerivAt
        (fun s : ℝ ↦ cStar k * logPowerBasisVec (Function.update α j s) (x i) k) d (α j) := by
      by_cases hkj : k = j
      · subst hkj
        refine ⟨cStar k * ((x i ^ α k * Real.log (x i)) * Real.log (x i)), ?_⟩
        have hEq : (fun s : ℝ ↦ cStar k * logPowerBasisVec (Function.update α k s) (x i) k) =
            fun s ↦ cStar k * (x i ^ s * Real.log (x i)) := by
          ext s
          simp [logPowerBasisVec_apply]
        rw [hEq]
        exact ((hasDerivAt_const_rpow_id (hx i) (α k)).mul_const _).const_mul (cStar k)
      · refine ⟨0, ?_⟩
        have hEq : (fun s : ℝ ↦ cStar k * logPowerBasisVec (Function.update α j s) (x i) k) =
            fun _ ↦ cStar k * logPowerBasisVec α (x i) k := by
          ext s
          simp [logPowerBasisVec_apply, Function.update_of_ne hkj]
        rw [hEq]
        exact hasDerivAt_const (α j) _
    rcases h2 with ⟨d, hd⟩
    refine (h1.mul hd).congr_deriv ?_
    simp [Function.update_eq_self]
  convert hsum.const_mul (-(2 / (N : ℝ))) using 1
  simp only [gaussNewtonExponentHessian_apply, logPowerGramMatrix_apply, logPowerBasisVec_apply]
  have hpull : 2 * cStar j *
        ((∑ i : Fin N, x i ^ α j * Real.log (x i) * (x i ^ α k * Real.log (x i))) / (N : ℝ)) *
        cStar k =
      (-(2 / (N : ℝ))) * ((-cStar j) * cStar k *
        ∑ i : Fin N, x i ^ α j * Real.log (x i) * (x i ^ α k * Real.log (x i))) := by ring
  rw [hpull]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end EmpiricalDerivatives

/-! ### 3. Two-Interval Sampling Curvature Lower Bound -/

section TwoIntervalCurvature

/-- Two-interval well-spread sampling condition on $(0, 1)$: all nodes lie in $[a_1, b_2] \subset
(0, 1)$ with $a_1 \le b_1 < a_2 \le b_2$, and each of the separated subintervals $[a_1, b_1]$ and
$[a_2, b_2]$ contains at least a fraction $\rho > 0$ of the $N$ sample points. -/
@[nolint defsWithUnderscore]
def IsTwoIntervalWellSpread (a₁ b₁ a₂ b₂ ρ : ℝ) {N : ℕ} (x : Fin N → ℝ) : Prop :=
  0 < a₁ ∧ a₁ ≤ b₁ ∧ b₁ < a₂ ∧ a₂ ≤ b₂ ∧ b₂ < 1 ∧ 0 < ρ ∧
    (∀ i : Fin N, x i ∈ Set.Icc a₁ b₂) ∧
    (∃ S₁ : Finset (Fin N), (∀ i ∈ S₁, x i ∈ Set.Icc a₁ b₁) ∧ ρ * (N : ℝ) ≤ (S₁.card : ℝ)) ∧
    (∃ S₂ : Finset (Fin N), (∀ i ∈ S₂, x i ∈ Set.Icc a₂ b₂) ∧ ρ * (N : ℝ) ≤ (S₂.card : ℝ))

/-- Definitional expansion of `IsTwoIntervalWellSpread`. -/
theorem isTwoIntervalWellSpread_def (a₁ b₁ a₂ b₂ ρ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x =
      (0 < a₁ ∧ a₁ ≤ b₁ ∧ b₁ < a₂ ∧ a₂ ≤ b₂ ∧ b₂ < 1 ∧ 0 < ρ ∧
        (∀ i : Fin N, x i ∈ Set.Icc a₁ b₂) ∧
        (∃ S₁ : Finset (Fin N),
          (∀ i ∈ S₁, x i ∈ Set.Icc a₁ b₁) ∧ ρ * (N : ℝ) ≤ (S₁.card : ℝ)) ∧
        (∃ S₂ : Finset (Fin N),
          (∀ i ∈ S₂, x i ∈ Set.Icc a₂ b₂) ∧ ρ * (N : ℝ) ≤ (S₂.card : ℝ))) := by
  rfl

/-- Explicit positive curvature constant for the two-exponent log-power Gram matrix under
two-interval well-spread sampling on $[a_1, b_1] \cup [a_2, b_2] \subset (0, 1)$. -/
private noncomputable def twoIntervalCurvatureConst (μMax a₁ b₁ a₂ b₂ ρ : ℝ) : ℝ :=
  ρ * (((-Real.log b₂) ^ 2 * a₁ ^ (2 * μMax) * Real.log (a₂ / b₁)) ^ 2 /
    (4 * (-Real.log a₁) ^ 2))

private lemma twoIntervalCurvatureConst_pos {μMax a₁ b₁ a₂ b₂ ρ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hb₁a₂ : b₁ < a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1)
    (hρ : 0 < ρ) :
    0 < twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le (lt_trans hb₁ hb₁a₂) hab₂
  have ha₁_lt_one : a₁ < 1 := lt_of_le_of_lt (le_trans hab₁ (le_trans hb₁a₂.le hab₂)) hb₂
  have hlog_b₂ : 0 < -Real.log b₂ := neg_pos.mpr (Real.log_neg hb₂_pos hb₂)
  have hlog_a₁ : 0 < -Real.log a₁ := neg_pos.mpr (Real.log_neg ha₁ ha₁_lt_one)
  have hlog_ratio : 0 < Real.log (a₂ / b₁) := Real.log_pos ((one_lt_div hb₁).mpr hb₁a₂)
  have hpow : 0 < a₁ ^ (2 * μMax) := Real.rpow_pos_of_pos ha₁ _
  unfold twoIntervalCurvatureConst
  positivity

private lemma det_sq_mul_norm_sq_le_frob_sq_mul_image_sq (p q r s v₀ v₁ : ℝ) :
    (p * s - q * r) ^ 2 * (v₀ ^ 2 + v₁ ^ 2) ≤
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * ((p * v₀ + q * v₁) ^ 2 + (r * v₀ + s * v₁) ^ 2) := by
  set y₁ := p * v₀ + q * v₁
  set y₂ := r * v₀ + s * v₁
  have h1 : (p * s - q * r) * v₀ = s * y₁ - q * y₂ := by simp only [y₁, y₂]; ring
  have h2 : (p * s - q * r) * v₁ = -r * y₁ + p * y₂ := by simp only [y₁, y₂]; ring
  have hsq1 : ((p * s - q * r) * v₀) ^ 2 ≤ (s ^ 2 + q ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
    rw [h1]
    nlinarith [sq_nonneg (q * y₁ + s * y₂)]
  have hsq2 : ((p * s - q * r) * v₁) ^ 2 ≤ (r ^ 2 + p ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
    rw [h2]
    nlinarith [sq_nonneg (p * y₁ + r * y₂)]
  nlinarith

private lemma two_point_logPower_det_lower_bound {μMin μMax a₁ b₁ a₂ b₂ t₁ t₂ : ℝ}
    {α : Fin 2 → ℝ} (hμMin : 0 < μMin) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hb₁a₂ : b₁ < a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1)
    (hαBox : ExponentsInBox μMin μMax α) (ht₁ : t₁ ∈ Set.Icc a₁ b₁)
    (ht₂ : t₂ ∈ Set.Icc a₂ b₂) :
    (-Real.log b₂) ^ 2 * a₁ ^ (2 * μMax) * Real.log (a₂ / b₁) * |α 0 - α 1| ≤
      |logPowerBasisVec α t₁ 0 * logPowerBasisVec α t₂ 1 -
        logPowerBasisVec α t₁ 1 * logPowerBasisVec α t₂ 0| := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ha₁ ht₁.1
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (lt_trans hb₁ hb₁a₂) ht₂.1
  have ht₁_le_b₂ : t₁ ≤ b₂ := le_trans ht₁.2 (le_trans hb₁a₂.le hab₂)
  have ht₁_le_one : t₁ ≤ 1 := le_trans ht₁_le_b₂ hb₂.le
  have ht₂_le_one : t₂ ≤ 1 := le_trans ht₂.2 hb₂.le
  have hlog_t₁ : -Real.log b₂ ≤ -Real.log t₁ :=
    neg_le_neg (Real.log_le_log ht₁_pos ht₁_le_b₂)
  have hlog_t₂ : -Real.log b₂ ≤ -Real.log t₂ :=
    neg_le_neg (Real.log_le_log ht₂_pos ht₂.2)
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le ht₂_pos ht₂.2
  have hlog_b₂_pos : 0 < -Real.log b₂ := neg_pos.mpr (Real.log_neg hb₂_pos hb₂)
  have hratio_ge : a₂ / b₁ ≤ t₂ / t₁ := by
    rw [div_le_div_iff₀ hb₁ ht₁_pos]
    exact mul_le_mul ht₂.1 ht₁.2 ht₁_pos.le (lt_of_lt_of_le (lt_trans hb₁ hb₁a₂) ht₂.1).le
  have hratio_gt_one : 1 < a₂ / b₁ := (one_lt_div hb₁).mpr hb₁a₂
  have hlog_ratio_pos : 0 < Real.log (a₂ / b₁) := Real.log_pos hratio_gt_one
  have hlog_ratio_le : Real.log (a₂ / b₁) ≤ Real.log (t₂ / t₁) :=
    Real.log_le_log (lt_trans zero_lt_one hratio_gt_one) hratio_ge
  have hpow_lb : ∀ (t β : ℝ), a₁ ≤ t → t ≤ 1 → β ∈ Set.Icc μMin μMax → a₁ ^ μMax ≤ t ^ β := by
    intro t β hat ht1 hβ
    have ht0 : 0 < t := lt_of_lt_of_le ha₁ hat
    calc
      a₁ ^ μMax ≤ t ^ μMax :=
        Real.rpow_le_rpow ha₁.le hat (le_trans hμMin.le (le_trans hβ.1 hβ.2))
      _ ≤ t ^ β := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ.2
  have hcore : ∀ (β₀ β₁ : ℝ), β₀ ∈ Set.Icc μMin μMax → β₁ ∈ Set.Icc μMin μMax → β₀ ≤ β₁ →
      a₁ ^ (2 * μMax) * Real.log (a₂ / b₁) * (β₁ - β₀) ≤
        |t₁ ^ β₀ * t₂ ^ β₁ - t₁ ^ β₁ * t₂ ^ β₀| := by
    intro β₀ β₁ hβ₀ hβ₁ hle
    have hdiff_nonneg : 0 ≤ β₁ - β₀ := sub_nonneg.mpr hle
    have hexp_ge : 1 + Real.log (a₂ / b₁) * (β₁ - β₀) ≤ (t₂ / t₁) ^ (β₁ - β₀) := by
      rw [Real.rpow_def_of_pos (div_pos ht₂_pos ht₁_pos)]
      have h1 : Real.log (a₂ / b₁) * (β₁ - β₀) ≤ Real.log (t₂ / t₁) * (β₁ - β₀) :=
        mul_le_mul_of_nonneg_right hlog_ratio_le hdiff_nonneg
      linarith [Real.add_one_le_exp (Real.log (t₂ / t₁) * (β₁ - β₀))]
    have hfactor : t₁ ^ β₀ * t₂ ^ β₁ - t₁ ^ β₁ * t₂ ^ β₀ =
        t₁ ^ β₁ * t₂ ^ β₀ * ((t₂ / t₁) ^ (β₁ - β₀) - 1) := by
      rw [Real.div_rpow ht₂_pos.le ht₁_pos.le, mul_sub, mul_one]
      have ht₁_ne : t₁ ^ (β₁ - β₀) ≠ 0 := (Real.rpow_pos_of_pos ht₁_pos _).ne'
      have h1 : t₁ ^ β₁ / t₁ ^ (β₁ - β₀) = t₁ ^ β₀ := by
        rw [← Real.rpow_sub ht₁_pos, sub_sub_cancel]
      have h2 : t₂ ^ β₀ * t₂ ^ (β₁ - β₀) = t₂ ^ β₁ := by
        rw [← Real.rpow_add ht₂_pos, add_sub_cancel]
      calc
        t₁ ^ β₀ * t₂ ^ β₁ - t₁ ^ β₁ * t₂ ^ β₀
            = (t₁ ^ β₁ / t₁ ^ (β₁ - β₀)) * (t₂ ^ β₀ * t₂ ^ (β₁ - β₀)) -
                t₁ ^ β₁ * t₂ ^ β₀ := by rw [h1, h2]
        _ = t₁ ^ β₁ * t₂ ^ β₀ * (t₂ ^ (β₁ - β₀) / t₁ ^ (β₁ - β₀)) -
              t₁ ^ β₁ * t₂ ^ β₀ := by ring
    have hpow_prod : a₁ ^ (2 * μMax) ≤ t₁ ^ β₁ * t₂ ^ β₀ := by
      have ha₁_sq : a₁ ^ (2 * μMax) = a₁ ^ μMax * a₁ ^ μMax := by
        rw [two_mul, Real.rpow_add ha₁]
      rw [ha₁_sq]
      exact mul_le_mul (hpow_lb t₁ β₁ ht₁.1 ht₁_le_one hβ₁)
        (hpow_lb t₂ β₀ (le_trans hab₁ (le_trans hb₁a₂.le ht₂.1)) ht₂_le_one hβ₀)
        (Real.rpow_pos_of_pos ha₁ _).le (Real.rpow_pos_of_pos ht₁_pos _).le
    have hnonneg : 0 ≤ t₁ ^ β₁ * t₂ ^ β₀ * ((t₂ / t₁) ^ (β₁ - β₀) - 1) :=
      mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht₁_pos _).le
        (Real.rpow_pos_of_pos ht₂_pos _).le) (by nlinarith)
    rw [hfactor, abs_of_nonneg hnonneg]
    calc
      a₁ ^ (2 * μMax) * Real.log (a₂ / b₁) * (β₁ - β₀)
          = a₁ ^ (2 * μMax) * (Real.log (a₂ / b₁) * (β₁ - β₀)) := by ring
      _ ≤ t₁ ^ β₁ * t₂ ^ β₀ * ((t₂ / t₁) ^ (β₁ - β₀) - 1) :=
        mul_le_mul hpow_prod (by linarith) (mul_nonneg hlog_ratio_pos.le hdiff_nonneg)
          (mul_nonneg (Real.rpow_pos_of_pos ht₁_pos _).le (Real.rpow_pos_of_pos ht₂_pos _).le)
  have hdet_eq :
      |logPowerBasisVec α t₁ 0 * logPowerBasisVec α t₂ 1 -
        logPowerBasisVec α t₁ 1 * logPowerBasisVec α t₂ 0| =
      (-Real.log t₁) * (-Real.log t₂) * |t₁ ^ α 0 * t₂ ^ α 1 - t₁ ^ α 1 * t₂ ^ α 0| := by
    simp only [logPowerBasisVec_apply]
    have hrew : t₁ ^ α 0 * Real.log t₁ * (t₂ ^ α 1 * Real.log t₂) -
        t₁ ^ α 1 * Real.log t₁ * (t₂ ^ α 0 * Real.log t₂) =
        ((-Real.log t₁) * (-Real.log t₂)) * (t₁ ^ α 0 * t₂ ^ α 1 - t₁ ^ α 1 * t₂ ^ α 0) := by
      ring
    rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg (le_trans hlog_b₂_pos.le hlog_t₁)
      (le_trans hlog_b₂_pos.le hlog_t₂))]
  rw [hdet_eq]
  have hαBox' : ∀ k : Fin 2, α k ∈ Set.Icc μMin μMax := exponentsInBox_iff.mp hαBox
  have hdiff_bound : a₁ ^ (2 * μMax) * Real.log (a₂ / b₁) * |α 0 - α 1| ≤
      |t₁ ^ α 0 * t₂ ^ α 1 - t₁ ^ α 1 * t₂ ^ α 0| := by
    rcases le_total (α 0) (α 1) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hcore (α 0) (α 1) (hαBox' 0) (hαBox' 1) hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact hcore (α 1) (α 0) (hαBox' 1) (hαBox' 0) hle
  have hlog_prod : (-Real.log b₂) ^ 2 ≤ (-Real.log t₁) * (-Real.log t₂) := by
    rw [sq]
    exact mul_le_mul hlog_t₁ hlog_t₂ hlog_b₂_pos.le (le_trans hlog_b₂_pos.le hlog_t₁)
  calc
    (-Real.log b₂) ^ 2 * a₁ ^ (2 * μMax) * Real.log (a₂ / b₁) * |α 0 - α 1|
        = (-Real.log b₂) ^ 2 * (a₁ ^ (2 * μMax) * Real.log (a₂ / b₁) * |α 0 - α 1|) := by ring
    _ ≤ (-Real.log t₁) * (-Real.log t₂) * |t₁ ^ α 0 * t₂ ^ α 1 - t₁ ^ α 1 * t₂ ^ α 0| :=
      mul_le_mul hlog_prod hdiff_bound
        (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ha₁ _).le hlog_ratio_pos.le) (abs_nonneg _))
        (mul_nonneg (le_trans hlog_b₂_pos.le hlog_t₁) (le_trans hlog_b₂_pos.le hlog_t₂))

private lemma two_exponent_logPowerGram_lower_bound_explicit {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ}
    {N : ℕ} {x : Fin N → ℝ} {α : Fin 2 → ℝ} (hμMin : 0 < μMin) (hN : 0 < N)
    (hx : IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x)
    (hαBox : ExponentsInBox μMin μMax α) (v : Fin 2 → ℝ) :
    twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ *
        minExponentSeparation (le_refl 2) α ^ 2 * (∑ k : Fin 2, v k ^ 2) ≤
      ∑ j : Fin 2, ∑ k : Fin 2, v j * logPowerGramMatrix x α j k * v k := by
  rcases hx with ⟨ha₁, hab₁, hb₁a₂, hab₂, hb₂, hρ, hxBox, ⟨S₁, hS₁_mem, hS₁_card⟩,
    ⟨S₂, hS₂_mem, hS₂_card⟩⟩
  have hαBox' : ∀ k : Fin 2, α k ∈ Set.Icc μMin μMax := exponentsInBox_iff.mp hαBox
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS₁_pos : 0 < (S₁.card : ℝ) := lt_of_lt_of_le (mul_pos hρ hNpos) hS₁_card
  have hS₂_pos : 0 < (S₂.card : ℝ) := lt_of_lt_of_le (mul_pos hρ hNpos) hS₂_card
  have ha₁_lt_one : a₁ < 1 := lt_of_le_of_lt (le_trans hab₁ (le_trans hb₁a₂.le hab₂)) hb₂
  have hlog_a₁_pos : 0 < -Real.log a₁ := neg_pos.mpr (Real.log_neg ha₁ ha₁_lt_one)
  set f : Fin N → ℝ := fun i ↦ (∑ k : Fin 2, v k * logPowerBasisVec α (x i) k) ^ 2
  set c₀ : ℝ := ((-Real.log b₂) ^ 2 * a₁ ^ (2 * μMax) * Real.log (a₂ / b₁)) ^ 2 /
    (4 * (-Real.log a₁) ^ 2)
  have hpair : ∀ i₁ ∈ S₁, ∀ i₂ ∈ S₂,
      c₀ * |α 0 - α 1| ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤ f i₁ + f i₂ := by
    intro i₁ hi₁ i₂ hi₂
    have ht₁ := hS₁_mem i₁ hi₁
    have ht₂ := hS₂_mem i₂ hi₂
    have hphi_sq : ∀ (t : ℝ) (k : Fin 2), t ∈ Set.Icc a₁ b₂ →
        (logPowerBasisVec α t k) ^ 2 ≤ (-Real.log a₁) ^ 2 := by
      intro t k ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha₁ ht.1
      have ht_le_one : t ≤ 1 := le_trans ht.2 hb₂.le
      have hpow_le : t ^ α k ≤ 1 :=
        Real.rpow_le_one ht_pos.le ht_le_one (le_trans hμMin.le (hαBox' k).1)
      have hpow_nonneg : 0 ≤ t ^ α k := (Real.rpow_pos_of_pos ht_pos _).le
      have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht_le_one
      have hlog_le : -Real.log t ≤ -Real.log a₁ := neg_le_neg (Real.log_le_log ha₁ ht.1)
      have habs : |logPowerBasisVec α t k| ≤ -Real.log a₁ := by
        rw [logPowerBasisVec_apply, abs_mul, abs_of_nonneg hpow_nonneg, abs_of_nonpos hlog_nonpos]
        calc
          t ^ α k * (-Real.log t) ≤ 1 * (-Real.log a₁) :=
            mul_le_mul hpow_le hlog_le (neg_nonneg.mpr hlog_nonpos) zero_le_one
          _ = -Real.log a₁ := one_mul _
      nlinarith [sq_abs (logPowerBasisVec α t k), abs_nonneg (logPowerBasisVec α t k)]
    have hdet_lb := two_point_logPower_det_lower_bound hμMin ha₁ hab₁ hb₁a₂ hab₂ hb₂ hαBox ht₁ ht₂
    set p := logPowerBasisVec α (x i₁) 0
    set q := logPowerBasisVec α (x i₁) 1
    set r := logPowerBasisVec α (x i₂) 0
    set s := logPowerBasisVec α (x i₂) 1
    have hdet_sq : ((-Real.log b₂) ^ 2 * a₁ ^ (2 * μMax) * Real.log (a₂ / b₁)) ^ 2 *
        |α 0 - α 1| ^ 2 ≤ (p * s - q * r) ^ 2 := by
      have h1 : 0 ≤ (-Real.log b₂) ^ 2 * a₁ ^ (2 * μMax) * Real.log (a₂ / b₁) * |α 0 - α 1| := by
        have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
        have hlog_ratio : 0 < Real.log (a₂ / b₁) := Real.log_pos ((one_lt_div hb₁).mpr hb₁a₂)
        have hpow_pos : 0 < a₁ ^ (2 * μMax) := Real.rpow_pos_of_pos ha₁ _
        positivity
      nlinarith [sq_abs (p * s - q * r)]
    have hfrob_le : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 ≤ 4 * (-Real.log a₁) ^ 2 := by
      linarith [hphi_sq (x i₁) 0 (hxBox i₁), hphi_sq (x i₁) 1 (hxBox i₁),
        hphi_sq (x i₂) 0 (hxBox i₂), hphi_sq (x i₂) 1 (hxBox i₂)]
    have hcramer := det_sq_mul_norm_sq_le_frob_sq_mul_image_sq p q r s (v 0) (v 1)
    have hfi : f i₁ + f i₂ = (p * v 0 + q * v 1) ^ 2 + (r * v 0 + s * v 1) ^ 2 := by
      simp only [f, Fin.sum_univ_two, p, q, r, s]
      ring
    rw [hfi]
    have hden_pos : 0 < 4 * (-Real.log a₁) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hsum_nonneg : 0 ≤ (p * v 0 + q * v 1) ^ 2 + (r * v 0 + s * v 1) ^ 2 := by positivity
    calc
      ((-Real.log b₂) ^ 2 * a₁ ^ (2 * μMax) * Real.log (a₂ / b₁)) ^ 2 * |α 0 - α 1| ^ 2 *
          (v 0 ^ 2 + v 1 ^ 2)
          ≤ (p * s - q * r) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) :=
        mul_le_mul_of_nonneg_right hdet_sq (by positivity)
      _ ≤ (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) *
            ((p * v 0 + q * v 1) ^ 2 + (r * v 0 + s * v 1) ^ 2) := hcramer
      _ ≤ 4 * (-Real.log a₁) ^ 2 * ((p * v 0 + q * v 1) ^ 2 + (r * v 0 + s * v 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hfrob_le hsum_nonneg
      _ = ((p * v 0 + q * v 1) ^ 2 + (r * v 0 + s * v 1) ^ 2) * (4 * (-Real.log a₁) ^ 2) :=
        mul_comm _ _
  have hdouble : (S₁.card : ℝ) * (S₂.card : ℝ) * (c₀ * |α 0 - α 1| ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) ≤
      (S₂.card : ℝ) * (∑ i₁ ∈ S₁, f i₁) + (S₁.card : ℝ) * (∑ i₂ ∈ S₂, f i₂) := by
    have hsum := Finset.sum_le_sum fun i₁ (hi₁ : i₁ ∈ S₁) ↦
      Finset.sum_le_sum fun i₂ (hi₂ : i₂ ∈ S₂) ↦ hpair i₁ hi₁ i₂ hi₂
    calc
      (S₁.card : ℝ) * (S₂.card : ℝ) * (c₀ * |α 0 - α 1| ^ 2 * (v 0 ^ 2 + v 1 ^ 2))
          = ∑ _i₁ ∈ S₁, ∑ _i₂ ∈ S₂, (c₀ * |α 0 - α 1| ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i₁ ∈ S₁, ∑ i₂ ∈ S₂, (f i₁ + f i₂) := hsum
      _ = (S₂.card : ℝ) * (∑ i₁ ∈ S₁, f i₁) + (S₁.card : ℝ) * (∑ i₂ ∈ S₂, f i₂) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            rw [← Finset.mul_sum]
  have havg : c₀ * |α 0 - α 1| ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤
      (∑ i₁ ∈ S₁, f i₁) / (S₁.card : ℝ) + (∑ i₂ ∈ S₂, f i₂) / (S₂.card : ℝ) := by
    have hprod_pos : 0 < (S₁.card : ℝ) * (S₂.card : ℝ) := mul_pos hS₁_pos hS₂_pos
    have hdiv := div_le_div_of_nonneg_right hdouble hprod_pos.le
    rw [mul_div_cancel_left₀ _ hprod_pos.ne'] at hdiv
    refine le_trans hdiv (le_of_eq ?_)
    field_simp [hS₁_pos.ne', hS₂_pos.ne']
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    linarith [(hS₁_mem i hi₁).2, (hS₂_mem i hi₂).1]
  have hunion_le : (∑ i₁ ∈ S₁, f i₁) + (∑ i₂ ∈ S₂, f i₂) ≤ ∑ i : Fin N, f i := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
  have hdiv1 : (∑ i₁ ∈ S₁, f i₁) / (S₁.card : ℝ) ≤ (∑ i₁ ∈ S₁, f i₁) / (ρ * (N : ℝ)) :=
    div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_pos hρ hNpos) hS₁_card
  have hdiv2 : (∑ i₂ ∈ S₂, f i₂) / (S₂.card : ℝ) ≤ (∑ i₂ ∈ S₂, f i₂) / (ρ * (N : ℝ)) :=
    div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_pos hρ hNpos) hS₂_card
  have hcombined : c₀ * |α 0 - α 1| ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤
      (∑ i : Fin N, f i) / (ρ * (N : ℝ)) := by
    calc
      c₀ * |α 0 - α 1| ^ 2 * (v 0 ^ 2 + v 1 ^ 2)
          ≤ (∑ i₁ ∈ S₁, f i₁) / (ρ * (N : ℝ)) + (∑ i₂ ∈ S₂, f i₂) / (ρ * (N : ℝ)) := by
            linarith
      _ = ((∑ i₁ ∈ S₁, f i₁) + (∑ i₂ ∈ S₂, f i₂)) / (ρ * (N : ℝ)) := by rw [add_div]
      _ ≤ (∑ i : Fin N, f i) / (ρ * (N : ℝ)) :=
        div_le_div_of_nonneg_right hunion_le (mul_pos hρ hNpos).le
  rw [logPowerGramMatrix_quadForm, minExponentSeparation_fin_two, Fin.sum_univ_two,
    twoIntervalCurvatureConst]
  have hmul := mul_le_mul_of_nonneg_left hcombined hρ.le
  have hrhs_eq : ρ * ((∑ i : Fin N, f i) / (ρ * (N : ℝ))) = (∑ i : Fin N, f i) / (N : ℝ) := by
    field_simp [hρ.ne', hNpos.ne']
  linarith

/-- Uniform quadratic curvature lower bound for the $2 \times 2$ log-power Gram matrix under
two-interval well-spread sampling: there is a positive constant `C_curv` depending only on the
box and sampling interval parameters `(μMin, μMax, a₁, b₁, a₂, b₂, ρ)` such that
`v^T \widetilde{G} v ≥ C_curv * Δ^2 * ‖v‖_2^2` uniformly over all `N > 0`, well-spread grids `x`,
distinct exponents `α` in `[μMin, μMax]`, and vectors `v : Fin 2 → ℝ`. -/
theorem two_exponent_logPowerGram_lower_bound {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ}
    (hμMin : 0 < μMin) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hb₁a₂ : b₁ < a₂)
    (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1) (hρ : 0 < ρ) :
    ∃ C_curv > 0, ∀ {N : ℕ}, 0 < N → ∀ {x : Fin N → ℝ},
      IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x →
      ∀ {α : Fin 2 → ℝ}, ExponentsInBox μMin μMax α →
      ∀ v : Fin 2 → ℝ,
        C_curv * minExponentSeparation (le_refl 2) α ^ 2 * (∑ k : Fin 2, v k ^ 2) ≤
          ∑ j : Fin 2, ∑ k : Fin 2, v j * logPowerGramMatrix x α j k * v k := by
  refine ⟨twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ,
    twoIntervalCurvatureConst_pos ha₁ hab₁ hb₁a₂ hab₂ hb₂ hρ, ?_⟩
  intro N hN x hx α hαBox v
  exact two_exponent_logPowerGram_lower_bound_explicit hμMin hN hx hαBox v

/-- Positive definiteness of the $2 \times 2$ log-power Gram matrix under two-interval well-spread
sampling on $(0, 1)$ for distinct positive exponents in $[\mu_{\min}, \mu_{\max}]$. -/
theorem posDef_logPowerGramMatrix_two {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ} {N : ℕ}
    {x : Fin N → ℝ} {α : Fin 2 → ℝ}
    (hμMin : 0 < μMin) (hN : 0 < N) (hx : IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x)
    (hαBox : ExponentsInBox μMin μMax α) (hαNe : α 0 ≠ α 1) :
    (logPowerGramMatrix x α).PosDef := by
  rcases hx with ⟨ha₁, hab₁, hb₁a₂, hab₂, hb₂, hρ, hxBox, hS₁, hS₂⟩
  have hcurv := two_exponent_logPowerGram_lower_bound_explicit hμMin hN
    ⟨ha₁, hab₁, hb₁a₂, hab₂, hb₂, hρ, hxBox, hS₁, hS₂⟩ hαBox
  have hc_pos := twoIntervalCurvatureConst_pos (μMax := μMax) ha₁ hab₁ hb₁a₂ hab₂ hb₂ hρ
  have hΔ_pos : 0 < minExponentSeparation (le_refl 2) α := by
    rw [minExponentSeparation_fin_two]
    exact abs_pos.mpr (sub_ne_zero.mpr hαNe)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext j k
    simp [Matrix.conjTranspose_apply, logPowerGramMatrix_apply, mul_comm]
  · have hv_sq_pos : 0 < ∑ k : Fin 2, v k ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ hv ?_
      ext k
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero.symm k
          (Finset.mem_univ k))
    have hdot : star v ⬝ᵥ (logPowerGramMatrix x α *ᵥ v) =
        ∑ j : Fin 2, ∑ k : Fin 2, v j * logPowerGramMatrix x α j k * v k := by
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot]
    exact lt_of_lt_of_le (mul_pos (mul_pos hc_pos (sq_pos_of_pos hΔ_pos)) hv_sq_pos) (hcurv v)

/-- Positive definiteness and uniform quadratic lower bound
$v^\top H_{\mu\mu} v \ge 2 C_{\mathrm{curv}} c_{\min}^2 \Delta^2 \|v\|_2^2$ for the $2 \times 2$
Gauss-Newton exponent Hessian under two-interval well-spread sampling on $(0, 1)$. -/
theorem posDef_gaussNewtonExponentHessian_two {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ} {N : ℕ}
    {x : Fin N → ℝ} {α cStar : Fin 2 → ℝ}
    (hμMin : 0 < μMin) (hN : 0 < N) (hx : IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x)
    (hαBox : ExponentsInBox μMin μMax α) (hαNe : α 0 ≠ α 1) (hc : ∀ k, cStar k ≠ 0) :
    (gaussNewtonExponentHessian x α cStar).PosDef ∧
      ∃ C_curv > 0, ∀ v : Fin 2 → ℝ,
        2 * C_curv * minAbsCoeff cStar ^ 2 * minExponentSeparation (le_refl 2) α ^ 2 *
            (∑ k : Fin 2, v k ^ 2) ≤
          ∑ j : Fin 2, ∑ k : Fin 2,
            v j * gaussNewtonExponentHessian x α cStar j k * v k := by
  have hquad_eq : ∀ v : Fin 2 → ℝ,
      ∑ j : Fin 2, ∑ k : Fin 2, v j * gaussNewtonExponentHessian x α cStar j k * v k =
        2 * ∑ j : Fin 2, ∑ k : Fin 2,
          (cStar j * v j) * logPowerGramMatrix x α j k * (cStar k * v k) := by
    intro v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gaussNewtonExponentHessian_apply]
    ring
  rcases hx with ⟨ha₁, hab₁, hb₁a₂, hab₂, hb₂, hρ, hxBox, hS₁, hS₂⟩
  have hx' : IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x :=
    ⟨ha₁, hab₁, hb₁a₂, hab₂, hb₂, hρ, hxBox, hS₁, hS₂⟩
  have hcurv := two_exponent_logPowerGram_lower_bound_explicit hμMin hN hx' hαBox
  have hc_pos := twoIntervalCurvatureConst_pos (μMax := μMax) ha₁ hab₁ hb₁a₂ hab₂ hb₂ hρ
  have hΔ_pos : 0 < minExponentSeparation (le_refl 2) α := by
    rw [minExponentSeparation_fin_two]
    exact abs_pos.mpr (sub_ne_zero.mpr hαNe)
  have hcMin_pos : 0 < minAbsCoeff cStar := (minAbsCoeff_pos_iff cStar).mpr hc
  have hlower : ∀ v : Fin 2 → ℝ,
      2 * twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ * minAbsCoeff cStar ^ 2 *
          minExponentSeparation (le_refl 2) α ^ 2 * (∑ k : Fin 2, v k ^ 2) ≤
        ∑ j : Fin 2, ∑ k : Fin 2,
          v j * gaussNewtonExponentHessian x α cStar j k * v k := by
    intro v
    rw [hquad_eq v]
    have hcv_sq : minAbsCoeff cStar ^ 2 * (∑ k : Fin 2, v k ^ 2) ≤
        ∑ k : Fin 2, (cStar k * v k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hck : minAbsCoeff cStar ^ 2 ≤ cStar k ^ 2 := by
        have h1 := minAbsCoeff_le cStar k
        have h2 := minAbsCoeff_nonneg cStar
        nlinarith [sq_abs (cStar k)]
      calc
        minAbsCoeff cStar ^ 2 * v k ^ 2 ≤ cStar k ^ 2 * v k ^ 2 :=
          mul_le_mul_of_nonneg_right hck (sq_nonneg _)
        _ = (cStar k * v k) ^ 2 := by ring
    have hstep := hcurv (fun k ↦ cStar k * v k)
    have hnonneg : 0 ≤ twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ *
        minExponentSeparation (le_refl 2) α ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    calc
      2 * twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ * minAbsCoeff cStar ^ 2 *
            minExponentSeparation (le_refl 2) α ^ 2 * (∑ k : Fin 2, v k ^ 2)
          = 2 * ((twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ *
              minExponentSeparation (le_refl 2) α ^ 2) *
              (minAbsCoeff cStar ^ 2 * (∑ k : Fin 2, v k ^ 2))) := by ring
      _ ≤ 2 * ((twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ *
            minExponentSeparation (le_refl 2) α ^ 2) *
            ∑ k : Fin 2, (cStar k * v k) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcv_sq hnonneg) zero_le_two
      _ = 2 * (twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ *
            minExponentSeparation (le_refl 2) α ^ 2 *
            ∑ k : Fin 2, (cStar k * v k) ^ 2) := by ring
      _ ≤ 2 * ∑ j : Fin 2, ∑ k : Fin 2,
            (cStar j * v j) * logPowerGramMatrix x α j k * (cStar k * v k) :=
        mul_le_mul_of_nonneg_left hstep zero_le_two
  refine ⟨?_, ⟨twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ, hc_pos, hlower⟩⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, gaussNewtonExponentHessian_apply,
      logPowerGramMatrix_apply]
    have hcomm : (∑ i : Fin N, logPowerBasisVec α (x i) k * logPowerBasisVec α (x i) j) =
        ∑ i : Fin N, logPowerBasisVec α (x i) j * logPowerBasisVec α (x i) k :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  · have hv_sq_pos : 0 < ∑ k : Fin 2, v k ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ hv ?_
      ext k
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero.symm k
          (Finset.mem_univ k))
    have hdot : star v ⬝ᵥ (gaussNewtonExponentHessian x α cStar *ᵥ v) =
        ∑ j : Fin 2, ∑ k : Fin 2, v j * gaussNewtonExponentHessian x α cStar j k * v k := by
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot]
    have hcoef_pos : 0 < 2 * twoIntervalCurvatureConst μMax a₁ b₁ a₂ b₂ ρ *
        minAbsCoeff cStar ^ 2 * minExponentSeparation (le_refl 2) α ^ 2 := by positivity
    exact lt_of_lt_of_le (mul_pos hcoef_pos hv_sq_pos) (hlower v)

end TwoIntervalCurvature

end Papers.arxiv_2601_22751

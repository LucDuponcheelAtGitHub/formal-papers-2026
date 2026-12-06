module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.BoundedRieszRIP
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2609_36709.AnchoredIndexBounds
public import Papers.arxiv_2609_36709.WeightedCoeffSummability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Polynomial Model Classes and Optimized Least-Squares Extrapolation (`arXiv:2609.36709`)

Formalizes the nonlinear polynomial least-squares estimators, empirical stability bounds via
restricted isometry of bounded Riesz systems, and unknown-anisotropy out-of-distribution
generalization rates from Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang, *"Into the danger
zone: stable extrapolation in high-dimensional function and operator learning"*
(`arXiv:2609.36709v2`, 2026):

- `empiricalLossSq`, `IsApproxMinimizer`, `IsExactMinimizer`, `HasPolyEmpiricalLowerBound`, and
  `polyStabilityAlpha`: empirical squared $\ell^2$ loss, $(\sigma, \tau)$-minimizers, and the
  empirical stability constant $\alpha$ over $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$.
- `poly_least_squares_alpha_bound` and `exists_sample_const_alpha_prob_bound`: deterministic
  stability bound given $\alpha > 0$ and high-probability bound $\alpha \ge 1/2$ via
  `ProbabilityTheory.bounded_riesz_system_rip`.
- `poly_optimized_least_squares_hilbert`, `polyLogFactor`,
  `exists_isExactMinimizer_polyCalSSubspace`, and `poly_optimized_least_squares`: Hilbert-valued
  and scalar unknown-anisotropy polynomial least-squares out-of-distribution generalization rates.

Results deterministic in the sample are proved under standard Lean axioms; high-probability
sample-complexity bounds invoke `ProbabilityTheory.bounded_riesz_system_rip`.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§4.1`, Theorem
`thm:poly-optimized-least-squares`, Remark `rem:poly-est-impractical`) and
`arXiv_supplement_renamed.tex` (`§A.4`, Theorem
`thm:poly-optimized-least-squares-hilbert`, Lemmas `lem:poly-least-squares-alpha-bound` and
`lem:alpha-bound-prob`).
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

/-! ### 1. Empirical Least-Squares Objective, Approximate Minimizers, and Stability Constant -/

section EmpiricalObjectiveAndAlpha

/-- Empirical mean-squared loss $\frac{1}{m} \sum_{i=1}^m \|y_i - g(x_i)\|_{\mathcal{Y}}^2$. -/
noncomputable def empiricalLossSq {Ω Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    (x : Fin m → Ω) (y : Fin m → Y) (g : Ω → Y) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ‖y i - g (x i)‖ ^ 2

theorem empiricalLossSq_def {Ω Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    (x : Fin m → Ω) (y : Fin m → Y) :
    empiricalLossSq x y = fun g ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖y i - g (x i)‖ ^ 2 := by rfl

@[simp] theorem empiricalLossSq_apply {Ω Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    (x : Fin m → Ω) (y : Fin m → Y) (g : Ω → Y) :
    empiricalLossSq x y g = (m : ℝ)⁻¹ * ∑ i : Fin m, ‖y i - g (x i)‖ ^ 2 := by rfl

theorem empiricalLossSq_nonneg {Ω Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    (x : Fin m → Ω) (y : Fin m → Y) (g : Ω → Y) :
    0 ≤ empiricalLossSq x y g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- A $(\sigma, \tau)$-minimizer $\hat{g} \in M$ of $J : \alpha \to \mathbb{R}$ satisfies
$J(\hat{g}) \le \sigma^2 J(g) + \tau^2$ for all $g \in M$. -/
def IsApproxMinimizer {α : Type*} (J : α → ℝ) (M : Set α) (σ τ : ℝ) (ghat : α) : Prop :=
  ghat ∈ M ∧ ∀ g ∈ M, J ghat ≤ σ ^ 2 * J g + τ ^ 2

@[simp] theorem isApproxMinimizer_iff {α : Type*} {J : α → ℝ} {M : Set α} {σ τ : ℝ} {ghat : α} :
    IsApproxMinimizer J M σ τ ghat ↔ ghat ∈ M ∧ ∀ g ∈ M, J ghat ≤ σ ^ 2 * J g + τ ^ 2 :=
  Iff.rfl

/-- An exact minimizer $\hat{g} \in M$ of $J$ is a $(1, 0)$-minimizer:
$J(\hat{g}) \le J(g)$ for all $g \in M$. -/
def IsExactMinimizer {α : Type*} (J : α → ℝ) (M : Set α) (ghat : α) : Prop :=
  IsApproxMinimizer J M 1 0 ghat

@[simp] theorem isExactMinimizer_iff {α : Type*} {J : α → ℝ} {M : Set α} {ghat : α} :
    IsExactMinimizer J M ghat ↔ ghat ∈ M ∧ ∀ g ∈ M, J ghat ≤ J g := by simp [IsExactMinimizer]

theorem IsExactMinimizer.toApprox {α : Type*} {J : α → ℝ} {M : Set α} {ghat : α}
    (h : IsExactMinimizer J M ghat) : IsApproxMinimizer J M 1 0 ghat := h

/-- Uniform lower-bound property of a stability constant $\alpha$ on
$\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$:
$\alpha \|P_1 - P_2\|_{L^2_\varrho} \le
\sqrt{\frac{1}{m} \sum_{i=1}^m \|P_1(x_i) - P_2(x_i)\|_{\mathcal{Y}}^2}$ for all
$P_1, P_2 \in \mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$. -/
def HasPolyEmpiricalLowerBound {Y : Type*} [NormedAddCommGroup Y] [Module ℝ Y]
    (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) (Yhat : Set Y) {m : ℕ} (x : Fin m → (ℕ → ℝ)) (α : ℝ) : Prop :=
  ∀ P₁ ∈ polyCalSSubspace w k Yhat, ∀ P₂ ∈ polyCalSSubspace w k Yhat,
    α * bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2)

@[simp] theorem hasPolyEmpiricalLowerBound_iff {Y : Type*} [NormedAddCommGroup Y] [Module ℝ Y]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y} {m : ℕ} {x : Fin m → (ℕ → ℝ)} {α : ℝ} :
    HasPolyEmpiricalLowerBound w k Yhat x α ↔
      ∀ P₁ ∈ polyCalSSubspace w k Yhat, ∀ P₂ ∈ polyCalSSubspace w k Yhat,
        α * bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ≤
          Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2) := Iff.rfl

/-- Empirical stability constant $\alpha$ on $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$
(`Eq. alpha-def`), guarded to return `1` when $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$ has no
distinct $L^2_\varrho$-elements (e.g. $\hat{\mathcal{Y}} = \{0\}$) to avoid Mathlib's
`sInf ∅ = 0` totalization. -/
noncomputable def polyStabilityAlpha {Y : Type*} [NormedAddCommGroup Y] [Module ℝ Y]
    (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) (Yhat : Set Y) {m : ℕ} (x : Fin m → (ℕ → ℝ)) : ℝ := by
  classical
  exact if ∃ P₁ ∈ polyCalSSubspace w k Yhat, ∃ P₂ ∈ polyCalSSubspace w k Yhat,
      bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ≠ 0 then
    sInf {r : ℝ | ∃ P₁ ∈ polyCalSSubspace w k Yhat, ∃ P₂ ∈ polyCalSSubspace w k Yhat,
      bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ≠ 0 ∧
      r = Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2) /
        bochnerNorm uniformProdMeasure 2 (P₁ - P₂)}
  else 1

theorem polyStabilityAlpha_def {Y : Type*} [NormedAddCommGroup Y] [Module ℝ Y]
    (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) (Yhat : Set Y) {m : ℕ} (x : Fin m → (ℕ → ℝ)) :
    polyStabilityAlpha w k Yhat x = by
      classical
      exact if ∃ P₁ ∈ polyCalSSubspace w k Yhat, ∃ P₂ ∈ polyCalSSubspace w k Yhat,
          bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ≠ 0 then
        sInf {r : ℝ | ∃ P₁ ∈ polyCalSSubspace w k Yhat, ∃ P₂ ∈ polyCalSSubspace w k Yhat,
          bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ≠ 0 ∧
          r = Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2) /
            bochnerNorm uniformProdMeasure 2 (P₁ - P₂)}
      else 1 := by rfl

/-- A finite tensor-Legendre expansion in an inner-product space vanishes identically on
$\mathbb{R}^{\mathbb{N}}$ if and only if its $L^2(\varrho)$-norm vanishes. -/
theorem polySubspace_eq_zero_iff_bochnerNorm_eq_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {S : Finset (ℕ →₀ ℕ)} {P : (ℕ → ℝ) → Y}
    (hP : P ∈ polySubspace S Y) :
    P = 0 ↔ bochnerNorm uniformProdMeasure 2 P = 0 := by
  obtain ⟨d, rfl⟩ := hP
  refine ⟨fun h0 ↦ by rw [h0, bochnerNorm_def]; simp, fun hnorm ↦ ?_⟩
  rw [bochnerNorm_two_sum_tensorLegPoly S d,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hnorm
  ext z; simp only [Pi.zero_apply]
  exact Finset.sum_eq_zero fun n hn ↦ by
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm n hn)), smul_zero]

/-- Two polynomials in $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$ agree everywhere on
$\mathbb{R}^{\mathbb{N}}$ if and only if their $L^2(\varrho)$-distance vanishes. -/
theorem polyCalSSubspace_eq_iff_bochnerNorm_sub_eq_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y}
    {P₁ P₂ : (ℕ → ℝ) → Y} (hP₁ : P₁ ∈ polyCalSSubspace w k Yhat)
    (hP₂ : P₂ ∈ polyCalSSubspace w k Yhat) :
    P₁ = P₂ ↔ bochnerNorm uniformProdMeasure 2 (P₁ - P₂) = 0 := by
  obtain ⟨S', _, _, hsub⟩ := sub_mem_polyCalSSubspace_double hP₁ hP₂
  rw [← sub_eq_zero]; exact polySubspace_eq_zero_iff_bochnerNorm_eq_zero hsub

/-- Nonnegativity of `polyStabilityAlpha`. -/
theorem polyStabilityAlpha_nonneg {Y : Type*} [NormedAddCommGroup Y] [Module ℝ Y]
    (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) (Yhat : Set Y) {m : ℕ} (x : Fin m → (ℕ → ℝ)) :
    0 ≤ polyStabilityAlpha w k Yhat x := by
  classical
  rw [polyStabilityAlpha_def]; split_ifs
  · refine Real.sInf_nonneg fun r ⟨_, _, _, _, _, hr⟩ ↦ ?_
    rw [hr]; exact div_nonneg (Real.sqrt_nonneg _) (bochnerNorm_nonneg _ _ _)
  · exact zero_le_one

/-- Whenever $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$ contains two distinct polynomials,
`polyStabilityAlpha` equals the exact ratio infimum of `Eq. alpha-def`. -/
theorem polyStabilityAlpha_eq_sInf_of_exists {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y} {m : ℕ}
    (x : Fin m → (ℕ → ℝ))
    (hex : ∃ P₁ ∈ polyCalSSubspace w k Yhat, ∃ P₂ ∈ polyCalSSubspace w k Yhat, P₁ ≠ P₂) :
    polyStabilityAlpha w k Yhat x =
      sInf {r : ℝ | ∃ P₁ ∈ polyCalSSubspace w k Yhat, ∃ P₂ ∈ polyCalSSubspace w k Yhat,
        P₁ ≠ P₂ ∧
        r = Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2) /
          bochnerNorm uniformProdMeasure 2 (P₁ - P₂)} := by
  classical
  have hex_norm : ∃ P₁ ∈ polyCalSSubspace w k Yhat, ∃ P₂ ∈ polyCalSSubspace w k Yhat,
      bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ≠ 0 := by
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := hex
    exact ⟨P₁, hP₁, P₂, hP₂, mt (polyCalSSubspace_eq_iff_bochnerNorm_sub_eq_zero hP₁ hP₂).mpr hne⟩
  rw [polyStabilityAlpha_def, ite_eq_left_iff.mpr (fun h ↦ absurd hex_norm h)]
  congr 1; ext r
  exact ⟨fun ⟨P₁, hP₁, P₂, hP₂, hne, hr⟩ ↦ ⟨P₁, hP₁, P₂, hP₂,
      mt (polyCalSSubspace_eq_iff_bochnerNorm_sub_eq_zero hP₁ hP₂).mp hne, hr⟩,
    fun ⟨P₁, hP₁, P₂, hP₂, hne, hr⟩ ↦ ⟨P₁, hP₁, P₂, hP₂,
      mt (polyCalSSubspace_eq_iff_bochnerNorm_sub_eq_zero hP₁ hP₂).mpr hne, hr⟩⟩

/-- `polyStabilityAlpha` unconditionally satisfies `HasPolyEmpiricalLowerBound` on any real
inner-product space `Y` and any coefficient subset `Yhat` (including `{0}`). -/
theorem hasPolyEmpiricalLowerBound_polyStabilityAlpha {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (w : (ℕ →₀ ℕ) → ℝ) (k : ℝ) (Yhat : Set Y) {m : ℕ}
    (x : Fin m → (ℕ → ℝ)) :
    HasPolyEmpiricalLowerBound w k Yhat x (polyStabilityAlpha w k Yhat x) := by
  classical
  intro P₁ hP₁ P₂ hP₂; rw [polyStabilityAlpha_def]; split_ifs with hex
  · by_cases h0 : bochnerNorm uniformProdMeasure 2 (P₁ - P₂) = 0
    · rw [h0, mul_zero]; exact Real.sqrt_nonneg _
    · have hpos := lt_of_le_of_ne (bochnerNorm_nonneg _ _ _) (Ne.symm h0)
      refine (le_div_iff₀ hpos).mp (csInf_le ⟨0, ?_⟩ ⟨P₁, hP₁, P₂, hP₂, h0, rfl⟩)
      rintro r ⟨_, _, _, _, _, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) (bochnerNorm_nonneg _ _ _)
  · push Not at hex
    have h0 := hex P₁ hP₁ P₂ hP₂
    rw [h0, mul_zero, (polyCalSSubspace_eq_iff_bochnerNorm_sub_eq_zero hP₁ hP₂).mpr h0]; simp

/-- Any lower bound `α₀ ≤ 1` satisfying `HasPolyEmpiricalLowerBound` is at most
`polyStabilityAlpha`. -/
theorem le_polyStabilityAlpha_of_hasPolyEmpiricalLowerBound {Y : Type*} [NormedAddCommGroup Y]
    [Module ℝ Y] {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {Yhat : Set Y} {m : ℕ}
    {x : Fin m → (ℕ → ℝ)} {α₀ : ℝ} (hα₁ : α₀ ≤ 1)
    (hlb : HasPolyEmpiricalLowerBound w k Yhat x α₀) :
    α₀ ≤ polyStabilityAlpha w k Yhat x := by
  classical
  rw [polyStabilityAlpha_def]; split_ifs with hex
  · obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hne⟩ := hex
    refine le_csInf ⟨_, ⟨Q₁, hQ₁, Q₂, hQ₂, hne, rfl⟩⟩ fun r ⟨P₁, hP₁, P₂, hP₂, h0, hr⟩ ↦ ?_
    rw [hr]
    exact (le_div_iff₀ (lt_of_le_of_ne (bochnerNorm_nonneg _ _ _) (Ne.symm h0))).mpr
      (hlb P₁ hP₁ P₂ hP₂)
  · exact hα₁

end EmpiricalObjectiveAndAlpha

/-! ### 2. Deterministic Stability Bound Given $\alpha > 0$ (Lemma A.7) -/

section DeterministicAlphaBound

/-- Composing a polynomial in $\mathcal{P}_{\mathcal{S}; \mathcal{Y}}$ with the orthogonal
projection `Yhat.starProjection` maps it into $\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$. -/
theorem starProjection_comp_mem_polyCalSSubspace {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (Yhat : Submodule ℝ Y) [Yhat.HasOrthogonalProjection]
    {w : (ℕ →₀ ℕ) → ℝ} {k : ℝ} {P : (ℕ → ℝ) → Y}
    (hP : P ∈ polyCalSSubspace w k Set.univ) :
    (fun z ↦ Yhat.starProjection (P z)) ∈ polyCalSSubspace w k (Yhat : Set Y) := by
  obtain ⟨S, hS, c, _, rfl⟩ := hP
  refine ⟨S, hS, fun n ↦ Yhat.starProjection (c n), fun n _ ↦ Yhat.starProjection_apply_mem (c n),
    funext fun _ ↦ by simp only [map_sum, map_smul]⟩

private lemma sqrt_sum_norm_add_sq_le {Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    (u v : Fin m → Y) :
    Real.sqrt (∑ i : Fin m, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin m, ‖u i‖ ^ 2) + Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) := by
  simpa only [PiLp.norm_eq_of_L2, WithLp.ofLp_add, Pi.add_apply] using
    norm_add_le (WithLp.toLp 2 u : PiLp 2 fun _ : Fin m ↦ Y) (WithLp.toLp 2 v)

private lemma empRms_add_le {Y : Type*} [NormedAddCommGroup Y] {m : ℕ} (u v : Fin m → Y) :
    Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖u i‖ ^ 2) +
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2) := by
  have hm_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  rw [Real.sqrt_mul hm_nn, Real.sqrt_mul hm_nn, Real.sqrt_mul hm_nn, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_norm_add_sq_le u v) (Real.sqrt_nonneg _)

private lemma bochnerNorm_add_le {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → Y}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    bochnerNorm μ p (f + g) ≤ bochnerNorm μ p f + bochnerNorm μ p g := by
  have hle : eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ := eLpNorm_add_le hp
  have hne := ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  rw [bochnerNorm_def, bochnerNorm_def, bochnerNorm_def,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne hle) hne).mpr hle

private lemma bochnerNorm_top_polySubspace_le {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {μ : Measure (ℕ → ℝ)}
    (hμ : ∀ᵐ z ∂μ, z ∈ hyperrectBox ω) {S : Finset (ℕ →₀ ℕ)} {g : (ℕ → ℝ) → Y}
    (hg : g ∈ polySubspace S Y) :
    bochnerNorm μ ⊤ g ≤
      Real.sqrt (weightedCard (oodWeight ω) S) * bochnerNorm uniformProdMeasure 2 g := by
  obtain ⟨d, rfl⟩ := hg; rw [bochnerNorm_two_sum_tensorLegPoly S d]
  refine bochnerNorm_top_le_of_ae_bound (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  filter_upwards [hμ] with z hz
  have h1 : ‖∑ n ∈ S, tensorLegPoly n z • d n‖ ≤ ∑ n ∈ S, oodWeight ω n * ‖d n‖ :=
    (norm_sum_le S _).trans (Finset.sum_le_sum fun n _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_oodWeight hω n hz) (norm_nonneg _))
  have hle_sqrt := Real.le_sqrt_of_sq_le ((weightedCard_def _ _) ▸
    Finset.sum_mul_sq_le_sq_mul_sq S (oodWeight ω) (fun n ↦ ‖d n‖))
  rw [Real.sqrt_mul (by rw [weightedCard_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    at hle_sqrt
  exact h1.trans hle_sqrt

private lemma memLp_top_polySubspace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {μ : Measure (ℕ → ℝ)}
    (hμ : ∀ᵐ z ∂μ, z ∈ hyperrectBox ω) {S : Finset (ℕ →₀ ℕ)} {g : (ℕ → ℝ) → Y}
    (hg : g ∈ polySubspace S Y) :
    MemLp g ⊤ μ := by
  classical
  obtain ⟨d, rfl⟩ := hg
  have hcont : Continuous fun z : ℕ → ℝ ↦ ∑ n ∈ S, tensorLegPoly n z • d n := by
    induction S using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_tensorLegPoly a).smul continuous_const).add ih
  refine memLp_top_of_bound hcont.aestronglyMeasurable (∑ n ∈ S, oodWeight ω n * ‖d n‖) ?_
  filter_upwards [hμ] with z hz
  exact (norm_sum_le S _).trans (Finset.sum_le_sum fun n _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_oodWeight hω n hz) (norm_nonneg _))

private lemma hyperrectBox_eq_univ_pi (ω : ℕ → ℝ) :
    hyperrectBox ω = Set.univ.pi fun i : ℕ ↦ Set.Icc (-ω i) (ω i) := by
  ext z; simp only [mem_hyperrectBox_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]

/-- Compactness of `hyperrectBox ω` in the product topology on `ℕ → ℝ`. -/
theorem isCompact_hyperrectBox (ω : ℕ → ℝ) : IsCompact (hyperrectBox ω) := by
  rw [hyperrectBox_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem measurableSet_hyperrectBox (ω : ℕ → ℝ) : MeasurableSet (hyperrectBox ω) := by
  rw [hyperrectBox_eq_univ_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Every function continuous on `hyperrectBox ω` belongs to `L^∞(μ; Y)` for any measure `μ`
supported almost everywhere in `hyperrectBox ω`. -/
theorem memLp_top_of_continuousOn_hyperrectBox {Y : Type*} [NormedAddCommGroup Y]
    {ω : ℕ → ℝ} {μ : Measure (ℕ → ℝ)} (hμ : ∀ᵐ z ∂μ, z ∈ hyperrectBox ω)
    {f : (ℕ → ℝ) → Y} (hf : ContinuousOn f (hyperrectBox ω)) :
    MemLp f ⊤ μ := by
  obtain ⟨C, hC⟩ := (isCompact_hyperrectBox ω).exists_bound_of_continuousOn hf
  exact memLp_top_of_bound ((Measure.restrict_eq_self_of_ae_mem hμ) ▸
    hf.aestronglyMeasurable_of_isCompact (μ := μ)
      (isCompact_hyperrectBox ω) (measurableSet_hyperrectBox ω)) C (hμ.mono hC)

theorem memLp_two_of_continuousOn_hyperrectBox {Y : Type*} [NormedAddCommGroup Y]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {f : (ℕ → ℝ) → Y}
    (hf : ContinuousOn f (hyperrectBox ω)) :
    MemLp f 2 uniformProdMeasure := by
  have hsupp := ae_mem_unitCube_uniformProdMeasure.mono (unitCube_subset_hyperrectBox hω)
  obtain ⟨C, hC⟩ := (isCompact_hyperrectBox ω).exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((Measure.restrict_eq_self_of_ae_mem hsupp) ▸
    hf.aestronglyMeasurable_of_isCompact (μ := uniformProdMeasure)
      (isCompact_hyperrectBox ω) (measurableSet_hyperrectBox ω)) C (hsupp.mono hC)

/-- Deterministic Hilbert-valued least-squares bound under `MemLp` integrability hypotheses
(`Lemma lem:poly-least-squares-alpha-bound`). -/
theorem poly_least_squares_alpha_bound_of_memLp {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (Yhat : Submodule ℝ Y) [Yhat.HasOrthogonalProjection]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k σ τ α : ℝ} (hσ : 1 ≤ σ) (hτ : 0 ≤ τ)
    (hα_pos : 0 < α) {m : ℕ} {x : Fin m → (ℕ → ℝ)}
    (hlb : HasPolyEmpiricalLowerBound (oodWeight ω) k (Yhat : Set Y) x α)
    {f fhat : (ℕ → ℝ) → Y} (hf_2 : MemLp f 2 uniformProdMeasure)
    {μ : Measure (ℕ → ℝ)} (hμ_supp : ∀ᵐ z ∂μ, z ∈ hyperrectBox ω) (hf_top : MemLp f ⊤ μ)
    {e y : Fin m → Y} (hy : ∀ i, y i = f (x i) + e i)
    (hfhat : IsApproxMinimizer (empiricalLossSq x y)
      (polyCalSSubspace (oodWeight ω) k (Yhat : Set Y)) σ τ fhat)
    {P : (ℕ → ℝ) → Y} (hP : P ∈ polyCalSSubspace (oodWeight ω) k Set.univ) :
    bochnerNorm μ ⊤ (f - fhat) ≤
      Real.sqrt (2 * k) * (
        bochnerNorm uniformProdMeasure 2 (fun z ↦ f z - Yhat.starProjection (f z)) +
        α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ *
          ∑ i : Fin m, ‖f (x i) - Yhat.starProjection (f (x i))‖ ^ 2) +
        2 * bochnerNorm uniformProdMeasure 2 (f - P) +
        α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) +
        α⁻¹ * (σ + 1) * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) +
        α⁻¹ * τ
      ) + bochnerNorm μ ⊤ (f - P) := by
  let Bf : (ℕ → ℝ) → Y := fun z ↦ Yhat.starProjection (f z)
  let BP : (ℕ → ℝ) → Y := fun z ↦ Yhat.starProjection (P z)
  have hBP_mem := starProjection_comp_mem_polyCalSSubspace Yhat hP
  have hfhat_mem := hfhat.1
  have hP_mem_2 : MemLp P 2 uniformProdMeasure := by
    obtain ⟨S, _, c, _, rfl⟩ := hP; exact memLp_sum_tensorLegPoly S c
  have hfhat_mem_2 : MemLp fhat 2 uniformProdMeasure := by
    obtain ⟨S, _, c, _, rfl⟩ := hfhat_mem; exact memLp_sum_tensorLegPoly S c
  have hBf_mem_2 : MemLp Bf 2 uniformProdMeasure := Yhat.starProjection.comp_memLp' hf_2
  have hBP_mem_2 : MemLp BP 2 uniformProdMeasure := Yhat.starProjection.comp_memLp' hP_mem_2
  have hP_mem_top : MemLp P ⊤ μ := by
    obtain ⟨S, _, c, _, rfl⟩ := hP; exact memLp_top_polySubspace hω hμ_supp ⟨c, rfl⟩
  have hfhat_mem_top : MemLp fhat ⊤ μ := by
    obtain ⟨S, _, c, _, rfl⟩ := hfhat_mem; exact memLp_top_polySubspace hω hμ_supp ⟨c, rfl⟩
  have hL2_proj : bochnerNorm uniformProdMeasure 2 (Bf - BP) ≤
      bochnerNorm uniformProdMeasure 2 (f - P) := by
    refine (ENNReal.toReal_le_toReal (hBf_mem_2.sub hBP_mem_2).eLpNorm_ne_top
      (hf_2.sub hP_mem_2).eLpNorm_ne_top).mpr
        (eLpNorm_mono (hBf_mem_2.sub hBP_mem_2).aestronglyMeasurable fun z ↦ ?_)
    change ‖Yhat.starProjection (f z) - Yhat.starProjection (P z)‖ ≤ ‖f z - P z‖
    rw [← map_sub]; exact Yhat.norm_starProjection_apply_le _
  have hL2_third : bochnerNorm uniformProdMeasure 2 (BP - fhat) ≤
      α⁻¹ * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖BP (x i) - fhat (x i)‖ ^ 2) :=
    (le_inv_mul_iff₀ hα_pos).mpr (by linarith [hlb BP hBP_mem fhat hfhat_mem])
  have hL2_tri : bochnerNorm uniformProdMeasure 2 (f - fhat) ≤
      bochnerNorm uniformProdMeasure 2 (f - Bf) + bochnerNorm uniformProdMeasure 2 (f - P) +
        α⁻¹ * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖BP (x i) - fhat (x i)‖ ^ 2) := by
    rw [show f - fhat = (f - Bf) + ((Bf - BP) + (BP - fhat)) by abel]
    linarith [bochnerNorm_add_le one_le_two (hf_2.sub hBf_mem_2)
      ((hBf_mem_2.sub hBP_mem_2).add (hBP_mem_2.sub hfhat_mem_2)),
      bochnerNorm_add_le one_le_two (hBf_mem_2.sub hBP_mem_2) (hBP_mem_2.sub hfhat_mem_2)]
  let e' : Fin m → Y := fun i ↦ (f (x i) - Bf (x i)) + e i
  have hy_e' : ∀ i, y i = Bf (x i) + e' i := fun i ↦ by rw [hy i]; dsimp only [e']; abel
  have hemp_split : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖BP (x i) - fhat (x i)‖ ^ 2) ≤
      Real.sqrt (empiricalLossSq x y fhat) +
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖BP (x i) - Bf (x i)‖ ^ 2) +
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖e' i‖ ^ 2) := by
    have heq : ∀ i : Fin m, BP (x i) - fhat (x i) =
        (y i - fhat (x i)) + ((BP (x i) - Bf (x i)) + (-e' i)) := fun i ↦ by rw [hy_e' i]; abel
    simp_rw [heq]; rw [empiricalLossSq_apply]
    have h2 := empRms_add_le (fun i ↦ y i - fhat (x i)) (fun i ↦ (BP (x i) - Bf (x i)) + (-e' i))
    have h3 := empRms_add_le (fun i ↦ BP (x i) - Bf (x i)) (fun i ↦ -e' i)
    simp_rw [norm_neg] at h3; linarith
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ
  have hmin_sqrt : Real.sqrt (empiricalLossSq x y fhat) ≤
      σ * Real.sqrt (empiricalLossSq x y BP) + τ := by
    have hsq : (σ * Real.sqrt (empiricalLossSq x y BP)) ^ 2 = σ ^ 2 * empiricalLossSq x y BP := by
      rw [mul_pow, Real.sq_sqrt (empiricalLossSq_nonneg x y BP)]
    have hcr : 0 ≤ 2 * (σ * Real.sqrt (empiricalLossSq x y BP)) * τ := by positivity
    exact (Real.sqrt_le_sqrt (by linarith [hfhat.2 BP hBP_mem, show
      (σ * Real.sqrt (empiricalLossSq x y BP) + τ) ^ 2 =
        (σ * Real.sqrt (empiricalLossSq x y BP)) ^ 2 +
          2 * (σ * Real.sqrt (empiricalLossSq x y BP)) * τ + τ ^ 2 by ring])).trans_eq
      (Real.sqrt_sq (add_nonneg (mul_nonneg hσ0 (Real.sqrt_nonneg _)) hτ))
  have hemp_y_BP : Real.sqrt (empiricalLossSq x y BP) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖BP (x i) - Bf (x i)‖ ^ 2) +
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖e' i‖ ^ 2) := by
    rw [empiricalLossSq_apply]
    simp_rw [show ∀ i : Fin m, y i - BP (x i) = (Bf (x i) - BP (x i)) + e' i from
      fun i ↦ by rw [hy_e' i]; abel]
    have h := empRms_add_le (fun i ↦ Bf (x i) - BP (x i)) e'
    simp_rw [norm_sub_rev (Bf _) (BP _)] at h; exact h
  have hemp_proj_le : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖BP (x i) - Bf (x i)‖ ^ 2) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_sub_rev (BP (x i)) (Bf (x i))]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by change ‖Yhat.starProjection (f (x i)) - Yhat.starProjection (P (x i))‖ ≤ _
            rw [← map_sub]; exact Yhat.norm_starProjection_apply_le _) 2)
      (inv_nonneg.mpr (Nat.cast_nonneg m)))
  have hemp_e'_le : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖e' i‖ ^ 2) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - Bf (x i)‖ ^ 2) +
        Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m := by
    have h1 := empRms_add_le (fun i ↦ f (x i) - Bf (x i)) e
    rw [show (m : ℝ)⁻¹ * ∑ i : Fin m, ‖e i‖ ^ 2 = (∑ i : Fin m, ‖e i‖ ^ 2) / m from
      inv_mul_eq_div _ _, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1
  have hemp_comb : Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖BP (x i) - fhat (x i)‖ ^ 2) ≤
      (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) +
        (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - Bf (x i)‖ ^ 2) +
        (σ + 1) * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) + τ := by
    linarith [hemp_split, hmin_sqrt, mul_le_mul_of_nonneg_left hemp_y_BP hσ0,
      mul_le_mul_of_nonneg_left hemp_proj_le (by linarith : 0 ≤ σ + 1),
      mul_le_mul_of_nonneg_left hemp_e'_le (by linarith : 0 ≤ σ + 1)]
  have hL2_f_fhat : bochnerNorm uniformProdMeasure 2 (f - fhat) ≤
      bochnerNorm uniformProdMeasure 2 (f - Bf) + bochnerNorm uniformProdMeasure 2 (f - P) +
        α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) +
        α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - Bf (x i)‖ ^ 2) +
        α⁻¹ * (σ + 1) * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) + α⁻¹ * τ := by
    linarith [hL2_tri, mul_le_mul_of_nonneg_left hemp_comb (inv_nonneg.mpr hα_pos.le)]
  obtain ⟨S', _, hwS', hP_sub_fhat⟩ := sub_mem_polySubspace_of_mem_polyCalSSubspace hP
    (polyCalSSubspace_mono_set (Set.subset_univ _) hfhat_mem)
  have htop_P_fhat : bochnerNorm μ ⊤ (P - fhat) ≤
      Real.sqrt (2 * k) * bochnerNorm uniformProdMeasure 2 (P - fhat) :=
    (bochnerNorm_top_polySubspace_le hω hμ_supp hP_sub_fhat).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hwS') (bochnerNorm_nonneg _ _ _))
  have hL2_P_fhat : bochnerNorm uniformProdMeasure 2 (P - fhat) ≤
      bochnerNorm uniformProdMeasure 2 (f - P) + bochnerNorm uniformProdMeasure 2 (f - fhat) := by
    rw [show P - fhat = (-(f - P)) + (f - fhat) by abel]
    have h := bochnerNorm_add_le one_le_two (hf_2.sub hP_mem_2).neg (hf_2.sub hfhat_mem_2)
    rwa [bochnerNorm_def, bochnerNorm_def, eLpNorm_neg, ← bochnerNorm_def, ← bochnerNorm_def] at h
  have htop_tri : bochnerNorm μ ⊤ (f - fhat) ≤
      bochnerNorm μ ⊤ (f - P) + bochnerNorm μ ⊤ (P - fhat) := by
    rw [show f - fhat = (f - P) + (P - fhat) by abel]
    exact bochnerNorm_add_le le_top (hf_top.sub hP_mem_top) (hP_mem_top.sub hfhat_mem_top)
  change bochnerNorm μ ⊤ (f - fhat) ≤ Real.sqrt (2 * k) * (
      bochnerNorm uniformProdMeasure 2 (f - Bf) +
      α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - Bf (x i)‖ ^ 2) +
      2 * bochnerNorm uniformProdMeasure 2 (f - P) +
      α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) +
      α⁻¹ * (σ + 1) * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) + α⁻¹ * τ) +
    bochnerNorm μ ⊤ (f - P)
  linarith [htop_tri, htop_P_fhat,
    mul_le_mul_of_nonneg_left hL2_P_fhat (Real.sqrt_nonneg (2 * k)),
    mul_le_mul_of_nonneg_left hL2_f_fhat (Real.sqrt_nonneg (2 * k))]

/-- **Deterministic Hilbert-valued polynomial least-squares stability bound**
(`arXiv_supplement_renamed.tex`, Lemma `lem:poly-least-squares-alpha-bound`): if $\bm{\omega}
\ge \bm{1}$, $f \in C(D_{\bm{\omega}}; \mathcal{Y})$, $\alpha = \mathrm{polyStabilityAlpha} > 0$,
and $\hat{f}$ is a $(\sigma, \tau)$-minimizer of the empirical least-squares objective over
$\mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$, then the $L^\infty_\mu$-error on any measure $\mu$
supported almost everywhere in $D_{\bm{\omega}}$ is controlled uniformly across all
$P \in \mathcal{P}_{\mathcal{S}; \mathcal{Y}}$. -/
theorem poly_least_squares_alpha_bound {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (Yhat : Submodule ℝ Y) [Yhat.HasOrthogonalProjection]
    {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) {k σ τ : ℝ} (hσ : 1 ≤ σ) (hτ : 0 ≤ τ)
    {m : ℕ} {x : Fin m → (ℕ → ℝ)}
    (hα_pos : 0 < polyStabilityAlpha (oodWeight ω) k (Yhat : Set Y) x)
    {f fhat : (ℕ → ℝ) → Y} (hf_cont : ContinuousOn f (hyperrectBox ω))
    {μ : Measure (ℕ → ℝ)} (hμ_supp : ∀ᵐ z ∂μ, z ∈ hyperrectBox ω)
    {e y : Fin m → Y} (hy : ∀ i, y i = f (x i) + e i)
    (hfhat : IsApproxMinimizer (empiricalLossSq x y)
      (polyCalSSubspace (oodWeight ω) k (Yhat : Set Y)) σ τ fhat)
    {P : (ℕ → ℝ) → Y} (hP : P ∈ polyCalSSubspace (oodWeight ω) k Set.univ) :
    let α := polyStabilityAlpha (oodWeight ω) k (Yhat : Set Y) x
    bochnerNorm μ ⊤ (f - fhat) ≤
      Real.sqrt (2 * k) * (
        bochnerNorm uniformProdMeasure 2 (fun z ↦ f z - Yhat.starProjection (f z)) +
        α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ *
          ∑ i : Fin m, ‖f (x i) - Yhat.starProjection (f (x i))‖ ^ 2) +
        2 * bochnerNorm uniformProdMeasure 2 (f - P) +
        α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) +
        α⁻¹ * (σ + 1) * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) +
        α⁻¹ * τ
      ) + bochnerNorm μ ⊤ (f - P) :=
  poly_least_squares_alpha_bound_of_memLp Yhat hω hσ hτ hα_pos
    (hasPolyEmpiricalLowerBound_polyStabilityAlpha (oodWeight ω) k (Yhat : Set Y) x)
    (memLp_two_of_continuousOn_hyperrectBox hω hf_cont) hμ_supp
    (memLp_top_of_continuousOn_hyperrectBox hμ_supp hf_cont) hy hfhat hP

end DeterministicAlphaBound

/-! ### 3. Probabilistic Lower Bound on $\alpha$ via Bounded Riesz RIP (Lemma A.8) -/

section ProbabilisticAlphaBound

private noncomputable def polyRieszFeature (k : ℝ) (z : ℕ → ℝ) (n : polyLambdaFinset k) : ℝ :=
  tensorLegPoly n.1 z

private noncomputable def polySparseSphere (ω : ℕ → ℝ) (k : ℝ) :
    Set (polyLambdaFinset k → ℝ) := by
  classical
  exact {u | (∑ n : polyLambdaFinset k, u n ^ 2) = 1 ∧
    (∑ n ∈ Finset.univ.filter (fun n : polyLambdaFinset k ↦ u n ≠ 0),
      (oodWeight ω n.1) ^ 2) ≤ 2 * k}

private lemma measurable_polyRieszFeature (k : ℝ) : Measurable (polyRieszFeature k) :=
  measurable_pi_iff.mpr fun n ↦ measurable_tensorLegPoly n.1

private lemma abs_polyRieszFeature_ae_le {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) (k : ℝ)
    (n : polyLambdaFinset k) :
    ∀ᵐ z ∂uniformProdMeasure, |polyRieszFeature k z n| ≤ oodWeight ω n.1 :=
  ae_mem_unitCube_uniformProdMeasure.mono fun _ hz ↦
    (abs_tensorLegPoly_le_idWeight hz).trans (idWeight_le_oodWeight hω n.1)

private lemma rieszLinearSecondMoment_polyRieszFeature (k : ℝ) (u : polyLambdaFinset k → ℝ) :
    rieszLinearSecondMoment uniformProdMeasure (polyRieszFeature k) u =
      ∑ n : polyLambdaFinset k, u n ^ 2 := by
  classical
  let d : (ℕ →₀ ℕ) → ℝ := fun m ↦ if hm : m ∈ polyLambdaFinset k then u ⟨m, hm⟩ else 0
  have hd : ∀ n : polyLambdaFinset k, d n.1 = u n := fun n ↦
    dite_eq_left_of_eq_true (eq_true n.2)
  have hfun : (fun z : ℕ → ℝ ↦ (∑ n : polyLambdaFinset k, u n * polyRieszFeature k z n) ^ 2) =
      fun z ↦ ‖∑ m ∈ polyLambdaFinset k, tensorLegPoly m z • d m‖ ^ 2 := by
    ext z; rw [Real.norm_eq_abs, sq_abs]; congr 1
    rw [← Finset.sum_coe_sort (polyLambdaFinset k)]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [polyRieszFeature, hd n, smul_eq_mul, mul_comm]
  change (∫ z, (∑ n : polyLambdaFinset k, u n * polyRieszFeature k z n) ^ 2
      ∂uniformProdMeasure) = ∑ n : polyLambdaFinset k, u n ^ 2
  rw [hfun, integral_norm_sq_sum_tensorLegPoly (polyLambdaFinset k) d,
    ← Finset.sum_coe_sort (polyLambdaFinset k)]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hd n, Real.norm_eq_abs, sq_abs]

private lemma polySparseSphere_nonempty {ω : ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k) :
    (polySparseSphere ω k).Nonempty := by
  classical
  let n₀ : polyLambdaFinset k :=
    ⟨0, mem_polyLambdaFinset_iff.mpr (zero_mem_polyLambda (zero_lt_one.trans_le hk))⟩
  refine ⟨fun n ↦ if n = n₀ then 1 else 0, by simp [n₀], ?_⟩
  have hsub : Finset.univ.filter
      (fun n : polyLambdaFinset k ↦ (if n = n₀ then (1 : ℝ) else 0) ≠ 0) ⊆ {n₀} := fun n hn ↦ by
    by_contra hne; rw [Finset.mem_singleton] at hne
    exact (Finset.mem_filter.mp hn).2 (by simp [hne])
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans ?_
  rw [show (∑ n ∈ ({n₀} : Finset (polyLambdaFinset k)), (oodWeight ω n.1) ^ 2) = 1 by simp [n₀]]
  linarith

/-- Deterministic Parseval reduction on the good Riesz-RIP event: if every vector $u$ in the
$(2k, \bm{w})$-sparse unit sphere satisfies $\frac{1}{4} \le \frac{1}{m} \sum_{i=1}^m \langle
X(x_i), u \rangle^2$, then $\frac{1}{2} \le \mathrm{polyStabilityAlpha}$ simultaneously for all
real inner-product spaces $Y$ and subsets $\hat{\mathcal{Y}} \subseteq Y$. -/
private lemma half_le_polyStabilityAlpha_of_sparseSphere {ω : ℕ → ℝ} {k : ℝ} {m : ℕ}
    {x : Fin m → (ℕ → ℝ)}
    (hx : ∀ u ∈ polySparseSphere ω k,
      1 / 4 ≤ rieszEmpiricalSecondMoment (polyRieszFeature k) x u)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (Yhat : Set Y) :
    1 / 2 ≤ polyStabilityAlpha (oodWeight ω) k Yhat x := by
  classical
  refine le_polyStabilityAlpha_of_hasPolyEmpiricalLowerBound (by norm_num) fun P₁ hP₁ P₂ hP₂ ↦ ?_
  obtain ⟨S', hS'_sub, hwS', c, hdiff⟩ := sub_mem_polyCalSSubspace_double hP₁ hP₂
  let c' : polyLambdaFinset k → Y := fun n ↦ if n.1 ∈ S' then c n.1 else 0
  have hsum_eq : ∀ z : ℕ → ℝ,
      (P₁ - P₂) z = ∑ n : polyLambdaFinset k, tensorLegPoly n.1 z • c' n := fun z ↦ by
    have hsub : ∑ m ∈ S', tensorLegPoly m z • c m =
        ∑ m ∈ polyLambdaFinset k, tensorLegPoly m z • (if m ∈ S' then c m else 0) := by
      rw [← Finset.sum_subset hS'_sub fun m _ hm ↦ by simp [hm]]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
    rw [congrFun hdiff z, hsub, ← Finset.sum_coe_sort (polyLambdaFinset k)]
  have hnorm_L2_sq : bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ^ 2 =
      ∑ n : polyLambdaFinset k, ‖c' n‖ ^ 2 := by
    have hsub : (∑ m ∈ S', ‖c m‖ ^ 2) =
        ∑ m ∈ polyLambdaFinset k, ‖if m ∈ S' then c m else 0‖ ^ 2 := by
      rw [← Finset.sum_subset hS'_sub fun m _ hm ↦ by simp [hm]]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
    rw [hdiff, bochnerNorm_two_sum_tensorLegPoly S' c,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hsub,
      ← Finset.sum_coe_sort (polyLambdaFinset k)]
  let V : Submodule ℝ Y := Submodule.span ℝ (Set.range c')
  have _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range c')
  let eb := stdOrthonormalBasis ℝ V
  let v : polyLambdaFinset k → V := fun n ↦ ⟨c' n, Submodule.subset_span ⟨n, rfl⟩⟩
  let d : Fin (Module.finrank ℝ V) → polyLambdaFinset k → ℝ := fun j n ↦ eb.repr (v n) j
  have hv_norm_sq : ∀ w : V, ‖(w : Y)‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ V), (eb.repr w j) ^ 2 := fun w ↦ by
    have hiso : ‖(w : Y)‖ = ‖eb.repr w‖ := (eb.repr.norm_map w).symm
    rw [hiso, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp_rw [Real.norm_eq_abs, sq_abs]
  have hL2_parseval : bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ^ 2 =
      ∑ j : Fin (Module.finrank ℝ V), ∑ n : polyLambdaFinset k, (d j n) ^ 2 := by
    rw [hnorm_L2_sq, Finset.sum_congr rfl fun n _ ↦ hv_norm_sq (v n), Finset.sum_comm]
  have hemp_parseval : (m : ℝ)⁻¹ * ∑ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ V),
        rieszEmpiricalSecondMoment (polyRieszFeature k) x (d j) := by
    have hpt : ∀ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2 = ∑ j : Fin (Module.finrank ℝ V),
        (∑ n : polyLambdaFinset k, d j n * polyRieszFeature k (x i) n) ^ 2 := fun i ↦ by
      let wi : V := ∑ n : polyLambdaFinset k, tensorLegPoly n.1 (x i) • v n
      have hwi : (wi : Y) = P₁ (x i) - P₂ (x i) := by
        dsimp only [wi]; rw [Submodule.coe_sum]; simpa [Pi.sub_apply] using (hsum_eq (x i)).symm
      rw [← hwi, hv_norm_sq wi]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) ?_
      rw [eb.repr_apply_apply]; dsimp only [wi]; rw [inner_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [real_inner_smul_right, ← eb.repr_apply_apply]; dsimp only [d, polyRieszFeature]; ring
    simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]; rfl
  have hcoord_lb : ∀ j : Fin (Module.finrank ℝ V),
      1 / 4 * (∑ n : polyLambdaFinset k, (d j n) ^ 2) ≤
        rieszEmpiricalSecondMoment (polyRieszFeature k) x (d j) := fun j ↦ by
    set Sj : ℝ := ∑ n : polyLambdaFinset k, (d j n) ^ 2
    by_cases hSj0 : Sj = 0
    · rw [hSj0, mul_zero]; exact rieszEmpiricalSecondMoment_nonneg _ _ _
    · have hSj_pos : 0 < Sj :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hSj0)
      let sj : ℝ := Real.sqrt Sj
      let u : polyLambdaFinset k → ℝ := fun n ↦ sj⁻¹ * d j n
      have hu_mem : u ∈ polySparseSphere ω k := by
        refine ⟨?_, ?_⟩
        · have hsq : (∑ n : polyLambdaFinset k, u n ^ 2) = sj⁻¹ ^ 2 * Sj := by
            dsimp only [u, Sj]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsq, inv_pow, Real.sq_sqrt hSj_pos.le, inv_mul_cancel₀ hSj_pos.ne']
        · have hsub_supp : (Finset.univ.filter fun n : polyLambdaFinset k ↦ u n ≠ 0).image
              Subtype.val ⊆ S' := fun m hm ↦ by
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
            by_contra hmS'
            have hc0 : c' n = 0 := by simp [c', hmS']
            have hv0 : v n = 0 := Subtype.ext hc0
            exact (Finset.mem_filter.mp hn).2 (by simp [u, d, hv0])
          rw [← Finset.sum_image (f := fun m ↦ (oodWeight ω m) ^ 2)
            (fun _ _ _ _ h ↦ Subtype.coe_injective h)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ ↦ sq_nonneg _).trans
            ((weightedCard_def _ _).symm.trans_le hwS')
      have hemp_scale : rieszEmpiricalSecondMoment (polyRieszFeature k) x u =
          Sj⁻¹ * rieszEmpiricalSecondMoment (polyRieszFeature k) x (d j) := by
        change (m : ℝ)⁻¹ * ∑ i : Fin m,
              (∑ n : polyLambdaFinset k, sj⁻¹ * d j n * polyRieszFeature k (x i) n) ^ 2 =
            Sj⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m,
              (∑ n : polyLambdaFinset k, d j n * polyRieszFeature k (x i) n) ^ 2)
        have hsum_scale : ∀ i : Fin m,
            (∑ n : polyLambdaFinset k, sj⁻¹ * d j n * polyRieszFeature k (x i) n) ^ 2 =
              Sj⁻¹ * (∑ n : polyLambdaFinset k, d j n * polyRieszFeature k (x i) n) ^ 2 :=
          fun i ↦ by
            rw [show (∑ n : polyLambdaFinset k, sj⁻¹ * d j n * polyRieszFeature k (x i) n) =
              sj⁻¹ * ∑ n : polyLambdaFinset k, d j n * polyRieszFeature k (x i) n by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
              mul_pow, inv_pow, Real.sq_sqrt hSj_pos.le]
        simp_rw [hsum_scale, ← Finset.mul_sum]; ring
      have hmul := mul_le_mul_of_nonneg_left (hemp_scale ▸ hx u hu_mem) hSj_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hSj_pos.ne', one_mul, mul_comm Sj (1 / 4)] at hmul
  have hsum_lb : 1 / 4 * bochnerNorm uniformProdMeasure 2 (P₁ - P₂) ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖P₁ (x i) - P₂ (x i)‖ ^ 2 := by
    rw [hL2_parseval, hemp_parseval, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hcoord_lb j
  have hsqrt := Real.sqrt_le_sqrt hsum_lb
  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_sq (bochnerNorm_nonneg _ _ _)] at hsqrt

/-- **Probabilistic lower bound on $\alpha$** (`arXiv_supplement_renamed.tex`, Lemma
`lem:alpha-bound-prob`): there exists a universal constant $c \ge 1 / \log^4(2) > 0$ such that
whenever $k \ge 1$, $0 < \epsilon < 1$, $\bm{\omega} \ge \bm{1}$, and
$m \ge c k (\log^4(2k) + \log(1 / \epsilon))$, there exists a measurable sample event
$E_{\mathrm{rip}}$ (independent of $Y$ and $\hat{\mathcal{Y}}$) of $\varrho^{\otimes m}$-probability
at least $1 - \epsilon$ on which $\frac{1}{2} \le \mathrm{polyStabilityAlpha}$ holds simultaneously
for all real inner-product spaces $Y$ and subsets $\hat{\mathcal{Y}} \subseteq Y$. -/
theorem exists_sample_const_alpha_prob_bound.{u} :
    ∃ c_sample : ℝ, 1 / (Real.log 2) ^ 4 ≤ c_sample ∧ 0 < c_sample ∧
      ∀ {ω : ℕ → ℝ}, (∀ j, 1 ≤ ω j) →
      ∀ {k ε_prob : ℝ}, 1 ≤ k → 0 < ε_prob → ε_prob < 1 →
      ∀ {m : ℕ}, c_sample * k * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob)) ≤ m →
      ∃ E_rip : Set (Fin m → (ℕ → ℝ)),
        MeasurableSet E_rip ∧
        1 - ε_prob ≤ (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)).real E_rip ∧
        ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (Yhat : Set Y),
          (∀ x ∈ E_rip, 1 / 2 ≤ polyStabilityAlpha (oodWeight ω) k Yhat x) ∧
          (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure))
            {x | polyStabilityAlpha (oodWeight ω) k Yhat x < 1 / 2} ≤
              ENNReal.ofReal ε_prob := by
  obtain ⟨κ, c₀, c₁, c₂, hκ, hc₀, hc₁, hc₂, hrip⟩ :=
    ProbabilityTheory.bounded_riesz_system_rip.{0, 0}
  let δ : ℝ := min (1 / 2) (min (κ / 2) (3 / (8 * c₁)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hκ) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_κ : δ < κ := (min_le_right _ _ |>.trans (min_le_left _ _)).trans_lt (half_lt_self hκ)
  have hδ_c₁ : 2 * c₁ * δ ≤ 3 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ 3 / (8 * c₁)) (by positivity : 0 ≤ 2 * c₁)
    linarith [show (2 * c₁) * (3 / (8 * c₁)) = 3 / 4 by field_simp [hc₁.ne']; ring]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_inv_δ_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two ((le_div_iff₀ hδ_pos).mpr (by linarith)))
  let A_const : ℝ := c₀ * δ⁻¹ ^ 2 * 2 * (4 * (1 / Real.log 2 + 1) ^ 2) *
    (1 + Real.log (1 / δ) / Real.log 2) ^ 2 * (Real.log (1 / δ)) ^ 2
  let B_const : ℝ := (2 / (c₂ * δ ^ 2)) * max (1 / (Real.log 2) ^ 3) 1
  let c_sample : ℝ := max (1 / (Real.log 2) ^ 4) (max A_const B_const)
  have hc_ge : 1 / (Real.log 2) ^ 4 ≤ c_sample := le_max_left _ _
  refine ⟨c_sample, hc_ge, (by positivity : 0 < 1 / (Real.log 2) ^ 4).trans_le hc_ge,
    fun {ω} hω {k ε_prob} hk hε_pos hε_lt1 {m} hm ↦ ?_⟩
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have _ : Nonempty (polyLambdaFinset k) := nonempty_polyLambdaFinset hk_pos
  let wI : polyLambdaFinset k → ℝ := fun n ↦ oodWeight ω n.1
  let X := polyRieszFeature k
  let T := polySparseSphere ω k
  have hwI : ∀ n : polyLambdaFinset k, 1 ≤ wI n := fun n ↦ one_le_oodWeight hω n.1
  have hX_meas : Measurable X := measurable_polyRieszFeature k
  have hX_bdd := abs_polyRieszFeature_ae_le hω k
  have hT_ne : T.Nonempty := polySparseSphere_nonempty hk
  have hT_ball : T ⊆ weightedL1Ball wI (2 * k) := by
    refine Subset.trans ?_ (sparseSupport_subset_weightedL1Ball wI (2 * k) (by linarith))
    exact fun _ hu ↦ ⟨hu.1.le, hu.2⟩
  set L : ℝ := Real.log (2 * k)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith)
  have hL_pos : 0 < L := hlog2_pos.trans_le hL_ge
  have hlog_eps_pos : 0 < Real.log (1 / ε_prob) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
  have hm_rip : c₀ * δ⁻¹ ^ 2 * (2 * k) *
      Real.log (Real.exp 1 * Fintype.card (polyLambdaFinset k)) *
      (Real.log (2 * k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ m := by
    rw [Fintype.card_coe]
    have hcard_log : Real.log (Real.exp 1 * (polyLambdaFinset k).card) ≤
        4 * (1 / Real.log 2 + 1) ^ 2 * L ^ 2 := by
      have h1 := log_exp_card_polyLambda_le_two_mul hk
      rw [show Real.log (2 * Real.exp 1 * k) = 1 + L by
        rw [show 2 * Real.exp 1 * k = Real.exp 1 * (2 * k) by ring,
          Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]] at h1
      have h1_le : 1 ≤ (1 / Real.log 2) * L :=
        (by field_simp [hlog2_pos.ne'] : (1 : ℝ) = (1 / Real.log 2) * Real.log 2).trans_le
          (mul_le_mul_of_nonneg_left hL_ge (by positivity))
      have hsq := pow_le_pow_left₀ (by positivity)
        (by linarith : 1 + L ≤ (1 / Real.log 2 + 1) * L) 2
      linarith [show 4 * ((1 / Real.log 2 + 1) * L) ^ 2 =
        4 * (1 / Real.log 2 + 1) ^ 2 * L ^ 2 by ring]
    have hkd_log : (Real.log (2 * k / δ)) ^ 2 ≤
        (1 + Real.log (1 / δ) / Real.log 2) ^ 2 * L ^ 2 := by
      rw [show 2 * k / δ = (2 * k) * (1 / δ) by ring,
        Real.log_mul (by positivity) (by positivity), ← mul_pow]
      have hd_le : Real.log (1 / δ) ≤ (Real.log (1 / δ) / Real.log 2) * L :=
        (by field_simp [hlog2_pos.ne'] :
          Real.log (1 / δ) = (Real.log (1 / δ) / Real.log 2) * Real.log 2).trans_le
            (mul_le_mul_of_nonneg_left hL_ge (by positivity))
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hprod := (mul_le_mul hcard_log hkd_log (sq_nonneg _) (by positivity)).trans_eq
      (by ring : (4 * (1 / Real.log 2 + 1) ^ 2 * L ^ 2) *
        ((1 + Real.log (1 / δ) / Real.log 2) ^ 2 * L ^ 2) =
        (4 * (1 / Real.log 2 + 1) ^ 2) * (1 + Real.log (1 / δ) / Real.log 2) ^ 2 * L ^ 4)
    have hA_le_c : A_const ≤ c_sample := (le_max_left _ _).trans (le_max_right _ _)
    have hlhs : c₀ * δ⁻¹ ^ 2 * (2 * k) * Real.log (Real.exp 1 * (polyLambdaFinset k).card) *
        (Real.log (2 * k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 ≤ A_const * k * L ^ 4 := by
      rw [show c₀ * δ⁻¹ ^ 2 * (2 * k) * Real.log (Real.exp 1 * (polyLambdaFinset k).card) *
          (Real.log (2 * k / δ)) ^ 2 * (Real.log (1 / δ)) ^ 2 =
        (c₀ * δ⁻¹ ^ 2 * 2 * (Real.log (1 / δ)) ^ 2 * k) *
          (Real.log (Real.exp 1 * (polyLambdaFinset k).card) *
            (Real.log (2 * k / δ)) ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq
        (by dsimp only [A_const]; ring)
    exact hlhs.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hA_le_c hk_pos.le)
      (by linarith : L ^ 4 ≤ L ^ 4 + Real.log (1 / ε_prob)) (by positivity)
      (by positivity)).trans hm)
  have htail_le : 2 * Real.exp (-c₂ * δ ^ 2 * m / (2 * k)) ≤ ε_prob := by
    have hB_le_c : B_const ≤ c_sample := (le_max_right _ _).trans (le_max_right _ _)
    have hlog2_le_L4 : Real.log 2 ≤ (1 / (Real.log 2) ^ 3) * L ^ 4 :=
      (by field_simp [hlog2_pos.ne'] :
        Real.log 2 = (1 / (Real.log 2) ^ 3) * (Real.log 2) ^ 4).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2_pos.le hL_ge 4) (by positivity))
    have hlog_two_div : Real.log (2 / ε_prob) ≤
        max (1 / (Real.log 2) ^ 3) 1 * (L ^ 4 + Real.log (1 / ε_prob)) := by
      rw [show 2 / ε_prob = 2 * (1 / ε_prob) by ring, Real.log_mul two_ne_zero (by positivity)]
      have h1 := hlog2_le_L4.trans
        (mul_le_mul_of_nonneg_right (le_max_left (1 / (Real.log 2) ^ 3) 1) (by positivity))
      have h2 := le_mul_of_one_le_left hlog_eps_pos.le
        (le_max_right (1 / (Real.log 2) ^ 3) 1)
      linarith
    have hm_tail : (2 / (c₂ * δ ^ 2)) * k * Real.log (2 / ε_prob) ≤ m :=
      (mul_le_mul_of_nonneg_left hlog_two_div (by positivity)).trans
        ((by dsimp only [B_const]; ring :
          (2 / (c₂ * δ ^ 2)) * k *
            (max (1 / (Real.log 2) ^ 3) 1 * (L ^ 4 + Real.log (1 / ε_prob))) =
            B_const * k * (L ^ 4 + Real.log (1 / ε_prob))).le.trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_le_c hk_pos.le)
            (by positivity)).trans hm))
    have hexp_arg : -c₂ * δ ^ 2 * m / (2 * k) ≤ Real.log (ε_prob / 2) := by
      rw [show Real.log (ε_prob / 2) = -Real.log (2 / ε_prob) by rw [← Real.log_inv, inv_div],
        div_le_iff₀ (by positivity : 0 < 2 * k)]
      have hmul := (div_le_iff₀ (by positivity : 0 < c₂ * δ ^ 2)).mp
        ((by ring : (2 * k * Real.log (2 / ε_prob)) / (c₂ * δ ^ 2) =
          (2 / (c₂ * δ ^ 2)) * k * Real.log (2 / ε_prob)).le.trans hm_tail)
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) zero_le_two).trans_eq
      (by rw [Real.exp_log (by positivity)]; ring)
  let E_rip : Set (Fin m → (ℕ → ℝ)) := boundedRieszRIPEvent uniformProdMeasure X T m δ c₁
  have hE_meas : MeasurableSet E_rip := measurableSet_boundedRieszRIPEvent hX_meas hX_bdd T m δ c₁
  have hprob_rip :=
    hrip hwI hX_meas hX_bdd (by linarith : 1 ≤ 2 * k) hT_ne hT_ball hδ_pos hδ_half hδ_lt_κ hm_rip
  have hprob_ge : 1 - ε_prob ≤ (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)).real E_rip := by
    linarith [hprob_rip, htail_le]
  have hsup_le1 : rieszSupSecondMoment uniformProdMeasure X T ≤ 1 := by
    have _ : Nonempty T := hT_ne.to_subtype
    exact ciSup_le fun u ↦ (rieszLinearSecondMoment_polyRieszFeature k u.1).trans_le u.2.1.le
  refine ⟨E_rip, hE_meas, hprob_ge, fun {Y} _ _ Yhat ↦ ?_⟩
  have hgood : ∀ x ∈ E_rip, 1 / 2 ≤ polyStabilityAlpha (oodWeight ω) k Yhat x := fun x hx ↦
    half_le_polyStabilityAlpha_of_sparseSphere (fun u hu ↦ by
      have hbd := (abs_le.mp (hx u hu)).1
      rw [rieszLinearSecondMoment_polyRieszFeature k u, hu.1] at hbd
      nlinarith [hbd, hsup_le1, hδ_c₁, mul_nonneg hc₁.le hδ_pos.le]) Yhat
  let P_m := Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)
  have hsub_compl : {x | polyStabilityAlpha (oodWeight ω) k Yhat x < 1 / 2} ⊆ E_ripᶜ :=
    fun x hx hxE ↦ not_le_of_gt hx (hgood x hxE)
  have hcompl_real : P_m.real E_ripᶜ ≤ ε_prob := by
    rw [probReal_compl_eq_one_sub hE_meas]; linarith [hprob_ge]
  exact ⟨hgood, (measure_mono hsub_compl).trans
    ((ofReal_measureReal (measure_ne_top P_m _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hcompl_real))⟩

end ProbabilisticAlphaBound

/-! ### 4. Hilbert-Valued Polynomial Least-Squares Generalization (Theorem A.6) -/

section HilbertOptimizedLeastSquares

private lemma markov_empRms_prob_bound {Y : Type*} [NormedAddCommGroup Y] {m : ℕ} (hm : 1 ≤ m)
    {g : (ℕ → ℝ) → Y} (hg : MemLp g 2 uniformProdMeasure) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E_markov : Set (Fin m → (ℕ → ℝ)),
      MeasurableSet E_markov ∧
      (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)) E_markovᶜ ≤ ENNReal.ofReal δ ∧
      ∀ x ∈ E_markov,
        Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖g (x i)‖ ^ 2) ≤
          bochnerNorm uniformProdMeasure 2 g / Real.sqrt δ := by
  let P_m : Measure (Fin m → (ℕ → ℝ)) := Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)
  have hgm : AEMeasurable (fun z ↦ ‖g z‖) uniformProdMeasure :=
    hg.aestronglyMeasurable.norm.aemeasurable
  let u : (ℕ → ℝ) → ℝ := hgm.mk (fun z ↦ ‖g z‖)
  have hu_meas : Measurable u := hgm.measurable_mk
  have hu_ae : (fun z ↦ ‖g z‖) =ᵐ[uniformProdMeasure] u := hgm.ae_eq_mk
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hu_ae)
  let N_all : Set (Fin m → (ℕ → ℝ)) := ⋃ i : Fin m, Function.eval i ⁻¹' N₀
  have hNall_meas : MeasurableSet N_all :=
    MeasurableSet.iUnion fun i ↦ hN₀_meas.preimage (measurable_pi_apply i)
  have hNall_null : P_m N_all = 0 :=
    measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null _ hN₀_null
  let Z : (Fin m → (ℕ → ℝ)) → ℝ := fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (u (x i)) ^ 2
  have hZ_meas : Measurable Z := (Finset.measurable_sum Finset.univ fun i _ ↦
    (hu_meas.comp (measurable_pi_apply i)).pow_const 2).const_mul _
  have hZ_nn : ∀ x, 0 ≤ Z x := fun _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  set B : ℝ := bochnerNorm uniformProdMeasure 2 g
  have hB_nn : 0 ≤ B := bochnerNorm_nonneg _ _ _
  let t : ℝ := B ^ 2 / δ
  let E_markov : Set (Fin m → (ℕ → ℝ)) := {x | Z x ≤ t} \ N_all
  have hE_meas : MeasurableSet E_markov :=
    (measurableSet_le hZ_meas measurable_const).diff hNall_meas
  have hmap_i : ∀ i : Fin m, Measure.map (Function.eval i) P_m = uniformProdMeasure := fun i ↦ by
    rw [Measure.pi_map_eval]; simp [measure_univ]
  let u2 : (ℕ → ℝ) → ℝ := fun z ↦ (u z) ^ 2
  have hu2_meas : Measurable u2 := hu_meas.pow_const 2
  have hu2_ae : (fun z ↦ ‖g z‖ ^ 2) =ᵐ[uniformProdMeasure] u2 :=
    hu_ae.mono fun _ hz ↦ congrArg (· ^ 2) hz
  have hu2_eq : ∫ z, u2 z ∂uniformProdMeasure = B ^ 2 := by
    rw [← integral_congr_ae hu2_ae, ← bochnerNorm_two_sq_eq_integral hg]
  have hi_int : ∀ i : Fin m, Integrable (fun x : Fin m → (ℕ → ℝ) ↦ u2 (x i)) P_m := fun i ↦
    (integrable_map_measure hu2_meas.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp
      (by rw [hmap_i i]; exact (hg.integrable_norm_pow two_ne_zero).congr hu2_ae)
  have hi_eq : ∀ i : Fin m, ∫ x, u2 (x i) ∂P_m = B ^ 2 := fun i ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmap_i i]; exact hu2_meas.aestronglyMeasurable), hmap_i i, hu2_eq]
  have hsum_int_eq : ∀ s : Finset (Fin m),
      Integrable (fun x : Fin m → (ℕ → ℝ) ↦ ∑ i ∈ s, u2 (x i)) P_m ∧
      ∫ x, (∑ i ∈ s, u2 (x i)) ∂P_m = s.card * B ^ 2 := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        have heq : (fun x : Fin m → (ℕ → ℝ) ↦ ∑ i ∈ insert a s, u2 (x i)) =
            (fun x ↦ u2 (x a)) + (fun x ↦ ∑ i ∈ s, u2 (x i)) := by
          ext x; simp [Finset.sum_insert ha]
        rw [heq]; refine ⟨(hi_int a).add ih.1, ?_⟩
        change (∫ x, u2 (x a) + ∑ i ∈ s, u2 (x i) ∂P_m) = ((insert a s).card : ℝ) * B ^ 2
        rw [integral_add (hi_int a) ih.1, hi_eq a, ih.2, Finset.card_insert_of_notMem ha,
          Nat.cast_add, Nat.cast_one]; ring
  have hZ_int : Integrable Z P_m := (hsum_int_eq Finset.univ).1.const_mul _
  have hZ_int_eq : ∫ x, Z x ∂P_m = B ^ 2 := by
    change ∫ x, (m : ℝ)⁻¹ * ∑ i ∈ Finset.univ, u2 (x i) ∂P_m = B ^ 2
    rw [integral_const_mul, (hsum_int_eq Finset.univ).2, Finset.card_univ, Fintype.card_fin]
    field_simp [show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  have htail_le : P_m {x | t < Z x} ≤ ENNReal.ofReal δ := by
    by_cases hB0 : B = 0
    · have hZ_ae0 := (integral_eq_zero_iff_of_nonneg hZ_nn hZ_int).mp (by simp [hZ_int_eq, hB0])
      have hsub0 : {x | t < Z x} ⊆ {x | ¬ Z x = 0} := fun x hx ↦ by
        rw [Set.mem_ofPred, show t = 0 by simp [t, hB0]] at hx; exact ne_of_gt hx
      rw [measure_mono_null hsub0 (ae_iff.mp hZ_ae0)]; exact bot_le
    · have ht_pos : 0 < t := div_pos (sq_pos_of_pos (lt_of_le_of_ne hB_nn (Ne.symm hB0))) hδ
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall hZ_nn) hZ_int t
      rw [hZ_int_eq, show B ^ 2 = t * δ by dsimp only [t]; field_simp [hδ.ne']] at hmarkov
      exact (measure_mono fun _ hx ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hx))).trans
        ((ofReal_measureReal (measure_ne_top P_m _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hmarkov ht_pos)))
  have hcompl_sub : E_markovᶜ ⊆ {x | t < Z x} ∪ N_all := fun x hx ↦ by
    by_cases hxN : x ∈ N_all
    · exact Or.inr hxN
    · exact Or.inl (Set.mem_ofPred.mpr (lt_of_not_ge fun hle ↦ hx ⟨Set.mem_ofPred.mpr hle, hxN⟩))
  have hcompl_le : P_m E_markovᶜ ≤ ENNReal.ofReal δ := (measure_mono hcompl_sub).trans
    ((measure_union_le _ _).trans (by rw [hNall_null, add_zero]; exact htail_le))
  refine ⟨E_markov, hE_meas, hcompl_le, fun x ⟨hx_le, hx_notN⟩ ↦ ?_⟩
  have hpt_eq : ∀ i : Fin m, ‖g (x i)‖ = u (x i) := fun i ↦ by
    by_contra hne; exact hx_notN (Set.mem_iUnion.mpr ⟨i, hN₀_sub hne⟩)
  rw [show (m : ℝ)⁻¹ * ∑ i : Fin m, ‖g (x i)‖ ^ 2 = Z x by dsimp only [Z]; simp_rw [hpt_eq]]
  exact (Real.sqrt_le_sqrt hx_le).trans_eq
    (by dsimp only [t]; rw [Real.sqrt_div (sq_nonneg B), Real.sqrt_sq hB_nn])

private lemma exists_truncation_polyCalSSubspace_bounds {b ω : ℕ → ℝ} {ε p : ℝ}
    (hcond : ExtrapCondMonotone b ω ε p) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ {k : ℝ}, 1 ≤ k →
      ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
        {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
      ∃ P ∈ polyCalSSubspace (oodWeight ω) k Set.univ,
        bochnerNorm uniformProdMeasure 2 (f - P) ≤ C_f * k ^ (1 / 2 - 1 / p) ∧
        ∀ {μ : Measure (ℕ → ℝ)}, (∀ᵐ z ∂μ, z ∈ hyperrectBox ω) →
          bochnerNorm μ ⊤ (f - P) ≤ C_f * k ^ (1 - 1 / p) := by
  classical
  have hmain := hcond.toMain
  have hp0 : 0 < p := hmain.1; have hp1 : p < 1 := hmain.2.1
  have hε : 0 < ε := hmain.2.2.1; have hω : ∀ j, 1 ≤ ω j := hmain.2.2.2.2.1
  have hw0 : ∀ n : ℕ →₀ ℕ, 0 ≤ oodWeight ω n := fun n ↦ zero_le_one.trans (one_le_oodWeight hω n)
  obtain ⟨C₁, hC₁_nn, hS_all⟩ := weighted_summability_coeffics_1 hmain
  obtain ⟨C₂, hC₂_nn, hT_all⟩ := weighted_summability_coeffics_2 hcond
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun {k} hk {Y} _ _ _ {f} hf ↦ ?_⟩
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨S, hwS, hSf⟩ := hS_all k hk_pos
  obtain ⟨T, hT_anch, hT_card, hTf⟩ := hT_all (Nat.ceil k) (Nat.one_le_ceil_iff.mpr hk_pos)
  have hT_sub : T ⊆ polyLambdaFinset k :=
    subset_polyLambdaFinset_of_isAnchoredIndexSet hT_anch hT_card
  let S₁ : Finset (ℕ →₀ ℕ) := S ∩ polyLambdaFinset k
  have hS₁_w : weightedCard (oodWeight ω) S₁ ≤ weightedCard (oodWeight ω) S := by
    simp only [weightedCard_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ sq_nonneg _
  have hS₁_mem : S₁ ∈ polyCalS (oodWeight ω) k :=
    ⟨fun _ hn ↦ mem_polyLambdaFinset_iff.mp (Finset.mem_inter.mp hn).2, hS₁_w.trans hwS⟩
  let P : (ℕ → ℝ) → Y := partialLegExpansion f S₁
  have hP_mem : P ∈ polyCalSSubspace (oodWeight ω) k Set.univ :=
    ⟨S₁, hS₁_mem, legCoeff f, fun _ _ ↦ Set.mem_univ _, rfl⟩
  let c := legCoeff f
  have hpt_split : ∀ n : ℕ →₀ ℕ,
      (‖(c - truncSeq S₁ c) n‖ ≤ ‖(c - truncSeq S c) n‖ + ‖(c - truncSeq T c) n‖) ∧
      (‖(c - truncSeq S₁ c) n‖ ^ 2 ≤
        ‖(c - truncSeq S c) n‖ ^ 2 + ‖(c - truncSeq T c) n‖ ^ 2) := fun n ↦ by
    rw [sub_truncSeq_apply, sub_truncSeq_apply, sub_truncSeq_apply]
    by_cases hn1 : n ∈ S₁
    · simp only [hn1, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact ⟨by positivity, by positivity⟩
    · by_cases hnS : n ∈ S
      · have hnT : n ∉ T := fun ht ↦ hn1 (Finset.mem_inter.mpr ⟨hnS, hT_sub ht⟩)
        simp [hn1, hnS, hnT]
      · simp [hn1, hnS, norm_nonneg _, sq_nonneg _]
  obtain ⟨hc_lp, _, hSq⟩ := hSf hf; obtain ⟨_, _, hTq⟩ := hTf hf
  have h1p_gt1 : 1 < 1 / p := one_lt_one_div hp0 hp1
  have hS2 := hSq 2 (hp1.trans one_lt_two).le; have hT2 := hTq 2 (hp1.trans one_lt_two).le
  have hceil_rpow2 : (Nat.ceil k : ℝ) ^ (1 / 2 - 1 / p) ≤ k ^ (1 / 2 - 1 / p) :=
    Real.rpow_le_rpow_of_nonpos hk_pos (Nat.le_ceil k) (by linarith)
  have hsum_S2 : Summable (fun n : ℕ →₀ ℕ ↦ ‖(c - truncSeq S c) n‖ ^ 2) := by
    simpa [inWeightedLpw_iff] using hS2.1
  have hsum_T2 : Summable (fun n : ℕ →₀ ℕ ↦ ‖(c - truncSeq T c) n‖ ^ 2) := by
    simpa [inWeightedLpw_iff] using hT2.1
  have hsum_S₁2 : Summable (fun n : ℕ →₀ ℕ ↦ ‖(c - truncSeq S₁ c) n‖ ^ 2) :=
    (hsum_S2.add hsum_T2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ (hpt_split n).2
  have hnorm2_eq : ∀ U : Finset (ℕ →₀ ℕ), weightedLpwNorm 2 (oodWeight ω) (c - truncSeq U c) =
      Real.sqrt (∑' n : ℕ →₀ ℕ, ‖(c - truncSeq U c) n‖ ^ 2) := fun U ↦ by
    rw [weightedLpwNorm_def, Real.sqrt_eq_rpow]; simp
  have hL2_le : bochnerNorm uniformProdMeasure 2 (f - P) ≤ (C₁ + C₂) * k ^ (1 / 2 - 1 / p) := by
    rw [bochnerNorm_two_sub_partialLegExpansion_eq_weightedLpwNorm
      (memLp_two_of_mem_UnitHoloBall hε hf) (oodWeight ω) S₁, hnorm2_eq S₁]
    have h1 := (hsum_S₁2.tsum_le_tsum (fun n ↦ (hpt_split n).2) (hsum_S2.add hsum_T2)).trans_eq
      (hsum_S2.tsum_add hsum_T2)
    have hsq : ∀ U, (weightedLpwNorm 2 (oodWeight ω) (c - truncSeq U c)) ^ 2 =
        ∑' n : ℕ →₀ ℕ, ‖(c - truncSeq U c) n‖ ^ 2 := fun U ↦ by
      rw [hnorm2_eq U, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
    have hA_nn := weightedLpwNorm_nonneg 2 (oodWeight ω) (c - truncSeq S c) hw0
    have hB_nn := weightedLpwNorm_nonneg 2 (oodWeight ω) (c - truncSeq T c) hw0
    have hsqrt_le : Real.sqrt (∑' n : ℕ →₀ ℕ, ‖(c - truncSeq S₁ c) n‖ ^ 2) ≤
        weightedLpwNorm 2 (oodWeight ω) (c - truncSeq S c) +
          weightedLpwNorm 2 (oodWeight ω) (c - truncSeq T c) :=
      (Real.sqrt_le_sqrt (by nlinarith [hsq S, hsq T])).trans_eq
        (Real.sqrt_sq (add_nonneg hA_nn hB_nn))
    linarith [hsqrt_le, hS2.2, hT2.2.trans (mul_le_mul_of_nonneg_left hceil_rpow2 hC₂_nn)]
  have hS1 := hSq 1 hp1.le; have hT1 := hTq 1 hp1.le
  have hceil_rpow1 : (Nat.ceil k : ℝ) ^ (1 / 1 - 1 / p) ≤ k ^ (1 / 1 - 1 / p) :=
    Real.rpow_le_rpow_of_nonpos hk_pos (Nat.le_ceil k) (by linarith)
  have hsum_S1 : Summable (fun n : ℕ →₀ ℕ ↦ oodWeight ω n * ‖(c - truncSeq S c) n‖) := by
    simpa [inWeightedLpw_iff, show (2 : ℝ) - 1 = 1 by norm_num] using hS1.1
  have hsum_T1 : Summable (fun n : ℕ →₀ ℕ ↦ oodWeight ω n * ‖(c - truncSeq T c) n‖) := by
    simpa [inWeightedLpw_iff, show (2 : ℝ) - 1 = 1 by norm_num] using hT1.1
  have hpt_w1 : ∀ n : ℕ →₀ ℕ, oodWeight ω n * ‖(c - truncSeq S₁ c) n‖ ≤
      oodWeight ω n * ‖(c - truncSeq S c) n‖ + oodWeight ω n * ‖(c - truncSeq T c) n‖ :=
    fun n ↦ by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt_split n).1 (hw0 n)
  have hsum_S₁1 : Summable (fun n : ℕ →₀ ℕ ↦ oodWeight ω n * ‖(c - truncSeq S₁ c) n‖) :=
    (hsum_S1.add hsum_T1).of_nonneg_of_le (fun n ↦ mul_nonneg (hw0 n) (norm_nonneg _)) hpt_w1
  have hnorm1_eq : ∀ U : Finset (ℕ →₀ ℕ), weightedLpwNorm 1 (oodWeight ω) (c - truncSeq U c) =
      ∑' n : ℕ →₀ ℕ, oodWeight ω n * ‖(c - truncSeq U c) n‖ := fun U ↦ by
    simp [weightedLpwNorm_def, show (2 : ℝ) - 1 = 1 by norm_num]
  have hw1_S₁_le : weightedLpwNorm 1 (oodWeight ω) (c - truncSeq S₁ c) ≤
      (C₁ + C₂) * k ^ (1 - 1 / p) := by
    have htsum1 : weightedLpwNorm 1 (oodWeight ω) (c - truncSeq S₁ c) ≤
        weightedLpwNorm 1 (oodWeight ω) (c - truncSeq S c) +
          weightedLpwNorm 1 (oodWeight ω) (c - truncSeq T c) := by
      rw [hnorm1_eq S₁, hnorm1_eq S, hnorm1_eq T]
      exact (hsum_S₁1.tsum_le_tsum hpt_w1 (hsum_S1.add hsum_T1)).trans_eq
        (hsum_S1.tsum_add hsum_T1)
    have hT1_k := hT1.2.trans (mul_le_mul_of_nonneg_left hceil_rpow1 hC₂_nn)
    have hS1_k := hS1.2
    rw [one_div_one] at hT1_k hS1_k; linarith
  exact ⟨P, hP_mem, hL2_le, fun {μ} hμ_supp ↦
    (bochnerNorm_top_sub_partialLegExpansion_le hω hμ_supp
      (fun x hx n ↦ abs_tensorLegPoly_le_oodWeight hω n hx)
      (hasSum_legCoeff_tensorLegPoly_of_mem_UnitHoloBall hmain hf)
      (inWeightedLpw_of_le hp0 hp1.le (one_le_oodWeight hω) hc_lp) S₁).trans hw1_S₁_le⟩

/-- **Hilbert-valued polynomial least-squares out-of-distribution generalization**
(`arXiv_supplement_renamed.tex`, Theorem `thm:poly-optimized-least-squares-hilbert`): there exist
universal constants $c_{\mathrm{sample}} \ge 1 / \log^4(2) > 0$ and $C_{\mathrm{ls}} > 0$ such
that under `ExtrapCondMonotone b ω ε p`, there exists $C_f \ge 0$ (depending only on
$\bm{b}, \bm{\omega}, \varepsilon, p$) so that for $k \ge 1$, $0 < \epsilon < 1$, $\sigma \ge 1$,
$\tau \ge 0$, $m \ge c_{\mathrm{sample}} k (\log^4(2k) + \log(1 / \epsilon))$, any Hilbert space
$\mathcal{Y}$ with complete subspace $\hat{\mathcal{Y}}$, and any
$f \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$, there is a measurable sample event $E$ of
$\varrho^{\otimes m}$-probability at least $1 - \epsilon$ on which $\alpha \ge 1 / 2$ and every
$(\sigma, \tau)$-minimizer $\hat{f}$ satisfies the uniform out-of-distribution $L^\infty_\mu$-error
bound across all noise vectors $\bm{e}$ and all measures $\mu$ supported a.e. in $D_{\bm{\omega}}$.
-/
theorem poly_optimized_least_squares_hilbert.{u} :
    ∃ c_sample C_ls : ℝ, 1 / (Real.log 2) ^ 4 ≤ c_sample ∧ 0 < c_sample ∧ 0 < C_ls ∧
      ∀ {b ω : ℕ → ℝ} {ε p : ℝ}, ExtrapCondMonotone b ω ε p →
      ∃ C_f : ℝ, 0 ≤ C_f ∧
        ∀ {k ε_prob : ℝ}, 1 ≤ k → 0 < ε_prob → ε_prob < 1 →
        ∀ {m : ℕ}, c_sample * k * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob)) ≤ m →
        ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
          (Yhat : Submodule ℝ Y) [Yhat.HasOrthogonalProjection]
          {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
        ∃ E : Set (Fin m → (ℕ → ℝ)),
          MeasurableSet E ∧
          1 - ε_prob ≤ (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)).real E ∧
          (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)) Eᶜ ≤ ENNReal.ofReal ε_prob ∧
          ∀ x ∈ E,
            1 / 2 ≤ polyStabilityAlpha (oodWeight ω) k (Yhat : Set Y) x ∧
            ∀ {σ τ : ℝ}, 1 ≤ σ → 0 ≤ τ → ∀ (e : Fin m → Y) {fhat : (ℕ → ℝ) → Y},
              IsApproxMinimizer (empiricalLossSq x (fun i ↦ f (x i) + e i))
                (polyCalSSubspace (oodWeight ω) k (Yhat : Set Y)) σ τ fhat →
              ∀ {μ : Measure (ℕ → ℝ)}, (∀ᵐ z ∂μ, z ∈ hyperrectBox ω) →
                bochnerNorm μ ⊤ (f - fhat) ≤ C_ls * (
                  (σ * C_f / Real.sqrt ε_prob) * k ^ (1 - 1 / p) +
                  (σ * Real.sqrt k / Real.sqrt ε_prob) *
                    bochnerNorm uniformProdMeasure 2
                      (fun z ↦ f z - Yhat.starProjection (f z)) +
                  (σ * Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) +
                  Real.sqrt k * τ) := by
  obtain ⟨c_rip, hc_rip_ge, hc_rip_pos, hrip_prob⟩ := exists_sample_const_alpha_prob_bound.{u}
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let factor3 : ℝ := 1 + Real.log 3 / (Real.log 2) ^ 4
  have hfac_ge1 : 1 ≤ factor3 := le_add_of_nonneg_right (by positivity)
  let c_sample : ℝ := c_rip * factor3
  have hc_ge : 1 / (Real.log 2) ^ 4 ≤ c_sample :=
    hc_rip_ge.trans (le_mul_of_one_le_right hc_rip_pos.le hfac_ge1)
  refine ⟨c_sample, 21, hc_ge, (by positivity : 0 < 1 / (Real.log 2) ^ 4).trans_le hc_ge,
    by norm_num, fun {b ω ε p} hcond ↦ ?_⟩
  have hmain := hcond.toMain; have hω : ∀ j, 1 ≤ ω j := hmain.2.2.2.2.1
  obtain ⟨C_f, hCf_nn, htrunc⟩ := exists_truncation_polyCalSSubspace_bounds hcond
  refine ⟨C_f, hCf_nn, fun {k ε_prob} hk hε_pos hε_lt1 {m} hm
      {Y} _ _ _ Yhat _ {f} hf ↦ ?_⟩
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hL4_ge : (Real.log 2) ^ 4 ≤ (Real.log (2 * k)) ^ 4 :=
    pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log two_pos (by linarith)) 4
  have hlog_eps_pos : 0 < Real.log (1 / ε_prob) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
  have hm1 : 1 ≤ m := by
    have hmul := mul_le_mul (mul_le_mul hc_ge hk zero_le_one (by positivity))
      (by linarith : (Real.log 2) ^ 4 ≤ (Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob))
      (by positivity) (by positivity)
    rw [mul_one, one_div_mul_cancel (by positivity)] at hmul
    exact_mod_cast hmul.trans hm
  have hm_rip3 : c_rip * k * ((Real.log (2 * k)) ^ 4 + Real.log (1 / (ε_prob / 3))) ≤ m := by
    have hlog3_le : Real.log 3 ≤ (Real.log 3 / (Real.log 2) ^ 4) * (Real.log (2 * k)) ^ 4 :=
      (by field_simp [hlog2_pos.ne'] :
        Real.log 3 = (Real.log 3 / (Real.log 2) ^ 4) * (Real.log 2) ^ 4).trans_le
        (mul_le_mul_of_nonneg_left hL4_ge (by positivity))
    have hsum_le : (Real.log (2 * k)) ^ 4 + Real.log (1 / (ε_prob / 3)) ≤
        factor3 * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob)) := by
      rw [show Real.log (1 / (ε_prob / 3)) = Real.log 3 + Real.log (1 / ε_prob) by
        rw [show 1 / (ε_prob / 3) = 3 * (1 / ε_prob) by ring,
          Real.log_mul (by norm_num) (by positivity)]]
      have h1 : (Real.log (2 * k)) ^ 4 + Real.log 3 ≤ factor3 * (Real.log (2 * k)) ^ 4 := by
        dsimp only [factor3]; linarith
      have h2 := le_mul_of_one_le_left hlog_eps_pos.le hfac_ge1
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
      ((by dsimp only [c_sample]; ring :
        c_rip * k * (factor3 * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob))) =
          c_sample * k * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob))).le.trans hm)
  let P_m := Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)
  obtain ⟨E_rip, hE_rip_meas, hE_rip_prob, hE_rip_good⟩ :=
    hrip_prob hω hk (by linarith : 0 < ε_prob / 3) (by linarith : ε_prob / 3 < 1) hm_rip3
  have hE_rip_compl : P_m E_ripᶜ ≤ ENNReal.ofReal (ε_prob / 3) := by
    have hr : P_m.real E_ripᶜ ≤ ε_prob / 3 := by
      rw [probReal_compl_eq_one_sub hE_rip_meas]; linarith
    exact (ofReal_measureReal (measure_ne_top P_m _)).symm.trans_le (ENNReal.ofReal_le_ofReal hr)
  obtain ⟨P, hP_mem, hP_L2, hP_top⟩ := htrunc hk hf
  have hf_2 := memLp_two_of_mem_UnitHoloBall hmain.2.2.1 hf
  have hf_cont := continuousOn_hyperrectBox_of_mem_UnitHoloBall hmain hf
  let g_proj : (ℕ → ℝ) → Y := fun z ↦ f z - Yhat.starProjection (f z)
  have hg_proj_2 : MemLp g_proj 2 uniformProdMeasure :=
    hf_2.sub (Yhat.starProjection.comp_memLp' hf_2)
  have hfP_2 : MemLp (f - P) 2 uniformProdMeasure := by
    obtain ⟨S', _, c', _, rfl⟩ := hP_mem; exact hf_2.sub (memLp_sum_tensorLegPoly S' c')
  obtain ⟨E_proj, hE_proj_meas, hE_proj_compl, hE_proj_good⟩ :=
    markov_empRms_prob_bound hm1 hg_proj_2 (by linarith : 0 < ε_prob / 3)
  obtain ⟨E_app, hE_app_meas, hE_app_compl, hE_app_good⟩ :=
    markov_empRms_prob_bound hm1 hfP_2 (by linarith : 0 < ε_prob / 3)
  let E : Set (Fin m → (ℕ → ℝ)) := E_rip ∩ (E_proj ∩ E_app)
  have hE_meas : MeasurableSet E := hE_rip_meas.inter (hE_proj_meas.inter hE_app_meas)
  have hE_compl : P_m Eᶜ ≤ ENNReal.ofReal ε_prob := by
    have hcup : Eᶜ = E_ripᶜ ∪ (E_projᶜ ∪ E_appᶜ) := by
      dsimp only [E]; rw [Set.compl_inter, Set.compl_inter]
    have heps_nn : 0 ≤ ε_prob / 3 := by positivity
    refine (hcup ▸ (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)).trans
      ((add_le_add hE_rip_compl (add_le_add hE_proj_compl hE_app_compl)).trans_eq ?_)
    rw [← ENNReal.ofReal_add heps_nn heps_nn,
      ← ENNReal.ofReal_add heps_nn (by positivity)]; congr 1; ring
  have hE_prob : 1 - ε_prob ≤ P_m.real E := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_compl
    rw [ENNReal.toReal_ofReal hε_pos.le] at h1
    have hc_real : P_m.real Eᶜ ≤ ε_prob := h1
    rw [probReal_compl_eq_one_sub hE_meas] at hc_real; linarith
  refine ⟨E, hE_meas, hE_prob, hE_compl, fun x ⟨hx_rip, hx_proj, hx_app⟩ ↦ ?_⟩
  have hα_ge : 1 / 2 ≤ polyStabilityAlpha (oodWeight ω) k (Yhat : Set Y) x :=
    (hE_rip_good (Yhat : Set Y)).1 x hx_rip
  refine ⟨hα_ge, fun {σ τ} hσ hτ e {fhat} hfhat {μ} hμ_supp ↦ ?_⟩
  set α := polyStabilityAlpha (oodWeight ω) k (Yhat : Set Y) x
  have hα_pos : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hα_ge
  have hdet := poly_least_squares_alpha_bound Yhat hω hσ hτ hα_pos hf_cont hμ_supp
    (fun _ ↦ rfl) hfhat hP_mem
  have hα_inv_le : α⁻¹ ≤ 2 := by rw [inv_le_comm₀ hα_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hα_σ_le : α⁻¹ * (σ + 1) ≤ 4 * σ :=
    (mul_le_mul hα_inv_le (by linarith : σ + 1 ≤ 2 * σ) (by linarith) zero_le_two).trans_eq
      (by ring)
  have hsqrt2_le : Real.sqrt (2 * k) ≤ 2 * Real.sqrt k := by
    rw [Real.sqrt_mul zero_le_two]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two))
      (Real.sqrt_nonneg k)
  have hsqrt_eps_pos : 0 < Real.sqrt ε_prob := Real.sqrt_pos.mpr hε_pos
  have h1_le_σ_eps : 1 ≤ σ / Real.sqrt ε_prob :=
    (le_div_iff₀ hsqrt_eps_pos).mpr (by linarith [Real.sqrt_le_one.mpr hε_lt1.le])
  have hdiv_e3_le : ∀ v : ℝ, 0 ≤ v → v / Real.sqrt (ε_prob / 3) ≤ 2 * (v / Real.sqrt ε_prob) :=
    fun v hv ↦ by
      have h3 := (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans_eq
        (Real.sqrt_sq zero_le_two)
      rw [Real.sqrt_div hε_pos.le, div_div_eq_mul_div]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hv)
        hsqrt_eps_pos.le).trans_eq (by ring)
  set B_proj := bochnerNorm uniformProdMeasure 2 g_proj
  set B_P := bochnerNorm uniformProdMeasure 2 (f - P)
  have hB_proj_nn : 0 ≤ B_proj := bochnerNorm_nonneg _ _ _
  have hB_P_nn : 0 ≤ B_P := bochnerNorm_nonneg _ _ _
  have hemp_proj : α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖g_proj (x i)‖ ^ 2) ≤
      8 * (σ / Real.sqrt ε_prob) * B_proj :=
    (mul_le_mul hα_σ_le ((hE_proj_good x hx_proj).trans (hdiv_e3_le B_proj hB_proj_nn))
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hemp_app : α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) ≤
      8 * (σ / Real.sqrt ε_prob) * B_P :=
    (mul_le_mul hα_σ_le ((hE_app_good x hx_app).trans (hdiv_e3_le B_P hB_P_nn))
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  set brk : ℝ :=
    B_proj + α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖g_proj (x i)‖ ^ 2) +
    2 * B_P + α⁻¹ * (σ + 1) * Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖f (x i) - P (x i)‖ ^ 2) +
    α⁻¹ * (σ + 1) * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) + α⁻¹ * τ
  have hbrk_nn : 0 ≤ brk := by dsimp only [brk]; positivity
  have hbrk_le : brk ≤ 9 * (σ / Real.sqrt ε_prob) * B_proj + 10 * (σ / Real.sqrt ε_prob) * B_P +
      4 * σ * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) + 2 * τ := by
    dsimp only [brk]
    linarith [le_mul_of_one_le_left hB_proj_nn h1_le_σ_eps, hemp_proj,
      le_mul_of_one_le_left hB_P_nn h1_le_σ_eps, hemp_app,
      mul_le_mul_of_nonneg_right hα_σ_le
        (by positivity : 0 ≤ Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m),
      mul_le_mul_of_nonneg_right hα_inv_le hτ]
  have hk_rpow : Real.sqrt k * (C_f * k ^ (1 / 2 - 1 / p)) = C_f * k ^ (1 - 1 / p) := by
    rw [Real.sqrt_eq_rpow, show k ^ (1 / 2 : ℝ) * (C_f * k ^ (1 / 2 - 1 / p)) =
      C_f * (k ^ (1 / 2 : ℝ) * k ^ (1 / 2 - 1 / p)) by ring, ← Real.rpow_add hk_pos]
    congr 2; ring
  have hterm_Cf : Real.sqrt k * ((σ / Real.sqrt ε_prob) * B_P) ≤
      (σ * C_f / Real.sqrt ε_prob) * k ^ (1 - 1 / p) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_L2 (by positivity))
      (Real.sqrt_nonneg k)).trans_eq (by
        rw [show Real.sqrt k * ((σ / Real.sqrt ε_prob) * (C_f * k ^ (1 / 2 - 1 / p))) =
          (σ / Real.sqrt ε_prob) * (Real.sqrt k * (C_f * k ^ (1 / 2 - 1 / p))) by ring, hk_rpow]
        ring)
  have htop_P_le : bochnerNorm μ ⊤ (f - P) ≤ (σ * C_f / Real.sqrt ε_prob) * k ^ (1 - 1 / p) :=
    (hP_top hμ_supp).trans ((le_mul_of_one_le_left
      (mul_nonneg hCf_nn (Real.rpow_nonneg hk_pos.le _)) h1_le_σ_eps).trans_eq (by ring))
  have h1 := mul_le_mul hsqrt2_le hbrk_le hbrk_nn (by positivity)
  rw [show (2 * Real.sqrt k) *
      (9 * (σ / Real.sqrt ε_prob) * B_proj + 10 * (σ / Real.sqrt ε_prob) * B_P +
        4 * σ * (Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) / Real.sqrt m) + 2 * τ) =
      20 * (Real.sqrt k * ((σ / Real.sqrt ε_prob) * B_P)) +
        18 * ((σ * Real.sqrt k / Real.sqrt ε_prob) * B_proj) +
        8 * ((σ * Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2)) +
        4 * (Real.sqrt k * τ) by ring] at h1
  change bochnerNorm μ ⊤ (f - fhat) ≤ Real.sqrt (2 * k) * brk + bochnerNorm μ ⊤ (f - P) at hdet
  linarith [hdet, h1, mul_le_mul_of_nonneg_left hterm_Cf (by norm_num : (0 : ℝ) ≤ 20), htop_P_le,
    (by positivity : 0 ≤ (σ * C_f / Real.sqrt ε_prob) * k ^ (1 - 1 / p)),
    (by positivity : 0 ≤ (σ * Real.sqrt k / Real.sqrt ε_prob) * B_proj),
    (by positivity : 0 ≤ (σ * Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2)),
    (by positivity : 0 ≤ Real.sqrt k * τ)]

end HilbertOptimizedLeastSquares

/-! ### 5. Scalar Unknown-Anisotropy Polynomial Least Squares (Theorem 4.1) -/

section ScalarOptimizedLeastSquares

/-- Logarithmic sample factor $L(m, \epsilon) = \log^4(m) + \log(1 / \epsilon)$ appearing in
Theorem `thm:poly-optimized-least-squares`. -/
noncomputable def polyLogFactor (m : ℕ) (ε_prob : ℝ) : ℝ :=
  (Real.log m) ^ 4 + Real.log (1 / ε_prob)

theorem polyLogFactor_def :
    polyLogFactor = fun (m : ℕ) (ε_prob : ℝ) ↦ (Real.log m) ^ 4 + Real.log (1 / ε_prob) := by rfl

@[simp] theorem polyLogFactor_apply (m : ℕ) (ε_prob : ℝ) :
    polyLogFactor m ε_prob = (Real.log m) ^ 4 + Real.log (1 / ε_prob) := by rfl

private noncomputable def evalPolySampleRaw {m : ℕ} (x : Fin m → (ℕ → ℝ))
    (S : Finset (ℕ →₀ ℕ)) : (S → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun d i := ∑ n : S, tensorLegPoly n.1 (x i) * d n
  map_add' d₁ d₂ := by ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r d := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def evalPolySample {m : ℕ} (x : Fin m → (ℕ → ℝ))
    (S : Finset (ℕ →₀ ℕ)) : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp (evalPolySampleRaw x S)

private lemma evalPolySample_ofLp {m : ℕ} (x : Fin m → (ℕ → ℝ)) (S : Finset (ℕ →₀ ℕ))
    (d : S → ℝ) (i : Fin m) :
    (evalPolySample x S d).ofLp i = ∑ n : S, tensorLegPoly n.1 (x i) * d n := by rfl

/-- Existence of an exact empirical least-squares minimizer over the nonlinear union of polynomial
subspaces $\mathcal{P}_{\mathcal{S}; \mathbb{R}} = \bigcup_{S \in \mathcal{S}} \mathcal{P}_S$
(`Remark rem:poly-est-impractical`). -/
theorem exists_isExactMinimizer_polyCalSSubspace (w : (ℕ →₀ ℕ) → ℝ) {k : ℝ} (hk : 0 ≤ k)
    {m : ℕ} (x : Fin m → (ℕ → ℝ)) (y : Fin m → ℝ) :
    ∃ fhat : (ℕ → ℝ) → ℝ,
      IsExactMinimizer (empiricalLossSq x y) (polyCalSSubspace w k (Set.univ : Set ℝ)) fhat := by
  classical
  let yE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
  have hloss_eq : ∀ g : (ℕ → ℝ) → ℝ, empiricalLossSq x y g =
      (m : ℝ)⁻¹ * ‖yE - WithLp.toLp 2 (fun i ↦ g (x i))‖ ^ 2 := fun g ↦ by
    rw [empiricalLossSq_apply, PiLp.norm_sq_eq_of_L2]; simp [yE]
  have hex_S : ∀ S : Finset (ℕ →₀ ℕ), ∃ PS : (ℕ → ℝ) → ℝ,
      (∃ c : (ℕ →₀ ℕ) → ℝ, PS = fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c n) ∧
      ∀ c : (ℕ →₀ ℕ) → ℝ, empiricalLossSq x y PS ≤
        empiricalLossSq x y (fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c n) := fun S ↦ by
    let KS : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range (evalPolySample x S)
    obtain ⟨d₀, hd₀⟩ := LinearMap.mem_range.mp (KS.starProjection_apply_mem yE)
    let c₀ : (ℕ →₀ ℕ) → ℝ := fun n ↦ if hn : n ∈ S then d₀ ⟨n, hn⟩ else 0
    let PS : (ℕ → ℝ) → ℝ := fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c₀ n
    have hPS_eval : WithLp.toLp 2 (fun i ↦ PS (x i)) = KS.starProjection yE := by
      rw [← hd₀]; ext i; rw [WithLp.ofLp_toLp, evalPolySample_ofLp]; dsimp only [PS]
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [show c₀ n.1 = d₀ n from dite_eq_left_of_eq_true (eq_true n.2), smul_eq_mul]
    refine ⟨PS, ⟨c₀, rfl⟩, fun c ↦ ?_⟩
    let d : S → ℝ := fun n ↦ c n.1
    have hd_eval : WithLp.toLp 2 (fun i ↦ ∑ n ∈ S, tensorLegPoly n (x i) • c n) =
        evalPolySample x S d := by
      ext i; rw [WithLp.ofLp_toLp, evalPolySample_ofLp, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
    have hmin_norm : ‖yE - KS.starProjection yE‖ ≤ ‖yE - evalPolySample x S d‖ := by
      have horth_zero : KSᗮ.starProjection (evalPolySample x S d) = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ d)
      rw [← Submodule.starProjection_orthogonal_val,
        show KSᗮ.starProjection yE = KSᗮ.starProjection (yE - evalPolySample x S d) by
          rw [map_sub, horth_zero, sub_zero]]
      exact KSᗮ.norm_starProjection_apply_le _
    rw [hloss_eq PS, hloss_eq (fun z ↦ ∑ n ∈ S, tensorLegPoly n z • c n), hPS_eval, hd_eval]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmin_norm 2)
      (inv_nonneg.mpr (Nat.cast_nonneg m))
  choose PS hPS_form hPS_opt using hex_S
  obtain ⟨S_star, hS_star_mem, hS_star_min⟩ :=
    Finset.exists_min_image (polyCalSFinset w k) (fun S ↦ empiricalLossSq x y (PS S))
      ⟨∅, empty_mem_polyCalSFinset hk⟩
  refine ⟨PS S_star, isExactMinimizer_iff.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨c₀, hc₀⟩ := hPS_form S_star
    exact ⟨S_star, mem_polyCalSFinset_iff.mp hS_star_mem, c₀, fun _ _ ↦ Set.mem_univ _, hc₀⟩
  · rintro g ⟨S, hS, c, _, rfl⟩
    exact (hS_star_min S (mem_polyCalSFinset_iff.mpr hS)).trans (hPS_opt S c)

private lemma log_pow_four_le_4096_mul_sqrt {u : ℝ} (hu : 1 ≤ u) :
    (Real.log u) ^ 4 ≤ 4096 * Real.sqrt u := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hlog : Real.log (u ^ (1 / 8 : ℝ)) ≤ u ^ (1 / 8 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (1 / 8))]
  rw [Real.log_rpow hu0] at hlog
  refine (pow_le_pow_left₀ (Real.log_nonneg hu) (by linarith : Real.log u ≤ 8 * u ^ (1 / 8 : ℝ))
    4).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hu0.le,
    Real.sqrt_eq_rpow]
  norm_num

/-- **Unknown-anisotropy polynomial least-squares out-of-distribution generalization**
(`arXiv_main_renamed.tex`, Theorem `thm:poly-optimized-least-squares`): there exist a universal
constant $C_{\mathrm{thm}} > 0$, a threshold $\bar{m}(\epsilon) \ge 2$ depending only on
$\epsilon$, and a regularity constant $C_{\mathrm{const}}(\bm{b}, \bm{\omega}, \varepsilon, p)
\ge 0$ depending only on $(\bm{b}, \bm{\omega}, \varepsilon, p)$ (independent of $m, \epsilon,
f, \mu, \bm{e}$) such that for all $0 < \epsilon < 1$, $m \ge \bar{m}(\epsilon)$, and
$\bm{\omega} \ge \bm{1}$, there exists a polynomial model class $\mathcal{P}$ depending only on
$(m, \bm{\omega}, \epsilon)$ admitting exact empirical minimizers with $|S| \le m / L(m, \epsilon)$
that achieves the algebraic out-of-distribution $L^\infty_\mu$ convergence rate under
`ExtrapCondMonotone b ω ε p`. -/
theorem poly_optimized_least_squares :
    ∃ (C_thm : ℝ) (mBar : ℝ → ℕ) (C_const : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ),
      0 < C_thm ∧ (∀ ε_prob, 2 ≤ mBar ε_prob) ∧
      (∀ b ω ε p, 0 ≤ C_const b ω ε p) ∧
      ∀ {ε_prob : ℝ}, 0 < ε_prob → ε_prob < 1 →
      ∀ {m : ℕ}, mBar ε_prob ≤ m →
      ∀ {ω : ℕ → ℝ}, (∀ j, 1 ≤ ω j) →
      ∃ P_class : Set ((ℕ → ℝ) → ℝ),
        (∀ g ∈ P_class, ∃ S : Finset (ℕ →₀ ℕ),
          (S.card : ℝ) ≤ m / polyLogFactor m ε_prob ∧ g ∈ polySubspace S ℝ) ∧
        (∀ (x : Fin m → (ℕ → ℝ)) (y : Fin m → ℝ),
          ∃ fhat, IsExactMinimizer (empiricalLossSq x y) P_class fhat) ∧
        ∀ {b : ℕ → ℝ} {ε p : ℝ}, ExtrapCondMonotone b ω ε p →
          ∀ {f : (ℕ → ℝ) → ℝ}, f ∈ UnitHoloBall b ε ℝ →
          ∃ E : Set (Fin m → (ℕ → ℝ)),
            MeasurableSet E ∧
            1 - ε_prob ≤ (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)).real E ∧
            (Measure.pi (fun _ : Fin m ↦ uniformProdMeasure)) Eᶜ ≤ ENNReal.ofReal ε_prob ∧
            ∀ x ∈ E, ∀ (e : Fin m → ℝ) {fhat : (ℕ → ℝ) → ℝ},
              IsExactMinimizer (empiricalLossSq x (fun i ↦ f (x i) + e i)) P_class fhat →
              ∀ {μ : Measure (ℕ → ℝ)}, (∀ᵐ z ∂μ, z ∈ hyperrectBox ω) →
                bochnerNorm μ ⊤ (f - fhat) ≤ C_thm * (
                  (C_const b ω ε p / Real.sqrt ε_prob) *
                    (m / polyLogFactor m ε_prob) ^ (1 - 1 / p) +
                  Real.sqrt (∑ i : Fin m, (e i) ^ 2) /
                    Real.sqrt (polyLogFactor m ε_prob)) := by
  classical
  obtain ⟨c_sample, C_ls, hc_ge, hc_pos, hCls_pos, hhilb⟩ :=
    poly_optimized_least_squares_hilbert.{0}
  let c_k : ℝ := max 1 (16 * c_sample)
  have hck_ge1 : 1 ≤ c_k := le_max_left _ _
  have hck_pos : 0 < c_k := zero_lt_one.trans_le hck_ge1
  have hck_16 : 16 * c_sample ≤ c_k := le_max_right _ _
  have hck_log2 : 1 / (Real.log 2) ^ 4 ≤ c_k :=
    hc_ge.trans ((by linarith : c_sample ≤ 16 * c_sample).trans hck_16)
  let mBar : ℝ → ℕ := fun ε_prob ↦
    max 2 (Nat.ceil ((c_k * (4096 + max (Real.log (1 / ε_prob)) 0)) ^ 2))
  let C_const : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ := fun b ω ε p ↦
    if h : ExtrapCondMonotone b ω ε p then
      (hhilb h).choose * c_k ^ (1 / p - 1)
    else 0
  have hC_const_nn : ∀ b ω ε p, 0 ≤ C_const b ω ε p := fun b ω ε p ↦ by
    dsimp only [C_const]
    split_ifs with h
    · exact mul_nonneg (hhilb h).choose_spec.1 (Real.rpow_nonneg hck_pos.le _)
    · exact le_rfl
  refine ⟨C_ls, mBar, C_const, hCls_pos, fun _ ↦ le_max_left _ _, hC_const_nn,
    fun {ε_prob} hε_pos hε_lt1 {m} hm {ω} hω ↦ ?_⟩
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hm_ge1 : (1 : ℝ) ≤ m := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  set L : ℝ := polyLogFactor m ε_prob
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_eps_pos : 0 < Real.log (1 / ε_prob) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt1)
  have hL_ge_log2 : (Real.log 2) ^ 4 ≤ L := by
    have h4 := pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log two_pos hm_ge2) 4
    dsimp only [L]; rw [polyLogFactor_apply]; linarith
  have hL_pos : 0 < L := (by positivity : 0 < (Real.log 2) ^ 4).trans_le hL_ge_log2
  let k : ℝ := (m : ℝ) / (c_k * L)
  have hk_ge1 : 1 ≤ k := by
    have hm_ceil : Nat.ceil ((c_k * (4096 + max (Real.log (1 / ε_prob)) 0)) ^ 2) ≤ m :=
      (le_max_right _ _).trans hm
    rw [max_eq_left hlog_eps_pos.le] at hm_ceil
    have hconst_le_sqrt : c_k * (4096 + Real.log (1 / ε_prob)) ≤ Real.sqrt m :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)))
    have hL_le : L ≤ (4096 + Real.log (1 / ε_prob)) * Real.sqrt m := by
      have h4 := log_pow_four_le_4096_mul_sqrt hm_ge1
      have he := le_mul_of_one_le_right hlog_eps_pos.le (Real.one_le_sqrt.mpr hm_ge1)
      dsimp only [L]; rw [polyLogFactor_apply]; linarith
    have hckL_le : c_k * L ≤ m :=
      (by nlinarith [mul_le_mul_of_nonneg_left hL_le hck_pos.le] :
        c_k * L ≤ (c_k * (4096 + Real.log (1 / ε_prob))) * Real.sqrt m).trans
        ((mul_le_mul_of_nonneg_right hconst_le_sqrt (Real.sqrt_nonneg m)).trans_eq
          (Real.mul_self_sqrt hm_pos.le))
    exact (one_le_div (mul_pos hck_pos hL_pos)).mpr hckL_le
  have hk_le_mL : k ≤ (m : ℝ) / L :=
    div_le_div_of_nonneg_left hm_pos.le hL_pos (le_mul_of_one_le_left hL_pos.le hck_ge1)
  have hk_le_m : k ≤ m := by
    have h1 := mul_le_mul hck_log2 hL_ge_log2 (by positivity) hck_pos.le
    rw [one_div_mul_cancel (by positivity)] at h1; exact div_le_self hm_pos.le h1
  have hm_sample : c_sample * k * ((Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob)) ≤ m := by
    have hlog_2k : Real.log (2 * k) ≤ 2 * Real.log m :=
      (Real.log_le_log (by linarith) (by nlinarith : 2 * k ≤ (m : ℝ) ^ 2)).trans_eq
        (by rw [Real.log_pow]; ring)
    have hpow4_2k := (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_2k 4).trans_eq
      (by ring : (2 * Real.log m) ^ 4 = 16 * (Real.log m) ^ 4)
    have hlog_16 : (Real.log (2 * k)) ^ 4 + Real.log (1 / ε_prob) ≤ 16 * L := by
      dsimp only [L]; rw [polyLogFactor_apply]; linarith
    exact (mul_le_mul_of_nonneg_left hlog_16 (by positivity)).trans
      ((by dsimp only [k]; field_simp [hck_pos.ne', hL_pos.ne'] :
        c_sample * k * (16 * L) = ((16 * c_sample) / c_k) * m).le.trans
        ((mul_le_mul_of_nonneg_right ((div_le_one hck_pos).mpr hck_16) hm_pos.le).trans_eq
          (one_mul _)))
  let P_class : Set ((ℕ → ℝ) → ℝ) := polyCalSSubspace (oodWeight ω) k (Set.univ : Set ℝ)
  refine ⟨P_class, ?_, fun x y ↦
    exists_isExactMinimizer_polyCalSSubspace (oodWeight ω) (zero_le_one.trans hk_ge1) x y, ?_⟩
  · rintro g ⟨S, hS, c, _, rfl⟩
    exact ⟨S, (card_le_weightedCard (one_le_oodWeight hω) S).trans (hS.2.trans hk_le_mL),
      ⟨c, rfl⟩⟩
  · intro b ε p hcond f hf
    set C_f₀ : ℝ := (hhilb hcond).choose
    have hCf_eq : C_const b ω ε p = C_f₀ * c_k ^ (1 / p - 1) := by
      simp only [C_const, hcond, ↓reduceDIte, C_f₀]
    obtain ⟨E, hE_meas, hE_prob, hE_compl, hE_good⟩ :=
      (hhilb hcond).choose_spec.2 hk_ge1 hε_pos hε_lt1 hm_sample (⊤ : Submodule ℝ ℝ) hf
    refine ⟨E, hE_meas, hE_prob, hE_compl, fun x hx e {fhat} hfhat {μ} hμ_supp ↦ ?_⟩
    have hres := (hE_good x hx).2 le_rfl le_rfl e hfhat.toApprox hμ_supp
    have hproj_zero : bochnerNorm uniformProdMeasure 2
        (fun z ↦ f z - (⊤ : Submodule ℝ ℝ).starProjection (f z)) = 0 := by
      simp [Submodule.starProjection_top, bochnerNorm_def]
    have hk_pow_eq : C_f₀ * k ^ (1 - 1 / p) =
        C_const b ω ε p * ((m : ℝ) / L) ^ (1 - 1 / p) := by
      rw [show k = ((m : ℝ) / L) * c_k⁻¹ by dsimp only [k]; ring,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hck_pos.le),
        Real.inv_rpow hck_pos.le, ← Real.rpow_neg hck_pos.le,
        show -(1 - 1 / p) = 1 / p - 1 by ring, hCf_eq]
      ring
    have hsqrt_km_le : (1 * Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) ≤
        Real.sqrt (∑ i : Fin m, (e i) ^ 2) / Real.sqrt L := by
      have hkm_le : k / m ≤ 1 / L := (div_le_iff₀ hm_pos).mpr (hk_le_mL.trans_eq (by ring))
      have hsqrt_km : Real.sqrt k / Real.sqrt m ≤ 1 / Real.sqrt L := by
        rw [← Real.sqrt_div (zero_le_one.trans hk_ge1)]
        exact (Real.sqrt_le_sqrt hkm_le).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
      rw [one_mul, show (∑ i : Fin m, ‖e i‖ ^ 2) = ∑ i : Fin m, (e i) ^ 2 by
        simp_rw [Real.norm_eq_abs, sq_abs]]
      exact (mul_le_mul_of_nonneg_right hsqrt_km (Real.sqrt_nonneg _)).trans_eq
        (one_div_mul_eq_div _ _)
    have hinner_le :
        (1 * C_f₀ / Real.sqrt ε_prob) * k ^ (1 - 1 / p) +
          (1 * Real.sqrt k / Real.sqrt ε_prob) *
            bochnerNorm uniformProdMeasure 2
              (fun z ↦ f z - (⊤ : Submodule ℝ ℝ).starProjection (f z)) +
          (1 * Real.sqrt k / Real.sqrt m) * Real.sqrt (∑ i : Fin m, ‖e i‖ ^ 2) +
          Real.sqrt k * 0 ≤
        (C_const b ω ε p / Real.sqrt ε_prob) * (m / L) ^ (1 - 1 / p) +
          Real.sqrt (∑ i : Fin m, (e i) ^ 2) / Real.sqrt L := by
      rw [hproj_zero, mul_zero, mul_zero, add_zero, add_zero, one_mul,
        show (C_f₀ / Real.sqrt ε_prob) * k ^ (1 - 1 / p) =
          (C_f₀ * k ^ (1 - 1 / p)) / Real.sqrt ε_prob by ring, hk_pow_eq,
        show (C_const b ω ε p * ((m : ℝ) / L) ^ (1 - 1 / p)) / Real.sqrt ε_prob =
          (C_const b ω ε p / Real.sqrt ε_prob) * ((m : ℝ) / L) ^ (1 - 1 / p) by ring]
      linarith [hsqrt_km_le]
    exact hres.trans (mul_le_mul_of_nonneg_left hinner_le hCls_pos.le)

end ScalarOptimizedLeastSquares

end Papers.arxiv_2609_36709

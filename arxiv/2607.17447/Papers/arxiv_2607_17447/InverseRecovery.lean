module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew F. Dixon, "Calibrating Semantic
   Uncertainty from Observable Language-Model Probabilities", arXiv:2607.17447 (v2),
   https://arxiv.org/abs/2607.17447v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Papers.arxiv_2607_17447.LogRatioGeometry
public import Papers.arxiv_2607_17447.Setup

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Observability, Log-Ratio Calibration, and Stable Inverse Recovery

This module formalizes the log-ratio calibrated posterior estimator, quantitative observability
modulus, empirical residual minimizer existence, nonlinear inverse-recovery stability, and affine
singular-value recovery theorems from Matthew F. Dixon, *Calibrating Semantic Uncertainty from
Observable Language-Model Probabilities* (`arXiv:2607.17447v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17447.logRatioCalibratedPosterior`,
  `logRatioCalibratedPosterior_def`, `logRatioCalibratedPosterior_apply`,
  `logRatioCalibratedPosterior_eq_calibratedPosterior`,
  `logRatioCalibratedPosterior_mem_openSimplex`,
  `logRatioCalibratedPosterior_mem_posteriorDomain`,
  `measurable_logRatioCalibratedPosterior_on_operatingDomain`: log-ratio calibrated posterior
  estimator $\widehat{\boldsymbol{\pi}}_u = \boldsymbol{\ell}^{-1} \circ \psi_u \circ
  \boldsymbol{\ell} \circ \boldsymbol{p}_u \circ C_u$, interior/domain membership, and
  measurability on $\mathcal{Y}_{0,u}^+$.
* `Papers.arxiv_2607_17447.HasLowerObservabilityModulus`,
  `hasLowerObservabilityModulus_def`, `hasLowerObservabilityModulus_iff`: quantitative lower
  observability modulus on a log-ratio domain $\mathcal{L}$.
* `Papers.arxiv_2607_17447.IsArgMinResidualOn`, `isArgMinResidualOn_def`,
  `isArgMinResidualOn_iff`, `exists_isArgMinResidualOn_of_isCompact`: empirical residual minimizer
  predicate and existence on nonempty compact domains.
* `Papers.arxiv_2607_17447.stable_nonlinear_recovery`,
  `exists_stable_nonlinear_recovery_of_isCompact`: quantitative inverse recovery error bound
  $2\delta / c_u$ and compact-domain attainment.
* `Papers.arxiv_2607_17447.affineForwardMap`, `affineForwardMap_def`, `affineForwardMap_apply`,
  `smallestNonzeroSingularValue_pos_of_injective`,
  `smallestNonzeroSingularValue_eq_singularValues_of_injective`,
  `affine_observability_modulus`: affine forward calibration model and smallest singular value
  lower observability modulus under full column rank.
* `Papers.arxiv_2607_17447.oracleAffineInverse`, `oracleAffineInverse_def`,
  `oracleAffineInverse_affineForwardMap`, `isArgMinResidualOn_univ_oracleAffineInverse`,
  `oracleAffineInverse_error_le`, `convex_constrained_affine_recovery`: Moore--Penrose oracle
  affine inverse and convex-constrained affine residual minimizer recovery bounds
  $\delta / \sigma_{\min}(B_u)$.
* `Papers.arxiv_2607_17447.within_between_error_decomposition`,
  `aitchison_within_between_decomposition`: within--between squared error decomposition in real
  inner product spaces and in isometric log-ratio (Aitchison) coordinates.

## Source correspondence

Correspondence with `arXiv:2607.17447v2` (`main.tex`):
* Section 3.3 (Quantitative observability definition): `HasLowerObservabilityModulus`,
  `hasLowerObservabilityModulus_def`, `hasLowerObservabilityModulus_iff`.
* Section 3.3 (Calibrated posterior estimator and affine specification):
  `logRatioCalibratedPosterior`, `logRatioCalibratedPosterior_eq_calibratedPosterior`,
  `logRatioCalibratedPosterior_mem_openSimplex`, `logRatioCalibratedPosterior_mem_posteriorDomain`,
  `measurable_logRatioCalibratedPosterior_on_operatingDomain`, `affineForwardMap`.
* Equation `eq:decomp` (Within--between squared Aitchison error decomposition):
  `within_between_error_decomposition`, `aitchison_within_between_decomposition`.
* Theorem `thm:recover` (Stable nonlinear recovery): `IsArgMinResidualOn`,
  `exists_isArgMinResidualOn_of_isCompact`, `stable_nonlinear_recovery`,
  `exists_stable_nonlinear_recovery_of_isCompact`.
* Corollary `cor:affine-budget` (Affine observability modulus and oracle inverse recovery):
  `smallestNonzeroSingularValue_pos_of_injective`,
  `smallestNonzeroSingularValue_eq_singularValues_of_injective`, `affine_observability_modulus`,
  `oracleAffineInverse`, `oracleAffineInverse_affineForwardMap`,
  `isArgMinResidualOn_univ_oracleAffineInverse`, `oracleAffineInverse_error_le`,
  `convex_constrained_affine_recovery`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_17447

/-! ### Log-ratio calibrated posterior estimator -/

/-- Log-ratio calibrated posterior estimator
$\widehat{\boldsymbol{\pi}}_u(y) =
(\boldsymbol{\ell}^{-1} \circ \psi_u \circ \boldsymbol{\ell} \circ \boldsymbol{p}_u \circ C_u)(y)$
composing the normalized lexical composition with the additive log-ratio map, measurable inverse
calibration map `ψ`, and inverse additive log-ratio chart. -/
noncomputable def logRatioCalibratedPosterior {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) (ψ : EuclideanSpace ℝ {i // i ≠ r} → EuclideanSpace ℝ {i // i ≠ r})
    (Q : ProbabilityTheory.Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) (y : 𝒴) :
    EuclideanSpace ℝ 𝒳 :=
  TauCeti.Probability.logisticNormalChart r
    (ψ (TauCeti.Probability.logisticNormalLogRatio r (lexicalComposition Q φ (C y))))

/-- Definitional unfolding of `logRatioCalibratedPosterior`. -/
theorem logRatioCalibratedPosterior_def {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) (ψ : EuclideanSpace ℝ {i // i ≠ r} → EuclideanSpace ℝ {i // i ≠ r})
    (Q : ProbabilityTheory.Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) :
    logRatioCalibratedPosterior r ψ Q φ C =
      fun y ↦ TauCeti.Probability.logisticNormalChart r
        (ψ (TauCeti.Probability.logisticNormalLogRatio r (lexicalComposition Q φ (C y)))) := by
  rfl

/-- Pointwise evaluation of `logRatioCalibratedPosterior`. -/
@[simp]
theorem logRatioCalibratedPosterior_apply {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) (ψ : EuclideanSpace ℝ {i // i ≠ r} → EuclideanSpace ℝ {i // i ≠ r})
    (Q : ProbabilityTheory.Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) (y : 𝒴) :
    logRatioCalibratedPosterior r ψ Q φ C y =
      TauCeti.Probability.logisticNormalChart r
        (ψ (TauCeti.Probability.logisticNormalLogRatio r (lexicalComposition Q φ (C y)))) := by
  rfl

/-- Agreement between `logRatioCalibratedPosterior` and `calibratedPosterior` with simplex-level
calibration map $\widehat{g}_u = \boldsymbol{\ell}^{-1} \circ \psi_u \circ \boldsymbol{\ell}$. -/
theorem logRatioCalibratedPosterior_eq_calibratedPosterior {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) (ψ : EuclideanSpace ℝ {i // i ≠ r} → EuclideanSpace ℝ {i // i ≠ r})
    (Q : ProbabilityTheory.Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) :
    logRatioCalibratedPosterior r ψ Q φ C =
      calibratedPosterior
        (TauCeti.Probability.logisticNormalChart r ∘ ψ ∘
          TauCeti.Probability.logisticNormalLogRatio r) Q φ C := by
  ext y x
  simp

/-- Every value of `logRatioCalibratedPosterior` lies in the open probability simplex
`openSimplex 𝒳`. -/
theorem logRatioCalibratedPosterior_mem_openSimplex {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) (ψ : EuclideanSpace ℝ {i // i ≠ r} → EuclideanSpace ℝ {i // i ≠ r})
    (Q : ProbabilityTheory.Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) (y : 𝒴) :
    logRatioCalibratedPosterior r ψ Q φ C y ∈ openSimplex 𝒳 := by
  rw [logRatioCalibratedPosterior_apply]
  exact logisticNormalChart_mem_openSimplex r _

/-- When the inverse calibration map `ψ` takes values in the log-ratio image
$\mathcal{L} = \boldsymbol{\ell}(\Pi_0)$ of a declared posterior domain
$\Pi_0 \subseteq \mathrm{int}(\Delta_K)$, `logRatioCalibratedPosterior` takes values in $\Pi_0$. -/
theorem logRatioCalibratedPosterior_mem_posteriorDomain {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) {P₀ : Set (EuclideanSpace ℝ 𝒳)} (hP₀ : P₀ ⊆ openSimplex 𝒳)
    (ψ : EuclideanSpace ℝ {i // i ≠ r} → EuclideanSpace ℝ {i // i ≠ r})
    (hψ : ∀ z, ψ z ∈ TauCeti.Probability.logisticNormalLogRatio r '' P₀)
    (Q : ProbabilityTheory.Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (C : 𝒴 → 𝒞) (y : 𝒴) :
    logRatioCalibratedPosterior r ψ Q φ C y ∈ P₀ := by
  obtain ⟨π, hπ, hπ_eq⟩ :=
    hψ (TauCeti.Probability.logisticNormalLogRatio r (lexicalComposition Q φ (C y)))
  rw [logRatioCalibratedPosterior_apply, ← hπ_eq,
    logisticNormalChart_logisticNormalLogRatio r (hP₀ hπ)]
  exact hπ

/-- Measurability of `logRatioCalibratedPosterior` as a map from the positive-expressed operating
domain $\mathcal{Y}_{0,u}^+ = \{y \in \mathcal{Y}_0 : C_u(y) \in \mathcal{C}_u^+\}$ into
`openSimplex 𝒳`. -/
theorem measurable_logRatioCalibratedPosterior_on_operatingDomain {𝒞 ℛ 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (r : 𝒳) {ψ : EuclideanSpace ℝ {i // i ≠ r} → EuclideanSpace ℝ {i // i ≠ r}}
    (hψ : Measurable ψ)
    (Q : ProbabilityTheory.Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    {C : 𝒴 → 𝒞} (hC : Measurable C) (Y₀ : Set 𝒴) :
    Measurable (fun y : {y : 𝒴 // y ∈ Y₀ ∧ C y ∈ posExpressedDomain Q φ} ↦
      (⟨logRatioCalibratedPosterior r ψ Q φ C y.1,
        logRatioCalibratedPosterior_mem_openSimplex r ψ Q φ C y.1⟩ : openSimplex 𝒳)) := by
  have hcomp :
      Measurable (fun y : {y : 𝒴 // y ∈ Y₀ ∧ C y ∈ posExpressedDomain Q φ} ↦
        logRatioCalibratedPosterior r ψ Q φ C y.1) := by
    have hfun :
        (fun y : {y : 𝒴 // y ∈ Y₀ ∧ C y ∈ posExpressedDomain Q φ} ↦
          logRatioCalibratedPosterior r ψ Q φ C y.1) =
        TauCeti.Probability.logisticNormalChart r ∘ ψ ∘
          TauCeti.Probability.logisticNormalLogRatio r ∘
          lexicalComposition Q φ ∘ C ∘ Subtype.val := by
      ext y x
      simp
    rw [hfun]
    exact (TauCeti.Probability.measurable_logisticNormalChart r).comp
      (hψ.comp ((TauCeti.Probability.measurable_logisticNormalLogRatio r).comp
        ((measurable_lexicalComposition Q φ hφ).comp (hC.comp measurable_subtype_coe))))
  exact hcomp.subtype_mk

/-! ### Quantitative observability and empirical residual minimizers -/

/-- Quantitative lower observability modulus on `L`: the forward map `h` separates distinct
elements `ℓ, ℓ' ∈ L` by at least `c * ‖ℓ - ℓ'‖`. -/
def HasLowerObservabilityModulus {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (L : Set E) (h : E → F) (c : ℝ) : Prop :=
  ∀ ℓ ∈ L, ∀ ℓ' ∈ L, c * ‖ℓ - ℓ'‖ ≤ ‖h ℓ - h ℓ'‖

/-- Definitional unfolding of `HasLowerObservabilityModulus`. -/
theorem hasLowerObservabilityModulus_def {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (L : Set E) (h : E → F) (c : ℝ) :
    HasLowerObservabilityModulus L h c =
      (∀ ℓ ∈ L, ∀ ℓ' ∈ L, c * ‖ℓ - ℓ'‖ ≤ ‖h ℓ - h ℓ'‖) := by
  rfl

/-- Characterization of `HasLowerObservabilityModulus`. -/
@[simp]
theorem hasLowerObservabilityModulus_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {L : Set E} {h : E → F} {c : ℝ} :
    HasLowerObservabilityModulus L h c ↔
      ∀ ℓ ∈ L, ∀ ℓ' ∈ L, c * ‖ℓ - ℓ'‖ ≤ ‖h ℓ - h ℓ'‖ := by
  rfl

/-- Empirical residual minimizer predicate: `ℓHat ∈ L` minimizes `‖lam - h ℓ‖` over `ℓ ∈ L`. -/
def IsArgMinResidualOn {E F : Type*} [NormedAddCommGroup F]
    (L : Set E) (h : E → F) (lam : F) (ℓHat : E) : Prop :=
  ℓHat ∈ L ∧ ∀ ℓ ∈ L, ‖lam - h ℓHat‖ ≤ ‖lam - h ℓ‖

/-- Definitional unfolding of `IsArgMinResidualOn`. -/
theorem isArgMinResidualOn_def {E F : Type*} [NormedAddCommGroup F]
    (L : Set E) (h : E → F) (lam : F) (ℓHat : E) :
    IsArgMinResidualOn L h lam ℓHat =
      (ℓHat ∈ L ∧ ∀ ℓ ∈ L, ‖lam - h ℓHat‖ ≤ ‖lam - h ℓ‖) := by
  rfl

/-- Characterization of `IsArgMinResidualOn`. -/
@[simp]
theorem isArgMinResidualOn_iff {E F : Type*} [NormedAddCommGroup F]
    {L : Set E} {h : E → F} {lam : F} {ℓHat : E} :
    IsArgMinResidualOn L h lam ℓHat ↔
      ℓHat ∈ L ∧ ∀ ℓ ∈ L, ‖lam - h ℓHat‖ ≤ ‖lam - h ℓ‖ := by
  rfl

/-- Existence of an empirical residual minimizer on a nonempty compact domain `L` when `h` is
continuous on `L`. -/
theorem exists_isArgMinResidualOn_of_isCompact {E F : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F]
    (L : Set E) (hL_compact : IsCompact L) (hL_ne : L.Nonempty)
    (h : E → F) (hcont : ContinuousOn h L) (lam : F) :
    ∃ ℓHat, IsArgMinResidualOn L h lam ℓHat := by
  have hobj : ContinuousOn (fun ℓ ↦ ‖lam - h ℓ‖) L :=
    (continuousOn_const.sub hcont).norm
  obtain ⟨ℓHat, hℓHat_mem, hℓHat_min⟩ := hL_compact.exists_isMinOn hL_ne hobj
  exact ⟨ℓHat, isArgMinResidualOn_iff.mpr ⟨hℓHat_mem, fun ℓ hℓ ↦ hℓHat_min hℓ⟩⟩

/-! ### Stable nonlinear inverse recovery -/

/-- Stable nonlinear inverse recovery: when `h` has lower observability modulus `c > 0` on `L`,
the residual at `ℓStar ∈ L` is at most `δ`, and `ℓHat` minimizes the residual on `L`, the
parameter error satisfies `‖ℓHat - ℓStar‖ ≤ 2 * δ / c`. -/
theorem stable_nonlinear_recovery {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (L : Set E) (h : E → F) {c δ : ℝ} (hc : 0 < c)
    (hmod : HasLowerObservabilityModulus L h c)
    {ℓStar ℓHat : E} {lam : F} (hℓStar : ℓStar ∈ L)
    (hr : ‖lam - h ℓStar‖ ≤ δ) (hmin : IsArgMinResidualOn L h lam ℓHat) :
    ‖ℓHat - ℓStar‖ ≤ 2 * δ / c := by
  obtain ⟨hℓHat, hmin_le⟩ := isArgMinResidualOn_iff.mp hmin
  have hobs : c * ‖ℓHat - ℓStar‖ ≤ ‖h ℓHat - h ℓStar‖ :=
    hasLowerObservabilityModulus_iff.mp hmod ℓHat hℓHat ℓStar hℓStar
  have htri : ‖h ℓHat - h ℓStar‖ ≤ 2 * δ := by
    calc
      ‖h ℓHat - h ℓStar‖
          = ‖(lam - h ℓStar) - (lam - h ℓHat)‖ := by congr 1; abel
      _ ≤ ‖lam - h ℓStar‖ + ‖lam - h ℓHat‖ := norm_sub_le _ _
      _ ≤ ‖lam - h ℓStar‖ + ‖lam - h ℓStar‖ := add_le_add_right (hmin_le ℓStar hℓStar) _
      _ ≤ δ + δ := add_le_add hr hr
      _ = 2 * δ := by ring
  exact (le_div_iff₀ hc).mpr (mul_comm ‖ℓHat - ℓStar‖ c ▸ hobs.trans htri)

/-- Existence and quantitative stability of nonlinear inverse recovery on a nonempty compact
domain `L` when `h` is continuous on `L`. -/
theorem exists_stable_nonlinear_recovery_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (L : Set E) (hL_compact : IsCompact L) (hL_ne : L.Nonempty)
    (h : E → F) (hcont : ContinuousOn h L) {c δ : ℝ} (hc : 0 < c)
    (hmod : HasLowerObservabilityModulus L h c)
    {ℓStar : E} {lam : F} (hℓStar : ℓStar ∈ L)
    (hr : ‖lam - h ℓStar‖ ≤ δ) :
    ∃ ℓHat, IsArgMinResidualOn L h lam ℓHat ∧ ‖ℓHat - ℓStar‖ ≤ 2 * δ / c := by
  obtain ⟨ℓHat, hmin⟩ := exists_isArgMinResidualOn_of_isCompact L hL_compact hL_ne h hcont lam
  exact ⟨ℓHat, hmin, stable_nonlinear_recovery L h hc hmod hℓStar hr hmin⟩

/-! ### Affine observability and singular-value recovery -/

/-- Affine forward calibration map `ℓ ↦ B ℓ + d` in log-ratio coordinates. -/
def affineForwardMap {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (B : E →L[ℝ] F) (d : F) (ℓ : E) : F :=
  B ℓ + d

/-- Definitional unfolding of `affineForwardMap`. -/
theorem affineForwardMap_def {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (B : E →L[ℝ] F) (d : F) :
    affineForwardMap B d = fun ℓ ↦ B ℓ + d := by
  rfl

/-- Pointwise evaluation of `affineForwardMap`. -/
@[simp]
theorem affineForwardMap_apply {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (B : E →L[ℝ] F) (d : F) (ℓ : E) :
    affineForwardMap B d ℓ = B ℓ + d := by
  rfl

/-- An injective continuous linear operator `B : E →L[ℝ] F` on a nontrivial finite-dimensional
real inner product space has strictly positive smallest nonzero singular value. -/
theorem smallestNonzeroSingularValue_pos_of_injective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (hB : Function.Injective B) :
    0 < B.smallestNonzeroSingularValue := by
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff]
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  intro h0
  apply hx
  apply hB
  simp [h0]

/-- When `B : E →L[ℝ] F` has full column rank (`Function.Injective B`) on a nontrivial
finite-dimensional real inner product space `E`, `B.smallestNonzeroSingularValue` coincides with
the smallest singular value $\sigma_{\min}(B) = \sigma_{\dim E - 1}(B)$. -/
theorem smallestNonzeroSingularValue_eq_singularValues_of_injective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (hB : Function.Injective B) :
    B.smallestNonzeroSingularValue = B.toLinearMap.singularValues (Module.finrank ℝ E - 1) := by
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, LinearMap.finrank_range_of_inj hB]
  simp [Module.finrank_pos.ne']

private lemma mem_ker_orthogonal_of_injective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : E →L[ℝ] F} (hB : Function.Injective B) (x : E) :
    x ∈ (LinearMap.ker B.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hu0 : u = 0 := hB (by simpa using LinearMap.mem_ker.mp hu)
  rw [hu0, inner_zero_left]

private lemma smallestNonzeroSingularValue_mul_norm_le_of_injective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {B : E →L[ℝ] F} (hB : Function.Injective B) (x : E) :
    B.smallestNonzeroSingularValue * ‖x‖ ≤ ‖B x‖ :=
  B.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
    (mem_ker_orthogonal_of_injective hB x)

/-- Global Euclidean lower observability modulus for an injective affine forward map:
`B.smallestNonzeroSingularValue` is a valid lower modulus on any domain `L`. -/
theorem affine_observability_modulus {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Set E) (B : E →L[ℝ] F) (hB : Function.Injective B) (d : F) :
    HasLowerObservabilityModulus L (affineForwardMap B d) B.smallestNonzeroSingularValue := by
  rw [hasLowerObservabilityModulus_iff]
  intro ℓ _ ℓ' _
  have hdiff : affineForwardMap B d ℓ - affineForwardMap B d ℓ' = B (ℓ - ℓ') := by
    simp only [affineForwardMap_apply, map_sub]
    abel
  rw [hdiff]
  exact smallestNonzeroSingularValue_mul_norm_le_of_injective hB (ℓ - ℓ')

/-- Oracle Moore--Penrose inverse recovery map `lam ↦ B⁺ (lam - d)` for an affine forward model
`ℓ ↦ B ℓ + d`. -/
noncomputable def oracleAffineInverse {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (d : F) (lam : F) : E :=
  B.toLinearMap.moorePenroseInverse (lam - d)

/-- Definitional unfolding of `oracleAffineInverse`. -/
theorem oracleAffineInverse_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (d : F) (lam : F) :
    oracleAffineInverse B d lam = B.toLinearMap.moorePenroseInverse (lam - d) := by
  rfl

/-- Exact left-inverse property of `oracleAffineInverse` on noiseless affine observations when `B`
has full column rank (`Function.Injective B`). -/
theorem oracleAffineInverse_affineForwardMap {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (hB : Function.Injective B) (d : F) (ℓ : E) :
    oracleAffineInverse B d (affineForwardMap B d ℓ) = ℓ := by
  rw [oracleAffineInverse_def, affineForwardMap_apply, add_sub_cancel_right]
  exact LinearMap.congr_fun
    (LinearMap.moorePenroseInverse_comp_of_injective B.toLinearMap hB) ℓ

/-- For any observation `lam`, `oracleAffineInverse B d lam` minimizes the Euclidean affine
residual `‖lam - affineForwardMap B d ℓ‖` over `Set.univ`. -/
theorem isArgMinResidualOn_univ_oracleAffineInverse {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (d : F) (lam : F) :
    IsArgMinResidualOn Set.univ (affineForwardMap B d) lam (oracleAffineInverse B d lam) := by
  rw [isArgMinResidualOn_iff, oracleAffineInverse_def]
  refine ⟨Set.mem_univ _, fun ℓ _ ↦ ?_⟩
  have hls :=
    (ContinuousLinearMap.isLeastSquaresSol_iff.mp
      (B.isLeastSquaresSol_moorePenroseInverse (lam - d))) ℓ
  have hnorm (x : E) : ‖lam - affineForwardMap B d x‖ = ‖B x - (lam - d)‖ := by
    rw [affineForwardMap_apply, norm_sub_rev]
    congr 1
    abel
  rwa [hnorm, hnorm]

/-- Quantitative recovery error bound for the oracle Moore--Penrose affine inverse: when `B` is
injective and `‖lam - affineForwardMap B d ℓStar‖ ≤ δ`, the recovery error is bounded by
`δ / B.smallestNonzeroSingularValue`. -/
theorem oracleAffineInverse_error_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) (hB : Function.Injective B) (d : F)
    {ℓStar : E} {lam : F} {δ : ℝ}
    (hr : ‖lam - affineForwardMap B d ℓStar‖ ≤ δ) :
    ‖oracleAffineInverse B d lam - ℓStar‖ ≤ δ / B.smallestNonzeroSingularValue := by
  rw [oracleAffineInverse_def]
  set xHat : E := B.toLinearMap.moorePenroseInverse (lam - d)
  have hls : B.IsLeastSquaresSol (lam - d) xHat :=
    B.isLeastSquaresSol_moorePenroseInverse (lam - d)
  have hpyth := B.norm_apply_sub_sq_eq_add_of_isLeastSquaresSol hls ℓStar
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hr
  have hBnorm_sq : ‖B (xHat - ℓStar)‖ ^ 2 ≤ δ ^ 2 := by
    have hcomm : ‖B (xHat - ℓStar)‖ = ‖B (ℓStar - xHat)‖ := by
      rw [map_sub, map_sub, norm_sub_rev]
    have hres_eq : ‖B ℓStar - (lam - d)‖ = ‖lam - affineForwardMap B d ℓStar‖ := by
      rw [affineForwardMap_apply, norm_sub_rev]
      congr 1
      abel
    have hle_sq : ‖B (xHat - ℓStar)‖ ^ 2 ≤ ‖B ℓStar - (lam - d)‖ ^ 2 := by
      rw [hcomm]
      linarith [sq_nonneg ‖B xHat - (lam - d)‖]
    have hr' : ‖B ℓStar - (lam - d)‖ ≤ δ := hres_eq ▸ hr
    exact hle_sq.trans ((sq_le_sq₀ (norm_nonneg _) hδ_nonneg).mpr hr')
  have hBnorm : ‖B (xHat - ℓStar)‖ ≤ δ :=
    (sq_le_sq₀ (norm_nonneg _) hδ_nonneg).mp hBnorm_sq
  have hσ : B.smallestNonzeroSingularValue * ‖xHat - ℓStar‖ ≤ δ :=
    (smallestNonzeroSingularValue_mul_norm_le_of_injective hB (xHat - ℓStar)).trans hBnorm
  have hpos : 0 < B.smallestNonzeroSingularValue :=
    smallestNonzeroSingularValue_pos_of_injective B hB
  exact (le_div_iff₀ hpos).mpr (mul_comm ‖xHat - ℓStar‖ _ ▸ hσ)

/-- Convex-constrained affine residual minimization recovery bound: when `L` is convex, `B` has
full column rank, `ℓStar ∈ L`, and `‖lam - affineForwardMap B d ℓStar‖ ≤ δ`, any empirical
residual minimizer `ℓHat` on `L` satisfies `‖ℓHat - ℓStar‖ ≤ δ / B.smallestNonzeroSingularValue`.
-/
theorem convex_constrained_affine_recovery {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Set E} (hL_conv : Convex ℝ L)
    (B : E →L[ℝ] F) (hB : Function.Injective B) (d : F)
    {ℓStar ℓHat : E} {lam : F} {δ : ℝ}
    (hℓStar : ℓStar ∈ L)
    (hr : ‖lam - affineForwardMap B d ℓStar‖ ≤ δ)
    (hmin : IsArgMinResidualOn L (affineForwardMap B d) lam ℓHat) :
    ‖ℓHat - ℓStar‖ ≤ δ / B.smallestNonzeroSingularValue := by
  obtain ⟨hℓHat, hmin_le⟩ := isArgMinResidualOn_iff.mp hmin
  set y : F := lam - d
  set u : F := B ℓHat - y
  set v : F := B (ℓStar - ℓHat)
  have hres_eq (ℓ : E) : ‖lam - affineForwardMap B d ℓ‖ = ‖B ℓ - y‖ := by
    rw [affineForwardMap_apply, norm_sub_rev]
    congr 1
    dsimp [y]
    abel
  have hinner : 0 ≤ inner ℝ u v := by
    by_contra hlt
    push Not at hlt
    set den : ℝ := ‖v‖ ^ 2 + 1
    have hden : 0 < den := by positivity
    set t : ℝ := min 1 (-inner ℝ u v / den)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hden)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_ratio : t ≤ -inner ℝ u v / den := min_le_right _ _
    set ℓt : E := (1 - t) • ℓHat + t • ℓStar
    have hℓt_mem : ℓt ∈ L :=
      hL_conv hℓHat hℓStar (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hBℓt : B ℓt - y = u + t • v := by
      have hℓt_eq : ℓt = ℓHat + t • (ℓStar - ℓHat) := by
        dsimp [ℓt]
        module
      rw [hℓt_eq, map_add, map_smul]
      dsimp [u, v]
      abel
    have hle_norm : ‖u‖ ≤ ‖u + t • v‖ := by
      rw [← hBℓt, ← hres_eq ℓHat, ← hres_eq ℓt]
      exact hmin_le ℓt hℓt_mem
    have hle_sq : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle_norm
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow] at hle_sq
    have hquad : 0 ≤ t * (2 * inner ℝ u v + t * ‖v‖ ^ 2) := by linarith
    have hlin : 0 ≤ 2 * inner ℝ u v + t * ‖v‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hquad ht_pos
    have hupper : 2 * inner ℝ u v + t * ‖v‖ ^ 2 ≤
        inner ℝ u v * (‖v‖ ^ 2 + 2) / den := by
      have hmul : t * ‖v‖ ^ 2 ≤ (-inner ℝ u v / den) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ht_le_ratio (sq_nonneg _)
      have hden_ne : den ≠ 0 := hden.ne'
      have hident : 2 * inner ℝ u v + (-inner ℝ u v / den) * ‖v‖ ^ 2 =
          inner ℝ u v * (‖v‖ ^ 2 + 2) / den := by
        calc
          2 * inner ℝ u v + (-inner ℝ u v / den) * ‖v‖ ^ 2
              = (2 * inner ℝ u v * den) / den + (-inner ℝ u v * ‖v‖ ^ 2) / den := by
                rw [mul_div_cancel_right₀ _ hden_ne, div_mul_eq_mul_div]
          _ = inner ℝ u v * (2 * den - ‖v‖ ^ 2) / den := by ring
          _ = inner ℝ u v * (‖v‖ ^ 2 + 2) / den := by
              congr 2; dsimp [den]; ring
      linarith
    have hneg : inner ℝ u v * (‖v‖ ^ 2 + 2) / den < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt (by positivity)) hden
    linarith
  have huv_eq : u + v = B ℓStar - y := by
    dsimp [u, v]
    rw [map_sub]
    abel
  have hv_sq : ‖v‖ ^ 2 ≤ ‖B ℓStar - y‖ ^ 2 := by
    rw [← huv_eq, norm_add_sq_real]
    linarith [sq_nonneg ‖u‖, hinner]
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hr
  have hv_le : ‖v‖ ≤ δ := by
    have h1 : ‖v‖ ≤ ‖B ℓStar - y‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hv_sq
    exact h1.trans (hres_eq ℓStar ▸ hr)
  have hBnorm : ‖B (ℓHat - ℓStar)‖ ≤ δ := by
    have hcomm : ‖B (ℓHat - ℓStar)‖ = ‖v‖ := by
      dsimp [v]
      rw [map_sub, map_sub, norm_sub_rev]
    exact hcomm ▸ hv_le
  have hσ : B.smallestNonzeroSingularValue * ‖ℓHat - ℓStar‖ ≤ δ :=
    (smallestNonzeroSingularValue_mul_norm_le_of_injective hB (ℓHat - ℓStar)).trans hBnorm
  have hpos : 0 < B.smallestNonzeroSingularValue :=
    smallestNonzeroSingularValue_pos_of_injective B hB
  exact (le_div_iff₀ hpos).mpr (mul_comm ‖ℓHat - ℓStar‖ _ ▸ hσ)

/-! ### Within-between Aitchison error decomposition -/

/-- Within-between squared-error decomposition in any real inner product space: the mean squared
error of observations $z_r$ around a target $\theta$ equals the within-group variance around the
sample mean $\overline{z}$ plus the squared distance from $\overline{z}$ to $\theta$. -/
theorem within_between_error_decomposition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] (z : ρ → E) (θ : E) :
    let zBar : E := (Fintype.card ρ : ℝ)⁻¹ • ∑ r : ρ, z r
    (Fintype.card ρ : ℝ)⁻¹ * ∑ r : ρ, ‖z r - θ‖ ^ 2 =
      (Fintype.card ρ : ℝ)⁻¹ * ∑ r : ρ, ‖z r - zBar‖ ^ 2 + ‖zBar - θ‖ ^ 2 := by
  intro zBar
  have hR : (Fintype.card ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_diff : ∑ r : ρ, (z r - zBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card ρ) zBar, smul_smul,
      mul_inv_cancel₀ hR, one_smul, sub_self]
  have hsum_inner : ∑ r : ρ, ⟪z r - zBar, zBar - θ⟫ = 0 := by
    rw [← sum_inner, hsum_diff, inner_zero_left]
  have hterm (r : ρ) :
      ‖z r - θ‖ ^ 2 =
        ‖z r - zBar‖ ^ 2 + 2 * ⟪z r - zBar, zBar - θ⟫ + ‖zBar - θ‖ ^ 2 := by
    have hsplit : z r - θ = (z r - zBar) + (zBar - θ) := by abel
    rw [hsplit, norm_add_sq_real]
  have hsum_sq :
      ∑ r : ρ, ‖z r - θ‖ ^ 2 =
        (∑ r : ρ, ‖z r - zBar‖ ^ 2) + (Fintype.card ρ : ℝ) * ‖zBar - θ‖ ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inner,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_sq, mul_add, ← mul_assoc, inv_mul_cancel₀ hR, one_mul]

/-- Within-between Aitchison error decomposition for repeated probability estimates
$\widehat{\boldsymbol{\pi}}_r$ and target $\boldsymbol{\pi}^\star$ in ILR coordinates. -/
theorem aitchison_within_between_decomposition
    {𝒳 ι ρ : Type*} [Fintype 𝒳] [Fintype ι] [Fintype ρ] [Nonempty ρ]
    (V : Matrix 𝒳 ι ℝ) (piHat : ρ → EuclideanSpace ℝ 𝒳) (piStar : EuclideanSpace ℝ 𝒳) :
    let zBar : EuclideanSpace ℝ ι :=
      (Fintype.card ρ : ℝ)⁻¹ • ∑ r : ρ, ilrCoord V (piHat r)
    (Fintype.card ρ : ℝ)⁻¹ * ∑ r : ρ, ‖ilrCoord V (piHat r) - ilrCoord V piStar‖ ^ 2 =
      (Fintype.card ρ : ℝ)⁻¹ * ∑ r : ρ, ‖ilrCoord V (piHat r) - zBar‖ ^ 2 +
        ‖zBar - ilrCoord V piStar‖ ^ 2 :=
  within_between_error_decomposition (fun r ↦ ilrCoord V (piHat r)) (ilrCoord V piStar)

end Papers.arxiv_2607_17447

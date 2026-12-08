module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Lee, "A generalized Liouville theorem via
division", arXiv:2607.00863 (v1), https://arxiv.org/abs/2607.00863v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_00863.Prerequisites.Analysis.Distribution.AdmissibleSymbol
public import PaperLib.Analysis.Distribution.SphereMultiLayer

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor

/-!
# Generalized Liouville Theorem via Division: Solution and Flatness Predicates

This module introduces the solution, canonical-representative, sphere zero-set, and finite-order
flatness predicates for the equation `P(i∇) u = 0` on Lizorkin and tempered distributions studied
in David Lee, *"A generalized Liouville theorem via division"* (`arXiv:2607.00863v1`), constructs
the smooth radial Taylor quotient `radialSymbolQuotient` (`Q(r, u)` in Section 2, Step 4),
establishes the Fourier-division and radial-derivative characterizations (including Section 2,
Step 2), and provides radial power criteria and poly-Helmholtz non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2607_00863.Euc`: shorthand for `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2607_00863.IsLizorkinSolution`,
* `Papers.arxiv_2607_00863.IsCanonicalRepresentative`,
  `Papers.arxiv_2607_00863.IsCanonicalSolution`: Lizorkin solutions of `P(i∇) u = 0`,
  zero-frequency-
  avoiding canonical tempered representatives, and canonical tempered solutions, together with
  uniqueness (`IsCanonicalRepresentative.unique`), sphere-supported injectivity
  (`toLizorkin_fourierPhysInvCLM_injOn_dsupport_subset_sphere`), and Fourier division equivalences
  (`isLizorkinSolution_iff_admissibleMulPsi_eq_zero`, `isCanonicalSolution_iff_division`).
* `Papers.arxiv_2607_00863.HasSphereZeroSet`, `Papers.arxiv_2607_00863.VanishesToOrderOnSphere`,
  `Papers.arxiv_2607_00863.HasLiteralMaxFlatnessOrder`,
  `Papers.arxiv_2607_00863.HasUniformFlatnessOrder`:
  unit-sphere zero-set condition and finite-order radial flatness predicates (both in the literal
  global-quantifier form of `\eqref{eqn:flatness_condition}` and in the pointwise-uniform form
  used in Step 4), with reflection invariance and radial equivalence
  `hasLiteralMaxFlatnessOrder_iff_hasUniformFlatnessOrder_of_radial`.
* `Papers.arxiv_2607_00863.radialSymbolQuotient`,
  `Papers.arxiv_2607_00863.contDiffOn_radialSymbolQuotient`,
  `Papers.arxiv_2607_00863.eq_norm_sub_one_pow_mul_radialSymbolQuotient`,
  `Papers.arxiv_2607_00863.vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero`,
  `Papers.arxiv_2607_00863.tendsto_div_pow_succ_of_vanishesToOrderOnSphere`,
  `Papers.arxiv_2607_00863.hasUniformFlatnessOrder_iff_iterate_radialDeriv`,
  `Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_iff_iterate_radialDeriv`: smooth radial
  Taylor
  quotient, radial-derivative characterization of vanishing order (Step 2), and exactness criteria.
* `Papers.arxiv_2607_00863.hasUniformFlatnessOrder_radial_pow_of_hasDerivAt`,
  `Papers.arxiv_2607_00863.isAdmissibleSymbol_normSq_sub_one_pow`,
  `Papers.arxiv_2607_00863.hasSphereZeroSet_normSq_sub_one_pow`,
  `Papers.arxiv_2607_00863.hasUniformFlatnessOrder_normSq_sub_one_pow`,
  `Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_normSq_sub_one_pow`: radial power flatness
  criterion and joint non-vacuity witnesses on `ξ ↦ (‖ξ‖² - 1)^(N + 1)`.

## Source correspondence

* `main.tex` (`arXiv:2607.00863v1`):
  * `\label{eqn:intro}`, Definition 2 (`main.tex:144–166`), Remark 1 (`main.tex:195–197`), and
    `\label{eqn:division_problem}`: `IsLizorkinSolution`, `IsCanonicalRepresentative`,
    `IsCanonicalSolution`, `IsCanonicalRepresentative.unique`,
    `isLizorkinSolution_iff_forall_apply_eq_zero`,
    `isLizorkinSolution_iff_admissibleMulPsi_eq_zero`, `isCanonicalSolution_iff_division`.
  * `\label{thm:main-intro}` conditions (i)–(ii):
    `HasSphereZeroSet`, `VanishesToOrderOnSphere`, `HasLiteralMaxFlatnessOrder`,
    `HasUniformFlatnessOrder`.
  * Section 2, Step 2 (`main.tex:353–359`) and Step 4 quotient (`main.tex:414–421`):
    `radialSymbolQuotient`, `contDiffOn_radialSymbolQuotient`,
    `eq_norm_sub_one_pow_mul_radialSymbolQuotient`,
    `vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero`,
    `tendsto_div_pow_succ_of_vanishesToOrderOnSphere`,
    `hasUniformFlatnessOrder_iff_iterate_radialDeriv`.

## Formalization Notes

* In `\label{thm:main-intro}` (`arXiv:2607.00863v1`, `main.tex:231–235`), condition (ii) states
  that `N` is the largest integer in `ℕ₀` such that `lim_{r → 1} P(ru) / (r - 1)^N = 0` holds for
  all `u ∈ S^{d-1}` (`HasLiteralMaxFlatnessOrder P N`), whereas Step 4 (`main.tex:421`) uses
  pointwise non-vanishing of `Q(1, u)` across all `u ∈ S^{d-1}` (`HasUniformFlatnessOrder P N`).
  Both notions coincide for all radial symbols
  (`hasLiteralMaxFlatnessOrder_iff_hasUniformFlatnessOrder_of_radial`), while non-radial symbols
  with direction-dependent vanishing order require `HasUniformFlatnessOrder`; see
  `README.md#formalization-notes` and `Papers/arxiv_2607_00863/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2607_00863

open TemperedDistribution

/-- Shorthand for `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ### Solution predicates and canonical zero-frequency-avoiding representatives -/

section SolutionsAndRepresentatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A Lizorkin distribution `u : 𝒵'(E, ℂ)` solves `P(i∇) u = 0` if
`TemperedDistribution.admissibleOpLizorkin hP u = 0`. -/
def IsLizorkinSolution {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) : Prop :=
  TemperedDistribution.admissibleOpLizorkin hP u = 0

/-- Definitional unfolding of `IsLizorkinSolution`. -/
theorem isLizorkinSolution_def {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution hP u ↔ TemperedDistribution.admissibleOpLizorkin hP u = 0 := Iff.rfl

@[simp, grind =]
theorem isLizorkinSolution_iff {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution hP u ↔ TemperedDistribution.admissibleOpLizorkin hP u = 0 := Iff.rfl

/-- Test-function pairing characterization of `IsLizorkinSolution`: `u` solves `P(i∇) u = 0` in
`𝒵'(E, ℂ)` if and only if `u (P(-i∇) φ) = 0` for all `φ ∈ 𝒵(E)`. -/
theorem isLizorkinSolution_iff_forall_apply_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution hP u ↔
      ∀ φ : SchwartzMap.lizorkinSubmodule E,
        u (SchwartzMap.admissibleOpNegLizorkinCLM hP φ) = 0 := by
  rw [isLizorkinSolution_iff, ContinuousLinearMap.ext_iff]
  rfl

/-- Frequency-space division characterization of `IsLizorkinSolution`: `P(i∇) u = 0` in `𝒵'(E, ℂ)`
if and only if `M_{P(-·)}^* (𝓕_phys u) = 0` in `Ψ'(E, ℂ)`. -/
theorem isLizorkinSolution_iff_admissibleMulPsi_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution hP u ↔
      TemperedDistribution.admissibleMulPsi hP.comp_neg
        (TemperedDistribution.fourierPhysLizorkinEquiv u) = 0 := by
  rw [isLizorkinSolution_iff, TemperedDistribution.admissibleOpLizorkin_eq_zero_iff]

/-- For a tempered distribution `v : 𝓢'(E, ℂ)`, `toLizorkin v` solves `P(i∇) (toLizorkin v) = 0`
if and only if `(𝓕_phys v) (P(-·) * ψ) = 0` for every `ψ ∈ Ψ(E)`. -/
theorem isLizorkinSolution_toLizorkin_iff_forall_psi {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (v : 𝓢'(E, ℂ)) :
    IsLizorkinSolution hP (TemperedDistribution.toLizorkin v) ↔
      ∀ ψ : SchwartzMap.psiSubmodule E,
        TemperedDistribution.fourierPhysCLM E ℂ v
          ((SchwartzMap.admissibleMulCLM hP.comp_neg ψ : SchwartzMap.psiSubmodule E) :
            𝓢(E, ℂ)) = 0 := by
  rw [isLizorkinSolution_iff_admissibleMulPsi_eq_zero,
    TemperedDistribution.fourierPhysLizorkinEquiv_toLizorkin, ContinuousLinearMap.ext_iff]
  rfl

/-- The zero Lizorkin distribution solves `P(i∇) 0 = 0` for every admissible symbol `P`. -/
theorem isLizorkinSolution_zero {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) :
    IsLizorkinSolution hP 0 := by simp

/-- Lizorkin solutions of `P(i∇) u = 0` are closed under addition. -/
theorem IsLizorkinSolution.add {P : E → ℂ} {hP : SchwartzMap.IsAdmissibleSymbol P}
    {u₁ u₂ : TemperedDistribution.LizorkinDistribution E ℂ}
    (h₁ : IsLizorkinSolution hP u₁) (h₂ : IsLizorkinSolution hP u₂) :
    IsLizorkinSolution hP (u₁ + u₂) := by
  rw [isLizorkinSolution_iff] at h₁ h₂ ⊢; rw [map_add, h₁, h₂, add_zero]

/-- Lizorkin solutions of `P(i∇) u = 0` are closed under `ℂ`-scalar multiplication. -/
theorem IsLizorkinSolution.smul {P : E → ℂ} {hP : SchwartzMap.IsAdmissibleSymbol P}
    {u : TemperedDistribution.LizorkinDistribution E ℂ} (hu : IsLizorkinSolution hP u) (c : ℂ) :
    IsLizorkinSolution hP (c • u) := by
  rw [isLizorkinSolution_iff] at hu ⊢; rw [map_smul, hu, smul_zero]

/-- Lizorkin solutions of `P(i∇) u = 0` are closed under negation. -/
theorem IsLizorkinSolution.neg {P : E → ℂ} {hP : SchwartzMap.IsAdmissibleSymbol P}
    {u : TemperedDistribution.LizorkinDistribution E ℂ} (hu : IsLizorkinSolution hP u) :
    IsLizorkinSolution hP (-u) := by
  rw [isLizorkinSolution_iff] at hu ⊢; rw [map_neg, hu, neg_zero]

/-- Lizorkin solutions of `P(i∇) u = 0` are closed under subtraction. -/
theorem IsLizorkinSolution.sub {P : E → ℂ} {hP : SchwartzMap.IsAdmissibleSymbol P}
    {u₁ u₂ : TemperedDistribution.LizorkinDistribution E ℂ}
    (h₁ : IsLizorkinSolution hP u₁) (h₂ : IsLizorkinSolution hP u₂) :
    IsLizorkinSolution hP (u₁ - u₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- A tempered distribution `v : 𝓢'(E, ℂ)` is a canonical representative of `u : 𝒵'(E, ℂ)` if
`toLizorkin v = u` and `0 ∉ dsupport (fourierPhysCLM E ℂ v)`. -/
def IsCanonicalRepresentative (u : TemperedDistribution.LizorkinDistribution E ℂ)
    (v : 𝓢'(E, ℂ)) : Prop :=
  TemperedDistribution.toLizorkin v = u ∧
    (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v)

/-- Definitional unfolding of `IsCanonicalRepresentative`. -/
theorem isCanonicalRepresentative_def (u : TemperedDistribution.LizorkinDistribution E ℂ)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalRepresentative u v ↔
      TemperedDistribution.toLizorkin v = u ∧
        (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) := Iff.rfl

@[simp, grind =]
theorem isCanonicalRepresentative_iff (u : TemperedDistribution.LizorkinDistribution E ℂ)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalRepresentative u v ↔
      TemperedDistribution.toLizorkin v = u ∧
        (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) := Iff.rfl

/-- Projection to `toLizorkin v = u` from `IsCanonicalRepresentative u v`. -/
theorem IsCanonicalRepresentative.toLizorkin_eq
    {u : TemperedDistribution.LizorkinDistribution E ℂ} {v : 𝓢'(E, ℂ)}
    (hv : IsCanonicalRepresentative u v) : TemperedDistribution.toLizorkin v = u := hv.1

/-- Projection to `0 ∉ dsupport (fourierPhysCLM E ℂ v)` from `IsCanonicalRepresentative u v`. -/
theorem IsCanonicalRepresentative.zero_notMem_dsupport
    {u : TemperedDistribution.LizorkinDistribution E ℂ} {v : 𝓢'(E, ℂ)}
    (hv : IsCanonicalRepresentative u v) :
    (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) := hv.2

/-- **Uniqueness of canonical zero-frequency-avoiding tempered representatives**: a Lizorkin
distribution `u : 𝒵'(E, ℂ)` admits at most one tempered representative `v : 𝓢'(E, ℂ)` whose
physics Fourier transform avoids `0` in its distributional support. -/
theorem IsCanonicalRepresentative.unique
    {u : TemperedDistribution.LizorkinDistribution E ℂ} {v₁ v₂ : 𝓢'(E, ℂ)}
    (h₁ : IsCanonicalRepresentative u v₁) (h₂ : IsCanonicalRepresentative u v₂) : v₁ = v₂ :=
  TemperedDistribution.eq_of_toLizorkin_eq_of_zero_notMem_dsupport_fourierPhysCLM
    (h₁.1.trans h₂.1.symm) h₁.2 h₂.2

/-- Whenever `(0 : E) ∉ dsupport T`, `fourierPhysInvCLM E ℂ T` is a canonical tempered
representative of its Lizorkin restriction. -/
theorem isCanonicalRepresentative_fourierPhysInvCLM_of_zero_notMem_dsupport {T : 𝓢'(E, ℂ)}
    (hT : (0 : E) ∉ Distribution.dsupport T) :
    IsCanonicalRepresentative
      (TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T))
      (TemperedDistribution.fourierPhysInvCLM E ℂ T) :=
  ⟨rfl, by rwa [TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM]⟩

/-- The composition `T ↦ toLizorkin (fourierPhysInvCLM E ℂ T)` is injective on frequency
distributions avoiding `0` in their distributional support. -/
theorem toLizorkin_fourierPhysInvCLM_injOn_zero_notMem_dsupport {T₁ T₂ : 𝓢'(E, ℂ)}
    (h₁ : (0 : E) ∉ Distribution.dsupport T₁) (h₂ : (0 : E) ∉ Distribution.dsupport T₂)
    (heq : TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T₁) =
      TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T₂)) :
    T₁ = T₂ := by
  have hv := (isCanonicalRepresentative_fourierPhysInvCLM_of_zero_notMem_dsupport h₁).unique
    ⟨heq.symm, by rwa [TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM]⟩
  simpa [TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM] using
    congrArg (TemperedDistribution.fourierPhysCLM E ℂ) hv

/-- The composition `T ↦ toLizorkin (fourierPhysInvCLM E ℂ T)` is injective on distributions
supported on `Metric.sphere (0 : E) 1`. -/
theorem toLizorkin_fourierPhysInvCLM_injOn_dsupport_subset_sphere {T₁ T₂ : 𝓢'(E, ℂ)}
    (h₁ : Distribution.dsupport T₁ ⊆ Metric.sphere (0 : E) 1)
    (h₂ : Distribution.dsupport T₂ ⊆ Metric.sphere (0 : E) 1)
    (heq : TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T₁) =
      TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T₂)) :
    T₁ = T₂ :=
  toLizorkin_fourierPhysInvCLM_injOn_zero_notMem_dsupport
    (fun h0 ↦ by have h := h₁ h0; simp at h)
    (fun h0 ↦ by have h := h₂ h0; simp at h) heq

/-- A tempered distribution `v : 𝓢'(E, ℂ)` is a canonical solution of `P(i∇) v = 0` if
`0 ∉ dsupport (fourierPhysCLM E ℂ v)` and `toLizorkin v` solves `P(i∇) (toLizorkin v) = 0` in
`𝒵'(E, ℂ)`. -/
def IsCanonicalSolution {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) (v : 𝓢'(E, ℂ)) :
    Prop :=
  (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) ∧
    IsLizorkinSolution hP (TemperedDistribution.toLizorkin v)

/-- Definitional unfolding of `IsCanonicalSolution`. -/
theorem isCanonicalSolution_def {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution hP v ↔
      (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) ∧
        IsLizorkinSolution hP (TemperedDistribution.toLizorkin v) := Iff.rfl

@[simp, grind =]
theorem isCanonicalSolution_iff {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution hP v ↔
      (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) ∧
        IsLizorkinSolution hP (TemperedDistribution.toLizorkin v) := Iff.rfl

/-- Projection to `0 ∉ dsupport (fourierPhysCLM E ℂ v)` from `IsCanonicalSolution hP v`. -/
theorem IsCanonicalSolution.zero_notMem_dsupport {P : E → ℂ}
    {hP : SchwartzMap.IsAdmissibleSymbol P} {v : 𝓢'(E, ℂ)} (hv : IsCanonicalSolution hP v) :
    (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) := hv.1

/-- Projection to `IsLizorkinSolution hP (toLizorkin v)` from `IsCanonicalSolution hP v`. -/
theorem IsCanonicalSolution.isLizorkinSolution {P : E → ℂ}
    {hP : SchwartzMap.IsAdmissibleSymbol P} {v : 𝓢'(E, ℂ)} (hv : IsCanonicalSolution hP v) :
    IsLizorkinSolution hP (TemperedDistribution.toLizorkin v) := hv.2

/-- Every canonical solution `v` is the canonical tempered representative of `toLizorkin v`. -/
theorem IsCanonicalSolution.isCanonicalRepresentative {P : E → ℂ}
    {hP : SchwartzMap.IsAdmissibleSymbol P} {v : 𝓢'(E, ℂ)} (hv : IsCanonicalSolution hP v) :
    IsCanonicalRepresentative (TemperedDistribution.toLizorkin v) v := ⟨rfl, hv.1⟩

/-- Frequency-division characterization of `IsCanonicalSolution`: `v` is a canonical solution of
`P(i∇) v = 0` iff `0 ∉ dsupport (𝓕_phys v)` and `(𝓕_phys v) (P(-·) * ψ) = 0` for all `ψ ∈ Ψ(E)`. -/
theorem isCanonicalSolution_iff_division {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P)
    (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution hP v ↔
      (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) ∧
        ∀ ψ : SchwartzMap.psiSubmodule E,
          TemperedDistribution.fourierPhysCLM E ℂ v
            ((SchwartzMap.admissibleMulCLM hP.comp_neg ψ : SchwartzMap.psiSubmodule E) :
              𝓢(E, ℂ)) = 0 := by
  rw [isCanonicalSolution_iff, isLizorkinSolution_toLizorkin_iff_forall_psi]

/-- Inverse-Fourier specialization of `isCanonicalSolution_iff_division` for `v = 𝓕_phys⁻¹ T`. -/
theorem isCanonicalSolution_fourierPhysInvCLM_iff {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (T : 𝓢'(E, ℂ)) :
    IsCanonicalSolution hP (TemperedDistribution.fourierPhysInvCLM E ℂ T) ↔
      (0 : E) ∉ Distribution.dsupport T ∧
        ∀ ψ : SchwartzMap.psiSubmodule E,
          T ((SchwartzMap.admissibleMulCLM hP.comp_neg ψ : SchwartzMap.psiSubmodule E) :
            𝓢(E, ℂ)) = 0 := by
  rw [isCanonicalSolution_iff_division, TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM]

/-- The zero tempered distribution is a canonical solution of `P(i∇) v = 0`. -/
theorem isCanonicalSolution_zero {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) :
    IsCanonicalSolution hP 0 := by
  refine ⟨?_, by simp⟩
  rw [map_zero, Distribution.notMem_dsupport_iff]
  exact ⟨Set.univ, fun _ _ ↦ rfl, isOpen_univ, mem_univ 0⟩

end SolutionsAndRepresentatives

/-! ### Unit-sphere zero-set predicate -/

section SphereZeroSet

variable {E : Type*} [NormedAddCommGroup E]

/-- Predicate asserting that the zero set of `P : E → ℂ` is `Metric.sphere (0 : E) 1`. -/
def HasSphereZeroSet (P : E → ℂ) : Prop := {ξ : E | P ξ = 0} = Metric.sphere (0 : E) 1

/-- Definitional unfolding of `HasSphereZeroSet`. -/
theorem hasSphereZeroSet_def (P : E → ℂ) :
    HasSphereZeroSet P ↔ {ξ : E | P ξ = 0} = Metric.sphere (0 : E) 1 := Iff.rfl

@[simp, grind =]
theorem hasSphereZeroSet_iff (P : E → ℂ) :
    HasSphereZeroSet P ↔ {ξ : E | P ξ = 0} = Metric.sphere (0 : E) 1 := Iff.rfl

/-- Pointwise characterization of `P ξ = 0` under `HasSphereZeroSet P`. -/
theorem HasSphereZeroSet.eq_zero_iff {P : E → ℂ} (hP : HasSphereZeroSet P) {ξ : E} :
    P ξ = 0 ↔ ξ ∈ Metric.sphere (0 : E) 1 := by simpa [Set.ext_iff] using congrArg (ξ ∈ ·) hP

/-- Under `HasSphereZeroSet P`, `P` vanishes at every point of `Metric.sphere (0 : E) 1`. -/
theorem HasSphereZeroSet.eq_zero_of_mem_sphere {P : E → ℂ} (hP : HasSphereZeroSet P) {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) : P u = 0 := hP.eq_zero_iff.mpr hu

/-- Under `HasSphereZeroSet P`, `P ξ ≠ 0` whenever `ξ ∉ Metric.sphere (0 : E) 1`. -/
theorem HasSphereZeroSet.ne_zero_of_notMem_sphere {P : E → ℂ} (hP : HasSphereZeroSet P) {ξ : E}
    (hξ : ξ ∉ Metric.sphere (0 : E) 1) : P ξ ≠ 0 := fun h0 ↦ hξ (hP.eq_zero_iff.mp h0)

/-- Reflection invariance of `HasSphereZeroSet`: `{ξ | P (-ξ) = 0} = Metric.sphere 0 1` whenever
`HasSphereZeroSet P`. -/
theorem HasSphereZeroSet.comp_neg {P : E → ℂ} (hP : HasSphereZeroSet P) :
    HasSphereZeroSet (fun ξ : E ↦ P (-ξ)) := by
  rw [hasSphereZeroSet_iff]; ext ξ; simp [hP.eq_zero_iff]

/-- Positive powers preserve `HasSphereZeroSet`: if `HasSphereZeroSet P` and `m ≠ 0`, then
`HasSphereZeroSet (fun ξ ↦ P ξ ^ m)`. -/
theorem HasSphereZeroSet.pow {P : E → ℂ} (hP : HasSphereZeroSet P) {m : ℕ} (hm : m ≠ 0) :
    HasSphereZeroSet (fun ξ : E ↦ P ξ ^ m) := by
  rw [hasSphereZeroSet_iff]; ext ξ; simp [pow_eq_zero_iff hm, hP.eq_zero_iff]

end SphereZeroSet

/-! ### Finite-order radial flatness predicates on the unit sphere -/

section FlatnessPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tendsto_div_pow_anti {g : ℝ → ℂ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (h : Tendsto (fun r : ℝ ↦ g r / (((r - 1 : ℝ) : ℂ) ^ M₂)) (𝓝[≠] (1 : ℝ)) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ g r / (((r - 1 : ℝ) : ℂ) ^ M₁)) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ ↦ (((r - 1 : ℝ) : ℂ) ^ (M₂ - M₁)))
      (𝓝[≠] (1 : ℝ)) (𝓝 (((1 - 1 : ℝ) : ℂ) ^ (M₂ - M₁))) :=
    (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow
      (M₂ - M₁)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto
      (fun r : ℝ ↦ (g r / (((r - 1 : ℝ) : ℂ) ^ M₂)) * (((r - 1 : ℝ) : ℂ) ^ (M₂ - M₁)))
      (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using h.mul hpow
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 1)
  have hne : ((r - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr)
  have hp1 : (((r - 1 : ℝ) : ℂ) ^ M₁) ≠ 0 := pow_ne_zero _ hne
  have hp2 : (((r - 1 : ℝ) : ℂ) ^ (M₂ - M₁)) ≠ 0 := pow_ne_zero _ hne
  have hsplit : (((r - 1 : ℝ) : ℂ) ^ M₂) =
      (((r - 1 : ℝ) : ℂ) ^ M₁) * (((r - 1 : ℝ) : ℂ) ^ (M₂ - M₁)) := by
    rw [← pow_add, Nat.add_sub_of_le hM]
  rw [hsplit]
  field_simp [hp1, hp2]

private theorem isGreatest_tendsto_div_pow_iff {g : ℝ → ℂ} {N : ℕ} :
    IsGreatest
        {M : ℕ | Tendsto (fun r : ℝ ↦ g r / (((r - 1 : ℝ) : ℂ) ^ M)) (𝓝[≠] (1 : ℝ)) (𝓝 0)} N ↔
      Tendsto (fun r : ℝ ↦ g r / (((r - 1 : ℝ) : ℂ) ^ N)) (𝓝[≠] (1 : ℝ)) (𝓝 0) ∧
        ¬ Tendsto (fun r : ℝ ↦ g r / (((r - 1 : ℝ) : ℂ) ^ (N + 1))) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
  refine ⟨fun ⟨hN, hmax⟩ ↦ ⟨hN, fun hsucc ↦ by have := hmax hsucc; omega⟩,
    fun ⟨hN, hnsucc⟩ ↦ ⟨hN, fun M hM ↦ ?_⟩⟩
  by_contra hlt
  exact hnsucc (tendsto_div_pow_anti (by omega : N + 1 ≤ M) hM)

/-- Predicate asserting that `P : E → ℂ` satisfies the radial flatness limit
`lim_{r → 1} P (r • u) / (r - 1)^N = 0` for every `u ∈ Metric.sphere (0 : E) 1`. -/
def VanishesToOrderOnSphere (P : E → ℂ) (N : ℕ) : Prop :=
  ∀ u ∈ Metric.sphere (0 : E) 1,
    Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ N)) (𝓝[≠] (1 : ℝ)) (𝓝 0)

/-- Definitional unfolding of `VanishesToOrderOnSphere`. -/
theorem vanishesToOrderOnSphere_def (P : E → ℂ) (N : ℕ) :
    VanishesToOrderOnSphere P N ↔
      ∀ u ∈ Metric.sphere (0 : E) 1,
        Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ N)) (𝓝[≠] (1 : ℝ)) (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem vanishesToOrderOnSphere_iff (P : E → ℂ) (N : ℕ) :
    VanishesToOrderOnSphere P N ↔
      ∀ u ∈ Metric.sphere (0 : E) 1,
        Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ N)) (𝓝[≠] (1 : ℝ)) (𝓝 0) :=
  Iff.rfl

/-- Downward monotonicity of `VanishesToOrderOnSphere` in the order parameter. -/
theorem VanishesToOrderOnSphere.anti {P : E → ℂ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (h : VanishesToOrderOnSphere P M₂) : VanishesToOrderOnSphere P M₁ :=
  fun u hu ↦ tendsto_div_pow_anti hM (h u hu)

/-- Reflection invariance of `VanishesToOrderOnSphere`. -/
theorem VanishesToOrderOnSphere.comp_neg {P : E → ℂ} {N : ℕ} (h : VanishesToOrderOnSphere P N) :
    VanishesToOrderOnSphere (fun ξ : E ↦ P (-ξ)) N := by
  intro u hu
  have hneg : -u ∈ Metric.sphere (0 : E) 1 := by simpa using hu
  simpa only [smul_neg] using h (-u) hneg

/-- For a symbol continuous away from `0`, order-`0` radial flatness on `Metric.sphere (0 : E) 1`
is equivalent to vanishing on `Metric.sphere (0 : E) 1`. -/
theorem vanishesToOrderOnSphere_zero_iff {P : E → ℂ} (hP : ContinuousOn P ({0}ᶜ)) :
    VanishesToOrderOnSphere P 0 ↔ ∀ u ∈ Metric.sphere (0 : E) 1, P u = 0 := by
  constructor
  · intro h0 u hu
    have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
    have hcont : ContinuousAt (fun r : ℝ ↦ P (r • u)) 1 := by
      have h1 : (1 : ℝ) • u ≠ 0 := by simpa using hu_ne
      exact ContinuousAt.comp (f := fun r : ℝ ↦ r • u)
        (hP.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds h1))
        (continuous_id.smul continuous_const).continuousAt
    have ht1 : Tendsto (fun r : ℝ ↦ P (r • u)) (𝓝[≠] (1 : ℝ)) (𝓝 (P u)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto (fun r : ℝ ↦ P (r • u)) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
      simpa using h0 u hu
    exact tendsto_nhds_unique ht1 ht0
  · intro hvan u hu
    have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
    have hcont : ContinuousAt (fun r : ℝ ↦ P (r • u)) 1 := by
      have h1 : (1 : ℝ) • u ≠ 0 := by simpa using hu_ne
      exact ContinuousAt.comp (f := fun r : ℝ ↦ r • u)
        (hP.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds h1))
        (continuous_id.smul continuous_const).continuousAt
    simpa [hvan u hu] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Literal global-quantifier flatness order from `\eqref{eqn:flatness_condition}`: `N` is the
greatest natural number such that `VanishesToOrderOnSphere P M` holds globally across all
`u ∈ Metric.sphere (0 : E) 1`. -/
def HasLiteralMaxFlatnessOrder (P : E → ℂ) (N : ℕ) : Prop :=
  IsGreatest {M : ℕ | VanishesToOrderOnSphere P M} N

/-- Definitional unfolding of `HasLiteralMaxFlatnessOrder`. -/
theorem hasLiteralMaxFlatnessOrder_def (P : E → ℂ) (N : ℕ) :
    HasLiteralMaxFlatnessOrder P N ↔ IsGreatest {M : ℕ | VanishesToOrderOnSphere P M} N := Iff.rfl

@[simp, grind =]
theorem hasLiteralMaxFlatnessOrder_iff (P : E → ℂ) (N : ℕ) :
    HasLiteralMaxFlatnessOrder P N ↔ IsGreatest {M : ℕ | VanishesToOrderOnSphere P M} N := Iff.rfl

/-- Characterization of `HasLiteralMaxFlatnessOrder P N` as vanishing to order `N` together with
failure of vanishing to order `N + 1`. -/
theorem hasLiteralMaxFlatnessOrder_iff_vanishes_and_not_succ (P : E → ℂ) (N : ℕ) :
    HasLiteralMaxFlatnessOrder P N ↔
      VanishesToOrderOnSphere P N ∧ ¬ VanishesToOrderOnSphere P (N + 1) := by
  rw [hasLiteralMaxFlatnessOrder_iff]
  refine ⟨fun ⟨hN, hmax⟩ ↦ ⟨hN, fun hsucc ↦ by have := hmax hsucc; omega⟩,
    fun ⟨hN, hnsucc⟩ ↦ ⟨hN, fun M hM ↦ ?_⟩⟩
  by_contra hlt; exact hnsucc (hM.anti (by omega : N + 1 ≤ M))

/-- Projection to `VanishesToOrderOnSphere P N` from `HasLiteralMaxFlatnessOrder P N`. -/
theorem HasLiteralMaxFlatnessOrder.vanishesToOrderOnSphere {P : E → ℂ} {N : ℕ}
    (h : HasLiteralMaxFlatnessOrder P N) : VanishesToOrderOnSphere P N := h.1

/-- Uniqueness of the literal maximum flatness order `N`. -/
theorem HasLiteralMaxFlatnessOrder.unique {P : E → ℂ} {N₁ N₂ : ℕ}
    (h₁ : HasLiteralMaxFlatnessOrder P N₁) (h₂ : HasLiteralMaxFlatnessOrder P N₂) : N₁ = N₂ :=
  IsGreatest.unique h₁ h₂

/-- Reflection invariance of `HasLiteralMaxFlatnessOrder`. -/
theorem HasLiteralMaxFlatnessOrder.comp_neg {P : E → ℂ} {N : ℕ}
    (h : HasLiteralMaxFlatnessOrder P N) : HasLiteralMaxFlatnessOrder (fun ξ : E ↦ P (-ξ)) N := by
  rw [hasLiteralMaxFlatnessOrder_iff_vanishes_and_not_succ] at h ⊢
  exact ⟨h.1.comp_neg, fun hsucc ↦ h.2 (by simpa only [neg_neg] using hsucc.comp_neg)⟩

/-- Pointwise-uniform flatness order on `Metric.sphere (0 : E) 1`: at every direction
`u ∈ Metric.sphere (0 : E) 1`, `N` is the greatest natural number `M` for which
`lim_{r → 1} P (r • u) / (r - 1)^M = 0`. -/
def HasUniformFlatnessOrder (P : E → ℂ) (N : ℕ) : Prop :=
  ∀ u ∈ Metric.sphere (0 : E) 1,
    IsGreatest
      {M : ℕ | Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ M)) (𝓝[≠] (1 : ℝ)) (𝓝 0)} N

/-- Definitional unfolding of `HasUniformFlatnessOrder`. -/
theorem hasUniformFlatnessOrder_def (P : E → ℂ) (N : ℕ) :
    HasUniformFlatnessOrder P N ↔
      ∀ u ∈ Metric.sphere (0 : E) 1,
        IsGreatest {M : ℕ |
          Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ M)) (𝓝[≠] (1 : ℝ)) (𝓝 0)} N :=
  Iff.rfl

@[simp, grind =]
theorem hasUniformFlatnessOrder_iff (P : E → ℂ) (N : ℕ) :
    HasUniformFlatnessOrder P N ↔
      ∀ u ∈ Metric.sphere (0 : E) 1,
        IsGreatest {M : ℕ |
          Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ M)) (𝓝[≠] (1 : ℝ)) (𝓝 0)} N :=
  Iff.rfl

/-- Characterization of `HasUniformFlatnessOrder P N` as `VanishesToOrderOnSphere P N` together
with pointwise failure of the `(N + 1)`-st order limit at every `u ∈ Metric.sphere (0 : E) 1`. -/
theorem hasUniformFlatnessOrder_iff_vanishes_and_forall_not_tendsto (P : E → ℂ) (N : ℕ) :
    HasUniformFlatnessOrder P N ↔
      VanishesToOrderOnSphere P N ∧
        ∀ u ∈ Metric.sphere (0 : E) 1,
          ¬ Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ (N + 1))) (𝓝[≠] (1 : ℝ))
            (𝓝 0) := by
  rw [hasUniformFlatnessOrder_iff, vanishesToOrderOnSphere_iff]
  simp_rw [isGreatest_tendsto_div_pow_iff]
  exact ⟨fun h ↦ ⟨fun u hu ↦ (h u hu).1, fun u hu ↦ (h u hu).2⟩,
    fun ⟨h₁, h₂⟩ u hu ↦ ⟨h₁ u hu, h₂ u hu⟩⟩

/-- Projection to `VanishesToOrderOnSphere P N` from `HasUniformFlatnessOrder P N`. -/
theorem HasUniformFlatnessOrder.vanishesToOrderOnSphere {P : E → ℂ} {N : ℕ}
    (h : HasUniformFlatnessOrder P N) : VanishesToOrderOnSphere P N :=
  (hasUniformFlatnessOrder_iff_vanishes_and_forall_not_tendsto P N).mp h |>.1

/-- Reflection invariance of `HasUniformFlatnessOrder`. -/
theorem HasUniformFlatnessOrder.comp_neg {P : E → ℂ} {N : ℕ}
    (h : HasUniformFlatnessOrder P N) : HasUniformFlatnessOrder (fun ξ : E ↦ P (-ξ)) N :=
  fun u hu ↦ by simpa only [smul_neg] using h (-u) (by simpa using hu)

private theorem nonempty_sphere_one [Nontrivial E] : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- On any nontrivial real normed space, pointwise-uniform flatness order implies literal maximum
flatness order. -/
theorem HasUniformFlatnessOrder.hasLiteralMaxFlatnessOrder [Nontrivial E] {P : E → ℂ} {N : ℕ}
    (h : HasUniformFlatnessOrder P N) : HasLiteralMaxFlatnessOrder P N := by
  obtain ⟨hvan, hnot⟩ := (hasUniformFlatnessOrder_iff_vanishes_and_forall_not_tendsto P N).mp h
  obtain ⟨u₀, hu₀⟩ := nonempty_sphere_one (E := E)
  exact (hasLiteralMaxFlatnessOrder_iff_vanishes_and_not_succ P N).mpr
    ⟨hvan, fun hsucc ↦ hnot u₀ hu₀ (hsucc u₀ hu₀)⟩

/-- On any nontrivial real normed space, `HasUniformFlatnessOrder P N` uniquely determines `N`. -/
theorem HasUniformFlatnessOrder.unique [Nontrivial E] {P : E → ℂ} {N₁ N₂ : ℕ}
    (h₁ : HasUniformFlatnessOrder P N₁) (h₂ : HasUniformFlatnessOrder P N₂) : N₁ = N₂ :=
  h₁.hasLiteralMaxFlatnessOrder.unique h₂.hasLiteralMaxFlatnessOrder

/-- **Radial equivalence of flatness orders**: on any nontrivial real normed space `E`, if `P` is
radial away from `0` (`P (r • u) = Φ r` for all `r > 0` and `u ∈ Metric.sphere 0 1`), then
`HasLiteralMaxFlatnessOrder P N` and `HasUniformFlatnessOrder P N` are equivalent. -/
theorem hasLiteralMaxFlatnessOrder_iff_hasUniformFlatnessOrder_of_radial [Nontrivial E]
    {P : E → ℂ} {Φ : ℝ → ℂ}
    (hrad : ∀ r : ℝ, 0 < r → ∀ u ∈ Metric.sphere (0 : E) 1, P (r • u) = Φ r) (N : ℕ) :
    HasLiteralMaxFlatnessOrder P N ↔ HasUniformFlatnessOrder P N := by
  refine ⟨fun hlit ↦ ?_, HasUniformFlatnessOrder.hasLiteralMaxFlatnessOrder⟩
  obtain ⟨hvan, hnot⟩ := (hasLiteralMaxFlatnessOrder_iff_vanishes_and_not_succ P N).mp hlit
  rw [hasUniformFlatnessOrder_iff_vanishes_and_forall_not_tendsto]
  refine ⟨hvan, fun u hu hu_succ ↦ hnot fun u' hu' ↦ ?_⟩
  refine hu_succ.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos)] with r (hr : 0 < r)
  rw [hrad r hr u hu, hrad r hr u' hu']

end FlatnessPredicates

/-! ### Smooth radial Taylor quotient and radial-derivative characterizations -/

section RadialTaylorAndDerivatives

private theorem integral_one_sub_pow (N : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ N = ((N + 1 : ℕ) : ℝ)⁻¹ := by
  let F : ℝ → ℝ := fun t ↦ -((1 - t) ^ (N + 1)) / ((N + 1 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) ^ N) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (N + 1))
        (((N + 1 : ℕ) : ℝ) * (1 - t) ^ (N + 1 - 1) * (-1)) t :=
      (((hasDerivAt_id t).const_sub 1).pow (N + 1)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have h2 : (-(((N + 1 : ℕ) : ℝ) * (1 - t) ^ (N + 1 - 1) * (-1))) / ((N + 1 : ℕ) : ℝ) =
        (1 - t) ^ N := by
      rw [Nat.add_sub_cancel]; push_cast; field_simp
    exact (h1.neg.div_const ((N + 1 : ℕ) : ℝ)).congr_deriv h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow N).intervalIntegrable 0 1)]
  dsimp only [F]
  have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  rw [sub_self, zero_pow (Nat.succ_ne_zero N), sub_zero, one_pow]
  field_simp [hne]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth integral radial Taylor quotient `Q(ξ)` of order `N` for a symbol `P : E → ℂ` away from
`0`, given by `(1 / N!) * ∫_0^1 (1 - t)^N • (radialDeriv^[N + 1] P) (((1 - t) + t * ‖ξ‖) •
radialProj ξ) dt`. -/
def radialSymbolQuotient (N : ℕ) (P : E → ℂ) (ξ : E) : ℂ :=
  (1 / N.factorial : ℂ) *
    ∫ t in (0 : ℝ)..1,
      ((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] P) (((1 - t) + t * ‖ξ‖) • radialProj ξ)

/-- Definitional unfolding of `radialSymbolQuotient`. -/
theorem radialSymbolQuotient_def (N : ℕ) (P : E → ℂ) (ξ : E) :
    radialSymbolQuotient N P ξ =
      (1 / N.factorial : ℂ) *
        ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] P) (((1 - t) + t * ‖ξ‖) • radialProj ξ) := rfl

/-- `radialSymbolQuotient N P` is infinitely differentiable on `{0}ᶜ` whenever `P` is. -/
theorem contDiffOn_radialSymbolQuotient (N : ℕ) {P : E → ℂ} (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) :
    ContDiffOn ℝ ∞ (radialSymbolQuotient N P) ({0}ᶜ) := by
  let S : Set (E × ℝ) := ({0}ᶜ : Set E) ×ˢ Set.uIcc (0 : ℝ) 1
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hr : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ radialProj p.1) S :=
    contDiffOn_radialProj.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hnorm_cd : ContDiffOn ℝ ∞ (fun ξ : E ↦ ‖ξ‖) ({0}ᶜ) :=
    fun _ hξ ↦ (contDiffAt_norm ℝ hξ).contDiffWithinAt
  have hnorm_fst : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ ‖p.1‖) S :=
    hnorm_cd.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hγ : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ ((1 - p.2) + p.2 * ‖p.1‖) • radialProj p.1) S :=
    ((contDiff_const.sub contDiff_snd).contDiffOn.add
      (contDiff_snd.contDiffOn.mul hnorm_fst)).smul hr
  have hmaps : Set.MapsTo (fun p : E × ℝ ↦ ((1 - p.2) + p.2 * ‖p.1‖) • radialProj p.1)
      S ({0}ᶜ) := by
    rintro ⟨ξ, t⟩ ⟨hξ, ht⟩; rw [huIcc] at ht
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hcoef_pos : 0 < (1 - t) + t * ‖ξ‖ := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · linarith
      · linarith [sub_pos.mpr ht1, mul_nonneg ht.1 hξ_pos.le]
    exact smul_ne_zero hcoef_pos.ne' fun h0 ↦ by
      have := radialProj_mem_sphere hξ; rw [h0] at this; simp at this
  have hker : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun (ξ : E) (t : ℝ) ↦
      ((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] P) (((1 - t) + t * ‖ξ‖) • radialProj ξ)) S :=
    ((((contDiff_const.sub contDiff_snd).pow N).contDiffOn).smul
      ((contDiffOn_iterate_radialDeriv hP (N + 1)).comp hγ hmaps)).of_le (by simp)
  exact contDiffOn_const.mul (hker.parametric_intervalIntegral isOpen_compl_singleton)

/-- On `Metric.sphere (0 : E) 1`, `radialSymbolQuotient N P u` evaluates to
`(radialDeriv^[N + 1] P) u / (N + 1)!`. -/
theorem radialSymbolQuotient_of_mem_sphere (N : ℕ) (P : E → ℂ) {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) :
    radialSymbolQuotient N P u = (radialDeriv^[N + 1] P) u / ((N + 1).factorial : ℂ) := by
  rw [radialSymbolQuotient_def, mem_sphere_zero_iff_norm.mp hu, radialProj_of_mem_sphere hu]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] P) (((1 - t) + t * 1) • u)) =
      (((1 - t) ^ N : ℝ) : ℂ) * (radialDeriv^[N + 1] P) u := fun t _ ↦ by
    rw [mul_one, sub_add_cancel, one_smul, Complex.real_smul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, integral_one_sub_pow N, Nat.factorial_succ]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]

private theorem sub_sum_iterate_radialDeriv_eq_mul_radialSymbolQuotient {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) (N : ℕ) {ξ : E} (hξ : ξ ≠ 0) :
    P ξ - ∑ j ∈ Finset.range (N + 1),
        (((‖ξ‖ - 1 : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) *
          (radialDeriv^[j] P) (radialProj ξ) =
      (((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1)) * radialSymbolQuotient N P ξ := by
  let r : ℝ := ‖ξ‖
  let u : E := radialProj ξ
  have hr : 0 < r := norm_pos_iff.mpr hξ
  have hu : u ∈ Metric.sphere (0 : E) 1 := radialProj_mem_sphere hξ
  have hu_ne : u ≠ 0 := fun hu0 ↦ by rw [hu0] at hu; simp at hu
  have hru : r • u = ξ := by
    dsimp [r, u]
    have hdef : radialProj ξ = ‖ξ‖⁻¹ • ξ := rfl
    rw [hdef, smul_inv_smul₀ hr.ne']
  let m₀ : ℝ := min 1 r / 2
  have hm₀ : 0 < m₀ := half_pos (lt_min one_pos hr)
  let U : Set ℝ := {t : ℝ | m₀ < 1 + (r - 1) * t}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hsub : Set.uIcc (0 : ℝ) 1 ⊆ U := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    change m₀ < 1 + (r - 1) * t
    have hmin1 : min 1 r ≤ 1 := min_le_left 1 r
    have hminr : min 1 r ≤ r := min_le_right 1 r
    have hle : min 1 r ≤ (1 - t) * 1 + t * r := by
      calc min 1 r = (1 - t) * min 1 r + t * min 1 r := by ring
        _ ≤ (1 - t) * 1 + t * r := add_le_add
            (mul_le_mul_of_nonneg_left hmin1 (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hminr ht.1)
    have hm_lt : m₀ < min 1 r := half_lt_self (lt_min one_pos hr)
    linarith
  let h : ℝ → ℂ := fun t ↦ P ((1 + (r - 1) * t) • u)
  have hh_cd : ContDiffOn ℝ ∞ h U :=
    hP.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const).contDiffOn
      fun t ht ↦ smul_ne_zero (hm₀.trans ht).ne' hu_ne
  have hh_deriv : ∀ m : ℕ, ∀ t ∈ U,
      iteratedDeriv m h t =
        ((r - 1 : ℝ) : ℂ) ^ m * (radialDeriv^[m] P) ((1 + (r - 1) * t) • u) := by
    intro m; induction m with
    | zero => intro t _; simp [h]
    | succ m ih =>
      intro t ht
      have hev : iteratedDeriv m h =ᶠ[𝓝 t]
          fun s : ℝ ↦ ((r - 1 : ℝ) : ℂ) ^ m * (radialDeriv^[m] P) ((1 + (r - 1) * s) • u) :=
        Filter.eventually_of_mem (hU_open.mem_nhds ht) (ih ·)
      rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field]
      have hs_pos : 0 < 1 + (r - 1) * t := hm₀.trans ht
      have hfm_diff : DifferentiableAt ℝ (radialDeriv^[m] P) ((1 + (r - 1) * t) • u) :=
        ((contDiffOn_iterate_radialDeriv hP m).contDiffAt
          (isClosed_singleton.isOpen_compl.mem_nhds
            (smul_ne_zero hs_pos.ne' hu_ne))).differentiableAt (by simp)
      have hray_d : HasDerivAt (fun v : ℝ ↦ (radialDeriv^[m] P) (v • u))
          ((radialDeriv^[m + 1] P) ((1 + (r - 1) * t) • u)) (1 + (r - 1) * t) := by
        have hd1 : HasDerivAt (fun v : ℝ ↦ (radialDeriv^[m] P) (v • u))
            (fderiv ℝ (radialDeriv^[m] P) ((1 + (r - 1) * t) • u) u) (1 + (r - 1) * t) := by
          simpa [Function.comp_def] using
            hfm_diff.hasFDerivAt.comp_hasDerivAt (1 + (r - 1) * t)
              ((hasDerivAt_id (1 + (r - 1) * t)).smul_const u)
        have hproj : radialProj ((1 + (r - 1) * t) • u) = u := by
          have hdef : radialProj ((1 + (r - 1) * t) • u) =
              ‖(1 + (r - 1) * t) • u‖⁻¹ • ((1 + (r - 1) * t) • u) := rfl
          rw [hdef, norm_smul, Real.norm_of_nonneg hs_pos.le, mem_sphere_zero_iff_norm.mp hu,
            mul_one, inv_smul_smul₀ hs_pos.ne']
        exact hd1.congr_deriv (by rw [Function.iterate_succ_apply', radialDeriv_def, hproj])
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (r - 1) * s) (r - 1) t :=
        (((hasDerivAt_id t).const_mul (r - 1)).const_add 1).congr_deriv (by ring)
      have hcomp : HasDerivAt (fun s : ℝ ↦ (radialDeriv^[m] P) ((1 + (r - 1) * s) • u))
          (((radialDeriv^[m + 1] P) ((1 + (r - 1) * t) • u)) * ((r - 1 : ℝ) : ℂ)) t := by
        simpa [Function.comp_def, Complex.real_smul, mul_comm] using
          HasDerivAt.scomp t hray_d hlin
      rw [hcomp.deriv, pow_succ]; ring
  have htaylor := taylor_integral_remainder (f := h) (x := 1) (x₀ := 0) (n := N)
    ((hh_cd.mono hsub).of_le (mod_cast le_top : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
  have hu_diff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  rw [taylor_within_apply] at htaylor
  have hh1 : h 1 = P ξ := by dsimp [h]; rw [mul_one, add_sub_cancel, hru]
  have hsum : (∑ k ∈ Finset.range (N + 1),
      (((k.factorial : ℝ)⁻¹ * (1 - 0) ^ k) • iteratedDerivWithin k h (Set.uIcc 0 1) 0)) =
      ∑ j ∈ Finset.range (N + 1),
        (((r - 1 : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) * (radialDeriv^[j] P) u := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0_at : ContDiffAt ℝ j h 0 :=
      (hh_cd.contDiffAt (hU_open.mem_nhds (hsub Set.left_mem_uIcc))).of_le (mod_cast le_top)
    rw [sub_zero, one_pow, mul_one,
      iteratedDerivWithin_eq_iteratedDeriv hu_diff h0_at Set.left_mem_uIcc,
      hh_deriv j 0 (hsub Set.left_mem_uIcc), mul_zero, add_zero, one_smul, Complex.real_smul]
    push_cast; ring
  have hint : (∫ t in (0 : ℝ)..1,
      (((1 - t) ^ N / (N.factorial : ℝ)) •
        iteratedDerivWithin (N + 1) h (Set.uIcc 0 1) t)) =
      (((r - 1 : ℝ) : ℂ) ^ (N + 1)) * radialSymbolQuotient N P ξ := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (((1 - t) ^ N / (N.factorial : ℝ)) •
          iteratedDerivWithin (N + 1) h (Set.uIcc 0 1) t) =
        (((r - 1 : ℝ) : ℂ) ^ (N + 1) * (1 / N.factorial : ℂ)) *
          (((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] P) (((1 - t) + t * r) • u)) := by
      intro t ht
      have ht_at : ContDiffAt ℝ (N + 1) h t :=
        (hh_cd.contDiffAt (hU_open.mem_nhds (hsub ht))).of_le (mod_cast le_top)
      rw [iteratedDerivWithin_eq_iteratedDeriv hu_diff ht_at ht,
        hh_deriv (N + 1) t (hsub ht), show 1 + (r - 1) * t = (1 - t) + t * r by ring,
        Complex.real_smul, Complex.real_smul]
      push_cast; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      radialSymbolQuotient_def]
    dsimp [r, u]; ring
  rwa [hh1, hsum, hint] at htaylor

private theorem tendsto_div_pow_succ_of_iterate_radialDeriv_eq_zero {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) {M : ℕ} {u : E} (hu : u ∈ Metric.sphere (0 : E) 1)
    (hj0 : ∀ j ≤ M, (radialDeriv^[j] P) u = 0) :
    Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ (M + 1))) (𝓝[≠] (1 : ℝ))
      (𝓝 ((radialDeriv^[M + 1] P) u / ((M + 1).factorial : ℂ))) := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
  have hcont : ContinuousAt (fun r : ℝ ↦ radialSymbolQuotient M P (r • u)) 1 := by
    have h1 : (1 : ℝ) • u ≠ 0 := by simpa using hu_ne
    exact ContinuousAt.comp (f := fun r : ℝ ↦ r • u)
      ((contDiffOn_radialSymbolQuotient M hP).continuousOn.continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds h1))
      (continuous_id.smul continuous_const).continuousAt
  have htQ : Tendsto (fun r : ℝ ↦ radialSymbolQuotient M P (r • u)) (𝓝[≠] (1 : ℝ))
      (𝓝 ((radialDeriv^[M + 1] P) u / ((M + 1).factorial : ℂ))) := by
    rw [← radialSymbolQuotient_of_mem_sphere M P hu]
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htQ.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos)] with
    r (hr1 : r ≠ 1) (hr0 : 0 < r)
  have hru_ne : r • u ≠ 0 := smul_ne_zero hr0.ne' hu_ne
  have hru_norm : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
  have hproj : radialProj (r • u) = u := by
    have hdef : radialProj (r • u) = ‖r • u‖⁻¹ • (r • u) := rfl
    rw [hdef, hru_norm, inv_smul_smul₀ hr0.ne']
  have htay := sub_sum_iterate_radialDeriv_eq_mul_radialSymbolQuotient hP M hru_ne
  rw [hru_norm, hproj] at htay
  have hs0 : (∑ j ∈ Finset.range (M + 1),
      (((r - 1 : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) * (radialDeriv^[j] P) u) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hj0 j (Finset.mem_range_succ_iff.mp hj), mul_zero]
  rw [hs0, sub_zero] at htay
  have hne : (((r - 1 : ℝ) : ℂ) ^ (M + 1)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr1))
  rw [htay, mul_div_cancel_left₀ _ hne]

/-- **Radial-derivative characterization of `VanishesToOrderOnSphere` (Step 2)**: for any symbol
`P : E → ℂ` smooth away from `0`, `VanishesToOrderOnSphere P N` holds if and only if
`(radialDeriv^[j] P) u = 0` for all `j ≤ N` and `u ∈ Metric.sphere (0 : E) 1`. -/
theorem vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) (N : ℕ) :
    VanishesToOrderOnSphere P N ↔
      ∀ j ≤ N, ∀ u ∈ Metric.sphere (0 : E) 1, (radialDeriv^[j] P) u = 0 := by
  induction N with
  | zero =>
    simpa [Nat.le_zero] using vanishesToOrderOnSphere_zero_iff hP.continuousOn
  | succ m ih =>
    constructor
    · intro hvan j hj u hu
      have hm_van : ∀ i ≤ m, ∀ v ∈ Metric.sphere (0 : E) 1, (radialDeriv^[i] P) v = 0 :=
        ih.mp (hvan.anti (Nat.le_succ m))
      rcases eq_or_lt_of_le hj with rfl | hlt
      · have ht_lim := tendsto_div_pow_succ_of_iterate_radialDeriv_eq_zero hP hu
          fun i hi ↦ hm_van i hi u hu
        have hdiv0 := tendsto_nhds_unique ht_lim (hvan u hu)
        exact (div_eq_zero_iff.mp hdiv0).resolve_right
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))
      · exact hm_van j (Nat.lt_succ_iff.mp hlt) u hu
    · intro hj0 u hu
      have ht_lim := tendsto_div_pow_succ_of_iterate_radialDeriv_eq_zero hP hu
        fun i hi ↦ hj0 i (hi.trans (Nat.le_succ m)) u hu
      simpa [hj0 (m + 1) le_rfl u hu] using ht_lim

/-- **Smooth radial factorization (Step 4)**: if `P : E → ℂ` is smooth away from `0` and satisfies
`VanishesToOrderOnSphere P N`, then
`P ξ = ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialSymbolQuotient N P ξ` for all `ξ ≠ 0`. -/
theorem eq_norm_sub_one_pow_mul_radialSymbolQuotient {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) {N : ℕ} (hvan : VanishesToOrderOnSphere P N)
    {ξ : E} (hξ : ξ ≠ 0) :
    P ξ = (((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1)) * radialSymbolQuotient N P ξ := by
  have hj0 := (vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero hP N).mp hvan
  have htay := sub_sum_iterate_radialDeriv_eq_mul_radialSymbolQuotient hP N hξ
  have hs0 : (∑ j ∈ Finset.range (N + 1),
      (((‖ξ‖ - 1 : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) *
        (radialDeriv^[j] P) (radialProj ξ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hj0 j (Finset.mem_range_succ_iff.mp hj) _ (radialProj_mem_sphere hξ), mul_zero]
  rwa [hs0, sub_zero] at htay

/-- Under `ContDiffOn ℝ ∞ P ({0}ᶜ)` and `VanishesToOrderOnSphere P N`, the `(N + 1)`-st radial
difference quotient `P (r • u) / (r - 1)^(N + 1)` converges as `r → 1` (`r ≠ 1`) to
`(radialDeriv^[N + 1] P) u / (N + 1)!`. -/
theorem tendsto_div_pow_succ_of_vanishesToOrderOnSphere {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) {N : ℕ} (hvan : VanishesToOrderOnSphere P N)
    {u : E} (hu : u ∈ Metric.sphere (0 : E) 1) :
    Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ (N + 1))) (𝓝[≠] (1 : ℝ))
      (𝓝 ((radialDeriv^[N + 1] P) u / ((N + 1).factorial : ℂ))) :=
  tendsto_div_pow_succ_of_iterate_radialDeriv_eq_zero hP hu fun j hj ↦
    (vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero hP N).mp hvan j hj u hu

/-- **Radial-derivative characterization of `HasUniformFlatnessOrder`**: for `P` smooth away from
`0`, `HasUniformFlatnessOrder P N` holds if and only if `(radialDeriv^[j] P) u = 0` for all `j ≤ N`
and `u ∈ Metric.sphere 0 1`, while `(radialDeriv^[N + 1] P) u ≠ 0` for **every**
`u ∈ Metric.sphere 0 1`. -/
theorem hasUniformFlatnessOrder_iff_iterate_radialDeriv {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) (N : ℕ) :
    HasUniformFlatnessOrder P N ↔
      (∀ j ≤ N, ∀ u ∈ Metric.sphere (0 : E) 1, (radialDeriv^[j] P) u = 0) ∧
        (∀ u ∈ Metric.sphere (0 : E) 1, (radialDeriv^[N + 1] P) u ≠ 0) := by
  rw [hasUniformFlatnessOrder_iff_vanishes_and_forall_not_tendsto]
  refine ⟨fun ⟨hvan, hnot⟩ ↦
      ⟨(vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero hP N).mp hvan, fun u hu h0 ↦ ?_⟩,
    fun ⟨hj0, hne⟩ ↦ ?_⟩
  · have hlim := tendsto_div_pow_succ_of_vanishesToOrderOnSphere hP hvan hu
    rw [h0, zero_div] at hlim
    exact hnot u hu hlim
  · have hvan := (vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero hP N).mpr hj0
    refine ⟨hvan, fun u hu ht0 ↦ hne u hu ?_⟩
    have hdiv0 := tendsto_nhds_unique
      (tendsto_div_pow_succ_of_vanishesToOrderOnSphere hP hvan hu) ht0
    exact (div_eq_zero_iff.mp hdiv0).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1)))

/-- **Radial-derivative characterization of `HasLiteralMaxFlatnessOrder`**: for `P` smooth away from
`0`, `HasLiteralMaxFlatnessOrder P N` holds if and only if `(radialDeriv^[j] P) u = 0` for all
`j ≤ N` and `u ∈ Metric.sphere 0 1`, while `(radialDeriv^[N + 1] P) u ≠ 0` for **some**
`u ∈ Metric.sphere 0 1`. -/
theorem hasLiteralMaxFlatnessOrder_iff_iterate_radialDeriv {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) (N : ℕ) :
    HasLiteralMaxFlatnessOrder P N ↔
      (∀ j ≤ N, ∀ u ∈ Metric.sphere (0 : E) 1, (radialDeriv^[j] P) u = 0) ∧
        (∃ u ∈ Metric.sphere (0 : E) 1, (radialDeriv^[N + 1] P) u ≠ 0) := by
  rw [hasLiteralMaxFlatnessOrder_iff_vanishes_and_not_succ,
    vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero hP N,
    vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero hP (N + 1)]
  refine ⟨fun ⟨hj0, hnot⟩ ↦ ⟨hj0, ?_⟩, fun ⟨hj0, ⟨u, hu, hne⟩⟩ ↦ ⟨hj0, fun hall ↦
    hne (hall (N + 1) le_rfl u hu)⟩⟩
  by_contra! hall
  refine hnot fun j hj u hu ↦ ?_
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hall u hu
  · exact hj0 j (Nat.lt_succ_iff.mp hlt) u hu

end RadialTaylorAndDerivatives

/-! ### Radial power flatness criterion and poly-Helmholtz non-vacuity witnesses -/

section RadialPowersAndWitnesses

/-- **Radial simple-root power criterion**: if `φ : ℝ → ℂ` satisfies `φ 1 = 0` and
`HasDerivAt φ c 1` with `c ≠ 0`, then any radial symbol `P : E → ℂ` agreeing with
`r ↦ (φ r)^(N + 1)` along positive rays `r • u` (`u ∈ Metric.sphere 0 1`) satisfies
`HasUniformFlatnessOrder P N`. -/
theorem hasUniformFlatnessOrder_radial_pow_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → ℂ} {φ : ℝ → ℂ} {c : ℂ} (hφ1 : φ 1 = 0) (hderiv : HasDerivAt φ c 1) (hc : c ≠ 0)
    (N : ℕ)
    (hrad : ∀ r : ℝ, 0 < r → ∀ u ∈ Metric.sphere (0 : E) 1, P (r • u) = φ r ^ (N + 1)) :
    HasUniformFlatnessOrder P N := by
  have hslope : Tendsto (fun r : ℝ ↦ φ r / ((r - 1 : ℝ) : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝 c) := by
    have hs := hderiv.tendsto_slope
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp [slope_def_module, hφ1, Complex.real_smul, div_eq_inv_mul]
  have hcont0 : Tendsto φ (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
    rw [← hφ1]; exact hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasUniformFlatnessOrder_iff_vanishes_and_forall_not_tendsto]
  refine ⟨fun u hu ↦ ?_, fun u hu ht0 ↦ ?_⟩
  · have hmul : Tendsto (fun r : ℝ ↦ (φ r / ((r - 1 : ℝ) : ℂ)) ^ N * φ r)
        (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using (hslope.pow N).mul hcont0
    refine hmul.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos)] with r (hr0 : 0 < r)
    rw [hrad r hr0 u hu, div_pow, pow_succ, div_mul_eq_mul_div]
  · have hpow_c : Tendsto (fun r : ℝ ↦ (φ r / ((r - 1 : ℝ) : ℂ)) ^ (N + 1))
        (𝓝[≠] (1 : ℝ)) (𝓝 (c ^ (N + 1))) := hslope.pow (N + 1)
    have hpow_P : Tendsto (fun r : ℝ ↦ P (r • u) / (((r - 1 : ℝ) : ℂ) ^ (N + 1)))
        (𝓝[≠] (1 : ℝ)) (𝓝 (c ^ (N + 1))) := by
      refine hpow_c.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos)] with r (hr0 : 0 < r)
      rw [hrad r hr0 u hu, div_pow]
    exact pow_ne_zero (N + 1) hc (tendsto_nhds_unique hpow_P ht0)

/-- The poly-Helmholtz symbol `ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)` is an admissible symbol on
every real inner product space `E`. -/
theorem isAdmissibleSymbol_normSq_sub_one_pow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : ℕ) :
    SchwartzMap.IsAdmissibleSymbol (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)) :=
  ((Complex.hasTemperateGrowth_ofReal.comp
    ((Function.hasTemperateGrowth_norm_sq E).sub
      (Function.HasTemperateGrowth.const 1))).pow (N + 1)).isAdmissibleSymbol

/-- The poly-Helmholtz symbol `ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)` has zero set equal to
`Metric.sphere (0 : E) 1`. -/
theorem hasSphereZeroSet_normSq_sub_one_pow {E : Type*} [NormedAddCommGroup E] (N : ℕ) :
    HasSphereZeroSet (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)) := by
  rw [hasSphereZeroSet_iff]
  ext ξ
  simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, pow_eq_zero_iff (Nat.succ_ne_zero N),
    Complex.ofReal_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg ξ], fun h ↦ by rw [h, one_pow]⟩

/-- The poly-Helmholtz symbol `ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)` satisfies
`HasUniformFlatnessOrder _ N` on every real normed space `E`. -/
theorem hasUniformFlatnessOrder_normSq_sub_one_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :
    HasUniformFlatnessOrder (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)) N := by
  have hd : HasDerivAt (fun r : ℝ ↦ ((r ^ 2 - 1 : ℝ) : ℂ)) (2 : ℂ) 1 := by
    have hr : HasDerivAt (fun r : ℝ ↦ r ^ 2 - 1) (2 : ℝ) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).congr_deriv (by norm_num)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 hr).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  refine hasUniformFlatnessOrder_radial_pow_of_hasDerivAt (by norm_num) hd (by norm_num) N ?_
  intro r hr u hu
  rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hu, mul_one]

/-- **Intended-domain joint non-vacuity witness**: on any nontrivial real normed space `E`,
`ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)` satisfies `HasLiteralMaxFlatnessOrder _ N`. -/
theorem hasLiteralMaxFlatnessOrder_normSq_sub_one_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (N : ℕ) :
    HasLiteralMaxFlatnessOrder (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)) N :=
  (hasUniformFlatnessOrder_normSq_sub_one_pow N).hasLiteralMaxFlatnessOrder

end RadialPowersAndWitnesses

end Papers.arxiv_2607_00863

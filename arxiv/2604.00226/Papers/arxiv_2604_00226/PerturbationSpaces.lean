module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Papers.arxiv_2604_00226.Preliminaries
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Perturbation Spaces and Compactly Embedded Enriched Direct Sums

This module formalizes the probability density and corruption map spaces (`probDensitySet`,
`probDensitySubSet`, `probDensityLpSubSet`, `corruptionMapSubSet`), finite-measure subspace
approximations (`ApproxSubspacesAssump`, `finiteMeasureApprox`), and compactly embedded enriched
direct-sum perturbation spaces (`enrichedRestrictCLM`, `enrichedEmbedCLM`,
`enrichedSpace_reflexive`, `enrichedRange`) from Section 4.1 of Antil, Bustos, Carney, and Venegas
(`arXiv:2604.00226v2`).

## Main declarations

* `Papers.«arxiv-2604.00226».probDensitySet`, `Papers.«arxiv-2604.00226».probDensitySubSet`,
  `Papers.«arxiv-2604.00226».probDensityLpSubSet`,
  `Papers.«arxiv-2604.00226».corruptionMapSubSet`,
  `Papers.«arxiv-2604.00226».probDensitySubSet_subset_probDensitySet`,
  `Papers.«arxiv-2604.00226».probDensitySubSet_subset_probDensityLpSubSet`,
  `Papers.«arxiv-2604.00226».convex_probDensitySet`,
  `Papers.«arxiv-2604.00226».convex_probDensitySubSet`,
  `Papers.«arxiv-2604.00226».convex_probDensityLpSubSet`,
  `Papers.«arxiv-2604.00226».isClosed_probDensityLpSubSet`,
  `Papers.«arxiv-2604.00226».isWeakSeqClosed_probDensityLpSubSet`,
  `Papers.«arxiv-2604.00226».isWeakSeqClosed_preimage_add_left_probDensityLpSubSet`,
  `Papers.«arxiv-2604.00226».not_isClosed_probDensitySet_Icc`.
* `Papers.«arxiv-2604.00226».ApproxSubspacesAssump`,
  `Papers.«arxiv-2604.00226».finiteMeasureApprox`,
  `Papers.«arxiv-2604.00226».measurableSet_finiteMeasureApprox`,
  `Papers.«arxiv-2604.00226».measure_finiteMeasureApprox_lt_top`,
  `Papers.«arxiv-2604.00226».ae_tendsto_indicator_finiteMeasureApprox`.
* `Papers.«arxiv-2604.00226».tendsto_of_isCompactOperator_of_tendsto_toWeakSpace`,
  `Papers.«arxiv-2604.00226».isCompactOperator_subtypeL_of_finiteDimensional`,
  `Papers.«arxiv-2604.00226».enrichedRestrictCLM`,
  `Papers.«arxiv-2604.00226».isCompactOperator_enrichedRestrictCLM`,
  `Papers.«arxiv-2604.00226».enrichedEmbedCLM`,
  `Papers.«arxiv-2604.00226».enrichedEmbedCLM_restrict_ae`,
  `Papers.«arxiv-2604.00226».enrichedEmbedCLM_restrict_compl_ae`,
  `Papers.«arxiv-2604.00226».injective_enrichedEmbedCLM`,
  `Papers.«arxiv-2604.00226».enrichedSpace_reflexive`,
  `Papers.«arxiv-2604.00226».enrichedSpace_reflexive_of_uniformConvex`,
  `Papers.«arxiv-2604.00226».enrichedRange`,
  `Papers.«arxiv-2604.00226».mem_enrichedRange_of_mem_span`,
  `Papers.«arxiv-2604.00226».tendsto_restrict_of_tendsto_toWeakSpace`,
  `Papers.«arxiv-2604.00226».exists_subseq_ae_tendsto_restrict_of_tendsto_toWeakSpace`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.1): `Papers.«arxiv-2604.00226».probDensitySet`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Assumption 4.1, eq. (4.3):
  `Papers.«arxiv-2604.00226».ApproxSubspacesAssump`,
  `Papers.«arxiv-2604.00226».finiteMeasureApprox`,
  `Papers.«arxiv-2604.00226».ae_tendsto_indicator_finiteMeasureApprox`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.4), eq. (4.5):
  `Papers.«arxiv-2604.00226».probDensitySubSet`, `Papers.«arxiv-2604.00226».probDensityLpSubSet`,
  `Papers.«arxiv-2604.00226».corruptionMapSubSet`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Assumption 4.2, eq. (4.8), eq. (4.9): `Papers.«arxiv-2604.00226».enrichedRestrictCLM`,
  `Papers.«arxiv-2604.00226».isCompactOperator_enrichedRestrictCLM`,
  `Papers.«arxiv-2604.00226».enrichedEmbedCLM`,
  `Papers.«arxiv-2604.00226».enrichedSpace_reflexive`,
  `Papers.«arxiv-2604.00226».enrichedRange`.

## Source notes

* In `arXiv:2604.00226v2`, eq. (4.1) defines `P` with an
  essential boundedness requirement (`MemLp ⊤`) and global unit integral over `Ξ`, while
  eqs. (4.10)–(4.11) pose Rockafellian existence over `T_ε ∩ (P - ρ_ε)`. Because `P` is not
  norm-closed in `L^q` (`not_isClosed_probDensitySet_Icc`) and loses `γ`-coercivity when
  `μ(S_set^c) > 0` (`CorruptedExistence.not_exists_minimizer_paper_P_domain`), existence theorems in
  `CorruptedExistence`, `DistributionCorruption`, and `FiniteDimensionalCase` use the closed convex
  `L^q` relaxation `probDensityLpSubSet` / `probDensityLpSet`.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Probability density and corruption map spaces -/

section ProbabilityDensitySpaces

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The set `P` of essentially bounded nonnegative probability densities in `L^q(Ξ, μ)` with unit
integral over `Ξ`. -/
def probDensitySet (μ : Measure Ξ) (q : ℝ≥0∞) : Set (Lp ℝ q μ) :=
  {ϱ : Lp ℝ q μ | (0 ≤ᵐ[μ] ϱ) ∧ MemLp ϱ ⊤ μ ∧ Integrable ϱ μ ∧ ∫ ξ, ϱ ξ ∂μ = 1}

/-- Definitional characterization of `probDensitySet`. -/
theorem probDensitySet_def (μ : Measure Ξ) (q : ℝ≥0∞) :
    probDensitySet μ q =
      {ϱ : Lp ℝ q μ | (0 ≤ᵐ[μ] ϱ) ∧ MemLp ϱ ⊤ μ ∧ Integrable ϱ μ ∧ ∫ ξ, ϱ ξ ∂μ = 1} := by
  rfl

@[simp, grind =]
theorem mem_probDensitySet_iff {μ : Measure Ξ} {q : ℝ≥0∞} {ϱ : Lp ℝ q μ} :
    ϱ ∈ probDensitySet μ q ↔
      (0 ≤ᵐ[μ] ϱ) ∧ MemLp ϱ ⊤ μ ∧ Integrable ϱ μ ∧ ∫ ξ, ϱ ξ ∂μ = 1 := by
  rfl

/-- The set `P_ε` of essentially bounded nonnegative probability densities in `L^q(Ξ, μ)`
vanishing almost everywhere outside `S` and integrating to `1` over `S`. -/
def probDensitySubSet (μ : Measure Ξ) (q : ℝ≥0∞) (S : Set Ξ) : Set (Lp ℝ q μ) :=
  {ϱ : Lp ℝ q μ | (0 ≤ᵐ[μ] ϱ) ∧ MemLp ϱ ⊤ μ ∧ (ϱ =ᵐ[μ.restrict Sᶜ] 0) ∧
    IntegrableOn ϱ S μ ∧ ∫ ξ in S, ϱ ξ ∂μ = 1}

/-- Definitional characterization of `probDensitySubSet`. -/
theorem probDensitySubSet_def (μ : Measure Ξ) (q : ℝ≥0∞) (S : Set Ξ) :
    probDensitySubSet μ q S =
      {ϱ : Lp ℝ q μ | (0 ≤ᵐ[μ] ϱ) ∧ MemLp ϱ ⊤ μ ∧ (ϱ =ᵐ[μ.restrict Sᶜ] 0) ∧
        IntegrableOn ϱ S μ ∧ ∫ ξ in S, ϱ ξ ∂μ = 1} := by
  rfl

@[simp, grind =]
theorem mem_probDensitySubSet_iff {μ : Measure Ξ} {q : ℝ≥0∞} {S : Set Ξ} {ϱ : Lp ℝ q μ} :
    ϱ ∈ probDensitySubSet μ q S ↔
      (0 ≤ᵐ[μ] ϱ) ∧ MemLp ϱ ⊤ μ ∧ (ϱ =ᵐ[μ.restrict Sᶜ] 0) ∧
        IntegrableOn ϱ S μ ∧ ∫ ξ in S, ϱ ξ ∂μ = 1 := by
  rfl

/-- The closed convex `L^q` relaxation `P_{ε, q}` of `P_ε`: nonnegative densities in `L^q(Ξ, μ)`
vanishing almost everywhere outside `S` and integrating to `1` over `S`. -/
def probDensityLpSubSet (μ : Measure Ξ) (q : ℝ≥0∞) (S : Set Ξ) : Set (Lp ℝ q μ) :=
  {ϱ : Lp ℝ q μ | (0 ≤ᵐ[μ] ϱ) ∧ (ϱ =ᵐ[μ.restrict Sᶜ] 0) ∧ ∫ ξ in S, ϱ ξ ∂μ = 1}

/-- Definitional characterization of `probDensityLpSubSet`. -/
theorem probDensityLpSubSet_def (μ : Measure Ξ) (q : ℝ≥0∞) (S : Set Ξ) :
    probDensityLpSubSet μ q S =
      {ϱ : Lp ℝ q μ | (0 ≤ᵐ[μ] ϱ) ∧ (ϱ =ᵐ[μ.restrict Sᶜ] 0) ∧ ∫ ξ in S, ϱ ξ ∂μ = 1} := by
  rfl

@[simp, grind =]
theorem mem_probDensityLpSubSet_iff {μ : Measure Ξ} {q : ℝ≥0∞} {S : Set Ξ} {ϱ : Lp ℝ q μ} :
    ϱ ∈ probDensityLpSubSet μ q S ↔
      (0 ≤ᵐ[μ] ϱ) ∧ (ϱ =ᵐ[μ.restrict Sᶜ] 0) ∧ ∫ ξ in S, ϱ ξ ∂μ = 1 := by
  rfl

/-- The set `Q_ε` of corruption maps in `L^{q'}(Ξ; Ξ)` vanishing almost everywhere outside `S`. -/
def corruptionMapSubSet [NormedAddCommGroup Ξ] (μ : Measure Ξ) (q' : ℝ≥0∞) (S : Set Ξ) :
    Set (Lp Ξ q' μ) :=
  {ψ : Lp Ξ q' μ | ψ =ᵐ[μ.restrict Sᶜ] 0}

/-- Definitional characterization of `corruptionMapSubSet`. -/
theorem corruptionMapSubSet_def [NormedAddCommGroup Ξ] (μ : Measure Ξ) (q' : ℝ≥0∞) (S : Set Ξ) :
    corruptionMapSubSet μ q' S = {ψ : Lp Ξ q' μ | ψ =ᵐ[μ.restrict Sᶜ] 0} := by
  rfl

@[simp, grind =]
theorem mem_corruptionMapSubSet_iff [NormedAddCommGroup Ξ] {μ : Measure Ξ} {q' : ℝ≥0∞}
    {S : Set Ξ} {ψ : Lp Ξ q' μ} :
    ψ ∈ corruptionMapSubSet μ q' S ↔ ψ =ᵐ[μ.restrict Sᶜ] 0 := by
  rfl

/-- Every density supported on a measurable set `S` and integrating to `1` over `S` belongs to the
global probability density space `probDensitySet μ q`. -/
theorem probDensitySubSet_subset_probDensitySet {μ : Measure Ξ} {q : ℝ≥0∞} {S : Set Ξ}
    (hS : MeasurableSet S) : probDensitySubSet μ q S ⊆ probDensitySet μ q := by
  rintro ϱ ⟨hnn, hlinf, hzero, hintS, hint1⟩
  have hintSc : IntegrableOn ϱ Sᶜ μ := (integrable_zero Ξ ℝ (μ.restrict Sᶜ)).congr hzero.symm
  have hint : Integrable ϱ μ := by
    rw [← integrableOn_univ, ← union_compl_self S]
    exact hintS.union hintSc
  have hzero_int : ∫ ξ in Sᶜ, ϱ ξ ∂μ = 0 := by
    rw [integral_congr_ae hzero]
    exact integral_zero Ξ ℝ
  have htotal : ∫ ξ, ϱ ξ ∂μ = 1 := by
    rw [← setIntegral_univ, ← union_compl_self S,
      setIntegral_union disjoint_compl_right hS.compl hintS hintSc, hint1, hzero_int, add_zero]
  exact ⟨hnn, hlinf, hint, htotal⟩

/-- Every density in `probDensitySubSet μ q S` belongs to the `L^q` relaxation
`probDensityLpSubSet μ q S`. -/
theorem probDensitySubSet_subset_probDensityLpSubSet {μ : Measure Ξ} {q : ℝ≥0∞} {S : Set Ξ} :
    probDensitySubSet μ q S ⊆ probDensityLpSubSet μ q S :=
  fun _ ⟨hnn, _, hzero, _, hint1⟩ ↦ ⟨hnn, hzero, hint1⟩

private lemma coeFn_linear_comb {ν μ : Measure Ξ} {q : ℝ≥0∞} (hν : ν ≤ μ)
    (ϱ₁ ϱ₂ : Lp ℝ q μ) (a b : ℝ) :
    (a • ϱ₁ + b • ϱ₂ : Lp ℝ q μ) =ᵐ[ν] fun ξ ↦ a * ϱ₁ ξ + b * ϱ₂ ξ := by
  filter_upwards [ae_mono hν (Lp.coeFn_add (a • ϱ₁) (b • ϱ₂)),
    ae_mono hν (Lp.coeFn_smul a ϱ₁), ae_mono hν (Lp.coeFn_smul b ϱ₂)] with ξ hadd hsa hsb
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma ae_nonneg_convex_comb {μ : Measure Ξ} {q : ℝ≥0∞} {ϱ₁ ϱ₂ : Lp ℝ q μ} {a b : ℝ}
    (h₁ : 0 ≤ᵐ[μ] ϱ₁) (h₂ : 0 ≤ᵐ[μ] ϱ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ᵐ[μ] (a • ϱ₁ + b • ϱ₂ : Lp ℝ q μ) := by
  filter_upwards [coeFn_linear_comb le_rfl ϱ₁ ϱ₂ a b, h₁, h₂] with ξ hcomb h1 h2
  rw [hcomb]
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

private lemma ae_zero_restrict_convex_comb {μ : Measure Ξ} {q : ℝ≥0∞} {S : Set Ξ}
    {ϱ₁ ϱ₂ : Lp ℝ q μ} {a b : ℝ}
    (h₁ : ϱ₁ =ᵐ[μ.restrict Sᶜ] 0) (h₂ : ϱ₂ =ᵐ[μ.restrict Sᶜ] 0) :
    (a • ϱ₁ + b • ϱ₂ : Lp ℝ q μ) =ᵐ[μ.restrict Sᶜ] 0 := by
  filter_upwards [coeFn_linear_comb Measure.restrict_le_self ϱ₁ ϱ₂ a b, h₁, h₂] with ξ hcomb h1 h2
  rw [hcomb, h1, h2, Pi.zero_apply, mul_zero, mul_zero, add_zero]

private lemma integral_convex_comb {ν μ : Measure Ξ} {q : ℝ≥0∞} (hν : ν ≤ μ)
    {ϱ₁ ϱ₂ : Lp ℝ q μ} {a b : ℝ} (h₁ : Integrable ϱ₁ ν) (h₂ : Integrable ϱ₂ ν)
    (hi₁ : ∫ ξ, ϱ₁ ξ ∂ν = 1) (hi₂ : ∫ ξ, ϱ₂ ξ ∂ν = 1) (hab : a + b = 1) :
    ∫ ξ, (a • ϱ₁ + b • ϱ₂ : Lp ℝ q μ) ξ ∂ν = 1 := by
  rw [integral_congr_ae (coeFn_linear_comb hν ϱ₁ ϱ₂ a b),
    integral_add (h₁.const_mul a) (h₂.const_mul b),
    integral_const_mul, integral_const_mul, hi₁, hi₂]
  linarith

/-- The probability density space `probDensitySet μ q` is convex. -/
theorem convex_probDensitySet {μ : Measure Ξ} {q : ℝ≥0∞} :
    Convex ℝ (probDensitySet μ q) := by
  rintro ϱ₁ ⟨hnn₁, hlinf₁, hint₁, hi₁⟩ ϱ₂ ⟨hnn₂, hlinf₂, hint₂, hi₂⟩ a b ha hb hab
  exact ⟨ae_nonneg_convex_comb hnn₁ hnn₂ ha hb,
    ((hlinf₁.const_mul a).add (hlinf₂.const_mul b)).ae_eq
      (coeFn_linear_comb le_rfl ϱ₁ ϱ₂ a b).symm,
    ((hint₁.const_mul a).add (hint₂.const_mul b)).congr
      (coeFn_linear_comb le_rfl ϱ₁ ϱ₂ a b).symm,
    integral_convex_comb le_rfl hint₁ hint₂ hi₁ hi₂ hab⟩

/-- The localized probability density space `probDensitySubSet μ q S` is convex. -/
theorem convex_probDensitySubSet {μ : Measure Ξ} {q : ℝ≥0∞} {S : Set Ξ} :
    Convex ℝ (probDensitySubSet μ q S) := by
  rintro ϱ₁ ⟨hnn₁, hlinf₁, hzero₁, hint₁, hi₁⟩ ϱ₂ ⟨hnn₂, hlinf₂, hzero₂, hint₂, hi₂⟩
    a b ha hb hab
  exact ⟨ae_nonneg_convex_comb hnn₁ hnn₂ ha hb,
    ((hlinf₁.const_mul a).add (hlinf₂.const_mul b)).ae_eq
      (coeFn_linear_comb le_rfl ϱ₁ ϱ₂ a b).symm,
    ae_zero_restrict_convex_comb hzero₁ hzero₂,
    ((hint₁.const_mul a).add (hint₂.const_mul b)).congr
      (coeFn_linear_comb Measure.restrict_le_self ϱ₁ ϱ₂ a b).symm,
    integral_convex_comb Measure.restrict_le_self hint₁ hint₂ hi₁ hi₂ hab⟩

/-- The `L^q` probability density space `probDensityLpSubSet μ q S` is convex whenever `1 ≤ q` and
`μ S < ⊤`. -/
theorem convex_probDensityLpSubSet {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {S : Set Ξ}
    (hSfin : μ S < ⊤) : Convex ℝ (probDensityLpSubSet μ q S) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSfin.ne
  rintro ϱ₁ ⟨hnn₁, hzero₁, hi₁⟩ ϱ₂ ⟨hnn₂, hzero₂, hi₂⟩ a b ha hb hab
  have hint₁ : IntegrableOn ϱ₁ S μ :=
    ((Lp.memLp ϱ₁).restrict S).integrable (Fact.out : 1 ≤ q)
  have hint₂ : IntegrableOn ϱ₂ S μ :=
    ((Lp.memLp ϱ₂).restrict S).integrable (Fact.out : 1 ≤ q)
  exact ⟨ae_nonneg_convex_comb hnn₁ hnn₂ ha hb,
    ae_zero_restrict_convex_comb hzero₁ hzero₂,
    integral_convex_comb Measure.restrict_le_self hint₁ hint₂ hi₁ hi₂ hab⟩

/-- For `1 ≤ q` and a set `S` of finite measure `μ S < ⊤`, the `L^q` probability density set
`probDensityLpSubSet μ q S` is norm-closed in `Lp ℝ q μ`. -/
theorem isClosed_probDensityLpSubSet {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {S : Set Ξ}
    (hSfin : μ S < ⊤) : IsClosed (probDensityLpSubSet μ q S) := by
  have h1 : IsClosed {ϱ : Lp ℝ q μ | 0 ≤ᵐ[μ] ϱ} := by
    have heq : {ϱ : Lp ℝ q μ | 0 ≤ᵐ[μ] ϱ} = Ici (0 : Lp ℝ q μ) := by
      ext ϱ
      exact Lp.coeFn_nonneg ϱ
    rw [heq]
    exact isClosed_Ici
  have h2 : IsClosed {ϱ : Lp ℝ q μ | ϱ =ᵐ[μ.restrict Sᶜ] 0} := by
    have heq : {ϱ : Lp ℝ q μ | ϱ =ᵐ[μ.restrict Sᶜ] 0} =
        (LpToLpRestrictCLM Ξ ℝ ℝ μ q Sᶜ) ⁻¹' {0} := by
      ext ϱ
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      refine ⟨fun h ↦ Lp.ext <| (LpToLpRestrictCLM_coeFn ℝ Sᶜ ϱ).trans
        (h.trans (Lp.coeFn_zero ..).symm), fun h ↦ ?_⟩
      have h' : LpToLpRestrictCLM Ξ ℝ ℝ μ q Sᶜ ϱ =ᵐ[μ.restrict Sᶜ] 0 := by
        rw [h]
        exact Lp.coeFn_zero ℝ q (μ.restrict Sᶜ)
      exact (LpToLpRestrictCLM_coeFn ℝ Sᶜ ϱ).symm.trans h'
    rw [heq]
    exact isClosed_singleton.preimage (LpToLpRestrictCLM Ξ ℝ ℝ μ q Sᶜ).continuous
  have h3 : IsClosed {ϱ : Lp ℝ q μ | ∫ ξ in S, ϱ ξ ∂μ = 1} := by
    have heq : {ϱ : Lp ℝ q μ | ∫ ξ in S, ϱ ξ ∂μ = 1} =
        (Set.setIntegralLp (𝕜 := ℝ) (p := q) S hSfin) ⁻¹' {1} := by
      ext ϱ
      simp
    rw [heq]
    exact isClosed_singleton.preimage (Set.setIntegralLp (𝕜 := ℝ) (p := q) S hSfin).continuous
  have hsplit : probDensityLpSubSet μ q S =
      {ϱ : Lp ℝ q μ | 0 ≤ᵐ[μ] ϱ} ∩
        ({ϱ : Lp ℝ q μ | ϱ =ᵐ[μ.restrict Sᶜ] 0} ∩
          {ϱ : Lp ℝ q μ | ∫ ξ in S, ϱ ξ ∂μ = 1}) := by
    ext ϱ
    simp
  rw [hsplit]
  exact h1.inter (h2.inter h3)

/-- For `1 ≤ q` and a set `S` of finite measure `μ S < ⊤`, the `L^q` probability density set
`probDensityLpSubSet μ q S` is sequentially weakly closed in `Lp ℝ q μ`. -/
theorem isWeakSeqClosed_probDensityLpSubSet {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {S : Set Ξ}
    (hSfin : μ S < ⊤) : TauCeti.IsWeakSeqClosed (probDensityLpSubSet μ q S) :=
  (isClosed_probDensityLpSubSet hSfin).isWeakSeqClosed_of_convex
    (convex_probDensityLpSubSet hSfin)

/-- For any reference density `ρ₀ : Lp ℝ q μ`, the translated admissible perturbation set
`{t | ρ₀ + t ∈ probDensityLpSubSet μ q S}` is sequentially weakly closed in `Lp ℝ q μ`. -/
theorem isWeakSeqClosed_preimage_add_left_probDensityLpSubSet {μ : Measure Ξ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {S : Set Ξ} (hSfin : μ S < ⊤) (ρ₀ : Lp ℝ q μ) :
    TauCeti.IsWeakSeqClosed {t : Lp ℝ q μ | ρ₀ + t ∈ probDensityLpSubSet μ q S} := by
  rw [TauCeti.isWeakSeqClosed_iff]
  intro u x hu hlim
  have hshift : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ q μ) (ρ₀ + u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ q μ) (ρ₀ + x))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
    intro f
    simpa only [map_add] using tendsto_const_nhds.add (hlim f)
  exact TauCeti.isWeakSeqClosed_iff.mp (isWeakSeqClosed_probDensityLpSubSet hSfin) hu hshift

end ProbabilityDensitySpaces

/-! ### Finite-measure subspace approximation of `Ξ` -/

section SubspaceApproximation

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Approximation property of the sample space `Ξ`: a sequence of measurable sets `Ξtilde n` whose
characteristic functions converge to `1` almost everywhere with respect to `μ`. -/
structure ApproxSubspacesAssump (μ : Measure Ξ) (Ξtilde : ℕ → Set Ξ) : Prop where
  /-- Each approximating set is measurable. -/
  measurableSet : ∀ n, MeasurableSet (Ξtilde n)
  /-- Indicator functions converge to `1` almost everywhere with respect to `μ`. -/
  ae_tendsto_indicator :
    ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξtilde n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1)

/-- Finite-measure approximation `Ξ_n := Ξtilde n ∩ spanningSets μ n` obtained by intersecting
`Ξtilde n` with the canonical `σ`-finite exhaustion of `μ`. -/
noncomputable def finiteMeasureApprox (μ : Measure Ξ) [SigmaFinite μ] (Ξtilde : ℕ → Set Ξ)
    (n : ℕ) : Set Ξ :=
  Ξtilde n ∩ spanningSets μ n

/-- Definitional formula for `finiteMeasureApprox`. -/
theorem finiteMeasureApprox_def (μ : Measure Ξ) [SigmaFinite μ] (Ξtilde : ℕ → Set Ξ) (n : ℕ) :
    finiteMeasureApprox μ Ξtilde n = Ξtilde n ∩ spanningSets μ n := by rfl

/-- Each finite-measure approximation set `finiteMeasureApprox μ Ξtilde n` is measurable. -/
theorem measurableSet_finiteMeasureApprox {μ : Measure Ξ} [SigmaFinite μ] {Ξtilde : ℕ → Set Ξ}
    (hΞ : ApproxSubspacesAssump μ Ξtilde) (n : ℕ) :
    MeasurableSet (finiteMeasureApprox μ Ξtilde n) :=
  (hΞ.measurableSet n).inter (measurableSet_spanningSets μ n)

/-- Each finite-measure approximation set `finiteMeasureApprox μ Ξtilde n` has finite `μ`-measure.
-/
theorem measure_finiteMeasureApprox_lt_top (μ : Measure Ξ) [SigmaFinite μ] (Ξtilde : ℕ → Set Ξ)
    (n : ℕ) : μ (finiteMeasureApprox μ Ξtilde n) < ⊤ :=
  lt_of_le_of_lt (measure_mono inter_subset_right) (measure_spanningSets_lt_top μ n)

/-- Under `ApproxSubspacesAssump μ Ξtilde`, the indicator functions of the finite-measure
approximations `finiteMeasureApprox μ Ξtilde n` converge to `1` almost everywhere with respect to
`μ`. -/
theorem ae_tendsto_indicator_finiteMeasureApprox {μ : Measure Ξ} [SigmaFinite μ]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde) :
    ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (finiteMeasureApprox μ Ξtilde n).indicator (fun _ ↦ (1 : ℝ)) ξ)
      atTop (𝓝 1) := by
  filter_upwards [hΞ.ae_tendsto_indicator] with ξ hξ
  have hspan : Tendsto (fun n ↦ (spanningSets μ n).indicator (fun _ ↦ (1 : ℝ)) ξ)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_spanningSets μ ξ] with n hn
    exact (indicator_of_mem hn (fun _ ↦ (1 : ℝ))).symm
  have hmul : Tendsto (fun n ↦
      (Ξtilde n).indicator (fun _ ↦ (1 : ℝ)) ξ *
        (spanningSets μ n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 (1 * 1)) :=
    hξ.mul hspan
  rw [mul_one] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [finiteMeasureApprox_def]
  by_cases h1 : ξ ∈ Ξtilde n <;> by_cases h2 : ξ ∈ spanningSets μ n <;> simp [h1, h2]

end SubspaceApproximation

/-! ### Compact operators and enriched direct-sum perturbation spaces -/

section CompactOperators

/-- A compact continuous linear operator maps weakly convergent sequences to norm-convergent
sequences. -/
theorem tendsto_of_isCompactOperator_of_tendsto_toWeakSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : E →L[ℝ] F} (hK : IsCompactOperator K) {u : ℕ → E} {x : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun n ↦ K (u n)) atTop (𝓝 (K x)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  obtain ⟨M, hM_comp, hM_sub⟩ := hK.image_closedBall_subset_compact (max R 0)
  have hmem : ∀ᶠ n in atTop, K (u n) ∈ M := Eventually.of_forall fun n ↦ by
    refine hM_sub ⟨u n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR (u n) (mem_range_self n)).trans (le_max_left R 0)
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ F (K (u n))) atTop (𝓝 (toWeakSpace ℝ F (K x))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
    intro f
    simpa using hlim (f.comp K)
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hM_comp hmem hweak

/-- The continuous inclusion of a finite-dimensional real submodule is a compact operator. -/
theorem isCompactOperator_subtypeL_of_finiteDimensional {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Submodule ℝ F) [FiniteDimensional ℝ S] :
    IsCompactOperator (S.subtypeL : S →L[ℝ] F) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact S.subtypeL.toLinearMap
    zero_lt_one).mpr ?_
  exact ⟨S.subtypeL '' Metric.closedBall (0 : S) 1,
    (isCompact_closedBall (0 : S) 1).image S.subtypeL.continuous, subset_rfl⟩

end CompactOperators

section EnrichedPerturbationSpaces

variable {Ξ E W : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private noncomputable def lpRestrictUnivCLM (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Lp E r (μ.restrict univ) →L[ℝ] Lp E r μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (show MemLp (f : Ξ → E) r μ by simpa only [Measure.restrict_univ] using Lp.memLp f).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        simpa only [Measure.restrict_univ] using Lp.coeFn_add f g
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        simpa only [Measure.restrict_univ] using Lp.coeFn_smul c f }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have h (g : Ξ → E) : eLpNorm g r μ = eLpNorm g r (μ.restrict univ) := by
        rw [Measure.restrict_univ]
      exact le_of_eq (congrArg ENNReal.toReal (h (f : Ξ → E)))

private lemma coeFn_lpRestrictUnivCLM (μ : Measure Ξ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (f : Lp E r (μ.restrict univ)) :
    (lpRestrictUnivCLM (E := E) μ r f : Ξ → E) =ᵐ[μ] (f : Ξ → E) :=
  MemLp.coeFn_toLp
    (show MemLp (f : Ξ → E) r μ by simpa only [Measure.restrict_univ] using Lp.memLp f)

/-- Restriction of an element of the enriched direct-sum space
`W × S_sub × Lp E r (μ.restrict S_setᶜ)` to `Lp E r (μ.restrict S_set)`, mapping
`(w, v, g) ↦ ιW w + v`. -/
noncomputable def enrichedRestrictCLM {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) :
    (W × S_sub × Lp E r (μ.restrict S_setᶜ)) →L[ℝ] Lp E r (μ.restrict S_set) :=
  ιW.comp (ContinuousLinearMap.fst ℝ W (S_sub × Lp E r (μ.restrict S_setᶜ))) +
    S_sub.subtypeL.comp
      ((ContinuousLinearMap.fst ℝ S_sub (Lp E r (μ.restrict S_setᶜ))).comp
        (ContinuousLinearMap.snd ℝ W (S_sub × Lp E r (μ.restrict S_setᶜ))))

/-- Definitional evaluation formula for `enrichedRestrictCLM`. -/
theorem enrichedRestrictCLM_def {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set)))
    (p : W × S_sub × Lp E r (μ.restrict S_setᶜ)) :
    enrichedRestrictCLM ιW S_sub p = ιW p.1 + (p.2.1 : Lp E r (μ.restrict S_set)) := by rfl

@[simp, grind =]
theorem enrichedRestrictCLM_apply {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set)))
    (w : W) (v : S_sub) (g : Lp E r (μ.restrict S_setᶜ)) :
    enrichedRestrictCLM ιW S_sub (w, v, g) = ιW w + (v : Lp E r (μ.restrict S_set)) := by rfl

/-- Enriching a compact embedding `ιW` with a finite-dimensional subspace `S_sub` preserves
compactness of the restriction operator `enrichedRestrictCLM`. -/
theorem isCompactOperator_enrichedRestrictCLM {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {S_set : Set Ξ} {ιW : W →L[ℝ] Lp E r (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) [FiniteDimensional ℝ S_sub] :
    IsCompactOperator (enrichedRestrictCLM ιW S_sub) := by
  have h1 : IsCompactOperator
      (ιW.comp (ContinuousLinearMap.fst ℝ W (S_sub × Lp E r (μ.restrict S_setᶜ)))) :=
    hιW.comp_clm (ContinuousLinearMap.fst ℝ W (S_sub × Lp E r (μ.restrict S_setᶜ)))
  have h2 : IsCompactOperator
      (S_sub.subtypeL.comp
        ((ContinuousLinearMap.fst ℝ S_sub (Lp E r (μ.restrict S_setᶜ))).comp
          (ContinuousLinearMap.snd ℝ W (S_sub × Lp E r (μ.restrict S_setᶜ))))) :=
    (isCompactOperator_subtypeL_of_finiteDimensional S_sub).comp_clm
      ((ContinuousLinearMap.fst ℝ S_sub (Lp E r (μ.restrict S_setᶜ))).comp
        (ContinuousLinearMap.snd ℝ W (S_sub × Lp E r (μ.restrict S_setᶜ))))
  exact h1.add h2

/-- Canonical embedding of the enriched direct-sum perturbation space
`W × S_sub × Lp E r (μ.restrict S_setᶜ)` into `Lp E r μ` via extension by zero on `S_set` and
`S_setᶜ`. -/
noncomputable def enrichedEmbedCLM {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) :
    (W × S_sub × Lp E r (μ.restrict S_setᶜ)) →L[ℝ] Lp E r μ :=
  (lpRestrictUnivCLM (E := E) μ r).comp
    ((TauCeti.extendByZeroLpₗᵢ ℝ μ hS.nullMeasurableSet
          (subset_univ S_set)).toContinuousLinearMap.comp
        (enrichedRestrictCLM ιW S_sub) +
      (TauCeti.extendByZeroLpₗᵢ ℝ μ hS.compl.nullMeasurableSet
          (subset_univ S_setᶜ)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ S_sub (Lp E r (μ.restrict S_setᶜ))).comp
          (ContinuousLinearMap.snd ℝ W (S_sub × Lp E r (μ.restrict S_setᶜ)))))

/-- On `S_set`, `enrichedEmbedCLM hS ιW S_sub (w, v, g)` agrees `μ.restrict S_set`-almost
everywhere with `ιW w + v`. -/
theorem enrichedEmbedCLM_restrict_ae {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set)))
    (w : W) (v : S_sub) (g : Lp E r (μ.restrict S_setᶜ)) :
    (enrichedEmbedCLM hS ιW S_sub (w, v, g) : Ξ → E) =ᵐ[μ.restrict S_set]
      ((ιW w + (v : Lp E r (μ.restrict S_set)) : Lp E r (μ.restrict S_set)) : Ξ → E) := by
  set a : Lp E r (μ.restrict univ) :=
    TauCeti.extendByZeroLpₗᵢ ℝ μ hS.nullMeasurableSet (subset_univ S_set)
      (ιW w + (v : Lp E r (μ.restrict S_set)))
  set b : Lp E r (μ.restrict univ) :=
    TauCeti.extendByZeroLpₗᵢ ℝ μ hS.compl.nullMeasurableSet (subset_univ S_setᶜ) g
  have h1 : (enrichedEmbedCLM hS ιW S_sub (w, v, g) : Ξ → E) =ᵐ[μ.restrict S_set]
      ((a + b : Lp E r (μ.restrict univ)) : Ξ → E) :=
    ae_restrict_of_ae (coeFn_lpRestrictUnivCLM μ r (a + b))
  have h2 : ((a + b : Lp E r (μ.restrict univ)) : Ξ → E) =ᵐ[μ.restrict S_set]
      fun ξ ↦ a ξ + b ξ :=
    ae_mono (Measure.restrict_mono (subset_univ S_set) le_rfl) (Lp.coeFn_add a b)
  have ha : (a : Ξ → E) =ᵐ[μ.restrict S_set]
      ((ιW w + (v : Lp E r (μ.restrict S_set)) : Lp E r (μ.restrict S_set)) : Ξ → E) :=
    TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ hS.nullMeasurableSet (subset_univ S_set) _
  have hb : (b : Ξ → E) =ᵐ[μ.restrict S_set] 0 := by
    have h0 := ae_mono (Measure.restrict_mono (subset_univ S_set) le_rfl)
      (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ hS.compl.nullMeasurableSet
        (subset_univ S_setᶜ) g)
    filter_upwards [h0, ae_restrict_mem hS] with ξ hξ hmem
    exact hξ (not_not.mpr hmem)
  filter_upwards [h1, h2, ha, hb] with ξ h1ξ h2ξ haξ hbξ
  rw [h1ξ, h2ξ, haξ, hbξ, Pi.zero_apply, add_zero]

/-- On `S_setᶜ`, `enrichedEmbedCLM hS ιW S_sub (w, v, g)` agrees `μ.restrict S_setᶜ`-almost
everywhere with `g`. -/
theorem enrichedEmbedCLM_restrict_compl_ae {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {S_set : Set Ξ} (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set)))
    (w : W) (v : S_sub) (g : Lp E r (μ.restrict S_setᶜ)) :
    (enrichedEmbedCLM hS ιW S_sub (w, v, g) : Ξ → E) =ᵐ[μ.restrict S_setᶜ] (g : Ξ → E) := by
  set a : Lp E r (μ.restrict univ) :=
    TauCeti.extendByZeroLpₗᵢ ℝ μ hS.nullMeasurableSet (subset_univ S_set)
      (ιW w + (v : Lp E r (μ.restrict S_set)))
  set b : Lp E r (μ.restrict univ) :=
    TauCeti.extendByZeroLpₗᵢ ℝ μ hS.compl.nullMeasurableSet (subset_univ S_setᶜ) g
  have h1 : (enrichedEmbedCLM hS ιW S_sub (w, v, g) : Ξ → E) =ᵐ[μ.restrict S_setᶜ]
      ((a + b : Lp E r (μ.restrict univ)) : Ξ → E) :=
    ae_restrict_of_ae (coeFn_lpRestrictUnivCLM μ r (a + b))
  have h2 : ((a + b : Lp E r (μ.restrict univ)) : Ξ → E) =ᵐ[μ.restrict S_setᶜ]
      fun ξ ↦ a ξ + b ξ :=
    ae_mono (Measure.restrict_mono (subset_univ S_setᶜ) le_rfl) (Lp.coeFn_add a b)
  have ha : (a : Ξ → E) =ᵐ[μ.restrict S_setᶜ] 0 := by
    have h0 := ae_mono (Measure.restrict_mono (subset_univ S_setᶜ) le_rfl)
      (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ hS.nullMeasurableSet (subset_univ S_set)
        (ιW w + (v : Lp E r (μ.restrict S_set))))
    filter_upwards [h0, ae_restrict_mem hS.compl] with ξ hξ hmem
    exact hξ hmem
  have hb : (b : Ξ → E) =ᵐ[μ.restrict S_setᶜ] (g : Ξ → E) :=
    TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ hS.compl.nullMeasurableSet (subset_univ S_setᶜ) g
  filter_upwards [h1, h2, ha, hb] with ξ h1ξ h2ξ haξ hbξ
  rw [h1ξ, h2ξ, haξ, hbξ, Pi.zero_apply, zero_add]

/-- When `ιW` is injective and its range is disjoint from `S_sub`, the direct-sum embedding
`enrichedEmbedCLM hS ιW S_sub` is injective. -/
theorem injective_enrichedEmbedCLM {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set)
    {ιW : W →L[ℝ] Lp E r (μ.restrict S_set)}
    {S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))}
    (hιW_inj : Injective ιW)
    (hdisj : Disjoint (LinearMap.range ιW.toLinearMap) S_sub) :
    Injective (enrichedEmbedCLM hS ιW S_sub) := by
  refine (injective_iff_map_eq_zero _).mpr fun ⟨w, v, g⟩ hzero ↦ ?_
  have hS_ae : ((ιW w + (v : Lp E r (μ.restrict S_set)) : Lp E r (μ.restrict S_set)) : Ξ → E)
      =ᵐ[μ.restrict S_set] 0 := by
    refine (enrichedEmbedCLM_restrict_ae hS ιW S_sub w v g).symm.trans ?_
    rw [hzero]
    exact ae_restrict_of_ae (Lp.coeFn_zero E r μ)
  have hSc_ae : (g : Ξ → E) =ᵐ[μ.restrict S_setᶜ] 0 := by
    refine (enrichedEmbedCLM_restrict_compl_ae hS ιW S_sub w v g).symm.trans ?_
    rw [hzero]
    exact ae_restrict_of_ae (Lp.coeFn_zero E r μ)
  have hg : g = 0 := Lp.ext (hSc_ae.trans (Lp.coeFn_zero E r (μ.restrict S_setᶜ)).symm)
  have hwv : ιW w + (v : Lp E r (μ.restrict S_set)) = 0 :=
    Lp.ext (hS_ae.trans (Lp.coeFn_zero E r (μ.restrict S_set)).symm)
  have hneg : ιW w = -(v : Lp E r (μ.restrict S_set)) := eq_neg_of_add_eq_zero_left hwv
  have hιw_zero : ιW w = 0 :=
    (Submodule.disjoint_def.mp hdisj) (ιW w) ⟨w, rfl⟩ (hneg ▸ S_sub.neg_mem v.property)
  have hw : w = 0 := hιW_inj (by rw [hιw_zero, map_zero])
  have hv : v = 0 := Subtype.ext (by rw [hιw_zero, zero_add] at hwv; exact hwv)
  exact Prod.ext hw (Prod.ext hv hg)

/-- The enriched direct-sum perturbation space `W × S_sub × Lp E r (μ.restrict S_setᶜ)` is
reflexive whenever `W` and `Lp E r (μ.restrict S_setᶜ)` are reflexive and `S_sub` is
finite-dimensional. -/
theorem enrichedSpace_reflexive {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) [FiniteDimensional ℝ S_sub]
    (hLp : Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E r (μ.restrict S_setᶜ)))) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (W × S_sub × Lp E r (μ.restrict S_setᶜ))) :=
  surjective_inclusionInDoubleDual_prod hW
    (surjective_inclusionInDoubleDual_prod
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional hLp)

/-- Specialization of `enrichedSpace_reflexive` for `1 < r < ∞` when the target `E` is a complete
uniformly convex real Banach space (for example `ℝ` or any Hilbert space). -/
theorem enrichedSpace_reflexive_of_uniformConvex [CompleteSpace E] [UniformConvexSpace E]
    {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {S_set : Set Ξ}
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) [FiniteDimensional ℝ S_sub] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (W × S_sub × Lp E r (μ.restrict S_setᶜ))) :=
  enrichedSpace_reflexive hW S_sub (MeasureTheory.Lp.surjective_inclusionInDoubleDual hr hr_top)

/-- The embedded perturbation subspace `T_ε` or `𝐓_ε` inside `Lp E r μ`, defined as the range of
`enrichedEmbedCLM hS ιW S_sub`. -/
noncomputable def enrichedRange {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) :
    Submodule ℝ (Lp E r μ) :=
  LinearMap.range (enrichedEmbedCLM hS ιW S_sub).toLinearMap

/-- Definitional formula for `enrichedRange`. -/
theorem enrichedRange_def {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) :
    enrichedRange hS ιW S_sub = LinearMap.range (enrichedEmbedCLM hS ιW S_sub).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_enrichedRange_iff {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    {hS : MeasurableSet S_set} {ιW : W →L[ℝ] Lp E r (μ.restrict S_set)}
    {S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))} {f : Lp E r μ} :
    f ∈ enrichedRange hS ιW S_sub ↔
      ∃ p : W × S_sub × Lp E r (μ.restrict S_setᶜ), enrichedEmbedCLM hS ιW S_sub p = f := by
  rfl

/-- Any `f : Lp E r μ` whose restriction to `S_set` lies in the enrichment subspace `S_sub` belongs
to `enrichedRange hS ιW S_sub`. -/
theorem mem_enrichedRange_of_mem_span {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set)
    (ιW : W →L[ℝ] Lp E r (μ.restrict S_set))
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set)))
    {f : Lp E r μ} (hf : LpToLpRestrictCLM Ξ E ℝ μ r S_set f ∈ S_sub) :
    f ∈ enrichedRange hS ιW S_sub := by
  let v : S_sub := ⟨LpToLpRestrictCLM Ξ E ℝ μ r S_set f, hf⟩
  let g : Lp E r (μ.restrict S_setᶜ) := LpToLpRestrictCLM Ξ E ℝ μ r S_setᶜ f
  refine ⟨(0, v, g), Lp.ext ?_⟩
  have hS_ae :
      (enrichedEmbedCLM hS ιW S_sub (0, v, g) : Ξ → E) =ᵐ[μ.restrict S_set] (f : Ξ → E) := by
    refine (enrichedEmbedCLM_restrict_ae hS ιW S_sub 0 v g).trans ?_
    rw [map_zero, zero_add]
    exact LpToLpRestrictCLM_coeFn ℝ S_set f
  have hSc_ae : (enrichedEmbedCLM hS ιW S_sub (0, v, g) : Ξ → E) =ᵐ[μ.restrict S_setᶜ]
      (f : Ξ → E) :=
    (enrichedEmbedCLM_restrict_compl_ae hS ιW S_sub 0 v g).trans
      (LpToLpRestrictCLM_coeFn ℝ S_setᶜ f)
  filter_upwards [(ae_restrict_iff' hS).mp hS_ae, (ae_restrict_iff' hS.compl).mp hSc_ae]
    with ξ hξ1 hξ2
  by_cases hmem : ξ ∈ S_set
  · exact hξ1 hmem
  · exact hξ2 hmem

/-- Weak convergence in the enriched space `W × S_sub × Lp E r (μ.restrict S_setᶜ)` implies strong
`L^r(S_set)` convergence of the restricted component `enrichedRestrictCLM ιW S_sub`. -/
theorem tendsto_restrict_of_tendsto_toWeakSpace {μ : Measure Ξ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {S_set : Set Ξ} {ιW : W →L[ℝ] Lp E r (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) [FiniteDimensional ℝ S_sub]
    {p_n : ℕ → W × S_sub × Lp E r (μ.restrict S_setᶜ)}
    {p : W × S_sub × Lp E r (μ.restrict S_setᶜ)}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (p_n n)) atTop (𝓝 (toWeakSpace ℝ _ p))) :
    Tendsto (fun n ↦ enrichedRestrictCLM ιW S_sub (p_n n)) atTop
      (𝓝 (enrichedRestrictCLM ιW S_sub p)) :=
  tendsto_of_isCompactOperator_of_tendsto_toWeakSpace
    (isCompactOperator_enrichedRestrictCLM hιW S_sub) hlim

/-- Weak convergence in the enriched space yields a strictly increasing subsequence whose restricted
representatives converge `μ.restrict S_set`-almost everywhere. -/
theorem exists_subseq_ae_tendsto_restrict_of_tendsto_toWeakSpace {μ : Measure Ξ} {r : ℝ≥0∞}
    [Fact (1 ≤ r)] {S_set : Set Ξ} {ιW : W →L[ℝ] Lp E r (μ.restrict S_set)}
    (hιW : IsCompactOperator ιW)
    (S_sub : Submodule ℝ (Lp E r (μ.restrict S_set))) [FiniteDimensional ℝ S_sub]
    {p_n : ℕ → W × S_sub × Lp E r (μ.restrict S_setᶜ)}
    {p : W × S_sub × Lp E r (μ.restrict S_setᶜ)}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (p_n n)) atTop (𝓝 (toWeakSpace ℝ _ p))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
      Tendsto (fun k ↦ enrichedRestrictCLM ιW S_sub (p_n (φ k)) ξ) atTop
        (𝓝 (enrichedRestrictCLM ιW S_sub p ξ)) :=
  (tendstoInMeasure_of_tendsto_Lp
    (tendsto_restrict_of_tendsto_toWeakSpace hιW S_sub hlim)).exists_seq_tendsto_ae

end EnrichedPerturbationSpaces

/-! ### Non-closedness of `probDensitySet` (`P`) in `L^q` -/

section NonClosedProbDensitySet

/-- Counterexample on `(ℝ, volume.restrict [0, 1])` showing that the paper's essentially bounded
density set `P` (`probDensitySet μ 2`, `Preprint.tex`, eq. (4.1)) is not closed in `L²`: the
unbounded density `f(x) = (2 / 3) x^(-1/3)` lies in `L²([0, 1])` with unit integral and `f ≥ 0`,
is approximated in `L²` by normalized truncations `g_n ∈ probDensitySet μ 2`, yet `f ∉ L^∞`. -/
theorem not_isClosed_probDensitySet_Icc :
    ¬ IsClosed (probDensitySet (volume.restrict (Icc (0 : ℝ) 1)) 2) := by
  intro hclosed
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  have hIoo : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  let f : ℝ → ℝ := fun x ↦ if 0 < x then (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi (measurable_const.mul (measurable_id.pow_const _))
      measurable_const
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    split_ifs with hx
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _)
    · exact le_rfl
  have hsq_int : Integrable (fun x : ℝ ↦ f x ^ 2) μ := by
    have hrpow2 : IntegrableOn (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ))) (Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    change Integrable (fun x : ℝ ↦ f x ^ 2) (volume.restrict (Icc (0 : ℝ) 1))
    rw [hIoo]
    refine (hrpow2.const_mul (4 / 9 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [f]
    have hpow : (x ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ) = x ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
      norm_num
    rw [ite_eq_left hx.1, mul_pow, hpow]
    norm_num
  have hmem2 : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr hsq_int
  have hf_int : Integrable f μ := by
    have hrpow1 : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) (Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    change Integrable f (volume.restrict (Icc (0 : ℝ) 1))
    rw [hIoo]
    refine (hrpow1.const_mul (2 / 3 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [f]
    exact (ite_eq_left hx.1).symm
  have hf_int1 : ∫ x, f x ∂μ = 1 := by
    calc ∫ x, f x ∂μ
        = ∫ x in Ioo (0 : ℝ) 1, f x := by change ∫ x in Icc (0 : ℝ) 1, f x = _; rw [hIoo]
      _ = ∫ x in Ioo (0 : ℝ) 1, (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) :=
          setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ite_eq_left hx.1
      _ = ∫ x in Ioc (0 : ℝ) 1, (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) :=
          setIntegral_congr_set Ioo_ae_eq_Ioc
      _ = ∫ x in (0 : ℝ)..1, (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) :=
          (intervalIntegral.integral_of_le zero_le_one).symm
      _ = (2 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (-(1 / 3 : ℝ)) :=
          intervalIntegral.integral_const_mul _ _
      _ = 1 := by rw [integral_rpow (Or.inl (by norm_num))]; norm_num
  let fLp : Lp ℝ 2 μ := hmem2.toLp f
  have hf_ae : (fLp : ℝ → ℝ) =ᵐ[μ] f := MemLp.coeFn_toLp hmem2
  let h : ℕ → ℝ → ℝ := fun n x ↦ min (f x) ((n : ℝ) + 1)
  have hh_meas : ∀ n, Measurable (h n) := fun n ↦ hf_meas.min measurable_const
  have hh_nn : ∀ n x, 0 ≤ h n x := fun n x ↦ le_min (hf_nn x) (by positivity)
  have hh_le_f : ∀ n x, h n x ≤ f x := fun n _ ↦ min_le_left _ _
  have hh_le_top : ∀ n x, h n x ≤ (n : ℝ) + 1 := fun n _ ↦ min_le_right _ _
  have hh_mem2 : ∀ n, MemLp (h n) 2 μ := fun n ↦
    hmem2.mono' (hh_meas n).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (hh_nn n x), Real.norm_of_nonneg (hf_nn x)] using
        hh_le_f n x)
  have hh_int : ∀ n, Integrable (h n) μ := fun n ↦
    hf_int.mono' (hh_meas n).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (hh_nn n x), Real.norm_of_nonneg (hf_nn x)] using
        hh_le_f n x)
  have hh_memTop : ∀ n, MemLp (h n) ⊤ μ := fun n ↦
    memLp_top_of_bound (hh_meas n).aestronglyMeasurable ((n : ℝ) + 1)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hh_nn n x)]; exact hh_le_top n x)
  have hh_tendsto_pt : ∀ x, Tendsto (fun n ↦ h n x) atTop (𝓝 (f x)) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (f x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hfn : f x ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    exact (min_eq_left hfn).symm
  let c : ℕ → ℝ := fun n ↦ ∫ x, h n x ∂μ
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    rw [← hf_int1]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ f x)
      (fun n ↦ (hh_meas n).aestronglyMeasurable) hf_int
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hh_nn n x)]
        exact hh_le_f n x)
      (Eventually.of_forall hh_tendsto_pt)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
    have hconst_int : Integrable (fun _ : ℝ ↦ (2 / 3 : ℝ)) (volume.restrict (Ioo 0 1)) :=
      integrable_const _
    have hle_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, (2 / 3 : ℝ) ≤ h n x := fun x hx ↦ by
      refine le_min ?_ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [f]
      rw [ite_eq_left hx.1]
      have hxpow : (1 : ℝ) ≤ x ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hx.1.le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos hx.1 _) |>.mpr
          (Real.rpow_le_one hx.1.le hx.2.le (by norm_num))
      linarith
    have hh_int_Ioo : IntegrableOn (h n) (Ioo 0 1) volume := by
      change Integrable (h n) (volume.restrict (Ioo (0 : ℝ) 1))
      rw [← hIoo]
      exact hh_int n
    have hIoo_le : ∫ x in Ioo (0 : ℝ) 1, (2 / 3 : ℝ) ≤ ∫ x in Ioo (0 : ℝ) 1, h n x :=
      setIntegral_mono_on hconst_int hh_int_Ioo measurableSet_Ioo hle_Ioo
    have hconst_val : ∫ x in Ioo (0 : ℝ) 1, (2 / 3 : ℝ) = 2 / 3 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      norm_num
    have hcn_eq : c n = ∫ x in Ioo (0 : ℝ) 1, h n x := by
      dsimp only [c]; change ∫ x in Icc (0 : ℝ) 1, h n x ∂volume = _; rw [hIoo]
    linarith
  let gSeq : ℕ → Lp ℝ 2 μ := fun n ↦ (c n)⁻¹ • (hh_mem2 n).toLp (h n)
  have hg_mem : ∀ n, gSeq n ∈ probDensitySet μ 2 := fun n ↦ by
    have hae : (gSeq n : ℝ → ℝ) =ᵐ[μ] fun x ↦ (c n)⁻¹ * h n x := by
      filter_upwards [Lp.coeFn_smul (c n)⁻¹ ((hh_mem2 n).toLp (h n)),
        MemLp.coeFn_toLp (hh_mem2 n)] with x hsm hto
      rw [hsm, Pi.smul_apply, smul_eq_mul, hto]
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [hae] with x hx
      rw [hx]
      exact mul_nonneg (inv_nonneg.mpr (hc_pos n).le) (hh_nn n x)
    · exact ((hh_memTop n).const_smul (c n)⁻¹).ae_eq hae.symm
    · exact ((hh_int n).const_mul (c n)⁻¹).congr hae.symm
    · rw [integral_congr_ae hae, integral_const_mul]
      exact inv_mul_cancel₀ (hc_pos n).ne'
  have hsq_tendsto : Tendsto (fun n ↦ ∫ x, (h n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h0 : ∫ _x : ℝ, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
      (fun n ↦ ((hh_meas n).sub hf_meas).pow_const 2 |>.aestronglyMeasurable)
      hsq_int (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ f x - h n x := sub_nonneg.mpr (hh_le_f n x)
      have h2 : f x - h n x ≤ f x := sub_le_self _ (hh_nn n x)
      calc (h n x - f x) ^ 2 = (f x - h n x) ^ 2 := by ring
        _ ≤ f x ^ 2 := sq_le_sq' (by linarith) h2
    · have hsub : Tendsto (fun n ↦ h n x - f x) atTop (𝓝 (f x - f x)) :=
        (hh_tendsto_pt x).sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa using hsub.pow 2
  have hh_lp_tendsto : Tendsto (fun n ↦ (hh_mem2 n).toLp (h n)) atTop (𝓝 fLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n, ‖(hh_mem2 n).toLp (h n) - fLp‖ ^ 2 = ∫ x, (h n x - f x) ^ 2 ∂μ := by
      intro n
      have hdiff_mem : MemLp (fun x ↦ h n x - f x) 2 μ := (hh_mem2 n).sub hmem2
      have hdiff_ae : (((hh_mem2 n).toLp (h n) - fLp : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ]
          fun x ↦ h n x - f x := by
        filter_upwards [Lp.coeFn_sub ((hh_mem2 n).toLp (h n)) fLp,
          MemLp.coeFn_toLp (hh_mem2 n), hf_ae] with x hsub hhn hf'
        rw [hsub, Pi.sub_apply, hhn, hf']
      have heq_lp : (hh_mem2 n).toLp (h n) - fLp = hdiff_mem.toLp (fun x ↦ h n x - f x) :=
        Lp.ext (hdiff_ae.trans (MemLp.coeFn_toLp hdiff_mem).symm)
      rw [heq_lp, Lp.norm_toLp]
      have he2 : eLpNorm (fun x ↦ h n x - f x) 2 μ =
          ENNReal.ofReal ((∫ x, ‖h n x - f x‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) := by
        simpa using hdiff_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      rw [he2, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      have hnn_int : 0 ≤ ∫ x, (h n x - f x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hrpow_eq : ∫ x, ‖h n x - f x‖ ^ (2 : ℝ) ∂μ = ∫ x, (h n x - f x) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs])
      rw [hrpow_eq, ← Real.rpow_natCast, ← Real.rpow_mul hnn_int]
      norm_num
    have hsq0 : Tendsto (fun n ↦ ‖(hh_mem2 n).toLp (h n) - fLp‖ ^ 2) atTop (𝓝 0) :=
      hsq_tendsto.congr fun n ↦ (hnorm_sq n).symm
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
  have hg_tendsto : Tendsto gSeq atTop (𝓝 fLp) := by
    have hinv : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) := hc_tendsto.inv₀ one_ne_zero
    simpa only [inv_one, one_smul] using hinv.smul hh_lp_tendsto
  have hfLp_mem : fLp ∈ probDensitySet μ 2 :=
    hclosed.mem_of_tendsto hg_tendsto (Eventually.of_forall hg_mem)
  have hlinf_f : MemLp f ⊤ μ := (mem_probDensitySet_iff.mp hfLp_mem).2.1.ae_eq hf_ae
  set C : ℝ := (eLpNorm f ⊤ μ).toReal + 1
  have hC_pos : 0 < C := by positivity
  have hlt_C : eLpNorm f ⊤ μ < ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hlinf_f.eLpNorm_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff hC_pos |>.mpr (lt_add_one _)
  have hae_le_C : ∀ᵐ x ∂μ, f x ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    have hx' : ‖f x‖ₑ < ENNReal.ofReal C :=
      (hx.trans_eq (eLpNorm_exponent_top hf_meas.aestronglyMeasurable).symm).trans_lt hlt_C
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hC_pos,
      abs_of_nonneg (hf_nn x)] at hx'
    exact hx'.le
  let ε : ℝ := min (1 / 2 : ℝ) ((2 / (3 * (C + 1))) ^ 3)
  have hε_pos : 0 < ε := lt_min (by norm_num) (pow_pos (by positivity) 3)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_cube : ε ≤ (2 / (3 * (C + 1))) ^ 3 := min_le_right _ _
  have hbad_ae : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) ε)), False := by
    have hsub : volume.restrict (Ioo (0 : ℝ) ε) ≤ μ :=
      Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))) le_rfl
    filter_upwards [ae_mono hsub hae_le_C, ae_restrict_mem measurableSet_Ioo] with x hxC hxIoo
    have hfx : f x = (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) := ite_eq_left hxIoo.1
    have hpow_lt : x ^ (1 / 3 : ℝ) < 2 / (3 * (C + 1)) := by
      have h1 : x ^ (1 / 3 : ℝ) < ((2 / (3 * (C + 1))) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow hxIoo.1.le (hxIoo.2.trans_le hε_le_cube) (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hinv_gt : (3 * (C + 1) : ℝ) / 2 < x ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hxIoo.1.le]
      have hpos_xpow : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hxIoo.1 _
      have hinv := (inv_lt_inv₀ (by positivity) hpos_xpow).mpr hpow_lt
      linarith [inv_div (2 : ℝ) (3 * (C + 1))]
    linarith [hfx]
  have hmu0 : volume (Ioo (0 : ℝ) ε) = 0 := by simpa using ae_iff.mp hbad_ae
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hmu0
  linarith

end NonClosedProbDensitySet

end Papers.arxiv_2604_00226

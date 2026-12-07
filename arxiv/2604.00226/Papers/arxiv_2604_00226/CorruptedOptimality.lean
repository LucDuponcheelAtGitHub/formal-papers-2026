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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2604_00226.CorruptedCalculus
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2604_00226.CorruptedExistence
import Papers.arxiv_2604_00226.CorruptedPullback

/-!
# First-Order Optimality Conditions for Smoothed-Corrupted Rockafellians

This module formalizes the first-order necessary optimality conditions for minimizers of the
smoothed-corrupted Rockafellian `Φ_ε^δ` (under the paper's standing assumptions `q ∈ (1, ∞)`, i.e.
`q ≠ ⊤`, and `κ ≠ 0`), their specializations to the paper's admissible perturbation domains
`T_ε ∩ (P_{ε, q} - ρ_ε)` and `T_ε ∩ (P - ρ_ε)`, and concrete Hilbert-space and
continuous-linear-operator non-vacuity witnesses (`arXiv:2604.00226v2`, Section 4.3).

## Main declarations

* `Papers.«arxiv-2604.00226».fderiv_nonneg_of_isLocalMinOn_convex`,
  `Papers.«arxiv-2604.00226».convex_inter_preimage_add_left`.
* `Papers.«arxiv-2604.00226».optimality_z`, `Papers.«arxiv-2604.00226».optimality_gamma`,
  `Papers.«arxiv-2604.00226».optimality_t`, `Papers.«arxiv-2604.00226».optimality_tb`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedCorruptedRockafellian_paperDomains`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedCorruptedRockafellian_paperP`.
* `Papers.«arxiv-2604.00226».differentiable_norm_sq_prod_lp`,
  `Papers.«arxiv-2604.00226».differentiabilityAssump_of_clm`,
  `Papers.«arxiv-2604.00226».linf_bound_of_discrete_support`,
  `Papers.«arxiv-2604.00226».differentiable_qoiLp_sq_of_linf_bound`,
  `Papers.«arxiv-2604.00226».differentiabilityAssump_sq_of_clm_of_linf_bound`,
  `Papers.«arxiv-2604.00226».witness_optimality_conditions_smoothedCorruptedRockafellian`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Theorem 4.2: `Papers.«arxiv-2604.00226».optimality_z`,
  `Papers.«arxiv-2604.00226».optimality_gamma`, `Papers.«arxiv-2604.00226».optimality_t`,
  `Papers.«arxiv-2604.00226».optimality_tb`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedCorruptedRockafellian_paperDomains`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedCorruptedRockafellian_paperP`,
  `Papers.«arxiv-2604.00226».witness_optimality_conditions_smoothedCorruptedRockafellian`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Assumption 4.4 (operator-model non-vacuity):
  `Papers.«arxiv-2604.00226».differentiable_norm_sq_prod_lp`,
  `Papers.«arxiv-2604.00226».differentiabilityAssump_of_clm`,
  `Papers.«arxiv-2604.00226».differentiabilityAssump_sq_of_clm_of_linf_bound`.

## Source notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### First-order necessary optimality conditions -/

section OptimalityConditions

/-- First-order variational inequality on a convex set: if `f : E → ℝ` has Fréchet derivative
`f'` at a local minimizer `x ∈ S` on a convex set `S`, then `0 ≤ f' (y - x)` for all `y ∈ S`. -/
theorem fderiv_nonneg_of_isLocalMinOn_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S)
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} (hmin : IsLocalMinOn f S x) (hf : HasFDerivAt f f' x) :
    ∀ y ∈ S, 0 ≤ f' (y - x) := by
  have hnc := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin hf
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hS hx] at hnc
  intro y hy
  have hle := hnc y hy
  rwa [neg_apply, Left.neg_nonpos_iff] at hle

/-- Convexity of `{t ∈ T_sub | x₀ + t ∈ P}` for any real submodule `T_sub` and convex set `P`. -/
theorem convex_inter_preimage_add_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T_sub : Submodule ℝ E) {P : Set E} (hP : Convex ℝ P) (x₀ : E) :
    Convex ℝ ((T_sub : Set E) ∩ {t : E | x₀ + t ∈ P}) := by
  refine T_sub.convex.inter fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_
  change x₀ + (a • t₁ + b • t₂) ∈ P
  have heq : x₀ + (a • t₁ + b • t₂) = a • (x₀ + t₁) + b • (x₀ + t₂) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rw [heq]; exact hP ht₁ ht₂ ha hb hab

section RockafellianOptimality

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]

private lemma memLp_opt_weight {S_set : Set Ξ} {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) {f₀ : Z → ℝ} {g : U → ℝ} {s : Ξ → Z → U}
    (ρ_ε : Lp ℝ q μ) {η_ε : Lp Ξ q' μ} {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} {Z_ad V : Set Z}
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ Z_ad) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) :
    MemLp (fun ξ ↦ ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ))
      q (μ.restrict S_set) := by
  have hmem := (hdiff.memLp_qoi_comp_s tb (hdiff.subset_V hz)).restrict S_set
  exact memLp_mul_smoothingDeriv hζ hδ hmem.aestronglyMeasurable.aemeasurable (ρ_ε + t) γ

variable [ENNReal.HolderTriple q' q 1]
  {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ}
  {f₀_ereal : Z → EReal} {f₀ : Z → ℝ} {g : U → ℝ} {s : Ξ → Z → U}
  {ρ_ε : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
  {Z_ad V : Set Z} {D_t : Set (Lp ℝ q μ)} {D_tb : Set (Lp Ξ q' μ)}

private lemma auxObj_le_of_isMinOn (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {zStar z : Z} {γStar γ : ℝ} {tStar t : Lp ℝ q μ} {tbStar tb : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (htbStar : tbStar ∈ D_tb)
    (hz : z ∈ Z_ad) (ht : t ∈ D_t) (htb : tb ∈ D_tb)
    (hf₀ : ∀ z' ∈ Z_ad, f₀_ereal z' = (f₀ z' : EReal))
    (hnn : ∀ t' ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t'))
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar))) :
    smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H zStar γStar tStar tbStar ≤
      smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ t tb := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  have hint : ∀ z' ∈ Z_ad, ∀ (γ' : ℝ) (t' : Lp ℝ q μ) (tb' : Lp Ξ q' μ),
      IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb') ξ) z') - γ') * ((ρ_ε + t') ξ))
        S_set μ := fun z' hz' γ' t' tb' ↦
    integrableOn_smoothPosPart_sub_mul hζ hδ
      ((hdiff.memLp_qoi_comp_s tb' (hdiff.subset_V hz')).restrict S_set)
      (((Lp.memLp (ρ_ε + t')).restrict S_set).integrable (Fact.out : 1 ≤ q)) γ'
  have hineq := isMinOn_iff.mp hmin ((z, γ), (t, tb)) ⟨⟨hz, mem_univ γ⟩, mem_univ (t, tb)⟩
  rwa [smoothedCorruptedRockafellian_eq_coe_aux hζ hδ (hf₀ zStar hzStar) (hnn tStar htStar)
      (hint zStar hzStar γStar tStar tbStar) htStar htbStar,
    smoothedCorruptedRockafellian_eq_coe_aux hζ hδ (hf₀ z hz) (hnn t ht)
      (hint z hz γ t tb) ht htb, EReal.coe_le_coe_iff] at hineq

/-- First-order variational inequality with respect to `z ∈ Z_ad` at an optimal solution
`(zStar, γStar, tStar, tbStar)` of `smoothedCorruptedRockafellian`. -/
theorem optimality_z (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ) (hZ_conv : Convex ℝ Z_ad)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar))) :
    ∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ := by
  have hslice_min : IsMinOn (fun z ↦ smoothedCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γStar tStar tbStar) Z_ad zStar :=
    isMinOn_iff.mpr fun z hz ↦
      auxObj_le_of_isMinOn hSfin hζ hδ hdiff hzStar htStar htbStar hz htStar htbStar
        hf₀ hnn hmin
  have hdf := hasFDerivAt_auxObj_z (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hq hSfin hζ hδ hdiff
    (hdiff.subset_V hzStar) γStar tStar tbStar
  have hvi := fderiv_nonneg_of_isLocalMinOn_convex hZ_conv hzStar hslice_min.isLocalMinOn hdf
  have hW_mem := memLp_opt_weight (S_set := S_set) hζ hδ ρ_ε hdiff hzStar γStar tStar tbStar
  intro z hz
  simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    weightedSetIntegralCLM_apply hW_mem] using hvi z hz

/-- First-order stationarity condition with respect to `γ ∈ ℝ` at an optimal solution
`(zStar, γStar, tStar, tbStar)` of `smoothedCorruptedRockafellian` when `κ ≠ 0`. -/
theorem optimality_gamma (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ) (hκ : κ ≠ 0)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar))) :
    (∫ ξ in S_set,
        ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
      1 / κ := by
  have hslice_min : IsMinOn (fun γ ↦ smoothedCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H zStar γ tStar tbStar) univ γStar :=
    isMinOn_iff.mpr fun γ (_ : γ ∈ univ) ↦
      auxObj_le_of_isMinOn hSfin hζ hδ hdiff hzStar htStar htbStar hzStar htStar htbStar
        hf₀ hnn hmin
  have hd := hasDerivAt_auxObj_gamma (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hSfin hζ hδ hdiff
    (hdiff.subset_V hzStar) γStar tStar tbStar
  have hzero := (hslice_min.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
  exact (eq_div_iff hκ).mpr (by linarith)

/-- First-order variational inequality with respect to `t ∈ D_t` on a convex admissible set `D_t`
at an optimal solution `(zStar, γStar, tStar, tbStar)` of `smoothedCorruptedRockafellian`. -/
theorem optimality_t (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ) (hDt_conv : Convex ℝ D_t)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar))) :
    ∀ t ∈ D_t,
      0 ≤ θ * fderiv ℝ H (tStar, tbStar) (t - tStar, 0) +
        κ * ∫ ξ in S_set,
          smoothPosPart ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) * (t - tStar) ξ ∂μ := by
  have hslice_min : IsMinOn (fun t ↦ smoothedCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H zStar γStar t tbStar) D_t tStar :=
    isMinOn_iff.mpr fun t ht ↦
      auxObj_le_of_isMinOn hSfin hζ hδ hdiff hzStar htStar htbStar hzStar ht htbStar
        hf₀ hnn hmin
  have hdf := hasFDerivAt_auxObj_t (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hSfin hζ hδ hdiff
    (hdiff.subset_V hzStar) γStar tStar tbStar
  have hvi := fderiv_nonneg_of_isLocalMinOn_convex hDt_conv htStar hslice_min.isLocalMinOn hdf
  have hΨ_mem := memLp_smoothPosPart_sub_of_finite hSfin hζ hδ
    ((hdiff.memLp_qoi_comp_s tbStar (hdiff.subset_V hzStar)).restrict S_set) γStar
  intro t ht
  simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, smul_eq_mul, weightedSetIntegralCLM_apply hΨ_mem] using
    hvi t ht

/-- First-order variational inequality with respect to `tb ∈ D_tb` on a convex admissible set
`D_tb` at an optimal solution `(zStar, γStar, tStar, tbStar)` of `smoothedCorruptedRockafellian`. -/
theorem optimality_tb (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ) (hDtb_conv : Convex ℝ D_tb)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar))) :
    ∀ tb ∈ D_tb,
      0 ≤ θ * fderiv ℝ H (tStar, tbStar) (0, tb - tbStar) +
        κ * ∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ := by
  have hslice_min : IsMinOn (fun tb ↦ smoothedCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H zStar γStar tStar tb) D_tb tbStar :=
    isMinOn_iff.mpr fun tb htb ↦
      auxObj_le_of_isMinOn hSfin hζ hδ hdiff hzStar htStar htbStar hzStar htStar htb
        hf₀ hnn hmin
  have hdf := hasFDerivAt_auxObj_tb (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hq hSfin hζ hδ hdiff
    hzStar γStar tStar tbStar
  have hvi := fderiv_nonneg_of_isLocalMinOn_convex hDtb_conv htbStar hslice_min.isLocalMinOn hdf
  have hW_mem := memLp_opt_weight (S_set := S_set) hζ hδ ρ_ε hdiff hzStar γStar tStar tbStar
  intro tb htb
  simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, smul_eq_mul, weightedSetIntegralCLM_apply hW_mem] using
    hvi tb htb

/-- Bundled first-order necessary optimality system for a minimizer `(zStar, γStar, tStar, tbStar)`
of `smoothedCorruptedRockafellian` over convex constraint sets `Z_ad`, `D_t`, and `D_tb`. -/
theorem optimality_conditions_smoothedCorruptedRockafellian
    (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ) (hκ : κ ≠ 0)
    (hZ_conv : Convex ℝ Z_ad) (hDt_conv : Convex ℝ D_t) (hDtb_conv : Convex ℝ D_tb)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar))) :
    (∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
    ((∫ ξ in S_set,
        ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
      1 / κ) ∧
    (∀ t ∈ D_t,
      0 ≤ θ * fderiv ℝ H (tStar, tbStar) (t - tStar, 0) +
        κ * ∫ ξ in S_set,
          smoothPosPart ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) * (t - tStar) ξ ∂μ) ∧
    (∀ tb ∈ D_tb,
      0 ≤ θ * fderiv ℝ H (tStar, tbStar) (0, tb - tbStar) +
        κ * ∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ) :=
  ⟨optimality_z hq hSfin hζ hδ hZ_conv hdiff hzStar htStar htbStar hf₀ hnn hmin,
   optimality_gamma hSfin hζ hδ hκ hdiff hzStar htStar htbStar hf₀ hnn hmin,
   optimality_t hSfin hζ hδ hDt_conv hdiff hzStar htStar htbStar hf₀ hnn hmin,
   optimality_tb hq hSfin hζ hδ hDtb_conv hdiff hzStar htStar htbStar hf₀ hnn hmin⟩

/-- Paper-domain specialization of Theorem 4.2 on
`D_t = T_ε ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}` and `D_tb = Tb_ε`. -/
theorem optimality_conditions_smoothedCorruptedRockafellian_paperDomains
    (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ) (hκ : κ ≠ 0)
    (hZ_conv : Convex ℝ Z_ad)
    (T_ε : Submodule ℝ (Lp ℝ q μ)) (Tb_ε : Submodule ℝ (Lp Ξ q' μ))
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V) : (
    let D_t := (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}
    let D_tb := (Tb_ε : Set (Lp Ξ q' μ))
    ∀ {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ},
      zStar ∈ Z_ad → tStar ∈ D_t → tbStar ∈ D_tb →
      (∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal)) →
      IsMinOn
        (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
        ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar)) →
      (∀ z ∈ Z_ad,
        0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
          κ * ∫ ξ in S_set,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
      ((∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
        1 / κ) ∧
      (∀ t ∈ D_t,
        0 ≤ θ * fderiv ℝ H (tStar, tbStar) (t - tStar, 0) +
          κ * ∫ ξ in S_set,
            smoothPosPart ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) * (t - tStar) ξ ∂μ) ∧
      (∀ tb ∈ D_tb,
        0 ≤ θ * fderiv ℝ H (tStar, tbStar) (0, tb - tbStar) +
          κ * ∫ ξ in S_set,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ)) :=
  by
  intro D_t D_tb zStar γStar tStar tbStar hzStar htStar htbStar hf₀ hmin
  exact optimality_conditions_smoothedCorruptedRockafellian hq hSfin hζ hδ hκ hZ_conv
    (convex_inter_preimage_add_left T_ε (convex_probDensityLpSubSet hSfin) ρ_ε)
    Tb_ε.convex hdiff hzStar htStar htbStar hf₀
    (fun _ ht ↦ ae_restrict_of_ae (mem_probDensityLpSubSet_iff.mp ht.2).1) hmin

/-- Paper-domain specialization of Theorem 4.2 on
`D_t = T_ε ∩ {t | ρ_ε + t ∈ probDensitySet μ q}` and `D_tb = Tb_ε`. -/
theorem optimality_conditions_smoothedCorruptedRockafellian_paperP
    (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ) (hκ : κ ≠ 0)
    (hZ_conv : Convex ℝ Z_ad)
    (T_ε : Submodule ℝ (Lp ℝ q μ)) (Tb_ε : Submodule ℝ (Lp Ξ q' μ))
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V) : (
    let D_t := (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensitySet μ q}
    let D_tb := (Tb_ε : Set (Lp Ξ q' μ))
    ∀ {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ},
      zStar ∈ Z_ad → tStar ∈ D_t → tbStar ∈ D_tb →
      (∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal)) →
      IsMinOn
        (smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
        ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar)) →
      (∀ z ∈ Z_ad,
        0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
          κ * ∫ ξ in S_set,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
      ((∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
        1 / κ) ∧
      (∀ t ∈ D_t,
        0 ≤ θ * fderiv ℝ H (tStar, tbStar) (t - tStar, 0) +
          κ * ∫ ξ in S_set,
            smoothPosPart ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) * (t - tStar) ξ ∂μ) ∧
      (∀ tb ∈ D_tb,
        0 ≤ θ * fderiv ℝ H (tStar, tbStar) (0, tb - tbStar) +
          κ * ∫ ξ in S_set,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ)) :=
  by
  intro D_t D_tb zStar γStar tStar tbStar hzStar htStar htbStar hf₀ hmin
  exact optimality_conditions_smoothedCorruptedRockafellian hq hSfin hζ hδ hκ hZ_conv
    (convex_inter_preimage_add_left T_ε convex_probDensitySet ρ_ε)
    Tb_ε.convex hdiff hzStar htStar htbStar hf₀
    (fun _ ht ↦ ae_restrict_of_ae (mem_probDensitySet_iff.mp ht.2).1) hmin

end RockafellianOptimality

end OptimalityConditions

/-! ### Concrete Hilbert penalty and continuous linear operator non-vacuity witnesses -/

section NonVacuity

/-- On `Lp ℝ 2 μ × Lp Ξ 2 μ` for a real inner product space `Ξ`, `(t, tb) ↦ ‖t‖ ^ 2 + ‖tb‖ ^ 2`
is Fréchet differentiable everywhere. -/
theorem differentiable_norm_sq_prod_lp {Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [InnerProductSpace ℝ Ξ] (μ : Measure Ξ) :
    Differentiable ℝ (fun p : Lp ℝ 2 μ × Lp Ξ 2 μ ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
  (differentiable_fst.norm_sq ℝ).add (differentiable_snd.norm_sq ℝ)

/-- Non-vacuity and operator-model instantiation of `DifferentiabilityAssump`: on any finite
measure space `(Ξ, μ)` and any Banach spaces `Ξ, Z, U`, a continuous linear solution map
`s ξ z = A ξ + B z`, continuous linear quantity of interest `L`, differentiable penalty `H`, and
control cost `f₀` differentiable on an open set `V ⊇ Z_ad` satisfy
`DifferentiabilityAssump`. -/
theorem differentiabilityAssump_of_clm {Ξ Z U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (μ : Measure Ξ) [IsFiniteMeasure μ] (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : Differentiable ℝ H)
    {f₀ : Z → ℝ} {Z_ad V : Set Z} (hV : IsOpen V) (hsub : Z_ad ⊆ V)
    (hf₀ : DifferentiableOn ℝ f₀ V)
    (A : Ξ →L[ℝ] U) (B : Z →L[ℝ] U) (L : U →L[ℝ] ℝ) (η_ε : Lp Ξ q' μ) :
    DifferentiabilityAssump μ q q' q' H f₀ L (fun ξ z ↦ A ξ + B z) η_ε Z_ad V := by
  have hmem_s : ∀ (ω : Lp Ξ q' μ) (z : Z), MemLp (fun ξ ↦ A (ω ξ) + B z) q' μ := fun ω z ↦
    ((Lp.memLp (A.compLp ω)).ae_eq (A.coeFn_compLp' ω)).add (memLp_const (B z))
  have hstate_eq : ∀ (ω : Lp Ξ q' μ) (z : Z), stateLp μ q' (fun ξ ↦ A (ω ξ) + B z) =
      A.compLpL q' μ ω + ((Lp.constL q' μ ℝ).comp B) z := fun ω z ↦ by
    refine Lp.ext ?_
    filter_upwards [stateLp_ae_eq (hmem_s ω z),
      Lp.coeFn_add (A.compLpL q' μ ω) (((Lp.constL q' μ ℝ).comp B) z),
      A.coeFn_compLpL (p := q') (μ := μ) ω, Lp.coeFn_const q' μ (B z)] with ξ e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, e3]
    exact congrArg (A (ω ξ) + ·) e4.symm
  have hmem_g : ∀ u : Lp U q' μ, MemLp (fun ξ ↦ L (u ξ)) q' μ := fun u ↦
    (Lp.memLp (L.compLp u)).ae_eq (L.coeFn_compLp' u)
  have hqoi_eq : qoiLp μ (p := q') q' L = L.compLpL q' μ := by
    ext1 u
    exact Lp.ext ((qoiLp_ae_eq (hmem_g u)).trans (L.coeFn_compLpL (p := q') (μ := μ) u).symm)
  refine
    { diff_H := hH
      memLp_s := fun tb {z} _ ↦ hmem_s (η_ε + tb) z
      open_V := hV
      subset_V := hsub
      diffOn_f₀ := hf₀
      diff_s_tb := fun tb {z} _ ↦ by
        have hfun : (fun tb' ↦ stateLp μ q' (fun ξ ↦ A ((η_ε + tb') ξ) + B z)) =
            fun tb' ↦ (A.compLpL q' μ η_ε + ((Lp.constL q' μ ℝ).comp B) z) +
              A.compLpL q' μ tb' :=
          funext fun tb' ↦ by rw [hstate_eq (η_ε + tb') z, map_add]; abel
        rw [hfun]; exact (A.compLpL q' μ).differentiableAt.const_add _
      diff_s_z := fun tb {z} _ ↦ by
        have hfun : (fun z' ↦ stateLp μ q' (fun ξ ↦ A ((η_ε + tb) ξ) + B z')) =
            fun z' ↦ A.compLpL q' μ (η_ε + tb) + ((Lp.constL q' μ ℝ).comp B) z' :=
          funext (hstate_eq (η_ε + tb))
        rw [hfun]; exact ((Lp.constL q' μ ℝ).comp B).differentiableAt.const_add _
      memLp_g := hmem_g
      diff_g := by rw [hqoi_eq]; exact (L.compLpL q' μ).differentiable }

/-- On a finite measure `μ` supported on a finite set `S` where each atom `x ∈ S` has measure at
least `m₀ > 0`, every `f : Lp E p μ` (`1 ≤ p < ∞`) satisfies an `L^∞` bound `‖f ξ‖ ≤ C * ‖f‖`
`μ`-almost everywhere. -/
theorem linf_bound_of_discrete_support {Ξ E : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [NormedAddCommGroup E]
    (μ : Measure Ξ) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (S : Finset Ξ) (hSc : μ (S : Set Ξ)ᶜ = 0)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hμ_min : ∀ x ∈ S, m₀ ≤ (μ {x}).toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp E p μ, ∀ᵐ ξ ∂μ, ‖f ξ‖ ≤ C * ‖f‖ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ⟨m₀ ^ (-(1 / p.toReal)), Real.rpow_nonneg hm₀.le _, fun f ↦ ?_⟩
  have hae_mem : ∀ᵐ ξ ∂μ, ξ ∈ (S : Set Ξ) := ae_iff.mpr hSc
  filter_upwards [hae_mem] with x hx
  have hle_lint : μ {x} * ‖f x‖ₑ ^ p.toReal ≤ (eLpNorm (f : Ξ → E) p μ) ^ p.toReal := by
    calc μ {x} * ‖f x‖ₑ ^ p.toReal
        = ∫⁻ _ in ({x} : Set Ξ), ‖f x‖ₑ ^ p.toReal ∂μ := by
            rw [setLIntegral_const, mul_comm]
      _ = ∫⁻ ξ in ({x} : Set Ξ), ‖f ξ‖ₑ ^ p.toReal ∂μ :=
            setLIntegral_congr_fun (measurableSet_singleton x)
              fun ξ hξ ↦ by rw [mem_singleton_iff.mp hξ]
      _ ≤ ∫⁻ ξ, ‖f ξ‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
      _ = (eLpNorm (f : Ξ → E) p μ) ^ p.toReal := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f),
              ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hle_real : (μ {x}).toReal * ‖f x‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
    have hmul_ne : μ {x} * ‖f x‖ₑ ^ p.toReal ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top μ _)
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_ne_top)
    have hnorm_ne : (eLpNorm (f : Ξ → E) p μ) ^ p.toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le (Lp.memLp f).eLpNorm_ne_top
    have hmono := ENNReal.toReal_mono hnorm_ne hle_lint
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, toReal_eNorm,
      ← Lp.norm_def] at hmono
  have hm₀_mul : m₀ * ‖f x‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal :=
    (mul_le_mul_of_nonneg_right (hμ_min x hx) (Real.rpow_nonneg (norm_nonneg _) _)).trans hle_real
  have hpow_le : ‖f x‖ ^ p.toReal ≤ (m₀ ^ (-(1 / p.toReal)) * ‖f‖) ^ p.toReal := by
    rw [Real.mul_rpow (Real.rpow_nonneg hm₀.le _) (norm_nonneg _),
      ← Real.rpow_mul hm₀.le, neg_mul, one_div_mul_cancel hp_pos.ne', Real.rpow_neg_one]
    exact (le_inv_mul_iff₀ hm₀).mpr hm₀_mul
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hm₀.le _) (norm_nonneg _)) hp_pos).mp hpow_le

/-- Whenever every `u : Lp ℝ p μ` satisfies a uniform `L^∞` bound `|u ξ| ≤ C * ‖u‖` a.e. `[μ]`
on a finite measure space `(Ξ, μ)`, the quadratic quantity-of-interest Nemytskii operator
`qoiLp μ (p := p) q' (fun x ↦ x ^ 2)` maps into `L^{q'}(μ)` and is Fréchet differentiable
everywhere on `Lp ℝ p μ`. -/
theorem differentiable_qoiLp_sq_of_linf_bound {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsFiniteMeasure μ] (p q' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q')]
    (hlinf : ∃ C : ℝ, ∀ f : Lp ℝ p μ, ∀ᵐ ξ ∂μ, |f ξ| ≤ C * ‖f‖) :
    (∀ u : Lp ℝ p μ, MemLp (fun ξ ↦ (u ξ) ^ 2) q' μ) ∧
      Differentiable ℝ (qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2)) := by
  rcases hlinf with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ f : Lp ℝ p μ, ∀ᵐ ξ ∂μ, |f ξ| ≤ C * ‖f‖ := fun f ↦
    (hC₀ f).mono fun _ hξ ↦ hξ.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _))
  have hmem : ∀ u : Lp ℝ p μ, MemLp (fun ξ ↦ (u ξ) ^ 2) q' μ := fun u ↦ by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable u).pow 2) ((C * ‖u‖) ^ 2) ?_
    filter_upwards [hC u] with ξ hξ
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
  refine ⟨hmem, fun u ↦ ?_⟩
  let M : ℝ := ((μ univ) ^ (q'.toReal)⁻¹).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hμ_pow_ne : μ univ ^ (q'.toReal)⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
  have hnorm_of_bound : ∀ {f : Ξ → ℝ} {B : ℝ} (hB : 0 ≤ B)
      (hfm : MemLp f q' μ) (hfb : ∀ᵐ ξ ∂μ, ‖f ξ‖ ≤ B),
      ‖hfm.toLp f‖ ≤ M * B := fun {f} {B} hB hfm hfb ↦ by
    rw [Lp.norm_toLp]
    have h1 : eLpNorm f q' μ ≤ μ univ ^ (q'.toReal)⁻¹ * ENNReal.ofReal B :=
      eLpNorm_le_of_ae_bound hfm.aestronglyMeasurable hfb
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hμ_pow_ne ENNReal.ofReal_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at h2
  have hmem_mul : ∀ h : Lp ℝ p μ, MemLp (fun ξ ↦ 2 * u ξ * h ξ) q' μ := fun h ↦ by
    refine MemLp.of_bound (((Lp.aestronglyMeasurable u).const_mul 2).mul
        (Lp.aestronglyMeasurable h)) (2 * C ^ 2 * ‖u‖ * ‖h‖) ?_
    filter_upwards [hC u, hC h] with ξ hu hh
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |u ξ| * |h ξ| ≤ 2 * (C * ‖u‖) * (C * ‖h‖) := by gcongr
      _ = 2 * C ^ 2 * ‖u‖ * ‖h‖ := by ring
  let D : Lp ℝ p μ →L[ℝ] Lp ℝ q' μ :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ (hmem_mul h).toLp (fun ξ ↦ 2 * u ξ * h ξ)
        map_add' := fun h₁ h₂ ↦ by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_add h₁ h₂] with ξ hξ
          simp only [Pi.add_apply, hξ]
          ring
        map_smul' := fun c h ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_smul c h] with ξ hξ
          simp only [Pi.smul_apply, smul_eq_mul, hξ]
          ring }
      (M * (2 * C ^ 2 * ‖u‖))
      fun h ↦ by
        have hB : 0 ≤ 2 * C ^ 2 * ‖u‖ * ‖h‖ := by positivity
        have hbd : ∀ᵐ ξ ∂μ, ‖2 * u ξ * h ξ‖ ≤ 2 * C ^ 2 * ‖u‖ * ‖h‖ := by
          filter_upwards [hC u, hC h] with ξ hu hh
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |u ξ| * |h ξ| ≤ 2 * (C * ‖u‖) * (C * ‖h‖) := by gcongr
            _ = 2 * C ^ 2 * ‖u‖ * ‖h‖ := by ring
        calc ‖(hmem_mul h).toLp (fun ξ ↦ 2 * u ξ * h ξ)‖
            ≤ M * (2 * C ^ 2 * ‖u‖ * ‖h‖) := hnorm_of_bound hB (hmem_mul h) hbd
          _ = M * (2 * C ^ 2 * ‖u‖) * ‖h‖ := by ring
  refine ⟨D, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hK_pos : 0 < M * C ^ 2 + 1 := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (M * C ^ 2 + 1), div_pos hc hK_pos, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hrem_mem : MemLp (fun ξ ↦ (h ξ) ^ 2) q' μ := hmem h
  have hrem_eq : qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) (u + h) -
      qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) u - D h =
      hrem_mem.toLp (fun ξ ↦ (h ξ) ^ 2) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub
        (qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) (u + h) -
          qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) u) (D h),
      Lp.coeFn_sub (qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) (u + h))
        (qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) u),
      qoiLp_ae_eq (g := fun x : ℝ ↦ x ^ 2) (hmem (u + h)),
      qoiLp_ae_eq (g := fun x : ℝ ↦ x ^ 2) (hmem u),
      MemLp.coeFn_toLp (hmem_mul h), Lp.coeFn_add u h, MemLp.coeFn_toLp hrem_mem]
      with ξ h1 h2 h3 h4 h5 h6 h7
    change _ = (hrem_mem.toLp (fun ξ ↦ (h ξ) ^ 2) : Ξ → ℝ) ξ
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h7]
    have hD : (D h : Ξ → ℝ) ξ = 2 * u ξ * h ξ := h5
    rw [hD, h6, Pi.add_apply]
    ring
  have hrem_bd : ∀ᵐ ξ ∂μ, ‖(h ξ) ^ 2‖ ≤ C ^ 2 * ‖h‖ ^ 2 := by
    filter_upwards [hC h] with ξ hξ
    rw [Real.norm_eq_abs, abs_pow]
    calc |h ξ| ^ 2 ≤ (C * ‖h‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hξ 2
      _ = C ^ 2 * ‖h‖ ^ 2 := by ring
  have hrem_norm : ‖qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) (u + h) -
      qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) u - D h‖ ≤ M * (C ^ 2 * ‖h‖ ^ 2) := by
    rw [hrem_eq]
    exact hnorm_of_bound (by positivity) hrem_mem hrem_bd
  have hstep : M * (C ^ 2 * ‖h‖ ^ 2) ≤ (M * C ^ 2 + 1) * ‖h‖ * ‖h‖ := by
    have h1 : M * C ^ 2 ≤ M * C ^ 2 + 1 := by linarith
    calc M * (C ^ 2 * ‖h‖ ^ 2) = (M * C ^ 2) * ‖h‖ * ‖h‖ := by ring
      _ ≤ (M * C ^ 2 + 1) * ‖h‖ * ‖h‖ := by gcongr
  have hstep2 : (M * C ^ 2 + 1) * ‖h‖ ≤ c :=
    (mul_le_mul_of_nonneg_left hh.le hK_pos.le).trans_eq (mul_div_cancel₀ c hK_pos.ne')
  calc ‖qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) (u + h) -
        qoiLp μ (p := p) q' (fun x : ℝ ↦ x ^ 2) u - D h‖
      ≤ (M * C ^ 2 + 1) * ‖h‖ * ‖h‖ := hrem_norm.trans hstep
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hstep2 (norm_nonneg _)
    _ = c * ‖id h‖ := rfl

/-- Instantiation of `DifferentiabilityAssump` for the quadratic quantity of interest
`g u = u ^ 2` and affine state map `s ξ z = A ξ + B z` whenever `Lp ℝ q' μ` satisfies a uniform
`L^∞` bound `|f ξ| ≤ C * ‖f‖` a.e. `[μ]`. -/
theorem differentiabilityAssump_sq_of_clm_of_linf_bound {Ξ Z : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (μ : Measure Ξ) [IsFiniteMeasure μ] (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hlinf : ∃ C : ℝ, ∀ f : Lp ℝ q' μ, ∀ᵐ ξ ∂μ, |f ξ| ≤ C * ‖f‖)
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : Differentiable ℝ H)
    {f₀ : Z → ℝ} {Z_ad V : Set Z} (hV : IsOpen V) (hsub : Z_ad ⊆ V)
    (hf₀ : DifferentiableOn ℝ f₀ V)
    (A : Ξ →L[ℝ] ℝ) (B : Z →L[ℝ] ℝ) (η_ε : Lp Ξ q' μ) :
    DifferentiabilityAssump μ q q' q' H f₀ (fun u : ℝ ↦ u ^ 2)
      (fun ξ z ↦ A ξ + B z) η_ε Z_ad V := by
  have hclm := differentiabilityAssump_of_clm μ q q' hH hV hsub hf₀ A B
    (ContinuousLinearMap.id ℝ ℝ) η_ε
  obtain ⟨hmem_sq, hdiff_sq⟩ := differentiable_qoiLp_sq_of_linf_bound μ q' q' hlinf
  exact
    { diff_H := hH
      memLp_s := hclm.memLp_s
      open_V := hV
      subset_V := hsub
      diffOn_f₀ := hf₀
      diff_s_tb := hclm.diff_s_tb
      diff_s_z := hclm.diff_s_z
      memLp_g := hmem_sq
      diff_g := hdiff_sq }

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness combining Theorem 4.1
(`exists_minimizer_smoothedCorruptedRockafellian_of_isBounded`) and Theorem 4.2
(`optimality_conditions_smoothedCorruptedRockafellian_paperDomains`) on the 4-point probability
space `μ = (1 / 4) • (δ₀ + δ₁ + δ₂ + δ₃)` on `ℝ` with nonzero compact injective rank-one
operators `ιW, ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict univ)`, nontrivial enrichment submodules
`S_ρ` and `S_η`, `Z_ad = [-1, 1]`, `V = (-2, 2)`, `f₀ z = z ^ 2`, unified quadratic loss
`g u = u ^ 2`, `s ξ z = ξ + z`, and `H (t, tb) = ‖t‖ ^ 2 + ‖tb‖ ^ 2`. -/
theorem witness_optimality_conditions_smoothedCorruptedRockafellian : (
    let μ : Measure ℝ :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    let hS : MeasurableSet (univ : Set ℝ) := MeasurableSet.univ
    ∃ (ρ_ε idT η_ε : Lp ℝ 2 μ)
      (ιW : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict (univ : Set ℝ)))
      (ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict (univ : Set ℝ))),
      let S_ρ := densitySpanSubmodule μ 2 (univ : Set ℝ) ρ_ε
      let S_η := supportSpanSubmodule μ 2 (univ : Set ℝ) idT η_ε
      let T_ε := enrichedRange hS ιW S_ρ
      let Tb_ε := enrichedRange hS ιWb S_η
      let D_t := (T_ε : Set (Lp ℝ 2 μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 (univ : Set ℝ)}
      let D_tb := (Tb_ε : Set (Lp ℝ 2 μ))
      let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
      let V : Set ℝ := Ioo (-2 : ℝ) 2
      let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2
      let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
      let g : ℝ → ℝ := fun u ↦ u ^ 2
      let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
      let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
      IsCompactOperator ιW ∧ Function.Injective ιW ∧
      S_ρ ≠ ⊥ ∧ Disjoint (LinearMap.range ιW.toLinearMap) S_ρ ∧
      IsCompactOperator ιWb ∧ Function.Injective ιWb ∧
      S_η ≠ ⊥ ∧ Disjoint (LinearMap.range ιWb.toLinearMap) S_η ∧
      DifferentiabilityAssump μ 2 2 2 H f₀_real g s η_ε Z_ad V ∧
      (∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tStar ∈ D_t, ∃ tbStar ∈ D_tb,
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t tb : Lp ℝ 2 μ),
          smoothedCorruptedRockafellian μ 2 2 (univ : Set ℝ) chenMangasarianKernel 1 2 1
            f₀ g s ρ_ε η_ε H D_t D_tb ((zStar, γStar), (tStar, tbStar)) ≤
          smoothedCorruptedRockafellian μ 2 2 (univ : Set ℝ) chenMangasarianKernel 1 2 1
            f₀ g s ρ_ε η_ε H D_t D_tb ((z, γ), (t, tb))) ∧
      (∀ {zStar : ℝ} {γStar : ℝ} {tStar tbStar : Lp ℝ 2 μ},
        zStar ∈ Z_ad → tStar ∈ D_t → tbStar ∈ D_tb →
        IsMinOn
          (smoothedCorruptedRockafellian μ 2 2 (univ : Set ℝ) chenMangasarianKernel 1 2 1
            f₀ g s ρ_ε η_ε H D_t D_tb)
          ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar)) →
        (∀ z ∈ Z_ad,
          0 ≤ fderiv ℝ f₀_real zStar (z - zStar) +
            2 * ∫ ξ in (univ : Set ℝ),
              ((ρ_ε + tStar) ξ) *
                smoothingDeriv chenMangasarianKernel 1 (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateZ μ 2 s η_ε tbStar zStar)
                  (fderivQoi μ 2 2 g
                    (stateLp μ 2 (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
        ((∫ ξ in (univ : Set ℝ),
            ((ρ_ε + tStar) ξ) *
              smoothingDeriv chenMangasarianKernel 1 (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
          1 / 2) ∧
        (∀ t ∈ D_t,
          0 ≤ 1 * fderiv ℝ H (tStar, tbStar) (t - tStar, 0) +
            2 * ∫ ξ in (univ : Set ℝ),
              smoothPosPart chenMangasarianKernel 1 (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
                (t - tStar) ξ ∂μ) ∧
        (∀ tb ∈ D_tb,
          0 ≤ 1 * fderiv ℝ H (tStar, tbStar) (0, tb - tbStar) +
            2 * ∫ ξ in (univ : Set ℝ),
              ((ρ_ε + tStar) ξ) *
                smoothingDeriv chenMangasarianKernel 1 (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateTb μ 2 s η_ε tbStar zStar)
                  (fderivQoi μ 2 2 g
                    (stateLp μ 2 (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar))))
                  (tb - tbStar)) ξ ∂μ))) := by
  let μ : Measure ℝ :=
    (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
  have hμ_univ : μ univ = 1 := by
    simp only [μ, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    norm_num [one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  let S : Finset ℝ := {0, 1, 2, 3}
  have hSc : μ (S : Set ℝ)ᶜ = 0 := by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul]
    norm_num [S]
  have hμ_min : ∀ x ∈ S, (1 / 4 : ℝ) ≤ (μ {x}).toReal := fun x hx ↦ by
    have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simpa [S] using hx
    rcases hx' with rfl | rfl | rfl | rfl <;>
      · simp only [μ, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul]
        norm_num [ENNReal.toReal_div]
  obtain ⟨C_linf, -, hC_linf⟩ := linf_bound_of_discrete_support (E := ℝ) μ 2 (by norm_num) S hSc
    (by norm_num : (0 : ℝ) < 1 / 4) hμ_min
  let ρ_ε : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hρ_ae : (ρ_ε : ℝ → ℝ) =ᵐ[μ] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id 3 ?_
    have hae_mem : ∀ᵐ ξ ∂μ, ξ ∈ (S : Set ℝ) := ae_iff.mpr hSc
    filter_upwards [hae_mem] with ξ hξ
    have hx' : ξ = 0 ∨ ξ = 1 ∨ ξ = 2 ∨ ξ = 3 := by simpa [S] using hξ
    rcases hx' with rfl | rfl | rfl | rfl <;> norm_num
  let idT : Lp ℝ 2 μ := hid_mem.toLp id
  have hid_ae : (idT : ℝ → ℝ) =ᵐ[μ] id := MemLp.coeFn_toLp hid_mem
  let μ₁ : Measure ℝ := μ.restrict (univ : Set ℝ)
  have hμ₁_eq : μ₁ = μ := Measure.restrict_univ
  have : IsFiniteMeasure μ₁ := by rw [hμ₁_eq]; infer_instance
  let f_e₁ : ℝ → ℝ := fun ξ ↦
    if ξ = 0 then 1 else if ξ = 1 then -1 else if ξ = 2 then 1 else if ξ = 3 then -1 else 0
  let f_e₂ : ℝ → ℝ := fun ξ ↦
    if ξ = 0 then 1 else if ξ = 1 then -3 else if ξ = 2 then 3 else if ξ = 3 then -1 else 0
  have hf_e₁_meas : Measurable f_e₁ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const
        (Measurable.ite (measurableSet_singleton 2) measurable_const
          (Measurable.ite (measurableSet_singleton 3) measurable_const measurable_const)))
  have hf_e₂_meas : Measurable f_e₂ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const
        (Measurable.ite (measurableSet_singleton 2) measurable_const
          (Measurable.ite (measurableSet_singleton 3) measurable_const measurable_const)))
  have hf_e₁_mem : MemLp f_e₁ 2 μ₁ := by
    refine MemLp.of_bound hf_e₁_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f_e₁]
    split_ifs <;> norm_num
  have hf_e₂_mem : MemLp f_e₂ 2 μ₁ := by
    refine MemLp.of_bound hf_e₂_meas.aestronglyMeasurable 3 (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f_e₂]
    split_ifs <;> norm_num
  let e₁ : Lp ℝ 2 μ₁ := hf_e₁_mem.toLp f_e₁
  let e₂ : Lp ℝ 2 μ₁ := hf_e₂_mem.toLp f_e₂
  have he₁_ae : (e₁ : ℝ → ℝ) =ᵐ[μ₁] f_e₁ := MemLp.coeFn_toLp hf_e₁_mem
  have he₂_ae : (e₂ : ℝ → ℝ) =ᵐ[μ₁] f_e₂ := MemLp.coeFn_toLp hf_e₂_mem
  have hint_μ₁ : ∀ (f : ℝ → ℝ), Integrable f μ₁ →
      ∫ ξ, f ξ ∂μ₁ = (1 / 4 : ℝ) * (f 0 + f 1 + f 2 + f 3) := fun f hf ↦ by
    rw [hμ₁_eq] at hf ⊢
    have h1 : Integrable f (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 +
      Measure.dirac 3) :=
      (integrable_smul_measure (μ := Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 +
        Measure.dirac 3) (c := (1 / 4 : ℝ≥0∞)) (by norm_num) (by norm_num)).mp hf
    have h123 : Integrable f (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2) :=
      (integrable_add_measure.mp h1).1
    have h12 : Integrable f (Measure.dirac 0 + Measure.dirac 1) :=
      (integrable_add_measure.mp h123).1
    rw [integral_smul_measure,
      integral_add_measure h123 (integrable_add_measure.mp h1).2,
      integral_add_measure h12 (integrable_add_measure.mp h123).2,
      integral_add_measure (integrable_add_measure.mp h12).1
        (integrable_add_measure.mp h12).2,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_div]
  have he₁_int : ∫ ξ, e₁ ξ ∂μ₁ = 0 := by
    rw [integral_congr_ae he₁_ae,
      hint_μ₁ f_e₁ ((Lp.memLp e₁).integrable (by norm_num) |>.congr he₁_ae)]
    simp only [f_e₁]
    norm_num
  have he₂_int : ∫ ξ, e₂ ξ ∂μ₁ = 0 := by
    rw [integral_congr_ae he₂_ae,
      hint_μ₁ f_e₂ ((Lp.memLp e₂).integrable (by norm_num) |>.congr he₂_ae)]
    simp only [f_e₂]
    norm_num
  have he₂_int_id : ∫ ξ, e₂ ξ * ξ ∂μ₁ = 0 := by
    have hid_μ₁ : MemLp (id : ℝ → ℝ) 2 μ₁ := by rw [hμ₁_eq]; exact hid_mem
    have hprod_int : Integrable (fun ξ ↦ f_e₂ ξ * ξ) μ₁ :=
      ((Lp.memLp e₂).ae_eq he₂_ae).integrable_mul hid_μ₁
    have hae : (fun ξ ↦ e₂ ξ * ξ) =ᵐ[μ₁] fun ξ ↦ f_e₂ ξ * ξ :=
      he₂_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ]
    rw [integral_congr_ae hae, hint_μ₁ _ hprod_int]
    simp only [f_e₂]
    norm_num
  have hae_eval_zero : ∀ {g : ℝ → ℝ}, (∀ᵐ ξ ∂μ₁, g ξ = 0) → g 0 = 0 := fun {g} hg ↦ by
    have hlt : (0 : ℝ≥0∞) < μ₁ {0} := by
      rw [hμ₁_eq]
      simp only [μ, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul]
      norm_num
    by_contra hne
    have hsub : ({0} : Set ℝ) ⊆ {ξ | g ξ ≠ 0} := singleton_subset_iff.mpr hne
    exact hlt.not_ge ((measure_mono hsub).trans (le_of_eq (ae_iff.mp hg)))
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have h0' := hae_eval_zero ((he₁_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 μ₁)).mono
      fun ξ hξ ↦ hξ)
    simp [f_e₁] at h0'
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by
    have h0' := hae_eval_zero ((he₂_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 μ₁)).mono
      fun ξ hξ ↦ hξ)
    simp [f_e₂] at h0'
  let ιW : ℝ →L[ℝ] Lp ℝ 2 μ₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
  let ιWb : ℝ →L[ℝ] Lp ℝ 2 μ₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight e₂
  have hιW_comp : IsCompactOperator ιW :=
    (isCompactOperator_iff_image_closedBall_subset_compact ιW.toLinearMap zero_lt_one).mpr
      ⟨ιW '' Metric.closedBall (0 : ℝ) 1,
        (isCompact_closedBall (0 : ℝ) 1).image ιW.continuous, subset_rfl⟩
  have hιWb_comp : IsCompactOperator ιWb :=
    (isCompactOperator_iff_image_closedBall_subset_compact ιWb.toLinearMap zero_lt_one).mpr
      ⟨ιWb '' Metric.closedBall (0 : ℝ) 1,
        (isCompact_closedBall (0 : ℝ) 1).image ιWb.continuous, subset_rfl⟩
  have hιW_inj : Function.Injective ιW := fun c₁ c₂ h ↦ by
    have hs : (c₁ - c₂) • e₁ = 0 := by
      simpa [ιW, sub_smul] using sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right he₁_ne)
  have hιWb_inj : Function.Injective ιWb := fun c₁ c₂ h ↦ by
    have hs : (c₁ - c₂) • e₂ = 0 := by
      simpa [ιWb, sub_smul] using sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right he₂_ne)
  let S_ρ := densitySpanSubmodule μ 2 (univ : Set ℝ) ρ_ε
  let S_η := supportSpanSubmodule μ 2 (univ : Set ℝ) idT ρ_ε
  have hS_ρ_ne : S_ρ ≠ ⊥ := by
    intro hbot
    have hmem : LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε ∈
        (⊥ : Submodule ℝ (Lp ℝ 2 μ₁)) := by
      have hmem' : LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε ∈ S_ρ := by
        dsimp only [S_ρ]; rw [densitySpanSubmodule_def]; exact Submodule.subset_span rfl
      rwa [← hbot]
    rw [Submodule.mem_bot] at hmem
    have hae0 : ∀ᵐ ξ ∂μ₁, (1 : ℝ) = 0 := by
      filter_upwards [ae_restrict_of_ae hρ_ae, LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) ρ_ε,
        hmem ▸ Lp.coeFn_zero ℝ 2 μ₁] with ξ h1 h2 h3
      exact h1.symm.trans (h2.symm.trans h3)
    have h0' := hae_eval_zero (g := fun _ : ℝ ↦ (1 : ℝ)) hae0
    norm_num at h0'
  have hS_η_ne : S_η ≠ ⊥ := by
    intro hbot
    have hmem : LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε ∈
        (⊥ : Submodule ℝ (Lp ℝ 2 μ₁)) := by
      have hmem' : LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε ∈ S_η := by
        dsimp only [S_η]; rw [supportSpanSubmodule_def]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      rwa [← hbot]
    rw [Submodule.mem_bot] at hmem
    have hae0 : ∀ᵐ ξ ∂μ₁, (1 : ℝ) = 0 := by
      filter_upwards [ae_restrict_of_ae hρ_ae, LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) ρ_ε,
        hmem ▸ Lp.coeFn_zero ℝ 2 μ₁] with ξ h1 h2 h3
      exact h1.symm.trans (h2.symm.trans h3)
    have h0' := hae_eval_zero (g := fun _ : ℝ ↦ (1 : ℝ)) hae0
    norm_num at h0'
  have hdisj_W : Disjoint (LinearMap.range ιW.toLinearMap) S_ρ := by
    rw [Submodule.disjoint_def]
    rintro x ⟨c, rfl⟩ hxS
    have hker : S_ρ ≤ LinearMap.ker (innerSL ℝ e₁).toLinearMap := by
      dsimp only [S_ρ]
      rw [densitySpanSubmodule_def]
      refine Submodule.span_le.mpr (singleton_subset_iff.mpr ?_)
      change inner ℝ e₁ (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε) = 0
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun ξ ↦ inner ℝ (e₁ ξ) ((LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε) ξ))
          =ᵐ[μ₁] fun ξ ↦ e₁ ξ := by
        filter_upwards [LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) ρ_ε,
          ae_restrict_of_ae hρ_ae] with ξ h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul]
      rw [integral_congr_ae hae, he₁_int]
    have hinner0 : inner ℝ e₁ (ιW c) = 0 := hker hxS
    have hinner_eq : inner ℝ e₁ (ιW c) = c * ‖e₁‖ ^ 2 := by
      change inner ℝ e₁ (c • e₁) = c * ‖e₁‖ ^ 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp (hinner_eq.symm.trans hinner0) with rfl | hn
      · rfl
      · exact False.elim (he₁_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hn)))
    change (c • e₁ : Lp ℝ 2 μ₁) = 0
    rw [hc0, zero_smul]
  have hdisj_Wb : Disjoint (LinearMap.range ιWb.toLinearMap) S_η := by
    rw [Submodule.disjoint_def]
    rintro x ⟨c, rfl⟩ hxS
    have hker : S_η ≤ LinearMap.ker (innerSL ℝ e₂).toLinearMap := by
      dsimp only [S_η]
      rw [supportSpanSubmodule_def]
      refine Submodule.span_le.mpr ?_
      rintro y (rfl | hy)
      · change inner ℝ e₂ (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) idT) = 0
        rw [MeasureTheory.L2.inner_def]
        have hae : (fun ξ ↦ inner ℝ (e₂ ξ) ((LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) idT) ξ))
            =ᵐ[μ₁] fun ξ ↦ e₂ ξ * ξ := by
          filter_upwards [LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) idT,
            ae_restrict_of_ae hid_ae] with ξ h1 h2
          rw [h1, h2, id_eq, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [integral_congr_ae hae, he₂_int_id]
      · rw [mem_singleton_iff] at hy
        subst hy
        change inner ℝ e₂ (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε) = 0
        rw [MeasureTheory.L2.inner_def]
        have hae : (fun ξ ↦ inner ℝ (e₂ ξ) ((LpToLpRestrictCLM ℝ ℝ ℝ μ 2 (univ : Set ℝ) ρ_ε) ξ))
            =ᵐ[μ₁] fun ξ ↦ e₂ ξ := by
          filter_upwards [LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) ρ_ε,
            ae_restrict_of_ae hρ_ae] with ξ h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul]
        rw [integral_congr_ae hae, he₂_int]
    have hinner0 : inner ℝ e₂ (ιWb c) = 0 := hker hxS
    have hinner_eq : inner ℝ e₂ (ιWb c) = c * ‖e₂‖ ^ 2 := by
      change inner ℝ e₂ (c • e₂) = c * ‖e₂‖ ^ 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp (hinner_eq.symm.trans hinner0) with rfl | hn
      · rfl
      · exact False.elim (he₂_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hn)))
    change (c • e₂ : Lp ℝ 2 μ₁) = 0
    rw [hc0, zero_smul]
  let L_pair := (enrichedEmbedCLM MeasurableSet.univ ιW S_ρ).prodMap
    (enrichedEmbedCLM MeasurableSet.univ ιWb S_η)
  have hL_inj : Function.Injective L_pair :=
    (injective_enrichedEmbedCLM MeasurableSet.univ hιW_inj hdisj_W).prodMap
      (injective_enrichedEmbedCLM MeasurableSet.univ hιWb_inj hdisj_Wb)
  let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  have hH_pen : PenaltyAssump H := penaltyAssump_norm_sq.add_prod penaltyAssump_norm_sq
  have hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
      (ℝ × S_ρ × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) ×
        (ℝ × S_η × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) ↦ (H (L_pair w) : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun w u hu ↦
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_pen.weakLsc
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ by
          simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (φ.comp L_pair))
  have hcompl_sub : ∀ g : Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ), g = 0 := fun g ↦ by
    refine Lp.ext ?_
    exact ae_iff.mpr (by simp)
  have : Subsingleton (Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) :=
    ⟨fun a b ↦ (hcompl_sub a).trans (hcompl_sub b).symm⟩
  have : FiniteDimensional ℝ (LinearMap.range L_pair.toLinearMap) :=
    (LinearEquiv.ofInjective L_pair.toLinearMap hL_inj).finiteDimensional
  obtain ⟨C, hC_pos, hC⟩ :=
    ((LinearEquiv.ofInjective L_pair.toLinearMap hL_inj).symm.toLinearMap.toContinuousLinearMap
      ).bound
  have hH_coerc : TauCeti.IsNormCoercive (fun w :
      (ℝ × S_ρ × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) ×
        (ℝ × S_η × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) ↦ (H (L_pair w) : EReal)) := by
    rw [TauCeti.isNormCoercive_iff]
    intro t
    obtain ⟨R, hR⟩ :=
      isBounded_iff_forall_norm_le.mp (TauCeti.isNormCoercive_iff.mp hH_pen.coercive t)
    refine isBounded_iff_forall_norm_le.mpr ⟨C * R, fun w hw ↦ ?_⟩
    have hw_eq : w = (LinearEquiv.ofInjective L_pair.toLinearMap hL_inj).symm
        ⟨L_pair w, LinearMap.mem_range_self L_pair.toLinearMap w⟩ :=
      ((LinearEquiv.ofInjective L_pair.toLinearMap hL_inj).symm_apply_apply w).symm
    calc ‖w‖ = ‖(LinearEquiv.ofInjective L_pair.toLinearMap hL_inj).symm
          ⟨L_pair w, LinearMap.mem_range_self L_pair.toLinearMap w⟩‖ := congrArg norm hw_eq
      _ ≤ C * ‖(⟨L_pair w, LinearMap.mem_range_self L_pair.toLinearMap w⟩ :
            LinearMap.range L_pair.toLinearMap)‖ := hC _
      _ = C * ‖L_pair w‖ := rfl
      _ ≤ C * R := mul_le_mul_of_nonneg_left (hR (L_pair w) hw) hC_pos.le
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
  let V : Set ℝ := Ioo (-2 : ℝ) 2
  let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2
  let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  have hdiff : DifferentiabilityAssump μ 2 2 2 H f₀_real g s ρ_ε Z_ad V := by
    have hH_diff : Differentiable ℝ H := differentiable_norm_sq_prod_lp μ
    simpa [s, g] using differentiabilityAssump_sq_of_clm_of_linf_bound μ 2 2
      ⟨C_linf, hC_linf⟩ hH_diff isOpen_Ioo (Icc_subset_Ioo (by norm_num) (by norm_num))
      (differentiable_pow 2).differentiableOn
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) ρ_ε
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun z ↦ measurable_id.add_const z
      weak_tendsto := fun hξ hz ↦
        tendsto_toWeakSpace_real_iff.mpr (hξ.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr
        ⟨fun z ↦ EReal.coe_ne_bot (f₀_real z), 0, EReal.coe_ne_top (f₀_real 0)⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦
        ((EReal.tendsto_coe.mpr
          ((continuous_pow 2).continuousAt.tendsto.comp
            (tendsto_toWeakSpace_real_iff.mp hu))).liminf_eq).ge
      weakLsc_g := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun u v hv ↦
        ((EReal.tendsto_coe.mpr
          ((continuous_pow 2).continuousAt.tendsto.comp
            (tendsto_toWeakSpace_real_iff.mp hv))).liminf_eq).ge }
  have hρ_mem : ρ_ε ∈ probDensityLpSubSet μ 2 (univ : Set ℝ) := by
    refine mem_probDensityLpSubSet_iff.mpr ⟨?_, ae_iff.mpr (by simp), ?_⟩
    · filter_upwards [hρ_ae] with ξ hξ; rw [hξ]; exact zero_le_one
    · rw [Measure.restrict_univ, integral_congr_ae hρ_ae, integral_const, Measure.real, hμ_univ]
      norm_num
  have hexist := exists_minimizer_smoothedCorruptedRockafellian_of_isBounded (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    MeasurableSet.univ (hμ_univ ▸ ENNReal.one_lt_top)
    smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (1 : ℝ) < 2) zero_lt_one
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc (-1) 1) (Metric.isBounded_Icc (-1) 1)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    hs hfg ⟨0, fun u ↦ sq_nonneg u⟩ hρ_mem ρ_ε hιW_comp S_ρ hιWb_comp S_η
    (fun w ↦ hH_pen.nonneg (L_pair w)) hH_lsc hH_coerc
  exact ⟨ρ_ε, idT, ρ_ε, ιW, ιWb, hιW_comp, hιW_inj, hS_ρ_ne, hdisj_W, hιWb_comp, hιWb_inj,
    hS_η_ne, hdisj_Wb, hdiff, hexist, fun {zStar γStar tStar tbStar} hzStar htStar htbStar hmin ↦
      optimality_conditions_smoothedCorruptedRockafellian_paperDomains
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hμ_univ ▸ ENNReal.one_lt_top)
        smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (2 : ℝ) ≠ 0)
        (convex_Icc (-1) 1) (enrichedRange MeasurableSet.univ ιW S_ρ)
        (enrichedRange MeasurableSet.univ ιWb S_η) hdiff
        hzStar htStar htbStar (fun _ _ ↦ rfl) hmin⟩

end NonVacuity

end Papers.arxiv_2604_00226

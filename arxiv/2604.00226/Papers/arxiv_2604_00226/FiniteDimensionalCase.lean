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

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.ConstrainedRockafellians
public import Papers.arxiv_2604_00226.CorruptedCalculus
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.FiniteDimensionalLp
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Papers.arxiv_2604_00226.CorruptedExistence
import Papers.arxiv_2604_00226.CorruptedObjective
import Papers.arxiv_2604_00226.CorruptedOptimality
import Papers.arxiv_2604_00226.WeakStrongGamma

/-!
# Section 5.1: Finite-Dimensional Underlying Measure Space of Finite Measure

This module formalizes the Section 5.1 specializations of Antil, Bustos, Carney, and Venegas
(`arXiv:2604.00226v2`, `Preprint.tex`, Section 5.1), building on the
`S_set = univ` space simplifications and finite-dimensional `L^r` embeddings in
`Papers.«arxiv-2604.00226».FiniteDimensionalLp`: existence of minimizers for `φ_ε^δ`
(`Proposition 4.1`), existence of minimizers for `Φ_ε^δ` (`Theorem 4.1`), first-order optimality
conditions (`Theorem 4.2`), and weak-strong `Γ`-convergence (`Theorem 4.3`).

## Main declarations

* `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedRockafellian_finiteDim`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedCorruptedRockafellian_finiteDim`,
  `Papers.«arxiv-2604.00226».\
optimality_conditions_smoothedCorruptedRockafellian_finiteDim_paperDomains`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian_finiteDim`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian_finiteDim_paperDomains`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_finiteDim_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_finiteDim_of_coercive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_finiteDim`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.1: existence of minimizers for `φ_ε^δ`
  (`Preprint.tex`, lines 1727–1731, Proposition 4.1) and specialization of Theorems 4.1, 4.2,
  and 4.3.

## Source notes

* In `arXiv:2604.00226v2`, Section 5.1 (`Preprint.tex`, lines 1720–1757) inherits the paper's
  `P` domain (`probDensitySet`, requiring `MemLp ⊤`), which is not closed in `L^q`
  (`PerturbationSpaces.not_isClosed_probDensitySet_Icc`); accordingly,
  `exists_minimizer_smoothedCorruptedRockafellian_finiteDim` uses the closed convex `L^q`
  relaxation `probDensityLpSet` (`P_q`), while
  `weakStrongGamma_smoothedCorruptedRockafellian_finiteDim` retains general admissible sets `D_t`
  (including `P` when `ρ ∈ P ∩ T_n` as in Theorem 4.3).
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Specialization of Theorems 4.1, 4.2, and 4.3 to Section 5.1 -/

section Section51Specializations

variable {Ξ Z U W : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [MeasurableSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma surjective_inclusionInDoubleDual_pi {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (ι → E)) := by
  classical
  intro Φ
  let u : ι → E := fun i ↦
    (hE (Φ.comp ((ContinuousLinearMap.compL ℝ (ι → E) E ℝ).flip
      (ContinuousLinearMap.proj i)))).choose
  refine ⟨u, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hφ : φ = ∑ i : ι, (φ.comp (ContinuousLinearMap.single ℝ (fun _ ↦ E) i)).comp
      (ContinuousLinearMap.proj i) := ContinuousLinearMap.ext fun v ↦ by
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp_rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply]
    rw [← map_sum]; congr 1; ext j; simp [Finset.sum_apply, ContinuousLinearMap.single_apply]
  calc NormedSpace.inclusionInDoubleDual ℝ (ι → E) u φ = φ u := rfl
    _ = φ (∑ i, ContinuousLinearMap.single ℝ (fun _ ↦ E) i (u i)) := by
        congr 1; ext j; simp [Finset.sum_apply, ContinuousLinearMap.single_apply]
    _ = ∑ i, φ (ContinuousLinearMap.single ℝ (fun _ ↦ E) i (u i)) := map_sum _ _ _
    _ = ∑ i, Φ ((φ.comp (ContinuousLinearMap.single ℝ (fun _ ↦ E) i)).comp
          (ContinuousLinearMap.proj i)) := Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun
        (hE (Φ.comp ((ContinuousLinearMap.compL ℝ (ι → E) E ℝ).flip
          (ContinuousLinearMap.proj i)))).choose_spec
        (φ.comp (ContinuousLinearMap.single ℝ (fun _ ↦ E) i))
    _ = Φ φ := by rw [← map_sum, ← hφ]

private def comapSubmoduleEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (S : Submodule ℝ F) :
    S.comap e.toLinearMap ≃L[ℝ] S where
  toFun v := ⟨e v.1, v.2⟩
  invFun v := ⟨e.symm v.1, by change e (e.symm v.1) ∈ S; rw [e.apply_symm_apply]; exact v.2⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' c v := Subtype.ext (map_smul e c v.1)
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma lsc_coerc_comp_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {Φ : F → EReal}
    (hlsc : TauCeti.IsWeakSeqLowerSemicontinuous Φ) (hcoerc : TauCeti.IsNormCoercive Φ) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ Φ (e x)) ∧
      TauCeti.IsNormCoercive (fun x ↦ Φ (e x)) := by
  refine ⟨TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun x u hu ↦
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hlsc
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ by
        simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
          (φ.comp e.toContinuousLinearMap)), ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := e.symm.toContinuousLinearMap.bound
  rw [TauCeti.isNormCoercive_iff]; intro t
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (TauCeti.isNormCoercive_iff.mp hcoerc t)
  refine isBounded_iff_forall_norm_le.mpr ⟨C * R, fun x hx ↦ ?_⟩
  calc ‖x‖ = ‖e.symm (e x)‖ := congrArg norm (e.symm_apply_apply x).symm
    _ ≤ C * ‖e x‖ := hC (e x)
    _ ≤ C * R := mul_le_mul_of_nonneg_left (hR (e x) hx) hC_pos.le

/-- Section 5.1 specialization of Theorem 4.1 (`Preprint.tex`, line 1756): on a finite-measure
space `(Ξ, μ)` with `1 < q < ⊤` and `1 ≤ q'`, a compact embedding `ιW` into `Lp ℝ q μ` and a
compact product-space embedding `ιWb : (ι → W) →L[ℝ] Lp Ξ q' μ` over a finite index type `ι`
(such as `Fin (Module.finrank ℝ Ξ)` built via `compact_embeddings_of_le` or
`compact_embeddings_of_ge` when `[FiniteDimensional ℝ Ξ]`) yield a minimizer of
`smoothedCorruptedRockafellian` with `S_set = univ` over the closed `L^q` density set
`probDensityLpSet`. -/
theorem exists_minimizer_smoothedCorruptedRockafellian_finiteDim
    [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ι : Type*} [Fintype ι]
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSet μ q) (η_ε : Lp Ξ q' μ)
    {ιW : W →L[ℝ] Lp ℝ q μ} (hιW : IsCompactOperator ιW)
    (S_ρ : Submodule ℝ (Lp ℝ q μ)) [FiniteDimensional ℝ S_ρ]
    {ιWb : (ι → W) →L[ℝ] Lp Ξ q' μ} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' μ)) [FiniteDimensional ℝ S_η]
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ p : (W × S_ρ) × ((ι → W) × S_η),
      0 ≤ H (simpleEnrichedEmbedCLM μ q ιW S_ρ p.1,
        simpleEnrichedEmbedCLM μ q' ιWb S_η p.2))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun p : (W × S_ρ) × ((ι → W) × S_η) ↦
        (H (simpleEnrichedEmbedCLM μ q ιW S_ρ p.1,
          simpleEnrichedEmbedCLM μ q' ιWb S_η p.2) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive
      (fun p : (W × S_ρ) × ((ι → W) × S_η) ↦
        (H (simpleEnrichedEmbedCLM μ q ιW S_ρ p.1,
          simpleEnrichedEmbedCLM μ q' ιWb S_η p.2) : EReal))) :
    let T_ε := LinearMap.range ιW.toLinearMap ⊔ S_ρ
    let Tb_ε := LinearMap.range ιWb.toLinearMap ⊔ S_η
    let D_t := (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSet μ q}
    let D_tb := (Tb_ε : Set (Lp Ξ q' μ))
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tStar ∈ D_t, ∃ tbStar ∈ D_tb,
      ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ),
        smoothedCorruptedRockafellian μ q q' univ ζ δ κ θ f₀ g s ρ_ε η_ε H
          D_t D_tb ((zStar, γStar), (tStar, tbStar)) ≤
        smoothedCorruptedRockafellian μ q q' univ ζ δ κ θ f₀ g s ρ_ε η_ε H
          D_t D_tb ((z, γ), (t, tb)) := by
  let e_q := lpRestrictUnivEquiv (Ξ := Ξ) (E := ℝ) μ q
  let e_q' := lpRestrictUnivEquiv (Ξ := Ξ) (E := Ξ) μ q'
  let ιW' : W →L[ℝ] Lp ℝ q (μ.restrict (univ : Set Ξ)) := e_q.symm.toContinuousLinearMap.comp ιW
  let S_ρ' : Submodule ℝ (Lp ℝ q (μ.restrict (univ : Set Ξ))) := S_ρ.comap e_q.toLinearMap
  let ιWb' : (ι → W) →L[ℝ] Lp Ξ q' (μ.restrict (univ : Set Ξ)) :=
    e_q'.symm.toContinuousLinearMap.comp ιWb
  let S_η' : Submodule ℝ (Lp Ξ q' (μ.restrict (univ : Set Ξ))) := S_η.comap e_q'.toLinearMap
  let eS_ρ := comapSubmoduleEquiv e_q S_ρ; let eS_η := comapSubmoduleEquiv e_q' S_η
  have hS_ρ'_fin : FiniteDimensional ℝ S_ρ' := eS_ρ.symm.toLinearEquiv.finiteDimensional
  have hS_η'_fin : FiniteDimensional ℝ S_η' := eS_η.symm.toLinearEquiv.finiteDimensional
  let eqProd :
      ((W × S_ρ' × Lp ℝ q (μ.restrict (univ : Set Ξ)ᶜ)) ×
        ((ι → W) × S_η' × Lp Ξ q' (μ.restrict (univ : Set Ξ)ᶜ))) ≃L[ℝ]
        ((W × S_ρ) × ((ι → W) × S_η)) :=
    ((enrichedSpaceUnivEquiv (W := W) μ q S_ρ').symm.trans
      ((ContinuousLinearEquiv.refl ℝ W).prodCongr eS_ρ)).prodCongr
    ((enrichedSpaceUnivEquiv (W := ι → W) μ q' S_η').symm.trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr eS_η))
  have hEmbed_eq : ∀ w,
      (enrichedEmbedCLM MeasurableSet.univ ιW' S_ρ' w.1,
        enrichedEmbedCLM MeasurableSet.univ ιWb' S_η' w.2) =
      (simpleEnrichedEmbedCLM μ q ιW S_ρ (eqProd w).1,
        simpleEnrichedEmbedCLM μ q' ιWb S_η (eqProd w).2) := fun ⟨⟨w₁, v₁, g₁⟩, ⟨w₂, v₂, g₂⟩⟩ ↦
    Prod.ext
      (by simp only [eqProd, ContinuousLinearEquiv.prodCongr_apply,
            ContinuousLinearEquiv.trans_apply, enrichedSpaceUnivEquiv_symm_apply,
            simpleEnrichedEmbedCLM_apply, eS_ρ, comapSubmoduleEquiv,
            ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
          rw [enrichedEmbedCLM_univ_eq, map_add]
          exact congrArg (· + e_q v₁.1) (e_q.apply_symm_apply (ιW w₁)))
      (by simp only [eqProd, ContinuousLinearEquiv.prodCongr_apply,
            ContinuousLinearEquiv.trans_apply, enrichedSpaceUnivEquiv_symm_apply,
            simpleEnrichedEmbedCLM_apply, eS_η, comapSubmoduleEquiv,
            ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
          rw [enrichedEmbedCLM_univ_eq, map_add]
          exact congrArg (· + e_q' v₂.1) (e_q'.apply_symm_apply (ιWb w₂)))
  have hTransport := lsc_coerc_comp_cle eqProd hH_lsc hH_coerc
  have hEqFun :
      (fun w ↦ (H (enrichedEmbedCLM MeasurableSet.univ ιW' S_ρ' w.1,
          enrichedEmbedCLM MeasurableSet.univ ιWb' S_η' w.2) : EReal)) =
      (fun w ↦ (H (simpleEnrichedEmbedCLM μ q ιW S_ρ (eqProd w).1,
          simpleEnrichedEmbedCLM μ q' ιWb S_η (eqProd w).2) : EReal)) :=
    funext fun w ↦ by rw [hEmbed_eq w]
  have hmain := exists_minimizer_smoothedCorruptedRockafellian_of_reflexive hq hq_top
    MeasurableSet.univ (measure_lt_top μ univ) hζ hδ hκ hθ hZ hZad_ne hZad_closed hZad_conv
    hW (surjective_inclusionInDoubleDual_pi hW)
    (surjective_inclusionInDoubleDual_lp_compl_univ μ q')
    hs hfg hZ_coerc hg_bdd (by rwa [probDensityLpSubSet_univ]) η_ε
    (hιW.clm_comp e_q.symm.toContinuousLinearMap) S_ρ'
    (hιWb.clm_comp e_q'.symm.toContinuousLinearMap) S_η'
    (fun w ↦ by rw [hEmbed_eq w]; exact hH_nn (eqProd w))
    (hEqFun.symm ▸ hTransport.1) (hEqFun.symm ▸ hTransport.2)
  rw [enrichedRange_univ_eq_sup, enrichedRange_univ_eq_sup, probDensityLpSubSet_univ] at hmain
  exact hmain

/-- Section 5.1 specialization of Theorem 4.2 (`Preprint.tex`, line 1756): first-order necessary
optimality conditions for `smoothedCorruptedRockafellian` with `S_set = univ` under
`[IsFiniteMeasure μ]` and `DifferentiabilityAssump`. -/
theorem optimality_conditions_smoothedCorruptedRockafellian_finiteDim
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad)
    {D_t : Set (Lp ℝ q μ)} {D_tb : Set (Lp Ξ q' μ)}
    (hDt_conv : Convex ℝ D_t) (hDtb_conv : Convex ℝ D_tb)
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedCorruptedRockafellian μ q q' univ ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar))) :
    (∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
    ((∫ ξ,
        ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
      1 / κ) ∧
    (∀ t ∈ D_t,
      0 ≤ θ * fderiv ℝ H (tStar, tbStar) (t - tStar, 0) +
        κ * ∫ ξ,
          smoothPosPart ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) * (t - tStar) ξ ∂μ) ∧
    (∀ tb ∈ D_tb,
      0 ≤ θ * fderiv ℝ H (tStar, tbStar) (0, tb - tbStar) +
        κ * ∫ ξ,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ) := by
  have hmain := optimality_conditions_smoothedCorruptedRockafellian hq (measure_lt_top μ univ)
    hζ hδ hκ hZ_conv hDt_conv hDtb_conv hdiff hzStar htStar htbStar hf₀
    (fun t ht ↦ by rw [Measure.restrict_univ]; exact hnn t ht) hmin
  simpa only [Measure.restrict_univ] using hmain

/-- Section 5.1 specialization of Theorem 4.3 (`Preprint.tex`, lines 1723–1726 and 1756):
with `Ξ_n = univ` for every `n`, the constant-domain smoothed-corrupted Rockafellians
`smoothedCorruptedRockafellianOn Z_ad μ q q' univ ...` weak-strong `Γ`-converge to
`smoothedRockafellianOn Z_ad ℙ μ q q' ...` whenever `ρ =ᵐ[μ] rnDensity ℙ μ`. -/
theorem weakStrongGamma_smoothedCorruptedRockafellian_finiteDim
    [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {ρ_n : ℕ → Lp ℝ q μ} {η_n : ℕ → Lp Ξ q' μ}
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H)
    (hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0))
    {D_t : ℕ → Set (Lp ℝ q μ)} {D_tb : ℕ → Set (Lp Ξ q' μ)}
    (hD_t_sub : ∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t))
    (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n) (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n) :
    TendstoWeakStrongGamma
      (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' univ ζ δ κ (θ n) f₀ g s
        (ρ_n n) (η_n n) H (D_t n) (D_tb n))
      (smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s) := by
  have hΞ_meas : ∀ _ : ℕ, MeasurableSet (univ : Set Ξ) := fun _ ↦ MeasurableSet.univ
  have hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun _ : ℕ ↦ (univ : Set Ξ).indicator (fun _ ↦ (1 : ℝ)) ξ)
      atTop (𝓝 1) :=
    (approxSubspacesAssump_univ μ).ae_tendsto_indicator
  obtain ⟨hρ_lim, hη_lim⟩ := tendsto_corruptions_of_penalty hH hθ hpen
  refine tendstoWeakStrongGamma_iff.mpr
    ⟨ws_gamma_limsup hΞ_meas hΞ_ind hζ hδ hκ hs hfg hρ_eq hidT_eq hρ_lim hη_lim hpen
      hD_t_mem hD_tb_mem, ?_⟩
  rintro ⟨z, γ⟩ ⟨t, tb⟩ u v hu hv
  have hz := (tendsto_toWeakSpace_prod_iff.mp hu).1
  have hγ := tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp hu).2
  have ht := continuous_fst.continuousAt.tendsto.comp hv
  have htb := continuous_snd.continuousAt.tendsto.comp hv
  by_cases hzero : (t, tb) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hzero
    exact ws_gamma_liminf_case_zero hΞ_meas hΞ_ind hζ hδ hκ
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv) hs hfg hθ hρ_eq hidT_eq hρ_lim hη_lim
      hH hD_t_sub hz hγ ht htb
  · exact ws_gamma_liminf_case_ne ℙ hκ hZ hfg hθ hH hz hγ ht htb hzero

omit [NormedSpace ℝ Ξ] in
/-- Section 5.1 specialization of Proposition 4.1 (`Preprint.tex`, lines 1727–1731) in the bounded
domain case: on a finite-measure space `(Ξ, μ)` with `1 ≤ q`, `δ > 0`, `1 < κ`, and
`ρ_ε ∈ probDensityLpSet μ q`, the smoothed-corrupted objective `smoothedCorruptedObj` with
`S_set = univ` admits a minimizer on `Z_ad ×ˢ univ` whenever `Z_ad` is bounded, with no lower
bound assumption on `g`. -/
theorem exists_minimizer_smoothedCorruptedObj_finiteDim_of_isBounded
    [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSet μ q) (η_ε : Lp Ξ q' μ) :
    ∃ pStar ∈ Z_ad ×ˢ (univ : Set ℝ),
      IsMinOn (smoothedCorruptedObj μ q q' univ ζ δ κ f₀ g s ρ_ε η_ε)
        (Z_ad ×ˢ (univ : Set ℝ)) pStar :=
  exists_minimizer_smoothedCorruptedObj_of_isBounded (measure_lt_top μ univ) hζ hδ hκ
    hZ hZad_ne hZad_closed hZad_conv hZad_bdd hs hfg (by rwa [probDensityLpSubSet_univ]) η_ε

omit [NormedSpace ℝ Ξ] in
/-- Section 5.1 specialization of Proposition 4.1 (`Preprint.tex`, lines 1727–1731) in the
coercive objective case: on a finite-measure space `(Ξ, μ)` with `1 ≤ q`, `δ > 0`, `1 < κ`, and
`ρ_ε ∈ probDensityLpSet μ q`, the smoothed-corrupted objective `smoothedCorruptedObj` with
`S_set = univ` admits a minimizer on `Z_ad ×ˢ univ` whenever `f₀` is norm-coercive on `Z_ad` and
`g` is bounded below. -/
theorem exists_minimizer_smoothedCorruptedObj_finiteDim_of_coercive
    [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad) (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSet μ q) (η_ε : Lp Ξ q' μ) :
    ∃ pStar ∈ Z_ad ×ˢ (univ : Set ℝ),
      IsMinOn (smoothedCorruptedObj μ q q' univ ζ δ κ f₀ g s ρ_ε η_ε)
        (Z_ad ×ˢ (univ : Set ℝ)) pStar :=
  exists_minimizer_smoothedCorruptedObj_of_coercive (measure_lt_top μ univ) hζ hδ hκ
    hZ hZad_ne hZad_closed hZad_conv hs hfg hf₀_coerc hg_bdd (by rwa [probDensityLpSubSet_univ]) η_ε

omit [NormedSpace ℝ Ξ] in
/-- Section 5.1 specialization of Proposition 4.1 (`Preprint.tex`, lines 1727–1731): on a
finite-measure space `(Ξ, μ)` with `1 ≤ q`, `δ > 0`, `1 < κ`, and `ρ_ε ∈ probDensityLpSet μ q`,
the smoothed-corrupted objective `smoothedCorruptedObj` with `S_set = univ` admits a minimizer on
`Z_ad ×ˢ univ` whenever `Z_ad` is bounded or `f₀` is norm-coercive on `Z_ad` with `g` bounded
below. -/
theorem exists_minimizer_smoothedCorruptedObj_finiteDim
    [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ (TauCeti.IsNormCoerciveOn f₀ Z_ad ∧ ∃ c : ℝ, ∀ u : U, c ≤ g u))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSet μ q) (η_ε : Lp Ξ q' μ) :
    ∃ pStar ∈ Z_ad ×ˢ (univ : Set ℝ),
      IsMinOn (smoothedCorruptedObj μ q q' univ ζ δ κ f₀ g s ρ_ε η_ε)
        (Z_ad ×ˢ (univ : Set ℝ)) pStar := by
  rcases hZ_coerc with hB | ⟨hC, hg_bdd⟩
  · exact exists_minimizer_smoothedCorruptedObj_finiteDim_of_isBounded hζ hδ hκ hZ hZad_ne
      hZad_closed hZad_conv hB hs hfg hρ η_ε
  · exact exists_minimizer_smoothedCorruptedObj_finiteDim_of_coercive hζ hδ hκ hZ hZad_ne
      hZad_closed hZad_conv hs hfg hC hg_bdd hρ η_ε

/-- Section 5.1 paper-domain specialization of Theorem 4.2 (`Preprint.tex`, lines 1746–1756):
first-order necessary optimality conditions for `smoothedCorruptedRockafellian` with
`S_set = univ` on the paper's perturbation domains
`D_t = (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSet μ q}` and
`D_tb = (Tb_ε : Set (Lp Ξ q' μ))`. -/
theorem optimality_conditions_smoothedCorruptedRockafellian_finiteDim_paperDomains
    {μ : Measure Ξ} [IsFiniteMeasure μ]
    {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad)
    (T_ε : Submodule ℝ (Lp ℝ q μ)) (Tb_ε : Submodule ℝ (Lp Ξ q' μ))
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V) :
    let D_t := (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSet μ q}
    let D_tb := (Tb_ε : Set (Lp Ξ q' μ))
    ∀ {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ} {tbStar : Lp Ξ q' μ},
      zStar ∈ Z_ad → tStar ∈ D_t → tbStar ∈ D_tb →
      (∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal)) →
      IsMinOn
        (smoothedCorruptedRockafellian μ q q' univ ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb)
        ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), (tStar, tbStar)) →
      (∀ z ∈ Z_ad,
        0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
          κ * ∫ ξ,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
      ((∫ ξ,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
        1 / κ) ∧
      (∀ t ∈ D_t,
        0 ≤ θ * fderiv ℝ H (tStar, tbStar) (t - tStar, 0) +
          κ * ∫ ξ,
            smoothPosPart ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) * (t - tStar) ξ ∂μ) ∧
      (∀ tb ∈ D_tb,
        0 ≤ θ * fderiv ℝ H (tStar, tbStar) (0, tb - tbStar) +
          κ * ∫ ξ,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ) := by
  intro D_t D_tb zStar γStar tStar tbStar hzStar htStar htbStar hf₀ hmin
  have hP_conv : Convex ℝ (probDensityLpSet μ q) := by
    rw [← probDensityLpSubSet_univ]; exact convex_probDensityLpSubSet (measure_lt_top μ univ)
  exact optimality_conditions_smoothedCorruptedRockafellian_finiteDim hq hζ hδ hκ hZ_conv
    (convex_inter_preimage_add_left T_ε hP_conv ρ_ε) Tb_ε.convex hdiff hzStar htStar htbStar
    hf₀ (fun _ ht ↦ (mem_probDensityLpSet_iff.mp ht.2).1) hmin

/-- Section 5.1 paper-domain specialization of Theorem 4.3 (`Preprint.tex`, lines 1723–1726 and
1756): weak-strong `Γ`-convergence on `S_set = univ` with admissible perturbation domains
`D_t n = (T_n n : Set (Lp ℝ q μ)) ∩ {t | ρ_n n + t ∈ probDensitySet μ q}` and
`D_tb n = (Tb_n n : Set (Lp Ξ q' μ))`. -/
theorem weakStrongGamma_smoothedCorruptedRockafellian_finiteDim_paperDomains
    [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U]
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    (hρ_P : ρ ∈ probDensitySet μ q)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {ρ_n : ℕ → Lp ℝ q μ} {η_n : ℕ → Lp Ξ q' μ}
    {T_n : ℕ → Submodule ℝ (Lp ℝ q μ)} {Tb_n : ℕ → Submodule ℝ (Lp Ξ q' μ)}
    (hρ_T : ∀ n, ρ ∈ T_n n) (hρn_T : ∀ n, ρ_n n ∈ T_n n)
    (hid_Tb : ∀ n, idT ∈ Tb_n n) (hηn_Tb : ∀ n, η_n n ∈ Tb_n n)
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H)
    (hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0)) :
    TendstoWeakStrongGamma
      (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' univ ζ δ κ (θ n) f₀ g s
        (ρ_n n) (η_n n) H
        ((T_n n : Set (Lp ℝ q μ)) ∩ {t | ρ_n n + t ∈ probDensitySet μ q})
        (Tb_n n : Set (Lp Ξ q' μ)))
      (smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s) :=
  weakStrongGamma_smoothedCorruptedRockafellian_finiteDim hζ hδ hκ hZ hZad_closed
    hZad_conv hs hfg hθ hρ_eq hidT_eq hH hpen
    (fun _ _ ht ↦ (mem_probDensitySet_iff.mp ht.2).1)
    (fun n ↦ ⟨(T_n n).sub_mem (hρ_T n) (hρn_T n), by
      change ρ_n n + (ρ - ρ_n n) ∈ probDensitySet μ q; rwa [add_sub_cancel]⟩)
    (fun n ↦ (Tb_n n).sub_mem (hid_Tb n) (hηn_Tb n))

end Section51Specializations

end Papers.arxiv_2604_00226

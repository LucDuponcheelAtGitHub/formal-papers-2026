module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2609_39144.BlockApproximation
public import Papers.arxiv_2609_39144.InvariantMeasure
public import Papers.arxiv_2609_39144.JointContraction
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import Papers.arxiv_2609_39144.GaussianCov
import Papers.arxiv_2609_39144.LowerBoundModel

/-!
# Main Stationary Gaussian Approximation Theorem (`thm:main`, `arxiv-2609.39144`)

Formalization of Section 4 Step 5 (`main.tex` L330--331), Appendix E.3 (`main.tex` L1245--1273),
and Theorem `thm:main` (`main.tex` L139--162) of Junghoon Seo, *Sharp Stationary Gaussian
Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- **Uniform constants**: `mainAlphaStar` and `mainConst`, depending only on
  `d, m, L, M, b, C_Z, ρ`, and `Σ_M`.
- **Stationary transfer**: `wJoint_pullbackJointLaw_targetGaussian_le`,
  `unscaledInvariantLaw_wOne_le` (`\eqref{eq:main-bound}`, `\eqref{eq:main-unscaled}`).
- **Main theorem & non-vacuity witness**: `thm_main` (`thm:main`) and `nonvacuous_thm_main`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2609_39144

/-! ### 1. Uniform Constants and Stationary Transfer -/

section StationaryTransfer

/-- Explicit uniform stepsize threshold `α_⋆` depending only on `m, L, C_Z, ρ`. -/
def mainAlphaStar (m L C_Z ρ : ℝ) : ℝ :=
  min (blockContractAlpha m L C_Z ρ) (min (2 * L)⁻¹ 1)

theorem mainAlphaStar_def (m L C_Z ρ : ℝ) :
    mainAlphaStar m L C_Z ρ = min (blockContractAlpha m L C_Z ρ) (min (2 * L)⁻¹ 1) := by rfl

theorem mainAlphaStar_pos {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (C_Z ρ : ℝ) :
    0 < mainAlphaStar m L C_Z ρ := by
  have hαc : 0 < blockContractAlpha m L C_Z ρ := blockContractAlpha_pos hm hL C_Z ρ
  rw [mainAlphaStar_def]
  positivity

/-- Explicit uniform `W_1` constant `C` depending only on `d, m, L, M, b, C_Z, ρ`, and `Σ_M`. -/
def mainConst {d : ℕ} (m L M b C_Z ρ : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  2 * (blockDefectConst m L M b C_Z ρ (blockContractT m) σM + 2 * blockContractKappa b C_Z ρ)

theorem mainConst_def {d : ℕ} (m L M b C_Z ρ : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) :
    mainConst m L M b C_Z ρ σM =
      2 * (blockDefectConst m L M b C_Z ρ (blockContractT m) σM +
        2 * blockContractKappa b C_Z ρ) := by
  rfl

theorem mainConst_nonneg {d : ℕ} {m L M b C_Z ρ : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hM : 0 ≤ M)
    (hb : 0 ≤ b) (hCZ : 0 ≤ C_Z) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {σM : Matrix (Fin d) (Fin d) ℝ} (hpos : σM.PosDef) :
    0 ≤ mainConst m L M b C_Z ρ σM := by
  have hT : 0 ≤ blockContractT m := (blockContractT_pos m).le
  have hD : 0 ≤ blockDefectConst m L M b C_Z ρ (blockContractT m) σM :=
    blockDefectConst_nonneg hm hmL hM hb hCZ hρ hT hpos
  have hκ : 0 ≤ blockContractKappa b C_Z ρ := (blockContractKappa_pos b C_Z ρ).le
  rw [mainConst_def]
  positivity

private lemma hasFiniteMoment_targetGaussian {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasFiniteMoment 1 (targetGaussian f P π ξ) := by
  have hgauss : IsGaussian (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; exact ProbabilityTheory.isGaussian_multivariateGaussian
  exact @hasFiniteMoment_of_isGaussian _ _ _ _ _ _ _ (targetGaussian f P π ξ) hgauss

private lemma hasFiniteFirstYMoment_targetGaussian_prod {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    [IsProbabilityMeasure π] (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    HasFiniteFirstYMoment ((targetGaussian f P π ξ).prod π) := by
  have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  exact hasFiniteFirstYMoment_prod (hasFiniteMoment_targetGaussian f P π ξ)

private lemma wJoint_comp_jointSgdKernel_pow_prod_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α : ℝ} (hα0 : 0 < α) (hα2L : α ≤ (2 * L)⁻¹) (hα1 : α ≤ 1) :
    wJoint α (blockContractKappa b C_Z ρ)
        (((jointSgdKernel f P ξ α hnoise.hξ_meas ^ Nat.ceil (blockContractT m / α) :
          Kernel _ _) ∘ₘ ((targetGaussian f P π ξ).prod π)))
        ((targetGaussian f P π ξ).prod π) ≤
      (blockDefectConst m L M b C_Z ρ (blockContractT m) (sigmaM P π ξ) +
        2 * blockContractKappa b C_Z ρ) * Real.sqrt α := by
  let T := blockContractT m
  let κ := blockContractKappa b C_Z ρ
  let n := Nat.ceil (T / α)
  let γ := targetGaussian f P π ξ
  let ν := γ.prod π
  let K : Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
    jointSgdKernel f P ξ α hnoise.hξ_meas
  let μ := (K ^ n : Kernel _ _) ∘ₘ ν
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  have hαL : α ≤ L⁻¹ := hα2L.trans ((inv_le_inv₀ (by positivity) hL).mpr (by linarith))
  have hT : 0 < T := blockContractT_pos m
  have hκ : 0 < κ := blockContractKappa_pos b C_Z ρ
  have hC_nn : 0 ≤ blockDefectConst m L M b C_Z ρ T (sigmaM P π ξ) :=
    blockDefectConst_nonneg hf.hm hf.hmL hf.hM (b_nonneg hnoise) (C_Z_nonneg hnoise)
      hnoise.hρ hT.le hpos
  have : IsProbabilityMeasure γ := by dsimp only [γ]; rw [targetGaussian_def]; infer_instance
  have hγ_mom : TauCeti.HasFiniteMoment 1 γ := hasFiniteMoment_targetGaussian f P π ξ
  have : IsProbabilityMeasure ν := inferInstance
  have hν_mom : HasFiniteFirstYMoment ν := hasFiniteFirstYMoment_targetGaussian_prod f P π ξ
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by dsimp only [μ]; rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp⟩
  have hμ_mom : HasFiniteFirstYMoment μ :=
    hasFiniteFirstYMoment_comp_jointSgdKernel_pow hf hnoise hα0.le hαL n hν_mom
  have hν_fst : ν.map Prod.fst = γ := by
    rw [show ν = γ.prod π from rfl, Measure.map_fst_prod, measure_univ, one_smul]
  have hμ_fst_prob : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hμ_fst_mom : TauCeti.HasFiniteMoment 1 (μ.map Prod.fst) :=
    hasFiniteMoment_map_fst_of_hasFiniteFirstYMoment hμ_mom
  rw [wJoint_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨h, hh_meas, hh_lip, rfl⟩
  obtain ⟨z₀⟩ := π.nonempty_of_neZero
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ h (y, z₀)
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y y' ↦ by
    have h1 := hh_lip (y, z₀) (y', z₀)
    rw [jointCost_def] at h1
    simp only [↓reduceIte, mul_zero, add_zero] at h1
    simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, NNReal.coe_one, one_mul, g] using h1
  have hdiff_bdd : ∀ p : EuclideanSpace ℝ (Fin d) × Z, |h p - g p.1| ≤ κ * Real.sqrt α :=
    fun p ↦ by
      have h1 := hh_lip p (p.1, z₀)
      rw [jointCost_def] at h1
      simp only [sub_self, norm_zero, zero_add] at h1
      refine h1.trans ?_
      by_cases hz : p.2 = z₀
      · simp only [hz, ↓reduceIte, mul_zero]; exact mul_nonneg hκ.le (Real.sqrt_nonneg α)
      · simp only [hz, ↓reduceIte, mul_one]; exact le_rfl
  have happrox (ρ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure ρ]
      (hρ : HasFiniteFirstYMoment ρ) :
      |∫ p, h p ∂ρ - ∫ y, g y ∂(ρ.map Prod.fst)| ≤ κ * Real.sqrt α := by
    have hg_int_fst : Integrable g (ρ.map Prod.fst) :=
      (hasFiniteMoment_map_fst_of_hasFiniteFirstYMoment hρ).integrable_of_lipschitzWith hg_lip
    have hg_comp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ g p.1) ρ :=
      (integrable_map_measure hg_lip.continuous.aestronglyMeasurable
        measurable_fst.aemeasurable).1 hg_int_fst
    have hg_eq : ∫ y, g y ∂(ρ.map Prod.fst) = ∫ p, g p.1 ∂ρ :=
      integral_map measurable_fst.aemeasurable hg_lip.continuous.aestronglyMeasurable
    have hdiff_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ h p - g p.1) ρ :=
      Integrable.of_bound
        (hh_meas.sub (hg_lip.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
        (κ * Real.sqrt α) (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hdiff_bdd p)
    have hh_int : Integrable h ρ :=
      (hdiff_int.add hg_comp_int).congr (ae_of_all _ fun p ↦ sub_add_cancel (h p) (g p.1))
    rw [hg_eq, ← integral_sub hh_int hg_comp_int]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hdiff_int.abs (integrable_const _) hdiff_bdd).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
  have hμ_ap := happrox μ hμ_mom
  have hν_ap := happrox ν hν_mom
  have hfst_w : |∫ y, g y ∂(μ.map Prod.fst) - ∫ y, g y ∂(ν.map Prod.fst)| ≤
      wOne (μ.map Prod.fst) γ := by
    rw [hν_fst]
    exact abs_integral_sub_le_wOne hμ_fst_mom hγ_mom hg_lip
  have hblock : wOne (μ.map Prod.fst) γ ≤
      blockDefectConst m L M b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α :=
    wOne_jointSgdKernel_pow_map_fst_le hf hnoise hpos hT hα0 hα2L hα1 rfl
  calc |∫ p, h p ∂μ - ∫ p, h p ∂ν|
      ≤ |∫ p, h p ∂μ - ∫ y, g y ∂(μ.map Prod.fst)| +
          |∫ y, g y ∂(μ.map Prod.fst) - ∫ p, h p ∂ν| := abs_sub_le _ _ _
    _ ≤ κ * Real.sqrt α + (|∫ y, g y ∂(μ.map Prod.fst) - ∫ y, g y ∂(ν.map Prod.fst)| +
          |∫ y, g y ∂(ν.map Prod.fst) - ∫ p, h p ∂ν|) :=
        add_le_add hμ_ap (abs_sub_le _ _ _)
    _ ≤ κ * Real.sqrt α + (blockDefectConst m L M b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α +
          κ * Real.sqrt α) := by
        rw [abs_sub_comm (∫ y, g y ∂(ν.map Prod.fst))]
        exact add_le_add le_rfl (add_le_add (hfst_w.trans hblock) hν_ap)
    _ = (blockDefectConst m L M b C_Z ρ T (sigmaM P π ξ) + 2 * κ) * Real.sqrt α := by ring

/-- Stationary joint `W_{d_{α,κ}}` approximation:
`W_{d_{α,κ}}(ϖ_α, γ ⊗ π) ≤ mainConst m L M b C_Z ρ Σ_M * √α`. -/
theorem wJoint_pullbackJointLaw_targetGaussian_le {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α : ℝ} (hα0 : 0 < α) (hα_star : α ≤ mainAlphaStar m L C_Z ρ) :
    wJoint α (blockContractKappa b C_Z ρ)
        (pullbackJointLaw f P π ξ α hnoise.hinv)
        ((targetGaussian f P π ξ).prod π) ≤
      mainConst m L M b C_Z ρ (sigmaM P π ξ) * Real.sqrt α := by
  have hαc : α ≤ blockContractAlpha m L C_Z ρ :=
    hα_star.trans (min_le_left _ _)
  have hα2L : α ≤ (2 * L)⁻¹ :=
    hα_star.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα1 : α ≤ 1 :=
    hα_star.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hαL : α ≤ L⁻¹ := hαc.trans (blockContractAlpha_le_inv m L C_Z ρ)
  let T := blockContractT m
  let κ := blockContractKappa b C_Z ρ
  let n := Nat.ceil (T / α)
  let K : Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
    jointSgdKernel f P ξ α hnoise.hξ_meas
  let ϖ := pullbackJointLaw f P π ξ α hnoise.hinv
  let γ := targetGaussian f P π ξ
  let ν := γ.prod π
  have : IsProbabilityMeasure γ := by dsimp only [γ]; rw [targetGaussian_def]; infer_instance
  have : IsProbabilityMeasure ν := inferInstance
  have hν_mom : HasFiniteFirstYMoment ν := hasFiniteFirstYMoment_targetGaussian_prod f P π ξ
  have : IsProbabilityMeasure ϖ :=
    isProbabilityMeasure_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  have hϖ_inv : ProbabilityTheory.Kernel.Invariant K ϖ :=
    invariant_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  have hϖ_mom : HasFiniteFirstYMoment ϖ :=
    hasFiniteFirstYMoment_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  have hKν_prob : IsProbabilityMeasure ((K ^ n : Kernel _ _) ∘ₘ ν) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp⟩
  have hKν_mom : HasFiniteFirstYMoment ((K ^ n : Kernel _ _) ∘ₘ ν) :=
    hasFiniteFirstYMoment_comp_jointSgdKernel_pow hf hnoise hα0.le hαL n hν_mom
  have hcontr : wJoint α κ ((K ^ n : Kernel _ _) ∘ₘ ϖ) ((K ^ n : Kernel _ _) ∘ₘ ν) ≤
      (1 / 2) * wJoint α κ ϖ ν :=
    wJoint_comp_jointSgdKernel_pow_le hf hnoise hα0 hαc hϖ_mom hν_mom
  have hdef := wJoint_comp_jointSgdKernel_pow_prod_le hf hnoise hpos hα0 hα2L hα1
  have htri : wJoint α κ ϖ ν ≤
      wJoint α κ ((K ^ n : Kernel _ _) ∘ₘ ϖ) ((K ^ n : Kernel _ _) ∘ₘ ν) +
        wJoint α κ ((K ^ n : Kernel _ _) ∘ₘ ν) ν := by
    calc wJoint α κ ϖ ν
        = wJoint α κ ((K ^ n : Kernel _ _) ∘ₘ ϖ) ν := by rw [hϖ_inv.pow_comp n]
      _ ≤ wJoint α κ ((K ^ n : Kernel _ _) ∘ₘ ϖ) ((K ^ n : Kernel _ _) ∘ₘ ν) +
            wJoint α κ ((K ^ n : Kernel _ _) ∘ₘ ν) ν :=
          wJoint_triangle α κ _ _ ν (by rw [hϖ_inv.pow_comp n]; exact hϖ_mom) hKν_mom hν_mom
  rw [mainConst_def]
  linarith

/-- Explicit scaled and unscaled stationary `W_1` bounds for `unscaledInvariantLaw`. -/
theorem unscaledInvariantLaw_wOne_le {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α : ℝ} (hα0 : 0 < α) (hα_star : α ≤ mainAlphaStar m L C_Z ρ) :
    let Pi_α := unscaledInvariantLaw f P π ξ α hnoise.hinv
    Pi_α.map Prod.snd = π ∧
      wOne (Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer f)))
          (targetGaussian f P π ξ) ≤
        mainConst m L M b C_Z ρ (sigmaM P π ξ) * Real.sqrt α ∧
      wOne (Pi_α.map Prod.fst)
          (ProbabilityTheory.multivariateGaussian (minimizer f) (α • targetSigma f P π ξ)) ≤
        mainConst m L M b C_Z ρ (sigmaM P π ξ) * α := by
  have hαc : α ≤ blockContractAlpha m L C_Z ρ := hα_star.trans (min_le_left _ _)
  have hαL : α ≤ L⁻¹ := hαc.trans (blockContractAlpha_le_inv m L C_Z ρ)
  let ϖ := pullbackJointLaw f P π ξ α hnoise.hinv
  let γ := targetGaussian f P π ξ
  let ν := γ.prod π
  let Pi_α := unscaledInvariantLaw f P π ξ α hnoise.hinv
  have : IsProbabilityMeasure γ := by dsimp only [γ]; rw [targetGaussian_def]; infer_instance
  have : IsProbabilityMeasure ν := inferInstance
  have hν_mom : HasFiniteFirstYMoment ν := hasFiniteFirstYMoment_targetGaussian_prod f P π ξ
  have : IsProbabilityMeasure ϖ :=
    isProbabilityMeasure_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  have hϖ_mom : HasFiniteFirstYMoment ϖ :=
    hasFiniteFirstYMoment_pullbackJointLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv
  have hκ0 : 0 ≤ blockContractKappa b C_Z ρ := (blockContractKappa_pos b C_Z ρ).le
  have hν_fst : ν.map Prod.fst = γ := by
    rw [show ν = γ.prod π from rfl, Measure.map_fst_prod, measure_univ, one_smul]
  have hw_ϖ : wOne (ϖ.map Prod.fst) γ ≤
      mainConst m L M b C_Z ρ (sigmaM P π ξ) * Real.sqrt α := by
    calc wOne (ϖ.map Prod.fst) γ
        = wOne (ϖ.map Prod.fst) (ν.map Prod.fst) := by rw [hν_fst]
      _ ≤ wJoint α (blockContractKappa b C_Z ρ) ϖ ν :=
          wOne_map_fst_le_wJoint hκ0 ϖ ν hϖ_mom hν_mom
      _ ≤ mainConst m L M b C_Z ρ (sigmaM P π ξ) * Real.sqrt α :=
          wJoint_pullbackJointLaw_targetGaussian_le hf hnoise hpos hα0 hα_star
  have hscaled_law : Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer f)) = ϖ.map Prod.fst := by
    have hcomp :
        (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer f)) =
          Prod.fst ∘ unscaleMap f α := by
      funext p; simp [unscaleMap_def]
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_unscaleMap f α),
      map_unscaleMap_unscaledInvariantLaw f P π ξ hα0 hnoise.hinv]
  have hw_scaled : wOne (Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer f))) γ ≤
      mainConst m L M b C_Z ρ (sigmaM P π ξ) * Real.sqrt α := by
    rw [hscaled_law]; exact hw_ϖ
  have hunscaled_law : Pi_α.map Prod.fst =
      (ϖ.map Prod.fst).map (fun y ↦ minimizer f + Real.sqrt α • y) := by
    have hcomp1 : Prod.fst ∘ (scaleMap (Z := Z) f α) =
        (fun y ↦ minimizer f + Real.sqrt α • y) ∘ Prod.fst := by
      funext p; simp [scaleMap_def]
    dsimp only [Pi_α]
    rw [unscaledInvariantLaw_def, Measure.map_map measurable_fst (measurable_scaleMap f α),
      hcomp1]
    exact (Measure.map_map (by fun_prop) measurable_fst).symm
  have hgauss_scale : γ.map (fun y ↦ minimizer f + Real.sqrt α • y) =
      ProbabilityTheory.multivariateGaussian (minimizer f) (α • targetSigma f P π ξ) := by
    dsimp only [γ]
    rw [targetGaussian_def,
      map_scale_add_multivariateGaussian (minimizer f) (Real.sqrt α)
        (posDef_targetSigma hf P π ξ hpos).posSemidef,
      Real.sq_sqrt hα0.le]
  have : IsProbabilityMeasure (ϖ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hw_unscaled : wOne (Pi_α.map Prod.fst)
      (ProbabilityTheory.multivariateGaussian (minimizer f) (α • targetSigma f P π ξ)) ≤
      mainConst m L M b C_Z ρ (sigmaM P π ξ) * α := by
    rw [hunscaled_law, ← hgauss_scale,
      wOne_map_scale_add (ϖ.map Prod.fst) γ (minimizer f) (Real.sqrt_nonneg α)]
    calc Real.sqrt α * wOne (ϖ.map Prod.fst) γ
        ≤ Real.sqrt α * (mainConst m L M b C_Z ρ (sigmaM P π ξ) * Real.sqrt α) :=
          mul_le_mul_of_nonneg_left hw_ϖ (Real.sqrt_nonneg α)
      _ = mainConst m L M b C_Z ρ (sigmaM P π ξ) * (Real.sqrt α * Real.sqrt α) := by ring
      _ = mainConst m L M b C_Z ρ (sigmaM P π ξ) * α := by rw [Real.mul_self_sqrt hα0.le]
  exact ⟨map_snd_unscaledInvariantLaw hf hnoise.hξ_meas hnoise.hξ_bdd hα0 hαL hnoise.hinv,
    hw_scaled, hw_unscaled⟩

end StationaryTransfer

/-! ### 2. Main Theorem and Non-Vacuity Witness -/

section MainTheorem

/-- Main stationary Gaussian approximation theorem: under `ObjectiveAssumptions f m L M`,
`MarkovNoiseAssumptions P π ξ C_Z ρ b`, and `(sigmaM P π ξ).PosDef`, there exist uniform
constants `α_⋆ > 0` and `C ≥ 0` depending only on `d, m, L, M, b, C_Z, ρ`, and `Σ_M` such that
for all `0 < α ≤ α_⋆`, the unscaled joint SGD Markov kernel admits a unique stationary
probability measure `Π_α`, its `Z`-marginal is `π`,
`W_1(Law((X_α - x⋆) / √α), 𝒩(0, Σ)) ≤ C √α`, and `W_1(Law(X_α), 𝒩(x⋆, α Σ)) ≤ C α`. -/
theorem thm_main.{u} {d : ℕ} {m L M b C_Z ρ : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hM : 0 ≤ M)
    (hb : 0 ≤ b) (hCZ : 0 ≤ C_Z) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (σM : Matrix (Fin d) (Fin d) ℝ) (hpos : σM.PosDef) :
    ∃ α_star > 0, ∃ C ≥ 0,
      ∀ {Z : Type u} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
        {f : EuclideanSpace ℝ (Fin d) → ℝ}, ObjectiveAssumptions f m L M →
        ∀ {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
          {ξ : Z → EuclideanSpace ℝ (Fin d)} (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b),
          sigmaM P π ξ = σM →
        ∀ α ∈ Set.Ioc (0 : ℝ) α_star,
          (∃! Pi_α : Measure (EuclideanSpace ℝ (Fin d) × Z),
            IsProbabilityMeasure Pi_α ∧
            ProbabilityTheory.Kernel.Invariant
              (unscaledSgdKernel f P ξ α hnoise.hξ_meas) Pi_α) ∧
          ∀ Pi_α : Measure (EuclideanSpace ℝ (Fin d) × Z),
            IsProbabilityMeasure Pi_α →
            ProbabilityTheory.Kernel.Invariant
              (unscaledSgdKernel f P ξ α hnoise.hξ_meas) Pi_α →
              Pi_α.map Prod.snd = π ∧
              wOne (Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer f)))
                (targetGaussian f P π ξ) ≤ C * Real.sqrt α ∧
              wOne (Pi_α.map Prod.fst)
                (ProbabilityTheory.multivariateGaussian (minimizer f)
                  (α • targetSigma f P π ξ)) ≤ C * α := by
  have hL : 0 < L := lt_of_lt_of_le hm hmL
  refine ⟨mainAlphaStar m L C_Z ρ, mainAlphaStar_pos hm hL C_Z ρ,
    mainConst m L M b C_Z ρ σM, mainConst_nonneg hm hmL hM hb hCZ hρ hpos, ?_⟩
  intro Z _ _ _ _ f hf P _ π _ ξ hnoise hσ α ⟨hα0, hα_star⟩
  have hαc : α ≤ blockContractAlpha m L C_Z ρ := hα_star.trans (min_le_left _ _)
  have hpos' : (sigmaM P π ξ).PosDef := hσ ▸ hpos
  refine ⟨existsUnique_invariant_unscaledSgdKernel hf hnoise hα0 hαc, ?_⟩
  intro Pi_α hPi_prob hPi_inv
  have hPi_eq : Pi_α = unscaledInvariantLaw f P π ξ α hnoise.hinv :=
    eq_unscaledInvariantLaw_of_invariant hf hnoise hα0 hαc hPi_inv
  rw [hPi_eq]
  have hmain := unscaledInvariantLaw_wOne_le hf hnoise hpos' hα0 hα_star
  rw [hσ] at hmain
  exact hmain

/-- Non-vacuity witness for `thm_main`: the scalar quadratic `quadObj` (`m = L = 1, M = 0`) and
the 4-state Rademacher Markovian noise model (`C_Z = 1, ρ = 1/2, b = 2, Σ_M = 5/2`) satisfy all
hypotheses of `thm_main` simultaneously, yielding genuine stationary `W_1` convergence on a
nondegenerate `d = 1` Markovian SGD chain. -/
theorem nonvacuous_thm_main :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : PolishSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (P : Kernel Z Z) (_ : IsMarkovKernel P)
      (π : Measure Z) (_ : IsProbabilityMeasure π)
      (ξ : Z → EuclideanSpace ℝ (Fin 1)) (hξ : Measurable ξ)
      (m L M b C_Z ρ α_star C : ℝ),
      0 < m ∧ m ≤ L ∧ 0 ≤ M ∧ 0 < b ∧ 0 ≤ C_Z ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < α_star ∧ 0 ≤ C ∧
      ObjectiveAssumptions f m L M ∧
      MarkovNoiseAssumptions P π ξ C_Z ρ b ∧
      (sigmaM P π ξ).PosDef ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α_star,
        ∃ Pi_α : Measure (EuclideanSpace ℝ (Fin 1) × Z),
          IsProbabilityMeasure Pi_α ∧
          ProbabilityTheory.Kernel.Invariant
            (unscaledSgdKernel f P ξ α hξ) Pi_α ∧
          Pi_α.map Prod.snd = π ∧
          wOne (Pi_α.map (fun p ↦ (Real.sqrt α)⁻¹ • (p.1 - minimizer f)))
            (targetGaussian f P π ξ) ≤ C * Real.sqrt α ∧
          wOne (Pi_α.map Prod.fst)
            (ProbabilityTheory.multivariateGaussian (minimizer f)
              (α • targetSigma f P π ξ)) ≤ C * α := by
  obtain ⟨α_star, hα_star_pos, C, hC_nn, hmain⟩ :=
    thm_main (d := 1) zero_lt_one le_rfl le_rfl (by norm_num : (0 : ℝ) ≤ 2) zero_le_one
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
      (sigmaM rademacherPairKernel rademacherPairPi rademacherXi) posDef_sigmaM_rademacher
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    quadObj, rademacherPairKernel, inferInstance, rademacherPairPi, inferInstance, rademacherXi,
    measurable_rademacherXi, 1, 1, 0, 2, 1, 1 / 2, α_star, C,
    zero_lt_one, le_rfl, le_rfl, by norm_num, zero_le_one, ⟨by norm_num, by norm_num⟩,
    hα_star_pos, hC_nn, objectiveAssumptions_quadObj, markovNoiseAssumptions_rademacher,
    posDef_sigmaM_rademacher, fun α hα ↦ ?_⟩
  obtain ⟨⟨Pi_α, ⟨hprob, hinv⟩, _⟩, hprop⟩ :=
    hmain objectiveAssumptions_quadObj markovNoiseAssumptions_rademacher rfl α hα
  exact ⟨Pi_α, hprob, hinv, hprop Pi_α hprob hinv⟩

end MainTheorem

end Papers.arxiv_2609_39144

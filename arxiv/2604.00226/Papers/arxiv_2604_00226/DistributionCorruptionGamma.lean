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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.DistributionCorruption
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import PaperLib.Analysis.Variational.MoscoConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.ConstrainedRockafellians
import Papers.arxiv_2604_00226.CorruptedPullback
import Papers.arxiv_2604_00226.SmoothingStability
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Section 5.2 (Theorem 5.3): Weak-Strong `Γ`-Convergence for Distribution Corruption

This module formalizes Theorem 5.3 of Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`,
`Preprint.tex`, lines 1832–1841): weak-strong `Γ`-convergence of the distribution-corrupted
Rockafellian functionals `Φ_ε^δ` (`smoothedDistCorruptedRockafellianOn`) to `Φ^δ`
(`smoothedDistRockafellianOn`) under `WeakSolutionMapAssump μ s` (Assumption 5.1) and
`θ_n * H_T (ρ - ρ_n) → 0`, together with its paper-domain specialization, minimizer
preservation, and non-degenerate joint-hypothesis witness.

## Main declarations

* `Papers.«arxiv-2604.00226».tendsto_distCorruptions_of_penalty`,
  `Papers.«arxiv-2604.00226».ws_dist_gamma_liminf_case_zero`,
  `Papers.«arxiv-2604.00226».ws_dist_gamma_liminf_case_ne`,
  `Papers.«arxiv-2604.00226».ws_dist_gamma_limsup`.
* `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedDistCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedDistCorruptedRockafellian_paperDomains`,
  `Papers.«arxiv-2604.00226».tendsto_dist_minimizers_weakStrongGamma`,
  `Papers.«arxiv-2604.00226».witness_weakStrongGamma_smoothedDistCorruptedRockafellian`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.2 (lines 1832–1841): Theorem 5.3.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Convergence of corrupted densities from the penalty decay -/

section DistPenaltyConvergence

/-- If `θ_n → +∞` and `θ_n * H_T (ρ - ρ_n) → 0` under `PenaltyAssump H_T`, then `ρ_n → ρ`
strongly in `L^q(Ξ, μ)`. -/
theorem tendsto_distCorruptions_of_penalty {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {H_T : Lp ℝ q μ → ℝ} (hH : PenaltyAssump H_T)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} {ρ_n : ℕ → Lp ℝ q μ}
    (hpen : Tendsto (fun n ↦ θ n * H_T (ρ - ρ_n n)) atTop (𝓝 0)) :
    Tendsto ρ_n atTop (𝓝 ρ) := by
  have hH_zero : Tendsto (fun n ↦ H_T (ρ - ρ_n n)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ (θ n)⁻¹ * (θ n * H_T (ρ - ρ_n n))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hθ).mul hpen
    refine hdiv.congr' ?_
    filter_upwards [hθ.eventually_gt_atTop 0] with n hn
    rw [inv_mul_cancel_left₀ hn.ne']
  have hdiff := hH.tendsto_zero_of_tendsto_zero _ hH_zero
  simpa using (tendsto_const_nhds (x := ρ)).sub hdiff

end DistPenaltyConvergence

/-! ### Theorem 5.3: Weak-strong `Γ`-convergence under `WeakSolutionMapAssump` -/

section DistWeakStrongGamma

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]

/-- Weak-strong `liminf` bound in Theorem 5.3 when `t = 0`, using only `WeakSolutionMapAssump`. -/
theorem ws_dist_gamma_liminf_case_zero
    {ℙ μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Ξ_n : ℕ → Set Ξ} (hΞ_meas : ∀ n, MeasurableSet (Ξ_n n))
    (hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1))
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZad_seqClosed : TauCeti.IsWeakSeqClosed Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {ρ_n : ℕ → Lp ℝ q μ} (hρ_lim : Tendsto ρ_n atTop (𝓝 ρ))
    {H_T : Lp ℝ q μ → ℝ} (hH : PenaltyAssump H_T)
    {D_t : ℕ → Set (Lp ℝ q μ)} (hD_t_sub : ∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t))
    {z : Z} {γ : ℝ} {z_n : ℕ → Z} {γ_n : ℕ → ℝ} {t_n : ℕ → Lp ℝ q μ}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (hγ : Tendsto γ_n atTop (𝓝 γ)) (ht : Tendsto t_n atTop (𝓝 0)) :
    smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s ((z, γ), 0) ≤
      liminf (fun n ↦ smoothedDistCorruptedRockafellianOn Z_ad μ q (Ξ_n n) ζ δ κ (θ n)
        f₀ g s (ρ_n n) H_T (D_t n) ((z_n n, γ_n n), t_n n)) atTop := by
  set F : ℕ → EReal := fun n ↦
    smoothedDistCorruptedRockafellianOn Z_ad μ q (Ξ_n n) ζ δ κ (θ n) f₀ g s (ρ_n n) H_T
      (D_t n) ((z_n n, γ_n n), t_n n)
  by_cases htop : liminf F atTop = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_liminf (F := F)
  have hlt_top : ∀ᶠ k in atTop, F (φ k) < ⊤ :=
    hφ_lim.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr htop))
  have hz_mem : ∀ᶠ k in atTop, z_n (φ k) ∈ Z_ad := by
    filter_upwards [hlt_top] with k hk
    by_contra hnot
    rw [show F (φ k) = ⊤ from smoothedDistCorruptedRockafellianOn_of_notMem hnot] at hk
    exact lt_irrefl (⊤ : EReal) hk
  have ht_mem : ∀ᶠ k in atTop, t_n (φ k) ∈ D_t (φ k) := by
    filter_upwards [hlt_top, hz_mem] with k hk hzk
    by_contra hnot
    have hnot_top : F (φ k) = ⊤ := by
      dsimp only [F]
      rw [smoothedDistCorruptedRockafellianOn_of_mem hzk,
        smoothedDistCorruptedRockafellian_eq_top_of_notMem hκ hfg.proper_f₀ g s (ρ_n (φ k)) H_T
          (D_t (φ k)) ((z_n (φ k), γ_n (φ k)), t_n (φ k)) hnot]
    rw [hnot_top] at hk
    exact lt_irrefl (⊤ : EReal) hk
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hz_mem.and ht_mem)
  let φ' : ℕ → ℕ := fun k ↦ φ (k + K)
  have hφ'_mono : StrictMono φ' := fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab K)
  have hφ'_lim : Tendsto (fun k ↦ F (φ' k)) atTop (𝓝 (liminf F atTop)) :=
    hφ_lim.comp (tendsto_add_atTop_nat K)
  have hz_mem' : ∀ k, z_n (φ' k) ∈ Z_ad := fun k ↦ (hK (k + K) (Nat.le_add_left K k)).1
  have ht_mem' : ∀ k, t_n (φ' k) ∈ D_t (φ' k) := fun k ↦ (hK (k + K) (Nat.le_add_left K k)).2
  have hz_lim_mem : z ∈ Z_ad :=
    TauCeti.isWeakSeqClosed_iff.mp hZad_seqClosed hz_mem' (hz.comp hφ'_mono.tendsto_atTop)
  have hsum_ρ : Tendsto (fun k ↦ ρ_n (φ' k) + t_n (φ' k)) atTop (𝓝 ρ) := by
    simpa only [Function.comp_apply, add_zero] using (hρ_lim.comp hφ'_mono.tendsto_atTop).add
      (ht.comp hφ'_mono.tendsto_atTop)
  obtain ⟨ψ, hψ_mono, hψ_ρ, -⟩ := ae_tendsto_prod_subseq hsum_ρ hsum_ρ
  let σ : ℕ → ℕ := fun j ↦ φ' (ψ j)
  have hσ_mono : StrictMono σ := hφ'_mono.comp hψ_mono
  have hσ_lim : Tendsto (fun j ↦ F (σ j)) atTop (𝓝 (liminf F atTop)) :=
    hφ'_lim.comp hψ_mono.tendsto_atTop
  have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hfg.weakLsc_g
  have hcont_sm : Continuous (smoothPosPart ζ δ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothPosPart hζ hδ x).continuousAt
  have hae_s : ∀ᵐ ξ ∂μ,
      Tendsto (fun j ↦ toWeakSpace ℝ U (s ξ (z_n (σ j)))) atTop (𝓝 (toWeakSpace ℝ U (s ξ z))) :=
    hs.ae_weak_tendsto (hz.comp hσ_mono.tendsto_atTop)
  have hΞ_ind_σ : ∀ᵐ ξ ∂μ,
      Tendsto (fun j ↦ (Ξ_n (σ j)).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1) :=
    hΞ_ind.mono fun _ hξ ↦ hξ.comp hσ_mono.tendsto_atTop
  have hae_le : ∀ᵐ ξ ∂μ,
      ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ≤
        liminf (fun j ↦ (Ξ_n (σ j)).indicator
          (fun ξ ↦ ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ξ (z_n (σ j))) - γ_n (σ j)) *
              ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ) atTop := by
    have hnn_all : ∀ᵐ ξ ∂μ, ∀ j, 0 ≤ ((ρ_n (σ j) + t_n (σ j) : Lp ℝ q μ) : Ξ → ℝ) ξ :=
      ae_all_iff.mpr fun j ↦ hD_t_sub (σ j) (t_n (σ j)) (ht_mem' (ψ j))
    filter_upwards [hψ_ρ, hae_s, hρ_eq, hΞ_ind_σ, hnn_all] with ξ hξ_ρ hs_weak hρξ hΞξ hnn_ξ
    have hg_lim : (g (s ξ z) : EReal) ≤
        liminf (fun j ↦ (g (s ξ (z_n (σ j))) : EReal)) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_g hs_weak
    have hγ_lim : liminf (fun j ↦ (-γ_n (σ j) : EReal)) atTop = (-γ : EReal) :=
      ((continuous_coe_real_ereal.tendsto (-γ)).comp
        (hγ.comp hσ_mono.tendsto_atTop).neg).liminf_eq
    have hJ_lim : ((g (s ξ z) - γ : ℝ) : EReal) ≤
        liminf (fun j ↦ ((g (s ξ (z_n (σ j))) - γ_n (σ j) : ℝ) : EReal)) atTop := by
      have hadd := (add_le_add hg_lim hγ_lim.ge).trans EReal.le_liminf_add
      simpa only [Pi.add_def, sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using hadd
    have hsm_lim : (smoothPosPart ζ δ (g (s ξ z) - γ) : EReal) ≤
        liminf (fun j ↦ (smoothPosPart ζ δ (g (s ξ (z_n (σ j))) - γ_n (σ j)) : EReal)) atTop :=
      smoothPosPart_le_liminf_of_le_liminf hζ hδ hJ_lim
    have hρ_lim_rn : Tendsto (fun j ↦ ((ρ_n (σ j) + t_n (σ j) : Lp ℝ q μ) : Ξ → ℝ) ξ)
        atTop (𝓝 (rnDensity ℙ μ ξ)) := by
      simpa only [hρξ] using hξ_ρ
    have hχρ_lim : Tendsto
        (fun j ↦ (Ξ_n (σ j)).indicator (fun _ ↦ (1 : ℝ)) ξ * ((ρ_n (σ j) + t_n (σ j)) ξ))
        atTop (𝓝 (rnDensity ℙ μ ξ)) := by
      have hreal := hΞξ.mul hρ_lim_rn
      rwa [one_mul] at hreal
    have hv_nn : ∀ j, 0 ≤ (Ξ_n (σ j)).indicator (fun _ ↦ (1 : ℝ)) ξ *
        ((ρ_n (σ j) + t_n (σ j)) ξ) := fun j ↦
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hnn_ξ j)
    have hmul := ofReal_mul_le_liminf_ofReal (smoothPosPart_nonneg hζ hδ _)
      (fun _ ↦ smoothPosPart_nonneg hζ hδ _) (rnDensity_nonneg ℙ μ ξ) hv_nn hsm_lim hχρ_lim
    refine hmul.trans_eq (liminf_congr (Eventually.of_forall fun j ↦ ?_))
    by_cases hmem : ξ ∈ Ξ_n (σ j)
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, one_mul]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul, mul_zero,
        ENNReal.ofReal_zero]
  have hmeas_int : ∀ j, AEMeasurable (fun ξ ↦ (Ξ_n (σ j)).indicator
      (fun ξ ↦ ENNReal.ofReal
        (smoothPosPart ζ δ (g (s ξ (z_n (σ j))) - γ_n (σ j)) *
          ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ) μ := fun j ↦
    ((ENNReal.measurable_ofReal.comp
      ((hcont_sm.measurable.comp ((hg_meas.comp (hs.measurable_fst _)).sub measurable_const)).mul
        (Lp.stronglyMeasurable _).measurable)).indicator (hΞ_meas (σ j))).aemeasurable
  have hfatou_enn :
      ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ ≤
        liminf (fun j ↦ ∫⁻ ξ in Ξ_n (σ j),
          ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ (z_n (σ j))) - γ_n (σ j)) *
            ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ) atTop := by
    calc ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ
        ≤ ∫⁻ ξ, liminf (fun j ↦ (Ξ_n (σ j)).indicator (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ) atTop ∂μ :=
          lintegral_mono_ae hae_le
      _ ≤ liminf (fun j ↦ ∫⁻ ξ, (Ξ_n (σ j)).indicator (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ ∂μ) atTop :=
          lintegral_liminf_le' hmeas_int
      _ = liminf (fun j ↦ ∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ) atTop :=
          liminf_congr (Eventually.of_forall fun j ↦
            lintegral_indicator (hΞ_meas (σ j)) _)
  have hfatou_ereal :
      (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) ≤
        liminf (fun j ↦ (κ : EReal) *
          ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ :
            ℝ≥0∞) : EReal)) atTop := by
    have hfatou_ereal0 :
        ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) ≤
          liminf (fun j ↦ ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ :
            ℝ≥0∞) : EReal)) atTop := by
      rw [← coe_ennreal_liminf_eq_gamma]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfatou_enn
    have h1 := mul_le_mul_of_nonneg_left hfatou_ereal0 (EReal.coe_nonneg.mpr hκ)
    rwa [← EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hκ)
      (EReal.coe_ne_top κ)] at h1
  have hf₀_lim : f₀ z ≤ liminf (fun j ↦ f₀ (z_n (σ j))) atTop :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_f₀ (hz.comp hσ_mono.tendsto_atTop)
  have hγ_lim' : (γ : EReal) ≤ liminf (fun j ↦ (γ_n (σ j) : EReal)) atTop :=
    ((continuous_coe_real_ereal.tendsto γ).comp (hγ.comp hσ_mono.tendsto_atTop)).liminf_eq.ge
  have hpen_lim : (0 : EReal) ≤
      liminf (fun j ↦ ((θ (σ j) * H_T (t_n (σ j)) : ℝ) : EReal)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(hθ.comp hσ_mono.tendsto_atTop).eventually_ge_atTop 0] with j hj
    exact EReal.coe_nonneg.mpr (mul_nonneg (by simpa using hj) (hH.nonneg _))
  have hcomb : smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s ((z, γ), 0) ≤
      liminf (fun j ↦ F (σ j)) atTop := by
    rw [smoothedDistRockafellianOn_of_mem (p := ((z, γ), 0)) hz_lim_mem,
      smoothedDistRockafellian_zero, smoothedObj_def, controlObj_mk]
    simp_rw [reducedObj_apply]
    calc f₀ z + (γ : EReal) +
          (κ : EReal) *
            ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
              ℝ≥0∞) : EReal)
        = f₀ z + (γ : EReal) +
            (κ : EReal) *
              ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
                ℝ≥0∞) : EReal) + 0 := (add_zero _).symm
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j))) atTop + liminf (fun j ↦ (γ_n (σ j) : EReal)) atTop +
            liminf (fun j ↦ (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ :
                ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H_T (t_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add (add_le_add (add_le_add hf₀_lim hγ_lim') hfatou_ereal) hpen_lim
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal)) atTop +
            liminf (fun j ↦ (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ :
                ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H_T (t_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add (add_le_add EReal.le_liminf_add le_rfl) le_rfl
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal) +
            (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ :
                ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H_T (t_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add EReal.le_liminf_add le_rfl
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal) +
            (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ξ (z_n (σ j))) - γ_n (σ j)) * ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ :
                ℝ≥0∞) : EReal) +
            ((θ (σ j) * H_T (t_n (σ j)) : ℝ) : EReal)) atTop := EReal.le_liminf_add
      _ ≤ liminf (fun j ↦ F (σ j)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
          have hz_j : z_n (σ j) ∈ Z_ad := hz_mem' (ψ j)
          dsimp only [F]
          rw [smoothedDistCorruptedRockafellianOn_of_mem
              (p := ((z_n (σ j), γ_n (σ j)), t_n (σ j))) hz_j,
            smoothedDistCorruptedRockafellian_def]
          exact le_add_of_nonneg_right (TauCeti.erealIndicator_nonneg (D_t (σ j)) (t_n (σ j)))
  exact hcomb.trans_eq hσ_lim.liminf_eq

omit [MeasurableSpace U] [OpensMeasurableSpace U] in
/-- Weak-strong `liminf` bound in Theorem 5.3 when `t ≠ 0`. -/
theorem ws_dist_gamma_liminf_case_ne
    (ℙ : Measure Ξ) {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Ξ_n : ℕ → Set Ξ} {ζ : ℝ → ℝ} {δ κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ_n : ℕ → Lp ℝ q μ} {H_T : Lp ℝ q μ → ℝ} (hH : PenaltyAssump H_T)
    {D_t : ℕ → Set (Lp ℝ q μ)}
    {z : Z} {γ : ℝ} {t : Lp ℝ q μ}
    {z_n : ℕ → Z} {γ_n : ℕ → ℝ} {t_n : ℕ → Lp ℝ q μ}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (hγ : Tendsto γ_n atTop (𝓝 γ)) (ht : Tendsto t_n atTop (𝓝 t)) (hne : t ≠ 0) :
    smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s ((z, γ), t) ≤
      liminf (fun n ↦ smoothedDistCorruptedRockafellianOn Z_ad μ q (Ξ_n n) ζ δ κ (θ n)
        f₀ g s (ρ_n n) H_T (D_t n) ((z_n n, γ_n n), t_n n)) atTop := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hz.isBounded_range_of_toWeakSpace
  let B : Set Z := Metric.closedBall (0 : Z) (max R 0)
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  have hB_closed : TauCeti.IsWeakSeqClosed B :=
    Metric.isClosed_closedBall.isWeakSeqClosed_of_convex (convex_closedBall (0 : Z) (max R 0))
  have hf₀_ne_bot : (⨅ w ∈ B, f₀ w) ≠ ⊥ :=
    TauCeti.iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn hZ hB_ne hB_closed
      (hfg.weakLsc_f₀.isWeakSeqLowerSemicontinuousOn B)
      (Or.inl Metric.isBounded_closedBall)
      fun w _ ↦ (TauCeti.isProper_iff.mp hfg.proper_f₀).1 w
  obtain ⟨m₀, hm₀⟩ := exists_lower_bound_on_of_iInf_ne_bot hf₀_ne_bot
  have hzm₀ : ∀ n, (m₀ : EReal) ≤ f₀ (z_n n) := fun n ↦ by
    apply hm₀ (z_n n)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR (z_n n) (mem_range_self n)).trans (le_max_left R 0)
  have hpen_top : liminf (fun n ↦ ((θ n * H_T (t_n n) : ℝ) : EReal)) atTop = ⊤ :=
    liminf_mul_penalty_eq_top hH hθ ht hne
  have hγ_ev : ∀ᶠ n in atTop, γ - 1 ≤ γ_n n :=
    hγ.eventually (Ici_mem_nhds (sub_one_lt γ))
  have hrest_lb : ((m₀ + (γ - 1) : ℝ) : EReal) ≤
      liminf (fun n ↦
        TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ξ (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
            ℝ≥0∞) : EReal) +
          TauCeti.erealIndicator (D_t n) (t_n n)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hγ_ev] with n hγn
    have hterm1 : ((m₀ + (γ - 1) : ℝ) : EReal) ≤
        TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) := by
      rw [EReal.coe_add]
      have h1 : (m₀ : EReal) ≤ TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) :=
        (hzm₀ n).trans (le_add_of_nonneg_left (TauCeti.erealIndicator_nonneg Z_ad (z_n n)))
      exact add_le_add h1 (EReal.coe_le_coe_iff.mpr hγn)
    have hκ_nn : (0 : EReal) ≤ (κ : EReal) *
        ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
          (smoothPosPart ζ δ (g (s ξ (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
          ℝ≥0∞) : EReal) :=
      mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg _)
    exact (hterm1.trans (le_add_of_nonneg_right hκ_nn)).trans
      (le_add_of_nonneg_right (TauCeti.erealIndicator_nonneg (D_t n) (t_n n)))
  have hrest_ne_bot :
      liminf (fun n ↦
        TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ξ (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
            ℝ≥0∞) : EReal) +
          TauCeti.erealIndicator (D_t n) (t_n n)) atTop ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) hrest_lb).ne'
  have hsum_top := EReal.liminf_add_top_of_ne_bot hpen_top hrest_ne_bot
  have hcongr : (fun n ↦ ((θ n * H_T (t_n n) : ℝ) : EReal) +
      (TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
        (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
          (smoothPosPart ζ δ (g (s ξ (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
          ℝ≥0∞) : EReal) +
        TauCeti.erealIndicator (D_t n) (t_n n))) =
      fun n ↦ smoothedDistCorruptedRockafellianOn Z_ad μ q (Ξ_n n) ζ δ κ (θ n) f₀ g s
        (ρ_n n) H_T (D_t n) ((z_n n, γ_n n), t_n n) := by
    ext n
    by_cases hzn : z_n n ∈ Z_ad
    · rw [smoothedDistCorruptedRockafellianOn_of_mem hzn, smoothedDistCorruptedRockafellian_def,
        TauCeti.erealIndicator_of_mem hzn, zero_add]
      abel
    · rw [smoothedDistCorruptedRockafellianOn_of_notMem hzn, TauCeti.erealIndicator_of_notMem hzn]
      have hne_bot :
          ((θ n * H_T (t_n n) : ℝ) : EReal) ≠ ⊥ ∧
          (γ_n n : EReal) ≠ ⊥ ∧
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ξ (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
            ℝ≥0∞) : EReal) ≠ ⊥ ∧
          TauCeti.erealIndicator (D_t n) (t_n n) ≠ ⊥ :=
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _,
          ereal_mul_ne_bot_of_nonneg hκ _, TauCeti.erealIndicator_ne_bot _ _⟩
      have hadd1 : ⊤ + f₀ (z_n n) = (⊤ : EReal) :=
        EReal.top_add_of_ne_bot ((TauCeti.isProper_iff.mp hfg.proper_f₀).1 (z_n n))
      have hadd2 : (⊤ : EReal) + (γ_n n : EReal) = ⊤ :=
        EReal.top_add_coe _
      have hadd3 : (⊤ : EReal) + (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
          (smoothPosPart ζ δ (g (s ξ (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
          ℝ≥0∞) : EReal) = ⊤ := EReal.top_add_of_ne_bot hne_bot.2.2.1
      have hadd4 : (⊤ : EReal) + TauCeti.erealIndicator (D_t n) (t_n n) = ⊤ :=
        EReal.top_add_of_ne_bot hne_bot.2.2.2
      rw [hadd1, hadd2, hadd3, hadd4, EReal.add_top_of_ne_bot hne_bot.1]
  rw [Pi.add_def, hcongr] at hsum_top
  rw [hsum_top]
  exact le_top

/-- Strong recovery sequence construction for Theorem 5.3. -/
theorem ws_dist_gamma_limsup
    {ℙ μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Ξ_n : ℕ → Set Ξ} (hΞ_meas : ∀ n, MeasurableSet (Ξ_n n))
    (hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1))
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {ρ_n : ℕ → Lp ℝ q μ} (hρ_lim : Tendsto ρ_n atTop (𝓝 ρ))
    {H_T : Lp ℝ q μ → ℝ} (hpen : Tendsto (fun n ↦ θ n * H_T (ρ - ρ_n n)) atTop (𝓝 0))
    {D_t : ℕ → Set (Lp ℝ q μ)} (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n)
    (p : (Z × ℝ) × Lp ℝ q μ) :
    ∃ u : ℕ → (Z × ℝ) × Lp ℝ q μ,
      Tendsto u atTop (𝓝 p) ∧
      limsup (fun n ↦ smoothedDistCorruptedRockafellianOn Z_ad μ q (Ξ_n n) ζ δ κ (θ n) f₀ g s
        (ρ_n n) H_T (D_t n) (u n)) atTop ≤
        smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s p := by
  rcases p with ⟨⟨z, γ⟩, t⟩
  by_cases hmem : z ∈ Z_ad
  · by_cases hzero : t = 0
    · subst hzero
      let u : ℕ → (Z × ℝ) × Lp ℝ q μ := fun n ↦ ((z, γ), ρ - ρ_n n)
      refine ⟨u, ?_, ?_⟩
      · have h1 : Tendsto (fun n ↦ ρ - ρ_n n) atTop (𝓝 (0 : Lp ℝ q μ)) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := ρ)).sub hρ_lim
        exact (tendsto_const_nhds (x := (z, γ))).prodMk_nhds h1
      · by_cases htop :
            smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s ((z, γ), 0) = ⊤
        · rw [htop]
          exact le_top
        rw [smoothedDistRockafellianOn_of_mem (p := ((z, γ), 0)) hmem,
          smoothedDistRockafellian_zero, smoothedObj_def, controlObj_mk] at htop ⊢
        simp_rw [reducedObj_apply] at htop ⊢
        set F_rn : Ξ → ℝ≥0∞ := fun ξ ↦
          ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ)
        have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hfg.weakLsc_g
        have hF_meas : Measurable F_rn := by
          have hcont : Continuous (smoothPosPart ζ δ) :=
            continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothPosPart hζ hδ x).continuousAt
          exact ENNReal.measurable_ofReal.comp
            ((hcont.measurable.comp ((hg_meas.comp (hs.measurable_fst z)).sub measurable_const)).mul
              (measurable_rnDensity ℙ μ))
        have hu_eval : ∀ n,
            smoothedDistCorruptedRockafellianOn Z_ad μ q (Ξ_n n) ζ δ κ (θ n) f₀ g s
              (ρ_n n) H_T (D_t n) (u n) =
              f₀ z + (γ : EReal) +
                (κ : EReal) * ((∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ : ℝ≥0∞) : EReal) +
                ((θ n * H_T (ρ - ρ_n n) : ℝ) : EReal) := by
          intro n
          have hlint :
              ∫⁻ ξ in Ξ_n n, ENNReal.ofReal
                (smoothPosPart ζ δ (g (s ξ z) - γ) * ((ρ_n n + (ρ - ρ_n n)) ξ)) ∂μ =
              ∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ := by
            refine setLIntegral_congr_fun_ae (hΞ_meas n) ?_
            filter_upwards [hρ_eq, Lp.coeFn_add (ρ_n n) (ρ - ρ_n n)] with ξ hρξ _ _
            have hρ_rn : ((ρ_n n + (ρ - ρ_n n) : Lp ℝ q μ) : Ξ → ℝ) ξ = rnDensity ℙ μ ξ := by
              rw [add_sub_cancel] at *
              exact hρξ
            rw [hρ_rn]
          dsimp only [u]
          rw [smoothedDistCorruptedRockafellianOn_of_mem (p := ((z, γ), ρ - ρ_n n)) hmem,
            smoothedDistCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem (hD_t_mem n),
            add_zero, hlint]
        simp_rw [hu_eval]
        have hpen_ereal :
            Tendsto (fun n ↦ ((θ n * H_T (ρ - ρ_n n) : ℝ) : EReal)) atTop (𝓝 0) := by
          simpa only [EReal.coe_zero] using (EReal.tendsto_coe).mpr hpen
        rcases eq_or_lt_of_le hκ with rfl | hκ_pos
        · simp only [EReal.coe_zero, zero_mul, add_zero]
          have hlim : Tendsto (fun n ↦ f₀ z + (γ : EReal) +
              ((θ n * H_T (ρ - ρ_n n) : ℝ) : EReal)) atTop (𝓝 (f₀ z + (γ : EReal))) := by
            have h := (EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0))
              (.inr (EReal.coe_ne_top 0))).tendsto.comp
              ((tendsto_const_nhds (x := f₀ z + (γ : EReal))).prodMk_nhds hpen_ereal)
            simpa only [Function.comp_def, add_zero] using h
          exact hlim.limsup_eq.le
        · have hf₀_ne_top : f₀ z ≠ ⊤ := by
            intro hfz
            apply htop
            rw [hfz, EReal.top_add_coe, EReal.top_add_of_ne_bot (ereal_mul_ne_bot_of_nonneg hκ _)]
          have hI_ne_top : ∫⁻ ξ, F_rn ξ ∂μ ≠ ⊤ := by
            intro hI
            apply htop
            dsimp only [F_rn] at hI
            rw [hI, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hκ_pos,
              EReal.add_top_of_ne_bot
                (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hfg.proper_f₀).1 z)
                  (EReal.coe_ne_bot γ))]
          have hI_lim : Tendsto (fun n ↦ ∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ) atTop
              (𝓝 (∫⁻ ξ, F_rn ξ ∂μ)) :=
            setLIntegral_indicator_tendsto hΞ_meas hΞ_ind hF_meas.aemeasurable hI_ne_top
          have hI_ereal :
              Tendsto (fun n ↦ (κ : EReal) * ((∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ : ℝ≥0∞) : EReal))
                atTop (𝓝 ((κ : EReal) * ((∫⁻ ξ, F_rn ξ ∂μ : ℝ≥0∞) : EReal))) :=
            EReal.Tendsto.const_mul (coe_ennreal_tendsto_iff.mpr hI_lim)
              (Or.inl (EReal.coe_ne_bot κ)) (Or.inl (EReal.coe_ne_top κ))
          have hsum1 :
              Tendsto (fun n ↦ f₀ z + (γ : EReal) +
                (κ : EReal) * ((∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ : ℝ≥0∞) : EReal)) atTop
                (𝓝 (f₀ z + (γ : EReal) +
                  (κ : EReal) * ((∫⁻ ξ, F_rn ξ ∂μ : ℝ≥0∞) : EReal))) :=
            (EReal.continuousAt_add
              (.inl (EReal.add_ne_top hf₀_ne_top (EReal.coe_ne_top γ)))
              (.inl (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hfg.proper_f₀).1 z)
                (EReal.coe_ne_bot γ)))).tendsto.comp
              (tendsto_const_nhds.prodMk_nhds hI_ereal)
          have hsum2 :
              Tendsto (fun n ↦ f₀ z + (γ : EReal) +
                (κ : EReal) * ((∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ : ℝ≥0∞) : EReal) +
                ((θ n * H_T (ρ - ρ_n n) : ℝ) : EReal)) atTop
                (𝓝 (f₀ z + (γ : EReal) +
                  (κ : EReal) * ((∫⁻ ξ, F_rn ξ ∂μ : ℝ≥0∞) : EReal))) := by
            have h := (EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0))
              (.inr (EReal.coe_ne_top 0))).tendsto.comp (hsum1.prodMk_nhds hpen_ereal)
            simpa only [Function.comp_def, add_zero] using h
          exact hsum2.limsup_eq.le
    · refine ⟨fun _ ↦ ((z, γ), t), tendsto_const_nhds, ?_⟩
      rw [smoothedDistRockafellianOn_of_mem (p := ((z, γ), t)) hmem,
        smoothedDistRockafellian_of_ne ℙ μ q ζ δ κ f₀ g s (z, γ) hzero]
      exact le_top
  · refine ⟨fun _ ↦ ((z, γ), t), tendsto_const_nhds, ?_⟩
    rw [smoothedDistRockafellianOn_of_notMem (p := ((z, γ), t)) hmem]
    exact le_top

/-- **Theorem 5.3 (Weak-strong `Γ`-convergence for distribution-only corruptions)**:
under `WeakSolutionMapAssump μ s` (Assumption 5.1), `ObjectiveAssump`, `MeasureChangeAssump`,
`SmoothingKernelAssump`, `ApproxSubspacesAssump`, `PenaltyAssump H_T`, `θ_n → +∞`, and
`θ_n * H_T (ρ - ρ_n) → 0`, the distribution-corrupted Rockafellians `Φ_n^δ` weak-strong
`Γ`-converge to `Φ^δ`. -/
theorem weakStrongGamma_smoothedDistCorruptedRockafellian
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {ρ_n : ℕ → Lp ℝ q μ} {H_T : Lp ℝ q μ → ℝ} (hH : PenaltyAssump H_T)
    (hpen : Tendsto (fun n ↦ θ n * H_T (ρ - ρ_n n)) atTop (𝓝 0))
    {D_t : ℕ → Set (Lp ℝ q μ)}
    (hD_t_sub : ∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t))
    (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n) :
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedDistCorruptedRockafellianOn Z_ad μ q (finiteMeasureApprox μ Ξtilde n) ζ δ
        κ (θ n) f₀ g s (ρ_n n) H_T (D_t n))
      (smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hΞ_meas : ∀ n, MeasurableSet (finiteMeasureApprox μ Ξtilde n) :=
    measurableSet_finiteMeasureApprox hΞ
  have hΞ_ind := ae_tendsto_indicator_finiteMeasureApprox hΞ
  have hρ_lim := tendsto_distCorruptions_of_penalty hH hθ hpen
  refine tendstoWeakStrongGamma_iff.mpr
    ⟨ws_dist_gamma_limsup hΞ_meas hΞ_ind hζ hδ hκ hs hfg hρ_eq hρ_lim hpen hD_t_mem, ?_⟩
  rintro ⟨z, γ⟩ t u v hu hv
  have hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n).1) atTop (𝓝 (toWeakSpace ℝ Z z)) :=
    (tendsto_toWeakSpace_prod_iff.mp hu).1
  have hγ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 γ) :=
    tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp hu).2
  by_cases hzero : t = 0
  · subst hzero
    exact ws_dist_gamma_liminf_case_zero hΞ_meas hΞ_ind hζ hδ hκ
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv) hs hfg hθ hρ_eq hρ_lim hH hD_t_sub
      hz hγ hv
  · exact ws_dist_gamma_liminf_case_ne ℙ hκ hZ hfg hθ hH hz hγ hv hzero

/-- Specialization of Theorem 5.3 to the paper's admissible perturbation sets
`D_t n = T_n n ∩ {t | ρ_n n + t ∈ probDensitySet μ q}`. -/
theorem weakStrongGamma_smoothedDistCorruptedRockafellian_paperDomains
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    (hρ_P : ρ ∈ probDensitySet μ q)
    {ρ_n : ℕ → Lp ℝ q μ} {T_n : ℕ → Submodule ℝ (Lp ℝ q μ)}
    (hρ_T : ∀ n, ρ ∈ T_n n) (hρn_T : ∀ n, ρ_n n ∈ T_n n)
    {H_T : Lp ℝ q μ → ℝ} (hH : PenaltyAssump H_T)
    (hpen : Tendsto (fun n ↦ θ n * H_T (ρ - ρ_n n)) atTop (𝓝 0)) :
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedDistCorruptedRockafellianOn Z_ad μ q (finiteMeasureApprox μ Ξtilde n) ζ δ
        κ (θ n) f₀ g s (ρ_n n) H_T
        ((T_n n : Set (Lp ℝ q μ)) ∩ {t | ρ_n n + t ∈ probDensitySet μ q}))
      (smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s) := by
  refine weakStrongGamma_smoothedDistCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed
    hZad_conv hs hfg hθ hρ_eq hH hpen (fun _ _ ht ↦ (mem_probDensitySet_iff.mp ht.2).1) fun n ↦ ?_
  refine ⟨(T_n n).sub_mem (hρ_T n) (hρn_T n), ?_⟩
  change ρ_n n + (ρ - ρ_n n) ∈ probDensitySet μ q
  rwa [add_sub_cancel]

/-- Minimizer preservation for Theorem 5.3 under weak-strong `Γ`-convergence. -/
theorem tendsto_dist_minimizers_weakStrongGamma
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {ρ_n : ℕ → Lp ℝ q μ} {H_T : Lp ℝ q μ → ℝ} (hH : PenaltyAssump H_T)
    (hpen : Tendsto (fun n ↦ θ n * H_T (ρ - ρ_n n)) atTop (𝓝 0))
    {D_t : ℕ → Set (Lp ℝ q μ)}
    (hD_t_sub : ∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t))
    (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n)
    {x_n : ℕ → Z × ℝ} {t_n : ℕ → Lp ℝ q μ} {xStar : Z × ℝ} {tStar : Lp ℝ q μ}
    (hmin : ∀ n,
      let _ : SigmaFinite μ := hμ.sigmaFinite
      IsMinOn (smoothedDistCorruptedRockafellianOn Z_ad μ q (finiteMeasureApprox μ Ξtilde n) ζ δ
        κ (θ n) f₀ g s (ρ_n n) H_T (D_t n)) univ (x_n n, t_n n))
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (Z × ℝ) (x_n n)) atTop
      (𝓝 (toWeakSpace ℝ (Z × ℝ) xStar)))
    (ht : Tendsto t_n atTop (𝓝 tStar)) :
    IsMinOn (smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s) univ (xStar, tStar) :=
  (weakStrongGamma_smoothedDistCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed hZad_conv
    hs hfg hθ hρ_eq hH hpen hD_t_sub hD_t_mem).isMinOn_univ_of_tendsto hmin hx ht

end DistWeakStrongGamma

/-! ### Non-degenerate joint-hypothesis non-vacuity witness for Theorem 5.3 -/

section DistGammaWitness

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 5.3
(`weakStrongGamma_smoothedDistCorruptedRockafellian_paperDomains`) on
`μ = volume.restrict (Icc (0 : ℝ) 1)` with `ℙ = μ`, constant density `ρ = 1`, nontrivial
perturbation sequence `ρ_n n = ρ + ((n : ℝ) + 1)⁻¹ • e₁` (`e₁ = 1_{[0, 1/2]} - 1_{[1/2, 1]}`),
`θ n = (n : ℝ) + 1`, and `H_T t = ‖t‖ ^ 2`. -/
theorem witness_weakStrongGamma_smoothedDistCorruptedRockafellian :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ (ℙ : Measure ℝ) (ρ : Lp ℝ 2 μ) (ρ_n : ℕ → Lp ℝ 2 μ)
      (T_n : ℕ → Submodule ℝ (Lp ℝ 2 μ)),
      let Ξtilde : ℕ → Set ℝ := fun _ ↦ univ
      let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
      let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
      let g : ℝ → ℝ := fun u ↦ u ^ 2
      let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
      let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
      let H_T : Lp ℝ 2 μ → ℝ := fun t ↦ ‖t‖ ^ 2
      MeasureChangeAssump ℙ μ ∧ ApproxSubspacesAssump μ Ξtilde ∧
      (ρ : ℝ → ℝ) =ᵐ[μ] rnDensity ℙ μ ∧ ρ ∈ probDensitySet μ 2 ∧
      (∀ n, ρ ∈ T_n n) ∧ (∀ n, ρ_n n ∈ T_n n) ∧
      PenaltyAssump H_T ∧
      Tendsto (fun n ↦ θ n * H_T (ρ - ρ_n n)) atTop (𝓝 0) ∧
      TendstoWeakStrongGamma
        (fun n ↦ smoothedDistCorruptedRockafellianOn Z_ad μ 2
          (finiteMeasureApprox μ Ξtilde n) chenMangasarianKernel 1 2 (θ n) f₀ g s (ρ_n n) H_T
          ((T_n n : Set (Lp ℝ 2 μ)) ∩ {t | ρ_n n + t ∈ probDensitySet μ 2}))
        (smoothedDistRockafellianOn Z_ad ℙ μ 2 chenMangasarianKernel 1 2 f₀ g s) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  let ℙ : Measure ℝ := μ.withDensity (fun _ ↦ 1)
  have hμ_change : MeasureChangeAssump ℙ μ := ⟨inferInstance, withDensity_absolutelyContinuous μ _⟩
  let ρ : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hρ_ae : (ρ : ℝ → ℝ) =ᵐ[μ] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hρ_rn : (ρ : ℝ → ℝ) =ᵐ[μ] rnDensity ℙ μ := by
    filter_upwards [hρ_ae, Measure.rnDeriv_withDensity μ (measurable_const (a := (1 : ℝ≥0∞)))]
      with ξ h1 h2
    rw [h1, rnDensity_def, h2, ENNReal.toReal_one]
  have hρ_P : ρ ∈ probDensitySet μ 2 := by
    refine mem_probDensitySet_iff.mpr ⟨hρ_ae.mono fun _ h ↦ h ▸ zero_le_one,
      (memLp_const (1 : ℝ)).ae_eq hρ_ae.symm, (Lp.memLp ρ).integrable (by norm_num), ?_⟩
    rw [integral_congr_ae hρ_ae, integral_const, Measure.real, hμ_univ, smul_eq_mul, mul_one,
      ENNReal.toReal_one]
  let A₁ : Set ℝ := Icc (0 : ℝ) (1 / 2)
  let A₂ : Set ℝ := Ioc (1 / 2 : ℝ) 1
  let f_e₁ : ℝ → ℝ := A₁.indicator (fun _ ↦ 1) - A₂.indicator (fun _ ↦ 1)
  have hf_e₁_meas : Measurable f_e₁ :=
    (measurable_const.indicator measurableSet_Icc).sub
      (measurable_const.indicator measurableSet_Ioc)
  have hf_e₁_mem : MemLp f_e₁ 2 μ := by
    refine MemLp.of_bound hf_e₁_meas.aestronglyMeasurable 2 (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f_e₁, Pi.sub_apply, indicator_apply]
    by_cases h1 : ξ ∈ A₁ <;> by_cases h2 : ξ ∈ A₂ <;> simp [h1, h2]
  let e₁ : Lp ℝ 2 μ := hf_e₁_mem.toLp f_e₁
  let ρ_n : ℕ → Lp ℝ 2 μ := fun n ↦ ρ + ((n : ℝ) + 1)⁻¹ • e₁
  let T_n : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun _ ↦ Submodule.span ℝ {ρ, e₁}
  let Ξtilde : ℕ → Set ℝ := fun _ ↦ univ
  have hΞ : ApproxSubspacesAssump μ Ξtilde :=
    { measurableSet := fun _ ↦ MeasurableSet.univ
      ae_tendsto_indicator := Eventually.of_forall fun _ ↦ by
        simp only [Ξtilde, indicator_univ]; exact tendsto_const_nhds }
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
  let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let H_T : Lp ℝ 2 μ → ℝ := fun t ↦ ‖t‖ ^ 2
  have hs : WeakSolutionMapAssump μ s :=
    { measurable_fst := fun _ ↦ measurable_id.add measurable_const
      ae_weak_tendsto := fun hz ↦ Eventually.of_forall fun _ ↦
        tendsto_toWeakSpace_real_iff.mpr
          (tendsto_const_nhds.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr
        ⟨fun z ↦ EReal.coe_ne_bot (z ^ 2), 0, EReal.coe_ne_top ((0 : ℝ) ^ 2)⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦
        ((EReal.tendsto_coe.mpr
          ((continuous_pow 2).continuousAt.tendsto.comp
            (tendsto_toWeakSpace_real_iff.mp hu))).liminf_eq).ge
      weakLsc_g := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun u v hv ↦
        ((EReal.tendsto_coe.mpr
          ((continuous_pow 2).continuousAt.tendsto.comp
            (tendsto_toWeakSpace_real_iff.mp hv))).liminf_eq).ge }
  have hθ : Tendsto θ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hH : PenaltyAssump H_T := penaltyAssump_norm_sq
  have hpen : Tendsto (fun n ↦ θ n * H_T (ρ - ρ_n n)) atTop (𝓝 0) := by
    have heq :
        (fun n ↦ θ n * H_T (ρ - ρ_n n)) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖e₁‖ ^ 2 := by
      ext n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [θ, ρ_n, sub_add_cancel_left, H_T, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow]
      field_simp [hpos.ne']
    rw [heq]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖e₁‖ ^ 2)
  have hρ_T : ∀ n, ρ ∈ T_n n := fun _ ↦ Submodule.subset_span (Set.mem_insert _ _)
  have hρn_T : ∀ n, ρ_n n ∈ T_n n := fun n ↦
    (T_n n).add_mem (hρ_T n)
      ((T_n n).smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  refine ⟨ℙ, ρ, ρ_n, T_n, hμ_change, hΞ, hρ_rn, hρ_P, hρ_T, hρn_T, hH, hpen, ?_⟩
  exact weakStrongGamma_smoothedDistCorruptedRockafellian_paperDomains hμ_change hΞ
    smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
    isClosed_Icc (convex_Icc (-1 : ℝ) 1) hs hfg hθ hρ_rn hρ_P hρ_T hρn_T hH hpen

end DistGammaWitness

end Papers.arxiv_2604_00226

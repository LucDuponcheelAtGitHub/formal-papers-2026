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
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SupportCorruption
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import PaperLib.Analysis.Variational.MoscoConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.ConstrainedRockafellians
import Papers.arxiv_2604_00226.CorruptedPullback
import Papers.arxiv_2604_00226.SmoothingStability
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Section 5.3 (Theorem 5.6): Weak-Strong `Γ`-Convergence for Support Corruption

This module formalizes Theorem 5.6 of Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`,
`Preprint.tex`, lines 1902–1914): weak-strong `Γ`-convergence of the support-corrupted
Rockafellian functionals `Φ_ε^δ` (`smoothedSupportCorruptedRockafellianOn`) to `Φ^δ`
(`smoothedSupportRockafellianOn`) under `θ_n → +∞` and `θ_n * H_bT (idT - η_n) → 0`, including
both the `ApproxSubspacesAssump` version and the direct `S_set = univ` version without
`ApproxSubspacesAssump` or `[IsFiniteMeasure μ]`, the symmetric-penalty corollary from
`θ_n * H_bT (η_n - idT) → 0` (`H_bT` even), paper-domain specialization, and minimizer preservation.

## Main declarations

* `Papers.«arxiv-2604.00226».tendsto_supportCorruptions_of_penalty`,
  `Papers.«arxiv-2604.00226».ws_support_gamma_liminf_case_zero`,
  `Papers.«arxiv-2604.00226».ws_support_gamma_liminf_case_ne`,
  `Papers.«arxiv-2604.00226».ws_support_gamma_limsup`.
* `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedSupportCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedSupportCorruptedRockafellian_univ`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedSupportCorruptedRockafellian_of_even`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedSupportCorruptedRockafellian_paperDomains`,
  `Papers.«arxiv-2604.00226».tendsto_support_minimizers_weakStrongGamma`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.3 (lines 1902–1914): Theorem 5.6.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Convergence of support corruptions from the penalty decay -/

section SupportPenaltyConvergence

/-- If `θ_n → +∞` and `θ_n * H_bT (idT - η_n) → 0` under `PenaltyAssump H_bT`, then
`η_n → idT` strongly in `L^{q'}(Ξ, μ)`. -/
theorem tendsto_supportCorruptions_of_penalty {Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] {μ : Measure Ξ} {q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {idT : Lp Ξ q' μ} {η_n : ℕ → Lp Ξ q' μ}
    (hpen : Tendsto (fun n ↦ θ n * H_bT (idT - η_n n)) atTop (𝓝 0)) :
    Tendsto η_n atTop (𝓝 idT) := by
  have hH_zero : Tendsto (fun n ↦ H_bT (idT - η_n n)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ (θ n)⁻¹ * (θ n * H_bT (idT - η_n n))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hθ).mul hpen
    refine hdiv.congr' ?_
    filter_upwards [hθ.eventually_gt_atTop 0] with n hn
    rw [inv_mul_cancel_left₀ hn.ne']
  have hdiff := hH.tendsto_zero_of_tendsto_zero _ hH_zero
  simpa using (tendsto_const_nhds (x := idT)).sub hdiff

end SupportPenaltyConvergence

/-! ### Theorem 5.6: Weak-strong `Γ`-convergence for support-only corruption -/

section SupportWeakStrongGamma

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ] [BorelSpace Ξ]
  [NormedSpace ℝ Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]

/-- Weak-strong `liminf` bound in Theorem 5.6 when `tb = 0`. -/
theorem ws_support_gamma_liminf_case_zero
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {Ξ_n : ℕ → Set Ξ} (hΞ_meas : ∀ n, MeasurableSet (Ξ_n n))
    (hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1))
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZad_seqClosed : TauCeti.IsWeakSeqClosed Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {η_n : ℕ → Lp Ξ q' μ} (hη_lim : Tendsto η_n atTop (𝓝 idT))
    {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    {D_tb : ℕ → Set (Lp Ξ q' μ)}
    {z : Z} {γ : ℝ} {z_n : ℕ → Z} {γ_n : ℕ → ℝ} {tb_n : ℕ → Lp Ξ q' μ}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (hγ : Tendsto γ_n atTop (𝓝 γ)) (htb : Tendsto tb_n atTop (𝓝 0)) :
    smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s ((z, γ), 0) ≤
      liminf (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n)
        f₀ g s ρ (η_n n) H_bT (D_tb n) ((z_n n, γ_n n), tb_n n)) atTop := by
  set F : ℕ → EReal := fun n ↦
    smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s ρ
      (η_n n) H_bT (D_tb n) ((z_n n, γ_n n), tb_n n)
  by_cases htop : liminf F atTop = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_liminf (F := F)
  have hlt_top : ∀ᶠ k in atTop, F (φ k) < ⊤ :=
    hφ_lim.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr htop))
  have hz_mem : ∀ᶠ k in atTop, z_n (φ k) ∈ Z_ad := by
    filter_upwards [hlt_top] with k hk
    by_contra hnot
    rw [show F (φ k) = ⊤ from smoothedSupportCorruptedRockafellianOn_of_notMem hnot] at hk
    exact lt_irrefl (⊤ : EReal) hk
  obtain ⟨K, hK⟩ := eventually_atTop.mp hz_mem
  let φ' : ℕ → ℕ := fun k ↦ φ (k + K)
  have hφ'_mono : StrictMono φ' := fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab K)
  have hφ'_lim : Tendsto (fun k ↦ F (φ' k)) atTop (𝓝 (liminf F atTop)) :=
    hφ_lim.comp (tendsto_add_atTop_nat K)
  have hz_mem' : ∀ k, z_n (φ' k) ∈ Z_ad := fun k ↦ hK (k + K) (Nat.le_add_left K k)
  have hz_lim_mem : z ∈ Z_ad :=
    TauCeti.isWeakSeqClosed_iff.mp hZad_seqClosed hz_mem' (hz.comp hφ'_mono.tendsto_atTop)
  have hsum_η : Tendsto (fun k ↦ η_n (φ' k) + tb_n (φ' k)) atTop (𝓝 idT) := by
    simpa only [Function.comp_apply, add_zero] using (hη_lim.comp hφ'_mono.tendsto_atTop).add
      (htb.comp hφ'_mono.tendsto_atTop)
  obtain ⟨ψ, hψ_mono, hψ_η, -⟩ := ae_tendsto_prod_subseq hsum_η hsum_η
  let σ : ℕ → ℕ := fun j ↦ φ' (ψ j)
  have hσ_mono : StrictMono σ := hφ'_mono.comp hψ_mono
  have hσ_lim : Tendsto (fun j ↦ F (σ j)) atTop (𝓝 (liminf F atTop)) :=
    hφ'_lim.comp hψ_mono.tendsto_atTop
  have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hfg.weakLsc_g
  have hΞ_ind_σ : ∀ᵐ ξ ∂μ,
      Tendsto (fun j ↦ (Ξ_n (σ j)).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1) :=
    hΞ_ind.mono fun _ hξ ↦ hξ.comp hσ_mono.tendsto_atTop
  have hae_le : ∀ᵐ ξ ∂μ,
      ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ≤
        liminf (fun j ↦ (Ξ_n (σ j)).indicator
          (fun ξ ↦ ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
              ρ ξ)) ξ) atTop := by
    filter_upwards [hψ_η, hρ_nn, hρ_eq, hidT_eq, hΞ_ind_σ] with ξ hξ_η hρξ_nn hρξ hidξ hΞξ
    have hη_lim_id : Tendsto (fun j ↦ ((η_n (σ j) + tb_n (σ j) : Lp Ξ q' μ) : Ξ → Ξ) ξ)
        atTop (𝓝 ξ) := by
      simpa only [hidξ, id] using hξ_η
    have hs_weak : Tendsto
        (fun j ↦ toWeakSpace ℝ U (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))))
        atTop (𝓝 (toWeakSpace ℝ U (s ξ z))) :=
      hs.weak_tendsto hη_lim_id (hz.comp hσ_mono.tendsto_atTop)
    have hg_lim : (g (s ξ z) : EReal) ≤
        liminf (fun j ↦ (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) : EReal)) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_g hs_weak
    have hγ_lim : liminf (fun j ↦ (-γ_n (σ j) : EReal)) atTop = (-γ : EReal) :=
      ((continuous_coe_real_ereal.tendsto (-γ)).comp
        (hγ.comp hσ_mono.tendsto_atTop).neg).liminf_eq
    have hJ_lim : ((g (s ξ z) - γ : ℝ) : EReal) ≤
        liminf (fun j ↦
          ((g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j) : ℝ) : EReal)) atTop := by
      have hadd := (add_le_add hg_lim hγ_lim.ge).trans EReal.le_liminf_add
      simpa only [Pi.add_def, sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using hadd
    have hsm_lim : (smoothPosPart ζ δ (g (s ξ z) - γ) : EReal) ≤
        liminf (fun j ↦ (smoothPosPart ζ δ
          (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) : EReal)) atTop :=
      smoothPosPart_le_liminf_of_le_liminf hζ hδ hJ_lim
    have hχρ_lim : Tendsto
        (fun j ↦ (Ξ_n (σ j)).indicator (fun _ ↦ (1 : ℝ)) ξ * ρ ξ)
        atTop (𝓝 (rnDensity ℙ μ ξ)) := by
      have hreal := hΞξ.mul (tendsto_const_nhds (x := ρ ξ))
      simpa only [one_mul, hρξ] using hreal
    have hv_nn : ∀ j, 0 ≤ (Ξ_n (σ j)).indicator (fun _ ↦ (1 : ℝ)) ξ * ρ ξ := fun j ↦
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) hρξ_nn
    have hmul := ofReal_mul_le_liminf_ofReal (smoothPosPart_nonneg hζ hδ _)
      (fun _ ↦ smoothPosPart_nonneg hζ hδ _) (rnDensity_nonneg ℙ μ ξ) hv_nn hsm_lim hχρ_lim
    refine hmul.trans_eq (liminf_congr (Eventually.of_forall fun j ↦ ?_))
    by_cases hmem : ξ ∈ Ξ_n (σ j)
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, one_mul]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul, mul_zero,
        ENNReal.ofReal_zero]
  have hmeas_int : ∀ j, AEMeasurable (fun ξ ↦ (Ξ_n (σ j)).indicator
      (fun ξ ↦ ENNReal.ofReal
        (smoothPosPart ζ δ (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
          ρ ξ)) ξ) μ := fun j ↦
    (aemeasurable_smoothPosPart_mul_Lp hζ hδ hg_meas hs.measurable_fst (z_n (σ j)) (γ_n (σ j))
      (η_n (σ j) + tb_n (σ j)) ρ).indicator (hΞ_meas (σ j))
  have hfatou_enn :
      ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ ≤
        liminf (fun j ↦ ∫⁻ ξ in Ξ_n (σ j),
          ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ) atTop := by
    calc ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ
        ≤ ∫⁻ ξ, liminf (fun j ↦ (Ξ_n (σ j)).indicator (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ)) ξ) atTop ∂μ :=
          lintegral_mono_ae hae_le
      _ ≤ liminf (fun j ↦ ∫⁻ ξ, (Ξ_n (σ j)).indicator (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ)) ξ ∂μ) atTop :=
          lintegral_liminf_le' hmeas_int
      _ = liminf (fun j ↦ ∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ) atTop :=
          liminf_congr (Eventually.of_forall fun j ↦ lintegral_indicator (hΞ_meas (σ j)) _)
  have hfatou_ereal :
      (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) ≤
        liminf (fun j ↦ (κ : EReal) *
          ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ :
            ℝ≥0∞) : EReal)) atTop := by
    have hfatou_ereal0 :
        ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) ≤
          liminf (fun j ↦ ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ :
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
      liminf (fun j ↦ ((θ (σ j) * H_bT (tb_n (σ j)) : ℝ) : EReal)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(hθ.comp hσ_mono.tendsto_atTop).eventually_ge_atTop 0] with j hj
    exact EReal.coe_nonneg.mpr (mul_nonneg (by simpa using hj) (hH.nonneg _))
  have hcomb : smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s ((z, γ), 0) ≤
      liminf (fun j ↦ F (σ j)) atTop := by
    rw [smoothedSupportRockafellianOn_of_mem (p := ((z, γ), 0)) hz_lim_mem,
      smoothedSupportRockafellian_zero, smoothedObj_def, controlObj_mk]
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
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ :
                ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H_bT (tb_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add (add_le_add (add_le_add hf₀_lim hγ_lim') hfatou_ereal) hpen_lim
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal)) atTop +
            liminf (fun j ↦ (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ :
                ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H_bT (tb_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add (add_le_add EReal.le_liminf_add le_rfl) le_rfl
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal) +
            (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ :
                ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H_bT (tb_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add EReal.le_liminf_add le_rfl
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal) +
            (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) * ρ ξ) ∂μ :
                ℝ≥0∞) : EReal) +
            ((θ (σ j) * H_bT (tb_n (σ j)) : ℝ) : EReal)) atTop := EReal.le_liminf_add
      _ ≤ liminf (fun j ↦ F (σ j)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
          have hz_j : z_n (σ j) ∈ Z_ad := hz_mem' (ψ j)
          dsimp only [F]
          rw [smoothedSupportCorruptedRockafellianOn_of_mem
              (p := ((z_n (σ j), γ_n (σ j)), tb_n (σ j))) hz_j,
            smoothedSupportCorruptedRockafellian_def]
          exact le_add_of_nonneg_right (TauCeti.erealIndicator_nonneg (D_tb (σ j)) (tb_n (σ j)))
  exact hcomb.trans_eq hσ_lim.liminf_eq

omit [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U] in
/-- Weak-strong `liminf` bound in Theorem 5.6 when `tb ≠ 0`. -/
theorem ws_support_gamma_liminf_case_ne
    (ℙ : Measure Ξ) {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {Ξ_n : ℕ → Set Ξ} {ζ : ℝ → ℝ} {δ κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    (ρ : Lp ℝ q μ) {η_n : ℕ → Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    {D_tb : ℕ → Set (Lp Ξ q' μ)}
    {z : Z} {γ : ℝ} {tb : Lp Ξ q' μ}
    {z_n : ℕ → Z} {γ_n : ℕ → ℝ} {tb_n : ℕ → Lp Ξ q' μ}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (hγ : Tendsto γ_n atTop (𝓝 γ)) (htb : Tendsto tb_n atTop (𝓝 tb)) (hne : tb ≠ 0) :
    smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s ((z, γ), tb) ≤
      liminf (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n)
        f₀ g s ρ (η_n n) H_bT (D_tb n) ((z_n n, γ_n n), tb_n n)) atTop := by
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
  have hpen_top : liminf (fun n ↦ ((θ n * H_bT (tb_n n) : ℝ) : EReal)) atTop = ⊤ :=
    liminf_mul_penalty_eq_top hH hθ htb hne
  have hγ_ev : ∀ᶠ n in atTop, γ - 1 ≤ γ_n n :=
    hγ.eventually (Ici_mem_nhds (sub_one_lt γ))
  have hrest_lb : ((m₀ + (γ - 1) : ℝ) : EReal) ≤
      liminf (fun n ↦
        TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ρ ξ) ∂μ :
            ℝ≥0∞) : EReal) +
          TauCeti.erealIndicator (D_tb n) (tb_n n)) atTop := by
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
          (smoothPosPart ζ δ (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ρ ξ) ∂μ :
          ℝ≥0∞) : EReal) :=
      mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg _)
    exact (hterm1.trans (le_add_of_nonneg_right hκ_nn)).trans
      (le_add_of_nonneg_right (TauCeti.erealIndicator_nonneg (D_tb n) (tb_n n)))
  have hrest_ne_bot :
      liminf (fun n ↦
        TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ρ ξ) ∂μ :
            ℝ≥0∞) : EReal) +
          TauCeti.erealIndicator (D_tb n) (tb_n n)) atTop ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) hrest_lb).ne'
  have hsum_top := EReal.liminf_add_top_of_ne_bot hpen_top hrest_ne_bot
  have hcongr : (fun n ↦ ((θ n * H_bT (tb_n n) : ℝ) : EReal) +
      (TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
        (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
          (smoothPosPart ζ δ (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ρ ξ) ∂μ :
          ℝ≥0∞) : EReal) +
        TauCeti.erealIndicator (D_tb n) (tb_n n))) =
      fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
        ρ (η_n n) H_bT (D_tb n) ((z_n n, γ_n n), tb_n n) := by
    ext n
    by_cases hzn : z_n n ∈ Z_ad
    · rw [smoothedSupportCorruptedRockafellianOn_of_mem hzn,
        smoothedSupportCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem hzn, zero_add]
      abel
    · rw [smoothedSupportCorruptedRockafellianOn_of_notMem hzn,
        TauCeti.erealIndicator_of_notMem hzn]
      have hne_bot :
          ((θ n * H_bT (tb_n n) : ℝ) : EReal) ≠ ⊥ ∧
          (γ_n n : EReal) ≠ ⊥ ∧
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
            (smoothPosPart ζ δ (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ρ ξ) ∂μ :
            ℝ≥0∞) : EReal) ≠ ⊥ ∧
          TauCeti.erealIndicator (D_tb n) (tb_n n) ≠ ⊥ :=
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _,
          ereal_mul_ne_bot_of_nonneg hκ _, TauCeti.erealIndicator_ne_bot _ _⟩
      have hadd1 : ⊤ + f₀ (z_n n) = (⊤ : EReal) :=
        EReal.top_add_of_ne_bot ((TauCeti.isProper_iff.mp hfg.proper_f₀).1 (z_n n))
      have hadd2 : (⊤ : EReal) + (γ_n n : EReal) = ⊤ :=
        EReal.top_add_coe _
      have hadd3 : (⊤ : EReal) + (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal
          (smoothPosPart ζ δ (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ρ ξ) ∂μ :
          ℝ≥0∞) : EReal) = ⊤ := EReal.top_add_of_ne_bot hne_bot.2.2.1
      have hadd4 : (⊤ : EReal) + TauCeti.erealIndicator (D_tb n) (tb_n n) = ⊤ :=
        EReal.top_add_of_ne_bot hne_bot.2.2.2
      rw [hadd1, hadd2, hadd3, hadd4, EReal.add_top_of_ne_bot hne_bot.1]
  rw [Pi.add_def, hcongr] at hsum_top
  rw [hsum_top]
  exact le_top

omit [BorelSpace Ξ] [NormedSpace ℝ Ξ] in
/-- Strong recovery sequence construction for Theorem 5.6. -/
theorem ws_support_gamma_limsup
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {Ξ_n : ℕ → Set Ξ} (hΞ_meas : ∀ n, MeasurableSet (Ξ_n n))
    (hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1))
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {η_n : ℕ → Lp Ξ q' μ} (hη_lim : Tendsto η_n atTop (𝓝 idT))
    {H_bT : Lp Ξ q' μ → ℝ} (hpen : Tendsto (fun n ↦ θ n * H_bT (idT - η_n n)) atTop (𝓝 0))
    {D_tb : ℕ → Set (Lp Ξ q' μ)} (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n)
    (p : (Z × ℝ) × Lp Ξ q' μ) :
    ∃ u : ℕ → (Z × ℝ) × Lp Ξ q' μ,
      Tendsto u atTop (𝓝 p) ∧
      limsup (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n)
        f₀ g s ρ (η_n n) H_bT (D_tb n) (u n)) atTop ≤
        smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s p := by
  rcases p with ⟨⟨z, γ⟩, tb⟩
  by_cases hmem : z ∈ Z_ad
  · by_cases hzero : tb = 0
    · subst hzero
      let u : ℕ → (Z × ℝ) × Lp Ξ q' μ := fun n ↦ ((z, γ), idT - η_n n)
      refine ⟨u, ?_, ?_⟩
      · have h1 : Tendsto (fun n ↦ idT - η_n n) atTop (𝓝 (0 : Lp Ξ q' μ)) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := idT)).sub hη_lim
        exact (tendsto_const_nhds (x := (z, γ))).prodMk_nhds h1
      · by_cases htop :
            smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s ((z, γ), 0) = ⊤
        · rw [htop]
          exact le_top
        rw [smoothedSupportRockafellianOn_of_mem (p := ((z, γ), 0)) hmem,
          smoothedSupportRockafellian_zero, smoothedObj_def, controlObj_mk] at htop ⊢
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
            smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
              ρ (η_n n) H_bT (D_tb n) (u n) =
              f₀ z + (γ : EReal) +
                (κ : EReal) * ((∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ : ℝ≥0∞) : EReal) +
                ((θ n * H_bT (idT - η_n n) : ℝ) : EReal) := by
          intro n
          have hlint :
              ∫⁻ ξ in Ξ_n n, ENNReal.ofReal
                (smoothPosPart ζ δ (g (s ((η_n n + (idT - η_n n)) ξ) z) - γ) * ρ ξ) ∂μ =
              ∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ := by
            refine setLIntegral_congr_fun_ae (hΞ_meas n) ?_
            filter_upwards [hρ_eq, hidT_eq] with ξ hρξ hidξ _
            have hη_id : ((η_n n + (idT - η_n n) : Lp Ξ q' μ) : Ξ → Ξ) ξ = ξ := by
              rw [add_sub_cancel]
              exact hidξ
            rw [hη_id, hρξ]
          dsimp only [u]
          rw [smoothedSupportCorruptedRockafellianOn_of_mem (p := ((z, γ), idT - η_n n)) hmem,
            smoothedSupportCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem (hD_tb_mem n),
            add_zero, hlint]
        simp_rw [hu_eval]
        have hpen_ereal :
            Tendsto (fun n ↦ ((θ n * H_bT (idT - η_n n) : ℝ) : EReal)) atTop (𝓝 0) := by
          simpa only [EReal.coe_zero] using (EReal.tendsto_coe).mpr hpen
        rcases eq_or_lt_of_le hκ with rfl | hκ_pos
        · simp only [EReal.coe_zero, zero_mul, add_zero]
          have hlim : Tendsto (fun n ↦ f₀ z + (γ : EReal) +
              ((θ n * H_bT (idT - η_n n) : ℝ) : EReal)) atTop (𝓝 (f₀ z + (γ : EReal))) := by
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
                ((θ n * H_bT (idT - η_n n) : ℝ) : EReal)) atTop
                (𝓝 (f₀ z + (γ : EReal) +
                  (κ : EReal) * ((∫⁻ ξ, F_rn ξ ∂μ : ℝ≥0∞) : EReal))) := by
            have h := (EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0))
              (.inr (EReal.coe_ne_top 0))).tendsto.comp (hsum1.prodMk_nhds hpen_ereal)
            simpa only [Function.comp_def, add_zero] using h
          exact hsum2.limsup_eq.le
    · refine ⟨fun _ ↦ ((z, γ), tb), tendsto_const_nhds, ?_⟩
      rw [smoothedSupportRockafellianOn_of_mem (p := ((z, γ), tb)) hmem,
        smoothedSupportRockafellian_of_ne ℙ μ q' ζ δ κ f₀ g s (z, γ) hzero]
      exact le_top
  · refine ⟨fun _ ↦ ((z, γ), tb), tendsto_const_nhds, ?_⟩
    rw [smoothedSupportRockafellianOn_of_notMem (p := ((z, γ), tb)) hmem]
    exact le_top

/-- **Theorem 5.6 (Weak-strong `Γ`-convergence for support-only corruptions)** with subspace
approximations `ApproxSubspacesAssump μ Ξtilde`. -/
theorem weakStrongGamma_smoothedSupportCorruptedRockafellian
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {η_n : ℕ → Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    (hpen : Tendsto (fun n ↦ θ n * H_bT (idT - η_n n)) atTop (𝓝 0))
    {D_tb : ℕ → Set (Lp Ξ q' μ)} (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n) :
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n)
        ζ δ κ (θ n) f₀ g s ρ (η_n n) H_bT (D_tb n))
      (smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hΞ_meas : ∀ n, MeasurableSet (finiteMeasureApprox μ Ξtilde n) :=
    measurableSet_finiteMeasureApprox hΞ
  have hΞ_ind := ae_tendsto_indicator_finiteMeasureApprox hΞ
  have hη_lim := tendsto_supportCorruptions_of_penalty hH hθ hpen
  refine tendstoWeakStrongGamma_iff.mpr
    ⟨ws_support_gamma_limsup hΞ_meas hΞ_ind hζ hδ hκ hs hfg hρ_eq hidT_eq hη_lim hpen hD_tb_mem,
      ?_⟩
  rintro ⟨z, γ⟩ tb u v hu hv
  have hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n).1) atTop (𝓝 (toWeakSpace ℝ Z z)) :=
    (tendsto_toWeakSpace_prod_iff.mp hu).1
  have hγ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 γ) :=
    tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp hu).2
  by_cases hzero : tb = 0
  · subst hzero
    exact ws_support_gamma_liminf_case_zero hΞ_meas hΞ_ind hζ hδ hκ
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv) hs hfg hθ hρ_nn hρ_eq hidT_eq hη_lim hH
      hz hγ hv
  · exact ws_support_gamma_liminf_case_ne ℙ hκ hZ hfg hθ ρ hH hz hγ hv hzero

/-- **Theorem 5.6 (`S_set = univ` specialization, `Preprint.tex`, lines 1856–1860)**: taking
`Ξ_n = univ` directly yields weak-strong `Γ`-convergence without `ApproxSubspacesAssump` or
`[IsFiniteMeasure μ]`. -/
theorem weakStrongGamma_smoothedSupportCorruptedRockafellian_univ
    (ℙ : Measure Ξ) {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {η_n : ℕ → Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    (hpen : Tendsto (fun n ↦ θ n * H_bT (idT - η_n n)) atTop (𝓝 0))
    {D_tb : ℕ → Set (Lp Ξ q' μ)} (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n) :
    TendstoWeakStrongGamma
      (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' univ ζ δ κ (θ n) f₀ g s
        ρ (η_n n) H_bT (D_tb n))
      (smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s) := by
  have hΞ_meas : ∀ _ : ℕ, MeasurableSet (univ : Set Ξ) := fun _ ↦ MeasurableSet.univ
  have hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun _ : ℕ ↦ (univ : Set Ξ).indicator (fun _ ↦ (1 : ℝ)) ξ)
      atTop (𝓝 1) :=
    Eventually.of_forall fun ξ ↦ by simp only [indicator_univ]; exact tendsto_const_nhds
  have hη_lim := tendsto_supportCorruptions_of_penalty hH hθ hpen
  refine tendstoWeakStrongGamma_iff.mpr
    ⟨ws_support_gamma_limsup hΞ_meas hΞ_ind hζ hδ hκ hs hfg hρ_eq hidT_eq hη_lim hpen hD_tb_mem,
      ?_⟩
  rintro ⟨z, γ⟩ tb u v hu hv
  have hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n).1) atTop (𝓝 (toWeakSpace ℝ Z z)) :=
    (tendsto_toWeakSpace_prod_iff.mp hu).1
  have hγ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 γ) :=
    tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp hu).2
  by_cases hzero : tb = 0
  · subst hzero
    exact ws_support_gamma_liminf_case_zero hΞ_meas hΞ_ind hζ hδ hκ
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv) hs hfg hθ hρ_nn hρ_eq hidT_eq hη_lim hH
      hz hγ hv
  · exact ws_support_gamma_liminf_case_ne ℙ hκ hZ hfg hθ ρ hH hz hγ hv hzero

/-- Symmetric-penalty corollary of Theorem 5.6: since Theorem 5.6 (`Preprint.tex`, line 1907)
already assumes `θ_ε * H_bT (I - η_ε) → 0`, this records the equivalent form with
`θ_n * H_bT (η_n - idT) → 0` when `H_bT` is even (`H_bT (-tb) = H_bT tb`). -/
theorem weakStrongGamma_smoothedSupportCorruptedRockafellian_of_even
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {η_n : ℕ → Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    (hH_even : ∀ tb, H_bT (-tb) = H_bT tb)
    (hpen : Tendsto (fun n ↦ θ n * H_bT (η_n n - idT)) atTop (𝓝 0))
    {D_tb : ℕ → Set (Lp Ξ q' μ)} (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n) :
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n)
        ζ δ κ (θ n) f₀ g s ρ (η_n n) H_bT (D_tb n))
      (smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s) := by
  have hpen' : Tendsto (fun n ↦ θ n * H_bT (idT - η_n n)) atTop (𝓝 0) :=
    hpen.congr fun n ↦ by rw [← neg_sub (η_n n) idT, hH_even]
  exact weakStrongGamma_smoothedSupportCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed
    hZad_conv hs hfg hθ hρ_nn hρ_eq hidT_eq hH hpen' hD_tb_mem

/-- Specialization of Theorem 5.6 to the paper's support perturbation subspaces `D_tb n = 𝐓_n n`
when `idT ∈ 𝐓_n n` and `η_n n ∈ 𝐓_n n`. -/
theorem weakStrongGamma_smoothedSupportCorruptedRockafellian_paperDomains
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {η_n : ℕ → Lp Ξ q' μ} {Tb_n : ℕ → Submodule ℝ (Lp Ξ q' μ)}
    (hid_Tb : ∀ n, idT ∈ Tb_n n) (hηn_Tb : ∀ n, η_n n ∈ Tb_n n)
    {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    (hpen : Tendsto (fun n ↦ θ n * H_bT (idT - η_n n)) atTop (𝓝 0)) :
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n)
        ζ δ κ (θ n) f₀ g s ρ (η_n n) H_bT (Tb_n n : Set (Lp Ξ q' μ)))
      (smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s) :=
  weakStrongGamma_smoothedSupportCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed hZad_conv hs
    hfg hθ hρ_nn hρ_eq hidT_eq hH hpen fun n ↦ (Tb_n n).sub_mem (hid_Tb n) (hηn_Tb n)

/-- Minimizer preservation for Theorem 5.6 under weak-strong `Γ`-convergence. -/
theorem tendsto_support_minimizers_weakStrongGamma
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {η_n : ℕ → Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H_bT)
    (hpen : Tendsto (fun n ↦ θ n * H_bT (idT - η_n n)) atTop (𝓝 0))
    {D_tb : ℕ → Set (Lp Ξ q' μ)} (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n)
    {x_n : ℕ → Z × ℝ} {tb_n : ℕ → Lp Ξ q' μ} {xStar : Z × ℝ} {tbStar : Lp Ξ q' μ}
    (hmin : ∀ n,
      let _ : SigmaFinite μ := hμ.sigmaFinite
      IsMinOn (smoothedSupportCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n)
        ζ δ κ (θ n) f₀ g s ρ (η_n n) H_bT (D_tb n)) univ (x_n n, tb_n n))
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (Z × ℝ) (x_n n)) atTop
      (𝓝 (toWeakSpace ℝ (Z × ℝ) xStar)))
    (htb : Tendsto tb_n atTop (𝓝 tbStar)) :
    IsMinOn (smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s) univ (xStar, tbStar) :=
  (weakStrongGamma_smoothedSupportCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed hZad_conv
    hs hfg hθ hρ_nn hρ_eq hidT_eq hH hpen hD_tb_mem).isMinOn_univ_of_tendsto hmin hx htb

end SupportWeakStrongGamma

end Papers.arxiv_2604_00226

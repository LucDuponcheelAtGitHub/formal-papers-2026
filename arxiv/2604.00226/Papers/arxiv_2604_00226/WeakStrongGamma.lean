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
public import Papers.arxiv_2604_00226.ConstrainedRockafellians
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import PaperLib.Analysis.Variational.MoscoConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.CorruptedPullback
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Weak-Strong `Γ`-Convergence of Smoothed-Corrupted Rockafellians

This module formalizes Theorem 4.3 (weak-strong `Γ`-convergence of smoothed-corrupted
Rockafellians `Φ_ε^δ` to `Φ^δ`) and its corollaries from Section 4.4 of Antil, Bustos, Carney,
and Venegas (`arXiv:2604.00226v2`). For the explicit `L²` counterexample showing that the sign
discrepancy in eq. (4.17) breaks weak-strong `Γ`-convergence for non-even penalties, see
`WeakStrongGammaCounterexample`.

## Main declarations

* `Papers.«arxiv-2604.00226».tendsto_corruptions_of_penalty`,
  `Papers.«arxiv-2604.00226».ws_gamma_liminf_case_zero`,
  `Papers.«arxiv-2604.00226».ws_gamma_liminf_case_ne`,
  `Papers.«arxiv-2604.00226».ws_gamma_limsup`: exported convergence and `liminf`/`limsup`
  building blocks for smoothed-corrupted Rockafellians.
* `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian_of_even`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian_paperDomains`,
  `Papers.«arxiv-2604.00226».tendsto_minimizers_weakStrongGamma`,
  `Papers.«arxiv-2604.00226».witness_weakStrongGamma_smoothedCorruptedRockafellian`: Theorem 4.3,
  its even-penalty corollary from `θ_n * H (ρ - ρ_n, η_n - idT) → 0`, its paper-domain
  specialization `D_t n = T_n n ∩ {t | ρ_n n + t ∈ probDensitySet μ q}`, `D_tb n = 𝐓_n n`,
  minimizer preservation under weak-strong `Γ`-convergence, and an unconditional non-degenerate
  joint-hypothesis non-vacuity witness.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Theorem 4.3 and eq. (4.17):
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian_of_even`,
  `Papers.«arxiv-2604.00226».weakStrongGamma_smoothedCorruptedRockafellian_paperDomains`,
  `Papers.«arxiv-2604.00226».tendsto_minimizers_weakStrongGamma`.

## Source notes

* In `arXiv:2604.00226v2`, Theorem 4.3 (eq. (4.17)) assumes `θ_ε * H(ρ - ρ_ε, η_ε - I) → 0`,
  whereas its proof uses the recovery perturbation `(ρ - ρ_ε, I - η_ε)`, which incurs penalty
  `θ_ε * H(ρ - ρ_ε, I - η_ε)`. Here `weakStrongGamma_smoothedCorruptedRockafellian` assumes
  `θ_n * H (ρ - ρ_n, idT - η_n) → 0` and `weakStrongGamma_smoothedCorruptedRockafellian_of_even`
  recovers the result from `θ_n * H (ρ - ρ_n, η_n - idT) → 0` when `H (t, -tb) = H (t, tb)`. See
  `WeakStrongGammaCounterexample.not_weakStrongGamma_of_nonEven_penalty` for the non-even
  counterexample.
-/

public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Theorem 4.3: Weak-strong `Γ`-convergence of smoothed-corrupted Rockafellians -/

section PenaltyConvergence

/-- If `θ_n → +∞` and `θ_n * H (ρ - ρ_n, idT - η_n) → 0` under `PenaltyAssump H`, then
`ρ_n → ρ` strongly in `L^q` and `η_n → idT` strongly in `L^{q'}`. -/
theorem tendsto_corruptions_of_penalty {Ξ : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]
    [NormedSpace ℝ Ξ] {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} {ρ_n : ℕ → Lp ℝ q μ} {idT : Lp Ξ q' μ} {η_n : ℕ → Lp Ξ q' μ}
    (hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0)) :
    Tendsto ρ_n atTop (𝓝 ρ) ∧ Tendsto η_n atTop (𝓝 idT) := by
  have hH_zero : Tendsto (fun n ↦ H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0) := by
    have hdiv :
        Tendsto (fun n ↦ (θ n)⁻¹ * (θ n * H (ρ - ρ_n n, idT - η_n n))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hθ).mul hpen
    refine hdiv.congr' ?_
    filter_upwards [hθ.eventually_gt_atTop 0] with n hn
    rw [inv_mul_cancel_left₀ hn.ne']
  have hpair : Tendsto (fun n ↦ (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 (0, 0)) :=
    hH.tendsto_zero_of_tendsto_zero _ hH_zero
  have hρ_diff : Tendsto (fun n ↦ ρ - ρ_n n) atTop (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp hpair
  have hη_diff : Tendsto (fun n ↦ idT - η_n n) atTop (𝓝 0) :=
    continuous_snd.continuousAt.tendsto.comp hpair
  refine ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := ρ)).sub hρ_diff
  · simpa using (tendsto_const_nhds (x := idT)).sub hη_diff

end PenaltyConvergence

section WeakStrongGammaConvergence

variable {Ξ Z U : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]

/-- Weak-strong `liminf` bound in Theorem 4.3 when the perturbation limit vanishes:
`(t, tb) = (0, 0)`. -/
theorem ws_gamma_liminf_case_zero
    {ℙ μ : Measure Ξ}
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {Ξ_n : ℕ → Set Ξ} (hΞ_meas : ∀ n, MeasurableSet (Ξ_n n))
    (hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1))
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZad_seqClosed : TauCeti.IsWeakSeqClosed Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {ρ_n : ℕ → Lp ℝ q μ} {η_n : ℕ → Lp Ξ q' μ}
    (hρ_lim : Tendsto ρ_n atTop (𝓝 ρ)) (hη_lim : Tendsto η_n atTop (𝓝 idT))
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H)
    {D_t : ℕ → Set (Lp ℝ q μ)} {D_tb : ℕ → Set (Lp Ξ q' μ)}
    (hD_t_sub : ∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t))
    {z : Z} {γ : ℝ} {z_n : ℕ → Z} {γ_n : ℕ → ℝ} {t_n : ℕ → Lp ℝ q μ} {tb_n : ℕ → Lp Ξ q' μ}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (hγ : Tendsto γ_n atTop (𝓝 γ))
    (ht : Tendsto t_n atTop (𝓝 0)) (htb : Tendsto tb_n atTop (𝓝 0)) :
    smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s ((z, γ), (0, 0)) ≤
      liminf (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
        (ρ_n n) (η_n n) H (D_t n) (D_tb n) ((z_n n, γ_n n), (t_n n, tb_n n))) atTop := by
  set F : ℕ → EReal := fun n ↦
    smoothedCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
      (ρ_n n) (η_n n) H (D_t n) (D_tb n) ((z_n n, γ_n n), (t_n n, tb_n n))
  by_cases htop : liminf F atTop = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_liminf (F := F)
  have hlt_top : ∀ᶠ k in atTop, F (φ k) < ⊤ :=
    hφ_lim.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr htop))
  have hz_mem : ∀ᶠ k in atTop, z_n (φ k) ∈ Z_ad := by
    filter_upwards [hlt_top] with k hk
    by_contra hnot
    rw [show F (φ k) = ⊤ from smoothedCorruptedRockafellianOn_of_notMem hnot (Ξ_n (φ k)) ζ
      δ hκ (θ (φ k)) hfg.proper_f₀ g s (ρ_n (φ k)) (η_n (φ k)) H (D_t (φ k)) (D_tb (φ k))] at hk
    exact lt_irrefl (⊤ : EReal) hk
  have ht_mem : ∀ᶠ k in atTop, t_n (φ k) ∈ D_t (φ k) := by
    filter_upwards [hlt_top] with k hk
    by_contra hnot
    have htop1 : smoothedCorruptedRockafellian μ q q' (Ξ_n (φ k)) ζ δ κ (θ (φ k)) f₀ g s
        (ρ_n (φ k)) (η_n (φ k)) H (D_t (φ k)) (D_tb (φ k))
        ((z_n (φ k), γ_n (φ k)), (t_n (φ k), tb_n (φ k))) = ⊤ :=
      smoothedCorruptedRockafellian_eq_top_of_notMem hκ hfg.proper_f₀ g s (ρ_n (φ k)) (η_n (φ k))
        H ((z_n (φ k), γ_n (φ k)), (t_n (φ k), tb_n (φ k))) (Or.inl hnot)
    have hnot_top : F (φ k) = ⊤ := by
      dsimp only [F]
      rw [smoothedCorruptedRockafellianOn_def, htop1,
        EReal.add_top_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _)]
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
  have hsum_η : Tendsto (fun k ↦ η_n (φ' k) + tb_n (φ' k)) atTop (𝓝 idT) := by
    simpa only [Function.comp_apply, add_zero] using (hη_lim.comp hφ'_mono.tendsto_atTop).add
      (htb.comp hφ'_mono.tendsto_atTop)
  obtain ⟨ψ, hψ_mono, hψ_ρ, hψ_η⟩ := ae_tendsto_prod_subseq hsum_ρ hsum_η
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
              ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ) atTop := by
    have hnn_all : ∀ᵐ ξ ∂μ, ∀ j, 0 ≤ ((ρ_n (σ j) + t_n (σ j) : Lp ℝ q μ) : Ξ → ℝ) ξ :=
      ae_all_iff.mpr fun j ↦ hD_t_sub (σ j) (t_n (σ j)) (ht_mem' (ψ j))
    filter_upwards [hψ_ρ, hψ_η, hρ_eq, hidT_eq, hΞ_ind_σ, hnn_all] with ξ hξ_ρ hξ_η hρξ
      hidξ hΞξ hnn_ξ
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
    have hρ_lim_rn : Tendsto (fun j ↦ ((ρ_n (σ j) + t_n (σ j) : Lp ℝ q μ) : Ξ → ℝ) ξ)
        atTop (𝓝 (rnDensity ℙ μ ξ)) := by
      simpa only [hρξ] using hξ_ρ
    have hχρ_lim : Tendsto
        (fun j ↦ (Ξ_n (σ j)).indicator (fun _ ↦ (1 : ℝ)) ξ *
          ((ρ_n (σ j) + t_n (σ j)) ξ))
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
        (smoothPosPart ζ δ (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
          ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ) μ := fun j ↦
    (aemeasurable_smoothPosPart_mul_Lp hζ hδ hg_meas hs.measurable_fst (z_n (σ j)) (γ_n (σ j))
      (η_n (σ j) + tb_n (σ j)) (ρ_n (σ j) + t_n (σ j))).indicator (hΞ_meas (σ j))
  have hfatou_enn :
      ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ ≤
        liminf (fun j ↦ ∫⁻ ξ in Ξ_n (σ j),
          ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
            ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ) atTop := by
    calc ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ
        ≤ ∫⁻ ξ, liminf (fun j ↦ (Ξ_n (σ j)).indicator (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
            ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ) atTop ∂μ := lintegral_mono_ae hae_le
      _ ≤ liminf (fun j ↦ ∫⁻ ξ, (Ξ_n (σ j)).indicator (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
            ((ρ_n (σ j) + t_n (σ j)) ξ))) ξ ∂μ) atTop := lintegral_liminf_le' hmeas_int
      _ = liminf (fun j ↦ ∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
            ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ) atTop :=
          liminf_congr (Eventually.of_forall fun j ↦
            lintegral_indicator (hΞ_meas (σ j)) (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ
              (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
              ((ρ_n (σ j) + t_n (σ j)) ξ))))
  have hfatou_ereal :
      (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) ≤
        liminf (fun j ↦ (κ : EReal) *
          ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
            ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ : ℝ≥0∞) : EReal)) atTop := by
    have hfatou_ereal0 :
        ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ z) - γ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) ≤
          liminf (fun j ↦ ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
            ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ : ℝ≥0∞) : EReal)) atTop := by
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
      liminf (fun j ↦ ((θ (σ j) * H (t_n (σ j), tb_n (σ j)) : ℝ) : EReal)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(hθ.comp hσ_mono.tendsto_atTop).eventually_ge_atTop 0] with j hj
    exact EReal.coe_nonneg.mpr (mul_nonneg (by simpa using hj) (hH.nonneg _))
  have hcomb : smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s ((z, γ), (0, 0)) ≤
      liminf (fun j ↦ F (σ j)) atTop := by
    rw [smoothedRockafellianOn_of_mem (p := ((z, γ), (0, 0))) hz_lim_mem, smoothedRockafellian_zero,
      smoothedObj_def, controlObj_mk]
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
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
                ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ : ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H (t_n (σ j), tb_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add (add_le_add (add_le_add hf₀_lim hγ_lim') hfatou_ereal) hpen_lim
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal)) atTop +
            liminf (fun j ↦ (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
                ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ : ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H (t_n (σ j), tb_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add (add_le_add EReal.le_liminf_add le_rfl) le_rfl
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal) +
            (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
                ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ : ℝ≥0∞) : EReal)) atTop +
            liminf (fun j ↦ ((θ (σ j) * H (t_n (σ j), tb_n (σ j)) : ℝ) : EReal)) atTop :=
          add_le_add EReal.le_liminf_add le_rfl
      _ ≤ liminf (fun j ↦ f₀ (z_n (σ j)) + (γ_n (σ j) : EReal) +
            (κ : EReal) *
              ((∫⁻ ξ in Ξ_n (σ j), ENNReal.ofReal (smoothPosPart ζ δ
                (g (s ((η_n (σ j) + tb_n (σ j)) ξ) (z_n (σ j))) - γ_n (σ j)) *
                ((ρ_n (σ j) + t_n (σ j)) ξ)) ∂μ : ℝ≥0∞) : EReal) +
            ((θ (σ j) * H (t_n (σ j), tb_n (σ j)) : ℝ) : EReal)) atTop := EReal.le_liminf_add
      _ ≤ liminf (fun j ↦ F (σ j)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
          have hz_j : z_n (σ j) ∈ Z_ad := hz_mem' (ψ j)
          dsimp only [F]
          rw [smoothedCorruptedRockafellianOn_of_mem
              (p := ((z_n (σ j), γ_n (σ j)), (t_n (σ j), tb_n (σ j)))) hz_j,
            smoothedCorruptedRockafellian_def]
          have h1 := TauCeti.erealIndicator_nonneg (D_t (σ j)) (t_n (σ j))
          have h2 := TauCeti.erealIndicator_nonneg (D_tb (σ j)) (tb_n (σ j))
          exact (le_add_of_nonneg_right h1).trans (le_add_of_nonneg_right h2)
  exact hcomb.trans_eq hσ_lim.liminf_eq

omit [BorelSpace Ξ] [MeasurableSpace U] [OpensMeasurableSpace U] in
/-- Weak-strong `liminf` bound in Theorem 4.3 when the perturbation limit is nonzero:
`(t, tb) ≠ (0, 0)`. Because `z_n ⇀ z` in a reflexive space `Z` is norm-bounded, all `z_n` lie in
a closed ball `B` on which `f₀` is uniformly bounded below by Tonelli's direct method. -/
theorem ws_gamma_liminf_case_ne
    (ℙ : Measure Ξ) {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {Ξ_n : ℕ → Set Ξ} {ζ : ℝ → ℝ} {δ κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ_n : ℕ → Lp ℝ q μ} {η_n : ℕ → Lp Ξ q' μ}
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H)
    {D_t : ℕ → Set (Lp ℝ q μ)} {D_tb : ℕ → Set (Lp Ξ q' μ)}
    {z : Z} {γ : ℝ} {t : Lp ℝ q μ} {tb : Lp Ξ q' μ}
    {z_n : ℕ → Z} {γ_n : ℕ → ℝ} {t_n : ℕ → Lp ℝ q μ} {tb_n : ℕ → Lp Ξ q' μ}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (z_n n)) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (hγ : Tendsto γ_n atTop (𝓝 γ))
    (ht : Tendsto t_n atTop (𝓝 t)) (htb : Tendsto tb_n atTop (𝓝 tb))
    (hne : (t, tb) ≠ (0, 0)) :
    smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s ((z, γ), (t, tb)) ≤
      liminf (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
        (ρ_n n) (η_n n) H (D_t n) (D_tb n) ((z_n n, γ_n n), (t_n n, tb_n n))) atTop := by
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
  have hpen_top :
      liminf (fun n ↦ ((θ n * H (t_n n, tb_n n) : ℝ) : EReal)) atTop = ⊤ :=
    liminf_mul_penalty_eq_top hH hθ (ht.prodMk_nhds htb) hne
  have hγ_ev : ∀ᶠ n in atTop, γ - 1 ≤ γ_n n :=
    hγ.eventually (Ici_mem_nhds (sub_one_lt γ))
  have hrest_lb : ((m₀ + (γ - 1) : ℝ) : EReal) ≤
      liminf (fun n ↦
        TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
            ℝ≥0∞) : EReal) +
          TauCeti.erealIndicator (D_t n) (t_n n) +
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
        ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal (smoothPosPart ζ δ
          (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
          ℝ≥0∞) : EReal) :=
      mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg _)
    exact ((hterm1.trans (le_add_of_nonneg_right hκ_nn)).trans
      (le_add_of_nonneg_right (TauCeti.erealIndicator_nonneg (D_t n) (t_n n)))).trans
      (le_add_of_nonneg_right (TauCeti.erealIndicator_nonneg (D_tb n) (tb_n n)))
  have hrest_ne_bot :
      liminf (fun n ↦
        TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
          (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal (smoothPosPart ζ δ
            (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
            ℝ≥0∞) : EReal) +
          TauCeti.erealIndicator (D_t n) (t_n n) +
            TauCeti.erealIndicator (D_tb n) (tb_n n)) atTop ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) hrest_lb).ne'
  have hsum_top := EReal.liminf_add_top_of_ne_bot hpen_top hrest_ne_bot
  have hcongr : (fun n ↦ ((θ n * H (t_n n, tb_n n) : ℝ) : EReal) +
      (TauCeti.erealIndicator Z_ad (z_n n) + f₀ (z_n n) + (γ_n n : EReal) +
        (κ : EReal) * ((∫⁻ ξ in Ξ_n n, ENNReal.ofReal (smoothPosPart ζ δ
          (g (s ((η_n n + tb_n n) ξ) (z_n n)) - γ_n n) * ((ρ_n n + t_n n) ξ)) ∂μ :
          ℝ≥0∞) : EReal) +
        TauCeti.erealIndicator (D_t n) (t_n n) + TauCeti.erealIndicator (D_tb n) (tb_n n))) =
      fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
        (ρ_n n) (η_n n) H (D_t n) (D_tb n) ((z_n n, γ_n n), (t_n n, tb_n n)) := by
    ext n
    simp only [smoothedCorruptedRockafellianOn_def, smoothedCorruptedRockafellian_def]
    abel
  rw [Pi.add_def, hcongr] at hsum_top
  rw [hsum_top]
  exact le_top

omit [BorelSpace Ξ] [NormedSpace ℝ Ξ] in
/-- Strong recovery sequence construction for Theorem 4.3. -/
theorem ws_gamma_limsup
    {ℙ μ : Measure Ξ}
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {Ξ_n : ℕ → Set Ξ} (hΞ_meas : ∀ n, MeasurableSet (Ξ_n n))
    (hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1))
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {ρ_n : ℕ → Lp ℝ q μ} {η_n : ℕ → Lp Ξ q' μ}
    (hρ_lim : Tendsto ρ_n atTop (𝓝 ρ)) (hη_lim : Tendsto η_n atTop (𝓝 idT))
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    (hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0))
    {D_t : ℕ → Set (Lp ℝ q μ)} {D_tb : ℕ → Set (Lp Ξ q' μ)}
    (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n) (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    ∃ u : ℕ → (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ),
      Tendsto u atTop (𝓝 p) ∧
      limsup (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
        (ρ_n n) (η_n n) H (D_t n) (D_tb n) (u n)) atTop ≤
        smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s p := by
  rcases p with ⟨⟨z, γ⟩, ⟨t, tb⟩⟩
  by_cases hmem : z ∈ Z_ad
  · by_cases hzero : (t, tb) = (0, 0)
    · have ht0 : t = 0 := congrArg Prod.fst hzero
      have htb0 : tb = 0 := congrArg Prod.snd hzero
      subst ht0
      subst htb0
      let u : ℕ → (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ) := fun n ↦
        ((z, γ), (ρ - ρ_n n, idT - η_n n))
      refine ⟨u, ?_, ?_⟩
      · have h1 : Tendsto (fun n ↦ ρ - ρ_n n) atTop (𝓝 (0 : Lp ℝ q μ)) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := ρ)).sub hρ_lim
        have h2 : Tendsto (fun n ↦ idT - η_n n) atTop (𝓝 (0 : Lp Ξ q' μ)) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := idT)).sub hη_lim
        exact (tendsto_const_nhds (x := (z, γ))).prodMk_nhds (h1.prodMk_nhds h2)
      · by_cases htop :
            smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s ((z, γ), (0, 0)) = ⊤
        · rw [htop]
          exact le_top
        rw [smoothedRockafellianOn_of_mem (p := ((z, γ), (0, 0))) hmem, smoothedRockafellian_zero,
          smoothedObj_def, controlObj_mk] at htop ⊢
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
            smoothedCorruptedRockafellianOn Z_ad μ q q' (Ξ_n n) ζ δ κ (θ n) f₀ g s
              (ρ_n n) (η_n n) H (D_t n) (D_tb n) (u n) =
              f₀ z + (γ : EReal) +
                (κ : EReal) * ((∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ : ℝ≥0∞) : EReal) +
                ((θ n * H (ρ - ρ_n n, idT - η_n n) : ℝ) : EReal) := by
          intro n
          have hlint :
              ∫⁻ ξ in Ξ_n n, ENNReal.ofReal
                (smoothPosPart ζ δ (g (s ((η_n n + (idT - η_n n)) ξ) z) - γ) *
                  ((ρ_n n + (ρ - ρ_n n)) ξ)) ∂μ =
              ∫⁻ ξ in Ξ_n n, F_rn ξ ∂μ := by
            refine setLIntegral_congr_fun_ae (hΞ_meas n) ?_
            filter_upwards [hρ_eq, hidT_eq, Lp.coeFn_add (η_n n) (idT - η_n n),
              Lp.coeFn_add (ρ_n n) (ρ - ρ_n n)] with ξ hρξ hidξ hsum_η hsum_ρ _
            have hη_id : ((η_n n + (idT - η_n n) : Lp Ξ q' μ) : Ξ → Ξ) ξ = ξ := by
              rw [add_sub_cancel] at *
              exact hidξ
            have hρ_rn : ((ρ_n n + (ρ - ρ_n n) : Lp ℝ q μ) : Ξ → ℝ) ξ = rnDensity ℙ μ ξ := by
              rw [add_sub_cancel] at *
              exact hρξ
            rw [hη_id, hρ_rn]
          dsimp only [u]
          rw [smoothedCorruptedRockafellianOn_of_mem (p := ((z, γ), (ρ - ρ_n n, idT - η_n n))) hmem,
            smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem (hD_t_mem n),
            TauCeti.erealIndicator_of_mem (hD_tb_mem n), add_zero, add_zero, hlint]
        simp_rw [hu_eval]
        have hpen_ereal :
            Tendsto (fun n ↦ ((θ n * H (ρ - ρ_n n, idT - η_n n) : ℝ) : EReal)) atTop (𝓝 0) := by
          simpa only [EReal.coe_zero] using (EReal.tendsto_coe).mpr hpen
        rcases eq_or_lt_of_le hκ with rfl | hκ_pos
        · simp only [EReal.coe_zero, zero_mul, add_zero]
          have hlim : Tendsto (fun n ↦ f₀ z + (γ : EReal) +
              ((θ n * H (ρ - ρ_n n, idT - η_n n) : ℝ) : EReal)) atTop
              (𝓝 (f₀ z + (γ : EReal))) := by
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
                ((θ n * H (ρ - ρ_n n, idT - η_n n) : ℝ) : EReal)) atTop
                (𝓝 (f₀ z + (γ : EReal) +
                  (κ : EReal) * ((∫⁻ ξ, F_rn ξ ∂μ : ℝ≥0∞) : EReal))) := by
            have h := (EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0))
              (.inr (EReal.coe_ne_top 0))).tendsto.comp (hsum1.prodMk_nhds hpen_ereal)
            simpa only [Function.comp_def, add_zero] using h
          exact hsum2.limsup_eq.le
    · refine ⟨fun _ ↦ ((z, γ), (t, tb)), tendsto_const_nhds, ?_⟩
      rw [smoothedRockafellianOn_of_mem (p := ((z, γ), (t, tb))) hmem,
        smoothedRockafellian_of_ne ℙ μ q q' ζ δ κ f₀ g s (z, γ) hzero]
      exact le_top
  · refine ⟨fun _ ↦ ((z, γ), (t, tb)), tendsto_const_nhds, ?_⟩
    rw [smoothedRockafellianOn_of_notMem (p := ((z, γ), (t, tb))) hmem ζ δ hκ hfg.proper_f₀ g s]
    exact le_top

/-- **Theorem 4.3 (Weak-strong `Γ`-convergence of smoothed-corrupted Rockafellians)**:
under `SolutionMapAssump`, `ObjectiveAssump`, `MeasureChangeAssump`, `SmoothingKernelAssump`,
`ApproxSubspacesAssump`, `PenaltyAssump`, `θ_n → +∞`, and `θ_n * H (ρ - ρ_n, idT - η_n) → 0`,
with admissible perturbation sets `D_t n`, `D_tb n` satisfying `0 ≤ᵐ[μ] (ρ_n n + t)` for
`t ∈ D_t n`, `ρ - ρ_n n ∈ D_t n`, and `idT - η_n n ∈ D_tb n`, the constrained smoothed-corrupted
Rockafellians `Φ_n^δ` weak-strong `Γ`-converge to `Φ^δ`. -/
theorem weakStrongGamma_smoothedCorruptedRockafellian
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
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
    (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n) (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n) : (
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n) ζ δ
        κ (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n))
      (smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s)) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hΞ_meas : ∀ n, MeasurableSet (finiteMeasureApprox μ Ξtilde n) :=
    measurableSet_finiteMeasureApprox hΞ
  have hΞ_ind := ae_tendsto_indicator_finiteMeasureApprox hΞ
  obtain ⟨hρ_lim, hη_lim⟩ := tendsto_corruptions_of_penalty hH hθ hpen
  refine tendstoWeakStrongGamma_iff.mpr
    ⟨ws_gamma_limsup hΞ_meas hΞ_ind hζ hδ hκ hs hfg hρ_eq hidT_eq hρ_lim hη_lim hpen
      hD_t_mem hD_tb_mem, ?_⟩
  rintro ⟨z, γ⟩ ⟨t, tb⟩ u v hu hv
  have hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n).1) atTop (𝓝 (toWeakSpace ℝ Z z)) :=
    (tendsto_toWeakSpace_prod_iff.mp hu).1
  have hγ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 γ) :=
    tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp hu).2
  have ht : Tendsto (fun n ↦ (v n).1) atTop (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp hv
  have htb : Tendsto (fun n ↦ (v n).2) atTop (𝓝 tb) :=
    continuous_snd.continuousAt.tendsto.comp hv
  by_cases hzero : (t, tb) = (0, 0)
  · have ht0 : t = 0 := congrArg Prod.fst hzero
    have htb0 : tb = 0 := congrArg Prod.snd hzero
    subst ht0
    subst htb0
    exact ws_gamma_liminf_case_zero hΞ_meas hΞ_ind hζ hδ hκ
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv) hs hfg hθ hρ_eq hidT_eq hρ_lim hη_lim
      hH hD_t_sub hz hγ ht htb
  · exact ws_gamma_liminf_case_ne ℙ hκ hZ hfg hθ hH hz hγ ht htb hzero

/-- Corollary of Theorem 4.3 when the penalty `H` is even in the support-corruption slot,
deducing weak-strong `Γ`-convergence directly from `θ_n * H (ρ - ρ_n, η_n - idT) → 0`. -/
theorem weakStrongGamma_smoothedCorruptedRockafellian_of_even
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {ρ : Lp ℝ q μ} (hρ_eq : (ρ : Ξ → ℝ) =ᵐ[μ] rnDensity ℙ μ)
    {idT : Lp Ξ q' μ} (hidT_eq : (idT : Ξ → Ξ) =ᵐ[μ] id)
    {ρ_n : ℕ → Lp ℝ q μ} {η_n : ℕ → Lp Ξ q' μ}
    {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} (hH : PenaltyAssump H)
    (hH_even : ∀ t tb, H (t, -tb) = H (t, tb))
    (hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, η_n n - idT)) atTop (𝓝 0))
    {D_t : ℕ → Set (Lp ℝ q μ)} {D_tb : ℕ → Set (Lp Ξ q' μ)}
    (hD_t_sub : ∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t))
    (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n) (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n) : (
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n) ζ δ
        κ (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n))
      (smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s)) := by
  have hpen' : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0) := by
    refine hpen.congr fun n ↦ ?_
    rw [← neg_sub (η_n n) idT, hH_even]
  exact weakStrongGamma_smoothedCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed hZad_conv
    hs hfg hθ hρ_eq hidT_eq hH hpen' hD_t_sub hD_t_mem hD_tb_mem

/-- Specialization of Theorem 4.3 to the paper's admissible perturbation sets
`D_t n = T_n n ∩ {t | ρ_n n + t ∈ probDensitySet μ q}` and `D_tb n = 𝐓_n n`, under the
hypotheses `ρ ∈ probDensitySet μ q`, `ρ ∈ T_n n`, and `idT ∈ 𝐓_n n`. -/
theorem weakStrongGamma_smoothedCorruptedRockafellian_paperDomains
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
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
    (hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0)) : (
    let _ : SigmaFinite μ := hμ.sigmaFinite
    TendstoWeakStrongGamma
      (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n) ζ δ
        κ (θ n) f₀ g s (ρ_n n) (η_n n) H
        ((T_n n : Set (Lp ℝ q μ)) ∩ {t | ρ_n n + t ∈ probDensitySet μ q})
        (Tb_n n : Set (Lp Ξ q' μ)))
      (smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s)) := by
  refine weakStrongGamma_smoothedCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed hZad_conv
    hs hfg hθ hρ_eq hidT_eq hH hpen ?_ ?_ ?_
  · intro n t ht
    exact (mem_probDensitySet_iff.mp ht.2).1
  · intro n
    refine ⟨(T_n n).sub_mem (hρ_T n) (hρn_T n), ?_⟩
    change ρ_n n + (ρ - ρ_n n) ∈ probDensitySet μ q
    rwa [add_sub_cancel]
  · intro n
    exact (Tb_n n).sub_mem (hid_Tb n) (hηn_Tb n)

/-- **Minimizer preservation for smoothed-corrupted Rockafellians**: any weak-strong convergent
sequence of minimizers `(z_n, γ_n; t_n, tb_n)` of `Φ_n^δ` on `(Z_ad × ℝ) × (T × 𝐓)` (via
`smoothedCorruptedRockafellianOn`) converges to a minimizer `(zStar, γStar; tStar, tbStar)` of
`Φ^δ` (i.e., `(zStar, γStar) ∈ Z_ad × ℝ` minimizes `φ^δ` when `Φ^δ` is finite somewhere). -/
theorem tendsto_minimizers_weakStrongGamma
    {ℙ μ : Measure Ξ} (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {Ξtilde : ℕ → Set Ξ} (hΞ : ApproxSubspacesAssump μ Ξtilde)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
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
    (hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n) (hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n)
    {x_n : ℕ → Z × ℝ} {y_n : ℕ → Lp ℝ q μ × Lp Ξ q' μ}
    {xStar : Z × ℝ} {yStar : Lp ℝ q μ × Lp Ξ q' μ}
    (hmin : ∀ n,
      let _ : SigmaFinite μ := hμ.sigmaFinite
      IsMinOn (smoothedCorruptedRockafellianOn Z_ad μ q q' (finiteMeasureApprox μ Ξtilde n) ζ δ κ
        (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n))
      univ (x_n n, y_n n))
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (Z × ℝ) (x_n n)) atTop
      (𝓝 (toWeakSpace ℝ (Z × ℝ) xStar)))
    (hy : Tendsto y_n atTop (𝓝 yStar)) :
    IsMinOn (smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s) univ (xStar, yStar) :=
  (weakStrongGamma_smoothedCorruptedRockafellian hμ hΞ hζ hδ hκ hZ hZad_closed hZad_conv
    hs hfg hθ hρ_eq hidT_eq hH hpen hD_t_sub hD_t_mem
    hD_tb_mem).isMinOn_univ_of_tendsto hmin hx hy

end WeakStrongGammaConvergence

/-! ### Non-degenerate joint-hypothesis non-vacuity witness -/

section WeakStrongGammaWitness

private lemma penaltyAssump_prod_norm_sq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    PenaltyAssump (fun p : X × Y ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) where
  nonneg p := add_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg ‖p.2‖)
  map_zero := by simp
  weakLsc := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun p u hu ↦ by
    have h1 := (tendsto_toWeakSpace_prod_iff.mp hu).1
    have h2 := (tendsto_toWeakSpace_prod_iff.mp hu).2
    have hle1 := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      (penaltyAssump_norm_sq (X := X)).weakLsc h1
    have hle2 := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      (penaltyAssump_norm_sq (X := Y)).weakLsc h2
    simpa only [EReal.coe_add, Pi.add_def] using (add_le_add hle1 hle2).trans EReal.le_liminf_add
  coercive := TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one (p := 2) (by norm_num)
    (β := 0) fun p ↦ by
      rw [one_mul, sub_zero, Real.rpow_two, EReal.coe_le_coe_iff, Prod.norm_def]
      rcases le_total ‖p.1‖ ‖p.2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖p.1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖p.2‖]
  tendsto_zero_of_tendsto_zero u h := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ sq_nonneg ‖u n‖) (fun n ↦ by
        rw [Prod.norm_def]
        rcases le_total ‖(u n).1‖ ‖(u n).2‖ with hle | hle
        · rw [max_eq_right hle]; linarith [sq_nonneg ‖(u n).1‖]
        · rw [max_eq_left hle]; linarith [sq_nonneg ‖(u n).2‖]) h
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for
`weakStrongGamma_smoothedCorruptedRockafellian_paperDomains` and
`weakStrongGamma_smoothedCorruptedRockafellian_of_even` on
`μ = volume.restrict (Icc (0 : ℝ) 1)` with `ℙ = μ`, `q = q' = 2`,
`Ξtilde n = Icc 0 (1 - ((n : ℝ) + 2)⁻¹)`, `Z_ad = Icc (-1 : ℝ) 1`,
`f₀ z = ((z ^ 2 : ℝ) : EReal)`, `g u = u`, `s ξ z = ξ + z`, `ζ = chenMangasarianKernel`,
`δ = 1`, `κ = 2`, `θ n = (n : ℝ) + 1`, non-constant perturbations `ρ_n → ρ` and `η_n → idT`,
and even product penalty `H (t, tb) = ‖t‖ ^ 2 + ‖tb‖ ^ 2`. -/
theorem witness_weakStrongGamma_smoothedCorruptedRockafellian : (
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ (ρ idT : Lp ℝ 2 μ) (ρ_n η_n : ℕ → Lp ℝ 2 μ)
      (T_n Tb_n : ℕ → Submodule ℝ (Lp ℝ 2 μ)),
      let Ξtilde : ℕ → Set ℝ := fun n ↦ Icc (0 : ℝ) (1 - ((n : ℝ) + 2)⁻¹)
      let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
      let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
      let g : ℝ → ℝ := fun u ↦ u
      let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
      let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
      let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
      μ univ = 1 ∧ MeasureChangeAssump μ μ ∧ ApproxSubspacesAssump μ Ξtilde ∧
      SmoothingKernelAssump chenMangasarianKernel ∧
      SolutionMapAssump s ∧ ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧
      (ρ : ℝ → ℝ) =ᵐ[μ] rnDensity μ μ ∧ ρ ∈ probDensitySet μ 2 ∧
      (idT : ℝ → ℝ) =ᵐ[μ] id ∧
      (∀ n, ρ_n n ≠ ρ) ∧ (∀ n, η_n n ≠ idT) ∧
      (∀ n, ρ ∈ T_n n) ∧ (∀ n, ρ_n n ∈ T_n n) ∧
      (∀ n, idT ∈ Tb_n n) ∧ (∀ n, η_n n ∈ Tb_n n) ∧
      PenaltyAssump H ∧ (∀ t tb, H (t, -tb) = H (t, tb)) ∧
      Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, η_n n - idT)) atTop (𝓝 0) ∧
      TendstoWeakStrongGamma
        (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ 2 2
          (finiteMeasureApprox μ Ξtilde n) chenMangasarianKernel 1 2 (θ n) f₀ g s
          (ρ_n n) (η_n n) H
          ((T_n n : Set (Lp ℝ 2 μ)) ∩ {t | ρ_n n + t ∈ probDensitySet μ 2})
          (Tb_n n : Set (Lp ℝ 2 μ)))
        (smoothedRockafellianOn Z_ad μ μ 2 2 chenMangasarianKernel 1 2 f₀ g s) ∧
      TendstoWeakStrongGamma
        (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ 2 2
          (finiteMeasureApprox μ Ξtilde n) chenMangasarianKernel 1 2 (θ n) f₀ g s
          (ρ_n n) (η_n n) H {t | 0 ≤ᵐ[μ] ρ_n n + t} univ)
        (smoothedRockafellianOn Z_ad μ μ 2 2 chenMangasarianKernel 1 2 f₀ g s)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  have hμ_change : MeasureChangeAssump μ μ := ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  let ρ : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hρ_ae : (ρ : ℝ → ℝ) =ᵐ[μ] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hρ_rn : (ρ : ℝ → ℝ) =ᵐ[μ] rnDensity μ μ := by
    have hwd : μ.withDensity (fun _ ↦ 1) = μ := withDensity_one
    filter_upwards [hρ_ae,
      hwd ▸ Measure.rnDeriv_withDensity μ (measurable_const (a := (1 : ℝ≥0∞)))] with ξ h1 h2
    rw [h1, rnDensity_def, h2, ENNReal.toReal_one]
  have hρ_P : ρ ∈ probDensitySet μ 2 := by
    refine mem_probDensitySet_iff.mpr ⟨hρ_ae.mono fun _ h ↦ h ▸ zero_le_one,
      (memLp_const (1 : ℝ)).ae_eq hρ_ae.symm, (Lp.memLp ρ).integrable (by norm_num), ?_⟩
    rw [integral_congr_ae hρ_ae, integral_const, Measure.real, hμ_univ, smul_eq_mul, mul_one,
      ENNReal.toReal_one]
  have hρ_ne : ρ ≠ 0 := by
    intro h0
    have hint1 : ∫ ξ, ρ ξ ∂μ = 1 := (mem_probDensitySet_iff.mp hρ_P).2.2.2
    rw [integral_congr_ae ((h0 ▸ Lp.coeFn_zero ℝ 2 μ).mono fun _ (h : ρ _ = (0 : ℝ)) ↦ h),
      integral_zero] at hint1
    norm_num at hint1
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hξ.1]
    exact hξ.2
  let idT : Lp ℝ 2 μ := hid_mem.toLp id
  have hidT_ae : (idT : ℝ → ℝ) =ᵐ[μ] id := MemLp.coeFn_toLp hid_mem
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
  have he₁_ae : (e₁ : ℝ → ℝ) =ᵐ[μ] f_e₁ := MemLp.coeFn_toLp hf_e₁_mem
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hzero : ∫ ξ in A₁, (e₁ : ℝ → ℝ) ξ ∂μ = 0 := by
      rw [setIntegral_congr_ae measurableSet_Icc
        ((h0 ▸ Lp.coeFn_zero ℝ 2 μ).mono fun _ (h : e₁ _ = (0 : ℝ)) _ ↦ h), integral_zero]
    have hval : ∫ ξ in A₁, (e₁ : ℝ → ℝ) ξ ∂μ = 1 / 2 := by
      have hae_A1 : ∀ᵐ ξ ∂(μ.restrict A₁), (e₁ : ℝ → ℝ) ξ = 1 := by
        filter_upwards [ae_restrict_of_ae he₁_ae, ae_restrict_mem measurableSet_Icc] with ξ h1 hmem
        have hnot : ξ ∉ A₂ := fun h2 ↦ not_lt_of_ge hmem.2 h2.1
        rw [h1]
        simp [f_e₁, hmem, hnot]
      have hμA1 : μ A₁ = ENNReal.ofReal (1 / 2) := by
        have hsub : A₁ ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub, Real.volume_Icc]
        norm_num
      rw [integral_congr_ae hae_A1, integral_const, Measure.real, Measure.restrict_apply_univ,
        hμA1, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, mul_one]
    linarith
  let ρ_n : ℕ → Lp ℝ 2 μ := fun n ↦ ρ + ((n : ℝ) + 1)⁻¹ • e₁
  let η_n : ℕ → Lp ℝ 2 μ := fun n ↦ idT + ((n : ℝ) + 1)⁻¹ • ρ
  have hρn_ne : ∀ n, ρ_n n ≠ ρ := fun n heq ↦ by
    have hsm : ((n : ℝ) + 1)⁻¹ • e₁ = 0 := by
      simpa [ρ_n] using congrArg (fun x ↦ x - ρ) heq
    have hc : ((n : ℝ) + 1)⁻¹ ≠ (0 : ℝ) := inv_ne_zero (by positivity)
    exact he₁_ne ((smul_eq_zero.mp hsm).resolve_left hc)
  have hηn_ne : ∀ n, η_n n ≠ idT := fun n heq ↦ by
    have hsm : ((n : ℝ) + 1)⁻¹ • ρ = 0 := by
      simpa [η_n] using congrArg (fun x ↦ x - idT) heq
    have hc : ((n : ℝ) + 1)⁻¹ ≠ (0 : ℝ) := inv_ne_zero (by positivity)
    exact hρ_ne ((smul_eq_zero.mp hsm).resolve_left hc)
  let T_n : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun _ ↦ Submodule.span ℝ {ρ, e₁}
  let Tb_n : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun _ ↦ Submodule.span ℝ {idT, ρ}
  let Ξtilde : ℕ → Set ℝ := fun n ↦ Icc (0 : ℝ) (1 - ((n : ℝ) + 2)⁻¹)
  have hΞ : ApproxSubspacesAssump μ Ξtilde :=
    { measurableSet := fun _ ↦ measurableSet_Icc
      ae_tendsto_indicator := by
        have hne1 : ∀ᵐ ξ ∂μ, ξ ≠ (1 : ℝ) := by
          rw [ae_iff]
          simp only [not_not]
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
        have hlim : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
            ring_nf
          simpa only [sub_zero] using tendsto_const_nhds.sub hinv
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne1] with ξ hξ hξ1
        have hlt : ξ < 1 := lt_of_le_of_ne hξ.2 hξ1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim.eventually (Ioi_mem_nhds hlt)] with n hn
        exact (indicator_of_mem (s := Ξtilde n) ⟨hξ.1, le_of_lt hn⟩ (fun _ ↦ (1 : ℝ))).symm }
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
  let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
  let g : ℝ → ℝ := fun u ↦ u
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  have hζ : SmoothingKernelAssump chenMangasarianKernel := smoothingKernelAssump_chenMangasarian
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_id.add measurable_const
      weak_tendsto := fun hξ hz ↦ tendsto_toWeakSpace_real_iff.mpr
        (hξ.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr
        ⟨fun z ↦ EReal.coe_ne_bot (z ^ 2), 0, EReal.coe_ne_top ((0 : ℝ) ^ 2)⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦
        ((EReal.tendsto_coe.mpr
          ((continuous_pow 2).continuousAt.tendsto.comp
            (tendsto_toWeakSpace_real_iff.mp hu))).liminf_eq).ge
      weakLsc_g := TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun u v hv ↦
        ((EReal.tendsto_coe.mpr (tendsto_toWeakSpace_real_iff.mp hv)).liminf_eq).ge }
  have hθ : Tendsto θ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hH : PenaltyAssump H := penaltyAssump_prod_norm_sq
  have hH_even : ∀ t tb, H (t, -tb) = H (t, tb) := fun t tb ↦ by simp only [H, norm_neg]
  have hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0) := by
    have heq : (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (‖e₁‖ ^ 2 + ‖ρ‖ ^ 2) := by
      ext n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [θ, ρ_n, η_n, sub_add_cancel_left, H, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow]
      field_simp [hpos.ne']
    rw [heq]
    simpa only [one_div, zero_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖e₁‖ ^ 2 + ‖ρ‖ ^ 2)
  have hpen_paper : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, η_n n - idT)) atTop (𝓝 0) := by
    refine hpen.congr fun n ↦ ?_
    rw [← neg_sub (η_n n) idT, hH_even]
  have hρ_T : ∀ n, ρ ∈ T_n n := fun _ ↦ Submodule.subset_span (Set.mem_insert _ _)
  have hρn_T : ∀ n, ρ_n n ∈ T_n n := fun n ↦
    (T_n n).add_mem (hρ_T n)
      ((T_n n).smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hid_Tb : ∀ n, idT ∈ Tb_n n := fun _ ↦ Submodule.subset_span (Set.mem_insert _ _)
  have hηn_Tb : ∀ n, η_n n ∈ Tb_n n := fun n ↦
    (Tb_n n).add_mem (hid_Tb n)
      ((Tb_n n).smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  refine ⟨ρ, idT, ρ_n, η_n, T_n, Tb_n, hμ_univ, hμ_change, hΞ, hζ, hs, hfg, hρ_rn, hρ_P, hidT_ae,
    hρn_ne, hηn_ne, hρ_T, hρn_T, hid_Tb, hηn_Tb, hH, hH_even, hpen, hpen_paper, ?_, ?_⟩
  · exact weakStrongGamma_smoothedCorruptedRockafellian_paperDomains hμ_change hΞ hζ zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 2)
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
      isClosed_Icc (convex_Icc (-1 : ℝ) 1) hs hfg hθ hρ_rn hρ_P hidT_ae
      hρ_T hρn_T hid_Tb hηn_Tb hH hpen
  · refine weakStrongGamma_smoothedCorruptedRockafellian_of_even hμ_change hΞ hζ zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 2)
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
      isClosed_Icc (convex_Icc (-1 : ℝ) 1) hs hfg hθ hρ_rn hidT_ae hH hH_even hpen_paper
      (fun _ _ ht ↦ ht) (fun n ↦ ?_) (fun _ ↦ mem_univ _)
    change 0 ≤ᵐ[μ] ρ_n n + (ρ - ρ_n n)
    rw [add_sub_cancel]
    exact (mem_probDensitySet_iff.mp hρ_P).1

end WeakStrongGammaWitness

end Papers.arxiv_2604_00226

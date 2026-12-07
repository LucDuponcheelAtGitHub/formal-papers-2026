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

public import PaperLib.Analysis.Variational.MoscoConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2604_00226.ConstrainedRockafellians
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.CorruptedFormulation
import Papers.arxiv_2604_00226.PerturbationSpaces

/-!
# Mosco Convergence of `δ`-Smoothed Rockafellians

This module formalizes Theorem 4.4 (Mosco convergence `TauCeti.TendstoMosco` of the `δ_n`-smoothed
Rockafellians `Φ^{δ_n}` to the uncorrupted Rockafellian `Φ` as `δ_n ↓ 0`) together with
preservation of weakly convergent minimizing sequences from Section 4.4 of Antil, Bustos, Carney,
and Venegas (`arXiv:2604.00226v2`).

## Main declarations

* `Papers.«arxiv-2604.00226».mosco_smoothedRockafellian`: Theorem 4.4 establishing
  `TauCeti.TendstoMosco` for `smoothedRockafellianOn` to `uncorruptedRockafellianOn`.
* `Papers.«arxiv-2604.00226».tendsto_minimizers_mosco_smoothedRockafellian`: preservation of global
  minimizers along weakly convergent minimizing sequences under Theorem 4.4.
* `Papers.«arxiv-2604.00226».witness_mosco_smoothedRockafellian`: unconditional non-degenerate
  joint-hypothesis non-vacuity witness for Theorem 4.4.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Theorem 4.4:
  `Papers.«arxiv-2604.00226».mosco_smoothedRockafellian`,
  `Papers.«arxiv-2604.00226».tendsto_minimizers_mosco_smoothedRockafellian`.

## Source notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Theorem 4.4: Mosco convergence of `δ`-smoothed Rockafellians to `Φ` -/

section MoscoConvergence

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]

omit [NormedSpace ℝ Ξ] in
private lemma mosco_liminf_case_zero
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZad_seqClosed : TauCeti.IsWeakSeqClosed Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {z : Z} {γ : ℝ} {u : ℕ → (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n).1.1) atTop (𝓝 (toWeakSpace ℝ Z z)))
    (hγ : Tendsto (fun n ↦ (u n).1.2) atTop (𝓝 γ)) :
    uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s ((z, γ), (0, 0)) ≤
      liminf (fun n ↦ smoothedRockafellianOn Z_ad ℙ μ q q' ζ (δ n) κ f₀ g s (u n)) atTop := by
  set F : ℕ → EReal := fun n ↦ smoothedRockafellianOn Z_ad ℙ μ q q' ζ (δ n) κ f₀ g s (u n)
  by_cases htop : liminf F atTop = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_liminf (F := F)
  have hlt_top : ∀ᶠ k in atTop, F (φ k) < ⊤ :=
    hφ_lim.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr htop))
  have hz_mem : ∀ᶠ k in atTop, (u (φ k)).1.1 ∈ Z_ad := by
    filter_upwards [hlt_top] with k hk
    by_contra hnot
    dsimp only [F] at hk
    rw [smoothedRockafellianOn_of_notMem hnot ζ (δ (φ k)) hκ hfg.proper_f₀ g s] at hk
    exact lt_irrefl (⊤ : EReal) hk
  have hw_zero : ∀ᶠ k in atTop, (u (φ k)).2 = (0, 0) := by
    filter_upwards [hlt_top] with k hk
    by_contra hne
    have htop' : F (φ k) = ⊤ := by
      simp only [F, smoothedRockafellianOn_def,
        smoothedRockafellian_of_ne ℙ μ q q' ζ (δ (φ k)) κ f₀ g s _ hne,
        EReal.add_top_of_ne_bot (lt_of_lt_of_le (EReal.bot_lt_coe 0)
          (TauCeti.erealIndicator_nonneg Z_ad (u (φ k)).1.1)).ne']
    rw [htop'] at hk
    exact lt_irrefl (⊤ : EReal) hk
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hz_mem.and hw_zero)
  let σ : ℕ → ℕ := fun k ↦ φ (k + K)
  have hσ_mono : StrictMono σ := fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab K)
  have hσ_lim : Tendsto (fun k ↦ F (σ k)) atTop (𝓝 (liminf F atTop)) :=
    hφ_lim.comp (tendsto_add_atTop_nat K)
  have hz_mem' : ∀ k, (u (σ k)).1.1 ∈ Z_ad := fun k ↦ (hK (k + K) (Nat.le_add_left K k)).1
  have hw_zero' : ∀ k, (u (σ k)).2 = (0, 0) := fun k ↦ (hK (k + K) (Nat.le_add_left K k)).2
  have hz_lim_mem : z ∈ Z_ad :=
    TauCeti.isWeakSeqClosed_iff.mp hZad_seqClosed hz_mem' (hz.comp hσ_mono.tendsto_atTop)
  have hs_weak := (hs.toWeakSolutionMapAssump ℙ).ae_weak_tendsto (hz.comp hσ_mono.tendsto_atTop)
  have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hfg.weakLsc_g
  have hγ_sub : Tendsto (fun k ↦ (u (σ k)).1.2) atTop (𝓝 γ) :=
    hγ.comp hσ_mono.tendsto_atTop
  have hδ_pos_σ : ∀ k, 0 < δ (σ k) := fun k ↦ hδ_pos (σ k)
  have hδ_zero_σ : Tendsto (fun k ↦ δ (σ k)) atTop (𝓝 0) :=
    hδ_zero.comp hσ_mono.tendsto_atTop
  have hae_le : ∀ᵐ ξ ∂ℙ,
      ENNReal.ofReal (posPart (g (s ξ z) - γ)) ≤
        liminf (fun k ↦ ENNReal.ofReal
          (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2))) atTop := by
    filter_upwards [hs_weak] with ξ hξ
    have hg_lim : (g (s ξ z) : EReal) ≤
        liminf (fun k ↦ (g (s ξ (u (σ k)).1.1) : EReal)) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_g hξ
    have hγ_lim : liminf (fun k ↦ (-(u (σ k)).1.2 : EReal)) atTop = (-γ : EReal) :=
      ((continuous_coe_real_ereal.tendsto (-γ)).comp hγ_sub.neg).liminf_eq
    have hJ_lim : ((g (s ξ z) - γ : ℝ) : EReal) ≤
        liminf (fun k ↦ ((g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2 : ℝ) : EReal)) atTop := by
      have hadd := (add_le_add hg_lim hγ_lim.ge).trans EReal.le_liminf_add
      simpa only [Pi.add_def, sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using hadd
    have hsm_lim : ((posPart (g (s ξ z) - γ) : ℝ) : EReal) ≤
        liminf (fun k ↦ (smoothPosPart ζ (δ (σ k))
          (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2) : EReal)) atTop := by
      simpa only [posPart_def] using
        posPart_le_liminf_smoothPosPart hζ hδ_pos_σ hδ_zero_σ hJ_lim
    exact ofReal_le_liminf_ofReal_of_ereal (posPart_nonneg _)
      (fun k ↦ smoothPosPart_nonneg hζ (hδ_pos_σ k) _) hsm_lim
  have hmeas_n : ∀ k, Measurable (fun ξ ↦ ENNReal.ofReal
      (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2))) := by
    intro k
    have hcont : Continuous (smoothPosPart ζ (δ (σ k))) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_smoothPosPart hζ (hδ_pos_σ k) t).continuousAt
    exact ENNReal.measurable_ofReal.comp
      (hcont.measurable.comp
        ((hg_meas.comp (hs.measurable_fst (u (σ k)).1.1)).sub measurable_const))
  have hfatou_enn :
      ∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ ≤
        liminf (fun k ↦ ∫⁻ ξ, ENNReal.ofReal
          (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2)) ∂ℙ) atTop :=
    (lintegral_mono_ae hae_le).trans (lintegral_liminf_le hmeas_n)
  have hfatou_ereal :
      (κ : EReal) * ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ : ℝ≥0∞) : EReal) ≤
        liminf (fun k ↦ (κ : EReal) * ((∫⁻ ξ, ENNReal.ofReal
          (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2)) ∂ℙ :
          ℝ≥0∞) : EReal)) atTop := by
    have hfatou_ereal0 :
        ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ : ℝ≥0∞) : EReal) ≤
          liminf (fun k ↦ ((∫⁻ ξ, ENNReal.ofReal
            (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2)) ∂ℙ :
            ℝ≥0∞) : EReal)) atTop := by
      rw [← coe_ennreal_liminf_eq_gamma]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfatou_enn
    have h1 := mul_le_mul_of_nonneg_left hfatou_ereal0 (EReal.coe_nonneg.mpr hκ)
    rwa [← EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hκ)
      (EReal.coe_ne_top κ)] at h1
  have hf₀_lim : f₀ z ≤ liminf (fun k ↦ f₀ (u (σ k)).1.1) atTop :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_f₀ (hz.comp hσ_mono.tendsto_atTop)
  have hγ_lim' : (γ : EReal) ≤ liminf (fun k ↦ ((u (σ k)).1.2 : EReal)) atTop :=
    ((continuous_coe_real_ereal.tendsto γ).comp hγ_sub).liminf_eq.ge
  have hcomb : uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s ((z, γ), (0, 0)) ≤
      liminf (fun k ↦ F (σ k)) atTop := by
    rw [uncorruptedRockafellianOn_of_mem hz_lim_mem, uncorruptedRockafellian_zero, controlObj_mk,
      ← lintegral_ofReal_eq_lintegral_mul_rnDensity hμ]
    calc f₀ z + (γ : EReal) +
          (κ : EReal) * ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ : ℝ≥0∞) : EReal)
        ≤ liminf (fun k ↦ f₀ (u (σ k)).1.1) atTop +
            liminf (fun k ↦ ((u (σ k)).1.2 : EReal)) atTop +
            liminf (fun k ↦ (κ : EReal) * ((∫⁻ ξ, ENNReal.ofReal
              (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2)) ∂ℙ :
              ℝ≥0∞) : EReal)) atTop :=
          add_le_add (add_le_add hf₀_lim hγ_lim') hfatou_ereal
      _ ≤ liminf (fun k ↦ f₀ (u (σ k)).1.1 + ((u (σ k)).1.2 : EReal)) atTop +
            liminf (fun k ↦ (κ : EReal) * ((∫⁻ ξ, ENNReal.ofReal
              (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2)) ∂ℙ :
              ℝ≥0∞) : EReal)) atTop :=
          add_le_add EReal.le_liminf_add le_rfl
      _ ≤ liminf (fun k ↦ f₀ (u (σ k)).1.1 + ((u (σ k)).1.2 : EReal) +
            (κ : EReal) * ((∫⁻ ξ, ENNReal.ofReal
              (smoothPosPart ζ (δ (σ k)) (g (s ξ (u (σ k)).1.1) - (u (σ k)).1.2)) ∂ℙ :
              ℝ≥0∞) : EReal)) atTop := EReal.le_liminf_add
      _ = liminf (fun k ↦ F (σ k)) atTop := by
          refine liminf_congr (Eventually.of_forall fun k ↦ ?_)
          have hmem_k := hz_mem' k
          have hw_k := hw_zero' k
          have hpair : u (σ k) = ((u (σ k)).1, (0, 0)) := Prod.ext rfl hw_k
          dsimp only [F]
          conv_rhs => rw [hpair]
          rw [smoothedRockafellianOn_of_mem (p := ((u (σ k)).1, (0, 0))) hmem_k,
            smoothedRockafellian_zero, smoothedObj_eq_probIntegral hμ, controlObj_mk]
          simp_rw [reducedObj_apply]
  exact hcomb.trans_eq hσ_lim.liminf_eq

private lemma mosco_liminf
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZad_seqClosed : TauCeti.IsWeakSeqClosed Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    ∀ ⦃p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)⦄
      ⦃u : ℕ → (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ p)) →
      uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s p ≤
        liminf (fun n ↦ smoothedRockafellianOn Z_ad ℙ μ q q' ζ (δ n) κ f₀ g s (u n)) atTop := by
  rintro ⟨⟨z, γ⟩, ⟨t, tb⟩⟩ u hu
  have h1 := (tendsto_toWeakSpace_prod_iff.mp hu).1
  have h2 := (tendsto_toWeakSpace_prod_iff.mp hu).2
  have hz : Tendsto (fun n ↦ toWeakSpace ℝ Z (u n).1.1) atTop (𝓝 (toWeakSpace ℝ Z z)) :=
    (tendsto_toWeakSpace_prod_iff.mp h1).1
  have hγ : Tendsto (fun n ↦ (u n).1.2) atTop (𝓝 γ) :=
    tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp h1).2
  by_cases hzero : (t, tb) = (0, 0)
  · have ht0 : t = 0 := congrArg Prod.fst hzero
    have htb0 : tb = 0 := congrArg Prod.snd hzero
    subst ht0
    subst htb0
    exact mosco_liminf_case_zero hμ hζ hδ_pos hδ_zero hκ hZad_seqClosed hs hfg hz hγ
  · have hnot_zero : ∀ᶠ n in atTop, (u n).2 ≠ (0, 0) := by
      have hopen : IsOpen ({toWeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ) (0, 0)}ᶜ :
          Set (WeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ))) := isClosed_singleton.isOpen_compl
      have hmem : toWeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ) (t, tb) ∈
          ({toWeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ) (0, 0)}ᶜ :
            Set (WeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ))) := fun heq ↦
        hzero ((toWeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ)).injective heq)
      exact (h2.eventually (hopen.mem_nhds hmem)).mono fun n hn hzero_n ↦
        hn (congrArg (toWeakSpace ℝ _) hzero_n)
    have hev_top : ∀ᶠ n in atTop,
        smoothedRockafellianOn Z_ad ℙ μ q q' ζ (δ n) κ f₀ g s (u n) = ⊤ :=
      hnot_zero.mono fun n hn ↦ by
        rw [smoothedRockafellianOn_def,
          smoothedRockafellian_of_ne ℙ μ q q' ζ (δ n) κ f₀ g s _ hn,
          EReal.add_top_of_ne_bot (lt_of_lt_of_le (EReal.bot_lt_coe 0)
            (TauCeti.erealIndicator_nonneg Z_ad (u n).1.1)).ne']
    rw [liminf_congr hev_top, liminf_const]
    exact le_top

omit [MeasurableSpace U] [OpensMeasurableSpace U] [NormedSpace ℝ Ξ] in
private lemma mosco_limsup
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    ∀ p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ),
      ∃ u : ℕ → (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ),
        Tendsto u atTop (𝓝 p) ∧
        limsup (fun n ↦ smoothedRockafellianOn Z_ad ℙ μ q q' ζ (δ n) κ f₀ g s (u n)) atTop ≤
          uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s p := by
  rintro ⟨⟨z, γ⟩, ⟨t, tb⟩⟩
  refine ⟨fun _ ↦ ((z, γ), (t, tb)), tendsto_const_nhds, ?_⟩
  by_cases hz_mem : z ∈ Z_ad
  · by_cases hzero : (t, tb) = (0, 0)
    · have ht0 : t = 0 := congrArg Prod.fst hzero
      have htb0 : tb = 0 := congrArg Prod.snd hzero
      subst ht0
      subst htb0
      by_cases htop :
          uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s ((z, γ), (0, 0)) = ⊤
      · rw [htop]
        exact le_top
      rw [uncorruptedRockafellianOn_of_mem hz_mem, uncorruptedRockafellian_zero, controlObj_mk,
        ← lintegral_ofReal_eq_lintegral_mul_rnDensity hμ] at htop ⊢
      simp_rw [smoothedRockafellianOn_of_mem (p := ((z, γ), (0, 0))) hz_mem,
        smoothedRockafellian_zero, smoothedObj_eq_probIntegral hμ, controlObj_mk, reducedObj_apply]
      rcases eq_or_lt_of_le hκ with rfl | hκ_pos
      · simp only [EReal.coe_zero, zero_mul, add_zero, limsup_const, le_refl]
      · have hf₀_ne_top : f₀ z ≠ ⊤ := by
          intro hfz
          apply htop
          rw [hfz, EReal.top_add_coe, EReal.top_add_of_ne_bot (ereal_mul_ne_bot_of_nonneg hκ _)]
        have hI_ne_top : ∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ ≠ ⊤ := by
          intro hI
          apply htop
          rw [hI, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hκ_pos,
            EReal.add_top_of_ne_bot
              (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hfg.proper_f₀).1 z)
                (EReal.coe_ne_bot γ))]
        have hI_le : ∀ n,
            ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ (δ n) (g (s ξ z) - γ)) ∂ℙ ≤
              ∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ +
                ENNReal.ofReal (δ n * smoothingUpperConst ζ) := by
          intro n
          have h1 : ∀ ξ,
              ENNReal.ofReal (smoothPosPart ζ (δ n) (g (s ξ z) - γ)) ≤
                ENNReal.ofReal (posPart (g (s ξ z) - γ)) +
                  ENNReal.ofReal (δ n * smoothingUpperConst ζ) := fun ξ ↦ by
            have hhi := (smoothPosPart_sub_posPart_bounds hζ (hδ_pos n) (g (s ξ z) - γ)).2
            rw [← posPart_def] at hhi
            exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
          calc ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ (δ n) (g (s ξ z) - γ)) ∂ℙ
              ≤ ∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) +
                  ENNReal.ofReal (δ n * smoothingUpperConst ζ) ∂ℙ := lintegral_mono h1
            _ = ∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ +
                  ENNReal.ofReal (δ n * smoothingUpperConst ζ) := by
                simp
        have hκ_top :
            limsup (fun n ↦ f₀ z + (γ : EReal) + (κ : EReal) *
              ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ (δ n) (g (s ξ z) - γ)) ∂ℙ : ℝ≥0∞) :
                EReal)) atTop ≤
              limsup (fun n ↦ f₀ z + (γ : EReal) + (κ : EReal) *
                (((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ +
                  ENNReal.ofReal (δ n * smoothingUpperConst ζ) : ℝ≥0∞) : EReal))) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n ↦
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hI_le n)) (EReal.coe_nonneg.mpr hκ)))
        have hδU : Tendsto (fun n ↦ ENNReal.ofReal (δ n * smoothingUpperConst ζ)) atTop (𝓝 0) := by
          have hr : Tendsto (fun n ↦ δ n * smoothingUpperConst ζ) atTop (𝓝 0) := by
            simpa using hδ_zero.mul_const (smoothingUpperConst ζ)
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp hr
        have hadd_lim :
            Tendsto (fun n ↦ ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ +
              ENNReal.ofReal (δ n * smoothingUpperConst ζ) : ℝ≥0∞) : EReal)) atTop
              (𝓝 ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ : ℝ≥0∞) : EReal)) := by
          have h :=
            (tendsto_const_nhds (x := ∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ)).add hδU
          rw [add_zero] at h
          exact coe_ennreal_tendsto_iff.mpr h
        have hmul_lim :
            Tendsto (fun n ↦ (κ : EReal) *
              ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ +
                ENNReal.ofReal (δ n * smoothingUpperConst ζ) : ℝ≥0∞) : EReal)) atTop
              (𝓝 ((κ : EReal) *
                ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ : ℝ≥0∞) : EReal))) :=
          EReal.Tendsto.const_mul hadd_lim
            (Or.inl (EReal.coe_ne_bot κ)) (Or.inl (EReal.coe_ne_top κ))
        have hfull_lim :
            Tendsto (fun n ↦ f₀ z + (γ : EReal) + (κ : EReal) *
              ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ +
                ENNReal.ofReal (δ n * smoothingUpperConst ζ) : ℝ≥0∞) : EReal)) atTop
              (𝓝 (f₀ z + (γ : EReal) + (κ : EReal) *
                ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ z) - γ)) ∂ℙ : ℝ≥0∞) : EReal))) :=
          (EReal.continuousAt_add
            (.inl (EReal.add_ne_top hf₀_ne_top (EReal.coe_ne_top γ)))
            (.inl (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hfg.proper_f₀).1 z)
              (EReal.coe_ne_bot γ)))).tendsto.comp
            (tendsto_const_nhds.prodMk_nhds hmul_lim)
        exact hκ_top.trans_eq hfull_lim.limsup_eq
    · simp_rw [smoothedRockafellianOn_of_mem (p := ((z, γ), (t, tb))) hz_mem,
        smoothedRockafellian_of_ne ℙ μ q q' ζ _ κ f₀ g s (z, γ) hzero]
      rw [uncorruptedRockafellianOn_of_mem (p := ((z, γ), (t, tb))) hz_mem,
        uncorruptedRockafellian_of_ne ℙ μ q q' κ f₀ g s (z, γ) hzero, limsup_const]
  · simp_rw [smoothedRockafellianOn_of_notMem (p := ((z, γ), (t, tb))) hz_mem ζ _ hκ
      hfg.proper_f₀ g s]
    rw [uncorruptedRockafellianOn_of_notMem (p := ((z, γ), (t, tb))) hz_mem hκ hfg.proper_f₀ g s,
      limsup_const]

/-- **Theorem 4.4 (Mosco convergence of `δ`-smoothed Rockafellians to `Φ`)**:
under `SolutionMapAssump`, `ObjectiveAssump`, `MeasureChangeAssump`, `SmoothingKernelAssump`,
`Z_ad` closed and convex, and `δ_n > 0` with `δ_n → 0`, the constrained `δ_n`-smoothed
Rockafellians `Φ^{δ_n}` Mosco-converge to the uncorrupted Rockafellian `Φ`. -/
theorem mosco_smoothedRockafellian
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal))) :
    TauCeti.TendstoMosco
      (fun n ↦ smoothedRockafellianOn Z_ad ℙ μ q q' ζ (δ n) κ f₀ g s)
      (uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s) :=
  TauCeti.tendstoMosco_iff.mpr
    ⟨mosco_liminf hμ hζ hδ_pos hδ_zero hκ (hZad_closed.isWeakSeqClosed_of_convex hZad_conv) hs hfg,
      mosco_limsup hμ hζ hδ_pos hδ_zero hκ hfg⟩

/-- **Minimizer preservation for `δ`-smoothed Rockafellians**: any weakly convergent sequence of
minimizers `(z_n, γ_n; t_n, tb_n)` of `Φ^{δ_n}` on `(Z_ad × ℝ) × (T × 𝐓)` (via
`smoothedRockafellianOn`) converges weakly to a minimizer of the uncorrupted Rockafellian `Φ`. -/
theorem tendsto_minimizers_mosco_smoothedRockafellian
    {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ] (hμ : MeasureChangeAssump ℙ μ)
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 ≤ κ)
    {Z_ad : Set Z} (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {x_n : ℕ → Z × ℝ} {y_n : ℕ → Lp ℝ q μ × Lp Ξ q' μ}
    {xStar : Z × ℝ} {yStar : Lp ℝ q μ × Lp Ξ q' μ}
    (hmin : ∀ n, IsMinOn (smoothedRockafellianOn Z_ad ℙ μ q q' ζ (δ n) κ f₀ g s)
      univ (x_n n, y_n n))
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (Z × ℝ) (x_n n)) atTop
      (𝓝 (toWeakSpace ℝ (Z × ℝ) xStar)))
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ) (y_n n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ q μ × Lp Ξ q' μ) yStar))) :
    IsMinOn (uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s) univ (xStar, yStar) :=
  tendstoMosco_prod_isMinOn_univ_of_tendsto
    (mosco_smoothedRockafellian hμ q q' hζ hδ_pos hδ_zero hκ hZad_closed hZad_conv hs hfg)
    hmin hx hy

end MoscoConvergence

/-! ### Non-degenerate joint-hypothesis non-vacuity witness -/

section MoscoWitness

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for
`mosco_smoothedRockafellian` on `μ = volume.restrict (Icc (0 : ℝ) 1)` with `ℙ = μ`, `q = q' = 2`,
`ζ = chenMangasarianKernel`, `δ n = ((n : ℝ) + 1)⁻¹`, `κ = 2`, `Z_ad = Icc (-1 : ℝ) 1`,
`f₀ z = ((z ^ 2 : ℝ) : EReal)`, `g u = u`, and `s ξ z = ξ + z`. -/
theorem witness_mosco_smoothedRockafellian : (
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
    let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
    let g : ℝ → ℝ := fun u ↦ u
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
    IsProbabilityMeasure μ ∧ MeasureChangeAssump μ μ ∧
      SmoothingKernelAssump chenMangasarianKernel ∧
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      IsClosed Z_ad ∧ Convex ℝ Z_ad ∧
      SolutionMapAssump s ∧ ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧
      TauCeti.TendstoMosco
        (fun n ↦ smoothedRockafellianOn Z_ad μ μ 2 2 chenMangasarianKernel (δ n) 2 f₀ g s)
        (uncorruptedRockafellianOn Z_ad μ μ 2 2 2 f₀ g s)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_change : MeasureChangeAssump μ μ := ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
  let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
  let g : ℝ → ℝ := fun u ↦ u
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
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
  have hζ : SmoothingKernelAssump chenMangasarianKernel := smoothingKernelAssump_chenMangasarian
  have hclosed : IsClosed Z_ad := isClosed_Icc
  have hconv : Convex ℝ Z_ad := convex_Icc (-1 : ℝ) 1
  exact ⟨hprob, hμ_change, hζ, hδ_pos, hδ_zero, hclosed, hconv, hs, hfg,
    mosco_smoothedRockafellian hμ_change 2 2 hζ hδ_pos hδ_zero (by norm_num : (0 : ℝ) ≤ 2)
      hclosed hconv hs hfg⟩

end MoscoWitness

end Papers.arxiv_2604_00226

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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.Preliminaries

/-!
# Constrained Rockafellians and Convergence Helper Lemmas

This module defines the `Z_ad`-constrained Rockafellian wrappers and shared analytical helper
lemmas used across the weak-strong `Γ`-convergence, Mosco convergence, and Section 5 specialization
proofs for Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`):

1. Shared `EReal`, `ℝ≥0∞`, `liminf`, penalty-positivity, Borel measurability, dominated-convergence
   indicator, and `a.e.` subsequence extraction lemmas.
2. Constrained Rockafellian wrappers adding the `Z_ad` indicator `TauCeti.erealIndicator Z_ad z`
   to the uncorrupted, `δ`-smoothed, and smoothed-corrupted Rockafellians, together with their
   `_def`, `_univ`, `_of_mem`, and `_of_notMem` API lemmas.

## Main declarations

* `Papers.«arxiv-2604.00226».coe_ennreal_liminf_eq_gamma`,
  `Papers.«arxiv-2604.00226».coe_ennreal_tendsto_iff`,
  `Papers.«arxiv-2604.00226».measurable_of_isWeakSeqLowerSemicontinuous`,
  `Papers.«arxiv-2604.00226».ofReal_le_liminf_ofReal_of_ereal`,
  `Papers.«arxiv-2604.00226».exists_subseq_tendsto_liminf`,
  `Papers.«arxiv-2604.00226».ereal_add_ne_bot_gamma`,
  `Papers.«arxiv-2604.00226».ereal_ne_bot_add_nonneg`,
  `Papers.«arxiv-2604.00226».ereal_mul_ne_bot_of_nonneg`.
* `Papers.«arxiv-2604.00226».uncorruptedRockafellian_ne_bot`,
  `Papers.«arxiv-2604.00226».smoothedRockafellian_ne_bot`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellian_ne_bot`,
  `Papers.«arxiv-2604.00226».exists_lower_bound_on_of_iInf_ne_bot`,
  `Papers.«arxiv-2604.00226».pos_of_penaltyAssump`,
  `Papers.«arxiv-2604.00226».liminf_mul_penalty_eq_top`,
  `Papers.«arxiv-2604.00226».aemeasurable_smoothPosPart_mul_Lp`,
  `Papers.«arxiv-2604.00226».setLIntegral_indicator_tendsto`,
  `Papers.«arxiv-2604.00226».ae_tendsto_prod_subseq`.
* `Papers.«arxiv-2604.00226».uncorruptedRockafellianOn`,
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianOn_def`,
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianOn_univ`,
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianOn_of_mem`,
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianOn_of_notMem`.
* `Papers.«arxiv-2604.00226».smoothedRockafellianOn`,
  `Papers.«arxiv-2604.00226».smoothedRockafellianOn_def`,
  `Papers.«arxiv-2604.00226».smoothedRockafellianOn_univ`,
  `Papers.«arxiv-2604.00226».smoothedRockafellianOn_of_mem`,
  `Papers.«arxiv-2604.00226».smoothedRockafellianOn_of_notMem`.
* `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellianOn`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellianOn_def`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellianOn_univ`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellianOn_of_mem`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellianOn_of_notMem`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (3.3), eq. (3.10), and eq. (4.10) restricted to `Z_ad` for Section 4.4 and Section 5:
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianOn`,
  `Papers.«arxiv-2604.00226».smoothedRockafellianOn`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellianOn`.

## Source notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Shared `EReal`, measure, penalty, and subsequence helper theorems -/

section Helpers

/-- Coercion from `ℝ≥0∞` to `EReal` commutes with `liminf` along `atTop`. -/
theorem coe_ennreal_liminf_eq_gamma (a : ℕ → ℝ≥0∞) :
    ((liminf a atTop : ℝ≥0∞) : EReal) = liminf (fun n ↦ (a n : EReal)) atTop := by
  have hmono : Monotone ((↑) : ℝ≥0∞ → EReal) := fun _ _ h ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  exact Monotone.map_liminf_of_continuousAt (F := atTop) hmono a
    continuous_coe_ennreal_ereal.continuousAt (by isBoundedDefault) (by isBoundedDefault)

/-- Convergence of a sequence in `ℝ≥0∞` is equivalent to convergence of its `EReal` coercions. -/
theorem coe_ennreal_tendsto_iff {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞} :
    Tendsto (fun n ↦ (a n : EReal)) atTop (𝓝 (b : EReal)) ↔ Tendsto a atTop (𝓝 b) :=
  EReal.isEmbedding_coe_ennreal.tendsto_nhds_iff.symm

private lemma lowerSemicontinuous_of_coe_ereal {U : Type*} [TopologicalSpace U] {g : U → ℝ}
    (hg : LowerSemicontinuous (fun u ↦ (g u : EReal))) :
    LowerSemicontinuous g := by
  intro u y hy
  filter_upwards [hg u (y : EReal) (EReal.coe_lt_coe_iff.mpr hy)] with v hv
  exact EReal.coe_lt_coe_iff.mp hv

/-- A real-valued functional whose `EReal` coercion is sequentially weakly lower semicontinuous is
Borel measurable. -/
theorem measurable_of_isWeakSeqLowerSemicontinuous {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {g : U → ℝ} (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal))) :
    Measurable g :=
  (lowerSemicontinuous_of_coe_ereal hg.lowerSemicontinuous).measurable

/-- Lifting an `EReal` `liminf` lower bound to `ENNReal.ofReal` for nonnegative sequences and
nonnegative limit point. -/
theorem ofReal_le_liminf_ofReal_of_ereal {x : ℝ} {u : ℕ → ℝ}
    (hx0 : 0 ≤ x) (hu0 : ∀ n, 0 ≤ u n)
    (h : (x : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop) :
    ENNReal.ofReal x ≤ liminf (fun n ↦ ENNReal.ofReal (u n)) atTop := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_ennreal_liminf_eq_gamma]
  have hx' : (ENNReal.ofReal x : EReal) = (x : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hx0]
  have hu' : (fun n ↦ (ENNReal.ofReal (u n) : EReal)) = fun n ↦ (u n : EReal) := by
    ext n
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hu0 n)]
  rw [hx', hu']
  exact h

/-- Every `EReal`-valued sequence admits a strictly increasing subsequence converging to its
`liminf`. -/
theorem exists_subseq_tendsto_liminf {F : ℕ → EReal} :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ F (φ k)) atTop (𝓝 (liminf F atTop)) := by
  obtain ⟨g, hg_lim, hg_top⟩ := exists_seq_tendsto_liminf (f := atTop) (u := F)
  obtain ⟨ψ, hψ_mono, hψ_strict⟩ := strictMono_subseq_of_tendsto_atTop hg_top
  exact ⟨g ∘ ψ, hψ_strict, hg_lim.comp hψ_mono.tendsto_atTop⟩

/-- The sum of two `EReal` values distinct from `⊥` is distinct from `⊥`. -/
theorem ereal_add_ne_bot_gamma {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  intro hbot
  rcases EReal.add_eq_bot_iff.mp hbot with rfl | rfl
  · exact ha rfl
  · exact hb rfl

/-- Adding a nonnegative `EReal` value to an element distinct from `⊥` yields a value distinct
from `⊥`. -/
theorem ereal_ne_bot_add_nonneg {a b : EReal} (ha : a ≠ ⊥) (hb : 0 ≤ b) :
    a + b ≠ ⊥ :=
  ereal_add_ne_bot_gamma ha (lt_of_lt_of_le (EReal.bot_lt_coe 0) hb).ne'

/-- The product of a nonnegative real coercion and an `ℝ≥0∞` coercion in `EReal` is distinct from
`⊥`. -/
theorem ereal_mul_ne_bot_of_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ≥0∞) :
    (κ : EReal) * (x : EReal) ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0)
    (mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg x))).ne'

/-- For `κ ≥ 0` and proper `f₀`, `uncorruptedRockafellian` never takes the value `⊥`. -/
theorem uncorruptedRockafellian_ne_bot {Ξ Z U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) {κ : ℝ} (hκ : 0 ≤ κ)
    {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    uncorruptedRockafellian ℙ μ q q' κ f₀ g s p ≠ ⊥ := by
  rcases p with ⟨⟨z, γ⟩, w⟩
  by_cases hw : w = (0, 0)
  · subst hw
    rw [uncorruptedRockafellian_zero, controlObj_mk]
    exact ereal_add_ne_bot_gamma
      (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hf₀).1 z) (EReal.coe_ne_bot γ))
      (ereal_mul_ne_bot_of_nonneg hκ _)
  · rw [uncorruptedRockafellian_of_ne ℙ μ q q' κ f₀ g s (z, γ) hw]
    exact top_ne_bot

/-- For `κ ≥ 0` and proper `f₀`, `smoothedRockafellian` never takes the value `⊥`. -/
theorem smoothedRockafellian_ne_bot {Ξ Z U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s p ≠ ⊥ := by
  rcases p with ⟨⟨z, γ⟩, w⟩
  by_cases hw : w = (0, 0)
  · subst hw
    rw [smoothedRockafellian_zero, smoothedObj_def, controlObj_mk]
    exact ereal_add_ne_bot_gamma
      (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hf₀).1 z) (EReal.coe_ne_bot γ))
      (ereal_mul_ne_bot_of_nonneg hκ _)
  · rw [smoothedRockafellian_of_ne ℙ μ q q' ζ δ κ f₀ g s (z, γ) hw]
    exact top_ne_bot

/-- For `κ ≥ 0` and proper `f₀`, `smoothedCorruptedRockafellian` never takes the value `⊥`. -/
theorem smoothedCorruptedRockafellian_ne_bot {Ξ Z U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ) (ζ : ℝ → ℝ) (δ : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (θ : ℝ) {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀) (g : U → ℝ)
    (s : Ξ → Z → U) (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p ≠ ⊥ := by
  rw [smoothedCorruptedRockafellian_def]
  refine ereal_ne_bot_add_nonneg ?_ (TauCeti.erealIndicator_nonneg D_tb p.2.2)
  refine ereal_ne_bot_add_nonneg ?_ (TauCeti.erealIndicator_nonneg D_t p.2.1)
  refine ereal_add_ne_bot_gamma ?_ (EReal.coe_ne_bot _)
  refine ereal_add_ne_bot_gamma ?_ (ereal_mul_ne_bot_of_nonneg hκ _)
  exact ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hf₀).1 p.1.1) (EReal.coe_ne_bot _)

/-- If `⨅ z ∈ Z_ad, f₀ z ≠ ⊥`, then `f₀` admits a uniform real lower bound on `Z_ad`. -/
theorem exists_lower_bound_on_of_iInf_ne_bot {Z : Type*} {Z_ad : Set Z} {f₀ : Z → EReal}
    (hne : (⨅ z ∈ Z_ad, f₀ z) ≠ ⊥) :
    ∃ m₀ : ℝ, ∀ z ∈ Z_ad, (m₀ : EReal) ≤ f₀ z := by
  set m : EReal := ⨅ z ∈ Z_ad, f₀ z
  induction hm : m with
  | bot => exact False.elim (hne hm)
  | top =>
    refine ⟨0, fun z hz ↦ ?_⟩
    exact le_top.trans (hm ▸ biInf_le f₀ hz)
  | coe r =>
    refine ⟨r, fun z hz ↦ ?_⟩
    exact hm ▸ biInf_le f₀ hz

/-- A functional satisfying `PenaltyAssump` is strictly positive away from `0`. -/
theorem pos_of_penaltyAssump {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X → ℝ} (hH : PenaltyAssump H) {x : X} (hx : x ≠ 0) : 0 < H x := by
  refine lt_of_le_of_ne (hH.nonneg x) fun hzero ↦ hx ?_
  have hconst : Tendsto (fun _ : ℕ ↦ H x) atTop (𝓝 0) := by
    rw [← hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (hH.tendsto_zero_of_tendsto_zero (fun _ ↦ x) hconst)

/-- When `θ_n → +∞` and `u_n → x ≠ 0` strongly, the penalized sequence `θ_n * H (u_n)` has
`liminf` equal to `⊤`. -/
theorem liminf_mul_penalty_eq_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X → ℝ} (hH : PenaltyAssump H) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) (hx : x ≠ 0) :
    liminf (fun n ↦ ((θ n * H (u n) : ℝ) : EReal)) atTop = ⊤ := by
  have hHx_pos : 0 < H x := pos_of_penaltyAssump hH hx
  have hH_lsc : (H x : EReal) ≤ liminf (fun n ↦ (H (u n) : EReal)) atTop :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH.weakLsc
      (((toWeakSpaceCLM ℝ X).continuous.tendsto x).comp hu)
  have hH_ev : ∀ᶠ n in atTop, H x / 2 < H (u n) := by
    have hlt : ((H x / 2 : ℝ) : EReal) < liminf (fun n ↦ (H (u n) : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.mpr (half_lt_self hHx_pos)).trans_le hH_lsc
    exact (eventually_lt_of_lt_liminf hlt).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hθ_nonneg : ∀ᶠ n in atTop, 0 ≤ θ n := hθ.eventually_ge_atTop 0
  have h_atTop : Tendsto (fun n ↦ θ n * H (u n)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hθ_ge : ∀ᶠ n in atTop, max b 0 / (H x / 2) ≤ θ n :=
      hθ.eventually_ge_atTop (max b 0 / (H x / 2))
    filter_upwards [hH_ev, hθ_nonneg, hθ_ge] with n hHn hθn hθb
    have hpos : 0 < H x / 2 := half_pos hHx_pos
    have h1 : θ n * (H x / 2) ≤ θ n * H (u n) := mul_le_mul_of_nonneg_left hHn.le hθn
    have h2 : max b 0 ≤ θ n * (H x / 2) := (div_le_iff₀ hpos).mp hθb
    exact (le_max_left b 0).trans (h2.trans h1)
  have h_ereal : Tendsto (fun n ↦ ((θ n * H (u n) : ℝ) : EReal)) atTop (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp h_atTop
  exact h_ereal.liminf_eq

/-- Almost-everywhere measurability of the `ℝ≥0∞`-valued smoothed integrand composed with `L^p`
density and support perturbations. -/
theorem aemeasurable_smoothPosPart_mul_Lp {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [MeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) {g : U → ℝ} {s : Ξ → Z → U}
    (hg_meas : Measurable g) (hs_meas : ∀ z, Measurable (fun ξ ↦ s ξ z))
    (z : Z) (γ : ℝ) (η : Lp Ξ q' μ) (ρ : Lp ℝ q μ) :
    AEMeasurable
      (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ (g (s (η ξ) z) - γ) * ρ ξ)) μ := by
  have hcont : Continuous (smoothPosPart ζ δ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothPosPart hζ hδ t).continuousAt
  have hη : AEMeasurable (fun ξ ↦ η ξ) μ := (Lp.aestronglyMeasurable η).aemeasurable
  have hρ : AEMeasurable (fun ξ ↦ ρ ξ) μ := (Lp.aestronglyMeasurable ρ).aemeasurable
  have hgs : AEMeasurable (fun ξ ↦ g (s (η ξ) z)) μ :=
    (hg_meas.comp (hs_meas z)).comp_aemeasurable hη
  have hsm : AEMeasurable (fun ξ ↦ smoothPosPart ζ δ (g (s (η ξ) z) - γ)) μ :=
    hcont.measurable.comp_aemeasurable (hgs.sub aemeasurable_const)
  exact ENNReal.measurable_ofReal.comp_aemeasurable (hsm.mul hρ)

/-- Dominated convergence of restricted `lintegral`s along sets whose indicators converge
`μ`-almost everywhere to `1`. -/
theorem setLIntegral_indicator_tendsto {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {Ξ_n : ℕ → Set Ξ}
    (hΞ_meas : ∀ n, MeasurableSet (Ξ_n n))
    (hΞ_ind : ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ) atTop (𝓝 1))
    {F : Ξ → ℝ≥0∞} (hF_meas : AEMeasurable F μ) (hF_ne_top : ∫⁻ ξ, F ξ ∂μ ≠ ⊤) :
    Tendsto (fun n ↦ ∫⁻ ξ in Ξ_n n, F ξ ∂μ) atTop (𝓝 (∫⁻ ξ, F ξ ∂μ)) := by
  have heq : ∀ n, ∫⁻ ξ in Ξ_n n, F ξ ∂μ =
      ∫⁻ ξ, (Ξ_n n).indicator F ξ ∂μ := fun n ↦
    (lintegral_indicator (hΞ_meas n) F).symm
  simp_rw [heq]
  refine tendsto_lintegral_of_dominated_convergence' F
    (fun n ↦ hF_meas.indicator (hΞ_meas n))
    (fun n ↦ Eventually.of_forall fun ξ ↦ indicator_le_self (Ξ_n n) F ξ)
    hF_ne_top ?_
  filter_upwards [hΞ_ind] with ξ hξ
  have hev : ∀ᶠ n in atTop, ξ ∈ Ξ_n n := by
    have hhalf : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (Ξ_n n).indicator (fun _ ↦ (1 : ℝ)) ξ :=
      hξ.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hhalf] with n hn
    by_contra hnot
    rw [indicator_of_notMem hnot] at hn
    norm_num at hn
  exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn F).symm)

/-- Any pair of norm-convergent sequences in `Lp E₁ q μ` and `Lp E₂ q' μ` admits a common
strictly increasing subsequence converging `μ`-almost everywhere pointwise. -/
theorem ae_tendsto_prod_subseq {Ξ E₁ E₂ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {μ : Measure Ξ}
    {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {u_n : ℕ → Lp E₁ q μ} {u : Lp E₁ q μ}
    {v_n : ℕ → Lp E₂ q' μ} {v : Lp E₂ q' μ}
    (hu : Tendsto u_n atTop (𝓝 u)) (hv : Tendsto v_n atTop (𝓝 v)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ᵐ ξ ∂μ, Tendsto (fun k ↦ u_n (ψ k) ξ) atTop (𝓝 (u ξ))) ∧
      (∀ᵐ ξ ∂μ, Tendsto (fun k ↦ v_n (ψ k) ξ) atTop (𝓝 (v ξ))) := by
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv.comp hψ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ψ₁ ∘ ψ₂, hψ₁_mono.comp hψ₂_mono, ?_, hψ₂_ae⟩
  filter_upwards [hψ₁_ae] with ξ hξ
  exact hξ.comp hψ₂_mono.tendsto_atTop

end Helpers

/-! ### Constrained Rockafellian wrappers -/

section ConstrainedRockafellians

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]

/-- The uncorrupted Rockafellian functional restricted to an admissible control set `Z_ad` via
`TauCeti.erealIndicator Z_ad`. -/
noncomputable def uncorruptedRockafellianOn (Z_ad : Set Z) (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞)
    (κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) : EReal :=
  TauCeti.erealIndicator Z_ad p.1.1 + uncorruptedRockafellian ℙ μ q q' κ f₀ g s p

/-- Definitional formula for `uncorruptedRockafellianOn`. -/
theorem uncorruptedRockafellianOn_def (Z_ad : Set Z) (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞)
    (κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s p =
      TauCeti.erealIndicator Z_ad p.1.1 + uncorruptedRockafellian ℙ μ q q' κ f₀ g s p := by
  rfl

@[simp, grind =]
theorem uncorruptedRockafellianOn_univ (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) :
    uncorruptedRockafellianOn (univ : Set Z) ℙ μ q q' κ f₀ g s =
      uncorruptedRockafellian ℙ μ q q' κ f₀ g s := by
  ext p
  rw [uncorruptedRockafellianOn_def, TauCeti.erealIndicator_of_mem (mem_univ p.1.1), zero_add]

@[simp, grind =]
theorem uncorruptedRockafellianOn_of_mem {Z_ad : Set Z}
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} {p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hp : p.1.1 ∈ Z_ad) (κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) :
    uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s p =
      uncorruptedRockafellian ℙ μ q q' κ f₀ g s p := by
  rw [uncorruptedRockafellianOn_def, TauCeti.erealIndicator_of_mem hp, zero_add]

/-- Evaluation of `uncorruptedRockafellianOn` outside `Z_ad`. -/
theorem uncorruptedRockafellianOn_of_notMem {Z_ad : Set Z}
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} {p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hp : p.1.1 ∉ Z_ad) {κ : ℝ} (hκ : 0 ≤ κ)
    {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀) (g : U → ℝ) (s : Ξ → Z → U) :
    uncorruptedRockafellianOn Z_ad ℙ μ q q' κ f₀ g s p = ⊤ := by
  rw [uncorruptedRockafellianOn_def, TauCeti.erealIndicator_of_notMem hp,
    EReal.top_add_of_ne_bot (uncorruptedRockafellian_ne_bot ℙ μ q q' hκ hf₀ g s p)]

/-- The `δ`-smoothed Rockafellian functional restricted to an admissible control set `Z_ad` via
`TauCeti.erealIndicator Z_ad`. -/
noncomputable def smoothedRockafellianOn (Z_ad : Set Z) (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) : EReal :=
  TauCeti.erealIndicator Z_ad p.1.1 + smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s p

/-- Definitional formula for `smoothedRockafellianOn`. -/
theorem smoothedRockafellianOn_def (Z_ad : Set Z) (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s p =
      TauCeti.erealIndicator Z_ad p.1.1 + smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s p := by
  rfl

@[simp, grind =]
theorem smoothedRockafellianOn_univ (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) :
    smoothedRockafellianOn (univ : Set Z) ℙ μ q q' ζ δ κ f₀ g s =
      smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s := by
  ext p
  rw [smoothedRockafellianOn_def, TauCeti.erealIndicator_of_mem (mem_univ p.1.1), zero_add]

@[simp, grind =]
theorem smoothedRockafellianOn_of_mem {Z_ad : Set Z}
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} {p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hp : p.1.1 ∈ Z_ad) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) :
    smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s p =
      smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s p := by
  rw [smoothedRockafellianOn_def, TauCeti.erealIndicator_of_mem hp, zero_add]

/-- Evaluation of `smoothedRockafellianOn` outside `Z_ad`. -/
theorem smoothedRockafellianOn_of_notMem {Z_ad : Set Z}
    {ℙ μ : Measure Ξ} {q q' : ℝ≥0∞} {p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hp : p.1.1 ∉ Z_ad) (ζ : ℝ → ℝ) (δ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀) (g : U → ℝ) (s : Ξ → Z → U) :
    smoothedRockafellianOn Z_ad ℙ μ q q' ζ δ κ f₀ g s p = ⊤ := by
  rw [smoothedRockafellianOn_def, TauCeti.erealIndicator_of_notMem hp,
    EReal.top_add_of_ne_bot (smoothedRockafellian_ne_bot ℙ μ q q' ζ δ hκ hf₀ g s p)]

/-- The smoothed-corrupted Rockafellian functional restricted to an admissible control set `Z_ad`
via `TauCeti.erealIndicator Z_ad`. -/
noncomputable def smoothedCorruptedRockafellianOn (Z_ad : Set Z) (μ : Measure Ξ) (q q' : ℝ≥0∞)
    (S_set : Set Ξ) (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) : EReal :=
  TauCeti.erealIndicator Z_ad p.1.1 +
    smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p

/-- Definitional formula for `smoothedCorruptedRockafellianOn`. -/
theorem smoothedCorruptedRockafellianOn_def (Z_ad : Set Z) (μ : Measure Ξ) (q q' : ℝ≥0∞)
    (S_set : Set Ξ) (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    smoothedCorruptedRockafellianOn Z_ad μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p =
      TauCeti.erealIndicator Z_ad p.1.1 +
        smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p := by
  rfl

@[simp, grind =]
theorem smoothedCorruptedRockafellianOn_univ (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ)) :
    smoothedCorruptedRockafellianOn (univ : Set Z) μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H
        D_t D_tb =
      smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb := by
  ext p
  rw [smoothedCorruptedRockafellianOn_def, TauCeti.erealIndicator_of_mem (mem_univ p.1.1), zero_add]

@[simp, grind =]
theorem smoothedCorruptedRockafellianOn_of_mem {Z_ad : Set Z}
    {μ : Measure Ξ} {q q' : ℝ≥0∞} {p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hp : p.1.1 ∈ Z_ad) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ)) :
    smoothedCorruptedRockafellianOn Z_ad μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p =
      smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p := by
  rw [smoothedCorruptedRockafellianOn_def, TauCeti.erealIndicator_of_mem hp, zero_add]

/-- Evaluation of `smoothedCorruptedRockafellianOn` outside `Z_ad`. -/
theorem smoothedCorruptedRockafellianOn_of_notMem {Z_ad : Set Z}
    {μ : Measure Ξ} {q q' : ℝ≥0∞} {p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)}
    (hp : p.1.1 ∉ Z_ad) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (θ : ℝ) {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀)
    (g : U → ℝ) (s : Ξ → Z → U) (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ)
    (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ) (D_t : Set (Lp ℝ q μ)) (D_tb : Set (Lp Ξ q' μ)) :
    smoothedCorruptedRockafellianOn Z_ad μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H D_t D_tb p =
      ⊤ := by
  rw [smoothedCorruptedRockafellianOn_def, TauCeti.erealIndicator_of_notMem hp,
    EReal.top_add_of_ne_bot
      (smoothedCorruptedRockafellian_ne_bot μ q q' S_set ζ δ hκ θ hf₀ g s ρ_ε η_ε H D_t D_tb p)]

end ConstrainedRockafellians

end Papers.arxiv_2604_00226

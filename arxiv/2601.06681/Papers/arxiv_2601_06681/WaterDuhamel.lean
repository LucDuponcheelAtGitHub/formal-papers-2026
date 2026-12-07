module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.Semigroups

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Water Duhamel Operator, $L^\infty$ Estimates, and Gauge-Shifted Invariance (arXiv:2601.06681v2)

This module constructs and analyzes the `DirichletC0Space` ($C_0(\Omega)$)-valued Duhamel
integral operator for the linear water equation $\partial_t w = \mathcal{B} w + g(t)$
($\mathcal{B} = d_w \Delta - I$) with forcing $g \in C([0, T]; C_{0,\Omega}(\mathbb{R}^n))
\subset L^1((0, T); L^1(\Omega)) \cap L^\infty((0, T) \times \Omega)$ from `arXiv:2601.06681v2`,
proved under standard Lean axioms.

## Main declarations

- `waterDuhamelScaled`: the scaled $C_0(\Omega)$ Duhamel representative on $(0, d_w T]$.
- `waterDuhamel`, `waterDuhamel_zero`: the continuous-in-$C_0(\Omega)$ Duhamel trajectory for
  $\mathcal{B} = d_w \Delta - I$ on $[0, T]$.
- `toLp_one_waterDuhamel`: identification of `waterDuhamel` with the $L^1(\Omega)$ Bochner
  Duhamel formula on $(0, T]$.
- `norm_waterDuhamel_sub_waterSemigroup_le`, `continuousOn_waterDuhamel`: continuity of
  `waterDuhamel` on $[0, T]$ in `DirichletC0Space`.
- `norm_waterDuhamel_sub_le`: $L^\infty$-contraction estimate
  $\|w_1(t) - w_2(t)\| \le e^{-t}\|w_{1,0} - w_{2,0}\| +
  \int_0^t e^{-(t-s)}\|g_1(s) - g_2(s)\|\,ds$.
- `waterDuhamel_gauge_nonneg_and_le`: positivity and upper-bound invariance
  $0 \le w(t, x) \le R_1$ on $\overline{\Omega}$ for mild solutions of the shifted equation
  $\partial_t w = (d_w \Delta - (\mu + 1) I) w + h(t)$.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`\label{thm:Well-Posedness}`): mild formulation and $L^\infty$-contraction for
    the water component.
  - Section 2.2 (`\label{thm:Non-negativity}`): invariant box $[0, R_1]$ via gauge shift
    $\mu \ge 0$.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti.Semigroups
open TauCeti.PDE

section WaterDuhamel

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

private theorem continuous_contractionSemigroup_realOperator {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨r₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ × X ↦ ‖p.2 - x₀‖) (𝓝 (r₀, x₀)) (𝓝 0) := by
    have hc1 : Continuous (fun p : ℝ × X ↦ p.2 - x₀) := continuous_snd.sub continuous_const
    simpa only [sub_self, norm_zero] using (hc1.norm.continuousAt (x := (r₀, x₀))).tendsto
  have h2 : Tendsto (fun p : ℝ × X ↦ ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖)
      (𝓝 (r₀, x₀)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 x₀ - S.realOperator r₀ x₀) :=
      ((S.continuous_realOperator_apply x₀).comp continuous_fst).sub continuous_const
    simpa only [sub_self, norm_zero] using (hc.norm.continuousAt (x := (r₀, x₀))).tendsto
  have h0 : Tendsto (fun p : ℝ × X ↦
      ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖)
      (𝓝 (r₀, x₀)) (𝓝 (0 + 0)) := h1.add h2
  rw [add_zero] at h0
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) h0
  calc ‖S.realOperator p.1 p.2 - S.realOperator r₀ x₀‖
      = ‖S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator r₀ x₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖S.realOperator p.1 (p.2 - x₀)‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖ :=
        norm_add_le _ _
    _ ≤ ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖ := by
        refine add_le_add ?_ le_rfl
        exact ((S.realOperator p.1).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real p.1))

private def setIntegralCLM (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x in E, (u : EuclideanSpace ℝ (Fin n) → ℝ) x ∂μ
      map_add' := fun u v ↦ by
        have hu : IntegrableOn (u : _ → ℝ) E μ :=
          (memLp_one_iff_integrable.mp (Lp.memLp u)).integrableOn
        have hv : IntegrableOn (v : _ → ℝ) E μ :=
          (memLp_one_iff_integrable.mp (Lp.memLp v)).integrableOn
        calc ∫ x in E, ((u + v : Lp ℝ 1 μ) : _ → ℝ) x ∂μ
            = ∫ x in E, ((u : _ → ℝ) x + (v : _ → ℝ) x) ∂μ :=
              integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u v))
          _ = (∫ x in E, (u : _ → ℝ) x ∂μ) + ∫ x in E, (v : _ → ℝ) x ∂μ :=
              integral_add hu hv
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        calc ∫ x in E, ((c • u : Lp ℝ 1 μ) : _ → ℝ) x ∂μ
            = ∫ x in E, c * (u : _ → ℝ) x ∂μ :=
              integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c u))
          _ = c * ∫ x in E, (u : _ → ℝ) x ∂μ := integral_smul c _ }
    1 fun u ↦ by
      have hu : Integrable (u : _ → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp u)
      have h_int_eq : ∫ x, ‖(u : _ → ℝ) x‖ ∂μ = ‖u‖ := by
        calc ∫ x, ‖(u : _ → ℝ) x‖ ∂μ
            = (∫⁻ x, ‖(u : _ → ℝ) x‖ₑ ∂μ).toReal :=
              integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)
          _ = (eLpNorm (u : _ → ℝ) 1 μ).toReal := by
              rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
          _ = ‖u‖ := (Lp.norm_def u).symm
      rw [one_mul, Real.norm_eq_abs]
      calc |∫ x in E, (u : _ → ℝ) x ∂μ|
          = ‖∫ x in E, (u : _ → ℝ) x ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in E, ‖(u : _ → ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖(u : _ → ℝ) x‖ ∂μ :=
            setIntegral_le_integral hu.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        _ = ‖u‖ := h_int_eq

private theorem measure_eq_zero_of_inter_closedBall {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : ∀ N : ℕ, μ (A ∩ closedBall 0 N) = 0) : μ A = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null h)
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  exact Set.mem_iUnion.2 ⟨N, hx, by simpa only [mem_closedBall, dist_zero_right] using hN⟩

private theorem ae_le_of_intervalIntegral_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Lp ℝ 1 (volume.restrict Ω)} {M : ℝ → ℝ}
    (hF_int : IntervalIntegrable F volume a b) (hM_int : IntervalIntegrable M volume a b)
    (hM_le : ∀ s ∈ Set.Ioc a b, ∀ᵐ x ∂volume.restrict Ω, (F s : _ → ℝ) x ≤ M s) :
    ∀ᵐ x ∂volume.restrict Ω, ((∫ s in a..b, F s : Lp ℝ 1 (volume.restrict Ω)) : _ → ℝ) x ≤
      ∫ s in a..b, M s := by
  let μ := volume.restrict Ω
  let S : Lp ℝ 1 μ := ∫ s in a..b, F s
  let C : ℝ := ∫ s in a..b, M s
  obtain ⟨S', hS'_meas, hS'_ae⟩ := Lp.aestronglyMeasurable S
  have hS_int : Integrable S' μ := (memLp_one_iff_integrable.mp (Lp.memLp S)).congr hS'_ae
  have hpos_zero : μ {x | C < S' x} = 0 := by
    by_contra hne
    have hnot_all : ¬ ∀ N : ℕ, μ ({x | C < S' x} ∩ closedBall 0 N) = 0 := fun hall ↦
      hne (measure_eq_zero_of_inter_closedBall hall)
    push Not at hnot_all
    obtain ⟨N, hNE⟩ := hnot_all
    let E := {x | C < S' x} ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) N
    have hEm : MeasurableSet E :=
      (measurableSet_lt measurable_const hS'_meas.measurable).inter measurableSet_closedBall
    have hE_pos : 0 < μ E := pos_iff_ne_zero.mpr hNE
    have hE_lt_top : μ E < ∞ :=
      (measure_mono Set.inter_subset_right).trans_lt
        ((Measure.restrict_apply_le _ _).trans_lt (isCompact_closedBall 0 N).measure_lt_top)
    have hclm := (setIntegralCLM μ E).intervalIntegral_comp_comm hF_int
    have hS_eq_S' : (setIntegralCLM μ E) S = ∫ x in E, S' x ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hS'_ae)
    have h_gt : C * μ.real E < ∫ x in E, S' x ∂μ := by
      have hint_sub : IntegrableOn (fun x ↦ S' x - C) E μ :=
        hS_int.integrableOn.sub (integrableOn_const (hs := hE_lt_top.ne))
      have hpos_int : 0 < ∫ x in E, (S' x - C) ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem hEm fun x hx ↦ sub_nonneg.mpr hx.1.le) hint_sub]
        exact hE_pos.trans_le (measure_mono fun x hx ↦ ⟨sub_ne_zero.mpr hx.1.ne', hx⟩)
      have hsplit : ∫ x in E, (S' x - C) ∂μ = (∫ x in E, S' x ∂μ) - C * μ.real E := by
        rw [integral_sub hS_int.integrableOn (integrableOn_const (hs := hE_lt_top.ne)),
          setIntegral_const, smul_eq_mul, mul_comm]
      linarith
    have h_le_s : ∀ s ∈ Set.Ioc a b, (setIntegralCLM μ E) (F s) ≤ M s * μ.real E := fun s hs ↦ by
      calc (setIntegralCLM μ E) (F s) = ∫ x in E, (F s : _ → ℝ) x ∂μ := rfl
        _ ≤ ∫ x in E, M s ∂μ :=
            setIntegral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp (F s))).integrableOn
              (integrableOn_const (hs := hE_lt_top.ne)) (hM_le s hs)
        _ = M s * μ.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h_int_le : ∫ s in a..b, (setIntegralCLM μ E) (F s) ∂volume ≤
        ∫ s in a..b, M s * μ.real E ∂volume := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc h_le_s
      · exact ((setIntegralCLM μ E).integrable_comp hF_int.1)
      · exact (hM_int.mul_const _).1
    have h_rhs : ∫ s in a..b, M s * μ.real E ∂volume = C * μ.real E := by
      rw [intervalIntegral.integral_mul_const]
    linarith
  have hle : ∀ᵐ x ∂μ, S' x ≤ C := ae_iff.mpr (by simpa only [not_le] using hpos_zero)
  filter_upwards [hS'_ae, hle] with x hx1 hx2
  rw [hx1]; exact hx2

private theorem ae_norm_le_of_eLpNorm_top_le {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : eLpNorm f (∞ : ℝ≥0∞) μ ≤ ENNReal.ofReal M)
    (hf_meas : AEStronglyMeasurable f μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
  rw [eLpNorm_exponent_top hf_meas] at hf
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hle : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal M := by
    rw [Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs (f x)]
    exact hx.trans hf
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 hle

private theorem eLpNorm_top_intervalIntegral_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Lp ℝ 1 (volume.restrict Ω)} {M : ℝ → ℝ}
    (hF_int : IntervalIntegrable F volume a b) (hM_int : IntervalIntegrable M volume a b)
    (hM_nn : ∀ s ∈ Set.Ioc a b, 0 ≤ M s)
    (hF_top : ∀ s ∈ Set.Ioc a b,
      eLpNorm (F s : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
        ENNReal.ofReal (M s)) :
    eLpNorm ((∫ s in a..b, F s : Lp ℝ 1 (volume.restrict Ω)) :
        EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ω) ≤
      ENNReal.ofReal (∫ s in a..b, M s) := by
  let μ := volume.restrict Ω
  let S : Lp ℝ 1 μ := ∫ s in a..b, F s
  have htop := ae_le_of_intervalIntegral_le hab hF_int hM_int fun s hs ↦ by
    have h1 := ae_norm_le_of_eLpNorm_top_le (hM_nn s hs) (hF_top s hs)
      (Lp.aestronglyMeasurable (F s))
    exact h1.mono fun x hx ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hx)
  have hneg := ae_le_of_intervalIntegral_le hab hF_int.neg hM_int fun s hs ↦ by
    have h1 := ae_norm_le_of_eLpNorm_top_le (hM_nn s hs) (hF_top s hs)
      (Lp.aestronglyMeasurable (F s))
    filter_upwards [Lp.coeFn_neg (F s), h1] with x hx1 hx2
    change (((-F s : Lp ℝ 1 μ) : _ → ℝ) x) ≤ M s
    rw [hx1, Pi.neg_apply, neg_le]
    exact neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hx2)
  have h_int_neg : (∫ s in a..b, -F s) = -∫ s in a..b, F s := intervalIntegral.integral_neg
  rw [show (∫ s in a..b, (-F) s) = ∫ s in a..b, -F s from rfl, h_int_neg] at hneg
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable S)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [htop, hneg, Lp.coeFn_neg S] with x h1 h2 h3
  change (-S : Lp ℝ 1 μ) x ≤ ∫ s in a..b, M s at h2
  rw [h3, Pi.neg_apply] at h2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1⟩

private theorem eLpNorm_top_CZeroOmega_toLp_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    eLpNorm ((CZeroOmega.toLp Ω 1 hΩb v : Lp ℝ 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤ ENNReal.ofReal ‖v‖ := by
  rw [eLpNorm_congr_ae (CZeroOmega.coeFn_toLp Ω 1 hΩb v),
    eLpNorm_exponent_top (v.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact v.norm_apply_le x

/-- Scaled $C_0(\Omega)$ Duhamel representative on $(0, d_w T]$ solving the unshifted
heat Duhamel equation in $L^1(\Omega)$. -/
theorem waterDuhamelScaled (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∃ u : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ContinuousOn u (Set.Ioc 0 (d_w * T)) ∧
      ∀ τ ∈ Set.Ioc 0 (d_w * T),
        dirichletC0ToL1 hΩ.isBounded (u τ) =
          dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded τ.toNNReal
            (dirichletC0ToL1 hΩ.isBounded w₀) +
          ∫ σ in (0 : ℝ)..τ,
            dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded (τ - σ).toNNReal
              ((d_w⁻¹ * Real.exp (σ / d_w)) •
                CZeroOmega.toLp Ω 1 hΩ.isBounded (g (σ / d_w))) := by
  rcases Ω with ⟨Ωs, hΩs⟩
  dsimp only [Opens.coe_mk] at hΩ w₀ g hg ⊢
  let u₀ : Lp ℝ 1 (volume.restrict Ωs) := dirichletC0ToL1 hΩ.isBounded w₀
  let G : ℝ → Lp ℝ 1 (volume.restrict Ωs) := fun σ ↦
    (d_w⁻¹ * Real.exp (σ / d_w)) •
      CZeroOmega.toLp ⟨Ωs, hΩs⟩ 1 hΩ.isBounded (g (max 0 (min (σ / d_w) T)))
  have hG_cont : Continuous G := by
    refine Continuous.smul
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const d_w))) ?_
    refine (CZeroOmega.toLp ⟨Ωs, hΩs⟩ 1 hΩ.isBounded).continuous.comp ?_
    refine hg.comp_continuous (continuous_const.max ((continuous_id.div_const d_w).min
      continuous_const)) fun σ ↦ ?_
    exact ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hG_int : IntegrableOn G (Set.Ioo 0 (d_w * T)) volume :=
    (hG_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hG_bdd : ∀ τ₀ ∈ Set.Ioo 0 (d_w * T), ∃ M : ℝ, ∀ σ ∈ Set.Icc τ₀ (d_w * T),
      eLpNorm (G σ : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤
        ENNReal.ofReal M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      (hg.norm : ContinuousOn (fun s ↦ ‖g s‖) (Set.Icc 0 T))
    intro τ₀ hτ₀
    refine ⟨d_w⁻¹ * Real.exp T * max M₀ 0, fun σ hσ ↦ ?_⟩
    have hσ_mem : σ ∈ Set.Icc 0 (d_w * T) := ⟨hτ₀.1.le.trans hσ.1, hσ.2⟩
    have hs_mem : σ / d_w ∈ Set.Icc 0 T :=
      ⟨div_nonneg hσ_mem.1 hd_w.le, (div_le_iff₀ hd_w).2 (by linarith [hσ_mem.2, hd_w.le])⟩
    have hs_clamp : max 0 (min (σ / d_w) T) = σ / d_w := by
      rw [min_eq_left hs_mem.2, max_eq_right hs_mem.1]
    have hG_eq : G σ = (d_w⁻¹ * Real.exp (σ / d_w)) •
        CZeroOmega.toLp ⟨Ωs, hΩs⟩ 1 hΩ.isBounded (g (σ / d_w)) := by
      dsimp only [G]; rw [hs_clamp]
    rw [hG_eq, eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hd_w.le)
        (Real.exp_nonneg _))]
    have h_v : eLpNorm ((CZeroOmega.toLp ⟨Ωs, hΩs⟩ 1 hΩ.isBounded (g (σ / d_w)) :
        Lp ℝ 1 (volume.restrict Ωs)) : EuclideanSpace ℝ (Fin n) → ℝ)
        (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤ ENNReal.ofReal (max M₀ 0) := by
      have h1 := eLpNorm_top_CZeroOmega_toLp_le (Ω := ⟨Ωs, hΩs⟩) hΩ.isBounded (g (σ / d_w))
      dsimp only [Opens.coe_mk] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 := hM₀ (σ / d_w) hs_mem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h2
      exact h2.trans (le_max_left _ _)
    calc ENNReal.ofReal (d_w⁻¹ * Real.exp (σ / d_w)) *
          eLpNorm ((CZeroOmega.toLp ⟨Ωs, hΩs⟩ 1 hΩ.isBounded (g (σ / d_w)) :
            Lp ℝ 1 (volume.restrict Ωs)) : EuclideanSpace ℝ (Fin n) → ℝ)
            (∞ : ℝ≥0∞) (volume.restrict Ωs)
        ≤ ENNReal.ofReal (d_w⁻¹ * Real.exp (σ / d_w)) * ENNReal.ofReal (max M₀ 0) :=
          mul_le_mul_of_nonneg_left h_v bot_le
      _ = ENNReal.ofReal (d_w⁻¹ * Real.exp (σ / d_w) * max M₀ 0) :=
          (ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hd_w.le) (Real.exp_nonneg _))).symm
      _ ≤ ENNReal.ofReal (d_w⁻¹ * Real.exp T * max M₀ 0) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs_mem.2) (inv_nonneg.2 hd_w.le))
            (le_max_right _ _)
  obtain ⟨u, hu_cont, hu_eq⟩ := exists_dirichletC0_duhamel_representative hα hα1 hΩ u₀ hG_int hG_bdd
  refine ⟨u, hu_cont, fun τ hτ ↦ ?_⟩
  rw [hu_eq τ hτ]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [Set.uIcc_of_le hτ.1.le] at hσ
  have hσ_mem : σ ∈ Set.Icc 0 (d_w * T) := ⟨hσ.1, hσ.2.trans hτ.2⟩
  have hs_mem : σ / d_w ∈ Set.Icc 0 T :=
    ⟨div_nonneg hσ_mem.1 hd_w.le, (div_le_iff₀ hd_w).2 (by linarith [hσ_mem.2, hd_w.le])⟩
  dsimp only [G]
  rw [min_eq_left hs_mem.2, max_eq_right hs_mem.1]

/-- The mild $C_0(\Omega)$ Duhamel trajectory solving $\partial_t w = (d_w \Delta - I) w + g(t)$
on $[0, T]$ with initial datum $w_0 \in C_0(\Omega)$ and continuous forcing
$g \in C([0, T]; C_{0,\Omega}(\mathbb{R}^n))$. -/
def waterDuhamel (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  fun t ↦
    if t ≤ 0 then w₀
    else Real.exp (-t) • (waterDuhamelScaled hα hα1 hΩ hd_w hT w₀ hg).choose (d_w * min t T)

/-- Initial condition at $t = 0$ for the mild water Duhamel trajectory `waterDuhamel`. -/
@[simp]
theorem waterDuhamel_zero (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) :
    waterDuhamel hα hα1 hΩ hd_w hT w₀ hg 0 = w₀ := by
  simp [waterDuhamel]

private theorem contractionSemigroup_exp_change_var {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ContractionSemigroup X) {d_w t : ℝ} (hd_w : 0 < d_w) (ht : 0 ≤ t)
    {u : ℝ → X} (hu : ContinuousOn u (Set.Icc 0 t)) :
    Real.exp (-t) • ∫ σ in (0 : ℝ)..(d_w * t),
        S (d_w * t - σ).toNNReal ((d_w⁻¹ * Real.exp (σ / d_w)) • u (σ / d_w)) =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S (d_w * (t - s)).toNNReal (u s) := by
  let F : ℝ → X := fun σ ↦ S.realOperator (d_w * t - σ) ((d_w⁻¹ * Real.exp (σ / d_w)) • u (σ / d_w))
  have hF_cont : ContinuousOn F (Set.Icc 0 (d_w * t)) := by
    refine (continuous_contractionSemigroup_realOperator S).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk ?_)
    refine ContinuousOn.smul
      (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_id.div_const d_w)).continuousOn) ?_
    refine hu.comp (continuous_id.div_const d_w).continuousOn fun σ hσ ↦ ?_
    have hσt : σ / d_w ≤ t :=
      (div_le_iff₀ hd_w).2 (by simpa only [mul_comm] using hσ.2)
    exact ⟨div_nonneg hσ.1 hd_w.le, hσt⟩
  have hF_int : IntervalIntegrable F volume 0 (d_w * t) :=
    hF_cont.intervalIntegrable_of_Icc (mul_nonneg hd_w.le ht)
  have hcomp_eq : ∫ σ in (0 : ℝ)..(d_w * t),
        S (d_w * t - σ).toNNReal ((d_w⁻¹ * Real.exp (σ / d_w)) • u (σ / d_w)) =
      ∫ σ in (0 : ℝ)..(d_w * t), F σ :=
    intervalIntegral.integral_congr fun σ _ ↦ by
      dsimp only [F]
      rw [S.toStronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [hcomp_eq, ← intervalIntegral.integral_smul (Real.exp (-t)) F]
  have hsub_mul := intervalIntegral.smul_integral_comp_mul_left
    (fun σ ↦ Real.exp (-t) • F σ) d_w (a := 0) (b := t)
  rw [mul_zero] at hsub_mul
  rw [← hsub_mul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [F]
  rw [show (d_w * s) / d_w = s by field_simp [hd_w.ne'],
    show d_w * t - d_w * s = d_w * (t - s) by ring,
    S.toStronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  change d_w • (Real.exp (-t) • S (d_w * (t - s)).toNNReal ((d_w⁻¹ * Real.exp s) • u s)) = _
  rw [map_smul, smul_smul, smul_smul]
  congr 1
  have h1 : d_w * d_w⁻¹ = 1 := mul_inv_cancel₀ hd_w.ne'
  calc d_w * Real.exp (-t) * (d_w⁻¹ * Real.exp s)
      = (d_w * d_w⁻¹) * (Real.exp (-t) * Real.exp s) := by ring
    _ = 1 * Real.exp (-t + s) := by rw [h1, ← Real.exp_add]
    _ = Real.exp (-(t - s)) := by rw [one_mul]; congr 1; ring

/-- Identification of `waterDuhamel` with the $L^1(\Omega)$ Bochner Duhamel formula on
$(0, T]$. -/
theorem toLp_one_waterDuhamel (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    dirichletC0ToL1 hΩ.isBounded (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t) =
      Real.exp (-t) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
        (d_w * t).toNNReal (dirichletC0ToL1 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s)) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
            (d_w * (t - s)).toNNReal (CZeroOmega.toLp Ω 1 hΩ.isBounded (g s)) := by
  have ht_pos : 0 < t := ht.1
  have hτ : d_w * t ∈ Set.Ioc 0 (d_w * T) :=
    ⟨mul_pos hd_w ht_pos, mul_le_mul_of_nonneg_left ht.2 hd_w.le⟩
  have hspec := (waterDuhamelScaled hα hα1 hΩ hd_w hT w₀ hg).choose_spec.2 (d_w * t) hτ
  simp only [waterDuhamel, not_le.mpr ht_pos, ↓reduceIte, min_eq_left ht.2]
  have hu_cont : ContinuousOn (fun s ↦ CZeroOmega.toLp Ω 1 hΩ.isBounded (g s)) (Set.Icc 0 t) :=
    (CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
      (hg.mono (Set.Icc_subset_Icc_right ht.2))
  rw [map_smul, hspec, smul_add,
    contractionSemigroup_exp_change_var (dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded) hd_w
      ht_pos.le hu_cont]

private theorem toLp_one_waterSemigroup_realOperator (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w : ℝ} (hd_w : 0 ≤ d_w) {t : ℝ} (ht : 0 ≤ t)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    dirichletC0ToL1 hΩ.isBounded ((waterSemigroup hα hα1 hΩ hd_w).realOperator t w₀) =
      Real.exp (-t) • dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
        (d_w * t).toNNReal (dirichletC0ToL1 hΩ.isBounded w₀) := by
  rcases Ω with ⟨Ωs, hΩs⟩
  dsimp only [Opens.coe_mk] at hΩ w₀ ⊢
  have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  have h_nn : NNReal.mk d_w hd_w * t.toNNReal = (d_w * t).toNNReal := by
    ext
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal t ht,
      Real.coe_toNNReal (d_w * t) (mul_nonneg hd_w ht)]
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    waterSemigroup_apply, ht_nn, map_smul,
    dirichletC0ToL1_dirichletSemigroupC0, h_nn]

private theorem eLpNorm_top_dirichletC0ToL1_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm ((dirichletC0ToL1 hΩb w : Lp ℝ 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤ ENNReal.ofReal ‖w‖ := by
  rw [eLpNorm_congr_ae (coeFn_dirichletC0ToL1 hΩb w),
    eLpNorm_exponent_top w.continuous_extendZero.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact w.abs_extendZero_le x

private theorem eLpNorm_top_exp_smul_S1_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {c r M : ℝ} (hc : 0 ≤ c)
    {u : Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : eLpNorm (u : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤ ENNReal.ofReal M) :
    eLpNorm ((c • (dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded).realOperator r u :
        Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤ ENNReal.ofReal (c * M) := by
  let S₁ := dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
  rw [eLpNorm_congr_ae (Lp.coeFn_smul c (S₁.realOperator r u)), eLpNorm_const_smul,
    Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  rw [S₁.toStronglyContinuousSemigroup.realOperator_def]
  exact (eLpNorm_top_dirichletSemigroupL1_le_top hΩ.isBounded _ _).trans hu

/-- Supremum-norm bound on the difference between `waterDuhamel` and the homogeneous water
semigroup trajectory `waterSemigroup`. -/
theorem norm_waterDuhamel_sub_waterSemigroup_le (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t -
        (waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g s‖ := by
  let Ωs := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let S₁ := dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [waterDuhamel_zero]
  have hM_cont : ContinuousOn (fun s ↦ Real.exp (-(t - s)) * ‖g s‖) (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
      ((hg.mono (Set.Icc_subset_Icc_right ht.2)).norm)
  have hM_int : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * ‖g s‖) volume 0 t :=
    hM_cont.intervalIntegrable_of_Icc ht_pos.le
  have hM_nn : ∀ s ∈ Set.Ioc 0 t, 0 ≤ Real.exp (-(t - s)) * ‖g s‖ := fun s _ ↦
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let F : ℝ → Lp ℝ 1 (volume.restrict Ωs) := fun s ↦
    Real.exp (-(t - s)) • S₁.realOperator (d_w * (t - s)) (CZeroOmega.toLp Ω 1 hΩ.isBounded (g s))
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.smul
      ((continuous_contractionSemigroup_realOperator S₁).comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk
          ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
            (hg.mono (Set.Icc_subset_Icc_right ht.2)))))
  have hF_int : IntervalIntegrable F volume 0 t := hF_cont.intervalIntegrable_of_Icc ht_pos.le
  have hF_top : ∀ s ∈ Set.Ioc 0 t,
      eLpNorm (F s : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤
        ENNReal.ofReal (Real.exp (-(t - s)) * ‖g s‖) := fun s _ ↦
    eLpNorm_top_exp_smul_S1_le hΩ (Real.exp_nonneg _)
      (eLpNorm_top_CZeroOmega_toLp_le hΩ.isBounded (g s))
  have hC_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g s‖ := by
    rw [intervalIntegral.integral_of_le ht_pos.le]
    exact setIntegral_nonneg measurableSet_Ioc hM_nn
  refine norm_le_of_eLpNorm_top_dirichletC0ToL1_le Ω.isOpen hΩ.isBounded _ hC_nn ?_
  have hdiff : dirichletC0ToL1 hΩ.isBounded
      (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t -
        (waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀) = ∫ s in (0 : ℝ)..t, F s := by
    rw [map_sub, toLp_one_waterDuhamel hα hα1 hΩ hd_w hT w₀ hg ⟨ht_pos, ht.2⟩,
      toLp_one_waterSemigroup_realOperator hα hα1 hΩ hd_w.le ht_pos.le w₀, add_sub_cancel_left]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [F]
    rw [S₁.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [hdiff]
  exact eLpNorm_top_intervalIntegral_le ht_pos.le hF_int hM_int hM_nn hF_top

/-- Continuity in `DirichletC0Space` on $[0, T]$ of the mild water Duhamel trajectory
`waterDuhamel`. -/
theorem continuousOn_waterDuhamel (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg) (Set.Icc 0 T) := by
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · rw [ContinuousWithinAt, waterDuhamel_zero, tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      (hg.norm : ContinuousOn (fun s ↦ ‖g s‖) (Set.Icc 0 T))
    let M : ℝ := max M₀ 0
    have h1 : Tendsto (fun t : ℝ ↦
        ‖(waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀ - w₀‖)
        (𝓝[Set.Icc 0 T] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦
          ‖(waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀ - w₀‖) :=
        ((waterSemigroup hα hα1 hΩ hd_w.le).continuous_realOperator_apply w₀ |>.sub
          continuous_const).norm
      simpa only [StronglyContinuousSemigroup.realOperator_zero_apply, sub_self, norm_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ M * t) (𝓝[Set.Icc 0 T] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ M * t) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have horb : Tendsto (fun t : ℝ ↦
        ‖(waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀ - w₀‖ + M * t)
        (𝓝[Set.Icc 0 T] 0) (𝓝 0) := by simpa only [add_zero] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ horb
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Set.Icc 0 T)
    have hdu := norm_waterDuhamel_sub_waterSemigroup_le hα hα1 hΩ hd_w hT w₀ hg ht
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g s‖ ≤ M * t := by
      have h1 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * ‖g s‖) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
          (hg.mono (Set.Icc_subset_Icc_right ht.2)).norm).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable (fun _ : ℝ ↦ M) volume 0 t := intervalIntegrable_const
      refine (intervalIntegral.integral_mono_on ht.1 h1 h2 fun s hs ↦ ?_).trans_eq ?_
      · have hexp : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
        have hgs : ‖g s‖ ≤ M := by
          have := hM₀ s ⟨hs.1, hs.2.trans ht.2⟩
          rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        exact (mul_le_mul_of_nonneg_left hgs (Real.exp_nonneg _)).trans
          (mul_le_of_le_one_left (le_max_right _ _) hexp)
      · simp [smul_eq_mul, mul_comm]
    calc ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t - w₀‖
        = ‖(waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t -
            (waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀) +
            ((waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀ - w₀)‖ := by abel_nf
      _ ≤ ‖waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t -
            (waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀‖ +
          ‖(waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀ - w₀‖ := norm_add_le _ _
      _ ≤ ‖(waterSemigroup hα hα1 hΩ hd_w.le).realOperator t w₀ - w₀‖ + M * t := by linarith
  · have hscaled : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) •
        (waterDuhamelScaled hα hα1 hΩ hd_w hT w₀ hg).choose (d_w * t)) (Set.Ioc 0 T) := by
      refine ContinuousOn.smul (Real.continuous_exp.comp continuous_neg).continuousOn ?_
      refine (waterDuhamelScaled hα hα1 hΩ hd_w hT w₀ hg).choose_spec.1.comp
        (continuous_const.mul continuous_id).continuousOn fun t ht ↦ ?_
      exact ⟨mul_pos hd_w ht.1, mul_le_mul_of_nonneg_left ht.2 hd_w.le⟩
    have hcongr : Set.EqOn (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg)
        (fun t : ℝ ↦ Real.exp (-t) •
          (waterDuhamelScaled hα hα1 hΩ hd_w hT w₀ hg).choose (d_w * t)) (Set.Ioc 0 T) := by
      intro t ht
      dsimp only [waterDuhamel]
      split_ifs with hle
      · exact absurd ht.1 (not_lt.mpr hle)
      · rw [min_eq_left ht.2]
    have hAt : ContinuousWithinAt (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg) (Set.Ioc 0 T) t₀ :=
      (hscaled t₀ ⟨ht₀_pos, ht₀.2⟩).congr hcongr (hcongr ⟨ht₀_pos, ht₀.2⟩)
    exact hAt.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, ht₀_pos, fun t ⟨ht1, ht2⟩ ↦ ⟨ht1, ht2.2⟩⟩)

private theorem contractionSemigroup_duhamel_diff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ContractionSemigroup X) {d_w t : ℝ} (ht : 0 ≤ t)
    (w₁₀ w₂₀ : X) {u₁ u₂ : ℝ → X}
    (hu₁ : ContinuousOn u₁ (Set.Icc 0 t)) (hu₂ : ContinuousOn u₂ (Set.Icc 0 t)) :
    (Real.exp (-t) • S (d_w * t).toNNReal w₁₀ +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S (d_w * (t - s)).toNNReal (u₁ s)) -
      (Real.exp (-t) • S (d_w * t).toNNReal w₂₀ +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S (d_w * (t - s)).toNNReal (u₂ s)) =
      Real.exp (-t) • S.realOperator (d_w * t) (w₁₀ - w₂₀) +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s)) • S.realOperator (d_w * (t - s)) (u₁ s - u₂ s) := by
  have hint : ∀ (u : ℝ → X), ContinuousOn u (Set.Icc 0 t) →
      IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) • S.realOperator (d_w * (t - s)) (u s))
        volume 0 t := fun u hu ↦
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.smul
      ((continuous_contractionSemigroup_realOperator S).comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk hu))
      ).intervalIntegrable_of_Icc ht
  have hr : ∀ (u : ℝ → X),
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S (d_w * (t - s)).toNNReal (u s) =
        ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s)) • S.realOperator (d_w * (t - s)) (u s) := fun u ↦
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [S.toStronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [hr u₁, hr u₂, add_sub_add_comm, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← S.toStronglyContinuousSemigroup.realOperator_def, ← smul_sub,
    ← (S.realOperator (d_w * t)).map_sub,
    ← intervalIntegral.integral_sub (hint u₁ hu₁) (hint u₂ hu₂)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← smul_sub, ← (S.realOperator (d_w * (t - s))).map_sub]

/-- $L^\infty$-contraction estimate comparing two `waterDuhamel` trajectories with different
initial data and forcings. -/
theorem norm_waterDuhamel_sub_le (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₁₀ w₂₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g₁ g₂ : ℝ → CZeroOmega Ω}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖waterDuhamel hα hα1 hΩ hd_w hT w₁₀ hg₁ t - waterDuhamel hα hα1 hΩ hd_w hT w₂₀ hg₂ t‖ ≤
      Real.exp (-t) * ‖w₁₀ - w₂₀‖ +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖ := by
  let Ωs := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let S₁ := dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [waterDuhamel_zero]
  have hM_cont : ContinuousOn (fun s ↦ Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
      (((hg₁.mono (Set.Icc_subset_Icc_right ht.2)).sub
        (hg₂.mono (Set.Icc_subset_Icc_right ht.2))).norm)
  have hM_int : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) volume 0 t :=
    hM_cont.intervalIntegrable_of_Icc ht_pos.le
  have hM_nn : ∀ s ∈ Set.Ioc 0 t, 0 ≤ Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖ := fun s _ ↦
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let F : ℝ → Lp ℝ 1 (volume.restrict Ωs) := fun s ↦
    Real.exp (-(t - s)) • S₁.realOperator (d_w * (t - s))
      (CZeroOmega.toLp Ω 1 hΩ.isBounded (g₁ s - g₂ s))
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.smul
      ((continuous_contractionSemigroup_realOperator S₁).comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk
          ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
            ((hg₁.mono (Set.Icc_subset_Icc_right ht.2)).sub
              (hg₂.mono (Set.Icc_subset_Icc_right ht.2))))))
  have hF_int : IntervalIntegrable F volume 0 t := hF_cont.intervalIntegrable_of_Icc ht_pos.le
  have hF_top : ∀ s ∈ Set.Ioc 0 t,
      eLpNorm (F s : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤
        ENNReal.ofReal (Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) := fun s _ ↦
    eLpNorm_top_exp_smul_S1_le hΩ (Real.exp_nonneg _)
      (eLpNorm_top_CZeroOmega_toLp_le hΩ.isBounded (g₁ s - g₂ s))
  have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖ := by
    rw [intervalIntegral.integral_of_le ht_pos.le]
    exact setIntegral_nonneg measurableSet_Ioc hM_nn
  have hB_nn : 0 ≤ Real.exp (-t) * ‖w₁₀ - w₂₀‖ +
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖ :=
    add_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hI_nn
  refine norm_le_of_eLpNorm_top_dirichletC0ToL1_le Ω.isOpen hΩ.isBounded _ hB_nn ?_
  have hsplit_toLp :
      dirichletC0ToL1 hΩ.isBounded
        (waterDuhamel hα hα1 hΩ hd_w hT w₁₀ hg₁ t -
          waterDuhamel hα hα1 hΩ hd_w hT w₂₀ hg₂ t) =
      Real.exp (-t) • S₁.realOperator (d_w * t) (dirichletC0ToL1 hΩ.isBounded (w₁₀ - w₂₀)) +
        ∫ s in (0 : ℝ)..t, F s := by
    rw [map_sub, toLp_one_waterDuhamel hα hα1 hΩ hd_w hT w₁₀ hg₁ ⟨ht_pos, ht.2⟩,
      toLp_one_waterDuhamel hα hα1 hΩ hd_w hT w₂₀ hg₂ ⟨ht_pos, ht.2⟩]
    have hsub := contractionSemigroup_duhamel_diff S₁ (d_w := d_w) ht_pos.le
      (dirichletC0ToL1 hΩ.isBounded w₁₀) (dirichletC0ToL1 hΩ.isBounded w₂₀)
      ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
        (hg₁.mono (Set.Icc_subset_Icc_right ht.2)))
      ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
        (hg₂.mono (Set.Icc_subset_Icc_right ht.2)))
    dsimp only [Function.comp_def] at hsub
    rw [← (dirichletC0ToL1 hΩ.isBounded).map_sub] at hsub
    refine hsub.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [F]
    rw [(CZeroOmega.toLp Ω 1 hΩ.isBounded).map_sub]
  rw [hsplit_toLp]
  have h1_top : eLpNorm ((Real.exp (-t) • (dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded).realOperator
        (d_w * t) (dirichletC0ToL1 hΩ.isBounded (w₁₀ - w₂₀)) :
        Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (Real.exp (-t) * ‖w₁₀ - w₂₀‖) :=
    eLpNorm_top_exp_smul_S1_le hΩ (Real.exp_nonneg _)
      (eLpNorm_top_dirichletC0ToL1_le hΩ.isBounded (w₁₀ - w₂₀))
  let u₁ : Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    Real.exp (-t) • (dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded).realOperator (d_w * t)
      (dirichletC0ToL1 hΩ.isBounded (w₁₀ - w₂₀))
  let u₂ : Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := ∫ s in (0 : ℝ)..t, F s
  have h2_top : eLpNorm (u₂ : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) :=
    eLpNorm_top_intervalIntegral_le ht_pos.le hF_int hM_int hM_nn hF_top
  calc eLpNorm ((u₁ + u₂ : Lp ℝ 1 (volume.restrict (Ω : Set _))) :
        EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict (Ω : Set _))
      ≤ eLpNorm (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict (Ω : Set _)) +
          eLpNorm (u₂ : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞)
            (volume.restrict (Ω : Set _)) := by
        rw [eLpNorm_congr_ae (Lp.coeFn_add u₁ u₂)]
        exact eLpNorm_add_le le_top
    _ ≤ ENNReal.ofReal (Real.exp (-t) * ‖w₁₀ - w₂₀‖) +
          ENNReal.ofReal (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) :=
        add_le_add h1_top h2_top
    _ = ENNReal.ofReal (Real.exp (-t) * ‖w₁₀ - w₂₀‖ +
          ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖g₁ s - g₂ s‖) :=
        (ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hI_nn).symm

private theorem nonneg_of_intervalIntegral_nonneg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    (hF_int : IntervalIntegrable F volume a b) (hF_nn : ∀ s ∈ Set.Ioc a b, 0 ≤ F s) :
    0 ≤ ∫ s in a..b, F s := by
  rw [← Lp.coeFn_nonneg]
  have hle := ae_le_of_intervalIntegral_le hab hF_int.neg
    (intervalIntegrable_const (c := (0 : ℝ))) fun s hs ↦ by
      filter_upwards [Lp.coeFn_neg (F s), (Lp.coeFn_nonneg _).2 (hF_nn s hs)] with x hx1 hx2
      change (-F s : Lp ℝ 1 (volume.restrict Ω)) x ≤ 0
      rw [hx1, Pi.neg_apply, neg_nonpos]; exact hx2
  have h_int_neg : (∫ s in a..b, -F s) = -∫ s in a..b, F s := intervalIntegral.integral_neg
  rw [show (∫ s in a..b, (-F) s) = ∫ s in a..b, -F s from rfl, h_int_neg,
    intervalIntegral.integral_zero] at hle
  filter_upwards [hle, Lp.coeFn_neg (∫ s in a..b, F s)] with x hx1 hx2
  change (-∫ s in a..b, F s : Lp ℝ 1 (volume.restrict Ω)) x ≤ 0 at hx1
  rw [hx2, Pi.neg_apply, neg_nonpos] at hx1
  exact hx1

/-- Gauge-shifted positivity and upper-bound invariance: if `w` satisfies the shifted $L^1(\Omega)$
Duhamel equation for $d_w \Delta - (\mu + 1)I$ with $0 \le w_0 \le R_1$ and forcing
$0 \le h \le (\mu + 1)R_1$, then $0 \le w(t, x) \le R_1$ for all $t \in [0, T]$ and
$x \in \overline{\Omega}$. -/
theorem waterDuhamel_gauge_nonneg_and_le
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T μ R₁ : ℝ} (hμ : 0 ≤ μ) (hR₁ : 0 ≤ R₁)
    {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hw₀_nn : ∀ x, 0 ≤ w₀ x) (hw₀_le : ∀ x, w₀ x ≤ R₁)
    {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))} {h : ℝ → CZeroOmega Ω}
    (hh_cont : ContinuousOn h (Set.Icc 0 T))
    (hh_nn : ∀ s ∈ Set.Icc 0 T, ∀ x, 0 ≤ h s x)
    (hh_le : ∀ s ∈ Set.Icc 0 T, ∀ x, h s x ≤ (μ + 1) * R₁)
    (hw₀ : w 0 = w₀)
    (hmild : ∀ t ∈ Set.Ioc 0 T,
      dirichletC0ToL1 hΩ.isBounded (w t) =
        Real.exp (-((μ + 1) * t)) •
          dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
            (d_w * t).toNNReal (dirichletC0ToL1 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-((μ + 1) * (t - s))) •
            dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
              (d_w * (t - s)).toNNReal (CZeroOmega.toLp Ω 1 hΩ.isBounded (h s))) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ w t x ∧ w t x ≤ R₁ := by
  let Ωs := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let S₁ := dirichletSemigroupL1 (Ω := Ω) hΩ.isBounded
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hw₀]; exact fun x ↦ ⟨hw₀_nn x, hw₀_le x⟩
  let F : ℝ → Lp ℝ 1 (volume.restrict Ωs) := fun s ↦
    Real.exp (-((μ + 1) * (t - s))) • S₁ (d_w * (t - s)).toNNReal
      (CZeroOmega.toLp Ω 1 hΩ.isBounded (h s))
  have hF_cont : ContinuousOn F (Set.Icc 0 t) := by
    have hc : ContinuousOn (fun s ↦ Real.exp (-((μ + 1) * (t - s))) •
        S₁.realOperator (d_w * (t - s)) (CZeroOmega.toLp Ω 1 hΩ.isBounded (h s)))
        (Set.Icc 0 t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)).neg).continuousOn.smul
        ((continuous_contractionSemigroup_realOperator S₁).comp_continuousOn
          ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk
            ((CZeroOmega.toLp Ω 1 hΩ.isBounded).continuous.comp_continuousOn
              (hh_cont.mono (Set.Icc_subset_Icc_right ht.2)))))
    refine hc.congr fun s _ ↦ ?_
    dsimp only [F]
    rw [S₁.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have hF_int : IntervalIntegrable F volume 0 t := hF_cont.intervalIntegrable_of_Icc ht_pos.le
  have hw₀_Lp_nn : 0 ≤ dirichletC0ToL1 hΩ.isBounded w₀ :=
    (Lp.coeFn_nonneg _).1 (by
      filter_upwards [coeFn_dirichletC0ToL1 hΩ.isBounded w₀] with x hx
      rw [Pi.zero_apply, hx]
      exact (dirichletC0_nonneg_iff_extendZero Ω w₀).1 hw₀_nn x)
  have hw_Lp_nn : 0 ≤ dirichletC0ToL1 hΩ.isBounded (w t) := by
    rw [hmild t ⟨ht_pos, ht.2⟩]
    refine add_nonneg (smul_nonneg (Real.exp_nonneg _)
        (dirichletSemigroupL1_nonneg hΩ.isBounded _ hw₀_Lp_nn)) ?_
    refine nonneg_of_intervalIntegral_nonneg ht_pos.le hF_int fun s hs ↦ ?_
    refine smul_nonneg (Real.exp_nonneg _)
      (dirichletSemigroupL1_nonneg hΩ.isBounded _ ?_)
    refine (Lp.coeFn_nonneg _).1 ?_
    filter_upwards [CZeroOmega.coeFn_toLp Ω 1 hΩ.isBounded (h s)] with x hx
    rw [Pi.zero_apply, hx]; exact hh_nn s ⟨hs.1.le, hs.2.trans ht.2⟩ x
  have hw_norm_le : ‖w t‖ ≤ R₁ := by
    let M : ℝ → ℝ := fun s ↦ Real.exp (-((μ + 1) * (t - s))) * ((μ + 1) * R₁)
    have hM_cont : ContinuousOn M (Set.Icc 0 t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)).neg).continuousOn.mul
        continuousOn_const
    have hM_int : IntervalIntegrable M volume 0 t := hM_cont.intervalIntegrable_of_Icc ht_pos.le
    have hM_nn : ∀ s ∈ Set.Ioc 0 t, 0 ≤ M s := fun s _ ↦ by dsimp [M]; positivity
    have hw₀_top : eLpNorm ((dirichletC0ToL1 hΩ.isBounded w₀ :
        Lp ℝ 1 (volume.restrict Ωs)) : EuclideanSpace ℝ (Fin n) → ℝ)
        (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤ ENNReal.ofReal R₁ := by
      refine (eLpNorm_top_dirichletC0ToL1_le hΩ.isBounded w₀).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [DirichletC0Space.norm_le_iff w₀ hR₁]
      exact fun x ↦ abs_le.2 ⟨by linarith [hw₀_nn x], hw₀_le x⟩
    have hh_top : ∀ s ∈ Set.Ioc 0 t,
        eLpNorm ((CZeroOmega.toLp Ω 1 hΩ.isBounded (h s) :
          Lp ℝ 1 (volume.restrict Ωs)) : EuclideanSpace ℝ (Fin n) → ℝ)
          (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤ ENNReal.ofReal ((μ + 1) * R₁) := fun s hs ↦ by
      refine (eLpNorm_top_CZeroOmega_toLp_le hΩ.isBounded (h s)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [CZeroOmega.norm_le_iff]
      have hμR : 0 ≤ (μ + 1) * R₁ := mul_nonneg (by linarith) hR₁
      refine ⟨hμR, fun x ↦ abs_le.2 ?_⟩
      exact ⟨by linarith [hh_nn s ⟨hs.1.le, hs.2.trans ht.2⟩ x],
        hh_le s ⟨hs.1.le, hs.2.trans ht.2⟩ x⟩
    have hF_top : ∀ s ∈ Set.Ioc 0 t,
        eLpNorm (F s : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤
          ENNReal.ofReal (M s) := fun s hs ↦ by
      dsimp only [F, M]
      rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        ← S₁.toStronglyContinuousSemigroup.realOperator_def]
      exact eLpNorm_top_exp_smul_S1_le hΩ (Real.exp_nonneg _) (hh_top s hs)
    have hM_val : Real.exp (-((μ + 1) * t)) * R₁ + ∫ s in (0 : ℝ)..t, M s = R₁ := by
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun r : ℝ ↦ Real.exp (-((μ + 1) * (t - r))) * R₁) (M s) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ -(μ + 1) * t + (μ + 1) * r) (0 + (μ + 1) * 1) s :=
          (hasDerivAt_const s (-(μ + 1) * t)).add ((hasDerivAt_id s).const_mul (μ + 1))
        have h1' : HasDerivAt (fun r : ℝ ↦ -((μ + 1) * (t - r))) (μ + 1) s := by
          convert h1 using 1
          · funext r; ring
          · ring
        convert (h1'.exp).mul_const R₁ using 1
        dsimp only [M]; ring
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hM_int
      rw [hint, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero]
      ring
    have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..t, M s := by
      rw [intervalIntegral.integral_of_le ht_pos.le]
      exact setIntegral_nonneg measurableSet_Ioc hM_nn
    refine norm_le_of_eLpNorm_top_dirichletC0ToL1_le Ω.isOpen hΩ.isBounded (w t) hR₁ ?_
    rw [hmild t ⟨ht_pos, ht.2⟩, ← hM_val]
    let u₁ : Lp ℝ 1 (volume.restrict Ωs) :=
      Real.exp (-((μ + 1) * t)) • S₁ (d_w * t).toNNReal (dirichletC0ToL1 hΩ.isBounded w₀)
    let u₂ : Lp ℝ 1 (volume.restrict Ωs) := ∫ s in (0 : ℝ)..t, F s
    have h1_top : eLpNorm (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ωs) ≤
        ENNReal.ofReal (Real.exp (-((μ + 1) * t)) * R₁) := by
      dsimp only [u₁]
      rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        ← S₁.toStronglyContinuousSemigroup.realOperator_def]
      exact eLpNorm_top_exp_smul_S1_le hΩ (Real.exp_nonneg _) hw₀_top
    calc eLpNorm ((u₁ + u₂ : Lp ℝ 1 (volume.restrict Ωs)) : EuclideanSpace ℝ (Fin n) → ℝ)
          (∞ : ℝ≥0∞) (volume.restrict Ωs)
        ≤ eLpNorm (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ωs) +
            eLpNorm (u₂ : EuclideanSpace ℝ (Fin n) → ℝ) (∞ : ℝ≥0∞) (volume.restrict Ωs) := by
          rw [eLpNorm_congr_ae (Lp.coeFn_add u₁ u₂)]
          exact eLpNorm_add_le le_top
      _ ≤ ENNReal.ofReal (Real.exp (-((μ + 1) * t)) * R₁) +
            ENNReal.ofReal (∫ s in (0 : ℝ)..t, M s) :=
          add_le_add h1_top (eLpNorm_top_intervalIntegral_le ht_pos.le hF_int hM_int hM_nn hF_top)
      _ = ENNReal.ofReal (Real.exp (-((μ + 1) * t)) * R₁ + ∫ s in (0 : ℝ)..t, M s) :=
          (ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) hR₁) hI_nn).symm
  have hw_ext_nn : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ (w t).extendZero y := by
    intro y hy
    by_contra hneg
    rw [not_le] at hneg
    have hpos_vol : 0 < volume.restrict Ωs {z | (w t).extendZero z < 0} := by
      rw [Measure.restrict_apply₀' Ω.isOpen.measurableSet.nullMeasurableSet]
      exact (IsOpen.inter (isOpen_lt (w t).continuous_extendZero continuous_const)
        Ω.isOpen).measure_pos volume ⟨y, hneg, hy⟩
    have hae_nn : ∀ᵐ z ∂volume.restrict Ωs, 0 ≤ (w t).extendZero z := by
      filter_upwards [(Lp.coeFn_nonneg _).2 hw_Lp_nn,
        coeFn_dirichletC0ToL1 hΩ.isBounded (w t)] with z h1 h2
      rw [Pi.zero_apply] at h1; rwa [← h2]
    have hzero : volume.restrict Ωs {z | (w t).extendZero z < 0} = 0 := by
      rw [show {z | (w t).extendZero z < 0} = {z | ¬ 0 ≤ (w t).extendZero z} by
        ext z; simp only [Set.mem_ofPred_eq, not_le], ← ae_iff]
      exact hae_nn
    exact hpos_vol.ne' hzero
  have hw_nn : ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ w t x :=
    (dirichletC0_nonneg_iff_mem Ω (w t)).2 hw_ext_nn
  intro x
  exact ⟨hw_nn x, (le_abs_self _).trans ((DirichletC0Space.abs_apply_le (w t) x).trans hw_norm_le)⟩

end WaterDuhamel

end Papers.arxiv_2601_06681

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Jimenez, Svitlana Mayboroda, Pavlos
   Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez, "Physics-Informed
   Neural Embeddings of PDE Solution Families", arXiv:2607.06348 (v1),
   https://arxiv.org/abs/2607.06348v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_06348.BurgersCounterexample
public import Papers.arxiv_2607_06348.HardyBound

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.Compact

/-!
# Parabolic `H¹_x` Stability, Positive-Time Window Bounds, and Full-Cylinder Space-Time Hardy

This module proves from first principles the unweighted parabolic `H¹_x` stability estimate for the
viscous Burgers equation on `(xMin, xMax) × (0, T)`, the unconditional space-time quotient bound on
positive-time windows `D_τ = (xMin, xMax) × (τ, T)` (`0 < τ < T`), and the full-cylinder `[0, T]`
space-time Hardy bound via mixed derivatives `∂_t ∂_x z` for `arXiv:2607.06348v1`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06348.burgers_parabolic_h1_stability`: first-principles unweighted parabolic
  `H¹_x` stability bound `‖∂_x(ψ - ψ̂)‖_{L²((xMin, xMax) × (0, T))} ≤ K_{H¹} (√ε + √ε̂)`.
* `Papers.arxiv_2607_06348.quotientFactor_l2_le_burgers_window`: unconditional `L²(D_τ)` quotient
  measurability, square-integrability, and norm bound on `(xMin, xMax) × (τ, T)` (`0 < τ < T`).
* `Papers.arxiv_2607_06348.quotientFactor_l2_le_burgers_window_param`: parametric-viscosity
  extension over `(Ω, μ_Ω)` with `ν(ω) ≥ ν_min > 0` (`parabolicH1Const_antitone_nu`).
* `Papers.arxiv_2607_06348.time_weighted_dx_l2_le_mixed_deriv`: temporal Hardy bound
  `‖∂_x z / (1 - exp(-t))‖_{L²(D)} ≤ (2 T / (1 - exp(-T))) ‖∂_t ∂_x z‖_{L²(D)}` on `(0, T)`.
* `Papers.arxiv_2607_06348.quotientFactor_l2_le_full_cylinder_time_hardy`: full-cylinder `[0, T]`
  space-time Hardy bound on `Q_F z` controlled by `‖∂_t ∂_x z‖_{L²(D)}`.

## Source correspondence

* `paper_NCA.tex` (`Appendix D`, `arXiv:2607.06348v1`):
  * Line 880 and lines 1155–1278: `burgers_parabolic_h1_stability`,
    `quotientFactor_l2_le_burgers_window`, `quotientFactor_l2_le_burgers_window_param`,
    `time_weighted_dx_l2_le_mixed_deriv`, `quotientFactor_l2_le_full_cylinder_time_hardy`.

## Formalization Notes

* Appendix D (`paper_NCA.tex`, lines 1257–1270): replaces the refuted singular-time `H¹_x` claim
  down to `t = 0` (`not_singular_time_h1_stability_bound` in `BurgersCounterexample`) with the
  proven unweighted parabolic `H¹_x` stability theorem, the unconditional positive-time window
  quotient estimates on `(xMin, xMax) × (τ, T)` (`0 < τ < T`, for both fixed `ν > 0` and
  parametric `ν(ω) ≥ ν_min > 0`), and the full-cylinder `[0, T]` space-time Hardy bound via
  `∂_t ∂_x z`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_06348

open MeasureTheory Set Filter
open scoped Topology ContDiff

private theorem integrable_finset_sum_bs {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_bs {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_bs s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem parabolic_h1_pointwise_alg {ν M_ψ M_ψhat_x γ z d1 d2 d11 f ψ ψhat_x : ℝ}
    (hν : 0 < ν) (hγ : γ = M_ψ ^ 2 / ν + 2 * M_ψhat_x + 1)
    (hψ_sq : ψ ^ 2 ≤ M_ψ ^ 2) (hψhat_ge : -M_ψhat_x ≤ ψhat_x)
    (hpde : d2 = ν * d11 - ψ * d1 - z * ψhat_x + f) :
    -γ * z ^ 2 + 2 * z * d2 ≤ 2 * ν * (z * d11 + d1 ^ 2) + (-ν * d1 ^ 2 + f ^ 2) := by
  have hsq1 : 0 ≤ (Real.sqrt ν * d1 + (ψ / Real.sqrt ν) * z) ^ 2 := sq_nonneg _
  have hexp_sq1 : (Real.sqrt ν * d1 + (ψ / Real.sqrt ν) * z) ^ 2 =
      ν * d1 ^ 2 + 2 * ψ * z * d1 + (ψ ^ 2 / ν) * z ^ 2 := by
    have hν_ne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
    have hν_sq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
    calc (Real.sqrt ν * d1 + (ψ / Real.sqrt ν) * z) ^ 2
        = Real.sqrt ν ^ 2 * d1 ^ 2 +
            2 * (Real.sqrt ν * (ψ / Real.sqrt ν)) * z * d1 +
            (ψ ^ 2 / Real.sqrt ν ^ 2) * z ^ 2 := by ring
      _ = ν * d1 ^ 2 + 2 * ψ * z * d1 + (ψ ^ 2 / ν) * z ^ 2 := by
          rw [hν_sq, mul_div_cancel₀ _ hν_ne]
  have hψ_div : (ψ ^ 2 / ν) * z ^ 2 ≤ (M_ψ ^ 2 / ν) * z ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hψ_sq hν.le) (sq_nonneg _)
  have hψhat_mul : -2 * ψhat_x * z ^ 2 ≤ 2 * M_ψhat_x * z ^ 2 := by
    nlinarith [sq_nonneg z]
  have hzf_sq : 2 * z * f ≤ z ^ 2 + f ^ 2 := by
    nlinarith [sq_nonneg (z - f)]
  rw [hpde, hγ]
  linarith

/-! ### 1. First-principles unweighted parabolic `H¹_x` stability & positive-time window bound -/

/-- **Unweighted Parabolic `H¹_x` Stability for the Viscous Burgers Equation**:
For two `C²` `n`-head fields `ψ, ψ_hat : ℝ × ℝ → Fin n → ℝ` on `[xMin, xMax] × [0, T]`
(`xMin < xMax`, `T > 0`, viscosity `ν > 0`) sharing the same boundary values at `xMin, xMax` and
initial values at `t = 0`, with uniform bounds `|ψ| ≤ M_ψ` and `|∂_x ψ_hat| ≤ M_ψhat_x` on
`(xMin, xMax) × (0, T)`, spatial integration by parts and an exponential integrating factor yield
`‖∂_x(ψ - ψ̂)‖_{L²((xMin, xMax) × (0, T))} ≤ K_{H¹} (√ε + √ε̂)` with
`K_{H¹} = parabolicH1Const ν T M_ψ M_ψhat_x`. -/
theorem burgers_parabolic_h1_stability {n : ℕ} {ν xMin xMax T M_ψ M_ψhat_x : ℝ}
    (hν : 0 < ν) (hx : xMin < xMax) (hT : 0 < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (ψ ψ_hat : ℝ × ℝ → Fin n → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hψ_hat : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ_hat ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, t) i = ψ_hat (xMin, t) i)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, t) i = ψ_hat (xMax, t) i)
    (hic : ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i)
    (hM_ψ : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, t) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv ψ_hat (x, t) i| ≤ M_ψhat_x) :
    continuumL2Norm (cylinderMeasure xMin xMax 0 T)
        (spatialDeriv (fun ξ i ↦ ψ ξ i - ψ_hat ξ i)) ≤
      parabolicH1Const ν T M_ψ M_ψhat_x *
        (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
          Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by
  let D : Set (ℝ × ℝ) := Icc xMin xMax ×ˢ Icc 0 T
  let z : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ ψ ξ i - ψ_hat ξ i
  have hz_cd : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ z ξ i) D := fun i ↦ (hψ i).sub (hψ_hat i)
  let R_on (φ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
    timeDerivOn xMin xMax 0 T φ ξ i + φ ξ i * spatialDerivOn xMin xMax 0 T φ ξ i -
      ν * spatialSecondDerivOn xMin xMax 0 T φ ξ i
  let f : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ burgersResidual ν ψ ξ i - burgersResidual ν ψ_hat ξ i
  let f_on : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ R_on ψ ξ i - R_on ψ_hat ξ i
  have hR_on_cont : ∀ (φ : ℝ × ℝ → Fin n → ℝ),
      (∀ i, ContDiffOn ℝ 2 (fun ξ ↦ φ ξ i) D) → ∀ i, ContinuousOn (fun ξ ↦ R_on φ ξ i) D := by
    intro φ hφ i
    have h0 := (hφ i).continuousOn
    have ht := (contDiffOn_one_timeDerivOn hx hT hφ i).continuousOn
    have hx1 := (contDiffOn_one_spatialDerivOn hx hT hφ i).continuousOn
    have hxx := continuousOn_spatialSecondDerivOn hx hT hφ i
    exact (ht.add (h0.mul hx1)).sub (continuousOn_const.mul hxx)
  have hR_on_eq : ∀ (φ : ℝ × ℝ → Fin n → ℝ),
      (∀ i, ContDiffOn ℝ 2 (fun ξ ↦ φ ξ i) D) →
      ∀ ξ ∈ Ioo xMin xMax ×ˢ Ioo 0 T, ∀ i, R_on φ ξ i = burgersResidual ν φ ξ i := by
    intro φ hφ ξ hξ i
    dsimp only [R_on]
    rw [burgersResidual_apply,
      timeDeriv_eq_timeDerivOn hφ (Ioo_subset_Icc_self hξ.1) hξ.2 i,
      spatialDeriv_eq_spatialDerivOn hφ hξ.1 (Ioo_subset_Icc_self hξ.2) i,
      spatialSecondDeriv_eq_spatialSecondDerivOn hx hT hφ hξ.1 hξ.2 i]
  let γ : ℝ := M_ψ ^ 2 / ν + 2 * M_ψhat_x + 1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  let μx : Measure ℝ := volume.restrict (Ioo xMin xMax)
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let volD : Measure (ℝ × ℝ) := cylinderMeasure xMin xMax 0 T
  have hae_rect : ∀ᵐ ξ ∂volD, ξ ∈ Ioo xMin xMax ×ˢ Ioo 0 T := by
    dsimp only [volD]
    rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hcoord : ∀ i : Fin n,
      ν * Real.exp (-γ * T) * (∫ ξ, (spatialDeriv z ξ i) ^ 2 ∂volD) ≤
        ∫ ξ, (f ξ i) ^ 2 ∂volD := by
    intro i
    let d1 : ℝ × ℝ → ℝ := fun ξ ↦ spatialDerivOn xMin xMax 0 T z ξ i
    let d2 : ℝ × ℝ → ℝ := fun ξ ↦ timeDerivOn xMin xMax 0 T z ξ i
    let d11 : ℝ × ℝ → ℝ := fun ξ ↦ spatialSecondDerivOn xMin xMax 0 T z ξ i
    let g : ℝ × ℝ → ℝ := fun ξ ↦
      Real.exp (-γ * ξ.2) * (-γ * (z ξ i) ^ 2 + 2 * z ξ i * d2 ξ)
    have hz_cont : ContinuousOn (fun ξ ↦ z ξ i) D := (hz_cd i).continuousOn
    have hd2_cont : ContinuousOn d2 D := (contDiffOn_one_timeDerivOn hx hT hz_cd i).continuousOn
    have hd1_cont : ContinuousOn d1 D := (contDiffOn_one_spatialDerivOn hx hT hz_cd i).continuousOn
    have hd11_cont : ContinuousOn d11 D := continuousOn_spatialSecondDerivOn hx hT hz_cd i
    have hfon_cont : ContinuousOn (fun ξ ↦ f_on ξ i) D :=
      (hR_on_cont ψ hψ i).sub (hR_on_cont ψ_hat hψ_hat i)
    have hg_cont : ContinuousOn g D :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
        ((continuousOn_const.mul (hz_cont.pow 2)).add
          ((continuousOn_const.mul hz_cont).mul hd2_cont))
    have hg_int : Integrable g volD := integrable_cylinder_of_continuousOn hg_cont
    have hd1_sq_int : Integrable (fun ξ ↦ (d1 ξ) ^ 2) volD :=
      integrable_cylinder_of_continuousOn (hd1_cont.pow 2)
    have hfon_sq_int : Integrable (fun ξ ↦ (f_on ξ i) ^ 2) volD :=
      integrable_cylinder_of_continuousOn (hfon_cont.pow 2)
    have htime_nonneg : ∀ x ∈ Ioo xMin xMax, 0 ≤ ∫ t, g (x, t) ∂μt := by
      intro x hx_in
      let G : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * (z (x, t) i) ^ 2
      have hmaps_t : MapsTo (fun t : ℝ ↦ (x, t)) (Icc 0 T) D :=
        fun t ht ↦ ⟨Ioo_subset_Icc_self hx_in, ht⟩
      have hG_cont : ContinuousOn G (Icc 0 T) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hz_cont.comp (continuousOn_const.prodMk continuousOn_id) hmaps_t).pow 2)
      have hG_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt G (g (x, t)) t := by
        intro t ht_in
        have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s))
            (Real.exp (-γ * t) * (-γ)) t := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (Real.hasDerivAt_exp (-γ * t)).comp t ((hasDerivAt_id t).const_mul (-γ))
        have hd_z : HasDerivAt (fun s ↦ z (x, s) i) (d2 (x, t)) t :=
          hasDerivAt_time_of_contDiffOn hz_cd (Ioo_subset_Icc_self hx_in) ht_in i
        have hd_z2 : HasDerivAt (fun s ↦ (z (x, s) i) ^ 2)
            (2 * z (x, t) i * d2 (x, t)) t := by
          have heq : (fun s ↦ (z (x, s) i) ^ 2) = fun s ↦ z (x, s) i * z (x, s) i := by
            ext s; ring
          rw [heq]
          exact (hd_z.mul hd_z).congr_deriv (by ring)
        refine (hd_exp.mul hd_z2).congr_deriv ?_
        dsimp only [g]
        ring
      have hg_ii : IntervalIntegrable (fun t ↦ g (x, t)) volume 0 T :=
        (hg_cont.comp (continuousOn_const.prodMk continuousOn_id) hmaps_t).intervalIntegrable_of_Icc
          hT.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hG_cont
        hG_deriv hg_ii
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc
      dsimp only [μt]
      rw [hftc]
      have hz0 : z (x, 0) i = 0 := sub_eq_zero.mpr (hic x (Ioo_subset_Icc_self hx_in) i)
      dsimp only [G]
      rw [hz0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hint_g_nonneg : 0 ≤ ∫ ξ, g ξ ∂volD := by
      dsimp only [volD]
      rw [cylinderMeasure_def, integral_prod g hg_int]
      exact setIntegral_nonneg measurableSet_Ioo htime_nonneg
    have hspatial_le : ∀ t ∈ Ioo 0 T,
        ∫ x, g (x, t) ∂μx ≤
          -ν * Real.exp (-γ * T) * (∫ x, (d1 (x, t)) ^ 2 ∂μx) +
            ∫ x, (f_on (x, t) i) ^ 2 ∂μx := by
      intro t ht_in
      let Hx : ℝ → ℝ := fun x ↦ z (x, t) i * d1 (x, t)
      let hx_d : ℝ → ℝ := fun x ↦ z (x, t) i * d11 (x, t) + (d1 (x, t)) ^ 2
      have hmaps_x : MapsTo (fun x : ℝ ↦ (x, t)) (Icc xMin xMax) D :=
        fun x hx_m ↦ ⟨hx_m, Ioo_subset_Icc_self ht_in⟩
      have hHx_cont : ContinuousOn Hx (Icc xMin xMax) :=
        (hz_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps_x).mul
          (hd1_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps_x)
      have hHx_deriv : ∀ x ∈ Ioo xMin xMax, HasDerivAt Hx (hx_d x) x := by
        intro x hx_in
        have hd1' := hasDerivAt_space_of_contDiffOn hz_cd hx_in (Ioo_subset_Icc_self ht_in) i
        have hd2' := hasDerivAt_space_second_of_contDiffOn hx hT hz_cd hx_in
          (Ioo_subset_Icc_self ht_in) i
        refine (hd1'.mul hd2').congr_deriv ?_
        dsimp only [hx_d, d1, d11]
        ring
      have hhxd_cont : ContinuousOn hx_d (Icc xMin xMax) :=
        ((hz_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps_x).mul
          (hd11_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps_x)).add
          ((hd1_cont.comp (continuousOn_id.prodMk continuousOn_const) hmaps_x).pow 2)
      have hhxd_ii : IntervalIntegrable hx_d volume xMin xMax :=
        hhxd_cont.intervalIntegrable_of_Icc hx.le
      have hftc_x := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hHx_cont
        hHx_deriv hhxd_ii
      rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo] at hftc_x
      have hz_min : z (xMin, t) i = 0 :=
        sub_eq_zero.mpr (hbc_min t (Ioo_subset_Icc_self ht_in) i)
      have hz_max : z (xMax, t) i = 0 :=
        sub_eq_zero.mpr (hbc_max t (Ioo_subset_Icc_self ht_in) i)
      have hHx_zero : ∫ x, hx_d x ∂μx = 0 := by
        dsimp only [μx]
        rw [hftc_x]
        simp [Hx, hz_min, hz_max]
      have hpde_pt : ∀ x ∈ Ioo xMin xMax,
          g (x, t) ≤ Real.exp (-γ * t) * (2 * ν * hx_d x) +
            Real.exp (-γ * t) * (-ν * (d1 (x, t)) ^ 2 + (f_on (x, t) i) ^ 2) := by
        intro x hx_in
        have hx_c : x ∈ Icc xMin xMax := Ioo_subset_Icc_self hx_in
        have ht_c : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_in
        have hzt_eq : d2 (x, t) =
            timeDerivOn xMin xMax 0 T ψ (x, t) i - timeDerivOn xMin xMax 0 T ψ_hat (x, t) i := by
          have hd := (hasDerivAt_time_of_contDiffOn hψ hx_c ht_in i).sub
            (hasDerivAt_time_of_contDiffOn hψ_hat hx_c ht_in i)
          exact (hasDerivAt_time_of_contDiffOn hz_cd hx_c ht_in i).unique hd
        have hzx_eq : d1 (x, t) =
            spatialDerivOn xMin xMax 0 T ψ (x, t) i -
              spatialDerivOn xMin xMax 0 T ψ_hat (x, t) i := by
          have hd := (hasDerivAt_space_of_contDiffOn hψ hx_in ht_c i).sub
            (hasDerivAt_space_of_contDiffOn hψ_hat hx_in ht_c i)
          exact (hasDerivAt_space_of_contDiffOn hz_cd hx_in ht_c i).unique hd
        have hzxx_eq : d11 (x, t) =
            spatialSecondDerivOn xMin xMax 0 T ψ (x, t) i -
              spatialSecondDerivOn xMin xMax 0 T ψ_hat (x, t) i := by
          have hev_z : (fun y ↦ spatialDerivOn xMin xMax 0 T z (y, t) i) =ᶠ[𝓝 x]
              fun y ↦ spatialDerivOn xMin xMax 0 T ψ (y, t) i -
                spatialDerivOn xMin xMax 0 T ψ_hat (y, t) i := by
            filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
            have hd := (hasDerivAt_space_of_contDiffOn hψ hy ht_c i).sub
              (hasDerivAt_space_of_contDiffOn hψ_hat hy ht_c i)
            exact (hasDerivAt_space_of_contDiffOn hz_cd hy ht_c i).unique hd
          have hd_sub := (hasDerivAt_space_second_of_contDiffOn hx hT hψ hx_in ht_c i).sub
            (hasDerivAt_space_second_of_contDiffOn hx hT hψ_hat hx_in ht_c i)
          have hd_z := hasDerivAt_space_second_of_contDiffOn hx hT hz_cd hx_in ht_c i
          exact hd_z.unique (hd_sub.congr_of_eventuallyEq hev_z)
        have hψhat_dx_eq : spatialDerivOn xMin xMax 0 T ψ_hat (x, t) i =
            spatialDeriv ψ_hat (x, t) i :=
          (spatialDeriv_eq_spatialDerivOn hψ_hat hx_in ht_c i).symm
        have hpde : d2 (x, t) =
            ν * d11 (x, t) - ψ (x, t) i * d1 (x, t) -
              z (x, t) i * spatialDeriv ψ_hat (x, t) i + f_on (x, t) i := by
          dsimp only [f_on, R_on, z]
          rw [hzt_eq, hzx_eq, hzxx_eq, hψhat_dx_eq]
          ring
        have hψ_sq : (ψ (x, t) i) ^ 2 ≤ M_ψ ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg hM_ψ_nn]
            exact hM_ψ x hx_in t ht_in i)
        have hψhat_ge : -M_ψhat_x ≤ spatialDeriv ψ_hat (x, t) i :=
          neg_le_of_abs_le (hM_ψhat_x x hx_in t ht_in i)
        have hinner_le : -γ * (z (x, t) i) ^ 2 + 2 * z (x, t) i * d2 (x, t) ≤
            2 * ν * hx_d x + (-ν * (d1 (x, t)) ^ 2 + (f_on (x, t) i) ^ 2) :=
          parabolic_h1_pointwise_alg hν rfl hψ_sq hψhat_ge hpde
        have hmul_exp := mul_le_mul_of_nonneg_left hinner_le (Real.exp_pos (-γ * t)).le
        simpa only [g, mul_add] using hmul_exp
      have hg_t_int : Integrable (fun x ↦ g (x, t)) μx :=
        ((hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          hmaps_x).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hrhs1_int : Integrable (fun x ↦ Real.exp (-γ * t) * (2 * ν * hx_d x)) μx :=
        (((hhxd_cont.const_mul (2 * ν)).const_mul
          (Real.exp (-γ * t))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hzx2_t_int : Integrable (fun x ↦ (d1 (x, t)) ^ 2) μx :=
        (((hd1_cont.comp (continuousOn_id.prodMk continuousOn_const)
          hmaps_x).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hf2_t_int : Integrable (fun x ↦ (f_on (x, t) i) ^ 2) μx :=
        (((hfon_cont.comp (continuousOn_id.prodMk continuousOn_const)
          hmaps_x).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hrhs2_int : Integrable
          (fun x ↦ Real.exp (-γ * t) * (-ν * (d1 (x, t)) ^ 2 + (f_on (x, t) i) ^ 2)) μx :=
        ((hzx2_t_int.const_mul (-ν)).add hf2_t_int).const_mul (Real.exp (-γ * t))
      have hint_x : ∫ x, g (x, t) ∂μx ≤
          ∫ x, (Real.exp (-γ * t) * (2 * ν * hx_d x) +
            Real.exp (-γ * t) * (-ν * (d1 (x, t)) ^ 2 + (f_on (x, t) i) ^ 2)) ∂μx :=
        setIntegral_mono_on hg_t_int (hrhs1_int.add hrhs2_int) measurableSet_Ioo hpde_pt
      rw [integral_add hrhs1_int hrhs2_int, integral_const_mul, integral_const_mul, hHx_zero,
        mul_zero, mul_zero, zero_add, integral_const_mul,
        integral_add (hzx2_t_int.const_mul (-ν)) hf2_t_int, integral_const_mul] at hint_x
      have hexp_ge : Real.exp (-γ * T) ≤ Real.exp (-γ * t) :=
        Real.exp_le_exp.mpr (by nlinarith [ht_in.2])
      have hexp_le1 : Real.exp (-γ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht_in.1])
      have hzx_nn : 0 ≤ ∫ x, (d1 (x, t)) ^ 2 ∂μx := integral_nonneg fun _ ↦ sq_nonneg _
      have hf_nn : 0 ≤ ∫ x, (f_on (x, t) i) ^ 2 ∂μx := integral_nonneg fun _ ↦ sq_nonneg _
      have hm1 : ν * Real.exp (-γ * T) * (∫ x, (d1 (x, t)) ^ 2 ∂μx) ≤
          ν * Real.exp (-γ * t) * (∫ x, (d1 (x, t)) ^ 2 ∂μx) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hν.le) hzx_nn
      have hm2 : Real.exp (-γ * t) * (∫ x, (f_on (x, t) i) ^ 2 ∂μx) ≤
          1 * ∫ x, (f_on (x, t) i) ^ 2 ∂μx :=
        mul_le_mul_of_nonneg_right hexp_le1 hf_nn
      have hrew : Real.exp (-γ * t) *
          (-ν * (∫ x, (d1 (x, t)) ^ 2 ∂μx) + ∫ x, (f_on (x, t) i) ^ 2 ∂μx) =
          -(ν * Real.exp (-γ * t) * ∫ x, (d1 (x, t)) ^ 2 ∂μx) +
            Real.exp (-γ * t) * ∫ x, (f_on (x, t) i) ^ 2 ∂μx := by ring
      rw [hrew] at hint_x
      linarith
    have hg_symm := integral_prod_symm g hg_int
    have hzx_symm := integral_prod_symm (fun ξ ↦ (d1 ξ) ^ 2) hd1_sq_int
    have hf_symm := integral_prod_symm (fun ξ ↦ (f_on ξ i) ^ 2) hfon_sq_int
    have hmono_t : ∫ t, (∫ x, g (x, t) ∂μx) ∂μt ≤
        ∫ t, (-ν * Real.exp (-γ * T) * (∫ x, (d1 (x, t)) ^ 2 ∂μx) +
          ∫ x, (f_on (x, t) i) ^ 2 ∂μx) ∂μt := by
      refine setIntegral_mono_on hg_int.integral_prod_right
        ((hd1_sq_int.integral_prod_right.const_mul (-ν * Real.exp (-γ * T))).add
          hfon_sq_int.integral_prod_right) measurableSet_Ioo hspatial_le
    rw [integral_add (hd1_sq_int.integral_prod_right.const_mul _) hfon_sq_int.integral_prod_right,
      integral_const_mul] at hmono_t
    have heq_d1 : ∫ ξ, (d1 ξ) ^ 2 ∂volD = ∫ ξ, (spatialDeriv z ξ i) ^ 2 ∂volD := by
      refine integral_congr_ae ?_
      filter_upwards [hae_rect] with ξ hξ
      dsimp only [d1]
      rw [show ξ = (ξ.1, ξ.2) from rfl,
        ← spatialDeriv_eq_spatialDerivOn hz_cd hξ.1 (Ioo_subset_Icc_self hξ.2) i]
    have heq_f : ∫ ξ, (f_on ξ i) ^ 2 ∂volD = ∫ ξ, (f ξ i) ^ 2 ∂volD := by
      refine integral_congr_ae ?_
      filter_upwards [hae_rect] with ξ hξ
      dsimp only [f_on, f]
      rw [hR_on_eq ψ hψ ξ hξ i, hR_on_eq ψ_hat hψ_hat ξ hξ i]
    dsimp only [volD, μx, μt] at hint_g_nonneg hg_symm hzx_symm hf_symm hmono_t heq_d1 heq_f ⊢
    rw [← heq_d1, ← heq_f]
    rw [cylinderMeasure_def] at hint_g_nonneg ⊢
    rw [hg_symm] at hint_g_nonneg
    rw [hzx_symm, hf_symm]
    linarith
  have hzx_all_int : ∀ i : Fin n, Integrable (fun ξ ↦ (spatialDeriv z ξ i) ^ 2) volD := by
    intro i
    have hcont_int : Integrable (fun ξ ↦ (spatialDerivOn xMin xMax 0 T z ξ i) ^ 2) volD :=
      integrable_cylinder_of_continuousOn
        ((contDiffOn_one_spatialDerivOn hx hT hz_cd i).continuousOn.pow 2)
    refine hcont_int.congr ?_
    filter_upwards [hae_rect] with ξ hξ
    rw [← spatialDeriv_eq_spatialDerivOn hz_cd hξ.1 (Ioo_subset_Icc_self hξ.2) i]
  have hf_all_int : ∀ i : Fin n, Integrable (fun ξ ↦ (f ξ i) ^ 2) volD := by
    intro i
    have hcont_int : Integrable (fun ξ ↦ (f_on ξ i) ^ 2) volD :=
      integrable_cylinder_of_continuousOn
        (((hR_on_cont ψ hψ i).sub (hR_on_cont ψ_hat hψ_hat i)).pow 2)
    refine hcont_int.congr ?_
    filter_upwards [hae_rect] with ξ hξ
    dsimp only [f_on, f]
    rw [hR_on_eq ψ hψ ξ hξ i, hR_on_eq ψ_hat hψ_hat ξ hξ i]
  have hsum_coord :
      ν * Real.exp (-γ * T) * (∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD) ≤
        ∫ ξ, (∑ i : Fin n, (f ξ i) ^ 2) ∂volD := by
    rw [integral_finset_sum_bs Finset.univ fun i _ ↦ hzx_all_int i,
      integral_finset_sum_bs Finset.univ fun i _ ↦ hf_all_int i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hsq_bound : ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD ≤
      (parabolicH1Const ν T M_ψ M_ψhat_x) ^ 2 * ∫ ξ, (∑ i : Fin n, (f ξ i) ^ 2) ∂volD := by
    have hK_sq : (parabolicH1Const ν T M_ψ M_ψhat_x) ^ 2 = Real.exp (γ * T) / ν := by
      rw [parabolicH1Const_def, div_pow, Real.sq_sqrt hν.le, sq, ← Real.exp_add]
      congr 2
      dsimp only [γ]
      ring
    rw [hK_sq]
    have hexp_inv : Real.exp (γ * T) * Real.exp (-γ * T) = 1 := by
      rw [← Real.exp_add, show γ * T + -γ * T = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hsum_coord (div_nonneg (Real.exp_pos (γ * T)).le hν.le)
    have hlhs : (Real.exp (γ * T) / ν) *
        (ν * Real.exp (-γ * T) * ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD) =
        ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by
      calc (Real.exp (γ * T) / ν) *
              (ν * Real.exp (-γ * T) * ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD)
          = (Real.exp (γ * T) / ν * ν) * (Real.exp (-γ * T)) *
              ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by ring
        _ = (Real.exp (γ * T) * Real.exp (-γ * T)) *
              ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by
              rw [div_mul_cancel₀ _ hν.ne']
        _ = ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volD := by rw [hexp_inv, one_mul]
    linarith
  have hnorm_le_f : continuumL2Norm volD (spatialDeriv z) ≤
      parabolicH1Const ν T M_ψ M_ψhat_x * continuumL2Norm volD f := by
    rw [continuumL2Norm_def, continuumL2Norm_def]
    calc Real.sqrt (∫ ξ, ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2 ∂volD)
        ≤ Real.sqrt ((parabolicH1Const ν T M_ψ M_ψhat_x) ^ 2 *
            ∫ ξ, ∑ i : Fin n, (f ξ i) ^ 2 ∂volD) := Real.sqrt_le_sqrt hsq_bound
      _ = parabolicH1Const ν T M_ψ M_ψhat_x *
            Real.sqrt (∫ ξ, ∑ i : Fin n, (f ξ i) ^ 2 ∂volD) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (parabolicH1Const_pos hν).le]
  have hR_on_meas : ∀ (φ : ℝ × ℝ → Fin n → ℝ),
      (∀ i, ContDiffOn ℝ 2 (fun ξ ↦ φ ξ i) D) →
      AEStronglyMeasurable (R_on φ) volD := by
    intro φ hφ
    have hsm : AEStronglyMeasurable (R_on φ) (volume.restrict D) :=
      (continuousOn_pi.mpr (hR_on_cont φ hφ)).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_Icc)
    have hsub : Ioo xMin xMax ×ˢ Ioo 0 T ⊆ D :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    dsimp only [volD]
    rw [cylinderMeasure_eq_restrict]
    exact hsm.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hR_meas : AEStronglyMeasurable (burgersResidual ν ψ) volD := by
    refine (hR_on_meas ψ hψ).congr ?_
    filter_upwards [hae_rect] with ξ hξ
    ext i
    exact hR_on_eq ψ hψ ξ hξ i
  have hRhat_meas : AEStronglyMeasurable (burgersResidual ν ψ_hat) volD := by
    refine (hR_on_meas ψ_hat hψ_hat).congr ?_
    filter_upwards [hae_rect] with ξ hξ
    ext i
    exact hR_on_eq ψ_hat hψ_hat ξ hξ i
  have hR_int : Integrable (fun ξ ↦ ∑ i : Fin n, (burgersResidual ν ψ ξ i) ^ 2) volD := by
    have hcont_int : Integrable (fun ξ ↦ ∑ i : Fin n, (R_on ψ ξ i) ^ 2) volD :=
      integrable_finset_sum_bs Finset.univ fun i _ ↦
        integrable_cylinder_of_continuousOn ((hR_on_cont ψ hψ i).pow 2)
    refine hcont_int.congr ?_
    filter_upwards [hae_rect] with ξ hξ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hR_on_eq ψ hψ ξ hξ i]
  have hRhat_int : Integrable (fun ξ ↦ ∑ i : Fin n, (burgersResidual ν ψ_hat ξ i) ^ 2) volD := by
    have hcont_int : Integrable (fun ξ ↦ ∑ i : Fin n, (R_on ψ_hat ξ i) ^ 2) volD :=
      integrable_finset_sum_bs Finset.univ fun i _ ↦
        integrable_cylinder_of_continuousOn ((hR_on_cont ψ_hat hψ_hat i).pow 2)
    refine hcont_int.congr ?_
    filter_upwards [hae_rect] with ξ hξ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hR_on_eq ψ_hat hψ_hat ξ hξ i]
  have htri := continuumL2Norm_sub_le volD (burgersResidual ν ψ) (burgersResidual ν ψ_hat)
    hR_meas hRhat_meas hR_int hRhat_int
  rw [sqrt_burgersResidualEnergy, sqrt_burgersResidualEnergy]
  exact hnorm_le_f.trans (mul_le_mul_of_nonneg_left htri (parabolicH1Const_pos hν).le)

/-- `parabolicH1Const` is antitone in viscosity `ν > 0` for any `T ≥ 0`. -/
theorem parabolicH1Const_antitone_nu {ν₁ ν₂ T M_ψ M_ψhat_x : ℝ}
    (hν₁ : 0 < ν₁) (hν₁₂ : ν₁ ≤ ν₂) (hT : 0 ≤ T) :
    parabolicH1Const ν₂ T M_ψ M_ψhat_x ≤ parabolicH1Const ν₁ T M_ψ M_ψhat_x := by
  rw [parabolicH1Const_def, parabolicH1Const_def]
  have h_div : M_ψ ^ 2 / ν₂ ≤ M_ψ ^ 2 / ν₁ :=
    div_le_div_of_nonneg_left (sq_nonneg M_ψ) hν₁ hν₁₂
  have h_arg : ((M_ψ ^ 2 / ν₂ + 2 * M_ψhat_x + 1) * T) / 2 ≤
      ((M_ψ ^ 2 / ν₁ + 2 * M_ψhat_x + 1) * T) / 2 := by nlinarith
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h_arg)
    (Real.sqrt_pos.mpr hν₁) (Real.sqrt_le_sqrt hν₁₂)

private theorem dx_div_timeWeight_l2_sq_le_window {n : ℕ} {ν xMin xMax τ T M_ψ M_ψhat_x : ℝ}
    (hν : 0 < ν) (hx : xMin < xMax) (hτ : 0 < τ) (hτT : τ < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (ψ ψ_hat : ℝ × ℝ → Fin n → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hψ_hat : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ_hat ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, t) i = ψ_hat (xMin, t) i)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, t) i = ψ_hat (xMax, t) i)
    (hic : ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i)
    (hM_ψ : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, t) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv ψ_hat (x, t) i| ≤ M_ψhat_x) :
    let volDτ := cylinderMeasure xMin xMax τ T
    let z : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ ψ ξ i - ψ_hat ξ i
    Integrable (fun ξ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2) volDτ ∧
      ∫ ξ, ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 ∂volDτ ≤
        (parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) ^ 2 *
          (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
            Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) ^ 2 := by
  intro volDτ z
  let D : Set (ℝ × ℝ) := Icc xMin xMax ×ˢ Icc 0 T
  have hT : 0 < T := hτ.trans hτT
  have hz_cd : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ z ξ i) D := fun i ↦ (hψ i).sub (hψ_hat i)
  let d1 : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ spatialDerivOn xMin xMax 0 T z ξ i
  have hd1_cont : ∀ i, ContinuousOn (fun ξ ↦ d1 ξ i) D := fun i ↦
    (contDiffOn_one_spatialDerivOn hx hT hz_cd i).continuousOn
  have hae_D : ∀ᵐ ξ ∂(cylinderMeasure xMin xMax 0 T), ξ ∈ Ioo xMin xMax ×ˢ Ioo 0 T := by
    rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hae_Dτ : ∀ᵐ ξ ∂volDτ, ξ ∈ Ioo xMin xMax ×ˢ Ioo τ T := by
    dsimp only [volDτ]; rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hzx_D_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2)
      (cylinderMeasure xMin xMax 0 T) := by
    refine (integrable_finset_sum_bs Finset.univ fun i _ ↦
      integrable_cylinder_of_continuousOn ((hd1_cont i).pow 2)).congr ?_
    filter_upwards [hae_D] with ξ hξ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [d1]
    rw [Pi.pow_apply, ← spatialDeriv_eq_spatialDerivOn hz_cd hξ.1 (Ioo_subset_Icc_self hξ.2) i]
  have hle_m : volDτ ≤ cylinderMeasure xMin xMax 0 T := by
    dsimp only [volDτ]; rw [cylinderMeasure_eq_restrict, cylinderMeasure_eq_restrict]
    exact Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo hτ.le le_rfl)) le_rfl
  have hzx_Dτ_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) volDτ :=
    hzx_D_int.mono_measure hle_m
  have htwτ_pos : 0 < timeWeight τ := timeWeight_pos hτ
  have hae_le : ∀ᵐ ξ ∂volDτ,
      (∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2) ≤
        (1 / timeWeight τ) ^ 2 * ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2 := by
    filter_upwards [hae_Dτ] with ξ hξ
    have htw_mono : timeWeight τ ≤ timeWeight ξ.2 := by
      rw [timeWeight_apply, timeWeight_apply]
      linarith [Real.exp_le_exp.mpr (show -ξ.2 ≤ -τ by linarith [hξ.2.1])]
    have hinv_le : (timeWeight ξ.2)⁻¹ ≤ (timeWeight τ)⁻¹ := inv_anti₀ htwτ_pos htw_mono
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 =
        ((timeWeight ξ.2)⁻¹) ^ 2 * (spatialDeriv z ξ i) ^ 2 by ring,
      show (1 / timeWeight τ) ^ 2 * (spatialDeriv z ξ i) ^ 2 =
        ((timeWeight τ)⁻¹) ^ 2 * (spatialDeriv z ξ i) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
    rw [abs_of_pos (inv_pos.mpr (timeWeight_pos (hτ.trans hξ.2.1))),
      abs_of_pos (inv_pos.mpr htwτ_pos)]
    exact hinv_le
  have hq_meas : AEStronglyMeasurable
      (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2) volDτ := by
    have hq_on : AEStronglyMeasurable
        (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (d1 ξ i / timeWeight ξ.2) ^ 2) volDτ := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hsm : AEStronglyMeasurable (fun ξ : ℝ × ℝ ↦ d1 ξ i) (volume.restrict D) :=
        (hd1_cont i).aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      have hsm_τ : AEStronglyMeasurable (fun ξ : ℝ × ℝ ↦ d1 ξ i) volDτ := by
        dsimp only [volDτ]; rw [cylinderMeasure_eq_restrict]
        exact hsm.mono_measure
          (Measure.restrict_mono (Set.prod_mono Ioo_subset_Icc_self
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc hτ.le le_rfl))) le_rfl)
      have hden : Measurable (fun ξ : ℝ × ℝ ↦ (timeWeight ξ.2)⁻¹) :=
        (measurable_const.sub (Real.measurable_exp.comp measurable_snd.neg)).inv
      exact ((hsm_τ.mul hden.aestronglyMeasurable).congr
        (Eventually.of_forall fun ξ ↦ (div_eq_mul_inv _ _).symm)).pow 2
    refine hq_on.congr ?_
    filter_upwards [hae_Dτ] with ξ hξ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [d1]
    rw [show ξ = (ξ.1, ξ.2) from rfl,
      ← spatialDeriv_eq_spatialDerivOn hz_cd hξ.1 ⟨hτ.le.trans hξ.2.1.le, hξ.2.2.le⟩ i]
  have hq_int : Integrable (fun ξ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2)
      volDτ := by
    refine (hzx_Dτ_int.const_mul ((1 / timeWeight τ) ^ 2)).mono hq_meas ?_
    filter_upwards [hae_le] with ξ hξ
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact hξ
  have hint1 : ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2) ∂volDτ ≤
      (1 / timeWeight τ) ^ 2 * ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volDτ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hq_int (hzx_Dτ_int.const_mul _) hae_le
  have hint2 : ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂volDτ ≤
      ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2) ∂(cylinderMeasure xMin xMax 0 T) :=
    integral_mono_measure hle_m (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _) hzx_D_int
  have hstab := burgers_parabolic_h1_stability hν hx hT hM_ψ_nn hM_ψhat_nn ψ ψ_hat
    hψ hψ_hat hbc_min hbc_max hic hM_ψ hM_ψhat_x
  have hstab_sq : ∫ ξ, (∑ i : Fin n, (spatialDeriv z ξ i) ^ 2)
      ∂(cylinderMeasure xMin xMax 0 T) ≤
      (parabolicH1Const ν T M_ψ M_ψhat_x *
        (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
          Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat))) ^ 2 := by
    rw [← continuumL2Norm_sq]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (continuumL2Norm_nonneg _ _),
        abs_of_nonneg (mul_nonneg (parabolicH1Const_pos hν).le (by positivity))]
      exact hstab)
  refine ⟨hq_int, ?_⟩
  calc ∫ ξ, ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 ∂volDτ
      ≤ (1 / timeWeight τ) ^ 2 * ∫ ξ, ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2 ∂volDτ := hint1
    _ ≤ (1 / timeWeight τ) ^ 2 *
          ∫ ξ, ∑ i : Fin n, (spatialDeriv z ξ i) ^ 2 ∂(cylinderMeasure xMin xMax 0 T) :=
        mul_le_mul_of_nonneg_left hint2 (sq_nonneg _)
    _ ≤ (1 / timeWeight τ) ^ 2 *
          (parabolicH1Const ν T M_ψ M_ψhat_x *
            (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
              Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat))) ^ 2 :=
        mul_le_mul_of_nonneg_left hstab_sq (sq_nonneg _)
    _ = (parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) ^ 2 *
          (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
            Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) ^ 2 := by ring

/-- **Unconditional Space-Time Quotient Bound on Positive-Time Windows
`D_τ = (xMin, xMax) × (τ, T)`**:
For any `0 < τ < T`, combining `integrable_sq_quotientFactor` and `quotientFactor_l2_le_hardy` on
`D_τ` with `burgers_parabolic_h1_stability` on `D = (xMin, xMax) × (0, T)` establishes strong
measurability, square-integrability, and an unconditional `L²(D_τ)` bound on `Q_F(ψ - ψ̂)` directly
in terms of the viscous Burgers residual energies `ε` and `ε̂`. -/
theorem quotientFactor_l2_le_burgers_window {n : ℕ} {ν xMin xMax τ T M_ψ M_ψhat_x : ℝ}
    (hν : 0 < ν) (hx : xMin < xMax) (hτ : 0 < τ) (hτT : τ < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (ψ ψ_hat : ℝ × ℝ → Fin n → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hψ_hat : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ_hat ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, t) i = ψ_hat (xMin, t) i)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, t) i = ψ_hat (xMax, t) i)
    (hic : ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, 0) i = ψ_hat (x, 0) i)
    (hM_ψ : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, t) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv ψ_hat (x, t) i| ≤ M_ψhat_x) :
    let volDτ := cylinderMeasure xMin xMax τ T
    let z : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ ψ ξ i - ψ_hat ξ i
    AEStronglyMeasurable (quotientFactor xMin xMax id z) volDτ ∧
      Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volDτ ∧
      continuumL2Norm volDτ (quotientFactor xMin xMax id z) ≤
        (4 * (xMax - xMin) * parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
            Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by
  intro volDτ z
  let D : Set (ℝ × ℝ) := Icc xMin xMax ×ˢ Icc 0 T
  have hT : 0 < T := hτ.trans hτT
  have hz_cd : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ z ξ i) D := fun i ↦ (hψ i).sub (hψ_hat i)
  let μτ : Measure ℝ := volume.restrict (Ioo τ T)
  have hfin : IsFiniteMeasure μτ := ⟨by simp [μτ, Real.volume_Ioo]⟩
  let xs : ℝ → ℝ := fun x ↦ min (max x xMin) xMax
  let ts : ℝ → ℝ := fun s ↦ min (max s τ) T
  let d1 : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ spatialDerivOn xMin xMax 0 T z ξ i
  let zs : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ z (xs ξ.1, ts ξ.2) i
  let zsx : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ d1 (xs ξ.1, ts ξ.2) i
  have hxs_cont : Continuous xs := (continuous_id.max continuous_const).min continuous_const
  have hxs_mem : ∀ x, xs x ∈ Icc xMin xMax := fun x ↦
    ⟨le_min (le_max_right x xMin) hx.le, min_le_right _ _⟩
  have hxs_id : ∀ x ∈ Icc xMin xMax, xs x = x := fun x hx_m ↦ by
    simp [xs, max_eq_left hx_m.1, min_eq_left hx_m.2]
  have hts_meas : Measurable ts := (measurable_id.max measurable_const).min measurable_const
  have hts_pos : ∀ s, 0 < ts s := fun s ↦ lt_min (lt_of_lt_of_le hτ (le_max_right s τ)) hT
  have hts_mem : ∀ s, ts s ∈ Icc 0 T := fun s ↦ ⟨(hts_pos s).le, min_le_right _ _⟩
  have hts_cont : Continuous ts := (continuous_id.max continuous_const).min continuous_const
  have hmaps : ∀ ξ : ℝ × ℝ, (xs ξ.1, ts ξ.2) ∈ D := fun ξ ↦ ⟨hxs_mem ξ.1, hts_mem ξ.2⟩
  have hzs_cont_all : ∀ i, Continuous (fun ξ ↦ zs ξ i) := fun i ↦
    (hz_cd i).continuousOn.comp_continuous ((hxs_cont.comp continuous_fst).prodMk
      (hts_cont.comp continuous_snd)) hmaps
  have hzsx_cont_all : ∀ i, Continuous (fun ξ ↦ zsx ξ i) := fun i ↦
    (contDiffOn_one_spatialDerivOn hx hT hz_cd i).continuousOn.comp_continuous
      ((hxs_cont.comp continuous_fst).prodMk (hts_cont.comp continuous_snd)) hmaps
  have hzs_meas : Measurable zs :=
    measurable_pi_iff.mpr fun i ↦ (hzs_cont_all i).measurable
  have hzs_cont : ∀ s i, ContinuousOn (fun x ↦ zs (x, s) i) (Icc xMin xMax) := fun s i ↦
    ((hzs_cont_all i).comp (continuous_id.prodMk continuous_const)).continuousOn
  have hzs_deriv :
      ∀ s i, ∀ x ∈ Ioo xMin xMax, HasDerivAt (fun y ↦ zs (y, s) i) (zsx (x, s) i) x := by
    intro s i x hx_in
    have hev : (fun y ↦ zs (y, s) i) =ᶠ[𝓝 x] fun y ↦ z (y, ts s) i := by
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
      dsimp only [zs]; rw [hxs_id y (Ioo_subset_Icc_self hy)]
    have hzx_eq : zsx (x, s) i = d1 (x, ts s) i := by
      dsimp only [zsx]; rw [hxs_id x (Ioo_subset_Icc_self hx_in)]
    rw [hzx_eq]
    exact (hasDerivAt_space_of_contDiffOn hz_cd hx_in (hts_mem s) i).congr_of_eventuallyEq hev
  have hzsx_cont : ∀ s i, ContinuousOn (fun x ↦ zsx (x, s) i) (Icc xMin xMax) := fun s i ↦
    ((hzsx_cont_all i).comp (continuous_id.prodMk continuous_const)).continuousOn
  have hzs_min : ∀ s i, zs (xMin, s) i = 0 := fun s i ↦ by
    dsimp only [zs]; rw [hxs_id xMin (left_mem_Icc.mpr hx.le)]
    exact sub_eq_zero.mpr (hbc_min (ts s) (hts_mem s) i)
  have hzs_max : ∀ s i, zs (xMax, s) i = 0 := fun s i ↦ by
    dsimp only [zs]; rw [hxs_id xMax (right_mem_Icc.mpr hx.le)]
    exact sub_eq_zero.mpr (hbc_max (ts s) (hts_mem s) i)
  have hzsx_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (zsx ξ i / timeWeight (ts ξ.2)) ^ 2)
      volDτ := by
    refine integrable_finset_sum_bs Finset.univ fun i _ ↦ integrable_cylinder_of_continuousOn ?_
    have hnum : Continuous (fun ξ : ℝ × ℝ ↦ zsx ξ i) := hzsx_cont_all i
    have hden : Continuous (fun ξ : ℝ × ℝ ↦ timeWeight (ts ξ.2)) :=
      continuous_const.sub (Real.continuous_exp.comp (hts_cont.comp continuous_snd).neg)
    exact ((hnum.div hden fun ξ ↦ (timeWeight_pos (hts_pos ξ.2)).ne').pow 2).continuousOn
  obtain ⟨hQz_meas_s, hQz_int_s, _⟩ := integrable_sq_quotientFactor μτ hx ts hts_meas hts_pos
    zs zsx hzs_meas hzs_cont hzs_deriv hzsx_cont hzs_min hzs_max hzsx_int
  have hhardy := quotientFactor_l2_le_hardy μτ hx ts hts_meas hts_pos zs zsx hzs_meas
    hzs_cont hzs_deriv hzsx_cont hzs_min hzs_max hzsx_int
  have hae_Dτ : ∀ᵐ ξ ∂volDτ, ξ ∈ Ioo xMin xMax ×ˢ Ioo τ T := by
    dsimp only [volDτ]; rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hae_vec : quotientFactor xMin xMax ts zs =ᵐ[volDτ] quotientFactor xMin xMax id z := by
    filter_upwards [hae_Dτ] with ξ hξ
    ext i
    have hxs_eq : xs ξ.1 = ξ.1 := hxs_id ξ.1 (Ioo_subset_Icc_self hξ.1)
    have hts_eq : ts ξ.2 = ξ.2 := by simp [ts, max_eq_left hξ.2.1.le, min_eq_left hξ.2.2.le]
    simp [quotientFactor_apply, zs, hxs_eq, hts_eq]
  have hae_sq : (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (quotientFactor xMin xMax ts zs ξ i) ^ 2) =ᵐ[volDτ]
      fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2 := by
    filter_upwards [hae_vec] with ξ hξ; rw [hξ]
  have hQz_meas : AEStronglyMeasurable (quotientFactor xMin xMax id z) volDτ :=
    hQz_meas_s.congr hae_vec
  have hQz_int : Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volDτ :=
    hQz_int_s.congr hae_sq
  have heq_q : continuumL2Norm volDτ (quotientFactor xMin xMax id z) =
      continuumL2Norm volDτ (quotientFactor xMin xMax ts zs) := by
    rw [continuumL2Norm_def, continuumL2Norm_def, integral_congr_ae hae_sq.symm]
  obtain ⟨_, hdx_sq_le⟩ := dx_div_timeWeight_l2_sq_le_window hν hx hτ hτT
    hM_ψ_nn hM_ψhat_nn ψ ψ_hat hψ hψ_hat hbc_min hbc_max hic hM_ψ hM_ψhat_x
  have hdx_norm_le : continuumL2Norm volDτ (fun ξ i ↦ zsx ξ i / timeWeight (ts ξ.2)) ≤
      (parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
        (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
          Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by
    have hae_dx : (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (zsx ξ i / timeWeight (ts ξ.2)) ^ 2) =ᵐ[volDτ]
        fun ξ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 := by
      filter_upwards [hae_Dτ] with ξ hξ
      have hxs_eq : xs ξ.1 = ξ.1 := hxs_id ξ.1 (Ioo_subset_Icc_self hξ.1)
      have hts_eq : ts ξ.2 = ξ.2 := by simp [ts, max_eq_left hξ.2.1.le, min_eq_left hξ.2.2.le]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [zsx, d1]
      rw [hxs_eq, hts_eq,
        ← spatialDeriv_eq_spatialDerivOn hz_cd hξ.1 ⟨hτ.le.trans hξ.2.1.le, hξ.2.2.le⟩ i]
    rw [continuumL2Norm_def, integral_congr_ae hae_dx]
    calc Real.sqrt (∫ ξ, ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 ∂volDτ)
        ≤ Real.sqrt ((parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) ^ 2 *
            (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
              Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) ^ 2) :=
          Real.sqrt_le_sqrt hdx_sq_le
      _ = (parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
            (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
              Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by
          rw [← mul_pow, Real.sqrt_sq (mul_nonneg
            (div_nonneg (parabolicH1Const_pos hν).le (timeWeight_pos hτ).le) (by positivity))]
  refine ⟨hQz_meas, hQz_int, ?_⟩
  rw [heq_q]
  have h4L : 0 ≤ 4 * (xMax - xMin) := by linarith
  calc continuumL2Norm volDτ (quotientFactor xMin xMax ts zs)
      ≤ 4 * (xMax - xMin) *
          continuumL2Norm volDτ (fun ξ i ↦ zsx ξ i / timeWeight (ts ξ.2)) := hhardy
    _ ≤ 4 * (xMax - xMin) *
          ((parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
            (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
              Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat))) :=
        mul_le_mul_of_nonneg_left hdx_norm_le h4L
    _ = (4 * (xMax - xMin) * parabolicH1Const ν T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ) +
            Real.sqrt (burgersResidualEnergy ν xMin xMax 0 T ψ_hat)) := by ring

/-! ### 2. Full-cylinder `[0, T]` space-time Hardy bounds via `hardy_half_left` -/

/-- **Temporal Hardy bound on the full cylinder `(xMin, xMax) × (0, T)`**:
For any `C²` field `z : ℝ × ℝ → Fin n → ℝ` on `[xMin, xMax] × [0, T]` vanishing on the initial
slice `(xMin, xMax) × {0}`, applying the one-sided Hardy inequality `hardy_half_left` in
`t ∈ (0, T)` together with the concavity secant bound `(1 - exp(-T)) t / T ≤ 1 - exp(-t)` yields
`‖∂_x z / (1 - exp(-t))‖_{L²((xMin, xMax) × (0, T))} ≤ (2 T / (1 - exp(-T))) ‖∂_t ∂_x z‖_{L²(D)}`
and establishes square-integrability of `∂_x z / (1 - exp(-t))` on `(xMin, xMax) × (0, T)`. -/
theorem time_weighted_dx_l2_le_mixed_deriv {n : ℕ} {xMin xMax T : ℝ}
    (hx : xMin < xMax) (hT : 0 < T) (z : ℝ × ℝ → Fin n → ℝ)
    (hz : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ z ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hic : ∀ x ∈ Ioo xMin xMax, ∀ i, z (x, 0) i = 0) :
    Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2)
        (cylinderMeasure xMin xMax 0 T) ∧
      continuumL2Norm (cylinderMeasure xMin xMax 0 T)
          (fun ξ i ↦ spatialDeriv z ξ i / timeWeight ξ.2) ≤
        (2 * T / timeWeight T) *
          continuumL2Norm (cylinderMeasure xMin xMax 0 T) (mixedTimeSpatialDeriv z) := by
  let D : Set (ℝ × ℝ) := Icc xMin xMax ×ˢ Icc 0 T
  let μx : Measure ℝ := volume.restrict (Ioo xMin xMax)
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let volD : Measure (ℝ × ℝ) := cylinderMeasure xMin xMax 0 T
  let d1 : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ spatialDerivOn xMin xMax 0 T z ξ i
  let d21 : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ mixedTimeSpatialDerivOn xMin xMax 0 T z ξ i
  let fq : ℝ × ℝ → ℝ := fun ξ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2
  let fq_on : ℝ × ℝ → ℝ := fun ξ ↦ ∑ i : Fin n, (d1 ξ i / timeWeight ξ.2) ^ 2
  let fm : ℝ × ℝ → ℝ := fun ξ ↦ ∑ i : Fin n, (mixedTimeSpatialDeriv z ξ i) ^ 2
  let fm_on : ℝ × ℝ → ℝ := fun ξ ↦ ∑ i : Fin n, (d21 ξ i) ^ 2
  have htwT : 0 < timeWeight T := timeWeight_pos hT
  have hae_rect : ∀ᵐ ξ ∂volD, ξ ∈ Ioo xMin xMax ×ˢ Ioo 0 T := by
    dsimp only [volD]
    rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hd1_cont : ∀ i, ContinuousOn (fun ξ ↦ d1 ξ i) D := fun i ↦
    (contDiffOn_one_spatialDerivOn hx hT hz i).continuousOn
  have hd21_cont : ∀ i, ContinuousOn (fun ξ ↦ d21 ξ i) D := fun i ↦
    continuousOn_mixedTimeSpatialDerivOn hx hT hz i
  have hzx_zero : ∀ x ∈ Ioo xMin xMax, ∀ i, d1 (x, 0) i = 0 := by
    intro x hx_in i
    have hev : (fun y ↦ z (y, 0) i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
      exact hic y hy i
    have hd : HasDerivAt (fun y ↦ z (y, 0) i) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hasDerivAt_space_of_contDiffOn hz hx_in (left_mem_Icc.mpr hT.le) i).unique hd
  have hfq_on_meas : AEStronglyMeasurable fq_on volD := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hsm_num : AEStronglyMeasurable (fun ξ : ℝ × ℝ ↦ d1 ξ i) volD := by
      have hsm : AEStronglyMeasurable (fun ξ : ℝ × ℝ ↦ d1 ξ i) (volume.restrict D) :=
        (hd1_cont i).aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      dsimp only [volD]
      rw [cylinderMeasure_eq_restrict]
      exact hsm.mono_measure
        (Measure.restrict_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) le_rfl)
    have hden : Measurable (fun ξ : ℝ × ℝ ↦ (timeWeight ξ.2)⁻¹) :=
      (measurable_const.sub (Real.measurable_exp.comp measurable_snd.neg)).inv
    have hdiv : AEStronglyMeasurable (fun ξ : ℝ × ℝ ↦ d1 ξ i / timeWeight ξ.2) volD :=
      (hsm_num.mul hden.aestronglyMeasurable).congr
        (Eventually.of_forall fun ξ ↦ (div_eq_mul_inv _ _).symm)
    exact hdiv.pow 2
  have hfm_on_int : Integrable fm_on volD :=
    integrable_finset_sum_bs Finset.univ fun i _ ↦
      integrable_cylinder_of_continuousOn ((hd21_cont i).pow 2)
  have hfiber : ∀ x ∈ Ioo xMin xMax, Integrable (fun t ↦ fq_on (x, t)) μt ∧
      ∫ t, fq_on (x, t) ∂μt ≤ (2 * T / timeWeight T) ^ 2 * ∫ t, fm_on (x, t) ∂μt := by
    intro x hx_in
    have hmaps_t : MapsTo (fun t : ℝ ↦ (x, t)) (Icc 0 T) D :=
      fun t ht ↦ ⟨Ioo_subset_Icc_self hx_in, ht⟩
    have hcoord : ∀ i : Fin n,
        Integrable (fun t ↦ (d1 (x, t) i / timeWeight t) ^ 2) μt ∧
          ∫ t, (d1 (x, t) i / timeWeight t) ^ 2 ∂μt ≤
            (2 * T / timeWeight T) ^ 2 * ∫ t, (d21 (x, t) i) ^ 2 ∂μt := by
      intro i
      let u : ℝ → ℝ := fun t ↦ d1 (x, t) i
      let u' : ℝ → ℝ := fun t ↦ d21 (x, t) i
      have hu_cont : ContinuousOn u (Icc 0 T) :=
        (hd1_cont i).comp (continuousOn_const.prodMk continuousOn_id) hmaps_t
      have hu'_cont : ContinuousOn u' (Icc 0 T) :=
        (hd21_cont i).comp (continuousOn_const.prodMk continuousOn_id) hmaps_t
      have hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t :=
        fun t ht_in ↦ hasDerivAt_mixed_of_contDiffOn hx hT hz (Ioo_subset_Icc_self hx_in) ht_in i
      have hu0 : u 0 = 0 := hzx_zero x hx_in i
      obtain ⟨hu_int_raw, hu_hardy_raw⟩ := hardy_half_left hT hu_cont hu_deriv hu'_cont hu0
      have hu_int : Integrable (fun t ↦ (u t / t) ^ 2) μt := by
        simp only [sub_zero] at hu_int_raw
        exact hu_int_raw
      have hu_hardy : ∫ t, (u t / t) ^ 2 ∂μt ≤ 4 * ∫ t, (u' t) ^ 2 ∂μt := by
        simpa only [sub_zero] using hu_hardy_raw
      have hpoint : ∀ t ∈ Ioo 0 T,
          (u t / timeWeight t) ^ 2 ≤ (T / timeWeight T) ^ 2 * (u t / t) ^ 2 := by
        intro t ht_in
        have hsec := timeWeight_ge_mul_div hT ht_in.1 ht_in.2
        have hpos_lhs : 0 < timeWeight T * t / T := div_pos (mul_pos htwT ht_in.1) hT
        have hinv := inv_anti₀ hpos_lhs hsec
        rw [inv_div] at hinv
        have htw_t : 0 < timeWeight t := timeWeight_pos ht_in.1
        have heq_rhs : (T / timeWeight T) ^ 2 * (u t / t) ^ 2 =
            (|u t| * (T / (timeWeight T * t))) ^ 2 := by
          rw [mul_pow, sq_abs]
          field_simp [htwT.ne', ht_in.1.ne']
        rw [heq_rhs, show u t / timeWeight t = u t * (timeWeight t)⁻¹ from div_eq_mul_inv _ _,
          ← sq_abs, abs_mul, abs_of_pos (inv_pos.mpr htw_t)]
        exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (inv_pos.mpr htw_t).le)
          (mul_le_mul_of_nonneg_left hinv (abs_nonneg _)) 2
      have hq_cont_Ioo : ContinuousOn (fun t ↦ (u t / timeWeight t) ^ 2) (Ioo 0 T) := by
        refine ((hu_cont.mono Ioo_subset_Icc_self).div ?_ ?_).pow 2
        · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
        · intro t ht_in; exact (timeWeight_pos ht_in.1).ne'
      have hq_int_i : Integrable (fun t ↦ (u t / timeWeight t) ^ 2) μt := by
        refine (hu_int.const_mul ((T / timeWeight T) ^ 2)).mono
          (hq_cont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_in
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
        exact hpoint t ht_in
      have hq_le_i : ∫ t, (u t / timeWeight t) ^ 2 ∂μt ≤
          (2 * T / timeWeight T) ^ 2 * ∫ t, (u' t) ^ 2 ∂μt := by
        have h1 := setIntegral_mono_on hq_int_i (hu_int.const_mul ((T / timeWeight T) ^ 2))
          measurableSet_Ioo hpoint
        rw [integral_const_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left hu_hardy (sq_nonneg (T / timeWeight T))
        have hrew : (T / timeWeight T) ^ 2 * (4 * ∫ t, (u' t) ^ 2 ∂μt) =
            (2 * T / timeWeight T) ^ 2 * ∫ t, (u' t) ^ 2 ∂μt := by ring
        linarith
      exact ⟨hq_int_i, hq_le_i⟩
    have hfq_t_int : Integrable (fun t ↦ fq_on (x, t)) μt :=
      integrable_finset_sum_bs Finset.univ fun i _ ↦ (hcoord i).1
    have hfm_t_int :
        ∀ i : Fin n, Integrable (fun t ↦ (d21 (x, t) i) ^ 2) μt :=
      fun i ↦ (((hd21_cont i).comp (continuousOn_const.prodMk continuousOn_id)
        hmaps_t).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsum_le : ∫ t, fq_on (x, t) ∂μt ≤ (2 * T / timeWeight T) ^ 2 * ∫ t, fm_on (x, t) ∂μt := by
      dsimp only [fq_on, fm_on]
      rw [integral_finset_sum_bs Finset.univ fun i _ ↦ (hcoord i).1,
        integral_finset_sum_bs Finset.univ fun i _ ↦ hfm_t_int i, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2
    exact ⟨hfq_t_int, hsum_le⟩
  have hfm_outer_int : Integrable (fun x ↦ ∫ t, fm_on (x, t) ∂μt) μx := by
    have h := hfm_on_int
    dsimp only [volD] at h
    rw [cylinderMeasure_def] at h
    exact h.integral_prod_left
  have hfq_on_prod_int : Integrable fq_on volD := by
    have hfq_meas' : AEStronglyMeasurable fq_on (μx.prod μt) := by
      dsimp only [volD] at hfq_on_meas
      rwa [cylinderMeasure_def] at hfq_on_meas
    dsimp only [volD]
    rw [cylinderMeasure_def, integrable_prod_iff hfq_meas']
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx_in
      exact (hfiber x hx_in).1
    · refine (hfm_outer_int.const_mul ((2 * T / timeWeight T) ^ 2)).mono ?_ ?_
      · have hsm : AEStronglyMeasurable (fun x ↦ ∫ t, fq_on (x, t) ∂μt) μx :=
          hfq_meas'.integral_prod_right'
        have heq : (fun x ↦ ∫ t, ‖fq_on (x, t)‖ ∂μt) = fun x ↦ ∫ t, fq_on (x, t) ∂μt := by
          ext x
          exact integral_congr_ae (Eventually.of_forall fun _ ↦
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rwa [heq]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx_in
        have hnorm_eq : (∫ t, ‖fq_on (x, t)‖ ∂μt) = ∫ t, fq_on (x, t) ∂μt :=
          integral_congr_ae (Eventually.of_forall fun _ ↦
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        exact (hfiber x hx_in).2
  have hae_fq : fq_on =ᵐ[volD] fq := by
    filter_upwards [hae_rect] with ξ hξ
    dsimp only [fq_on, fq, d1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← spatialDeriv_eq_spatialDerivOn hz hξ.1 (Ioo_subset_Icc_self hξ.2) i]
  have hae_fm : fm_on =ᵐ[volD] fm := by
    filter_upwards [hae_rect] with ξ hξ
    dsimp only [fm_on, fm, d21]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mixedTimeSpatialDeriv_eq_mixedTimeSpatialDerivOn hx hT hz hξ.1 hξ.2 i]
  have hfq_prod_int : Integrable fq volD := hfq_on_prod_int.congr hae_fq
  have hint_le_on : ∫ ξ, fq_on ξ ∂volD ≤ (2 * T / timeWeight T) ^ 2 * ∫ ξ, fm_on ξ ∂volD := by
    have hfq_p := hfq_on_prod_int
    have hfm_p := hfm_on_int
    dsimp only [volD] at hfq_p hfm_p ⊢
    rw [cylinderMeasure_def] at hfq_p hfm_p ⊢
    rw [integral_prod fq_on hfq_p, integral_prod fm_on hfm_p, ← integral_const_mul]
    exact setIntegral_mono_on hfq_p.integral_prod_left
      (hfm_outer_int.const_mul _) measurableSet_Ioo fun x hx_in ↦ (hfiber x hx_in).2
  have hint_le : ∫ ξ, fq ξ ∂volD ≤ (2 * T / timeWeight T) ^ 2 * ∫ ξ, fm ξ ∂volD := by
    rw [← integral_congr_ae hae_fq, ← integral_congr_ae hae_fm]
    exact hint_le_on
  refine ⟨hfq_prod_int, ?_⟩
  rw [continuumL2Norm_def, continuumL2Norm_def]
  calc Real.sqrt (∫ ξ, fq ξ ∂volD)
      ≤ Real.sqrt ((2 * T / timeWeight T) ^ 2 * ∫ ξ, fm ξ ∂volD) := Real.sqrt_le_sqrt hint_le
    _ = (2 * T / timeWeight T) * Real.sqrt (∫ ξ, fm ξ ∂volD) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Full-Cylinder `[0, T]` Space-Time Hardy Bound on `Q_F z`**:
Combining spatial Hardy (`integrable_sq_quotientFactor`, `quotientFactor_l2_le_hardy`) and temporal
Hardy (`time_weighted_dx_l2_le_mixed_deriv`) establishes strong measurability, square-integrability,
and the `L²((xMin, xMax) × (0, T))` bound
`‖Q_F z‖_{L²(D)} ≤ (8 (xMax - xMin) T / (1 - exp(-T))) ‖∂_t ∂_x z‖_{L²(D)}` down to `t = 0`. -/
theorem quotientFactor_l2_le_full_cylinder_time_hardy {n : ℕ} {xMin xMax T : ℝ}
    (hx : xMin < xMax) (hT : 0 < T) (z : ℝ × ℝ → Fin n → ℝ)
    (hz : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ z ξ i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ t ∈ Icc 0 T, ∀ i, z (xMin, t) i = 0)
    (hbc_max : ∀ t ∈ Icc 0 T, ∀ i, z (xMax, t) i = 0)
    (hic : ∀ x ∈ Ioo xMin xMax, ∀ i, z (x, 0) i = 0) :
    let volD := cylinderMeasure xMin xMax 0 T
    AEStronglyMeasurable (quotientFactor xMin xMax id z) volD ∧
      Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volD ∧
      continuumL2Norm volD (quotientFactor xMin xMax id z) ≤
        (8 * (xMax - xMin) * T / timeWeight T) *
          continuumL2Norm volD (mixedTimeSpatialDeriv z) := by
  intro volD
  let D : Set (ℝ × ℝ) := Icc xMin xMax ×ˢ Icc 0 T
  obtain ⟨hzx_int, htime⟩ := time_weighted_dx_l2_le_mixed_deriv hx hT z hz hic
  let xs : ℝ → ℝ := fun x ↦ min (max x xMin) xMax
  let tc0 : ℝ → ℝ := fun s ↦ min (max s 0) T
  let tc : ℝ → ℝ := fun s ↦ if s ∈ Ioo 0 T then s else T / 2
  let d1 : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦ spatialDerivOn xMin xMax 0 T z ξ i
  let zc : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦
    if ξ.2 ∈ Ioo 0 T then z (xs ξ.1, tc0 ξ.2) i else z (xs ξ.1, T / 2) i
  let zcx : ℝ × ℝ → Fin n → ℝ := fun ξ i ↦
    if ξ.2 ∈ Ioo 0 T then d1 (xs ξ.1, tc0 ξ.2) i else d1 (xs ξ.1, T / 2) i
  have hxs_cont : Continuous xs := (continuous_id.max continuous_const).min continuous_const
  have hxs_mem : ∀ x, xs x ∈ Icc xMin xMax := fun x ↦
    ⟨le_min (le_max_right x xMin) hx.le, min_le_right _ _⟩
  have hxs_id : ∀ x ∈ Icc xMin xMax, xs x = x := fun x hx_m ↦ by
    simp [xs, max_eq_left hx_m.1, min_eq_left hx_m.2]
  have htc0_cont : Continuous tc0 := (continuous_id.max continuous_const).min continuous_const
  have htc0_mem : ∀ s, tc0 s ∈ Icc 0 T := fun s ↦
    ⟨le_min (le_max_right s 0) hT.le, min_le_right _ _⟩
  have htc0_id : ∀ s ∈ Icc 0 T, tc0 s = s := fun s hs ↦ by
    simp [tc0, max_eq_left hs.1, min_eq_left hs.2]
  have htc_meas : Measurable tc := measurable_id.piecewise measurableSet_Ioo measurable_const
  have htc_pos : ∀ s, 0 < tc s := by
    intro s
    dsimp only [tc]
    split_ifs with hs
    · exact hs.1
    · linarith
  have htc_mem : ∀ s, tc s ∈ Icc 0 T := by
    intro s
    dsimp only [tc]
    split_ifs with hs
    · exact Ioo_subset_Icc_self hs
    · exact ⟨by linarith, by linarith⟩
  have hzc_eq_tc : ∀ x s i, zc (x, s) i = z (xs x, tc s) i := by
    intro x s i
    dsimp only [zc, tc]
    split_ifs with hs
    · rw [htc0_id s (Ioo_subset_Icc_self hs)]
    · rfl
  have hzcx_eq_tc : ∀ x s i, zcx (x, s) i = d1 (xs x, tc s) i := by
    intro x s i
    dsimp only [zcx, tc]
    split_ifs with hs
    · rw [htc0_id s (Ioo_subset_Icc_self hs)]
    · rfl
  have hmaps0 : ∀ ξ : ℝ × ℝ, (xs ξ.1, tc0 ξ.2) ∈ D := fun ξ ↦ ⟨hxs_mem ξ.1, htc0_mem ξ.2⟩
  have hmaps_mid : ∀ ξ : ℝ × ℝ, (xs ξ.1, T / 2) ∈ D := fun ξ ↦
    ⟨hxs_mem ξ.1, by linarith, by linarith⟩
  have hzc_meas : Measurable zc := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hm1 : Measurable (fun ξ : ℝ × ℝ ↦ z (xs ξ.1, tc0 ξ.2) i) :=
      ((hz i).continuousOn.comp_continuous ((hxs_cont.comp continuous_fst).prodMk
        (htc0_cont.comp continuous_snd)) hmaps0).measurable
    have hm2 : Measurable (fun ξ : ℝ × ℝ ↦ z (xs ξ.1, T / 2) i) :=
      ((hz i).continuousOn.comp_continuous ((hxs_cont.comp continuous_fst).prodMk
        continuous_const) hmaps_mid).measurable
    exact hm1.piecewise (measurableSet_Ioo.preimage measurable_snd) hm2
  have hzc_cont : ∀ s i, ContinuousOn (fun x ↦ zc (x, s) i) (Icc xMin xMax) := by
    intro s i
    have hfun : (fun x ↦ zc (x, s) i) = fun x ↦ z (xs x, tc s) i := funext fun x ↦ hzc_eq_tc x s i
    rw [hfun]
    exact ((hz i).continuousOn.comp_continuous (hxs_cont.prodMk continuous_const)
      fun x ↦ ⟨hxs_mem x, htc_mem s⟩).continuousOn
  have hzc_deriv :
      ∀ s i, ∀ x ∈ Ioo xMin xMax, HasDerivAt (fun y ↦ zc (y, s) i) (zcx (x, s) i) x := by
    intro s i x hx_in
    have hev : (fun y ↦ zc (y, s) i) =ᶠ[𝓝 x] fun y ↦ z (y, tc s) i := by
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
      rw [hzc_eq_tc y s i, hxs_id y (Ioo_subset_Icc_self hy)]
    rw [hzcx_eq_tc x s i, hxs_id x (Ioo_subset_Icc_self hx_in)]
    exact (hasDerivAt_space_of_contDiffOn hz hx_in (htc_mem s) i).congr_of_eventuallyEq hev
  have hzcx_cont : ∀ s i, ContinuousOn (fun x ↦ zcx (x, s) i) (Icc xMin xMax) := by
    intro s i
    have hfun : (fun x ↦ zcx (x, s) i) = fun x ↦ d1 (xs x, tc s) i :=
      funext fun x ↦ hzcx_eq_tc x s i
    rw [hfun]
    exact ((contDiffOn_one_spatialDerivOn hx hT hz i).continuousOn.comp_continuous
      (hxs_cont.prodMk continuous_const) fun x ↦ ⟨hxs_mem x, htc_mem s⟩).continuousOn
  have hzc_min : ∀ s i, zc (xMin, s) i = 0 := fun s i ↦ by
    rw [hzc_eq_tc xMin s i, hxs_id xMin (left_mem_Icc.mpr hx.le)]
    exact hbc_min (tc s) (htc_mem s) i
  have hzc_max : ∀ s i, zc (xMax, s) i = 0 := fun s i ↦ by
    rw [hzc_eq_tc xMax s i, hxs_id xMax (right_mem_Icc.mpr hx.le)]
    exact hbc_max (tc s) (htc_mem s) i
  have hae_zx : (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (zcx ξ i / timeWeight (tc ξ.2)) ^ 2) =ᵐ[volD]
      fun ξ ↦ ∑ i : Fin n, (spatialDeriv z ξ i / timeWeight ξ.2) ^ 2 := by
    have hrect : volD = volume.restrict (Ioo xMin xMax ×ˢ Ioo 0 T) := by
      dsimp only [volD]
      rw [cylinderMeasure_eq_restrict]
    rw [hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    have htc_eq : tc ξ.2 = ξ.2 := by
      dsimp only [tc]
      split_ifs with h
      · rfl
      · exact (h hξ.2).elim
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hzcx_eq_tc ξ.1 ξ.2 i, hxs_id ξ.1 (Ioo_subset_Icc_self hξ.1), htc_eq]
    dsimp only [d1]
    rw [← spatialDeriv_eq_spatialDerivOn hz hξ.1 (Ioo_subset_Icc_self hξ.2) i]
  have hzcx_int : Integrable (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (zcx ξ i / timeWeight (tc ξ.2)) ^ 2)
      volD :=
    hzx_int.congr hae_zx.symm
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have hfin : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioo]⟩
  obtain ⟨hQz_meas_c, hQz_int_c, _⟩ := integrable_sq_quotientFactor μt hx tc htc_meas htc_pos
    zc zcx hzc_meas hzc_cont hzc_deriv hzcx_cont hzc_min hzc_max hzcx_int
  have hhardy := quotientFactor_l2_le_hardy μt hx tc htc_meas htc_pos zc zcx hzc_meas
    hzc_cont hzc_deriv hzcx_cont hzc_min hzc_max hzcx_int
  have hae_vec : quotientFactor xMin xMax tc zc =ᵐ[volD] quotientFactor xMin xMax id z := by
    have hrect : volD = volume.restrict (Ioo xMin xMax ×ˢ Ioo 0 T) := by
      dsimp only [volD]
      rw [cylinderMeasure_eq_restrict]
    rw [hrect]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    ext i
    have htc_eq : tc ξ.2 = ξ.2 := by
      dsimp only [tc]
      split_ifs with h
      · rfl
      · exact (h hξ.2).elim
    rw [quotientFactor_apply, quotientFactor_apply, hzc_eq_tc ξ.1 ξ.2 i,
      hxs_id ξ.1 (Ioo_subset_Icc_self hξ.1), htc_eq, id_eq]
  have hae_q : (fun ξ : ℝ × ℝ ↦ ∑ i : Fin n, (quotientFactor xMin xMax tc zc ξ i) ^ 2) =ᵐ[volD]
      fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2 := by
    filter_upwards [hae_vec] with ξ hξ
    rw [hξ]
  have hQz_meas : AEStronglyMeasurable (quotientFactor xMin xMax id z) volD :=
    hQz_meas_c.congr hae_vec
  have hQz_int : Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax id z ξ i) ^ 2) volD :=
    hQz_int_c.congr hae_q
  have heq_q : continuumL2Norm volD (quotientFactor xMin xMax id z) =
      continuumL2Norm volD (quotientFactor xMin xMax tc zc) := by
    rw [continuumL2Norm_def, continuumL2Norm_def, integral_congr_ae hae_q.symm]
  have heq_zx : continuumL2Norm volD (fun ξ i ↦ zcx ξ i / timeWeight (tc ξ.2)) =
      continuumL2Norm volD (fun ξ i ↦ spatialDeriv z ξ i / timeWeight ξ.2) := by
    rw [continuumL2Norm_def, continuumL2Norm_def, integral_congr_ae hae_zx]
  refine ⟨hQz_meas, hQz_int, ?_⟩
  rw [heq_q]
  have h4L : 0 ≤ 4 * (xMax - xMin) := by linarith
  calc continuumL2Norm volD (quotientFactor xMin xMax tc zc)
      ≤ 4 * (xMax - xMin) *
          continuumL2Norm volD (fun ξ i ↦ zcx ξ i / timeWeight (tc ξ.2)) := hhardy
    _ = 4 * (xMax - xMin) *
          continuumL2Norm volD (fun ξ i ↦ spatialDeriv z ξ i / timeWeight ξ.2) := by rw [heq_zx]
    _ ≤ 4 * (xMax - xMin) *
          ((2 * T / timeWeight T) * continuumL2Norm volD (mixedTimeSpatialDeriv z)) :=
        mul_le_mul_of_nonneg_left htime h4L
    _ = (8 * (xMax - xMin) * T / timeWeight T) *
          continuumL2Norm volD (mixedTimeSpatialDeriv z) := by ring

/-! ### 3. Parametric-viscosity positive-time window stability over parameter measure spaces -/

/-- **Parametric-Viscosity Positive-Time Window Quotient Bound** (Appendix D, line 880 and
lines 1255–1278):
For a finite parameter measure space `(Ω, μ_Ω)` with uniformly positive viscosity `0 < ν_min ≤ ν θ`
and jointly measurable fields `ψ, ψ_hat : ℝ × (ℝ × Ω) → Fin n → ℝ` that are slice-wise `C²` on
`[xMin, xMax] × [0, T]` with matching boundary and initial data, uniform bounds `|ψ| ≤ M_ψ`,
`|∂_x ψ_hat| ≤ M_ψhat_x`, and `μ_Ω`-integrable residual energies `ε(θ)` and `ε̂(θ)`, the quotient
`Q_F(ψ - ψ̂)` is square-integrable on `(xMin, xMax) × ((τ, T) × Ω)` and satisfies
`‖Q_F z‖_{L²(D_τ × Ω)} ≤ (4 L K_{H¹}(ν_min) / (1 - exp(-τ))) * (√(∫ ε dμ_Ω) + √(∫ ε̂ dμ_Ω))`.
-/
theorem quotientFactor_l2_le_burgers_window_param {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ_Ω : Measure Ω) [IsFiniteMeasure μ_Ω] {ν_min xMin xMax τ T M_ψ M_ψhat_x : ℝ}
    (hν_min : 0 < ν_min) (hx : xMin < xMax) (hτ : 0 < τ) (hτT : τ < T)
    (hM_ψ_nn : 0 ≤ M_ψ) (hM_ψhat_nn : 0 ≤ M_ψhat_x)
    (ν : Ω → ℝ) (hν_ge : ∀ θ, ν_min ≤ ν θ)
    (ψ ψ_hat : ℝ × (ℝ × Ω) → Fin n → ℝ)
    (hψ_meas : Measurable ψ) (hψhat_meas : Measurable ψ_hat)
    (hψ : ∀ θ i, ContDiffOn ℝ 2 (fun p ↦ ψ (p.1, (p.2, θ)) i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hψ_hat : ∀ θ i, ContDiffOn ℝ 2 (fun p ↦ ψ_hat (p.1, (p.2, θ)) i) (Icc xMin xMax ×ˢ Icc 0 T))
    (hbc_min : ∀ θ, ∀ t ∈ Icc 0 T, ∀ i, ψ (xMin, (t, θ)) i = ψ_hat (xMin, (t, θ)) i)
    (hbc_max : ∀ θ, ∀ t ∈ Icc 0 T, ∀ i, ψ (xMax, (t, θ)) i = ψ_hat (xMax, (t, θ)) i)
    (hic : ∀ θ, ∀ x ∈ Icc xMin xMax, ∀ i, ψ (x, (0, θ)) i = ψ_hat (x, (0, θ)) i)
    (hM_ψ : ∀ θ, ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i, |ψ (x, (t, θ)) i| ≤ M_ψ)
    (hM_ψhat_x : ∀ θ, ∀ x ∈ Ioo xMin xMax, ∀ t ∈ Ioo 0 T, ∀ i,
      |spatialDeriv (fun p ↦ ψ_hat (p.1, (p.2, θ))) (x, t) i| ≤ M_ψhat_x)
    (hε_int : Integrable (fun θ ↦ burgersResidualEnergy (ν θ) xMin xMax 0 T
      (fun p ↦ ψ (p.1, (p.2, θ)))) μ_Ω)
    (hεhat_int : Integrable (fun θ ↦ burgersResidualEnergy (ν θ) xMin xMax 0 T
      (fun p ↦ ψ_hat (p.1, (p.2, θ)))) μ_Ω) :
    let volDτΩ := (volume.restrict (Ioo xMin xMax)).prod ((volume.restrict (Ioo τ T)).prod μ_Ω)
    let z : ℝ × (ℝ × Ω) → Fin n → ℝ := fun ξ i ↦ ψ ξ i - ψ_hat ξ i
    AEStronglyMeasurable (quotientFactor xMin xMax Prod.fst z) volDτΩ ∧
      Integrable (fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax Prod.fst z ξ i) ^ 2) volDτΩ ∧
      continuumL2Norm volDτΩ (quotientFactor xMin xMax Prod.fst z) ≤
        (4 * (xMax - xMin) * parabolicH1Const ν_min T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (∫ θ, burgersResidualEnergy (ν θ) xMin xMax 0 T
              (fun p ↦ ψ (p.1, (p.2, θ))) ∂μ_Ω) +
            Real.sqrt (∫ θ, burgersResidualEnergy (ν θ) xMin xMax 0 T
              (fun p ↦ ψ_hat (p.1, (p.2, θ))) ∂μ_Ω)) := by
  intro volDτΩ z
  let D : Set (ℝ × ℝ) := Icc xMin xMax ×ˢ Icc 0 T
  have hT : 0 < T := hτ.trans hτT
  let zθ (θ : Ω) (p : ℝ × ℝ) (i : Fin n) : ℝ := z (p.1, (p.2, θ)) i
  have hz_cd : ∀ θ i, ContDiffOn ℝ 2 (fun p ↦ zθ θ p i) D :=
    fun θ i ↦ (hψ θ i).sub (hψ_hat θ i)
  let μx : Measure ℝ := volume.restrict (Ioo xMin xMax)
  let μτ : Measure ℝ := volume.restrict (Ioo τ T)
  let μ_param : Measure (ℝ × Ω) := μτ.prod μ_Ω
  have hfinτ : IsFiniteMeasure μτ := ⟨by simp [μτ, Real.volume_Ioo]⟩
  let xs : ℝ → ℝ := fun x ↦ min (max x xMin) xMax
  let ts : ℝ → ℝ := fun s ↦ min (max s τ) T
  let tθ : ℝ × Ω → ℝ := fun p ↦ ts p.1
  let d1 (ξ : ℝ × (ℝ × Ω)) (i : Fin n) : ℝ :=
    spatialDerivOn xMin xMax 0 T (zθ ξ.2.2) (ξ.1, ξ.2.1) i
  let zs : ℝ × (ℝ × Ω) → Fin n → ℝ := fun ξ i ↦ z (xs ξ.1, (ts ξ.2.1, ξ.2.2)) i
  let zsx : ℝ × (ℝ × Ω) → Fin n → ℝ := fun ξ i ↦ d1 (xs ξ.1, (ts ξ.2.1, ξ.2.2)) i
  have hxs_cont : Continuous xs := (continuous_id.max continuous_const).min continuous_const
  have hxs_meas : Measurable xs := hxs_cont.measurable
  have hxs_mem : ∀ x, xs x ∈ Icc xMin xMax := fun x ↦
    ⟨le_min (le_max_right x xMin) hx.le, min_le_right _ _⟩
  have hxs_id : ∀ x ∈ Icc xMin xMax, xs x = x := fun x hx_m ↦ by
    simp [xs, max_eq_left hx_m.1, min_eq_left hx_m.2]
  have hts_cont : Continuous ts := (continuous_id.max continuous_const).min continuous_const
  have hts_meas : Measurable ts := hts_cont.measurable
  have hts_pos : ∀ s, 0 < ts s := fun s ↦ lt_min (lt_of_lt_of_le hτ (le_max_right s τ)) hT
  have hts_mem : ∀ s, ts s ∈ Icc 0 T := fun s ↦ ⟨(hts_pos s).le, min_le_right _ _⟩
  have htθ_meas : Measurable tθ := hts_meas.comp measurable_fst
  have htθ_pos : ∀ p, 0 < tθ p := fun p ↦ hts_pos p.1
  have hz_meas : Measurable z := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp hψ_meas).sub ((measurable_pi_apply i).comp hψhat_meas)
  have hzs_meas : Measurable zs := hz_meas.comp <| (hxs_meas.comp measurable_fst).prodMk
    ((hts_meas.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hzsx_meas : Measurable zsx := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    let half : ℝ := (xMin + xMax) / 2
    let hstep (m : ℕ) : ℝ := (xMax - xMin) / (2 * ((m : ℝ) + 1))
    let approx (m : ℕ) (ξ : ℝ × (ℝ × Ω)) : ℝ :=
      if xs ξ.1 ≤ half then
        (z (xs ξ.1 + hstep m, (ts ξ.2.1, ξ.2.2)) i - z (xs ξ.1, (ts ξ.2.1, ξ.2.2)) i) / hstep m
      else
        (z (xs ξ.1, (ts ξ.2.1, ξ.2.2)) i - z (xs ξ.1 - hstep m, (ts ξ.2.1, ξ.2.2)) i) / hstep m
    have happrox_meas : ∀ m : ℕ, Measurable (approx m) := fun m ↦ by
      have hx_m : Measurable (fun ξ : ℝ × (ℝ × Ω) ↦ xs ξ.1) := hxs_meas.comp measurable_fst
      have hsnd_m : Measurable (fun ξ : ℝ × (ℝ × Ω) ↦ (ts ξ.2.1, ξ.2.2)) :=
        (hts_meas.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)
      have hm (g : ℝ × (ℝ × Ω) → ℝ) (hg : Measurable g) :
          Measurable (fun ξ ↦ z (g ξ, (ts ξ.2.1, ξ.2.2)) i) :=
        (measurable_pi_apply i).comp (hz_meas.comp (hg.prodMk hsnd_m))
      exact ((hm _ (hx_m.add measurable_const)).sub (hm _ hx_m) |>.div_const _).piecewise
        (hx_m measurableSet_Iic)
        ((hm _ hx_m).sub (hm _ (hx_m.sub measurable_const)) |>.div_const _)
    have hlim : ∀ ξ : ℝ × (ℝ × Ω), Tendsto (fun m ↦ approx m ξ) atTop (𝓝 (zsx ξ i)) := by
      intro ξ
      let x := xs ξ.1; let t := ts ξ.2.1; let θ := ξ.2.2
      have hdiff : HasFDerivWithinAt (fun p ↦ zθ θ p i)
          (fderivWithin ℝ (fun p ↦ zθ θ p i) D (x, t)) D (x, t) :=
        ((hz_cd θ i).differentiableOn (by norm_num) (x, t)
          ⟨hxs_mem ξ.1, hts_mem ξ.2.1⟩).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) (Icc xMin xMax) x :=
        (hasDerivAt_id x).hasDerivWithinAt.prodMk (hasDerivAt_const x t).hasDerivWithinAt
      have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Icc xMin xMax) D :=
        fun y hy ↦ ⟨hy, hts_mem ξ.2.1⟩
      have hdw : HasDerivWithinAt (fun y ↦ zθ θ (y, t) i) (zsx ξ i) (Icc xMin xMax) x := by
        change HasDerivWithinAt ((fun p ↦ zθ θ p i) ∘ fun y ↦ (y, t))
          (fderivWithin ℝ (fun p ↦ zθ θ p i) D (x, t) (1, 0)) (Icc xMin xMax) x
        exact hdiff.comp_hasDerivWithinAt x hline hmaps
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdw
      let y (m : ℕ) : ℝ := if x ≤ half then x + hstep m else x - hstep m
      have hh_pos : ∀ m : ℕ, 0 < hstep m := fun m ↦ by dsimp only [hstep]; positivity
      have hh_le_half : ∀ m : ℕ, hstep m ≤ (xMax - xMin) / 2 := fun m ↦ by
        dsimp only [hstep]
        have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx.le) (by norm_num) (by linarith)
      have hy_mem : ∀ m : ℕ, y m ∈ Icc xMin xMax \ {x} := fun m ↦ by
        have hpos := hh_pos m; have hle := hh_le_half m; have hxm := hxs_mem ξ.1
        dsimp only [y, half] at *
        split_ifs with hxh
        · exact ⟨⟨by linarith [hxm.1], by linarith⟩,
            fun heq ↦ by rw [Set.mem_singleton_iff] at heq; linarith⟩
        · exact ⟨⟨by linarith, by linarith [hxm.2]⟩,
            fun heq ↦ by rw [Set.mem_singleton_iff] at heq; linarith⟩
      have hh_tend : Tendsto hstep atTop (𝓝 0) := by
        have hnat : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
            simp [one_div]
        have hring : hstep = fun m : ℕ ↦ ((xMax - xMin) / 2) * ((m : ℝ) + 1)⁻¹ := by
          ext m; dsimp only [hstep]
          have hm : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm]
        rw [hring]
        simpa using (tendsto_const_nhds (x := (xMax - xMin) / 2)).mul hnat
      have hy_tend : Tendsto y atTop (𝓝 x) := by
        dsimp only [y]; split_ifs
        · simpa using tendsto_const_nhds.add hh_tend
        · simpa using tendsto_const_nhds.sub hh_tend
      refine (hslope.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hy_tend, Eventually.of_forall hy_mem⟩)).congr fun m ↦ ?_
      dsimp only [Function.comp_def, approx, y, zθ]
      have hne : hstep m ≠ 0 := (hh_pos m).ne'
      split_ifs
      · rw [slope_def_field, add_sub_cancel_left]
      · rw [slope_def_field, show x - hstep m - x = -hstep m by ring, div_neg]
        field_simp [hne]; ring
    exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr hlim)
  have hzs_cont : ∀ p i, ContinuousOn (fun x ↦ zs (x, p) i) (Icc xMin xMax) := fun p i ↦
    ((hz_cd p.2 i).continuousOn.comp_continuous (hxs_cont.prodMk continuous_const)
      fun x ↦ ⟨hxs_mem x, hts_mem p.1⟩).continuousOn
  have hzs_deriv : ∀ p i, ∀ x ∈ Ioo xMin xMax,
      HasDerivAt (fun y ↦ zs (y, p) i) (zsx (x, p) i) x := by
    intro p i x hx_in
    have hev : (fun y ↦ zs (y, p) i) =ᶠ[𝓝 x] fun y ↦ zθ p.2 (y, ts p.1) i := by
      filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
      dsimp only [zs, zθ]; rw [hxs_id y (Ioo_subset_Icc_self hy)]
    have hzx_eq : zsx (x, p) i = d1 (x, (ts p.1, p.2)) i := by
      dsimp only [zsx]; rw [hxs_id x (Ioo_subset_Icc_self hx_in)]
    rw [hzx_eq]
    exact (hasDerivAt_space_of_contDiffOn (hz_cd p.2) hx_in
      (hts_mem p.1) i).congr_of_eventuallyEq hev
  have hzsx_cont : ∀ p i, ContinuousOn (fun x ↦ zsx (x, p) i) (Icc xMin xMax) := fun p i ↦
    ((contDiffOn_one_spatialDerivOn hx hT (hz_cd p.2) i).continuousOn.comp_continuous
      (hxs_cont.prodMk continuous_const) fun x ↦ ⟨hxs_mem x, hts_mem p.1⟩).continuousOn
  have hzs_min : ∀ p i, zs (xMin, p) i = 0 := fun p i ↦ by
    dsimp only [zs]; rw [hxs_id xMin (left_mem_Icc.mpr hx.le)]
    exact sub_eq_zero.mpr (hbc_min p.2 (ts p.1) (hts_mem p.1) i)
  have hzs_max : ∀ p i, zs (xMax, p) i = 0 := fun p i ↦ by
    dsimp only [zs]; rw [hxs_id xMax (right_mem_Icc.mpr hx.le)]
    exact sub_eq_zero.mpr (hbc_max p.2 (ts p.1) (hts_mem p.1) i)
  let F : ℝ × (ℝ × Ω) → ℝ := fun ξ ↦ ∑ i : Fin n, (zsx ξ i / timeWeight (tθ ξ.2)) ^ 2
  have hF_nn : ∀ ξ, 0 ≤ F ξ := fun ξ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_meas : Measurable F := Finset.measurable_sum Finset.univ fun i _ ↦
    (((measurable_pi_apply i).comp hzsx_meas).div
      (measurable_const.sub (Real.measurable_exp.comp
        (htθ_meas.comp measurable_snd).neg))).pow_const 2
  let ε : Ω → ℝ := fun θ ↦ burgersResidualEnergy (ν θ) xMin xMax 0 T (fun p ↦ ψ (p.1, (p.2, θ)))
  let εhat : Ω → ℝ :=
    fun θ ↦ burgersResidualEnergy (ν θ) xMin xMax 0 T (fun p ↦ ψ_hat (p.1, (p.2, θ)))
  let S_param : ℝ := Real.sqrt (∫ θ, ε θ ∂μ_Ω) + Real.sqrt (∫ θ, εhat θ ∂μ_Ω)
  let C_min : ℝ := parabolicH1Const ν_min T M_ψ M_ψhat_x / timeWeight τ
  have hC_min_nn : 0 ≤ C_min := div_nonneg (parabolicH1Const_pos hν_min).le (timeWeight_pos hτ).le
  have hε_nn : ∀ θ, 0 ≤ ε θ := fun θ ↦ by dsimp only [ε, burgersResidualEnergy_def]; positivity
  have hεhat_nn : ∀ θ, 0 ≤ εhat θ := fun θ ↦ by
    dsimp only [εhat, burgersResidualEnergy_def]; positivity
  have hsqrt_sum_int : Integrable (fun θ ↦ (Real.sqrt (ε θ) + Real.sqrt (εhat θ)) ^ 2) μ_Ω ∧
      ∫ θ, (Real.sqrt (ε θ) + Real.sqrt (εhat θ)) ^ 2 ∂μ_Ω ≤ S_param ^ 2 := by
    let f1 : Ω → Fin 1 → ℝ := fun θ _ ↦ Real.sqrt (ε θ)
    let g1 : Ω → Fin 1 → ℝ := fun θ _ ↦ -Real.sqrt (εhat θ)
    have hf1_meas : AEStronglyMeasurable f1 μ_Ω :=
      ((continuous_pi fun _ : Fin 1 ↦ continuous_id).comp
        Real.continuous_sqrt).comp_aestronglyMeasurable hε_int.aestronglyMeasurable
    have hg1_meas : AEStronglyMeasurable g1 μ_Ω :=
      ((continuous_pi fun _ : Fin 1 ↦ continuous_id).comp
        Real.continuous_sqrt.neg).comp_aestronglyMeasurable hεhat_int.aestronglyMeasurable
    have hf1_int : Integrable (fun θ ↦ ∑ i : Fin 1, (f1 θ i) ^ 2) μ_Ω := by
      simpa only [Fin.sum_univ_one, f1, Real.sq_sqrt (hε_nn _)] using hε_int
    have hg1_int : Integrable (fun θ ↦ ∑ i : Fin 1, (g1 θ i) ^ 2) μ_Ω := by
      simpa only [Fin.sum_univ_one, g1, neg_sq, Real.sq_sqrt (hεhat_nn _)] using hεhat_int
    have htri := continuumL2Norm_sub_le μ_Ω f1 g1 hf1_meas hg1_meas hf1_int hg1_int
    have hdiff_eq : (fun θ ↦ ∑ i : Fin 1, (f1 θ i - g1 θ i) ^ 2) =
        fun θ ↦ (Real.sqrt (ε θ) + Real.sqrt (εhat θ)) ^ 2 := by
      ext θ; simp [f1, g1, sub_neg_eq_add]
    have htri_int : Integrable (fun θ ↦ (Real.sqrt (ε θ) + Real.sqrt (εhat θ)) ^ 2) μ_Ω := by
      refine ((hε_int.add hεhat_int).const_mul 2).mono ?_ (Eventually.of_forall fun θ ↦ ?_)
      · rw [← hdiff_eq]
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((continuous_apply i).comp_aestronglyMeasurable (hf1_meas.sub hg1_meas)).pow 2
      · dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (by norm_num) (add_nonneg (hε_nn θ) (hεhat_nn θ)))]
        dsimp only [ε, εhat]
        nlinarith [sq_nonneg (Real.sqrt (ε θ) - Real.sqrt (εhat θ)),
          Real.sq_sqrt (hε_nn θ), Real.sq_sqrt (hεhat_nn θ)]
    have hf1_norm : continuumL2Norm μ_Ω f1 = Real.sqrt (∫ θ, ε θ ∂μ_Ω) := by
      simp only [continuumL2Norm_def, Fin.sum_univ_one, f1, Real.sq_sqrt (hε_nn _)]
    have hg1_norm : continuumL2Norm μ_Ω g1 = Real.sqrt (∫ θ, εhat θ ∂μ_Ω) := by
      simp only [continuumL2Norm_def, Fin.sum_univ_one, g1, neg_sq, Real.sq_sqrt (hεhat_nn _)]
    rw [hf1_norm, hg1_norm] at htri
    have htri_sq : (continuumL2Norm μ_Ω (fun θ i ↦ f1 θ i - g1 θ i)) ^ 2 ≤ S_param ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (continuumL2Norm_nonneg _ _), abs_of_nonneg (by positivity)]; exact htri)
    rw [continuumL2Norm_sq, hdiff_eq] at htri_sq
    exact ⟨htri_int, htri_sq⟩
  have hfiber_θ : ∀ θ : Ω, ∫⁻ p, ENNReal.ofReal (F (p.1, (p.2, θ))) ∂(μx.prod μτ) ≤
      ENNReal.ofReal (C_min ^ 2 * (Real.sqrt (ε θ) + Real.sqrt (εhat θ)) ^ 2) := by
    intro θ
    have hνθ : 0 < ν θ := hν_min.trans_le (hν_ge θ)
    obtain ⟨hslice_int, hslice_le⟩ := dx_div_timeWeight_l2_sq_le_window hνθ hx hτ hτT
      hM_ψ_nn hM_ψhat_nn (fun p ↦ ψ (p.1, (p.2, θ))) (fun p ↦ ψ_hat (p.1, (p.2, θ)))
      (hψ θ) (hψ_hat θ) (hbc_min θ) (hbc_max θ) (hic θ) (hM_ψ θ) (hM_ψhat_x θ)
    have hae_slice : (fun p : ℝ × ℝ ↦ F (p.1, (p.2, θ))) =ᵐ[μx.prod μτ]
        fun p ↦ ∑ i : Fin n, (spatialDeriv (zθ θ) p i / timeWeight p.2) ^ 2 := by
      rw [← cylinderMeasure_def, cylinderMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      have hts_eq : ts p.2 = p.2 := by simp [ts, max_eq_left hp.2.1.le, min_eq_left hp.2.2.le]
      have hxs_eq : xs p.1 = p.1 := hxs_id p.1 (Ioo_subset_Icc_self hp.1)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [tθ, zsx, d1]
      rw [hts_eq, hxs_eq, ← spatialDeriv_eq_spatialDerivOn (hz_cd θ) hp.1
        ⟨hτ.le.trans hp.2.1.le, hp.2.2.le⟩ i]
    have hlin_eq : ∫⁻ p, ENNReal.ofReal (F (p.1, (p.2, θ))) ∂(μx.prod μτ) =
        ENNReal.ofReal (∫ p, F (p.1, (p.2, θ)) ∂(μx.prod μτ)) :=
      (ofReal_integral_eq_lintegral_ofReal (hslice_int.congr hae_slice.symm)
        (Eventually.of_forall fun p ↦ hF_nn (p.1, (p.2, θ)))).symm
    rw [hlin_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_congr_ae hae_slice]
    have hK_sq : (parabolicH1Const (ν θ) T M_ψ M_ψhat_x / timeWeight τ) ^ 2 ≤ C_min ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (div_nonneg (parabolicH1Const_pos hνθ).le (timeWeight_pos hτ).le),
        abs_of_nonneg hC_min_nn]
      exact div_le_div_of_nonneg_right (parabolicH1Const_antitone_nu hν_min (hν_ge θ) hT.le)
        (timeWeight_pos hτ).le
    exact hslice_le.trans (mul_le_mul_of_nonneg_right hK_sq (sq_nonneg _))
  have hlin_total :
      ∫⁻ ξ, ENNReal.ofReal (F ξ) ∂volDτΩ ≤ ENNReal.ofReal ((C_min * S_param) ^ 2) := by
    have h1 : ∫⁻ ξ, ENNReal.ofReal (F ξ) ∂(μx.prod (μτ.prod μ_Ω)) =
        ∫⁻ q, (∫⁻ x, ENNReal.ofReal (F (x, q)) ∂μx) ∂(μτ.prod μ_Ω) :=
      lintegral_prod_symm _ hF_meas.ennreal_ofReal.aemeasurable
    have h2 : ∫⁻ q, (∫⁻ x, ENNReal.ofReal (F (x, q)) ∂μx) ∂(μτ.prod μ_Ω) =
        ∫⁻ θ, (∫⁻ t, (∫⁻ x, ENNReal.ofReal (F (x, (t, θ))) ∂μx) ∂μτ) ∂μ_Ω :=
      lintegral_prod_symm _ ((hF_meas.ennreal_ofReal.comp
        (measurable_id.prodMap measurable_id)).lintegral_prod_left'.aemeasurable)
    have h3 : ∀ θ, ∫⁻ t, (∫⁻ x, ENNReal.ofReal (F (x, (t, θ))) ∂μx) ∂μτ =
        ∫⁻ p, ENNReal.ofReal (F (p.1, (p.2, θ))) ∂(μx.prod μτ) := fun θ ↦
      (lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F (p.1, (p.2, θ))))
        ((hF_meas.ennreal_ofReal.comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable)).symm
    dsimp only [volDτΩ, μx, μτ]; rw [h1, h2]; simp_rw [h3]
    calc ∫⁻ θ, ∫⁻ p, ENNReal.ofReal (F (p.1, (p.2, θ))) ∂(μx.prod μτ) ∂μ_Ω
        ≤ ∫⁻ θ, ENNReal.ofReal (C_min ^ 2 * (Real.sqrt (ε θ) + Real.sqrt (εhat θ)) ^ 2) ∂μ_Ω :=
          lintegral_mono hfiber_θ
      _ = ENNReal.ofReal (∫ θ, C_min ^ 2 * (Real.sqrt (ε θ) + Real.sqrt (εhat θ)) ^ 2 ∂μ_Ω) :=
          (ofReal_integral_eq_lintegral_ofReal (hsqrt_sum_int.1.const_mul _)
            (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal ((C_min * S_param) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul, show (C_min * S_param) ^ 2 = C_min ^ 2 * S_param ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hsqrt_sum_int.2 (sq_nonneg _)
  have hF_int : Integrable F volDτΩ := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def,
      show (∫⁻ ξ, ‖F ξ‖ₑ ∂volDτΩ) = ∫⁻ ξ, ENNReal.ofReal (F ξ) ∂volDτΩ from
        lintegral_congr fun ξ ↦ Real.eNorm_of_nonneg (hF_nn ξ)]
    exact lt_of_le_of_lt hlin_total ENNReal.ofReal_lt_top
  obtain ⟨hQz_meas_s, hQz_int_s, _⟩ := integrable_sq_quotientFactor μ_param hx tθ htθ_meas
    htθ_pos zs zsx hzs_meas hzs_cont hzs_deriv hzsx_cont hzs_min hzs_max hF_int
  have hhardy := quotientFactor_l2_le_hardy μ_param hx tθ htθ_meas htθ_pos zs zsx hzs_meas
    hzs_cont hzs_deriv hzsx_cont hzs_min hzs_max hF_int
  have hae_x : ∀ᵐ ξ ∂volDτΩ, ξ.1 ∈ Ioo xMin xMax :=
    (Measure.quasiMeasurePreserving_fst (μ := μx) (ν := μ_param)).ae
      (ae_restrict_mem measurableSet_Ioo)
  have hae_t : ∀ᵐ ξ ∂volDτΩ, ξ.2.1 ∈ Ioo τ T :=
    (Measure.quasiMeasurePreserving_snd (μ := μx) (ν := μ_param)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := μτ) (ν := μ_Ω)).ae
        (ae_restrict_mem measurableSet_Ioo))
  have hae_vec : quotientFactor xMin xMax tθ zs =ᵐ[volDτΩ] quotientFactor xMin xMax Prod.fst z := by
    filter_upwards [hae_x, hae_t] with ξ hx_in ht_in
    ext i
    have hxs_eq : xs ξ.1 = ξ.1 := hxs_id ξ.1 (Ioo_subset_Icc_self hx_in)
    have hts_eq : ts ξ.2.1 = ξ.2.1 := by simp [ts, max_eq_left ht_in.1.le, min_eq_left ht_in.2.le]
    simp [quotientFactor_apply, zs, tθ, hxs_eq, hts_eq]
  have hae_sq :
      (fun ξ : ℝ × (ℝ × Ω) ↦ ∑ i : Fin n, (quotientFactor xMin xMax tθ zs ξ i) ^ 2) =ᵐ[volDτΩ]
        fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax Prod.fst z ξ i) ^ 2 := by
    filter_upwards [hae_vec] with ξ hξ; rw [hξ]
  have hF_int_le : ∫ ξ, F ξ ∂volDτΩ ≤ (C_min * S_param) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn)
      hF_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hlin_total
  have hzx_norm_le : continuumL2Norm volDτΩ (fun ξ i ↦ zsx ξ i / timeWeight (tθ ξ.2)) ≤
      C_min * S_param := by
    rw [continuumL2Norm_def]
    calc Real.sqrt (∫ ξ, F ξ ∂volDτΩ)
        ≤ Real.sqrt ((C_min * S_param) ^ 2) := Real.sqrt_le_sqrt hF_int_le
      _ = C_min * S_param := Real.sqrt_sq (mul_nonneg hC_min_nn (by positivity))
  refine ⟨hQz_meas_s.congr hae_vec, hQz_int_s.congr hae_sq, ?_⟩
  rw [continuumL2Norm_def, integral_congr_ae hae_sq.symm, ← continuumL2Norm_def]
  have h4L : 0 ≤ 4 * (xMax - xMin) := by linarith
  calc continuumL2Norm volDτΩ (quotientFactor xMin xMax tθ zs)
      ≤ 4 * (xMax - xMin) *
          continuumL2Norm volDτΩ (fun ξ i ↦ zsx ξ i / timeWeight (tθ ξ.2)) := hhardy
    _ ≤ 4 * (xMax - xMin) * (C_min * S_param) := mul_le_mul_of_nonneg_left hzx_norm_le h4L
    _ = (4 * (xMax - xMin) * parabolicH1Const ν_min T M_ψ M_ψhat_x / timeWeight τ) *
          (Real.sqrt (∫ θ, burgersResidualEnergy (ν θ) xMin xMax 0 T
              (fun p ↦ ψ (p.1, (p.2, θ))) ∂μ_Ω) +
            Real.sqrt (∫ θ, burgersResidualEnergy (ν θ) xMin xMax 0 T
              (fun p ↦ ψ_hat (p.1, (p.2, θ))) ∂μ_Ω)) := by
        dsimp only [C_min, S_param, ε, εhat]; ring

end Papers.arxiv_2607_06348

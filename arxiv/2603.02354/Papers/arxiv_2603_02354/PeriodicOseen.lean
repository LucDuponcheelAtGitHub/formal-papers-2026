module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru F. Radu, "Uniqueness in Lorentz
   Spaces of the 2d Navier-Stokes equation", arXiv:2603.02354v1, https://arxiv.org/abs/2603.02354.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector
public import Papers.arxiv_2603_02354.PeriodicKernel
public import Papers.arxiv_2603_02354.PeriodicSemigroup

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Periodic Oseen Convolution Operators, Heat-Oseen Intertwining, and Leray Symbol on `𝕋²`

This module constructs the periodic Oseen tensor convolution operators
`oseenConvT2 : Lp Mat2 2 μT2 →L[ℝ] Lp Vec2 2 μT2` and
`oseenConvL1T2 : Lp Mat2 1 μT2 →L[ℝ] Lp Vec2 2 μT2` (`Eq. (8)` / `eq:kernel-form`), proves Young's
`L¹(𝕋²) * L²(𝕋²) → L²(𝕋²)` Oseen estimate (`exists_norm_oseenConvT2_apply_le`), establishes the
heat-Oseen semigroup intertwining identities `(heatSemigroupT2 r).comp (oseenConvT2 t) =
oseenConvT2 (r + t)` (`heatSemigroupT2_comp_oseenConvT2`) and
`(heatSemigroupT2 r).comp (oseenConvL1T2 t) = oseenConvL1T2 (r + t)`
(`heatSemigroupT2_comp_oseenConvL1T2`), proves zero spatial mean of the Oseen kernel and vanishing
on constant tensors (`integral_oseenKernel2D_eq_zero`, `integral_periodicOseenKernel_eq_zero`,
`oseenConvL1T2_const_eq_zero`, `oseenConvT2_const_eq_zero`), and defines the periodic Leray
Fourier multiplier symbol `lerayProjFourierCoeff` and distributional divergence-free predicate
`IsDistributionalDivFreeT2`.

## Main declarations

* `Papers.arxiv_2603_02354.oseenConvT2`,
  `Papers.arxiv_2603_02354.oseenConvT2_of_pos`,
  `Papers.arxiv_2603_02354.exists_norm_oseenConvT2_apply_le`:
  the `L² → L²` periodic Oseen convolution operator (`Eq. (8)` / `eq:kernel-form`) and its
  `C t⁻¹/²` `L²(𝕋²) → L²(𝕋²)` operator bound
  (`Eq. (14)` / `eq:Young-L1-L2` + `Eq. (11)` / `eq:Kper-L1`).
* `Papers.arxiv_2603_02354.memLp_top_periodicOseenKernel`,
  `Papers.arxiv_2603_02354.oseenConvL1T2`,
  `Papers.arxiv_2603_02354.oseenConvL1T2_of_pos`,
  `Papers.arxiv_2603_02354.coeFn_oseenConvL1T2`,
  `Papers.arxiv_2603_02354.oseenConvL1T2_toL1_eq_oseenConvT2`:
  `L∞(𝕋²)` membership of the periodic Oseen kernel, the `L¹(𝕋²; ℝ^{2×2}) →L[ℝ] L²(𝕋²; ℝ²)`
  Oseen operator, its pointwise Bochner integral formula, and compatibility with `oseenConvT2`.
* `Papers.arxiv_2603_02354.periodicHeatKernel_convolution_periodicOseenKernel`,
  `Papers.arxiv_2603_02354.heatSemigroupT2_comp_oseenConvT2`,
  `Papers.arxiv_2603_02354.heatSemigroupT2_comp_oseenConvL1T2`:
  kernel convolution and semigroup intertwining identities used in the restart mild formulation
  (`Eq. (10)` / `eq:mild-restart-kernel`).
* `Papers.arxiv_2603_02354.integral_oseenKernel2D_eq_zero`,
  `Papers.arxiv_2603_02354.integral_periodicOseenKernel_eq_zero`,
  `Papers.arxiv_2603_02354.oseenConvL1T2_const_eq_zero`,
  `Papers.arxiv_2603_02354.oseenConvT2_const_eq_zero`:
  zero spatial mean of the whole-space and periodic Oseen kernels and vanishing of `oseenConvL1T2`
  and `oseenConvT2` on constant matrix fields.
* `Papers.arxiv_2603_02354.lerayProjFourierCoeff`,
  `Papers.arxiv_2603_02354.lerayProjFourierCoeff_zero`,
  `Papers.arxiv_2603_02354.lerayProjFourierCoeff_symm`,
  `Papers.arxiv_2603_02354.sum_mul_lerayProjFourierCoeff`,
  `Papers.arxiv_2603_02354.IsDistributionalDivFreeT2`,
  `Papers.arxiv_2603_02354.zero_isDistributionalDivFreeT2`:
  the Fourier-multiplicative Leray projector symbol on `𝕋²` and distributional divergence-free
  condition.

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Section 2.1–2.3):
  * Leray multiplier symbol: `lerayProjFourierCoeff`, `IsDistributionalDivFreeT2`.
  * `Eq. (8)` (`eq:kernel-form`), `Eq. (14)` (`eq:Young-L1-L2`):
    `oseenConvT2`, `oseenConvL1T2`, `exists_norm_oseenConvT2_apply_le`.
  * Heat-Oseen semigroup intertwining and zero spatial mean for
    `Eq. (10)` (`eq:mild-restart-kernel`):
    `heatSemigroupT2_comp_oseenConvT2`, `heatSemigroupT2_comp_oseenConvL1T2`,
    `integral_periodicOseenKernel_eq_zero`, `oseenConvL1T2_const_eq_zero`.

-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal Real

/-! ### Section 1: Periodic Oseen operator (`Eq. (8)` / `eq:kernel-form`) and `L²` bound -/

/-- Coordinate projection `Mat2 →L[ℝ] ℝ` extracting entry `(k, l)`. -/
@[nolint defsWithUnderscore]
def matCoordCLM (p : Fin 2 × Fin 2) : Mat2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2 × Fin 2) (φ := fun _ ↦ ℝ) p).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 × Fin 2 → ℝ)).toContinuousLinearMap

private lemma norm_matCoordCLM_le (p : Fin 2 × Fin 2) : ‖matCoordCLM p‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun M ↦ ?_
  rw [one_mul]
  exact PiLp.norm_apply_le (p := 2) M p

/-- Coordinate embedding `ℝ →L[ℝ] Vec2` placing a scalar in slot `j`. -/
@[nolint defsWithUnderscore]
def vecSingleCLM (j : Fin 2) : ℝ →L[ℝ] Vec2 :=
  toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))

private lemma norm_vecSingleCLM_le (j : Fin 2) : ‖vecSingleCLM j‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun r ↦ ?_
  simp [vecSingleCLM, norm_smul]

/-- The periodic Oseen tensor convolution operator `F ↦ K_{per}(t) * F` mapping
`L²(𝕋²; ℝ^{2×2}) →L[ℝ] L²(𝕋²; ℝ²)` (`Eq. (8)` / `eq:kernel-form`). -/
@[nolint defsWithUnderscore]
def oseenConvT2 (t : ℝ) : Lp Mat2 2 μT2 →L[ℝ] Lp Vec2 2 μT2 :=
  if 0 < t then
    ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2).comp
        ((convT2 (periodicOseenKernel j k l t)).comp
          ((matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2))
  else 0

/-- Expansion of `oseenConvT2 t` for `t > 0`. -/
theorem oseenConvT2_of_pos {t : ℝ} (ht : 0 < t) :
    oseenConvT2 t =
      ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2).comp
          ((convT2 (periodicOseenKernel j k l t)).comp
            ((matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2)) := by
  simp [oseenConvT2, ht]

/-- **Young's `L¹ * L² → L²` Oseen convolution estimate** (`Eq. (14)` / `eq:Young-L1-L2` +
`Eq. (11)` / `eq:Kper-L1`): there exists `C > 0` such that
`‖oseenConvT2 t F‖ ≤ C * t ^ (-1 / 2 : ℝ) * ‖F‖` for all `t > 0` and `F ∈ L²(𝕋²; ℝ^{2×2})`. -/
theorem exists_norm_oseenConvT2_apply_le :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ F : Lp Mat2 2 μT2,
      ‖oseenConvT2 t F‖ ≤ C * t ^ (-1 / 2 : ℝ) * ‖F‖ := by
  obtain ⟨C₀, hC₀, hK⟩ := exists_periodicOseenKernel_bounds
  refine ⟨8 * C₀, by positivity, fun {t} ht F ↦ ?_⟩
  refine (le_opNorm (oseenConvT2 t) F).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg F)
  rw [oseenConvT2_of_pos ht]
  let T (j k l : Fin 2) : Lp Mat2 2 μT2 →L[ℝ] Lp Vec2 2 μT2 :=
    ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2).comp
      ((convT2 (periodicOseenKernel j k l t)).comp
        ((matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2))
  have hterm (j k l : Fin 2) : ‖T j k l‖ ≤ C₀ * t ^ (-1 / 2 : ℝ) := by
    have h1 := opNorm_comp_le ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2)
      ((convT2 (periodicOseenKernel j k l t)).comp
        ((matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2))
    have h2 := opNorm_comp_le
      (convT2 (F := ℝ) (periodicOseenKernel j k l t))
      ((matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2)
    have hvec : ‖(vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2‖ ≤ 1 :=
      (ContinuousLinearMap.norm_compLpL_le (vecSingleCLM j)).trans (norm_vecSingleCLM_le j)
    have hmat : ‖(matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2‖ ≤ 1 :=
      (ContinuousLinearMap.norm_compLpL_le (matCoordCLM (k, l))).trans (norm_matCoordCLM_le (k, l))
    have hconv : ‖convT2 (F := ℝ) (periodicOseenKernel j k l t)‖ ≤ C₀ * t ^ (-1 / 2 : ℝ) := by
      refine (norm_convT2_le _).trans ?_
      simpa only [Real.norm_eq_abs] using (hK j k l ht).1
    calc ‖T j k l‖ ≤ 1 * (C₀ * t ^ (-1 / 2 : ℝ) * 1) :=
          h1.trans (mul_le_mul hvec (h2.trans (mul_le_mul hconv hmat (norm_nonneg _)
            (by positivity))) (norm_nonneg _) zero_le_one)
      _ = C₀ * t ^ (-1 / 2 : ℝ) := by ring
  calc ‖∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, T j k l‖
      ≤ ∑ j : Fin 2, ‖∑ k : Fin 2, ∑ l : Fin 2, T j k l‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 2, ∑ k : Fin 2, ‖∑ l : Fin 2, T j k l‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ ≤ ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, ‖T j k l‖ :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, ∑ _k : Fin 2, ∑ _l : Fin 2, C₀ * t ^ (-1 / 2 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun l _ ↦ hterm j k l
    _ = 8 * C₀ * t ^ (-1 / 2 : ℝ) := by
        simp; ring

/-! ### Section 2: Heat-Oseen semigroup intertwining on `𝕋²` -/

private lemma heatKernel_convolution_iteratedFDeriv {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (m : ℕ) (v : Fin m → Vec2) (x : Vec2) :
    (TauCeti.heatKernel r ⋆[lsmul ℝ ℝ, volume]
      fun z : Vec2 ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel s) z v) x =
      iteratedFDeriv ℝ m (TauCeti.heatKernel (r + s)) x v := by
  have hdom : ∀ k : ℕ, k ≤ m → ∃ φ : Vec2 → ℝ, Integrable φ volume ∧
      ∀ (z h : Vec2), ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ k (TauCeti.heatKernel s) (z + h)‖ ≤ φ z := by
    intro k _
    obtain ⟨Ck, hCk⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) k
    set M := max Ck 1
    set A := M * s ^ (-(((2 : ℕ) : ℝ) + (k : ℝ)) / 2) *
      Real.exp (1 / (8 * s)) * (16 * π * s)
    refine ⟨fun z : Vec2 ↦ A * TauCeti.heatKernel (4 * s) z,
      (TauCeti.integrable_heatKernel (by positivity : 0 < 4 * s)).const_mul A,
      fun z h hh ↦ ?_⟩
    have htri : ‖z‖ ≤ ‖z + h‖ + 1 := by
      calc ‖z‖ = ‖(z + h) - h‖ := by simp
        _ ≤ ‖z + h‖ + ‖h‖ := norm_sub_le _ _
        _ ≤ ‖z + h‖ + 1 := by linarith
    have hsq : ‖z‖ ^ 2 ≤ 2 * ‖z + h‖ ^ 2 + 2 := by
      nlinarith [norm_nonneg z, norm_nonneg (z + h), sq_nonneg (‖z + h‖ - 1)]
    have hexp_le : Real.exp (-‖z + h‖ ^ 2 / (8 * s)) ≤
        Real.exp (1 / (8 * s)) * Real.exp (-‖z‖ ^ 2 / (16 * s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 / (8 * s) + -‖z‖ ^ 2 / (16 * s) = (2 - ‖z‖ ^ 2) / (16 * s) := by ring
      have h2 : -‖z + h‖ ^ 2 / (8 * s) = (-2 * ‖z + h‖ ^ 2) / (16 * s) := by ring
      rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hhk4 : Real.exp (-‖z‖ ^ 2 / (16 * s)) =
        (16 * π * s) * TauCeti.heatKernel (4 * s) z := by
      rw [TauCeti.heatKernel_apply]
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      have h16ne : (16 * π * s) ≠ 0 := by positivity
      have h4ne : (4 * π * (4 * s)) ≠ 0 := by positivity
      rw [show -‖z‖ ^ 2 / (4 * (4 * s)) = -‖z‖ ^ 2 / (16 * s) by ring]
      field_simp [h16ne, h4ne]
      ring
    have hb := hCk s hs (z + h)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hb
    calc ‖iteratedFDeriv ℝ k (TauCeti.heatKernel s) (z + h)‖
        ≤ Ck * s ^ (-(((2 : ℕ) : ℝ) + (k : ℝ)) / 2) * Real.exp (-‖z + h‖ ^ 2 / (8 * s)) := hb
      _ ≤ M * s ^ (-(((2 : ℕ) : ℝ) + (k : ℝ)) / 2) *
            (Real.exp (1 / (8 * s)) * Real.exp (-‖z‖ ^ 2 / (16 * s))) := by
          gcongr
          exact le_max_left Ck 1
      _ = A * TauCeti.heatKernel (4 * s) z := by rw [hhk4]; simp only [A]; ring
  have hiter := MeasureTheory.iteratedFDeriv_convolution_left_of_dominated
    (L := lsmul ℝ ℝ) (μ := volume) (N := m) (TauCeti.contDiff_heatKernel (k := m) s)
    (fun k hk ↦ hdom k (Nat.cast_le.mp hk))
    (TauCeti.contDiff_heatKernel (k := 0) r).continuous.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (TauCeti.heatKernel_pos hr z)]
      exact TauCeti.heatKernel_le hr z) le_rfl
  have hconv_comm :
      TauCeti.heatKernel (E := Vec2) s ⋆[lsmul ℝ ℝ, volume] TauCeti.heatKernel (E := Vec2) r =
      TauCeti.heatKernel (E := Vec2) (r + s) := by
    rw [TauCeti.heatKernel_convolution_heatKernel (E := Vec2) hs hr, add_comm]
  have heval := congrArg (fun F ↦ F x v) hiter
  rw [hconv_comm] at heval
  let compL :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ Vec2) ℝ ℝ).comp
      (lsmul ℝ ℝ).flip).flip
  have hconv_symm :
      (TauCeti.heatKernel r ⋆[lsmul ℝ ℝ, volume]
        fun z : Vec2 ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel s) z v) x =
      ((fun z : Vec2 ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel s) z)
        ⋆[compL, volume] TauCeti.heatKernel r) x v := by
    rw [convolution_def, convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
    have hcomp :
        ((∫ y : Vec2,
          compL (iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y))
            (TauCeti.heatKernel r y)) v) =
        ∫ y : Vec2,
          compL (iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y))
            (TauCeti.heatKernel r y) v := by
      have hint_lhs : Integrable (fun y : Vec2 ↦
          compL (iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y))
            (TauCeti.heatKernel r y)) volume := by
        obtain ⟨Cm, hCm⟩ :=
          TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) m
        set Bm := max Cm 1 * s ^ (-(((2 : ℕ) : ℝ) + (m : ℝ)) / 2)
        have hmeas : AEStronglyMeasurable (fun y : Vec2 ↦
            compL (iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y))
              (TauCeti.heatKernel r y)) volume := by
          have hc1 : Continuous (fun y : Vec2 ↦
              iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y)) :=
            ((TauCeti.contDiff_heatKernel (E := Vec2) (k := m) s).continuous_iteratedFDeriv
              le_rfl).comp (continuous_const.sub continuous_id)
          have hc2 : Continuous (fun y : Vec2 ↦ TauCeti.heatKernel r y) :=
            (TauCeti.contDiff_heatKernel (k := 0) r).continuous
          exact (compL.continuous.comp hc1).clm_apply hc2 |>.aestronglyMeasurable
        refine ((TauCeti.integrable_heatKernel hr).const_mul Bm).mono' hmeas
          (ae_of_all _ fun y ↦ ?_)
        have hb := hCm s hs (x - y)
        simp only [finrank_euclideanSpace, Fintype.card_fin] at hb
        have h1 : ‖iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y)‖ ≤ Bm := by
          refine hb.trans ?_
          have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (8 * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
          calc Cm * s ^ (-(((2 : ℕ) : ℝ) + (m : ℝ)) / 2) * Real.exp (-‖x - y‖ ^ 2 / (8 * s))
              ≤ max Cm 1 * s ^ (-(((2 : ℕ) : ℝ) + (m : ℝ)) / 2) * 1 := by
                gcongr; exact le_max_left Cm 1
            _ = Bm := by simp only [Bm, mul_one]
        have hop : ‖compL‖ ≤ 1 := by
          refine opNorm_le_bound _ zero_le_one fun L ↦ ?_
          rw [one_mul]
          refine opNorm_le_bound _ (norm_nonneg L) fun c ↦ ?_
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
          change |L w * c| ≤ ‖L‖ * ‖c‖ * ∏ i, ‖w i‖
          rw [abs_mul]
          calc |L w| * |c| ≤ (‖L‖ * ∏ i, ‖w i‖) * ‖c‖ :=
                mul_le_mul_of_nonneg_right (L.le_opNorm w) (abs_nonneg c)
            _ = ‖L‖ * ‖c‖ * ∏ i, ‖w i‖ := by ring
        calc ‖compL (iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y))
              (TauCeti.heatKernel r y)‖
            ≤ ‖compL (iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y))‖ *
              ‖TauCeti.heatKernel r y‖ := le_opNorm _ _
          _ ≤ (1 * ‖iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y)‖) *
              ‖TauCeti.heatKernel r y‖ :=
              mul_le_mul_of_nonneg_right ((le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (norm_nonneg _)
          _ ≤ Bm * TauCeti.heatKernel r y := by
              rw [one_mul, Real.norm_eq_abs, abs_of_pos (TauCeti.heatKernel_pos hr y)]
              exact mul_le_mul_of_nonneg_right h1 (TauCeti.heatKernel_pos hr y).le
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Vec2) ℝ v).integral_comp_comm
        hint_lhs).symm
    rw [← integral_sub_left_eq_self (μ := volume)
      (fun t : Vec2 ↦ compL (iteratedFDeriv ℝ m (TauCeti.heatKernel s) t)
        (TauCeti.heatKernel r (x - t))) x]
    simp only [sub_sub_self]
    rw [hcomp]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change TauCeti.heatKernel r y * iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y) v =
      iteratedFDeriv ℝ m (TauCeti.heatKernel s) (x - y) v * TauCeti.heatKernel r y
    ring
  exact hconv_symm.trans heval.symm

private lemma heatKernel_convolution_oseenKernel2D (j k l : Fin 2) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (x : Vec2) :
    (TauCeti.heatKernel r ⋆[lsmul ℝ ℝ, volume] oseenKernel2D j k l t) x =
      oseenKernel2D j k l (r + t) x := by
  set v : Fin 3 → Vec2 :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  have hv1 : ∏ i : Fin 3, ‖v i‖ = 1 := by simp [v, Fin.prod_univ_three]
  rw [convolution_lsmul]
  simp_rw [smul_eq_mul, oseenKernel2D_apply, mul_add]
  have hint1 : Integrable (fun y : Vec2 ↦ TauCeti.heatKernel r y *
      (if j = k then fderiv ℝ (TauCeti.heatKernel t) (x - y) (EuclideanSpace.single l 1) else 0))
      volume := by
    split_ifs
    · obtain ⟨C₁, hC₁⟩ :=
        TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 1
      set B₁ := max C₁ 1 * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2)
      have hm : AEStronglyMeasurable (fun y : Vec2 ↦ TauCeti.heatKernel r y *
          fderiv ℝ (TauCeti.heatKernel t) (x - y) (EuclideanSpace.single l 1)) volume :=
        (TauCeti.contDiff_heatKernel (k := 0) r).continuous.aestronglyMeasurable.mul
          (((TauCeti.contDiff_heatKernel (E := Vec2) (k := 1) t).continuous_fderiv one_ne_zero
            |>.comp (continuous_const.sub continuous_id) |>.clm_apply
            continuous_const).aestronglyMeasurable)
      refine ((TauCeti.integrable_heatKernel hr).const_mul B₁).mono' hm (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hr y), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (TauCeti.heatKernel_pos hr y).le
      have hnorm := (fderiv ℝ (TauCeti.heatKernel t) (x - y)).le_opNorm (EuclideanSpace.single l 1)
      have hsingle : ‖(EuclideanSpace.single l (1 : ℝ) : Vec2)‖ = 1 := by simp
      rw [hsingle, mul_one, Real.norm_eq_abs] at hnorm
      have hb := hC₁ t ht (x - y)
      simp only [finrank_euclideanSpace, Fintype.card_fin, norm_iteratedFDeriv_one] at hb
      refine hnorm.trans (hb.trans ?_)
      have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (8 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      calc C₁ * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (8 * t))
          ≤ max C₁ 1 * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) * 1 := by
            gcongr; exact le_max_left C₁ 1
        _ = B₁ := by simp only [B₁, mul_one]
    · simp
  obtain ⟨C₃, hC₃⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 3
  set M₃ := max C₃ 1
  let G₀ : Vec2 × ℝ → ℝ := fun p ↦
    TauCeti.heatKernel r p.1 *
      (p.2 ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
        iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (p.2 ^ (-1 / 2 : ℝ) • (x - p.1)) v)
  have hG₀_eq {y : Vec2} {s : ℝ} (hs : 0 < s) :
      G₀ (y, s) = TauCeti.heatKernel r y * iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y) v := by
    dsimp only [G₀]
    congr 1
    have h := congrArg (fun L ↦ L v)
      (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := Vec2) hs.le 3 (x - y))
    simpa [finrank_euclideanSpace, Fintype.card_fin] using h.symm
  have hG₀_meas : Measurable G₀ := by
    have hcont : Continuous (fun z : Vec2 ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) z v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Vec2) ℝ v).continuous.comp
        ((TauCeti.contDiff_heatKernel (E := Vec2) (k := 3) 1).continuous_iteratedFDeriv le_rfl)
    exact ((TauCeti.contDiff_heatKernel (k := 0) r).continuous.measurable.comp measurable_fst).mul
      ((measurable_snd.pow_const _).mul
        (hcont.measurable.comp ((measurable_snd.pow_const (-1 / 2 : ℝ)).smul
          (measurable_const.sub measurable_fst))))
  have hG₀_int : Integrable G₀ (volume.prod (volume.restrict (Ioi t))) := by
    have hdom_prod : Integrable (fun p : Vec2 × ℝ ↦
        TauCeti.heatKernel r p.1 * (M₃ * p.2 ^ (-5 / 2 : ℝ)))
        (volume.prod (volume.restrict (Ioi t))) :=
      (TauCeti.integrable_heatKernel hr).mul_prod
        ((integrableOn_Ioi_rpow_of_lt (a := -5 / 2) (by norm_num) ht).const_mul M₃)
    refine hdom_prod.mono' hG₀_meas.aestronglyMeasurable ?_
    rw [ae_iff, Measure.measure_prod_null]
    · refine ae_of_all _ fun y ↦ ?_
      simp only [Set.preimage_ofPred_eq, Pi.zero_apply]
      rw [← ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hspos : 0 < s := ht.trans hs
      rw [hG₀_eq hspos, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hr y)]
      refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hr y).le
      have hnorm := (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y)).le_opNorm v
      rw [hv1, mul_one, Real.norm_eq_abs] at hnorm
      have hb := hC₃ s hspos (x - y)
      simp only [finrank_euclideanSpace, Fintype.card_fin] at hb
      rw [show -(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2 = (-5 / 2 : ℝ) by norm_num] at hb
      have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (8 * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      calc |iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y) v|
          ≤ C₃ * s ^ (-5 / 2 : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (8 * s)) := hnorm.trans hb
        _ ≤ M₃ * s ^ (-5 / 2 : ℝ) * 1 := by gcongr; exact le_max_left C₃ 1
        _ = M₃ * s ^ (-5 / 2 : ℝ) := mul_one _
    · exact (measurableSet_le hG₀_meas.norm
        (((TauCeti.contDiff_heatKernel (k := 0) r).continuous.measurable.comp
          measurable_fst).mul (measurable_const.mul (measurable_snd.pow_const _)))).compl
  have hint2 : Integrable (fun y : Vec2 ↦ TauCeti.heatKernel r y *
      ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y) v) volume := by
    refine hG₀_int.integral_prod_left.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    exact hG₀_eq (ht.trans hs)
  rw [integral_add hint1 hint2]
  congr 1
  · split_ifs
    · have h1 := heatKernel_convolution_iteratedFDeriv hr ht 1 ![EuclideanSpace.single l 1] x
      rw [convolution_lsmul] at h1
      simpa only [smul_eq_mul, iteratedFDeriv_one_apply, Matrix.cons_val_zero] using h1
    · simp
  · have hswap :
        (∫ y : Vec2, TauCeti.heatKernel r y *
          ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y) v) =
        ∫ s in Ioi t, ∫ y : Vec2,
          TauCeti.heatKernel r y * iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y) v := by
      have h1 :
          (fun y : Vec2 ↦ TauCeti.heatKernel r y *
            ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y) v) =
          fun y : Vec2 ↦ ∫ s in Ioi t, G₀ (y, s) := by
        ext y
        rw [← integral_const_mul]
        exact (setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hG₀_eq (ht.trans hs)).symm
      rw [h1, integral_integral_swap hG₀_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      exact integral_congr_ae (ae_of_all _ fun y ↦ hG₀_eq (ht.trans hs))
    rw [hswap]
    have hinner :
        (∫ s in Ioi t, ∫ y : Vec2,
          TauCeti.heatKernel r y * iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (x - y) v) =
        ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel (r + s)) x v := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have h := heatKernel_convolution_iteratedFDeriv hr (ht.trans hs) 3 v x
      rw [convolution_lsmul] at h
      simpa only [smul_eq_mul] using h
    rw [hinner]
    have hshift := (measurePreserving_add_left volume r).setIntegral_preimage_emb
      (measurableEmbedding_addLeft r)
      (fun u : ℝ ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel u) x v) (Ioi (r + t))
    have hpre : (fun s : ℝ ↦ r + s) ⁻¹' Ioi (r + t) = Ioi t := by
      ext s; simp
    rw [hpre] at hshift
    exact hshift

/-- Periodic heat-Oseen kernel convolution identity on `𝕋²` for `r > 0` and `t > 0`. -/
theorem periodicHeatKernel_convolution_periodicOseenKernel (j k l : Fin 2) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) :
    periodicHeatKernel r ⋆[lsmul ℝ ℝ, μT2] periodicOseenKernel j k l t =
      periodicOseenKernel j k l (r + t) := by
  ext x
  obtain ⟨hsum, M, hM, hbnd⟩ := exists_periodicHeatKernel_bound hr
  have hpk : periodicHeatKernel r = periodize2D (TauCeti.heatKernel r) :=
    funext (periodicHeatKernel_apply r)
  have hpo (u : ℝ) : periodicOseenKernel j k l u = periodize2D (oseenKernel2D j k l u) :=
    funext (periodicOseenKernel_apply j k l u)
  rw [hpk, hpo t, hpo (r + t),
    convolution_periodize2D_of_bound (TauCeti.contDiff_heatKernel (k := 0) r).continuous.measurable
      (measurable_oseenKernel2D j k l ht) (integrable_oseenKernel2D j k l ht)
      hsum hbnd x]
  congr 1
  exact funext fun z ↦ heatKernel_convolution_oseenKernel2D j k l hr ht z

/-- Semigroup intertwining between the periodic heat semigroup and Oseen convolution operator:
`(heatSemigroupT2 r).comp (oseenConvT2 t) = oseenConvT2 (r + t)` for all `r ≥ 0` and `t > 0`. -/
theorem heatSemigroupT2_comp_oseenConvT2 {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (heatSemigroupT2 r).comp (oseenConvT2 t) = oseenConvT2 (r + t) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · ext1 F
    rw [comp_apply, heatSemigroupT2_of_pos hrpos, oseenConvT2_of_pos ht,
      oseenConvT2_of_pos (add_pos hrpos ht)]
    simp only [sum_apply, map_sum, comp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    have hcomm := congrArg (fun T ↦ T (convT2 (periodicOseenKernel j k l t)
        (((matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2) F)))
      (compLpL_comp_convT2 (vecSingleCLM j) (periodicHeatKernel r))
    simp only [comp_apply] at hcomm
    rw [← hcomm]
    congr 1
    have hassoc := congrArg (fun T ↦ T (((matCoordCLM (k, l)).compLpL (2 : ℝ≥0∞) μT2) F))
      (convT2_convolution (integrable_periodicHeatKernel hrpos)
        (integrable_periodicOseenKernel j k l ht))
    simp only [comp_apply] at hassoc
    rw [← hassoc, periodicHeatKernel_convolution_periodicOseenKernel j k l hrpos ht]

/-! ### Section 3: Periodic Leray Fourier multiplier symbol and divergence-free condition -/

/-- The Fourier-multiplicative Leray projector symbol `I - (k ⊗ k) / |k|²` (`I` at `k = 0`)
on `ℤ²` (`Eq. (5)` / `eq:NS-torus`), defined via the canonical whole-space Leray symbol
`TauCeti.PDE.lerayMatrixSymbol`. -/
@[nolint defsWithUnderscore]
def lerayProjFourierCoeff (k : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 0 then 1
  else Matrix.of fun i j ↦ (TauCeti.PDE.lerayMatrixSymbol 2 i j (latticeVec2 k)).re

/-- At frequency `k = 0`, the periodic Leray multiplier is the identity matrix. -/
@[simp]
theorem lerayProjFourierCoeff_zero : lerayProjFourierCoeff 0 = 1 := by
  simp [lerayProjFourierCoeff]

/-- Off-zero coordinate formula for `lerayProjFourierCoeff`. -/
theorem lerayProjFourierCoeff_eq_of_ne_zero {k : Fin 2 → ℤ} (hk : k ≠ 0) (i j : Fin 2) :
    lerayProjFourierCoeff k i j = (TauCeti.PDE.lerayMatrixSymbol 2 i j (latticeVec2 k)).re := by
  simp [lerayProjFourierCoeff, hk]

/-- Symmetry of the periodic Leray Fourier multiplier matrix `ℙ̂(k)_{ij} = ℙ̂(k)_{ji}`. -/
theorem lerayProjFourierCoeff_symm (k : Fin 2 → ℤ) (i j : Fin 2) :
    lerayProjFourierCoeff k i j = lerayProjFourierCoeff k j i := by
  by_cases hk : k = 0
  · subst hk; simp [Matrix.one_apply, eq_comm]
  · simp only [lerayProjFourierCoeff, hk, ↓reduceIte, Matrix.of_apply]
    rw [TauCeti.PDE.lerayMatrixSymbol_symm]

/-- Transversality of the periodic Leray Fourier multiplier: `∑_i k_i ℙ̂(k)_{ij} = 0`. -/
theorem sum_mul_lerayProjFourierCoeff (k : Fin 2 → ℤ) (j : Fin 2) :
    ∑ i : Fin 2, (k i : ℝ) * lerayProjFourierCoeff k i j = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [lerayProjFourierCoeff, hk, ↓reduceIte, Matrix.of_apply]
    have htr := congrArg Complex.re
      (TauCeti.PDE.sum_mul_lerayMatrixSymbol 2 j (latticeVec2 k))
    simpa [latticeVec2_apply] using htr

/-- Distributional divergence-free condition on `𝕋²` (`∇ · u = 0` in `𝒟'(𝕋²)`): every Fourier
mode `k ∈ ℤ²` of `u ∈ L²(𝕋²; ℝ²)` satisfies `∑_{j=0}^1 k_j û_j(k) = 0`. -/
@[nolint defsWithUnderscore]
def IsDistributionalDivFreeT2 (u : Lp Vec2 2 μT2) : Prop :=
  ∀ k : Fin 2 → ℤ,
    (∫ x : Torus2,
      (∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((u x).ofLp j : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ)) ∂μT2) = 0

/-- Equivalence characterization of `IsDistributionalDivFreeT2`. -/
theorem isDistributionalDivFreeT2_iff (u : Lp Vec2 2 μT2) :
    IsDistributionalDivFreeT2 u ↔
      ∀ k : Fin 2 → ℤ,
        (∫ x : Torus2,
          (∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((u x).ofLp j : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ)) ∂μT2) = 0 := Iff.rfl

/-- The zero velocity field `0 ∈ L²(𝕋²; ℝ²)` is distributionally divergence-free on `𝕋²`. -/
theorem zero_isDistributionalDivFreeT2 : IsDistributionalDivFreeT2 0 := by
  intro k
  have hae : (fun x : Torus2 ↦
      (∑ j : Fin 2, ((k j : ℝ) : ℂ) * (((0 : Lp Vec2 2 μT2) x).ofLp j : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j : Fin 2, ((k j : ℝ) : ℂ) * ((repVec2 x).ofLp j : ℂ))) =ᵐ[μT2] fun _ ↦ 0 := by
    filter_upwards [Lp.coeFn_zero Vec2 2 μT2] with x _
    simp
  rw [integral_congr_ae hae, integral_zero]

/-! ### Section 4: `L¹ → L²` periodic Oseen operator, compatibility, and zero spatial mean -/

/-- Spatial `L∞(𝕋²)` membership of `periodicOseenKernel j k l t` for `t > 0`. -/
theorem memLp_top_periodicOseenKernel (j k l : Fin 2) {t : ℝ} (ht : 0 < t) :
    MemLp (periodicOseenKernel j k l t) ∞ μT2 := by
  obtain ⟨C, _, hK⟩ := exists_periodicOseenKernel_bounds
  refine memLp_top_of_bound (integrable_periodicOseenKernel j k l ht).aestronglyMeasurable
    (C * (1 + t ^ (-3 / 2 : ℝ))) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hK j k l ht).2 x

/-- The periodic Oseen tensor convolution operator `F ↦ K_{per}(t) * F` mapping
`L¹(𝕋²; ℝ^{2×2}) →L[ℝ] L²(𝕋²; ℝ²)` (`Eq. (8)` / `eq:kernel-form`). -/
@[nolint defsWithUnderscore]
def oseenConvL1T2 (t : ℝ) : Lp Mat2 1 μT2 →L[ℝ] Lp Vec2 2 μT2 :=
  if 0 < t then
    ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2).comp
        ((convL1ToL2T2 (periodicOseenKernel j k l t)).comp
          ((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2))
  else 0

/-- Expansion of `oseenConvL1T2 t` for `t > 0`. -/
theorem oseenConvL1T2_of_pos {t : ℝ} (ht : 0 < t) :
    oseenConvL1T2 t =
      ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2).comp
          ((convL1ToL2T2 (periodicOseenKernel j k l t)).comp
            ((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2)) := by
  simp [oseenConvL1T2, ht]

/-- Almost-everywhere pointwise convolution formula for `oseenConvL1T2 t F` for `t > 0`. -/
theorem coeFn_oseenConvL1T2 {t : ℝ} (ht : 0 < t) (F : Lp Mat2 1 μT2) :
    ⇑(oseenConvL1T2 t F) =ᵐ[μT2] fun x : Torus2 ↦
      WithLp.toLp 2 fun j : Fin 2 ↦
        ∑ k : Fin 2, ∑ l : Fin 2,
          ∫ y : Torus2, periodicOseenKernel j k l t (x - y) * (F y).ofLp (k, l) ∂μT2 := by
  rw [oseenConvL1T2_of_pos ht]
  simp only [sum_apply, comp_apply]
  have hterm (j k l : Fin 2) :
      ⇑(((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2)
        (convL1ToL2T2 (periodicOseenKernel j k l t)
          (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F))) =ᵐ[μT2]
      fun x : Torus2 ↦
        (∫ y : Torus2, periodicOseenKernel j k l t (x - y) * (F y).ofLp (k, l) ∂μT2) •
          EuclideanSpace.single j (1 : ℝ) := by
    filter_upwards [(vecSingleCLM j).coeFn_compLpL
        (convL1ToL2T2 (periodicOseenKernel j k l t)
          (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F)),
      coeFn_convL1ToL2T2 (memLp_top_periodicOseenKernel j k l ht)
        (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F)] with x hx1 hx2
    rw [hx1, hx2]
    simp only [vecSingleCLM, toSpanSingleton_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(matCoordCLM (k, l)).coeFn_compLpL F] with y hy
    rw [hy]
    simp [matCoordCLM, smul_eq_mul]
  have hae_j (j : Fin 2) :
      (⇑(∑ k : Fin 2, ∑ l : Fin 2,
        ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2)
          (convL1ToL2T2 (periodicOseenKernel j k l t)
            (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F)))) =ᵐ[μT2]
      fun x : Torus2 ↦
        (∑ k : Fin 2, ∑ l : Fin 2,
          ∫ y : Torus2, periodicOseenKernel j k l t (x - y) * (F y).ofLp (k, l) ∂μT2) •
          EuclideanSpace.single j (1 : ℝ) := by
    simp only [Fin.sum_univ_two]
    set T := fun k l : Fin 2 ↦ ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2)
      (convL1ToL2T2 (periodicOseenKernel j k l t)
        (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F))
    filter_upwards [Lp.coeFn_add (T 0 0 + T 0 1) (T 1 0 + T 1 1),
      Lp.coeFn_add (T 0 0) (T 0 1), Lp.coeFn_add (T 1 0) (T 1 1),
      hterm j 0 0, hterm j 0 1, hterm j 1 0, hterm j 1 1]
      with x h12 h0 h1 h00 h01 h10 h11
    simp only [Pi.add_apply] at h12 h0 h1
    rw [h12, h0, h1, h00, h01, h10, h11]
    simp only [add_smul]
  set S := fun j : Fin 2 ↦ ∑ k : Fin 2, ∑ l : Fin 2,
    ((vecSingleCLM j).compLpL (2 : ℝ≥0∞) μT2)
      (convL1ToL2T2 (periodicOseenKernel j k l t)
        (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F))
  have hsumS : (∑ j : Fin 2, S j) = S 0 + S 1 := Fin.sum_univ_two S
  filter_upwards [Lp.coeFn_add (S 0) (S 1), hae_j 0, hae_j 1] with x hx hj0 hj1
  simp only [Pi.add_apply] at hx
  rw [hsumS, hx, hj0, hj1]
  ext i
  fin_cases i <;> simp

/-- Compatibility of `oseenConvL1T2` and `oseenConvT2` along `toL1Mat : L² → L¹`. -/
theorem oseenConvL1T2_toL1_eq_oseenConvT2 (t : ℝ) (F : Lp Mat2 2 μT2) :
    oseenConvL1T2 t (toL1Mat F) = oseenConvT2 t F := by
  by_cases ht : 0 < t
  · rw [oseenConvL1T2_of_pos ht, oseenConvT2_of_pos ht]
    simp only [sum_apply, comp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    have hcomm := congrArg (fun T ↦ T F) (compLpL_comp_lp2ToLp1 (matCoordCLM (k, l)))
    simp only [comp_apply] at hcomm
    rw [hcomm, convL1ToL2T2_toL1_eq_convT2 (memLp_top_periodicOseenKernel j k l ht)]
  · simp [oseenConvL1T2, oseenConvT2, ht]

/-- Semigroup intertwining between the periodic heat semigroup and `oseenConvL1T2`:
`(heatSemigroupT2 r).comp (oseenConvL1T2 t) = oseenConvL1T2 (r + t)` for `r ≥ 0` and `t > 0`. -/
theorem heatSemigroupT2_comp_oseenConvL1T2 {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (heatSemigroupT2 r).comp (oseenConvL1T2 t) = oseenConvL1T2 (r + t) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · ext1 F
    rw [comp_apply, heatSemigroupT2_of_pos hrpos, oseenConvL1T2_of_pos ht,
      oseenConvL1T2_of_pos (add_pos hrpos ht)]
    simp only [sum_apply, map_sum, comp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    have hcomm := congrArg (fun T ↦ T (convL1ToL2T2 (periodicOseenKernel j k l t)
        (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F)))
      (compLpL_comp_convT2 (vecSingleCLM j) (periodicHeatKernel r))
    simp only [comp_apply] at hcomm
    rw [← hcomm]
    congr 1
    have hassoc := congrArg (fun T ↦ T (((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) F))
      (convT2_comp_convL1ToL2T2 (integrable_periodicHeatKernel hrpos)
        (memLp_top_periodicOseenKernel j k l ht))
    simp only [comp_apply] at hassoc
    rw [hassoc, periodicHeatKernel_convolution_periodicOseenKernel j k l hrpos ht]

/-- Zero spatial mean of the whole-space 2D Oseen kernel `oseenKernel2D j k l t` for `t > 0`. -/
theorem integral_oseenKernel2D_eq_zero (j k l : Fin 2) {t : ℝ} (ht : 0 < t) :
    ∫ x : Vec2, oseenKernel2D j k l t x = 0 := by
  set v : Fin 3 → Vec2 :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  have hv1 : ∏ i : Fin 3, ‖v i‖ = 1 := by simp [v, Fin.prod_univ_three]
  simp_rw [oseenKernel2D_apply]
  have hint1 : Integrable (fun x : Vec2 ↦
      if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1) else 0)
      volume := by
    split_ifs
    · obtain ⟨C₁, hC₁⟩ :=
        TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 1
      set M₁ := max C₁ 1
      set A₁ := M₁ * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) * (8 * π * t)
      have hm : AEStronglyMeasurable (fun x : Vec2 ↦
          fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)) volume :=
        ((TauCeti.contDiff_heatKernel (E := Vec2) (k := 1) t).continuous_fderiv one_ne_zero
          |>.clm_apply continuous_const).aestronglyMeasurable
      refine ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * t)).const_mul A₁).mono' hm
        (ae_of_all _ fun x ↦ ?_)
      have hnorm := (fderiv ℝ (TauCeti.heatKernel t) x).le_opNorm (EuclideanSpace.single l 1)
      have hsingle : ‖(EuclideanSpace.single l (1 : ℝ) : Vec2)‖ = 1 := by simp
      rw [hsingle, mul_one, Real.norm_eq_abs] at hnorm
      have hb := hC₁ t ht x
      simp only [finrank_euclideanSpace, Fintype.card_fin, norm_iteratedFDeriv_one] at hb
      have hhk2 : Real.exp (-‖x‖ ^ 2 / (8 * t)) = (8 * π * t) * TauCeti.heatKernel (2 * t) x := by
        rw [TauCeti.heatKernel_apply]
        simp only [finrank_euclideanSpace, Fintype.card_fin]
        rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
        have h8ne : (8 * π * t) ≠ 0 := by positivity
        have h4ne : (4 * π * (2 * t)) ≠ 0 := by positivity
        rw [show -‖x‖ ^ 2 / (4 * (2 * t)) = -‖x‖ ^ 2 / (8 * t) by ring]
        field_simp [h8ne, h4ne]
        ring
      calc |fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)|
          ≤ C₁ * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
              Real.exp (-‖x‖ ^ 2 / (8 * t)) := hnorm.trans hb
        _ ≤ M₁ * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
              Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
            gcongr; exact le_max_left C₁ 1
        _ = A₁ * TauCeti.heatKernel (2 * t) x := by rw [hhk2]; simp only [A₁]; ring
    · simp
  obtain ⟨C₃, hC₃⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Vec2) 3
  set M₃ := max C₃ 1
  let G : Vec2 × ℝ → ℝ := fun p ↦
    p.2 ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
      iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (p.2 ^ (-1 / 2 : ℝ) • p.1) v
  have hG_eq {x : Vec2} {s : ℝ} (hs : 0 < s) :
      G (x, s) = iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v := by
    dsimp only [G]
    have h := congrArg (fun L ↦ L v)
      (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := Vec2) hs.le 3 x)
    simpa [finrank_euclideanSpace, Fintype.card_fin] using h.symm
  have hG_meas : Measurable G := by
    have hcont : Continuous (fun z : Vec2 ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) z v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Vec2) ℝ v).continuous.comp
        ((TauCeti.contDiff_heatKernel (E := Vec2) (k := 3) 1).continuous_iteratedFDeriv le_rfl)
    exact (measurable_snd.pow_const _).mul
      (hcont.measurable.comp ((measurable_snd.pow_const (-1 / 2 : ℝ)).smul measurable_fst))
  have hG_int : Integrable G (volume.prod (volume.restrict (Ioi t))) := by
    have hGs_meas : AEStronglyMeasurable (fun q : ℝ × Vec2 ↦ G (q.2, q.1))
        ((volume.restrict (Ioi t)).prod volume) :=
      (hG_meas.comp measurable_swap).aestronglyMeasurable
    have hswap_int : Integrable (fun q : ℝ × Vec2 ↦ G (q.2, q.1))
        ((volume.restrict (Ioi t)).prod volume) := by
      refine (integrable_prod_iff hGs_meas).2 ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hspos : 0 < s := ht.trans hs
        obtain ⟨K₃, hK₃⟩ :=
          TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 3
        set N₃ := max K₃ 1
        set B₃ := N₃ * s ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) * (8 * π * s)
        refine ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * s)).const_mul B₃).mono'
          (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        change ‖G (x, s)‖ ≤ B₃ * TauCeti.heatKernel (2 * s) x
        rw [hG_eq hspos, Real.norm_eq_abs]
        have hnorm := (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x).le_opNorm v
        rw [hv1, mul_one, Real.norm_eq_abs] at hnorm
        have hb := hK₃ s hspos x
        simp only [finrank_euclideanSpace, Fintype.card_fin] at hb
        have hhk2 : Real.exp (-‖x‖ ^ 2 / (8 * s)) =
            (8 * π * s) * TauCeti.heatKernel (2 * s) x := by
          rw [TauCeti.heatKernel_apply]
          simp only [finrank_euclideanSpace, Fintype.card_fin]
          rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          have h8ne : (8 * π * s) ≠ 0 := by positivity
          have h4ne : (4 * π * (2 * s)) ≠ 0 := by positivity
          rw [show -‖x‖ ^ 2 / (4 * (2 * s)) = -‖x‖ ^ 2 / (8 * s) by ring]
          field_simp [h8ne, h4ne]
          ring
        calc |iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v|
            ≤ K₃ * s ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
                Real.exp (-‖x‖ ^ 2 / (8 * s)) := hnorm.trans hb
          _ ≤ N₃ * s ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
                Real.exp (-‖x‖ ^ 2 / (8 * s)) := by
              gcongr; exact le_max_left K₃ 1
          _ = B₃ * TauCeti.heatKernel (2 * s) x := by rw [hhk2]; simp only [B₃]; ring
      · refine ((integrableOn_Ioi_rpow_of_lt (a := -3 / 2) (by norm_num) ht).const_mul M₃).mono'
          hGs_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hspos : 0 < s := ht.trans hs
        have h1 : ∀ x : Vec2, ‖G (x, s)‖ ≤ ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖ := by
          intro x
          rw [hG_eq hspos, Real.norm_eq_abs]
          simpa [hv1] using (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x).le_opNorm v
        have hint_x : Integrable (fun x : Vec2 ↦ ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖)
            volume := by
          simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := Vec2)
            hspos 3 (α := 0) le_rfl
        have hle1 : ∫ x : Vec2, ‖G (x, s)‖ ≤
            ∫ x : Vec2, ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_x
            (ae_of_all _ h1)
        have hle2 : ∫ x : Vec2, ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖ ≤
            M₃ * s ^ (-3 / 2 : ℝ) := by
          have hb := hC₃ s hspos
          rw [show -((3 : ℕ) : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num] at hb
          exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C₃ 1) (by positivity))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hle1.trans hle2
    exact hswap_int.swap.congr (ae_of_all _ fun ⟨x, s⟩ ↦ rfl)
  have hint2 : Integrable (fun x : Vec2 ↦
      ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v) volume := by
    refine hG_int.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hG_eq (ht.trans hs)
  rw [integral_add hint1 hint2]
  have hzero1 : (∫ x : Vec2,
      if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1) else 0) = 0 := by
    split_ifs
    · have hint_i1 : Integrable (fun x : Vec2 ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) x)
          volume := by
        obtain ⟨C₁, hC₁⟩ :=
          TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 1
        set M₁ := max C₁ 1
        set A₁ := M₁ * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) * (8 * π * t)
        have hm : AEStronglyMeasurable (fun x : Vec2 ↦
            iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) x) volume :=
          ((TauCeti.contDiff_heatKernel (E := Vec2) (k := 1) t).continuous_iteratedFDeriv
            le_rfl).aestronglyMeasurable
        refine ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * t)).const_mul A₁).mono' hm
          (ae_of_all _ fun x ↦ ?_)
        have hb := hC₁ t ht x
        simp only [finrank_euclideanSpace, Fintype.card_fin] at hb
        have hhk2 : Real.exp (-‖x‖ ^ 2 / (8 * t)) =
            (8 * π * t) * TauCeti.heatKernel (2 * t) x := by
          rw [TauCeti.heatKernel_apply]
          simp only [finrank_euclideanSpace, Fintype.card_fin]
          rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          have h8ne : (8 * π * t) ≠ 0 := by positivity
          have h4ne : (4 * π * (2 * t)) ≠ 0 := by positivity
          rw [show -‖x‖ ^ 2 / (4 * (2 * t)) = -‖x‖ ^ 2 / (8 * t) by ring]
          field_simp [h8ne, h4ne]
          ring
        calc ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) x‖
            ≤ C₁ * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
                Real.exp (-‖x‖ ^ 2 / (8 * t)) := hb
          _ ≤ M₁ * t ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
                Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
              gcongr; exact le_max_left C₁ 1
          _ = A₁ * TauCeti.heatKernel (2 * t) x := by rw [hhk2]; simp only [A₁]; ring
      have heq1 : (fun x : Vec2 ↦ fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)) =
          fun x : Vec2 ↦
            iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) x ![EuclideanSpace.single l 1] := by
        ext x; simp [iteratedFDeriv_one_apply]
      rw [heq1]
      have hcomm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Vec2) ℝ
        ![EuclideanSpace.single l (1 : ℝ)]).integral_comp_comm hint_i1
      have h0 : ∫ x : Vec2, iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) x = 0 :=
        TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero ht one_ne_zero
      calc ∫ x : Vec2, iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) x
              ![EuclideanSpace.single l 1]
          = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Vec2) ℝ
              ![EuclideanSpace.single l (1 : ℝ)])
              (∫ x : Vec2, iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) x) := hcomm
        _ = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Vec2) ℝ
              ![EuclideanSpace.single l (1 : ℝ)]) 0 := by rw [h0]
        _ = 0 := map_zero _
    · simp
  have hzero2 : (∫ x : Vec2, ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v) = 0 := by
    have h1 : (fun x : Vec2 ↦ ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v) =
        fun x : Vec2 ↦ ∫ s in Ioi t, G (x, s) := by
      ext x
      exact (setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hG_eq (ht.trans hs)).symm
    rw [h1, integral_integral_swap hG_int]
    have hinner : ∀ s ∈ Ioi t, (∫ x : Vec2, G (x, s)) = 0 := by
      intro s hs
      have hspos : 0 < s := ht.trans hs
      have heq : (fun x : Vec2 ↦ G (x, s)) =
          fun x : Vec2 ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v :=
        funext fun x ↦ hG_eq hspos
      rw [heq]
      have hint3 : Integrable (fun x : Vec2 ↦
          iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x) volume := by
        obtain ⟨K₃, hK₃⟩ :=
          TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 3
        set N₃ := max K₃ 1
        set B₃ := N₃ * s ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) * (8 * π * s)
        have hm : AEStronglyMeasurable (fun x : Vec2 ↦
            iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x) volume :=
          ((TauCeti.contDiff_heatKernel (E := Vec2) (k := 3) s).continuous_iteratedFDeriv
            le_rfl).aestronglyMeasurable
        refine ((TauCeti.integrable_heatKernel (by positivity : 0 < 2 * s)).const_mul B₃).mono' hm
          (ae_of_all _ fun x ↦ ?_)
        have hb := hK₃ s hspos x
        simp only [finrank_euclideanSpace, Fintype.card_fin] at hb
        have hhk2 : Real.exp (-‖x‖ ^ 2 / (8 * s)) =
            (8 * π * s) * TauCeti.heatKernel (2 * s) x := by
          rw [TauCeti.heatKernel_apply]
          simp only [finrank_euclideanSpace, Fintype.card_fin]
          rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          have h8ne : (8 * π * s) ≠ 0 := by positivity
          have h4ne : (4 * π * (2 * s)) ≠ 0 := by positivity
          rw [show -‖x‖ ^ 2 / (4 * (2 * s)) = -‖x‖ ^ 2 / (8 * s) by ring]
          field_simp [h8ne, h4ne]
          ring
        calc ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x‖
            ≤ K₃ * s ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
                Real.exp (-‖x‖ ^ 2 / (8 * s)) := hb
          _ ≤ N₃ * s ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
                Real.exp (-‖x‖ ^ 2 / (8 * s)) := by
              gcongr; exact le_max_left K₃ 1
          _ = B₃ * TauCeti.heatKernel (2 * s) x := by rw [hhk2]; simp only [B₃]; ring
      have hcomm :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Vec2) ℝ v).integral_comp_comm hint3
      have h0 : ∫ x : Vec2, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x = 0 :=
        TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero hspos (by norm_num)
      calc ∫ x : Vec2, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v
          = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Vec2) ℝ v)
              (∫ x : Vec2, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x) := hcomm
        _ = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Vec2) ℝ v) 0 := by rw [h0]
        _ = 0 := map_zero _
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_zero]
  rw [hzero1, hzero2, add_zero]

/-- Zero spatial mean of the periodic 2D Oseen kernel `periodicOseenKernel j k l t` for `t > 0`. -/
theorem integral_periodicOseenKernel_eq_zero (j k l : Fin 2) {t : ℝ} (ht : 0 < t) :
    ∫ x : Torus2, periodicOseenKernel j k l t x ∂μT2 = 0 := by
  have hpo : periodicOseenKernel j k l t = periodize2D (oseenKernel2D j k l t) :=
    funext (periodicOseenKernel_apply j k l t)
  rw [hpo, integral_periodize2D (measurable_oseenKernel2D j k l ht)
    (integrable_oseenKernel2D j k l ht), integral_oseenKernel2D_eq_zero j k l ht]

/-- Vanishing of `oseenConvL1T2 t` on constant `L¹(𝕋²; ℝ^{2×2})` matrix fields. -/
theorem oseenConvL1T2_const_eq_zero (t : ℝ) (M : Mat2) :
    oseenConvL1T2 t (Lp.const 1 μT2 M) = 0 := by
  by_cases ht : 0 < t
  · rw [oseenConvL1T2_of_pos ht]
    simp only [sum_apply, comp_apply]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun l _ ↦ ?_
    have hmat : ((matCoordCLM (k, l)).compLpL (1 : ℝ≥0∞) μT2) (Lp.const 1 μT2 M) =
        Lp.const 1 μT2 (M.ofLp (k, l)) := by
      apply Lp.ext
      filter_upwards [(matCoordCLM (k, l)).coeFn_compLpL (Lp.const 1 μT2 M),
        Lp.coeFn_const 1 μT2 M, Lp.coeFn_const 1 μT2 (M.ofLp (k, l))] with x h1 h2 h3
      rw [h1, h2, h3]
      simp [matCoordCLM]
    have h0 : Lp.const 2 μT2 (0 : ℝ) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 μT2 (0 : ℝ), Lp.coeFn_zero ℝ 2 μT2] with x h1 h2
      rw [h1, h2]
      rfl
    rw [hmat, convL1ToL2T2_const (memLp_top_periodicOseenKernel j k l ht),
      integral_periodicOseenKernel_eq_zero j k l ht, zero_smul, h0, map_zero]
  · simp [oseenConvL1T2, ht]

/-- Vanishing of `oseenConvT2 t` on constant `L²(𝕋²; ℝ^{2×2})` matrix fields. -/
theorem oseenConvT2_const_eq_zero (t : ℝ) (M : Mat2) :
    oseenConvT2 t (Lp.const 2 μT2 M) = 0 := by
  rw [← oseenConvL1T2_toL1_eq_oseenConvT2, lp2ToLp1_const, oseenConvL1T2_const_eq_zero]

end Papers.arxiv_2603_02354

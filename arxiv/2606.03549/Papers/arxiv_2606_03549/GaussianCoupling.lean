module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_03549.DeltaMethod
public import Papers.arxiv_2606_03549.FoldedNormalAsymptotics
public import Papers.arxiv_2606_03549.PowerLawLimit
public import Papers.arxiv_2606_03549.VarianceAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Probability.Distributions.FoldedNormal.Moments

/-!
# Gaussian Coupling and Distributional Convergence for Absolute Relative Plateau Variance

This module complements Section 3.3 and the Appendix of Porvatov, Dukhovny, and Lange,
*How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna
Integration* (`arXiv:2606.03549v2`), by proving both quantitative `L²`-Gaussian coupling bounds and
canonical asymptotic-normality (`MeasureTheory.TendstoInDistribution`) sufficient conditions for the
folded-normal conditional variance asymptotics of `|(S_R - S_B) / S_B|`:

1. For any square-integrable random variable `G` and any Gaussian variable `Z ~ 𝒩(m, v)` defined on
   the same probability space,
   `|𝔼[|G|] - ∫ |x| d𝒩(𝔼[G], Var[G])| ≤ 2 * √(𝔼[(G - Z)²])`.
2. Whenever the standardized signed relative error `(G_B - 𝔼[G_B]) / √Var[G_B]` converges in
   distribution (`TendstoInDistribution`) to `𝒩(0, 1)`, uniform `L²`-boundedness (`Var = 1`) yields
   `𝔼[|(G_B - 𝔼[G_B]) / √Var[G_B]|] → √(2 / π)`, and therefore the folded-normal variance
   asymptotics for `|(S_R - S_B) / S_B|` hold without any auxiliary coupling space or pre-assumed
   absolute-moment matching.

## Main declarations

- `Papers.«arxiv-2606.03549».abs_integral_abs_gaussianReal_sub_le`: mean-shift Lipschitz bound
  `|∫ |x| d𝒩(m, v) - √(2 / π) * √v| ≤ |m|` for Gaussian measures on `ℝ`.
- `Papers.«arxiv-2606.03549».abs_integral_sub_gaussian_le_of_coupling`: quantitative `L²`-Gaussian
  coupling bound `|𝔼[|G|] - ∫ |x| d𝒩(𝔼[G], Var[G])| ≤ 2 * √(𝔼[(G - Z)²])`.
- `Papers.«arxiv-2606.03549».isLittleO_abs_integral_sub_gaussian_of_coupling`,
  `Papers.«arxiv-2606.03549».variance_abs_relDiff_isEquivalent_of_coupling`,
  `Papers.«arxiv-2606.03549».variance_abs_relDiff_isEquivalent_of_powerLaw_of_coupling`: asymptotic
  conditional variance of `|(S_R - S_B) / S_B|` under `o(B^(-1/2))` `L²`-Gaussian coupling.
- `Papers.«arxiv-2606.03549».tendsto_integral_abs_of_tendstoInDistribution`,
  `Papers.«arxiv-2606.03549».isLittleO_abs_integral_sub_gaussian_of_tendstoInDistribution`,
  `Papers.«arxiv-2606.03549».variance_abs_relDiff_isEquivalent_of_tendstoInDistribution`, and
  `Papers.«arxiv-2606.03549».variance_abs_relDiff_isEquivalent_of_powerLaw_of_tendstoInDistribution`
  — asymptotic conditional variance of `|(S_R - S_B) / S_B|` under canonical distributional
  convergence (`MeasureTheory.TendstoInDistribution`) of the standardized signed relative error to
  `𝒩(0, 1)`.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\label{prop:absolute_variance}`, `\eqref{eq:prop3_main}`, lines 1117–1147) and
    Appendix (lines 1842–1930).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_03549

/-- Helper: `L¹`-to-`L²` bound `P[|X|] ≤ √(P[X²])` on a probability space. -/
private theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    P[fun ω ↦ |X ω|] ≤ √(P[fun ω ↦ X ω ^ 2]) := by
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt P hX.abs (memLp_const (1 : ℝ))
  have h1 : P[fun ω ↦ |X ω|] ≤ √(P[fun ω ↦ X ω ^ 2]) * √(P[fun _ : Ω ↦ (1 : ℝ)]) := by
    simpa only [Pi.abs_apply, mul_one, one_pow, sq_abs] using (le_abs_self _).trans hcs
  simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, Real.sqrt_one, mul_one] using h1

/-- Helper: for any Gaussian measure `gaussianReal m v`,
`∫ x : ℝ, |x| ∂gaussianReal m v = ∫ x : ℝ, |m + x| ∂gaussianReal 0 v`. -/
private theorem integral_abs_gaussianReal_eq_zero_add (m : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, |x| ∂gaussianReal m v) = ∫ x : ℝ, |m + x| ∂gaussianReal 0 v := by
  have hlaw : HasLaw (fun x : ℝ ↦ m + x) (gaussianReal m v) (gaussianReal 0 v) := by
    simpa only [zero_add, id_eq] using
      gaussianReal_const_add (HasLaw.id (μ := gaussianReal 0 v)) m
  rw [← hlaw.map_eq, integral_map (by fun_prop) (by fun_prop)]

/-- Helper: for any `v : ℝ≥0`,
`∫ x : ℝ, |x| ∂gaussianReal 0 v = √(2 / π) * √(v : ℝ)`. -/
private theorem integral_abs_gaussianReal_zero (v : ℝ≥0) :
    (∫ x : ℝ, |x| ∂gaussianReal 0 v) = √(2 / π) * √(v : ℝ) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hσ_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
    have hmap := TauCeti.Probability.gaussianReal_map_abs_eq_foldedNormalMeasure (0 : ℝ) hv
    have hint : (∫ x : ℝ, |x| ∂gaussianReal 0 v) =
        ∫ y : ℝ, y ∂TauCeti.Probability.foldedNormalMeasure 0 √(v : ℝ) := by
      rw [← hmap, integral_map continuous_abs.measurable.aemeasurable (by fun_prop)]
    rw [hint, TauCeti.Probability.integral_id_foldedNormalMeasure 0 hσ_pos]
    simp [mul_comm]

/-- Mean-shift Lipschitz bound for the folded-normal first moment:
`|∫ x : ℝ, |x| ∂gaussianReal m v - √(2 / π) * √(v : ℝ)| ≤ |m|`. -/
theorem abs_integral_abs_gaussianReal_sub_le (m : ℝ) (v : ℝ≥0) :
    |(∫ x : ℝ, |x| ∂gaussianReal m v) - √(2 / π) * √(v : ℝ)| ≤ |m| := by
  rw [integral_abs_gaussianReal_eq_zero_add m v, ← integral_abs_gaussianReal_zero v]
  have hInt1 : Integrable (fun x : ℝ ↦ |m + x|) (gaussianReal 0 v) :=
    ((memLp_const m).add (memLp_id_gaussianReal 2)).abs.integrable one_le_two
  have hInt2 : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).abs.integrable one_le_two
  rw [← integral_sub hInt1 hInt2]
  calc
    |∫ x : ℝ, (|m + x| - |x|) ∂gaussianReal 0 v|
      ≤ ∫ x : ℝ, |(|m + x| - |x|)| ∂gaussianReal 0 v := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, |m| ∂gaussianReal 0 v := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const |m|) (ae_of_all _ fun x ↦ ?_)
        simpa only [add_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (m + x) x
    _ = |m| := by simp

/-- Quantitative `L²`-Gaussian coupling bound: for any `L²(P)` random variable `G` and any
Gaussian random variable `Z ~ 𝒩(m, v)` on the same probability space `(Ω, P)`,
`|𝔼[|G|] - ∫ x, |x| ∂gaussianReal 𝔼[G] Var[G; P].toNNReal| ≤ 2 * √(𝔼[(G - Z)²])`. -/
theorem abs_integral_sub_gaussian_le_of_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hG : MemLp G 2 P) (hZ : HasLaw Z (gaussianReal m v) P) :
    |P[fun ω ↦ |G ω|] -
        ∫ x : ℝ, |x| ∂gaussianReal (P[G]) (Var[G; P].toNNReal)| ≤
      2 * √(P[fun ω ↦ (G ω - Z ω) ^ 2]) := by
  have hZ2 : MemLp Z 2 P := hZ.memLp (memLp_id_gaussianReal 2)
  have hGZ2 : MemLp (fun ω ↦ G ω - Z ω) 2 P := hG.sub hZ2
  have hZ_mean : P[Z] = m := hZ.integral_eq.trans integral_id_gaussianReal
  have hZ_var : Var[Z; P] = (v : ℝ) := hZ.variance_eq.trans variance_id_gaussianReal
  set μG : ℝ := P[G]
  set σG : ℝ := √(Var[G; P])
  set vG : ℝ≥0 := Var[G; P].toNNReal
  have hvG_coe : (vG : ℝ) = Var[G; P] := Real.coe_toNNReal _ (variance_nonneg G P)
  have hσG_sq : σG ^ 2 = Var[G; P] := Real.sq_sqrt (variance_nonneg G P)
  have hMean_diff : |μG - m| ≤ √(P[fun ω ↦ (G ω - Z ω) ^ 2]) := by
    have h1 : |μG - m| = |P[fun ω ↦ G ω - Z ω]| := by
      rw [integral_sub (hG.integrable one_le_two) (hZ2.integrable one_le_two), hZ_mean]
    rw [h1]
    exact le_trans abs_integral_le_integral_abs (integral_abs_le_sqrt_integral_sq P hGZ2)
  have hGZ_decomp : P[fun ω ↦ (G ω - Z ω) ^ 2] =
      Var[G; P] + Var[Z; P] - 2 * cov[G, Z; P] + (μG - m) ^ 2 := by
    have hGc : MemLp (fun ω ↦ G ω - μG) 2 P := hG.sub (memLp_const μG)
    have hZc : MemLp (fun ω ↦ Z ω - m) 2 P := hZ2.sub (memLp_const m)
    have hDiffC : MemLp (fun ω ↦ (G ω - μG) - (Z ω - m)) 2 P := hGc.sub hZc
    have hexp1 : (fun ω ↦ (G ω - Z ω) ^ 2) =
        fun ω ↦ ((G ω - μG) - (Z ω - m)) ^ 2 +
          2 * (μG - m) * ((G ω - μG) - (Z ω - m)) + (μG - m) ^ 2 := by
      ext ω
      ring
    have hexp2 : (fun ω ↦ ((G ω - μG) - (Z ω - m)) ^ 2) =
        fun ω ↦ (G ω - μG) ^ 2 + (Z ω - m) ^ 2 - 2 * ((G ω - μG) * (Z ω - m)) := by
      ext ω
      ring
    have hIntGc : Integrable (fun ω ↦ G ω - μG) P :=
      (hG.integrable one_le_two).sub (integrable_const μG)
    have hIntZc : Integrable (fun ω ↦ Z ω - m) P :=
      (hZ2.integrable one_le_two).sub (integrable_const m)
    have hLin : P[fun ω ↦ 2 * (μG - m) * ((G ω - μG) - (Z ω - m))] = 0 := by
      rw [integral_const_mul, integral_sub hIntGc hIntZc,
        integral_sub (hG.integrable one_le_two) (integrable_const μG),
        integral_sub (hZ2.integrable one_le_two) (integrable_const m),
        integral_const, integral_const]
      simp [μG, hZ_mean]
    have hVarG_eq : P[fun ω ↦ (G ω - μG) ^ 2] = Var[G; P] :=
      (variance_eq_integral hG.aemeasurable).symm
    have hVarZ_eq : P[fun ω ↦ (Z ω - m) ^ 2] = Var[Z; P] := by
      simpa only [hZ_mean] using (variance_eq_integral hZ2.aemeasurable).symm
    have hCov_eq : P[fun ω ↦ (G ω - μG) * (Z ω - m)] = cov[G, Z; P] := by
      rw [covariance, hZ_mean]
    have hIntDiffSq : Integrable (fun ω ↦ ((G ω - μG) - (Z ω - m)) ^ 2) P :=
      hDiffC.integrable_sq
    have hIntDiffLin : Integrable (fun ω ↦ 2 * (μG - m) * ((G ω - μG) - (Z ω - m))) P :=
      (hDiffC.integrable one_le_two).const_mul _
    have hIntDiff12 : Integrable
        (fun ω ↦ ((G ω - μG) - (Z ω - m)) ^ 2 +
          2 * (μG - m) * ((G ω - μG) - (Z ω - m))) P :=
      hIntDiffSq.add hIntDiffLin
    have hIntGcSq : Integrable (fun ω ↦ (G ω - μG) ^ 2) P := hGc.integrable_sq
    have hIntZcSq : Integrable (fun ω ↦ (Z ω - m) ^ 2) P := hZc.integrable_sq
    have hIntGcZcSum : Integrable (fun ω ↦ (G ω - μG) ^ 2 + (Z ω - m) ^ 2) P :=
      hIntGcSq.add hIntZcSq
    have hIntGcZc : Integrable (fun ω ↦ 2 * ((G ω - μG) * (Z ω - m))) P :=
      (hGc.integrable_mul hZc).const_mul 2
    rw [hexp1, integral_add hIntDiff12 (integrable_const _),
      integral_add hIntDiffSq hIntDiffLin,
      hLin, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, add_zero]
    rw [hexp2, integral_sub hIntGcZcSum hIntGcZc,
      integral_add hIntGcSq hIntZcSq, integral_const_mul,
      hVarG_eq, hVarZ_eq, hCov_eq]
  by_cases hv : v = 0
  · have hVarZ0 : Var[Z; P] = 0 := by simp [hZ_var, hv]
    have hCov0 : cov[G, Z; P] = 0 := by
      have hcs := abs_covariance_le_sqrt_mul_sqrt P hG hZ2
      rw [hVarZ0, Real.sqrt_zero, mul_zero, abs_nonpos_iff] at hcs
      exact hcs
    have hσG_le : σG ≤ √(P[fun ω ↦ (G ω - Z ω) ^ 2]) := by
      rw [hGZ_decomp, hVarZ0, hCov0, add_zero, mul_zero, sub_zero, ← hσG_sq]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (μG - m)])
    have hG_abs : |P[fun ω ↦ |G ω|] - (|μG|)| ≤ σG := by
      have hGabs : Integrable (fun ω ↦ |G ω|) P := hG.abs.integrable one_le_two
      have hGsubAbs : Integrable (fun ω ↦ |G ω - μG|) P :=
        (hG.sub (memLp_const μG)).abs.integrable one_le_two
      have h1 : |P[fun ω ↦ |G ω|] - (|μG|)| = |P[fun ω ↦ |G ω| - (|μG|)]| := by
        rw [integral_sub hGabs (integrable_const (|μG|)),
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hStep1 : |P[fun ω ↦ |G ω| - (|μG|)]| ≤ P[fun ω ↦ |(|G ω| - (|μG|))|] := by
        simpa only [Real.norm_eq_abs] using
          (abs_integral_le_integral_abs (f := fun ω ↦ |G ω| - (|μG|)) (μ := P))
      have hStep2 : P[fun ω ↦ |(|G ω| - (|μG|))|] ≤ P[fun ω ↦ |G ω - μG|] :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          hGsubAbs (ae_of_all _ fun ω ↦ abs_abs_sub_abs_le_abs_sub (G ω) μG)
      have hStep3 : P[fun ω ↦ |G ω - μG|] ≤ √(P[fun ω ↦ (G ω - μG) ^ 2]) :=
        integral_abs_le_sqrt_integral_sq P (hG.sub (memLp_const μG))
      have hStep4 : √(P[fun ω ↦ (G ω - μG) ^ 2]) = σG := by
        rw [← variance_eq_integral hG.aemeasurable]
      rw [h1]
      exact le_trans hStep1 (le_trans hStep2 (le_trans hStep3 hStep4.le))
    have hGauss_abs : |(∫ x : ℝ, |x| ∂gaussianReal μG vG) - (|μG|)| ≤ σG := by
      let Q := gaussianReal μG vG
      have hQ_int : (∫ x : ℝ, x ∂Q) = μG := integral_id_gaussianReal
      have h_low : |μG| ≤ ∫ x : ℝ, |x| ∂Q := by
        rw [← hQ_int]
        exact abs_integral_le_integral_abs
      have h_up : (∫ x : ℝ, |x| ∂Q) - (|μG|) ≤ σG := by
        have hQabs : Integrable (fun x : ℝ ↦ |x|) Q :=
          (memLp_id_gaussianReal 2).abs.integrable one_le_two
        have hQsubAbs : Integrable (fun x : ℝ ↦ |x - μG|) Q :=
          ((memLp_id_gaussianReal 2).sub (memLp_const μG)).abs.integrable one_le_two
        have h1 : (∫ x : ℝ, |x| ∂Q) - (|μG|) = ∫ x : ℝ, (|x| - (|μG|)) ∂Q := by
          rw [integral_sub hQabs (integrable_const (|μG|)),
            integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        rw [h1]
        calc
          ∫ x : ℝ, (|x| - (|μG|)) ∂Q
            ≤ ∫ x : ℝ, |x - μG| ∂Q := by
              refine integral_mono (hQabs.sub (integrable_const _)) hQsubAbs
                fun x ↦ le_trans (le_abs_self _) (abs_abs_sub_abs_le_abs_sub x μG)
          _ ≤ √(∫ x : ℝ, (x - μG) ^ 2 ∂Q) :=
              integral_abs_le_sqrt_integral_sq Q ((memLp_id_gaussianReal 2).sub (memLp_const μG))
          _ = σG := by
              have hv_eq : (∫ x : ℝ, (x - μG) ^ 2 ∂Q) = Var[id; Q] := by
                have h := (variance_eq_integral (aemeasurable_id : AEMeasurable id Q)).symm
                simpa only [id_eq, hQ_int] using h
              rw [hv_eq, variance_id_gaussianReal, hvG_coe]
      exact abs_sub_le_iff.mpr ⟨h_up, by linarith⟩
    calc
      |P[fun ω ↦ |G ω|] - ∫ x : ℝ, |x| ∂gaussianReal μG vG|
        ≤ |P[fun ω ↦ |G ω|] - (|μG|)| + |(|μG|) - ∫ x : ℝ, |x| ∂gaussianReal μG vG| :=
          abs_sub_le _ _ _
      _ = |P[fun ω ↦ |G ω|] - (|μG|)| + |(∫ x : ℝ, |x| ∂gaussianReal μG vG) - (|μG|)| := by
          rw [abs_sub_comm (|μG|) _]
      _ ≤ σG + σG := add_le_add hG_abs hGauss_abs
      _ = 2 * σG := by ring
      _ ≤ 2 * √(P[fun ω ↦ (G ω - Z ω) ^ 2]) := by gcongr
  · set σZ : ℝ := √(v : ℝ)
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hσZ_pos : 0 < σZ := Real.sqrt_pos.mpr hv_pos
    have hσZ_sq : σZ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
    let ZG : Ω → ℝ := fun ω ↦ μG + (σG / σZ) * (Z ω - m)
    have hZG_law : HasLaw ZG (gaussianReal μG vG) P := by
      have h1 := gaussianReal_const_add
        (gaussianReal_const_mul (gaussianReal_sub_const hZ m) (σG / σZ)) μG
      have hmean : σG / σZ * (m - m) + μG = μG := by ring
      have hvar : NNReal.mk ((σG / σZ) ^ 2) (sq_nonneg _) * v = vG := by
        ext
        rw [NNReal.coe_mul, NNReal.coe_mk, hvG_coe, ← hσG_sq, ← hσZ_sq]
        field_simp [hσZ_pos.ne']
      rw [hmean, hvar] at h1
      exact h1
    have hZG2 : MemLp ZG 2 P := hZG_law.memLp (memLp_id_gaussianReal 2)
    have hZG_int : P[fun ω ↦ |ZG ω|] = ∫ x : ℝ, |x| ∂gaussianReal μG vG := by
      rw [← hZG_law.map_eq, integral_map hZG_law.aemeasurable (by fun_prop)]
    have hG_ZG_le : |P[fun ω ↦ |G ω|] - P[fun ω ↦ |ZG ω|]| ≤
        √(P[fun ω ↦ (G ω - ZG ω) ^ 2]) := by
      have hGabs : Integrable (fun ω ↦ |G ω|) P := hG.abs.integrable one_le_two
      have hZGabs : Integrable (fun ω ↦ |ZG ω|) P := hZG2.abs.integrable one_le_two
      have hGZGabs : Integrable (fun ω ↦ |G ω - ZG ω|) P :=
        (hG.sub hZG2).abs.integrable one_le_two
      have h1 : |P[fun ω ↦ |G ω|] - P[fun ω ↦ |ZG ω|]| =
          |P[fun ω ↦ |G ω| - |ZG ω|]| := by
        rw [integral_sub hGabs hZGabs]
      have hStep1 : |P[fun ω ↦ |G ω| - |ZG ω|]| ≤ P[fun ω ↦ |(|G ω| - |ZG ω|)|] := by
        simpa only [Real.norm_eq_abs] using
          (abs_integral_le_integral_abs (f := fun ω ↦ |G ω| - |ZG ω|) (μ := P))
      have hStep2 : P[fun ω ↦ |(|G ω| - |ZG ω|)|] ≤ P[fun ω ↦ |G ω - ZG ω|] :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          hGZGabs (ae_of_all _ fun ω ↦ abs_abs_sub_abs_le_abs_sub (G ω) (ZG ω))
      have hStep3 : P[fun ω ↦ |G ω - ZG ω|] ≤ √(P[fun ω ↦ (G ω - ZG ω) ^ 2]) :=
        integral_abs_le_sqrt_integral_sq P (hG.sub hZG2)
      rw [h1]
      exact le_trans hStep1 (le_trans hStep2 hStep3)
    have hZ_ZG_sq : P[fun ω ↦ (Z ω - ZG ω) ^ 2] = (μG - m) ^ 2 + (σG - σZ) ^ 2 := by
      have hZc : MemLp (fun ω ↦ Z ω - m) 2 P := hZ2.sub (memLp_const m)
      have hexp : (fun ω ↦ (Z ω - ZG ω) ^ 2) =
          fun ω ↦ (m - μG) ^ 2 + 2 * (m - μG) * (1 - σG / σZ) * (Z ω - m) +
            (1 - σG / σZ) ^ 2 * (Z ω - m) ^ 2 := by
        ext ω
        simp only [ZG]
        ring
      have hLin : P[fun ω ↦ 2 * (m - μG) * (1 - σG / σZ) * (Z ω - m)] = 0 := by
        rw [integral_const_mul,
          integral_sub (hZ2.integrable one_le_two) (integrable_const m),
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          hZ_mean, sub_self, mul_zero]
      have hSq : P[fun ω ↦ (Z ω - m) ^ 2] = σZ ^ 2 := by
        have hv_eq : P[fun ω ↦ (Z ω - m) ^ 2] = Var[Z; P] := by
          simpa only [hZ_mean] using (variance_eq_integral hZ2.aemeasurable).symm
        rw [hv_eq, hZ_var, hσZ_sq]
      have hZc1 : Integrable (fun ω ↦ 2 * (m - μG) * (1 - σG / σZ) * (Z ω - m)) P :=
        (hZc.integrable one_le_two).const_mul _
      have hZc01 : Integrable
          (fun ω ↦ (m - μG) ^ 2 + 2 * (m - μG) * (1 - σG / σZ) * (Z ω - m)) P :=
        (integrable_const _).add hZc1
      have hZc2 : Integrable (fun ω ↦ (1 - σG / σZ) ^ 2 * (Z ω - m) ^ 2) P :=
        hZc.integrable_sq.const_mul _
      rw [hexp, integral_add hZc01 hZc2,
        integral_add (integrable_const _) hZc1,
        hLin, add_zero, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, integral_const_mul, hSq]
      field_simp [hσZ_pos.ne']
      ring
    have hZ_ZG_le : P[fun ω ↦ (Z ω - ZG ω) ^ 2] ≤ P[fun ω ↦ (G ω - Z ω) ^ 2] := by
      have hcov : cov[G, Z; P] ≤ σG * σZ := by
        have hcs := abs_covariance_le_sqrt_mul_sqrt P hG hZ2
        rw [hZ_var] at hcs
        exact le_trans (le_abs_self _) hcs
      rw [hZ_ZG_sq, hGZ_decomp, hZ_var, ← hσG_sq, ← hσZ_sq]
      linarith
    have hMink : √(P[fun ω ↦ (G ω - ZG ω) ^ 2]) ≤
        √(P[fun ω ↦ (G ω - Z ω) ^ 2]) + √(P[fun ω ↦ (Z ω - ZG ω) ^ 2]) := by
      set A := √(P[fun ω ↦ (G ω - Z ω) ^ 2])
      set B := √(P[fun ω ↦ (Z ω - ZG ω) ^ 2])
      have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
      have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
      have hA_sq : A ^ 2 = P[fun ω ↦ (G ω - Z ω) ^ 2] :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hB_sq : B ^ 2 = P[fun ω ↦ (Z ω - ZG ω) ^ 2] :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hCS : P[fun ω ↦ (G ω - Z ω) * (Z ω - ZG ω)] ≤ A * B := by
        have hcs := abs_integral_mul_le_sqrt_mul_sqrt P hGZ2 (hZ2.sub hZG2)
        exact le_trans (le_abs_self _) hcs
      have hsq : P[fun ω ↦ (G ω - ZG ω) ^ 2] ≤ (A + B) ^ 2 := by
        have hexp : (fun ω ↦ (G ω - ZG ω) ^ 2) =
            fun ω ↦ (G ω - Z ω) ^ 2 + 2 * ((G ω - Z ω) * (Z ω - ZG ω)) + (Z ω - ZG ω) ^ 2 := by
          ext ω
          ring
        have hInt1 : Integrable (fun ω ↦ (G ω - Z ω) ^ 2) P := hGZ2.integrable_sq
        have hInt2 : Integrable (fun ω ↦ 2 * ((G ω - Z ω) * (Z ω - ZG ω))) P :=
          (hGZ2.integrable_mul (hZ2.sub hZG2)).const_mul 2
        have hInt12 : Integrable
            (fun ω ↦ (G ω - Z ω) ^ 2 + 2 * ((G ω - Z ω) * (Z ω - ZG ω))) P :=
          hInt1.add hInt2
        have hInt3 : Integrable (fun ω ↦ (Z ω - ZG ω) ^ 2) P := (hZ2.sub hZG2).integrable_sq
        rw [hexp, integral_add hInt12 hInt3, integral_add hInt1 hInt2,
          integral_const_mul, ← hA_sq, ← hB_sq]
        linarith
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg hA_nn hB_nn, hsq⟩
    calc
      |P[fun ω ↦ |G ω|] - ∫ x : ℝ, |x| ∂gaussianReal μG vG|
        = |P[fun ω ↦ |G ω|] - P[fun ω ↦ |ZG ω|]| := by rw [hZG_int]
      _ ≤ √(P[fun ω ↦ (G ω - ZG ω) ^ 2]) := hG_ZG_le
      _ ≤ √(P[fun ω ↦ (G ω - Z ω) ^ 2]) + √(P[fun ω ↦ (Z ω - ZG ω) ^ 2]) := hMink
      _ ≤ √(P[fun ω ↦ (G ω - Z ω) ^ 2]) + √(P[fun ω ↦ (G ω - Z ω) ^ 2]) := by
          gcongr
      _ = 2 * √(P[fun ω ↦ (G ω - Z ω) ^ 2]) := by ring

/-- Asymptotic Gaussian expectation matching for `|G_B|` from an `o(B^(-1/2))` `L²`-coupling to
Gaussian random variables `Z_B ~ 𝒩(m_B, v_B)`. -/
theorem isLittleO_abs_integral_sub_gaussian_of_coupling
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (G Z : (B : ℕ) → Ω B → ℝ) (m : ℕ → ℝ) (v : ℕ → ℝ≥0)
    (hG : ∀ B, MemLp (G B) 2 (P B))
    (hZ : ∀ B, HasLaw (Z B) (gaussianReal (m B) (v B)) (P B))
    (hCoupling : (fun B : ℕ ↦ √((P B)[fun ω ↦ (G B ω - Z B ω) ^ 2])) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ)))) :
    (fun B : ℕ ↦
        (P B)[fun ω ↦ |G B ω|] -
          ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hO : (fun B : ℕ ↦
      (P B)[fun ω ↦ |G B ω|] -
        ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) =O[atTop]
      (fun B : ℕ ↦ √((P B)[fun ω ↦ (G B ω - Z B ω) ^ 2])) := by
    refine isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards with B
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact abs_integral_sub_gaussian_le_of_coupling (P B) (hG B) (hZ B)
  exact hO.trans_isLittleO hCoupling

/-- Asymptotic conditional variance of the absolute relative plateau statistic
`|(S_R - S_B) / S_B|` under an `o(B^(-1/2))` `L²`-Gaussian coupling `Z_B ~ 𝒩(m_B, v_B)` to
`(S_R - S_B) / S_B`. -/
theorem variance_abs_relDiff_isEquivalent_of_coupling
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ)
    (Z : (B : ℕ) → Ω B → ℝ) (m : ℕ → ℝ) (vG : ℕ → ℝ≥0)
    {S_inf c γ v sf δ : ℝ} (hS : S_inf ≠ 0) (hγ : 1 / 2 < γ) (hv : 0 < v) (hsf : 1 < sf)
    (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : (fun B : ℕ ↦ (P B)[S_B B] - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hμR : (fun B : ℕ ↦ (P B)[S_R B] - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hZ : ∀ B, HasLaw (Z B) (gaussianReal (m B) (vG B)) (P B))
    (hCoupling : (fun B : ℕ ↦
        √((P B)[fun ω ↦ (relDiff (S_B B ω) (S_R B ω) - Z B ω) ^ 2])) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ)))) :
    (fun B : ℕ ↦ Var[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|; P B]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hG2 : ∀ B, MemLp (fun ω ↦ relDiff (S_B B ω) (S_R B ω)) 2 (P B) := fun B ↦
    memLp_relDiff_of_lb (P B) hδ (hLB B)
      ((hB4 B).mono_exponent (by norm_num)) ((hR4 B).mono_exponent (by norm_num))
  have hGauss := isLittleO_abs_integral_sub_gaussian_of_coupling P
    (fun B ω ↦ relDiff (S_B B ω) (S_R B ω)) Z m vG hG2 hZ hCoupling
  exact variance_abs_relDiff_isEquivalent P S_B S_R R hS hγ hv hsf hδ hLB hB4 hR4
    hμB hμR hR hScale hm4B hm4R hGauss

/-- Power-law trajectory specialization of the asymptotic conditional variance under `o(B^(-1/2))`
`L²`-Gaussian coupling. -/
theorem variance_abs_relDiff_isEquivalent_of_powerLaw_of_coupling
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ)
    (μ : ℝ → ℝ) (Z : (B : ℕ) → Ω B → ℝ) (m : ℕ → ℝ) (vG : ℕ → ℝ≥0)
    {S_inf c γ v sf δ : ℝ} (hTail : HasPowerLawTail μ S_inf c γ)
    (hS : S_inf ≠ 0) (hγ : 1 / 2 < γ) (hv : 0 < v) (hsf : 1 < sf) (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB_eq : ∀ B : ℕ, (P B)[S_B B] = μ (B : ℝ))
    (hμR_eq : ∀ B : ℕ, (P B)[S_R B] = μ (R B : ℝ))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hZ : ∀ B, HasLaw (Z B) (gaussianReal (m B) (vG B)) (P B))
    (hCoupling : (fun B : ℕ ↦
        √((P B)[fun ω ↦ (relDiff (S_B B ω) (S_R B ω) - Z B ω) ^ 2])) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ)))) :
    (fun B : ℕ ↦ Var[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|; P B]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hG2 : ∀ B, MemLp (fun ω ↦ relDiff (S_B B ω) (S_R B ω)) 2 (P B) := fun B ↦
    memLp_relDiff_of_lb (P B) hδ (hLB B)
      ((hB4 B).mono_exponent (by norm_num)) ((hR4 B).mono_exponent (by norm_num))
  have hGauss := isLittleO_abs_integral_sub_gaussian_of_coupling P
    (fun B ω ↦ relDiff (S_B B ω) (S_R B ω)) Z m vG hG2 hZ hCoupling
  exact variance_abs_relDiff_isEquivalent_of_powerLaw P S_B S_R R μ hTail hS hγ hv hsf
    hδ hLB hB4 hR4 hμB_eq hμR_eq hR hScale hm4B hm4R hGauss

/-! ### Canonical distributional convergence (`TendstoInDistribution`) sufficient condition -/

private theorem abs_sub_min_abs_bounds {M : ℝ} (hM : 0 < M) (x : ℝ) :
    0 ≤ |x| - min |x| M ∧ |x| - min |x| M ≤ x ^ 2 / M := by
  refine ⟨sub_nonneg.mpr (min_le_left |x| M), ?_⟩
  rcases le_or_gt |x| M with hx | hx
  · rw [min_eq_left hx, sub_self]
    exact div_nonneg (sq_nonneg x) hM.le
  · rw [min_eq_right hx.le]
    have h1 : |x| - M ≤ |x| := by linarith
    have h2 : |x| ≤ x ^ 2 / M := by
      rw [le_div_iff₀ hM, ← sq_abs]
      nlinarith [abs_nonneg x]
    exact h1.trans h2

/-- Uniform `L²`-boundedness promotes convergence in distribution (`TendstoInDistribution`) to
convergence of expected absolute values `𝔼[|X_B|] → 𝔼[|Z|]`. -/
theorem tendsto_integral_abs_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (X : (B : ℕ) → Ω B → ℝ) (Z : Ω' → ℝ) {C2 : ℝ}
    (hDist : TendstoInDistribution X atTop Z P P')
    (hX2 : ∀ᶠ B in atTop, MemLp (X B) 2 (P B) ∧ (P B)[fun ω ↦ X B ω ^ 2] ≤ C2)
    (hZ2 : MemLp Z 2 P') :
    Tendsto (fun B : ℕ ↦ (P B)[fun ω ↦ |X B ω|]) atTop (nhds (P'[fun ω' ↦ |Z ω'|])) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := max (max C2 (P'[fun ω' ↦ Z ω' ^ 2])) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hC2_le : C2 ≤ K := (le_max_left C2 _).trans (le_max_left _ 1)
  have hZ2_le : P'[fun ω' ↦ Z ω' ^ 2] ≤ K := (le_max_right C2 _).trans (le_max_left _ 1)
  let M : ℝ := 4 * K / ε
  have hM_pos : 0 < M := by positivity
  have hKM : K / M = ε / 4 := by
    simp only [M]
    field_simp [hK_pos.ne', hε.ne']
  let fM : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ min |x| M)
      (continuous_abs.min continuous_const) M fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg x) hM_pos.le)]
        exact min_le_right |x| M
  have hfM_tendsto : Tendsto (fun B : ℕ ↦ ∫ ω, fM (X B ω) ∂(P B)) atTop
      (nhds (∫ ω', fM (Z ω') ∂P')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hDist.forall_aemeasurable
      hDist.aemeasurable_limit).mp hDist fM
  have hfM_ev := (Metric.tendsto_nhds.mp hfM_tendsto) (ε / 2) (half_pos hε)
  have hZ_tail : |P'[fun ω' ↦ |Z ω'|] - ∫ ω', fM (Z ω') ∂P'| ≤ ε / 4 := by
    have hIntAbsZ : Integrable (fun ω' ↦ |Z ω'|) P' := hZ2.abs.integrable one_le_two
    have hM_norm : ‖fM‖ ≤ M := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM_pos.le _
    have hIntMinZ : Integrable (fun ω' ↦ fM (Z ω')) P' :=
      Integrable.of_bound
        (fM.continuous.comp_aestronglyMeasurable hDist.aemeasurable_limit.aestronglyMeasurable) M
        (Eventually.of_forall fun ω' ↦ (fM.norm_coe_le_norm (Z ω')).trans hM_norm)
    rw [← integral_sub hIntAbsZ hIntMinZ]
    have hnonneg : 0 ≤ P'[fun ω' ↦ |Z ω'| - fM (Z ω')] :=
      integral_nonneg fun ω' ↦ (abs_sub_min_abs_bounds hM_pos (Z ω')).1
    rw [abs_of_nonneg hnonneg]
    calc
      P'[fun ω' ↦ |Z ω'| - fM (Z ω')]
        ≤ P'[fun ω' ↦ Z ω' ^ 2 / M] := by
          refine integral_mono (hIntAbsZ.sub hIntMinZ) (hZ2.integrable_sq.div_const M) fun ω' ↦ ?_
          exact (abs_sub_min_abs_bounds hM_pos (Z ω')).2
      _ = P'[fun ω' ↦ Z ω' ^ 2] / M := integral_div M _
      _ ≤ K / M := div_le_div_of_nonneg_right hZ2_le hM_pos.le
      _ = ε / 4 := hKM
  filter_upwards [hX2, hfM_ev] with B ⟨hXB_mem, hXB_sq⟩ hB_mid
  rw [Real.dist_eq] at hB_mid ⊢
  have hB_tail : |(P B)[fun ω ↦ |X B ω|] - ∫ ω, fM (X B ω) ∂(P B)| ≤ ε / 4 := by
    have hIntAbsB : Integrable (fun ω ↦ |X B ω|) (P B) := hXB_mem.abs.integrable one_le_two
    have hM_norm : ‖fM‖ ≤ M := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM_pos.le _
    have hIntMinB : Integrable (fun ω ↦ fM (X B ω)) (P B) :=
      Integrable.of_bound
        (fM.continuous.comp_aestronglyMeasurable
          (hDist.forall_aemeasurable B).aestronglyMeasurable) M
        (Eventually.of_forall fun ω ↦ (fM.norm_coe_le_norm (X B ω)).trans hM_norm)
    rw [← integral_sub hIntAbsB hIntMinB]
    have hnonneg : 0 ≤ (P B)[fun ω ↦ |X B ω| - fM (X B ω)] :=
      integral_nonneg fun ω ↦ (abs_sub_min_abs_bounds hM_pos (X B ω)).1
    rw [abs_of_nonneg hnonneg]
    calc
      (P B)[fun ω ↦ |X B ω| - fM (X B ω)]
        ≤ (P B)[fun ω ↦ X B ω ^ 2 / M] := by
          refine integral_mono (hIntAbsB.sub hIntMinB) (hXB_mem.integrable_sq.div_const M)
            fun ω ↦ ?_
          exact (abs_sub_min_abs_bounds hM_pos (X B ω)).2
      _ = (P B)[fun ω ↦ X B ω ^ 2] / M := integral_div M _
      _ ≤ C2 / M := div_le_div_of_nonneg_right hXB_sq hM_pos.le
      _ ≤ K / M := div_le_div_of_nonneg_right hC2_le hM_pos.le
      _ = ε / 4 := hKM
  have htri1 := abs_sub_le ((P B)[fun ω ↦ |X B ω|]) (∫ ω, fM (X B ω) ∂(P B))
    (P'[fun ω' ↦ |Z ω'|])
  have htri2 := abs_sub_le (∫ ω, fM (X B ω) ∂(P B)) (∫ ω', fM (Z ω') ∂P')
    (P'[fun ω' ↦ |Z ω'|])
  rw [abs_sub_comm (∫ ω', fM (Z ω') ∂P') (P'[fun ω' ↦ |Z ω'|])] at htri2
  linarith

/-- Asymptotic `o(B^(-1/2))` Gaussian expectation matching for `|G_B|` deduced solely from
canonical convergence in distribution (`TendstoInDistribution`) of the standardized sequence
`(G_B - 𝔼[G_B]) / √Var[G_B]` to `𝒩(0, 1)`. -/
theorem isLittleO_abs_integral_sub_gaussian_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (G : (B : ℕ) → Ω B → ℝ) (Z : Ω' → ℝ)
    (hG : ∀ B, MemLp (G B) 2 (P B))
    (hVar_pos : ∀ᶠ B in atTop, 0 < Var[G B; P B])
    (hVar_O : (fun B : ℕ ↦ Var[G B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hMean_o : (fun B : ℕ ↦ (P B)[G B]) =o[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hDist : TendstoInDistribution
      (fun B ω ↦ (G B ω - (P B)[G B]) / √Var[G B; P B]) atTop Z P P') :
    (fun B : ℕ ↦
        (P B)[fun ω ↦ |G B ω|] -
          ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let X : (B : ℕ) → Ω B → ℝ := fun B ω ↦ (G B ω - (P B)[G B]) / √Var[G B; P B]
  have hX2 : ∀ᶠ B in atTop, MemLp (X B) 2 (P B) ∧ (P B)[fun ω ↦ X B ω ^ 2] ≤ 1 := by
    filter_upwards [hVar_pos] with B hVB
    have hσ_pos : 0 < √Var[G B; P B] := Real.sqrt_pos.mpr hVB
    have hXc : MemLp (fun ω ↦ ((√Var[G B; P B])⁻¹) * (G B ω - (P B)[G B])) 2 (P B) :=
      ((hG B).sub (memLp_const _)).const_mul _
    have hX_mem : MemLp (X B) 2 (P B) := by
      simpa only [X, div_eq_inv_mul] using hXc
    refine ⟨hX_mem, ?_⟩
    have hsq_eq : (fun ω ↦ X B ω ^ 2) =
        fun ω ↦ (G B ω - (P B)[G B]) ^ 2 / Var[G B; P B] := by
      ext ω
      simp only [X, div_pow, Real.sq_sqrt hVB.le]
    rw [hsq_eq, integral_div, ← variance_eq_integral (hG B).aemeasurable, div_self hVB.ne']
  have hZ2 : MemLp Z 2 P' := hZ.memLp (memLp_id_gaussianReal 2)
  have hZ_abs : P'[fun ω' ↦ |Z ω'|] = √(2 / π) := by
    have hmap : P'[fun ω' ↦ |Z ω'|] = ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
      rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]
    rw [hmap, integral_abs_gaussianReal_zero 1]
    simp
  have hX_abs_lim : Tendsto (fun B : ℕ ↦ (P B)[fun ω ↦ |X B ω|]) atTop (nhds √(2 / π)) := by
    rw [← hZ_abs]
    exact tendsto_integral_abs_of_tendstoInDistribution P P' X Z hDist hX2 hZ2
  have hX_diff_o : (fun B : ℕ ↦ (P B)[fun ω ↦ |X B ω|] - √(2 / π)) =o[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hX_abs_lim.sub_const √(2 / π))
  have hStd_O : (fun B : ℕ ↦ √Var[G B; P B]) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    obtain ⟨CV, hCV, hCV_ev⟩ := hVar_O.exists_pos
    rw [isBigOWith_iff] at hCV_ev
    refine isBigO_iff.mpr ⟨√CV, ?_⟩
    filter_upwards [hCV_ev, eventually_ge_atTop 1] with B hBv hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    rw [Real.norm_of_nonneg (variance_nonneg _ _),
      Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)] at hBv
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le]
    calc
      √Var[G B; P B] ≤ √(CV * (B : ℝ)⁻¹) := Real.sqrt_le_sqrt hBv
      _ = √CV * (B : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul hCV.le, Real.sqrt_inv, Real.sqrt_eq_rpow (B : ℝ),
          Real.rpow_neg hB_pos.le]
  have hProd_o : (fun B : ℕ ↦
      √Var[G B; P B] * |(P B)[fun ω ↦ |X B ω|] - √(2 / π)|) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa only [mul_one] using hStd_O.mul_isLittleO hX_diff_o.abs_left
  have hRhs_o : (fun B : ℕ ↦
      2 * |(P B)[G B]| +
        √Var[G B; P B] * |(P B)[fun ω ↦ |X B ω|] - √(2 / π)|) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (hMean_o.abs_left.const_mul_left 2).add hProd_o
  have hBound_ev : ∀ᶠ B in atTop,
      ‖(P B)[fun ω ↦ |G B ω|] -
          ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)‖ ≤
        ‖2 * |(P B)[G B]| +
          √Var[G B; P B] * |(P B)[fun ω ↦ |X B ω|] - √(2 / π)|‖ := by
    filter_upwards [hVar_pos] with B hVB
    set μG := (P B)[G B]
    set σG := √Var[G B; P B]
    have hσG_pos : 0 < σG := Real.sqrt_pos.mpr hVB
    have hXB_mem : MemLp (X B) 2 (P B) := by
      have hXc : MemLp (fun ω ↦ σG⁻¹ * (G B ω - μG)) 2 (P B) :=
        ((hG B).sub (memLp_const _)).const_mul _
      simpa only [X, div_eq_inv_mul] using hXc
    have hG_shift : |(P B)[fun ω ↦ |G B ω|] - σG * (P B)[fun ω ↦ |X B ω|]| ≤ |μG| := by
      have hIntG : Integrable (fun ω ↦ |G B ω|) (P B) := (hG B).abs.integrable one_le_two
      have hIntX : Integrable (fun ω ↦ σG * |X B ω|) (P B) :=
        (hXB_mem.abs.integrable one_le_two).const_mul σG
      rw [← integral_const_mul, ← integral_sub hIntG hIntX]
      have hStep1 : |(P B)[fun ω ↦ |G B ω| - σG * |X B ω|]| ≤
          (P B)[fun ω ↦ |(|G B ω| - σG * |X B ω|)|] := by
        simpa only [Real.norm_eq_abs] using
          (abs_integral_le_integral_abs (f := fun ω ↦ |G B ω| - σG * |X B ω|) (μ := P B))
      have hStep2 : (P B)[fun ω ↦ |(|G B ω| - σG * |X B ω|)|] ≤ (P B)[fun _ ↦ |μG|] := by
        refine integral_mono ((hIntG.sub hIntX).abs) (integrable_const |μG|) fun ω ↦ ?_
        have hdecomp : G B ω = μG + σG * X B ω := by
          simp only [X]
          field_simp [hσG_pos.ne']
          ring
        have hmul_abs : σG * |X B ω| = |σG * X B ω| := by
          rw [abs_mul, abs_of_pos hσG_pos]
        rw [hmul_abs]
        conv_lhs => rw [hdecomp]
        simpa only [add_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (μG + σG * X B ω)
          (σG * X B ω)
      have hStep3 : (P B)[fun _ ↦ |μG|] = |μG| := by simp
      exact (hStep1.trans hStep2).trans_eq hStep3
    have hZ_shift : |(∫ x : ℝ, |x| ∂gaussianReal μG (Var[G B; P B].toNNReal)) -
        √(2 / π) * σG| ≤ |μG| := by
      simpa only [σG, Real.coe_toNNReal _ (variance_nonneg _ _)] using
        abs_integral_abs_gaussianReal_sub_le μG (Var[G B; P B].toNNReal)
    have hmid : |σG * (P B)[fun ω ↦ |X B ω|] - √(2 / π) * σG| =
        σG * |(P B)[fun ω ↦ |X B ω|] - √(2 / π)| := by
      rw [show √(2 / π) * σG = σG * √(2 / π) by ring, ← mul_sub, abs_mul, abs_of_pos hσG_pos]
    have htri1 := abs_sub_le ((P B)[fun ω ↦ |G B ω|]) (σG * (P B)[fun ω ↦ |X B ω|])
      (∫ x : ℝ, |x| ∂gaussianReal μG (Var[G B; P B].toNNReal))
    have htri2 := abs_sub_le (σG * (P B)[fun ω ↦ |X B ω|]) (√(2 / π) * σG)
      (∫ x : ℝ, |x| ∂gaussianReal μG (Var[G B; P B].toNNReal))
    rw [abs_sub_comm (√(2 / π) * σG) _] at htri2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    linarith
  exact (isBigO_iff.mpr ⟨1, by simpa only [one_mul] using hBound_ev⟩).trans_isLittleO hRhs_o

/-- Asymptotic conditional variance of `|(S_R - S_B) / S_B|` under canonical distributional
convergence (`TendstoInDistribution`) of the standardized signed relative error
`((S_R - S_B) / S_B - 𝔼[(S_R - S_B) / S_B]) / √Var[(S_R - S_B) / S_B]` to `𝒩(0, 1)`. -/
theorem variance_abs_relDiff_isEquivalent_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ) (Z : Ω' → ℝ)
    {S_inf c γ v sf δ : ℝ} (hS : S_inf ≠ 0) (hγ : 1 / 2 < γ) (hv : 0 < v) (hsf : 1 < sf)
    (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : (fun B : ℕ ↦ (P B)[S_B B] - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hμR : (fun B : ℕ ↦ (P B)[S_R B] - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hDist : TendstoInDistribution
      (fun B ω ↦
        (relDiff (S_B B ω) (S_R B ω) - (P B)[fun ω' ↦ relDiff (S_B B ω') (S_R B ω')]) /
          √Var[fun ω' ↦ relDiff (S_B B ω') (S_R B ω'); P B])
      atTop Z P P') :
    (fun B : ℕ ↦ Var[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|; P B]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hγ_pos : 0 < γ := lt_trans (by norm_num) hγ
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  let G : (B : ℕ) → Ω B → ℝ := fun B ω ↦ relDiff (S_B B ω) (S_R B ω)
  have hG2 : ∀ B, MemLp (G B) 2 (P B) := fun B ↦
    memLp_relDiff_of_lb (P B) hδ (hLB B)
      ((hB4 B).mono_exponent (by norm_num)) ((hR4 B).mono_exponent (by norm_num))
  have hB_lim : Tendsto (fun B ↦ (P B)[S_B B]) atTop (nhds S_inf) :=
    tendsto_of_powerLawNat hγ_pos hμB
  have hR_lim : Tendsto (fun B ↦ (P B)[S_R B]) atTop (nhds S_inf) :=
    tendsto_of_powerLawNat hγ_pos hμR
  have hvarG_equiv : (fun B : ℕ ↦ Var[G B; P B]) ~[atTop]
      (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) :=
    variance_relDiff_isEquivalent P S_B S_R R hS hv hsf hδ hLB hB4 hR4
      hB_lim hR_lim hR hScale hm4B hm4R
  set C := (v / S_inf ^ 2) * (1 - sf⁻¹)
  have h_one_sub : 0 < 1 - sf⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsf)
  have hC_pos : 0 < C := by positivity
  have hVar_pos : ∀ᶠ B in atTop, 0 < Var[G B; P B] := by
    obtain ⟨φ, hφ, heq⟩ := isEquivalent_iff_exists_eq_mul.mp hvarG_equiv
    filter_upwards [heq, hφ.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with
      B hB hφB hB_pos
    simp only [Pi.mul_apply] at hB
    rw [hB]
    have hB_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    positivity
  have hVar_O : (fun B : ℕ ↦ Var[G B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    refine hvarG_equiv.isBigO.trans ?_
    have heq : (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) =
        fun B : ℕ ↦ C * (B : ℝ)⁻¹ := by
      ext B
      simp only [C]
      ring
    rw [heq]
    exact isBigO_const_mul_self C (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop
  obtain ⟨hVarB, hVarR⟩ := isBigO_var_of_scalingNat hsf_pos hR hScale
  have hMean_O := isBigO_integral_relDiff_of_powerLaw P S_B S_R hS hγ_pos hδ hLB hB4 hR4
    hμB hμR hVarB hVarR hm4B
  have hrpow_o : (fun B : ℕ ↦ (B : ℝ) ^ (-min γ 1)) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hexp : -min γ 1 < -(1 / 2 : ℝ) := neg_lt_neg (lt_min hγ (by norm_num))
    have hreal : (fun x : ℝ ↦ x ^ (-min γ 1)) =o[atTop] (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) := by
      refine (isLittleO_iff_tendsto' ?_).mpr ?_
      · filter_upwards [eventually_gt_atTop 0] with x hx hb
        exact False.elim ((Real.rpow_pos_of_pos hx _).ne' hb)
      · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hexp)).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [neg_sub, Real.rpow_sub hx]
    exact hreal.comp_tendsto tendsto_natCast_atTop_atTop
  have hMean_o := hMean_O.trans_isLittleO hrpow_o
  have hGauss := isLittleO_abs_integral_sub_gaussian_of_tendstoInDistribution P P' G Z hG2
    hVar_pos hVar_O hMean_o hZ hDist
  exact variance_abs_relDiff_isEquivalent P S_B S_R R hS hγ hv hsf hδ hLB hB4 hR4
    hμB hμR hR hScale hm4B hm4R hGauss

/-- Power-law trajectory specialization of the asymptotic conditional variance of
`|(S_R - S_B) / S_B|` under canonical distributional convergence (`TendstoInDistribution`) of the
standardized signed relative error to `𝒩(0, 1)`. -/
theorem variance_abs_relDiff_isEquivalent_of_powerLaw_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ)
    (μ : ℝ → ℝ) (Z : Ω' → ℝ)
    {S_inf c γ v sf δ : ℝ} (hTail : HasPowerLawTail μ S_inf c γ)
    (hS : S_inf ≠ 0) (hγ : 1 / 2 < γ) (hv : 0 < v) (hsf : 1 < sf) (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB_eq : ∀ B : ℕ, (P B)[S_B B] = μ (B : ℝ))
    (hμR_eq : ∀ B : ℕ, (P B)[S_R B] = μ (R B : ℝ))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hDist : TendstoInDistribution
      (fun B ω ↦
        (relDiff (S_B B ω) (S_R B ω) - (P B)[fun ω' ↦ relDiff (S_B B ω') (S_R B ω')]) /
          √Var[fun ω' ↦ relDiff (S_B B ω') (S_R B ω'); P B])
      atTop Z P P') :
    (fun B : ℕ ↦ Var[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|; P B]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  have hμB : (fun B : ℕ ↦ (P B)[S_B B] - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) := by
    simp_rw [hμB_eq]
    exact ((hasPowerLawTail_def μ S_inf c γ).mp hTail).comp_tendsto tendsto_natCast_atTop_atTop
  have hμR : (fun B : ℕ ↦ (P B)[S_R B] - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) := by
    simp_rw [hμR_eq]
    exact hasPowerLawTailNat_comp hTail hsf_pos hR
  exact variance_abs_relDiff_isEquivalent_of_tendstoInDistribution P P' S_B S_R R Z
    hS hγ hv hsf hδ hLB hB4 hR4 hμB hμR hR hScale hm4B hm4R hZ hDist

end Papers.arxiv_2606_03549

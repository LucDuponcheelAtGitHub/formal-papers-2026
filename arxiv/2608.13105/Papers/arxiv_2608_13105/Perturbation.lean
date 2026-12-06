module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbative BVP, Initial Speed Conditions, and Error Preliminaries (§3.2)

This module formalizes the first part of Section 3.2 of `arXiv:2608.13105v1`
(`Tomography.tex:440–554`):
- Boundary-value and uniqueness theory for `pinnedGreenOp`, `pertY1`, and `pertY2`.
- Power-series expansion `time_sq_expansion` of $T^2$, ODE comparison, and Erratum 1
  (`2 T₁ / L` vs `2 T₁ / T₀` in `Tomography.tex:501, 503`).
- Initial velocity expansion (`pert_initial_velocity_expansion`), determination of $T_1, T_2$, and
  arc-length integral formula (`pertT1_eq_arcLength_integral`).
- Taylor remainder and compactness bounds used by `PerturbationExpansion`.
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory Filter Topology

section PinnedGreenBVP

private lemma pinnedGreenOp_eq_split (S : ℝ → EuclideanSpace ℝ (Fin 2)) (hS : Continuous S)
    (χ : ℝ) :
    pinnedGreenOp S χ =
      χ • (∫ η in (0 : ℝ)..χ, S η) - (∫ η in (0 : ℝ)..χ, η • S η) -
        χ • ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η := by
  rw [pinnedGreenOp_apply]; congr 1
  have hsub : (fun η : ℝ ↦ (χ - η) • S η) = fun η ↦ χ • S η - η • S η :=
    funext fun η ↦ sub_smul χ η (S η)
  have h1 : IntervalIntegrable (fun η : ℝ ↦ χ • S η) volume 0 χ :=
    (hS.const_smul χ).intervalIntegrable 0 χ
  have h2 : IntervalIntegrable (fun η : ℝ ↦ η • S η) volume 0 χ :=
    (continuous_id'.smul hS).intervalIntegrable 0 χ
  rw [hsub, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_smul]

/-- First derivative of `pinnedGreenOp S` for continuous $S$ (`Tomography.tex:489–491`). -/
theorem pinnedGreenOp_hasDerivAt {S : ℝ → EuclideanSpace ℝ (Fin 2)} (hS : Continuous S)
    (χ : ℝ) :
    HasDerivAt (pinnedGreenOp S)
      ((∫ η in (0 : ℝ)..χ, S η) - ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η) χ := by
  rw [show pinnedGreenOp S = _ from funext (pinnedGreenOp_eq_split S hS)]
  have hd1 : HasDerivAt (fun t : ℝ ↦ ∫ η in (0 : ℝ)..t, S η) (S χ) χ :=
    intervalIntegral.integral_hasDerivAt_right (hS.intervalIntegrable 0 χ)
      hS.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt
  have hS2 : Continuous fun η : ℝ ↦ η • S η := continuous_id'.smul hS
  have hd2 : HasDerivAt (fun t : ℝ ↦ ∫ η in (0 : ℝ)..t, η • S η) (χ • S χ) χ :=
    intervalIntegral.integral_hasDerivAt_right (hS2.intervalIntegrable 0 χ)
      hS2.stronglyMeasurable.stronglyMeasurableAtFilter hS2.continuousAt
  have hd := (((hasDerivAt_id' χ).smul hd1).sub hd2).sub
    ((hasDerivAt_id' χ).smul_const (∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η))
  convert hd using 1; module

/-- Endpoint derivative `deriv (pinnedGreenOp S) 0 = pinnedGreenOpDerivZero S`. -/
theorem pinnedGreenOp_deriv_zero {S : ℝ → EuclideanSpace ℝ (Fin 2)} (hS : Continuous S) :
    deriv (pinnedGreenOp S) 0 = pinnedGreenOpDerivZero S := by
  simpa [pinnedGreenOpDerivZero_apply] using (pinnedGreenOp_hasDerivAt hS 0).deriv

/-- Second derivative `HasDerivAt` of `pinnedGreenOp S` (`Tomography.tex:486, 495`). -/
theorem pinnedGreenOp_hasSecondDerivAt {S : ℝ → EuclideanSpace ℝ (Fin 2)} (hS : Continuous S)
    (χ : ℝ) :
    HasDerivAt (deriv (pinnedGreenOp S)) (S χ) χ := by
  have hderiv : deriv (pinnedGreenOp S) = fun t : ℝ ↦
      (∫ η in (0 : ℝ)..t, S η) - ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η :=
    funext fun t ↦ (pinnedGreenOp_hasDerivAt hS t).deriv
  rw [hderiv]
  exact (intervalIntegral.integral_hasDerivAt_right (hS.intervalIntegrable 0 χ)
    hS.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt).sub_const _

/-- `pinnedGreenOp S` solves $\mathbf{y}''(\chi) = \mathbf{S}(\chi)$ pointwise. -/
theorem pinnedGreenOp_second_deriv {S : ℝ → EuclideanSpace ℝ (Fin 2)} (hS : Continuous S)
    (χ : ℝ) :
    deriv (deriv (pinnedGreenOp S)) χ = S χ :=
  (pinnedGreenOp_hasSecondDerivAt hS χ).deriv

/-- Green's-operator representation on $[0, 1]$ of any $C^2$ solution to
$\mathbf{y}''(\chi) = \mathbf{S}(\chi)$ with general boundary values $\mathbf{y}(0)$ and
$\mathbf{y}(1)$, together with its initial derivative. -/
theorem ode_bvp_repr {S y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hS : ContinuousOn S (Set.Icc 0 1))
    (hy_d1 : ∀ χ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ y χ)
    (hy_d2 : ∀ χ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (deriv y) (S χ) χ) :
    (∀ χ ∈ Set.Icc (0 : ℝ) 1, y χ = y 0 + χ • (y 1 - y 0) + pinnedGreenOp S χ) ∧
      deriv y 0 = (y 1 - y 0) + pinnedGreenOpDerivZero S := by
  have hcd : ContinuousOn (deriv y) (Set.Icc 0 1) := fun χ hχ ↦
    (hy_d2 χ hχ).continuousAt.continuousWithinAt
  have hrepr : ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      y χ = y 0 + χ • deriv y 0 + ∫ η in (0 : ℝ)..χ, (χ - η) • S η := fun χ hχ ↦ by
    have hsub : Set.uIcc (0 : ℝ) χ ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hχ.1]; exact Set.Icc_subset_Icc_right hχ.2
    have hF1 : ∫ t in (0 : ℝ)..χ, deriv y t = y χ - y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ (hy_d1 t (hsub ht)).hasDerivAt) (hcd.mono hsub).intervalIntegrable
    have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) χ,
        HasDerivAt (fun s ↦ (χ - s) • (deriv y s - deriv y 0))
          ((χ - t) • S t - (deriv y t - deriv y 0)) t := fun t ht ↦ by
      have hd := ((hasDerivAt_const t χ).sub (hasDerivAt_id' t)).smul
        ((hy_d2 t (hsub ht)).sub (hasDerivAt_const t (deriv y 0)))
      convert hd using 1; simp only [Pi.sub_apply, sub_zero]; module
    have hc1 : ContinuousOn (fun t ↦ (χ - t) • S t) (Set.uIcc 0 χ) :=
      ((continuousOn_const (c := χ)).sub continuousOn_id).smul (hS.mono hsub)
    have hc2 : ContinuousOn (fun t ↦ deriv y t - deriv y 0) (Set.uIcc 0 χ) :=
      (hcd.mono hsub).sub (continuousOn_const (c := deriv y 0))
    have hIbP := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
      (hc1.sub hc2).intervalIntegrable
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_sub (hcd.mono hsub).intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, hF1] at hIbP
    simp only [sub_self, zero_smul, smul_zero] at hIbP
    rw [← sub_eq_zero]
    rw [show y χ - (y 0 + χ • deriv y 0 + ∫ t in (0 : ℝ)..χ, (χ - t) • S t) =
        -((∫ t in (0 : ℝ)..χ, (χ - t) • S t) - (y χ - y 0 - χ • deriv y 0)) by module,
      hIbP, neg_zero]
  have h1 := hrepr 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul] at h1
  have hdy0 : deriv y 0 = (y 1 - y 0) + pinnedGreenOpDerivZero S := by
    rw [pinnedGreenOpDerivZero_apply]
    rw [← sub_eq_zero, show deriv y 0 - ((y 1 - y 0) + -∫ η in (0 : ℝ)..1, (1 - η) • S η) =
      (y 0 + deriv y 0 + ∫ η in (0 : ℝ)..1, (1 - η) • S η) - y 1 by module, ← h1, sub_self]
  refine ⟨fun χ hχ ↦ ?_, hdy0⟩
  rw [hrepr χ hχ, hdy0, pinnedGreenOp_apply, pinnedGreenOpDerivZero_apply]; module

/-- Uniqueness on $[0, 1]$ of a $C^2$ solution to $\mathbf{y}'' = \mathbf{S}$ with
$\mathbf{y}(0) = \mathbf{y}(1) = \mathbf{0}$, together with its initial derivative. -/
theorem pinnedGreenOp_unique {S y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hS : ContinuousOn S (Set.Icc 0 1)) (hy0 : y 0 = 0) (hy1 : y 1 = 0)
    (hy_d1 : ∀ χ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ y χ)
    (hy_d2 : ∀ χ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (deriv y) (S χ) χ) :
    (∀ χ ∈ Set.Icc (0 : ℝ) 1, y χ = pinnedGreenOp S χ) ∧
      deriv y 0 = pinnedGreenOpDerivZero S := by
  have h := ode_bvp_repr hS hy_d1 hy_d2
  simpa [hy0, hy1] using h

/-- First-order perturbative deflection `pertY1` solves the pinned order-$\epsilon$ BVP
(`Tomography.tex:486–491`). -/
theorem pertY1_bvp {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : Continuous F) (x_in τ : EuclideanSpace ℝ (Fin 2)) (L δU : ℝ) :
    pertY1 F x_in τ L δU 0 = 0 ∧ pertY1 F x_in τ L δU 1 = 0 ∧
      ∀ χ : ℝ, deriv (deriv (pertY1 F x_in τ L δU)) χ =
        (L ^ 2 / δU) • F (unperturbedChord x_in τ L χ) := by
  have hS : Continuous (pertY1Source F x_in τ L δU) := by
    simp only [pertY1Source_def, unperturbedChord_def]
    exact (hF.comp (continuous_const.add
      ((continuous_id'.const_mul L).smul continuous_const))).const_smul (L ^ 2 / δU)
  refine ⟨by rw [pertY1_apply, pinnedGreenOp_zero], by rw [pertY1_apply, pinnedGreenOp_one],
    fun χ ↦ ?_⟩
  rw [pertY1_def, pinnedGreenOp_second_deriv hS χ, pertY1Source_apply]

/-- Second-order perturbative deflection `pertY2` solves the pinned order-$\epsilon^2$ BVP
(`Tomography.tex:495–504`). -/
theorem pertY2_bvp {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 1 F) (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) :
    pertY2 F x_in τ L m δU 0 = 0 ∧ pertY2 F x_in τ L m δU 1 = 0 ∧
      ∀ χ : ℝ, deriv (deriv (pertY2 F x_in τ L m δU)) χ =
        pertY2Source F x_in τ L m δU χ := by
  have hDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hch : Continuous fun η : ℝ ↦ x_in + (L * η) • τ :=
    continuous_const.add ((continuous_id'.const_mul L).smul continuous_const)
  have hY1S : Continuous (pertY1Source F x_in τ L δU) := by
    simp only [pertY1Source_def, unperturbedChord_def]
    exact (hF.continuous.comp hch).const_smul (L ^ 2 / δU)
  have hY1 : Continuous (pertY1 F x_in τ L δU) := continuous_iff_continuousAt.mpr fun χ ↦ by
    rw [pertY1_def]; exact (pinnedGreenOp_hasDerivAt hY1S χ).continuousAt
  have hS : Continuous (pertY2Source F x_in τ L m δU) := by
    simp only [pertY2Source_def, unperturbedChord_def]
    exact (((hDF.comp hch).clm_apply hY1).add ((hF.continuous.comp hch).const_smul
      (2 * pertT1 F x_in τ L m δU / pertZeroOrderTime m δU L))).const_smul (L ^ 2 / δU)
  refine ⟨by rw [pertY2_apply, pinnedGreenOp_zero], by rw [pertY2_apply, pinnedGreenOp_one],
    fun χ ↦ ?_⟩
  rw [pertY2_def, pinnedGreenOp_second_deriv hS χ]

end PinnedGreenBVP

section TimeSqAndErratum1

/-- Exact expansion of $T(\epsilon)^2$ through order $\epsilon^3$ (`Tomography.tex:482`). -/
theorem time_sq_expansion {ε T₀ T₁ T₂ r : ℝ} (hε : 0 ≤ ε) :
    (Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * r)) ^ 2 =
      ε * T₀ ^ 2 + ε ^ 2 * (2 * T₀ * T₁) + ε ^ 3 * (T₁ ^ 2 + 2 * T₀ * T₂) +
        ε ^ 4 * (2 * T₀ * r + 2 * T₁ * T₂ + ε * (T₂ ^ 2 + 2 * T₁ * r) +
          2 * ε ^ 2 * T₂ * r + ε ^ 3 * r ^ 2) := by
  rw [mul_pow, Real.sq_sqrt hε]; ring

/-- `pertY2Source` matches the exact second-order ODE right-hand side in `Tomography.tex:495`. -/
theorem pertY2Source_eq_ode_rhs
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) {L m δU : ℝ}
    (hm : 0 < m) (hδU : 0 < δU) (hL : L ≠ 0) (η : ℝ) :
    m • pertY2Source F x_in τ L m δU η =
      (m * L ^ 2 / δU) •
          fderiv ℝ F (unperturbedChord x_in τ L η) (pertY1 F x_in τ L δU η) +
        (2 * L * Real.sqrt (m / δU) * pertT1 F x_in τ L m δU) •
          F (unperturbedChord x_in τ L η) := by
  have hsqrt_pos : 0 < Real.sqrt (m / δU) := Real.sqrt_pos.mpr (div_pos hm hδU)
  have hsq : Real.sqrt (m / δU) ^ 2 = m / δU := Real.sq_sqrt (div_pos hm hδU).le
  rw [pertY2Source_apply, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    pertZeroOrderTime_apply]
  congr 1
  · congr 1; ring
  · congr 1; field_simp [hm.ne', hδU.ne', hL, hsqrt_pos.ne']; rw [hsq]; field_simp [hδU.ne']

/-- **Erratum 1 counterexample (`Tomography.tex:501, 503`)**: for `m = 1, δU = 4, L = 1` and
constant unit-tangent force, the printed `2 * T₁ / L` factor in `Tomography.tex:501, 503` differs
from `2 * T₁ / T₀` (`Tomography.tex:495`). -/
theorem erratum_pertY2Source_coeff_counterexample :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ unitTangent 0
    let x_in : EuclideanSpace ℝ (Fin 2) := 0
    let τ : EuclideanSpace ℝ (Fin 2) := unitTangent 0
    let L : ℝ := 1; let m : ℝ := 1; let δU : ℝ := 4
    let T₁ := pertT1 F x_in τ L m δU
    let printedSource : ℝ → EuclideanSpace ℝ (Fin 2) := fun η ↦
      (L ^ 2 / δU) • (fderiv ℝ F (unperturbedChord x_in τ L η) (pertY1 F x_in τ L δU η) +
        (2 * T₁ / L) • F (unperturbedChord x_in τ L η))
    T₁ = -(1 / 16 : ℝ) ∧ 2 * T₁ / pertZeroOrderTime m δU L ≠ 2 * T₁ / L ∧
      pertY2Source F x_in τ L m δU 0 ≠ printedSource 0 ∧
      pertY2 F x_in τ L m δU (1 / 2) ≠ pinnedGreenOp printedSource (1 / 2) := by
  intro F x_in τ L m δU T₁ printedSource
  have hT₀ : pertZeroOrderTime m δU L = (1 / 2 : ℝ) := by
    rw [pertZeroOrderTime_apply, show m / δU = (1 / 2 : ℝ) ^ 2 by norm_num [m, δU],
      Real.sqrt_sq (by norm_num)]; norm_num [L]
  have hS1 : pertY1Source F x_in τ L δU = fun _ ↦ (1 / 4 : ℝ) • τ := by
    ext1 η; rw [pertY1Source_apply]; simp only [F, τ, L, δU]; norm_num
  have hT1_val : pertT1 F x_in τ L m δU = -(1 / 16 : ℝ) := by
    simp only [pertT1_apply, hT₀, hS1, pinnedGreenOpDerivZero_const, L, τ, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_unitTangent]; norm_num
  have hDF : ∀ x v, fderiv ℝ F x v = 0 := fun x v ↦ by
    rw [fderiv_const_apply (unitTangent 0), zero_apply]
  have hS2 : pertY2Source F x_in τ L m δU = fun _ ↦ (-(1 / 16 : ℝ)) • τ := by
    ext1 η; rw [pertY2Source_apply, hDF, zero_add, hT₀, hT1_val, smul_smul]
    simp only [F, τ, L, δU]; congr 1; norm_num
  have hSp : printedSource = fun _ ↦ (-(1 / 32 : ℝ)) • τ := by
    ext1 η
    simp only [printedSource, hDF, zero_add, show T₁ = -(1 / 16 : ℝ) from hT1_val, smul_smul,
      F, τ, L, δU]; congr 1; norm_num
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by
    have hn := norm_unitTangent 0
    rw [show unitTangent 0 = τ from rfl, h0, norm_zero] at hn; norm_num at hn
  refine ⟨hT1_val, ?_, ?_, ?_⟩
  · change 2 * pertT1 F x_in τ L m δU / pertZeroOrderTime m δU L ≠ 2 * pertT1 F x_in τ L m δU / L
    rw [hT₀, hT1_val]; norm_num [L]
  · rw [hS2, hSp]; intro heq; dsimp only at heq
    rcases smul_eq_zero.mp (by rw [sub_smul, heq, sub_self] :
        ((-(1 / 16 : ℝ)) - (-(1 / 32 : ℝ))) • τ = 0) with h0 | h0
    · norm_num at h0
    · exact hτ_ne h0
  · rw [pertY2_apply, hS2, hSp, pinnedGreenOp_const, pinnedGreenOp_const, smul_smul, smul_smul]
    intro heq
    rcases smul_eq_zero.mp (by rw [sub_smul, heq, sub_self] :
        ((((1 / 2 : ℝ) ^ 2 - 1 / 2) / 2 * -(1 / 16) -
          ((1 / 2 : ℝ) ^ 2 - 1 / 2) / 2 * -(1 / 32)) • τ) = 0) with h0 | h0
    · norm_num at h0
    · exact hτ_ne h0

end TimeSqAndErratum1

section InitialVelocityAndSpeedCond

/-- Exact expansion of the initial velocity $\mathbf{v}_{\mathrm{in}} = T^{-1} \mathbf{x}'(0)$
up to explicit $O(\epsilon^3)$ remainder (`Tomography.tex:508–513`). -/
theorem pert_initial_velocity_expansion
    {τ y1' y2' rx : EuclideanSpace ℝ (Fin 2)} {m δU L ε T₁ T₂ rT : ℝ}
    (hm : 0 < m) (hδU : 0 < δU) (hL : L ≠ 0) (hε : 0 < ε)
    (hT : Real.sqrt ε * (pertZeroOrderTime m δU L + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT) ≠ 0) :
    let v := Real.sqrt (δU / (m * ε))
    let T₀ := pertZeroOrderTime m δU L
    let T := Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT)
    let a := T₁ / T₀; let b := T₂ / T₀; let c := rT / T₀
    let d := 1 + ε * a + ε ^ 2 * b + ε ^ 3 * c
    let q := a * (2 * b - a ^ 2) - c + ε * (b * (b - a ^ 2) + a * c) + ε ^ 2 * (b - a ^ 2) * c
    let x'0 := L • τ + ε • y1' + ε ^ 2 • y2' + ε ^ 3 • rx
    let rem : EuclideanSpace ℝ (Fin 2) :=
      (1 / d) • (L⁻¹ • rx + q • (τ + (ε / L) • y1' + (ε ^ 2 / L) • y2')) +
        ((a ^ 2 - b) / L) • y1' + (-(a / L) + ε * ((a ^ 2 - b) / L)) • y2'
    T⁻¹ • x'0 =
      v • (τ + (ε / L) • y1' + (ε ^ 2 / L) • y2' - (ε * a) • τ -
          (ε ^ 2 * a / L) • y1' + (ε ^ 2 * (a ^ 2 - b)) • τ) +
        (v * ε ^ 3) • rem := by
  intro v T₀ T a b c d q x'0 rem
  have hT₀_ne : T₀ ≠ 0 := by
    simp only [T₀, pertZeroOrderTime_apply]
    exact mul_ne_zero hL (Real.sqrt_pos.mpr (div_pos hm hδU)).ne'
  have hsqrt_v : v * (Real.sqrt ε * T₀) = L := by
    simp only [v, T₀, pertZeroOrderTime_apply]
    have hs1 : Real.sqrt (δU / (m * ε)) * Real.sqrt ε = Real.sqrt (δU / m) := by
      rw [← Real.sqrt_mul (div_pos hδU (mul_pos hm hε)).le,
        show δU / (m * ε) * ε = δU / m by field_simp [hε.ne']]
    rw [← mul_assoc, hs1, mul_comm L _, ← mul_assoc,
      ← Real.sqrt_mul (div_pos hδU hm).le, div_mul_div_cancel₀ hm.ne',
      div_self hδU.ne', Real.sqrt_one, one_mul]
  have hd_ne : d ≠ 0 := fun hd0 ↦ hT <| by
    have hT_eq : Real.sqrt ε * (pertZeroOrderTime m δU L + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT) =
        Real.sqrt ε * T₀ * d := by simp only [T₀, d, a, b, c]; field_simp [hT₀_ne]
    rw [hT_eq, hd0, mul_zero]
  have hT_inv : T⁻¹ = (v / L) * d⁻¹ := by
    have hv_ne : v ≠ 0 := (Real.sqrt_pos.mpr (div_pos hδU (mul_pos hm hε))).ne'
    have hT0 : Real.sqrt ε * T₀ = L / v := (eq_div_iff hv_ne).mpr (by linarith [hsqrt_v])
    have hT_eq : T = (L / v) * d := by
      rw [← hT0]; simp only [T, d, a, b, c]; field_simp [hT₀_ne]
    rw [hT_eq, mul_inv, inv_div]
  have hinv_id : d⁻¹ = 1 - ε * a + ε ^ 2 * (a ^ 2 - b) + ε ^ 3 * (q / d) := by
    field_simp [hd_ne]; simp only [d, q]; ring
  rw [hT_inv]; simp only [x'0]
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    show (v / L) * d⁻¹ * L = v * d⁻¹ by field_simp [hL],
    show (v / L) * d⁻¹ * ε = v * (d⁻¹ * (ε / L)) by ring,
    show (v / L) * d⁻¹ * ε ^ 2 = v * (d⁻¹ * (ε ^ 2 / L)) by ring,
    show (v / L) * d⁻¹ * ε ^ 3 = (v * ε ^ 3) * ((1 / d) * L⁻¹) by simp only [one_div]; ring,
    show (v * d⁻¹) • τ = (v * (1 - ε * a + ε ^ 2 * (a ^ 2 - b) + ε ^ 3 * (q / d))) • τ by
      rw [hinv_id],
    show (v * (d⁻¹ * (ε / L))) • y1' =
        (v * ((1 - ε * a + ε ^ 2 * (a ^ 2 - b) + ε ^ 3 * (q / d)) * (ε / L))) • y1' by
      rw [hinv_id],
    show (v * (d⁻¹ * (ε ^ 2 / L))) • y2' =
        (v * ((1 - ε * a + ε ^ 2 * (a ^ 2 - b) + ε ^ 3 * (q / d)) * (ε ^ 2 / L))) • y2' by
      rw [hinv_id]]
  simp only [rem, add_smul, sub_smul, mul_smul, smul_add, smul_sub]; module

/-- Squared-norm expansion of a third-order perturbative vector polynomial in $\epsilon$. -/
theorem norm_sq_poly_expansion (w₀ w₁ w₂ rem : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ‖w₀ + ε • w₁ + ε ^ 2 • w₂ + ε ^ 3 • rem‖ ^ 2 =
      ‖w₀‖ ^ 2 + ε * (2 * ⟪w₀, w₁⟫_ℝ) + ε ^ 2 * (‖w₁‖ ^ 2 + 2 * ⟪w₀, w₂⟫_ℝ) +
        ε ^ 3 * (2 * ⟪w₁, w₂⟫_ℝ + 2 * ⟪w₀, rem⟫_ℝ +
          ε * (‖w₂‖ ^ 2 + 2 * ⟪w₁, rem⟫_ℝ) + ε ^ 2 * (2 * ⟪w₂, rem⟫_ℝ) + ε ^ 3 * ‖rem‖ ^ 2) := by
  set u := ε • w₁ + ε ^ 2 • w₂ + ε ^ 3 • rem
  have h0 : w₀ + ε • w₁ + ε ^ 2 • w₂ + ε ^ 3 • rem = w₀ + u := by simp only [u]; module
  rw [h0, norm_add_sq_real]
  simp only [u, inner_add_right, inner_smul_right, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma norm_sq_eq_inner_sq_add_inner_sq' {n τ x : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) :
    ‖x‖ ^ 2 = ⟪x, n⟫_ℝ ^ 2 + ⟪x, τ⟫_ℝ ^ 2 := by
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hin : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hnsq := (hsq n).symm.trans (by rw [hn, one_pow])
  have hτsq := (hsq τ).symm.trans (by rw [hτ, one_pow])
  have hnt' := (hin n τ).symm.trans hnt
  rw [hsq x, hin x n, hin x τ]
  have hdet : (n.ofLp 0 * τ.ofLp 1 - n.ofLp 1 * τ.ofLp 0) ^ 2 = 1 := by
    linear_combination (τ.ofLp 0 ^ 2 + τ.ofLp 1 ^ 2) * hnsq + hτsq -
      (n.ofLp 0 * τ.ofLp 0 + n.ofLp 1 * τ.ofLp 1) * hnt'
  linear_combination -(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * hdet +
    (x.ofLp 0 * n.ofLp 0 + x.ofLp 1 * n.ofLp 1) ^ 2 * hτsq +
    (x.ofLp 0 * τ.ofLp 0 + x.ofLp 1 * τ.ofLp 1) ^ 2 * hnsq -
    2 * (x.ofLp 0 * n.ofLp 0 + x.ofLp 1 * n.ofLp 1) *
      (x.ofLp 0 * τ.ofLp 0 + x.ofLp 1 * τ.ofLp 1) * hnt'

/-- Vanishing of the $O(\epsilon)$ term in $|\mathbf{v}_{\mathrm{in}}|^2 - v^2$ uniquely
determines $a = \langle \boldsymbol{\tau}, \mathbf{y}_1'(0) \rangle / L$ and $T_1 = T_0 a$
(`Tomography.tex:517–520`). -/
theorem pertT1_from_speed_cond {τ y1' : EuclideanSpace ℝ (Fin 2)} {L T₀ T₁ : ℝ}
    (hτ : ‖τ‖ = 1) (hL : L ≠ 0) :
    (⟪τ, L⁻¹ • y1' - (T₁ / T₀) • τ⟫_ℝ = 0 ↔ T₁ / T₀ = ⟪τ, y1'⟫_ℝ / L) ∧
      (T₀ ≠ 0 → ⟪τ, L⁻¹ • y1' - (T₁ / T₀) • τ⟫_ℝ = 0 → T₁ = (T₀ / L) * ⟪τ, y1'⟫_ℝ) := by
  have h1 : ⟪τ, L⁻¹ • y1' - (T₁ / T₀) • τ⟫_ℝ = L⁻¹ * ⟪τ, y1'⟫_ℝ - (T₁ / T₀) := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hτ,
      one_pow, mul_one]
  refine ⟨?_, fun hT₀ h0 ↦ ?_⟩
  · rw [h1, sub_eq_zero, eq_comm, div_eq_inv_mul (a := ⟪τ, y1'⟫_ℝ)]
  · have ha : T₁ / T₀ = ⟪τ, y1'⟫_ℝ / L := by
      rw [h1, sub_eq_zero, eq_comm] at h0; exact h0.trans (div_eq_inv_mul _ _).symm
    field_simp [hT₀, hL] at ha ⊢; linarith

/-- Arc-length integral formula for $T_1$ via change of variables $u = L \eta$
(`Tomography.tex:520–523`). -/
theorem pertT1_eq_arcLength_integral
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : Continuous F) (x_in τ : EuclideanSpace ℝ (Fin 2)) {L m δU : ℝ} (hL : L ≠ 0) :
    pertT1 F x_in τ L m δU =
      -(pertZeroOrderTime m δU L / (L * δU)) *
        ∫ u in (0 : ℝ)..L, (L - u) * ⟪F (x_in + u • τ), τ⟫_ℝ := by
  rw [pertT1_apply, pinnedGreenOpDerivZero_apply, inner_neg_right]
  have hch : Continuous fun η : ℝ ↦ x_in + (L * η) • τ :=
    continuous_const.add ((continuous_id'.const_mul L).smul continuous_const)
  have hint_src : IntervalIntegrable (fun η : ℝ ↦ (1 - η) • pertY1Source F x_in τ L δU η)
      volume 0 1 := by
    simp only [pertY1Source_def, unperturbedChord_def]
    exact ((continuous_const.sub continuous_id').smul
      ((hF.comp hch).const_smul (L ^ 2 / δU))).intervalIntegrable 0 1
  have hcomp := (innerSL ℝ τ).intervalIntegral_comp_comm hint_src
  change (pertZeroOrderTime m δU L / L) *
      (-(innerSL ℝ τ (∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • pertY1Source F x_in τ L δU η))) = _
  rw [← hcomp]
  have hin : (∫ η in (0 : ℝ)..(1 : ℝ),
      innerSL ℝ τ ((1 - η) • pertY1Source F x_in τ L δU η)) =
      (L ^ 2 / δU) * ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) * ⟪F (x_in + (L * η) • τ), τ⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    change ⟪τ, (1 - η) • pertY1Source F x_in τ L δU η⟫_ℝ = _
    simp only [pertY1Source_apply, unperturbedChord_apply, inner_smul_right, real_inner_comm τ]
    ring
  rw [hin]
  have hcov : (∫ u in (0 : ℝ)..L, (L - u) * ⟪F (x_in + u • τ), τ⟫_ℝ) =
      L ^ 2 * ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) * ⟪F (x_in + (L * η) • τ), τ⟫_ℝ := by
    have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ ↦ (L - u) * ⟪F (x_in + u • τ), τ⟫_ℝ) hL
    rw [mul_zero, mul_one] at hmul
    have h1 : (∫ η in (0 : ℝ)..(1 : ℝ), (L - L * η) * ⟪F (x_in + (L * η) • τ), τ⟫_ℝ) =
        L * ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) * ⟪F (x_in + (L * η) • τ), τ⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun η _ ↦ by ring
    rw [h1, smul_eq_mul] at hmul; field_simp [hL] at hmul ⊢; linarith
  rw [hcov]; field_simp [hL]

/-- The first-order transverse velocity correction $\mathbf{V}_1 = L^{-1} \mathbf{y}_1'(0) -
a \boldsymbol{\tau}$ is orthogonal to $\boldsymbol{\tau}$ and satisfies
$|\mathbf{V}_1|^2 = L^{-2} \langle \mathbf{y}_1'(0), \mathbf{n} \rangle^2$
(`Tomography.tex:528`). -/
theorem pert_V1_ortho_tangent {n τ y1' : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hL : L ≠ 0) :
    let a := ⟪τ, y1'⟫_ℝ / L
    let V₁ := L⁻¹ • y1' - a • τ
    ⟪τ, V₁⟫_ℝ = 0 ∧ ‖V₁‖ ^ 2 = L⁻¹ ^ 2 * ⟪y1', n⟫_ℝ ^ 2 := by
  intro a V₁
  have horth : ⟪τ, V₁⟫_ℝ = 0 := by
    simp only [V₁, a, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hτ,
      one_pow, mul_one]; field_simp [hL]; ring
  refine ⟨horth, ?_⟩
  have hVτ : ⟪V₁, τ⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [norm_sq_eq_inner_sq_add_inner_sq' hn hτ hnt, hVτ, zero_pow two_ne_zero, add_zero]
  have hVn : ⟪V₁, n⟫_ℝ = L⁻¹ * ⟪y1', n⟫_ℝ := by
    dsimp only [V₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      show ⟪τ, n⟫_ℝ = ⟪n, τ⟫_ℝ from real_inner_comm _ _, hnt, mul_zero, sub_zero]
  rw [hVn, mul_pow]

/-- Vanishing of the $O(\epsilon^2)$ term in $|\mathbf{v}_{\mathrm{in}}|^2 - v^2$ uniquely
determines $b = \langle \boldsymbol{\tau}, \mathbf{y}_2'(0) \rangle / L + |\mathbf{V}_1|^2 / 2$
and $T_2$ (`Tomography.tex:526–532`). -/
theorem pertT2_from_speed_cond {n τ y1' y2' : EuclideanSpace ℝ (Fin 2)} {L T₀ T₁ T₂ : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hL : L ≠ 0)
    (ha : T₁ / T₀ = ⟪τ, y1'⟫_ℝ / L) :
    let a := T₁ / T₀; let b := T₂ / T₀
    let V₁ := L⁻¹ • y1' - a • τ
    let w₂ := L⁻¹ • y2' - (a / L) • y1' + (a ^ 2 - b) • τ
    (‖V₁‖ ^ 2 + 2 * ⟪τ, w₂⟫_ℝ = 0 ↔
      b = ⟪τ, y2'⟫_ℝ / L + ‖V₁‖ ^ 2 / 2) ∧
      (T₀ ≠ 0 → ‖V₁‖ ^ 2 + 2 * ⟪τ, w₂⟫_ℝ = 0 →
        T₂ = (T₀ / L) * ⟪τ, y2'⟫_ℝ + (T₀ / (2 * L ^ 2)) * ⟪y1', n⟫_ℝ ^ 2) := by
  intro a b V₁ w₂
  have hw2 : w₂ = L⁻¹ • y2' - a • V₁ - b • τ := by
    simp only [w₂, V₁]; rw [smul_sub, smul_smul, div_eq_mul_inv]; module
  have hV_spec := pert_V1_ortho_tangent (y1' := y1') hn hτ hnt hL
  have hV_eq : V₁ = L⁻¹ • y1' - (⟪τ, y1'⟫_ℝ / L) • τ := by simp only [V₁, a, ha]
  have horth : ⟪τ, V₁⟫_ℝ = 0 := by rw [hV_eq]; exact hV_spec.1
  have hVnorm : ‖V₁‖ ^ 2 = L⁻¹ ^ 2 * ⟪y1', n⟫_ℝ ^ 2 := by rw [hV_eq]; exact hV_spec.2
  have htw2 : ⟪τ, w₂⟫_ℝ = L⁻¹ * ⟪τ, y2'⟫_ℝ - b := by
    rw [hw2, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, horth, mul_zero, sub_zero, real_inner_self_eq_norm_sq, hτ, one_pow,
      mul_one]
  have hdivL : L⁻¹ * ⟪τ, y2'⟫_ℝ = ⟪τ, y2'⟫_ℝ / L := (div_eq_inv_mul _ _).symm
  refine ⟨?_, fun hT₀ h0 ↦ ?_⟩
  · rw [htw2, hdivL]; constructor <;> intro h <;> linarith
  · have hb : b = ⟪τ, y2'⟫_ℝ / L + ‖V₁‖ ^ 2 / 2 := by rw [htw2, hdivL] at h0; linarith
    rw [hVnorm] at hb
    have hT2 : T₂ = T₀ * b := by simp only [b]; field_simp [hT₀]
    rw [hT2, hb]; field_simp [hL]

end InitialVelocityAndSpeedCond

section PerturbationPrelims

/-- Exact expansion of $v T(\epsilon) = L + \epsilon \sqrt{\delta U / m} T_1 + \epsilon^2
\sqrt{\delta U / m} T_2 + O(\epsilon^3)$ (`Tomography.tex:553`). -/
theorem pert_vT_expansion {m δU L ε T₁ T₂ rT : ℝ} (hm : 0 < m) (hδU : 0 < δU) (hε : 0 < ε) :
    let v := Real.sqrt (δU / (m * ε))
    let T := Real.sqrt ε * (pertZeroOrderTime m δU L + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT)
    v * T = L + ε * Real.sqrt (δU / m) * T₁ + ε ^ 2 * Real.sqrt (δU / m) * T₂ +
      ε ^ 3 * (Real.sqrt (δU / m) * rT) := by
  intro v T
  have hs : v * Real.sqrt ε = Real.sqrt (δU / m) := by
    simp only [v]; rw [← Real.sqrt_mul (div_pos hδU (mul_pos hm hε)).le,
      show δU / (m * ε) * ε = δU / m by field_simp [hε.ne']]
  have hs0 : Real.sqrt (δU / m) * pertZeroOrderTime m δU L = L := by
    rw [pertZeroOrderTime_apply, ← mul_assoc, mul_comm _ L, mul_assoc,
      ← Real.sqrt_mul (div_pos hδU hm).le, div_mul_div_cancel₀ hm.ne',
      div_self hδU.ne', Real.sqrt_one, mul_one]
  simp only [T]; rw [← mul_assoc, hs, mul_add, mul_add, mul_add, hs0]; ring

private lemma mem_closedBall_seg {R : ℝ} {x₀ h : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hx₁ : x₀ + h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x₀ + t • h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
  simpa [sub_eq_add_neg] using
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).add_smul_sub_mem hx₀ hx₁ ht

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : EuclideanSpace ℝ (Fin 2) → E} (hG : Differentiable ℝ G)
    (x₀ h : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G (x₀ + s • h)) (fderiv ℝ G (x₀ + t • h) h) t := by
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    one_mul, one_smul] using
    (hG.differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const h).const_add x₀)

private lemma norm_one_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t M : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {v : E} (hv : ‖v‖ ≤ M) :
    ‖(1 - t) • v‖ ≤ M := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
  exact (mul_le_mul (by linarith) hv (norm_nonneg _) zero_le_one).trans_eq (one_mul M)

private lemma taylor_order2_rem {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 2 F) (x₀ h : EuclideanSpace ℝ (Fin 2)) :
    F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h =
      ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h := by
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hseg : Continuous fun t : ℝ ↦ x₀ + t • h :=
    continuous_const.add (continuous_id'.smul continuous_const)
  have hφ'' : ∀ t : ℝ, HasDerivAt (fun s ↦ fderiv ℝ F (x₀ + s • h) h)
      (fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h) t := fun t ↦ by
    simpa using (hasDerivAt_line (hDF.differentiable one_ne_zero) x₀ h t).clm_apply
      (hasDerivAt_const t h)
  have hIbP_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (1 - s) • fderiv ℝ F (x₀ + s • h) h)
        ((-1 : ℝ) • fderiv ℝ F (x₀ + t • h) h +
          (1 - t) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h) t := fun t _ ↦
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul (hφ'' t)).congr_deriv
      (by simp only [Pi.sub_apply, zero_sub, neg_one_smul]; module)
  have hc1 : Continuous fun t : ℝ ↦ (-1 : ℝ) • fderiv ℝ F (x₀ + t • h) h :=
    (continuous_const : Continuous fun _ : ℝ ↦ (-1 : ℝ)).smul
      (((hF.continuous_fderiv (by norm_num)).comp hseg).clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ h))
  have hc2 : Continuous fun t : ℝ ↦ (1 - t) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h :=
    (continuous_const.sub continuous_id').smul
      ((((hDF.continuous_fderiv one_ne_zero).comp hseg).clm_apply
        continuous_const).clm_apply continuous_const)
  have hIbP := intervalIntegral.integral_eq_sub_of_hasDerivAt hIbP_d
    ((hc1.add hc2).intervalIntegrable 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_line (hF1.differentiable one_ne_zero) x₀ h t)
    ((((hF.continuous_fderiv (by norm_num)).comp hseg).clm_apply
      (continuous_const : Continuous fun _ : ℝ ↦ h)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    intervalIntegral.integral_smul, neg_one_smul, hftc] at hIbP
  simp only [sub_self, zero_smul, sub_zero, one_smul, zero_sub, add_zero] at hIbP
  calc F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h
      = F (x₀ + h) - F x₀ + -(fderiv ℝ F x₀ h) := by module
    _ = F (x₀ + h) - F x₀ + (-(F (x₀ + h) - F x₀) +
          ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h) := by
        rw [← hIbP]
    _ = ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h := by module

/-- Second-order Taylor remainder bound on a closed ball. -/
theorem taylor_order2_bound {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 2 F) {R M₂ : ℝ}
    (hB : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    {x₀ h : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hx₁ : x₀ + h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    ‖F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h‖ ≤ M₂ * ‖h‖ ^ 2 := by
  rw [taylor_order2_rem hF x₀ h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M₂ * ‖h‖ ^ 2) fun t ht ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hop : ‖fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h‖ ≤
      ‖fderiv ℝ (fderiv ℝ F) (x₀ + t • h)‖ * ‖h‖ * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h))
  have hb2 := hB _ (mem_closedBall_seg hx₀ hx₁ ⟨ht.1.le, ht.2⟩)
  exact norm_one_sub_smul_le ht.1.le ht.2 (by nlinarith [norm_nonneg h])

/-- Third-order Taylor remainder bound on a closed ball. -/
theorem taylor_order3_bound {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 3 F) {R M₃ : ℝ}
    (hB : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2),
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z u₁ u₂ u₃‖ ≤ M₃ * ‖u₁‖ * ‖u₂‖ * ‖u₃‖)
    {x₀ h : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hx₁ : x₀ + h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    ‖F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) x₀ h h‖ ≤ M₃ * ‖h‖ ^ 3 := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hD2F : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ F)) := hDF.fderiv_right (by norm_num)
  have hseg : Continuous fun t : ℝ ↦ x₀ + t • h :=
    continuous_const.add (continuous_id'.smul continuous_const)
  have hφ'' : ∀ t : ℝ, HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ F) (x₀ + s • h) h h)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x₀ + t • h) h h h) t := fun t ↦ by
    simpa using ((hasDerivAt_line (hD2F.differentiable one_ne_zero) x₀ h t).clm_apply
      (hasDerivAt_const t h)).clm_apply (hasDerivAt_const t h)
  have hs : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - t)) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 2).div_const 2).congr_deriv
      (by simp only [Pi.sub_apply, zero_sub]; ring)
  have hIbP_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ((1 - s) ^ 2 / 2) • fderiv ℝ (fderiv ℝ F) (x₀ + s • h) h h)
        ((-(1 - t)) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h +
          ((1 - t) ^ 2 / 2) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x₀ + t • h) h h h) t :=
    fun t _ ↦ ((hs t).smul (hφ'' t)).congr_deriv (by rw [add_comm])
  have hc1 : Continuous fun t : ℝ ↦ (-(1 - t)) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h :=
    (continuous_const.sub continuous_id').neg.smul
      ((((hDF.continuous_fderiv (by norm_num)).comp hseg).clm_apply
        continuous_const).clm_apply continuous_const)
  have hc2 : Continuous fun t : ℝ ↦
      ((1 - t) ^ 2 / 2) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x₀ + t • h) h h h :=
    (((continuous_const.sub continuous_id').pow 2).div_const 2).smul
      (((((hD2F.continuous_fderiv one_ne_zero).comp hseg).clm_apply
        continuous_const).clm_apply continuous_const).clm_apply continuous_const)
  have hIbP := intervalIntegral.integral_eq_sub_of_hasDerivAt hIbP_d
    ((hc1.add hc2).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1)
    (hc2.intervalIntegrable 0 1)] at hIbP
  have hneg : (∫ t in (0 : ℝ)..(1 : ℝ), (-(1 - t)) • fderiv ℝ (fderiv ℝ F) (x₀ + t • h) h h) =
      -(F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h) := by
    rw [taylor_order2_rem hF2 x₀ h, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ neg_smul _ _
  rw [hneg] at hIbP
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_smul, sub_zero, one_pow, zero_sub, add_zero] at hIbP
  have hrem : F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) x₀ h h =
      ∫ t in (0 : ℝ)..(1 : ℝ),
        ((1 - t) ^ 2 / 2) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x₀ + t • h) h h h := by
    calc F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) x₀ h h
        = (F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h) +
            -((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) x₀ h h) := by module
      _ = (F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h) +
            (-(F (x₀ + h) - F x₀ - fderiv ℝ F x₀ h) + ∫ t in (0 : ℝ)..(1 : ℝ),
              ((1 - t) ^ 2 / 2) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x₀ + t • h) h h h) := by
          rw [← hIbP]
      _ = ∫ t in (0 : ℝ)..(1 : ℝ),
            ((1 - t) ^ 2 / 2) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x₀ + t • h) h h h := by module
  rw [hrem]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M₃ * ‖h‖ ^ 3) fun t ht ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb3 := hB _ (mem_closedBall_seg hx₀ hx₁ ⟨ht.1.le, ht.2⟩) h h h
  exact mul_le_mul (by nlinarith [ht.1, ht.2])
    (hb3.trans_eq (by ring)) (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _)

/-- Asymptotic cancellation: if $\|\epsilon^k u - \epsilon^k v\| \le C \epsilon^{k+1}$ for all
$\epsilon \in (0, \epsilon_0)$, then $u = v$. -/
theorem eq_of_norm_pow_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {C ε₀ : ℝ} (k : ℕ) (hε₀ : 0 < ε₀)
    (h : ∀ ε ∈ Set.Ioo 0 ε₀, ‖ε ^ k • u - ε ^ k • v‖ ≤ C * ε ^ (k + 1)) : u = v := by
  by_contra huv
  have hpos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
  let ε := min (ε₀ / 2) (‖u - v‖ / (2 * (|C| + 1)))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_small : |C| * ε < ‖u - v‖ := by
    have hdiv : |C| / (2 * (|C| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))
      ((mul_lt_mul_of_pos_right hdiv hpos).trans_eq (one_mul _) |>.trans_le' (by ring_nf; rfl))
  have hbd := h ε ⟨hε_pos, hε_lt⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos k), pow_succ,
    mul_left_comm] at hbd
  have hle : ‖u - v‖ ≤ C * ε := (mul_le_mul_iff_right₀ (pow_pos hε_pos k)).mp (by linarith)
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hε_pos.le]

/-- Uniform norm bound $\|G[\mathbf{S}](\chi)\| \le 2 M$ for $\chi \in [0, 1]$ when
$\|\mathbf{S}\| \le M$ on $[0, 1]$. -/
theorem pinnedGreenOp_norm_le {S : ℝ → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM : ∀ η ∈ Set.Icc (0 : ℝ) 1, ‖S η‖ ≤ M) {χ : ℝ} (hχ : χ ∈ Set.Icc (0 : ℝ) 1) :
    ‖pinnedGreenOp S χ‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : ‖∫ η in (0 : ℝ)..χ, (χ - η) • S η‖ ≤ M := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := χ)
      (C := M) fun η hη ↦ ?_).trans
        (by rw [sub_zero, abs_of_nonneg hχ.1]; exact mul_le_of_le_one_right hM0 hχ.2)
    rw [Set.uIoc_of_le hχ.1] at hη
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hη.2)]
    exact (mul_le_mul (by linarith [hη.1, hχ.2]) (hM η ⟨hη.1.le, hη.2.trans hχ.2⟩)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  have h2 : ‖∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η‖ ≤ M := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) fun η hη ↦ ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at hη
    exact norm_one_sub_smul_le hη.1.le hη.2 (hM η ⟨hη.1.le, hη.2⟩)
  rw [pinnedGreenOp_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ.1]
  exact (add_le_add h1 (mul_le_mul hχ.2 h2 (norm_nonneg _) zero_le_one)).trans_eq (by ring)

/-- Endpoint derivative norm bound $\|G'[\mathbf{S}](0)\| \le M$ when $\|\mathbf{S}\| \le M$ on
$[0, 1]$. -/
theorem pinnedGreenOpDerivZero_norm_le {S : ℝ → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM : ∀ η ∈ Set.Icc (0 : ℝ) 1, ‖S η‖ ≤ M) :
    ‖pinnedGreenOpDerivZero S‖ ≤ M := by
  rw [pinnedGreenOpDerivZero_apply, norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M) fun η hη ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hη
  exact norm_one_sub_smul_le hη.1.le hη.2 (hM η ⟨hη.1.le, hη.2⟩)

/-- Congruence of `pinnedGreenOp` and `pinnedGreenOpDerivZero` for sources agreeing on $[0, 1]$. -/
theorem pinnedGreenOp_congr {S₁ S₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ η ∈ Set.Icc (0 : ℝ) 1, S₁ η = S₂ η) :
    (∀ χ ∈ Set.Icc (0 : ℝ) 1, pinnedGreenOp S₁ χ = pinnedGreenOp S₂ χ) ∧
      pinnedGreenOpDerivZero S₁ = pinnedGreenOpDerivZero S₂ := by
  have h1 : (∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S₁ η) =
      ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S₂ η := intervalIntegral.integral_congr fun η hη ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hη; rw [h η hη]
  refine ⟨fun χ hχ ↦ ?_, by rw [pinnedGreenOpDerivZero_apply, pinnedGreenOpDerivZero_apply, h1]⟩
  have hχ_int : (∫ η in (0 : ℝ)..χ, (χ - η) • S₁ η) = ∫ η in (0 : ℝ)..χ, (χ - η) • S₂ η :=
    intervalIntegral.integral_congr fun η hη ↦ by
      rw [Set.uIcc_of_le hχ.1] at hη; rw [h η ⟨hη.1, hη.2.trans hχ.2⟩]
  rw [pinnedGreenOp_apply, pinnedGreenOp_apply, hχ_int, h1]

/-- Scalar homogeneity of `pinnedGreenOp`. -/
theorem pinnedGreenOp_smul (c : ℝ) (S : ℝ → EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    pinnedGreenOp (fun η ↦ c • S η) χ = c • pinnedGreenOp S χ := by
  simp only [pinnedGreenOp_apply, smul_comm _ c, intervalIntegral.integral_smul, smul_sub]

/-- Scalar homogeneity of `pinnedGreenOpDerivZero`. -/
theorem pinnedGreenOpDerivZero_smul (c : ℝ) (S : ℝ → EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOpDerivZero (fun η ↦ c • S η) = c • pinnedGreenOpDerivZero S := by
  simp only [pinnedGreenOpDerivZero_apply, smul_comm _ c, intervalIntegral.integral_smul, smul_neg]

/-- Additivity of `pinnedGreenOp` on $[0, 1]$ for sources continuous on $[0, 1]$. -/
theorem pinnedGreenOp_add_on {S₁ S₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContinuousOn S₁ (Set.Icc 0 1)) (h₂ : ContinuousOn S₂ (Set.Icc 0 1))
    {χ : ℝ} (hχ : χ ∈ Set.Icc (0 : ℝ) 1) :
    pinnedGreenOp (fun η ↦ S₁ η + S₂ η) χ = pinnedGreenOp S₁ χ + pinnedGreenOp S₂ χ := by
  have hiχ : ∀ {S : ℝ → EuclideanSpace ℝ (Fin 2)}, ContinuousOn S (Set.Icc 0 1) →
      IntervalIntegrable (fun η ↦ (χ - η) • S η) volume 0 χ := fun hS ↦
    (((continuousOn_const (c := χ)).sub continuousOn_id).smul
      (hS.mono (by rw [Set.uIcc_of_le hχ.1]
                   exact Set.Icc_subset_Icc_right hχ.2))).intervalIntegrable
  have hi1 : ∀ {S : ℝ → EuclideanSpace ℝ (Fin 2)}, ContinuousOn S (Set.Icc 0 1) →
      IntervalIntegrable (fun η ↦ (1 - η) • S η) volume 0 1 := fun hS ↦
    (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).smul
      (hS.mono (by rw [Set.uIcc_of_le zero_le_one]))).intervalIntegrable
  rw [pinnedGreenOp_apply, pinnedGreenOp_apply, pinnedGreenOp_apply,
    show (fun η ↦ (χ - η) • (S₁ η + S₂ η)) = fun η ↦ (χ - η) • S₁ η + (χ - η) • S₂ η from
      funext fun η ↦ smul_add _ _ _,
    show (fun η ↦ (1 - η) • (S₁ η + S₂ η)) = fun η ↦ (1 - η) • S₁ η + (1 - η) • S₂ η from
      funext fun η ↦ smul_add _ _ _,
    intervalIntegral.integral_add (hiχ h₁) (hiχ h₂),
    intervalIntegral.integral_add (hi1 h₁) (hi1 h₂)]
  module

/-- Additivity of `pinnedGreenOpDerivZero` for sources continuous on $[0, 1]$. -/
theorem pinnedGreenOpDerivZero_add_on {S₁ S₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContinuousOn S₁ (Set.Icc 0 1)) (h₂ : ContinuousOn S₂ (Set.Icc 0 1)) :
    pinnedGreenOpDerivZero (fun η ↦ S₁ η + S₂ η) =
      pinnedGreenOpDerivZero S₁ + pinnedGreenOpDerivZero S₂ := by
  have hi1 : ∀ {S : ℝ → EuclideanSpace ℝ (Fin 2)}, ContinuousOn S (Set.Icc 0 1) →
      IntervalIntegrable (fun η ↦ (1 - η) • S η) volume 0 1 := fun hS ↦
    (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).smul
      (hS.mono (by rw [Set.uIcc_of_le zero_le_one]))).intervalIntegrable
  rw [pinnedGreenOpDerivZero_apply, pinnedGreenOpDerivZero_apply, pinnedGreenOpDerivZero_apply,
    show (fun η ↦ (1 - η) • (S₁ η + S₂ η)) = fun η ↦ (1 - η) • S₁ η + (1 - η) • S₂ η from
      funext fun η ↦ smul_add _ _ _,
    intervalIntegral.integral_add (hi1 h₁) (hi1 h₂)]
  module

/-- Change-of-variables scaling $\int_0^c g(t)\,dt = c \cdot \int_0^1 g(c \chi)\,d\chi$
for $c \ne 0$. -/
theorem intervalIntegral_comp_const_mul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..c, g t = c • ∫ χ in (0 : ℝ)..(1 : ℝ), g (c * χ) := by
  rw [intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g hc, mul_zero, mul_one,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

/-- Extraction of the normalized $O(\epsilon^3)$ time remainder from an $O(\epsilon^{7/2})$
estimate. -/
theorem rT_split {T₀ T₁ T₂ C_T ε t : ℝ} (hε : 0 < ε)
    (ht : |t - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ C_T * ε ^ (7 / 2 : ℝ)) :
    let r := (t / Real.sqrt ε - (T₀ + ε * T₁ + ε ^ 2 * T₂)) / ε ^ 3
    t = Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * r) ∧ |r| ≤ C_T := by
  intro r
  have h1 : t = Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * r) := by
    simp only [r]; field_simp [(Real.sqrt_pos.mpr hε).ne', (pow_pos hε 3).ne']; ring
  have hrp : ε ^ (7 / 2 : ℝ) = Real.sqrt ε * ε ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ε 3, ← Real.rpow_add hε]; norm_num
  have h2 : |r| ≤ C_T := by
    rw [h1, show Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * r) -
        Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂) = (Real.sqrt ε * ε ^ 3) * r by ring,
      abs_mul, abs_of_pos (mul_pos (Real.sqrt_pos.mpr hε) (pow_pos hε 3)), hrp,
      mul_comm C_T] at ht
    exact le_of_mul_le_mul_left ht (mul_pos (Real.sqrt_pos.mpr hε) (pow_pos hε 3))
  exact ⟨h1, h2⟩

/-- Compactness bounds on $[0, 1]$ and a closed ball $\overline{B}(0, R)$ for a $C^3$ force
field $\mathbf{F}$ and perturbative trajectory/time families. -/
theorem pert_compact_bounds
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x_in τ : EuclideanSpace ℝ (Fin 2)} {L ε₀ C_x C_T T₀ T₁ T₂ : ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hF : ContDiff ℝ 3 F)
    (hy₁_cont : ContinuousOn y₁ (Set.Icc 0 1)) (hy₂_cont : ContinuousOn y₂ (Set.Icc 0 1))
    (hx_exp : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ)‖ ≤ C_x * ε ^ 3)
    (hT_exp : ∀ ε ∈ Set.Ioo 0 ε₀,
      |T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ C_T * ε ^ (7 / 2 : ℝ)) :
    ∃ R M₀ M₁ M₂ M₃ B_y1 B_y2 : ℝ,
      0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ 0 ≤ B_y1 ∧ 0 ≤ B_y2 ∧ 0 ≤ C_x ∧ 0 ≤ C_T ∧
      (∀ χ ∈ Set.Icc (0 : ℝ) 1, ‖y₁ χ‖ ≤ B_y1 ∧ ‖y₂ χ‖ ≤ B_y2) ∧
      (∀ χ ∈ Set.Icc (0 : ℝ) 1,
        unperturbedChord x_in τ L χ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      (∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ∀ χ ∈ Set.Icc (0 : ℝ) 1,
        ‖x ε χ - unperturbedChord x_in τ L χ‖ ≤ (B_y1 + B_y2 + C_x) * ε ∧
        x ε χ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        ‖F z‖ ≤ M₀ ∧ ‖fderiv ℝ F z‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂ ∧
        ∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2),
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z u₁ u₂ u₃‖ ≤ M₃ * ‖u₁‖ * ‖u₂‖ * ‖u₃‖) := by
  have hCx : 0 ≤ C_x := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hx_exp (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩ 0
      ⟨le_rfl, zero_le_one⟩)) (pow_pos (half_pos hε₀) 3)
  have hCT : 0 ≤ C_T := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hT_exp (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩))
    (Real.rpow_pos_of_pos (half_pos hε₀) _)
  have hx0_c : Continuous (unperturbedChord x_in τ L) := by
    simp only [unperturbedChord_def]
    exact continuous_const.add ((continuous_const.mul continuous_id').smul continuous_const)
  obtain ⟨B_x0, hBx0⟩ := isCompact_Icc.exists_bound_of_continuousOn hx0_c.continuousOn
  obtain ⟨B_y1, hBy1⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁_cont
  obtain ⟨B_y2, hBy2⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₂_cont
  have hBy1_0 : 0 ≤ B_y1 := (norm_nonneg _).trans (hBy1 0 ⟨le_rfl, zero_le_one⟩)
  have hBy2_0 : 0 ≤ B_y2 := (norm_nonneg _).trans (hBy2 0 ⟨le_rfl, zero_le_one⟩)
  let R : ℝ := B_x0 + B_y1 + B_y2 + C_x + 1
  have hR0 : 0 ≤ R := by dsimp [R]; linarith [(norm_nonneg _).trans (hBx0 0 ⟨le_rfl, zero_le_one⟩)]
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hD2F : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ F)) := hDF.fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall 0 R).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
    ((hF.of_le (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
    (hDF.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
    (hD2F.continuous_fderiv one_ne_zero).continuousOn
  have hzR : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self hR0
  refine ⟨R, M₀, M₁, M₂, M₃, B_y1, B_y2, (norm_nonneg _).trans (hM₀ 0 hzR),
    (norm_nonneg _).trans (hM₁ 0 hzR), (norm_nonneg _).trans (hM₂ 0 hzR),
    (norm_nonneg _).trans (hM₃ 0 hzR), hBy1_0, hBy2_0, hCx, hCT,
    fun χ hχ ↦ ⟨hBy1 χ hχ, hBy2 χ hχ⟩, fun χ hχ ↦ ?_, fun ε hε χ hχ ↦ ?_, fun z hz ↦
      ⟨hM₀ z hz, hM₁ z hz, hM₂ z hz, fun u₁ u₂ u₃ ↦
        (ContinuousLinearMap.le_opNorm _ u₃).trans
          (mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.le_opNorm _ u₂).trans
              (mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ u₁).trans
                  (mul_le_mul_of_nonneg_right (hM₃ z hz) (norm_nonneg u₁)))
                (norm_nonneg u₂)))
            (norm_nonneg u₃))⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hBx0 χ hχ).trans (by dsimp [R]; linarith)
  · have hε1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
    have hε2 : ε ^ 2 ≤ ε := by nlinarith [hε.1]
    have hε3 : ε ^ 3 ≤ ε := by nlinarith [hε.1, sq_nonneg ε]
    have hrem := hx_exp ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ χ hχ
    have hdx : ‖x ε χ - unperturbedChord x_in τ L χ‖ ≤ (B_y1 + B_y2 + C_x) * ε := by
      rw [show x ε χ - unperturbedChord x_in τ L χ =
          (x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ)) +
            ε • y₁ χ + ε ^ 2 • y₂ χ by module]
      refine (norm_add3_le _ _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1, abs_of_nonneg (sq_nonneg ε)]
      exact (add_le_add (add_le_add hrem (mul_le_mul_of_nonneg_left (hBy1 χ hχ) hε.1.le))
        (mul_le_mul_of_nonneg_left (hBy2 χ hχ) (sq_nonneg ε))).trans
        ((by gcongr : C_x * ε ^ 3 + ε * B_y1 + ε ^ 2 * B_y2 ≤
          C_x * ε + ε * B_y1 + ε * B_y2).trans_eq (by ring))
    refine ⟨hdx, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      show x ε χ = unperturbedChord x_in τ L χ + (x ε χ - unperturbedChord x_in τ L χ) by module]
    refine (norm_add_le _ _).trans ((add_le_add (hBx0 χ hχ) hdx).trans ?_)
    calc B_x0 + (B_y1 + B_y2 + C_x) * ε ≤ B_x0 + (B_y1 + B_y2 + C_x) * 1 := by gcongr
      _ ≤ R := by dsimp [R]; linarith

end PerturbationPrelims

end Papers.arxiv_2608_13105

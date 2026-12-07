module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_05939.AsymptoticPreserving
public import Papers.arxiv_2609_05939.EnergyStability
public import Papers.arxiv_2609_05939.Positivity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discrepancy Counterexamples, Nonlinear Witness, and Test Data (`arXiv:2609.05939`)

This module formalizes:

1. Two concrete counterexamples establishing the two source discrepancies under `AssumptionA`:
   * `positivity_strict_counterexample`: refutes strict positivity $u^{n+1}_{\mathbf{j}} > 0$ under
     non-strict Eq. (3.51) (`main.tex:1327`), even when Eq. (3.22) (`main.tex:1060-1065`,
     `CflCondition` and `RepairedCflCondition`) also holds.
   * `energy_stability_cfl_counterexample`: refutes Eq. (3.23) (`main.tex:1069-1076`) at `d = 3`
     under the printed Eq. (3.22) (`main.tex:1060-1065`).
2. Non-trivial nonlinear and non-constant witnesses (`nonlinearModelParams`,
   `nonlinearModelParams_assumptionA`, `joint_stability_positivity_witness`,
   `wellPreparedDiscreteFamily_nonconst_witness`, `u0Fourth_wellPreparedFamily`,
   `asymptotic_preserving_witness`, `asymptotic_preserving_property_witness`) verifying joint
   satisfiability of `AssumptionA`, `ImexStep`, `RepairedCflCondition`, `StrictPositivityCfl`,
   `WellPreparedDiscreteFamily`, `WellPreparedFamily`, and `asymptotic_preserving_property`.
3. Positivity and periodicity verification for the regularized degenerate mobility (`regMobility`)
   and initial-data profiles `u0First`–`u0Fourth` in Section 4
   (Sections 4.1–4.4, `main.tex:1561-1686`).

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Lemma 3.6 (`main.tex:1324-1438`): `positivity_strict_counterexample`
  * Theorem 3.4, Eq. (3.22) (`main.tex:1052-1078`):
    `energy_stability_cfl_counterexample`
  * Sections 4.1–4.4 (`main.tex:1561-1670`): `regMobility`, `u0First`,
    `u0Second`, `u0Third`, `u0Fourth`

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion of
`positivity_strict_counterexample` and `energy_stability_cfl_counterexample`.
-/

public section

open scoped BigOperators ContDiff RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Source-Discrepancy Counterexamples, Nonlinear Model Witness, and Test Profiles -/

section CounterexamplesAndWitnesses

private def sgnGrid {d : ℕ} (j : Fin d → ZMod 2) : ℝ :=
  ∏ α : Fin d, if j α = 0 then (1 : ℝ) else -1

private lemma sgnGrid_sq {d : ℕ} (j : Fin d → ZMod 2) : sgnGrid j ^ 2 = 1 := by
  rw [sgnGrid, ← Finset.prod_pow]; refine Finset.prod_eq_one fun α _ ↦ ?_; split_ifs <;> norm_num

private lemma abs_sgnGrid {d : ℕ} (j : Fin d → ZMod 2) : |sgnGrid j| = 1 :=
  (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, sgnGrid_sq, one_pow])

private lemma sgnGrid_shift {d : ℕ} (j : Fin d → ZMod 2) (α : Fin d) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : sgnGrid (gridShiftIdx j α s) = -sgnGrid j := by
  have hs1 : (s : ZMod 2) = 1 := by rcases hs with rfl | rfl <;> decide
  have hflip : (if j α + (s : ZMod 2) = 0 then (1 : ℝ) else -1) =
      -(if j α = 0 then (1 : ℝ) else -1) := by
    rw [hs1]; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (j α) with h | h <;>
      simp [h, show (1 : ZMod 2) ≠ 0 from by decide, show (1 : ZMod 2) + 1 = 0 from by decide]
  have hrest : ∏ β ∈ Finset.univ.erase α, (if gridShiftIdx j α s β = 0 then (1 : ℝ) else -1) =
      ∏ β ∈ Finset.univ.erase α, (if j β = 0 then (1 : ℝ) else -1) :=
    Finset.prod_congr rfl fun β hβ ↦ by
      rw [gridShiftIdx_apply_ne _ (Finset.ne_of_mem_erase hβ)]
  rw [sgnGrid, sgnGrid, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α), gridShiftIdx_apply_self,
    hflip, hrest]; ring

private lemma diffFwd_sgnGrid {d : ℕ} (dx : ℝ) (α : Fin d) (j : Fin d → ZMod 2) :
    diffFwd dx α (sgnGrid (d := d)) j = (-2 / dx) * sgnGrid j := by
  rw [diffFwd_apply, sgnGrid_shift j α (Or.inl rfl)]; ring

private lemma gradFwd_sgnGrid {d : ℕ} (dx : ℝ) (j : Fin d → ZMod 2) (α : Fin d) :
    gradFwd dx (sgnGrid (d := d)) j α = (-2 / dx) * sgnGrid j := by
  rw [gradFwd_apply, diffFwd_sgnGrid]

private lemma diffBwd_sgnGrid {d : ℕ} (dx : ℝ) (α : Fin d) (j : Fin d → ZMod 2) :
    diffBwd dx α (sgnGrid (d := d)) j = (2 / dx) * sgnGrid j := by
  rw [diffBwd_apply, sgnGrid_shift j α (Or.inr rfl)]; ring

private lemma laplacian_sgnGrid {d : ℕ} (dx : ℝ) (j : Fin d → ZMod 2) :
    laplacian dx (sgnGrid (d := d)) j = (-4 * (d : ℝ) / dx ^ 2) * sgnGrid j := by
  rw [laplacian_eq_stencil]
  have ht : ∀ α : Fin d, (sgnGrid (gridShiftIdx j α 1) - 2 * sgnGrid j +
      sgnGrid (gridShiftIdx j α (-1))) / dx ^ 2 = (-4 / dx ^ 2) * sgnGrid j := fun α ↦ by
    rw [sgnGrid_shift j α (Or.inl rfl), sgnGrid_shift j α (Or.inr rfl)]; ring
  simp_rw [ht, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma norm_sq_const_sgnGrid {d : ℕ} (c : ℝ) (j : Fin d → ZMod 2)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ∀ α, v α = c * sgnGrid j) :
    ‖v‖ ^ 2 = (d : ℝ) * c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hc : ∀ α : Fin d, (v α) ^ 2 = c ^ 2 := fun α ↦ by rw [hv α, mul_pow, sgnGrid_sq, mul_one]
  simp_rw [hc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private noncomputable def quadModel (gamma : ℝ) (hgamma : 0 < gamma) : ModelParams where
  M _ := 1; pressure := id; W u := u ^ 2 / 2; gamma := gamma; gamma_pos := hgamma
  W_deriv u := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by simp)

private lemma quadModel_assumptionA (gamma : ℝ) (hgamma : 0 < gamma) :
    AssumptionA (quadModel gamma hgamma) 2 2 (1 / 2) :=
  { L_pos := by norm_num, m0_pos := by norm_num, delta_pos := by norm_num
    M_smooth := contDiff_const, M_deriv_lt := fun _ ↦ by simp [quadModel]
    M_pos_on := fun _ _ ↦ by simp [quadModel]; norm_num
    pressure_smooth := contDiff_id, pressure_deriv_lt := fun _ ↦ by simp [quadModel]
    pressure_secondDeriv_lt := fun _ ↦ by simp [quadModel]
    pressure_deriv_ge := fun _ _ ↦ by simp [quadModel]; norm_num }

/-- **Strict-positivity counterexample (Lemma 3.6, `main.tex:1324-1438`)**: on `d = 1, N = 2,
dx = 1, dt = 1/16, eps = 1, gamma = 1`, `Un.u = 1/8 > 0`, both `CflCondition` and
`RepairedCflCondition` hold (with `theta = 1/2`), and non-strict `PositivityCfl` holds with
equality, yet `Unext.u (fun _ ↦ 0) = 0`. -/
theorem positivity_strict_counterexample :
    ∃ (G : PeriodicDiffGrid 1 2) (P : ModelParams)
      (S : SchemeParams 1 2) (Un Ustar Unext : GridState 1 2)
      (theta : ℝ) (uMid : (Fin 1 → ZMod 2) → ℝ),
      S.G = G ∧ S.cq = 1 ∧ S.cw = 1 ∧ S.cu = 2 ∧ S.cψ = 2 ∧ S.cp = 2 ∧ S.gamma = P.gamma ∧
      AssumptionA P 2 2 (1 / 2) ∧ ImexStep P S Un Ustar Unext ∧
      CflCondition P S Un Unext theta uMid ∧ RepairedCflCondition P S Un Unext theta uMid ∧
      (∀ j : Fin 1 → ZMod 2, 0 < Un.u j) ∧
      (∀ j : Fin 1 → ZMod 2, PositivityCfl P S Ustar j) ∧ Unext.u (fun _ ↦ 0) = 0 := by
  let G : PeriodicDiffGrid 1 2 := ⟨by decide, by decide, 1, zero_lt_one⟩
  let P := quadModel 1 zero_lt_one
  let S := SchemeParams.canonical G 1 (1 / 16) 1 zero_lt_one (by norm_num) zero_lt_one le_rfl
  let qstar : (Fin 1 → ZMod 2) → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ) * sgnGrid j
  let Ustar : GridState 1 2 :=
    { u := fun _ ↦ 1 / 8, ψ := fun _ ↦ 0, q := qstar, w := fun _ ↦ 0, p := fun _ ↦ 0 }
  let Un : GridState 1 2 :=
    { u := fun _ ↦ 1 / 8, ψ := fun _ ↦ 0, q := fun j ↦ (21 / 16 : ℝ) • qstar j,
      w := fun _ ↦ 0, p := fun _ ↦ 0 }
  let Unext := correctorEval P S Ustar
  let theta : ℝ := 1 / 2
  let uMid : (Fin 1 → ZMod 2) → ℝ := fun _ ↦ 1 / 8
  have hdx1 : S.dx = 1 := rfl; have hdt16 : S.dt = 1 / 16 := rfl; have heps1 : S.eps = 1 := rfl
  have hgam1 : P.gamma = 1 := rfl
  have hr : S.r = 1 := SchemeParams.canonical_r zero_lt_one (by norm_num) zero_lt_one le_rfl
  have hderiv : ∀ x : ℝ, deriv P.pressure x = 1 := fun x ↦ by simp [P, quadModel]
  have hcfl : CflCondition P S Un Unext theta uMid := by
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_,
      fun j ↦ ?_, ?_, ?_⟩
    · simp [Un, uMid]
    · rw [hderiv]; norm_num
    · rw [hderiv, Real.sqrt_one, hdx1, hdt16]; norm_num [theta]
    · rw [hdx1, hdt16]; norm_num [theta]
    · rw [hderiv, hdx1, hdt16, heps1]; norm_num [theta]
    · rw [hdx1, hdt16, hgam1]; norm_num [theta]
    · rw [hdx1, hdt16, hgam1]; norm_num [theta]
  have hcfl_rep : RepairedCflCondition P S Un Unext theta uMid :=
    { theta_pos := hcfl.theta_pos, theta_lt_one := hcfl.theta_lt_one, uMid_mem := hcfl.uMid_mem
      w''_nonneg := hcfl.w''_nonneg, bound_u := hcfl.bound_u, bound_ψ := hcfl.bound_ψ
      bound_q := hcfl.bound_q, bound_w := hcfl.bound_w
      bound_p_repaired := by simpa using hcfl.bound_p }
  refine ⟨G, P, S, Un, Ustar, Unext, theta, uMid, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    quadModel_assumptionA 1 zero_lt_one, ?_, hcfl, hcfl_rep, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, correctorEval_spec P S Ustar rfl⟩ <;> intro j
    · simp [Un, Ustar]
    · rw [heps1]; simp [Un, Ustar]
    · have hgrad : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j = 0 := by
        ext α; simp [gradFwd_apply, diffFwd_apply, Ustar, P, quadModel]
      have hlap : vecLaplacian S.dx Ustar.q j = (-4 : ℝ) • qstar j := by
        ext α
        have hfn : (fun k ↦ Ustar.q k α) = (1 : ℝ) • (sgnGrid (d := 1)) := by
          ext k; simp [Ustar, qstar]
        rw [vecLaplacian_apply, hdx1, hfn, laplacian_smul, laplacian_sgnGrid]; simp [qstar]
      rw [hgrad, hlap, show P.M (Un.u j) = 1 from rfl, hr, heps1, hdt16]
      ext α; simp [Un, Ustar]; ring
    · rw [heps1]; simp [Un, Ustar]
    · simp [Un, Ustar]
  · intro j; simp [Un]
  · intro j; rw [positivityCfl_iff]; intro α
    have hα : α = 0 := Subsingleton.elim α 0; subst hα
    have hpi : P.pressure (Ustar.u (gridShiftIdx j 0 1)) - 2 * P.pressure (Ustar.u j) +
        P.pressure (Ustar.u (gridShiftIdx j 0 (-1))) = 0 := by simp [P, quadModel, Ustar]; ring
    rw [hpi, abs_zero, mul_zero, Real.sqrt_zero, add_zero, hdx1, hdt16,
      show |Ustar.q j 0| = 1 by simp [Ustar, qstar, abs_sgnGrid],
      show |Ustar.q (gridShiftIdx j 0 (-1)) 0| = 1 by simp [Ustar, qstar, abs_sgnGrid]]
    simp [Ustar]; norm_num
  · have hdiv : divBwd S.dx Ustar.q (fun _ ↦ 0) = 2 := by
      have hs0 : sgnGrid (d := 1) (fun _ ↦ 0) = 1 := by simp [sgnGrid]
      have hfn : (fun k ↦ Ustar.q k 0) = (1 : ℝ) • (sgnGrid (d := 1)) := by
        ext k; simp [Ustar, qstar]
      rw [divBwd_apply, Fin.sum_univ_one, hdx1, hfn, diffBwd_smul, diffBwd_sgnGrid, hs0]; norm_num
    have hlap : laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) (fun _ ↦ 0) = 0 := by
      simp [P, quadModel, Ustar]
    have heq := (correctorEval_spec P S Ustar rfl).h_eq (fun _ ↦ 0)
    change (Unext.u (fun _ ↦ 0) - Ustar.u (fun _ ↦ 0)) / S.dt +
      divBwd S.dx Ustar.q (fun _ ↦ 0) =
      S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) (fun _ ↦ 0) at heq
    rw [hdiv, hlap, mul_zero, show Ustar.u (fun _ ↦ 0) = 1 / 8 from rfl, hdt16] at heq; linarith

/-- **Energy-stability CFL counterexample (Theorem 3.4 vs. Eq. (3.22), `main.tex:1052-1078`)**:
in `d = 3`, `CflCondition` (`4√(dγ) Δt/Δx ≤ 1 - θ`) holds yet Eq. (3.23) (`main.tex:1069-1076`)
fails. -/
theorem energy_stability_cfl_counterexample :
    ∃ (G : PeriodicDiffGrid 3 2) (P : ModelParams)
      (S : SchemeParams 3 2) (Un Ustar Unext : GridState 3 2)
      (theta : ℝ) (uMid : (Fin 3 → ZMod 2) → ℝ),
      S.G = G ∧ S.cq = 1 ∧ S.cw = 1 ∧ S.cu = 2 ∧ S.cψ = 2 ∧ S.cp = 2 ∧ S.gamma = P.gamma ∧
      AssumptionA P 2 2 (1 / 2) ∧ ImexStep P S Un Ustar Unext ∧
      (∀ j : Fin 3 → ZMod 2, 0 < Un.u j) ∧ (∀ j : Fin 3 → ZMod 2, 0 < Unext.u j) ∧
      (∀ j : Fin 3 → ZMod 2, 0 < P.M (Un.u j)) ∧ CflCondition P S Un Unext theta uMid ∧
      (∀ j : Fin 3 → ZMod 2, P.W (Unext.u j) - P.W (Un.u j) =
        P.pressure (Un.u j) * (Unext.u j - Un.u j) +
          (Unext.u j - Un.u j) ^ 2 / 2 * deriv P.pressure (uMid j)) ∧
      0 < (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt +
        (theta / S.r) * (S.dx ^ 3 * ∑ j : Fin 3 → ZMod 2,
          ∑ β : Fin 3, ‖S.r • gradFwd S.dx (fun k ↦ Ustar.q k β) j‖ ^ 2) +
        (theta / S.s) * (S.dx ^ 3 * ∑ j : Fin 3 → ZMod 2,
          ‖S.s • gradFwd S.dx Ustar.w j‖ ^ 2) +
        S.dx ^ 3 * ∑ j : Fin 3 → ZMod 2, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) := by
  let G : PeriodicDiffGrid 3 2 := ⟨by decide, by decide, 1, zero_lt_one⟩
  let P := quadModel 48 (by norm_num)
  let S := SchemeParams.canonical G 48 (3 / 160) 1
    (by norm_num) (by norm_num) zero_lt_one le_rfl
  let Ustar : GridState 3 2 :=
    { u := fun _ ↦ 1, ψ := fun _ ↦ 0, q := fun _ ↦ 0,
      w := fun j ↦ -50 * sgnGrid j, p := gradFwd 1 (sgnGrid (d := 3)) }
  let Un : GridState 3 2 :=
    { u := fun _ ↦ 1, ψ := fun j ↦ -(15 / 16 : ℝ) * sgnGrid j, q := fun _ ↦ 0,
      w := fun j ↦ -(245 / 4 : ℝ) * sgnGrid j, p := gradFwd 1 (sgnGrid (d := 3)) }
  let Unext := correctorEval P S Ustar; let theta : ℝ := 1 / 10
  let uMid : (Fin 3 → ZMod 2) → ℝ := fun _ ↦ 1
  have hdx1 : S.dx = 1 := rfl; have hdt3 : S.dt = 3 / 160 := rfl
  have heps1 : S.eps = 1 := rfl; have hgam48 : S.gamma = 48 := rfl
  have hPgam48 : P.gamma = 48 := rfl
  have hs : S.s = 1 := SchemeParams.canonical_s (by norm_num) (by norm_num) zero_lt_one le_rfl
  have hr3 : S.r3 = 27 / 5 := by simp [S, SchemeParams.canonical_r3]; norm_num
  have hcorr := correctorEval_spec P S Ustar rfl
  have hUstar_p : ∀ j (α : Fin 3), Ustar.p j α = -2 * sgnGrid j := fun j α ↦ by
    change gradFwd 1 (sgnGrid (d := 3)) j α = -2 * sgnGrid j; rw [gradFwd_sgnGrid]; ring
  have hw_lap : ∀ j, laplacian 1 Ustar.w j = 600 * sgnGrid j := fun j ↦ by
    have hfn : Ustar.w = (-50 : ℝ) • (sgnGrid (d := 3)) := rfl
    rw [hfn, laplacian_smul, laplacian_sgnGrid]; ring
  have hp_comp : ∀ α : Fin 3,
      (fun k : Fin 3 → ZMod 2 ↦ Ustar.p k α) = (-2 : ℝ) • (sgnGrid (d := 3)) := fun α ↦ by
    ext k; exact hUstar_p k α
  have hp_div : ∀ j, divBwd 1 Ustar.p j = -12 * sgnGrid j := fun j ↦ by
    rw [divBwd_apply]
    have ht : ∀ α : Fin 3, diffBwd 1 α (fun k ↦ Ustar.p k α) j = -4 * sgnGrid j := fun α ↦ by
      rw [hp_comp α, diffBwd_smul, diffBwd_sgnGrid]; ring
    simp_rw [ht, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hp_lap : ∀ j (α : Fin 3), vecLaplacian 1 Ustar.p j α = 24 * sgnGrid j := fun j α ↦ by
    rw [vecLaplacian_apply, hp_comp α, laplacian_smul, laplacian_sgnGrid]; ring
  have hUnext_u : ∀ j, Unext.u j = 1 := fun j ↦ by
    have h := hcorr.h_eq j
    have hq : divBwd S.dx Ustar.q j = 0 := by simp [Ustar, divBwd_apply, diffBwd_apply]
    have hp : laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j = 0 := by
      simp [Ustar, P, quadModel]
    rw [hq, hp, mul_zero, add_zero, show Ustar.u j = 1 from rfl, hdt3] at h; linarith
  refine ⟨G, P, S, Un, Ustar, Unext, theta, uMid,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, quadModel_assumptionA 48 (by norm_num),
    ?_, fun _ ↦ by simp [Un], fun j ↦ by rw [hUnext_u j]; norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, hcorr⟩ <;> intro j
    · simp [Un, Ustar]
    · rw [hdt3, heps1]; simp [Un, Ustar]; ring
    · ext α; simp [Un, Ustar, gradFwd_apply, diffFwd_apply, vecLaplacian_apply, P, quadModel]
    · rw [hdx1, hs, heps1, hdt3, hw_lap j]; simp [Un, Ustar]; ring
    · simp [Un, Ustar]
  · intro j; simp [P, quadModel]
  · have hderiv : ∀ x : ℝ, deriv P.pressure x = 1 := fun x ↦ by simp [P, quadModel]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num) |>.le
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [show Un.u j = 1 from rfl, hUnext_u j]; exact Set.left_mem_uIcc
    · intro j; rw [hderiv]; norm_num
    · intro j; rw [hderiv (uMid j), Real.sqrt_one, hdx1, hdt3, Nat.cast_ofNat]
      nlinarith [hsqrt3]
    · rw [hdx1, hdt3, Nat.cast_ofNat]; nlinarith [hsqrt3]
    · intro j; rw [hderiv, hdx1, hdt3, heps1]; norm_num
    · rw [hdx1, hdt3, hPgam48]; norm_num
    · rw [hdx1, hdt3, hPgam48, show ((3 : ℕ) : ℝ) * 48 = 12 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
  · intro j; rw [show Un.u j = 1 from rfl, hUnext_u j]; ring
  · have hw_grad : ∀ j (α : Fin 3), gradFwd 1 Ustar.w j α = 100 * sgnGrid j := fun j α ↦ by
      have hfn : Ustar.w = (-50 : ℝ) • (sgnGrid (d := 3)) := rfl
      rw [gradFwd_apply, hfn, diffFwd_smul, diffFwd_sgnGrid]; ring
    have hUnext_ψ : ∀ j, Unext.ψ j = 0 := fun j ↦ by
      have h := hcorr.ψ_eq j
      have hq : divBwd S.dx Ustar.q j = 0 := by simp [Ustar, divBwd_apply, diffBwd_apply]
      have hψ : laplacian S.dx Ustar.ψ j = 0 := by simp [Ustar]
      rw [hq, hψ, mul_zero, add_zero, show Ustar.ψ j = 0 from rfl, sub_zero, hdt3] at h; linarith
    have hUnext_q : ∀ j, Unext.q j = 0 := fun j ↦ by
      have h := hcorr.q_eq j
      have hg : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j = 0 := by
        ext α; simp [Ustar, P, quadModel, gradFwd_apply, diffFwd_apply]
      rw [hg, add_zero, show Ustar.q j = 0 from rfl, sub_zero, hdt3] at h
      ext α; have hα := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v α) h
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hα ⊢; linarith
    have hUnext_w : ∀ j, Unext.w j = -(304 / 5 : ℝ) * sgnGrid j := fun j ↦ by
      have h := hcorr.w_eq j
      rw [hdx1, hdt3, hgam48, hp_div j] at h; simp only [Ustar] at h; linarith
    have hUnext_p : ∀ j (α : Fin 3), Unext.p j α = (461 / 200 : ℝ) * sgnGrid j := fun j α ↦ by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v α) (hcorr.p_eq j)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
      rw [hdx1, hdt3, hr3, hw_grad j α, hp_lap j α, hUstar_p j α] at h; linarith
    have hE_un : ∀ j, localEnergy P S Un j = 1 / 2 + 225 / 512 + 60025 / 32 + 288 := fun j ↦ by
      have hp : ‖Un.p j‖ ^ 2 = 12 := by
        have h := norm_sq_const_sgnGrid (-2 : ℝ) j (Un.p j) (hUstar_p j)
        norm_num at h; exact h
      rw [localEnergy_def, show P.W (Un.u j) = 1 / 2 from by simp [P, quadModel, Un],
        show Un.ψ j ^ 2 = 225 / 256 from by simp [Un, mul_pow, sgnGrid_sq]; norm_num,
        show ‖Un.q j‖ ^ 2 = 0 from by simp [Un],
        show Un.w j ^ 2 = 60025 / 16 from by simp [Un, mul_pow, sgnGrid_sq]; norm_num,
        hp, heps1, hPgam48]; norm_num
    have hE_unext : ∀ j, localEnergy P S Unext j = 1 / 2 + 46208 / 25 + 1912689 / 5000 :=
      fun j ↦ by
        have hp : ‖Unext.p j‖ ^ 2 = 637563 / 40000 := by
          have h := norm_sq_const_sgnGrid (461 / 200 : ℝ) j (Unext.p j) (hUnext_p j)
          norm_num at h; exact h
        have hW_u : P.W (Unext.u j) = 1 / 2 := by rw [hUnext_u j]; simp [P, quadModel]
        rw [localEnergy_def, hW_u, show Unext.ψ j ^ 2 = 0 from by rw [hUnext_ψ j]; norm_num,
          show ‖Unext.q j‖ ^ 2 = 0 from by rw [hUnext_q j]; simp,
          show Unext.w j ^ 2 = 92416 / 25 from by rw [hUnext_w j, mul_pow, sgnGrid_sq]; norm_num,
          hp, heps1, hPgam48]; norm_num
    have hgrad_w : ∀ j, ‖S.s • gradFwd S.dx Ustar.w j‖ ^ 2 = 30000 := fun j ↦ by
      rw [hs, hdx1, one_smul]
      have h := norm_sq_const_sgnGrid (100 : ℝ) j (gradFwd 1 Ustar.w j) (hw_grad j)
      norm_num at h; exact h
    have hgrad_q : ∀ j, ∑ β : Fin 3, ‖S.r • gradFwd S.dx (fun k ↦ Ustar.q k β) j‖ ^ 2 = 0 :=
      fun j ↦ Finset.sum_eq_zero fun β _ ↦ by
        have h0 : gradFwd S.dx (fun k ↦ Ustar.q k β) j = 0 := by
          ext α; simp [Ustar, gradFwd_apply, diffFwd_apply]
        rw [h0, smul_zero, norm_zero, sq, mul_zero]
    have hq_norm : ∀ j, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) = 0 := fun j ↦ by simp [Ustar]
    simp_rw [discreteEnergy_def, hE_un, hE_unext, hgrad_w, hgrad_q, hq_norm]
    have hcard : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, hdx1, hdt3, hs, one_pow, one_mul, div_one,
      mul_zero, add_zero]
    norm_num [theta]

private lemma nonlinearModelParams_W_deriv (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - Real.cos x / 2) (v + Real.sin v / 2) v :=
  (((hasDerivAt_pow 2 v).div_const 2).sub ((Real.hasDerivAt_cos v).div_const 2)).congr_deriv
    (by simp; ring)

/-- Nonlinear `ModelParams` witness (`M v = 2 + sin v / 2`, `pressure v = v + sin v / 2`,
`W v = v^2 / 2 - cos v / 2`, `γ = 1`). -/
noncomputable def nonlinearModelParams : ModelParams where
  M v := 2 + Real.sin v / 2; pressure v := v + Real.sin v / 2; W v := v ^ 2 / 2 - Real.cos v / 2
  gamma := 1; gamma_pos := zero_lt_one; W_deriv := nonlinearModelParams_W_deriv

/-- Mobility formula for `nonlinearModelParams`. -/
@[simp] theorem nonlinearModelParams_M (v : ℝ) :
    nonlinearModelParams.M v = 2 + Real.sin v / 2 := by rfl

/-- Pressure formula for `nonlinearModelParams`. -/
@[simp] theorem nonlinearModelParams_pressure (v : ℝ) :
    nonlinearModelParams.pressure v = v + Real.sin v / 2 := by rfl

/-- Potential formula for `nonlinearModelParams`. -/
@[simp] theorem nonlinearModelParams_W (v : ℝ) :
    nonlinearModelParams.W v = v ^ 2 / 2 - Real.cos v / 2 := by rfl

/-- Capillarity formula for `nonlinearModelParams`. -/
@[simp] theorem nonlinearModelParams_gamma : nonlinearModelParams.gamma = 1 := by rfl

/-- Verification that `nonlinearModelParams` satisfies `AssumptionA ... 2 1 (1 / 2)`. -/
theorem nonlinearModelParams_assumptionA : AssumptionA nonlinearModelParams 2 1 (1 / 2) := by
  have hM_eq : nonlinearModelParams.M = fun v ↦ 2 + Real.sin v / 2 := by rfl
  have hP_eq : nonlinearModelParams.pressure = fun v ↦ v + Real.sin v / 2 := by rfl
  have hM_d : ∀ v, deriv nonlinearModelParams.M v = Real.cos v / 2 := fun v ↦ by
    rw [hM_eq]
    exact (((hasDerivAt_const v (2 : ℝ)).add ((Real.hasDerivAt_sin v).div_const 2)).congr_deriv
      (by ring)).deriv
  have hP_d : ∀ v, deriv nonlinearModelParams.pressure v = 1 + Real.cos v / 2 := fun v ↦ by
    rw [hP_eq]; exact ((hasDerivAt_id v).add ((Real.hasDerivAt_sin v).div_const 2)).deriv
  have hP_d2 : ∀ v, deriv (deriv nonlinearModelParams.pressure) v = -Real.sin v / 2 := fun v ↦ by
    rw [funext hP_d]
    exact (((hasDerivAt_const v (1 : ℝ)).add ((Real.hasDerivAt_cos v).div_const 2)).congr_deriv
      (by ring)).deriv
  exact
    { L_pos := by norm_num, m0_pos := by norm_num, delta_pos := by norm_num
      M_smooth := by rw [hM_eq]; exact contDiff_const.add (Real.contDiff_sin.div_const 2)
      M_deriv_lt := fun v ↦ by
        rw [hM_d v, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [Real.abs_cos_le_one v]
      M_pos_on := fun v _ ↦ by rw [nonlinearModelParams_M]; linarith [Real.neg_one_le_sin v]
      pressure_smooth := by rw [hP_eq]; exact contDiff_id.add (Real.contDiff_sin.div_const 2)
      pressure_deriv_lt := fun v ↦ by
        rw [hP_d v]; have h1 := abs_add_le (1 : ℝ) (Real.cos v / 2)
        have h2 : |Real.cos v / 2| = |Real.cos v| / 2 := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith [Real.abs_cos_le_one v, show |(1 : ℝ)| = 1 by norm_num]
      pressure_secondDeriv_lt := fun v ↦ by
        rw [hP_d2 v, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
        linarith [Real.abs_sin_le_one v]
      pressure_deriv_ge := fun v _ ↦ by rw [hP_d v]; linarith [Real.neg_one_le_cos v] }

/-- Joint non-vacuity witness on `nonlinearModelParams` (`d = 2, N = 2, dx = 1, dt = 1/32,
eps = 1, gamma = 1, theta = 1/2`) with `Ustar.q ≠ 0`, satisfying `ImexStep`,
`RepairedCflCondition`, `StrictPositivityCfl`, `0 < Unext.u j`, and
`discreteEnergy P S Unext < discreteEnergy P S Un`. -/
theorem joint_stability_positivity_witness :
    ∃ (G : PeriodicDiffGrid 2 2)
      (S : SchemeParams 2 2) (Un Ustar Unext : GridState 2 2)
      (theta : ℝ) (uMid : (Fin 2 → ZMod 2) → ℝ),
      let P := nonlinearModelParams
      S.G = G ∧ S.cq = 1 ∧ S.cw = 1 ∧ S.cu = 2 ∧ S.cψ = 2 ∧ S.cp = 2 ∧ S.gamma = P.gamma ∧
      ImexStep P S Un Ustar Unext ∧ Ustar.q ≠ 0 ∧
      (∀ j : Fin 2 → ZMod 2, 0 < Un.u j) ∧
      RepairedCflCondition P S Un Unext theta uMid ∧
      (∀ j : Fin 2 → ZMod 2, StrictPositivityCfl P S Ustar j) ∧
      (∀ j : Fin 2 → ZMod 2, 0 < Unext.u j) ∧
      discreteEnergy P S Unext < discreteEnergy P S Un := by
  let G : PeriodicDiffGrid 2 2 := ⟨by decide, by decide, 1, zero_lt_one⟩
  let P := nonlinearModelParams
  let S := SchemeParams.canonical G 1 (1 / 32) 1 zero_lt_one (by norm_num) zero_lt_one le_rfl
  let qstar : (Fin 2 → ZMod 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ) * sgnGrid j
  let Ustar : GridState 2 2 :=
    { u := fun _ ↦ 1, ψ := fun _ ↦ 0, q := qstar, w := fun _ ↦ 0, p := fun _ ↦ 0 }
  let Un : GridState 2 2 :=
    { u := fun _ ↦ 1, ψ := fun _ ↦ 0,
      q := fun j ↦ (1 + (1 / 32 : ℝ) * (1 / P.M 1 + 8)) • qstar j,
      w := fun _ ↦ 0, p := fun _ ↦ 0 }
  let Unext := correctorEval P S Ustar; let theta : ℝ := 1 / 2
  have hdx1 : S.dx = 1 := rfl; have hdt32 : S.dt = 1 / 32 := rfl
  have heps1 : S.eps = 1 := rfl; have hgam1 : P.gamma = 1 := rfl
  have hA := nonlinearModelParams_assumptionA
  have hW : ContDiff ℝ 2 P.W :=
    (contDiff_W_of_contDiff_pressure P hA.pressure_smooth).of_le (by norm_cast)
  obtain ⟨uMid, huMid_mem, htaylor⟩ := exists_potential_taylor_uMid P hW Un Unext
  have hderiv_bnd : ∀ x : ℝ, 0 ≤ deriv P.pressure x ∧ deriv P.pressure x ≤ 3 / 2 := fun x ↦ by
    have hP_eq : P.pressure = fun y ↦ y + Real.sin y / 2 := funext nonlinearModelParams_pressure
    have hd : deriv P.pressure x = 1 + Real.cos x / 2 := by
      rw [hP_eq]; exact ((hasDerivAt_id x).add ((Real.hasDerivAt_sin x).div_const 2)).deriv
    rw [hd]; constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x]
  have hr : S.r = 1 := SchemeParams.canonical_r zero_lt_one (by norm_num) zero_lt_one le_rfl
  have hstep : ImexStep P S Un Ustar Unext := by
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, correctorEval_spec P S Ustar rfl⟩ <;> intro j
    · simp [Un, Ustar]
    · rw [heps1]; simp [Un, Ustar]
    · have hgrad : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j = 0 := by
        ext α; simp [gradFwd_apply, diffFwd_apply, Ustar]
      have hlap : vecLaplacian S.dx Ustar.q j = (-8 : ℝ) • qstar j := by
        ext α
        have hfn : (fun k ↦ Ustar.q k α) = (1 / 4 : ℝ) • (sgnGrid (d := 2)) := by
          ext k; simp [Ustar, qstar]
        rw [vecLaplacian_apply, hdx1, hfn, laplacian_smul, laplacian_sgnGrid]; simp [qstar]; ring
      rw [hgrad, hlap, show Un.u j = 1 from rfl, hr, heps1, hdt32]; ext α; simp [Un, Ustar]; ring
    · rw [heps1]; simp [Un, Ustar]
    · simp [Un, Ustar]
  have hcfl : RepairedCflCondition P S Un Unext theta uMid := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num) |>.le
    have hsqrt3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num) |>.le
    refine ⟨by norm_num, by norm_num, huMid_mem, fun j ↦ (hderiv_bnd (uMid j)).1,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      have hprod : Real.sqrt 2 * Real.sqrt (deriv P.pressure (uMid j)) ≤ Real.sqrt 3 := by
        have hle := Real.sqrt_le_sqrt (hderiv_bnd (uMid j)).2
        exact (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans_eq
          (by rw [← Real.sqrt_mul (by norm_num)]; norm_num)
      rw [hdx1, hdt32, Nat.cast_ofNat,
        show 4 * Real.sqrt 2 * Real.sqrt (deriv P.pressure (uMid j)) * (1 / 32 / 1) =
          (1 / 8) * (Real.sqrt 2 * Real.sqrt (deriv P.pressure (uMid j))) by ring]
      dsimp [theta]; linarith [hprod, hsqrt3]
    · rw [hdx1, hdt32, Nat.cast_ofNat]; nlinarith [hsqrt2]
    · intro j; rw [hdx1, hdt32, heps1]; linarith [(hderiv_bnd (uMid j)).2]
    · rw [hdx1, hdt32, hgam1]; norm_num [theta]
    · rw [hdx1, hdt32, hgam1]; norm_num [theta]
  have hstrict : ∀ j : Fin 2 → ZMod 2, StrictPositivityCfl P S Ustar j := fun j ↦ by
    rw [strictPositivityCfl_iff]; intro α
    have hpi : P.pressure (Ustar.u (gridShiftIdx j α 1)) - 2 * P.pressure (Ustar.u j) +
        P.pressure (Ustar.u (gridShiftIdx j α (-1))) = 0 := by simp [Ustar]; ring
    rw [hpi, abs_zero, mul_zero, Real.sqrt_zero, add_zero, hdx1, hdt32,
      show |Ustar.q j α| = 1 / 4 by simp [Ustar, qstar, abs_sgnGrid],
      show |Ustar.q (gridShiftIdx j α (-1)) α| = 1 / 4 by simp [Ustar, qstar, abs_sgnGrid]]
    simp [Ustar]; norm_num
  have hpos_next := scheme_u_pos P G zero_lt_one (by norm_num) zero_lt_one le_rfl
    Un Ustar Unext hstep hstrict
  have hM_pos : ∀ j : Fin 2 → ZMod 2, 0 < P.M (Un.u j) := fun j ↦ hA.M_pos (by simp [Un])
  have hstab := discrete_energy_stability_repaired P S Un Ustar Unext uMid hstep
    rfl rfl rfl rfl rfl hM_pos hcfl htaylor
  dsimp only at hstab
  have hdiss1 : 0 ≤ (theta / S.r) * (S.dx ^ 2 * ∑ j : Fin 2 → ZMod 2,
      ∑ β : Fin 2, ‖S.r • gradFwd S.dx (fun k ↦ Ustar.q k β) j‖ ^ 2) := by
    have := S.r_pos; positivity
  have hdiss2 : 0 ≤ (theta / S.s) * (S.dx ^ 2 * ∑ j : Fin 2 → ZMod 2,
      ‖S.s • gradFwd S.dx Ustar.w j‖ ^ 2) := by have := S.s_pos; positivity
  have hflux_pos : 0 < S.dx ^ 2 * ∑ j : Fin 2 → ZMod 2, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) := by
    have hj0 : 0 < ‖Ustar.q (fun _ ↦ 0)‖ ^ 2 / P.M (Un.u (fun _ ↦ 0)) := by
      have hq := norm_sq_const_sgnGrid (1 / 4 : ℝ) (fun _ ↦ 0) (Ustar.q (fun _ ↦ 0))
        fun α ↦ by simp [Ustar, qstar]
      norm_num at hq; rw [hq]; exact div_pos (by norm_num) (hM_pos _)
    exact mul_pos (pow_pos S.dx_pos 2) (Finset.sum_pos'
      (fun j _ ↦ div_nonneg (sq_nonneg _) (hM_pos j).le) ⟨fun _ ↦ 0, Finset.mem_univ _, hj0⟩)
  have hE_lt : discreteEnergy P S Unext < discreteEnergy P S Un := by
    have hdiv_neg : (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt < 0 := by linarith
    have hsub := mul_neg_of_neg_of_pos hdiv_neg S.dt_pos
    rw [div_mul_cancel₀ _ S.dt_pos.ne'] at hsub; linarith
  have hq_ne : Ustar.q ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun q ↦ q (fun _ ↦ 0) 0) h
    simp [Ustar, qstar, show sgnGrid (d := 2) (fun _ ↦ 0) = 1 from by simp [sgnGrid]] at h0
  exact ⟨G, S, Un, Ustar, Unext, theta, uMid, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hstep, hq_ne, fun j ↦ by simp [Un], hcfl, hstrict, hpos_next, hE_lt⟩

/-- Regularized degenerate mobility:
$\mathcal{M}_\delta(u) = \frac{u^4 \mathcal{M}(u)}{\delta \mathcal{M}(u) + u^4}$. -/
noncomputable def regMobility (M : ℝ → ℝ) (delta u : ℝ) : ℝ :=
  u ^ 4 * M u / (delta * M u + u ^ 4)

/-- Explicit defining formula for `regMobility`. -/
theorem regMobility_def (M : ℝ → ℝ) (delta u : ℝ) :
    regMobility M delta u = u ^ 4 * M u / (delta * M u + u ^ 4) := by rfl

/-- Positivity of `regMobility` for `0 < delta`, `0 < u`, and `0 < M u`. -/
theorem regMobility_pos {M : ℝ → ℝ} {delta u : ℝ} (hdelta : 0 < delta) (hu : 0 < u)
    (hM : 0 < M u) : 0 < regMobility M delta u :=
  div_pos (mul_pos (pow_pos hu 4) hM) (add_pos (mul_pos hdelta hM) (pow_pos hu 4))

/-- Upper bound `regMobility M delta u ≤ M u` for `0 ≤ delta` and `0 ≤ M u`. -/
theorem regMobility_le {M : ℝ → ℝ} {delta u : ℝ} (hdelta : 0 ≤ delta) (hM : 0 ≤ M u) :
    regMobility M delta u ≤ M u := by
  rw [regMobility_def]
  have hu4 : 0 ≤ u ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; exact sq_nonneg _
  rcases (add_nonneg (mul_nonneg hdelta hM) hu4).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact hM
  · rw [div_le_iff₀ hpos]; nlinarith [mul_nonneg hdelta (sq_nonneg (M u))]

/-- Positivity of the regularized square-root mobility $\mathcal{M}_\delta(u)$. -/
theorem regMobility_sqrt_pos {delta u : ℝ} (hdelta : 0 < delta) (hu : 0 < u) :
    0 < regMobility Real.sqrt delta u := regMobility_pos hdelta hu (Real.sqrt_pos.mpr hu)

/-- Initial profile for test case Section 4.1 (`main.tex:1563-1575`). -/
noncomputable def u0First (x : ℝ) : ℝ :=
  0.8 - Real.cos (x - Real.pi) + 0.25 * Real.cos (2 * (x - Real.pi))

/-- Explicit defining formula for `u0First`. -/
theorem u0First_def (x : ℝ) :
    u0First x = 0.8 - Real.cos (x - Real.pi) + 0.25 * Real.cos (2 * (x - Real.pi)) := by rfl

/-- Uniform positivity `0.05 ≤ u0First x` (hence `0 < u0First x`). -/
theorem u0First_pos (x : ℝ) : 0.05 ≤ u0First x ∧ 0 < u0First x := by
  rw [show u0First x = 0.5 * (Real.cos (x - Real.pi) - 1) ^ 2 + 0.05 by
    rw [u0First_def, Real.cos_two_mul]; ring]
  exact ⟨by linarith [sq_nonneg (Real.cos (x - Real.pi) - 1)],
    by linarith [sq_nonneg (Real.cos (x - Real.pi) - 1)]⟩

/-- $2\pi$-periodicity of `u0First`. -/
theorem u0First_periodic (x : ℝ) : u0First (x + 2 * Real.pi) = u0First x := by
  simp only [u0First_def, show x + 2 * Real.pi - Real.pi = (x - Real.pi) + 2 * Real.pi by ring,
    show 2 * (x - Real.pi + 2 * Real.pi) = 2 * (x - Real.pi) + (2 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi]

/-- Initial profile for test case Section 4.2 (`main.tex:1590-1605`). -/
noncomputable def u0Second (x : ℝ) : ℝ :=
  0.8 - Real.cos (Real.pi * x) + 0.25 * Real.cos (2 * Real.pi * x)

/-- Explicit defining formula for `u0Second`. -/
theorem u0Second_def (x : ℝ) :
    u0Second x = 0.8 - Real.cos (Real.pi * x) + 0.25 * Real.cos (2 * Real.pi * x) := by rfl

/-- Uniform positivity `0.05 ≤ u0Second x` (hence `0 < u0Second x`). -/
theorem u0Second_pos (x : ℝ) : 0.05 ≤ u0Second x ∧ 0 < u0Second x := by
  rw [show u0Second x = 0.5 * (Real.cos (Real.pi * x) - 1) ^ 2 + 0.05 by
    rw [u0Second_def, show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]; ring]
  exact ⟨by linarith [sq_nonneg (Real.cos (Real.pi * x) - 1)],
    by linarith [sq_nonneg (Real.cos (Real.pi * x) - 1)]⟩

/-- $2$-periodicity of `u0Second`. -/
theorem u0Second_periodic (x : ℝ) : u0Second (x + 2) = u0Second x := by
  simp only [u0Second_def, show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring,
    show 2 * Real.pi * (x + 2) = 2 * Real.pi * x + (2 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi]

/-- Initial profile for test case Section 4.3 (`main.tex:1623-1635`). -/
noncomputable def u0Third (x : ℝ) : ℝ := (x - 0.5) ^ 4 + 0.001

/-- Explicit defining formula for `u0Third`. -/
theorem u0Third_def (x : ℝ) : u0Third x = (x - 0.5) ^ 4 + 0.001 := by rfl

/-- Uniform lower bound `0.001 ≤ u0Third x`. -/
theorem u0Third_ge (x : ℝ) : 0.001 ≤ u0Third x := by
  rw [u0Third_def, show (x - 0.5) ^ 4 = ((x - 0.5) ^ 2) ^ 2 by ring]
  linarith [sq_nonneg ((x - 0.5) ^ 2)]

/-- Strict positivity `0 < u0Third x`. -/
theorem u0Third_pos (x : ℝ) : 0 < u0Third x := lt_of_lt_of_le (by norm_num) (u0Third_ge x)

/-- Initial profile for test case Section 4.4 (`main.tex:1654-1667`). -/
noncomputable def u0Fourth (x : ℝ) : ℝ := 1.0 + 0.005 * Real.sin (Real.pi * x)

/-- Explicit defining formula for `u0Fourth`. -/
theorem u0Fourth_def (x : ℝ) : u0Fourth x = 1.0 + 0.005 * Real.sin (Real.pi * x) := by rfl

/-- Uniform lower bound `0.995 ≤ u0Fourth x`. -/
theorem u0Fourth_ge (x : ℝ) : 0.995 ≤ u0Fourth x := by
  rw [u0Fourth_def]; linarith [Real.neg_one_le_sin (Real.pi * x)]

/-- Strict positivity `0 < u0Fourth x`. -/
theorem u0Fourth_pos (x : ℝ) : 0 < u0Fourth x := lt_of_lt_of_le (by norm_num) (u0Fourth_ge x)

/-- $2$-periodicity of `u0Fourth`. -/
theorem u0Fourth_periodic (x : ℝ) : u0Fourth (x + 2) = u0Fourth x := by
  simp only [u0Fourth_def, show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- Non-constant `d = 2, N = 2` witness for `WellPreparedDiscreteFamily` on
`nonlinearModelParams`, with every field `(u, ψ, q, w, p)` nontrivial and non-constant. -/
theorem wellPreparedDiscreteFamily_nonconst_witness :
    ∃ (G : PeriodicDiffGrid 2 2) (U : ℝ → GridState 2 2) (C eps0 : ℝ),
      G.dx = 1 ∧ WellPreparedDiscreteFamily nonlinearModelParams G U C eps0 ∧
      (∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
        (U eps).u (fun _ ↦ 0) ≠ (U eps).u (Function.update (fun _ ↦ 0) 0 1) ∧
        (U eps).ψ ≠ 0 ∧ (U eps).q ≠ 0 ∧ (U eps).w ≠ 0 ∧ (U eps).p ≠ 0) := by
  let G : PeriodicDiffGrid 2 2 := ⟨by decide, by decide, 1, zero_lt_one⟩
  let P := nonlinearModelParams
  let uVal : (Fin 2 → ZMod 2) → ℝ := fun j ↦ 1 + (1 / 4 : ℝ) * sgnGrid j
  let pVal : (Fin 2 → ZMod 2) → EuclideanSpace ℝ (Fin 2) := gradFwd G.dx uVal
  let ψVal : (Fin 2 → ZMod 2) → ℝ := fun j ↦ -P.gamma * divBwd G.dx pVal j
  let qVal : (Fin 2 → ZMod 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ -P.M (uVal j) • gradFwd G.dx (fun k ↦ P.pressure (uVal k) + ψVal k) j
  let U : ℝ → GridState 2 2 := fun eps ↦
    { u := uVal, ψ := ψVal, q := qVal,
      w := fun j ↦ -divBwd G.dx qVal j + eps * sgnGrid j, p := pVal }
  have hpVal : ∀ j (α : Fin 2), pVal j α = (-1 / 2 : ℝ) * sgnGrid j := fun j α ↦ by
    have hgrad : gradFwd G.dx uVal j α =
        gradFwd 1 (fun k ↦ (1 : ℝ) + (1 / 4 : ℝ) * sgnGrid k) j α := rfl
    rw [show pVal j α = gradFwd 1 uVal j α from rfl, gradFwd_apply, diffFwd_apply,
      show uVal (gridShiftIdx j α 1) - uVal j =
        (1 / 4 : ℝ) * (sgnGrid (gridShiftIdx j α 1) - sgnGrid j) by dsimp [uVal]; ring,
      sgnGrid_shift j α (Or.inl rfl)]
    ring
  have hψVal : ∀ j, ψVal j = 2 * sgnGrid j := fun j ↦ by
    have hdiv : divBwd G.dx pVal j = -2 * sgnGrid j := by
      rw [divBwd_apply, show G.dx = 1 from rfl]
      have hterm : ∀ α : Fin 2, diffBwd 1 α (fun k ↦ pVal k α) j = -sgnGrid j := fun α ↦ by
        rw [diffBwd_apply, hpVal j α, hpVal (gridShiftIdx j α (-1)) α,
          sgnGrid_shift j α (Or.inr rfl)]
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    simp only [ψVal, hdiv, P, nonlinearModelParams_gamma]; ring
  have hM_ge : ∀ v : ℝ, (3 / 2 : ℝ) ≤ P.M v ∧ P.M v ≤ 5 / 2 := fun v ↦ by
    simp only [P, nonlinearModelParams_M]
    constructor <;> linarith [Real.neg_one_le_sin v, Real.sin_le_one v]
  have hu_bnd : ∀ j, |uVal j| ≤ 5 / 4 := fun j ↦ by
    have hle : |uVal j| ≤ |1| + |(1 / 4 : ℝ) * sgnGrid j| := abs_add_le _ _
    rw [abs_mul, abs_sgnGrid, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_one] at hle
    linarith
  have hg_bnd : ∀ k, |P.pressure (uVal k) + ψVal k| ≤ 4 := fun k ↦ by
    have hp : |P.pressure (uVal k)| ≤ 7 / 4 := by
      rw [show P.pressure (uVal k) = uVal k + Real.sin (uVal k) / 2 from
        nonlinearModelParams_pressure _]
      have h1 := abs_add_le (uVal k) (Real.sin (uVal k) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith [hu_bnd k, Real.abs_sin_le_one (uVal k)]
    have hψ : |ψVal k| ≤ 2 := by
      rw [hψVal k, abs_mul, abs_sgnGrid, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (P.pressure (uVal k)) (ψVal k)]
  have hq_norm : ∀ j, ‖qVal j‖ ≤ 20 * Real.sqrt 2 := fun j ↦ by
    have hgrad := norm_gradFwd_le (d := 2) (N := 2) zero_lt_one (by norm_num) hg_bnd j
    rw [Nat.cast_ofNat, div_one] at hgrad
    have hMabs : |P.M (uVal j)| ≤ 5 / 2 := abs_le.mpr
      ⟨by linarith [(hM_ge (uVal j)).1], (hM_ge (uVal j)).2⟩
    have hnorm : ‖qVal j‖ = |P.M (uVal j)| *
        ‖gradFwd G.dx (fun k ↦ P.pressure (uVal k) + ψVal k) j‖ := by
      simp only [qVal, norm_smul, Real.norm_eq_abs, abs_neg]
    rw [hnorm]
    calc |P.M (uVal j)| * ‖gradFwd G.dx (fun k ↦ P.pressure (uVal k) + ψVal k) j‖
        ≤ (5 / 2 : ℝ) * (2 * Real.sqrt 2 * 4) :=
          mul_le_mul hMabs hgrad (norm_nonneg _) (by norm_num)
      _ = 20 * Real.sqrt 2 := by ring
  have hw_bnd : ∀ {eps : ℝ}, 0 < eps → eps ≤ 1 → ∀ j, |(U eps).w j| ≤ 161 :=
    fun {eps} hp hl j ↦ by
      have hdiv := abs_divBwd_le (d := 2) (N := 2) zero_lt_one hq_norm j
      have hsqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num) |>.le
      have hdiv' : |divBwd G.dx qVal j| ≤ 160 := by
        calc |divBwd G.dx qVal j| ≤ (2 * (2 : ℝ) / 1) * (20 * Real.sqrt 2) := by
              simpa [G, div_one] using hdiv
          _ = 80 * Real.sqrt 2 := by ring
          _ ≤ 160 := by linarith
      have htri := abs_add_le (-divBwd G.dx qVal j) (eps * sgnGrid j)
      rw [abs_neg, abs_mul, abs_sgnGrid, mul_one, abs_of_pos hp] at htri
      have hw : (U eps).w j = -divBwd G.dx qVal j + eps * sgnGrid j := rfl
      rw [hw]; linarith
  refine ⟨G, U, 100000, 1, rfl, ⟨by norm_num, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro eps hp hl j
    have heq : divBwd G.dx (U eps).q j + (U eps).w j = eps * sgnGrid j := by
      change divBwd G.dx qVal j + (-divBwd G.dx qVal j + eps * sgnGrid j) = eps * sgnGrid j
      ring
    rw [heq, abs_mul, abs_sgnGrid, mul_one, abs_of_pos hp]; linarith
  · intro eps hp hl j
    have heq : (U eps).q j + P.M ((U eps).u j) •
        gradFwd G.dx (fun k ↦ P.pressure ((U eps).u k) + (U eps).ψ k) j = 0 := by
      change -P.M (uVal j) • gradFwd G.dx (fun k ↦ P.pressure (uVal k) + ψVal k) j +
        P.M (uVal j) • gradFwd G.dx (fun k ↦ P.pressure (uVal k) + ψVal k) j = 0
      simp
    rw [heq, norm_zero]; positivity
  · intro eps hp hl j
    have heq : (U eps).ψ j + P.gamma * divBwd G.dx (U eps).p j = 0 := by
      change -P.gamma * divBwd G.dx pVal j + P.gamma * divBwd G.dx pVal j = 0; ring
    rw [heq, abs_zero]; positivity
  · intro eps hp hl j
    have heq : (U eps).p j - gradFwd G.dx (U eps).u j = 0 := by
      change pVal j - gradFwd G.dx uVal j = 0; simp [pVal]
    rw [heq, norm_zero]; positivity
  · intro eps hp hl
    have hcell : ∀ j : Fin 2 → ZMod 2,
        P.W ((U eps).u j) + (eps * ((U eps).ψ j) ^ 2) / 2 + (eps * ‖(U eps).q j‖ ^ 2) / 2 +
          (eps * ((U eps).w j) ^ 2) / 2 + (P.gamma * ‖(U eps).p j‖ ^ 2) / 2 ≤ 20000 :=
      fun j ↦ by
        have hW : P.W ((U eps).u j) ≤ 2 := by
          have hu2 : ((U eps).u j) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
            rw [← sq_abs ((U eps).u j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hu_bnd j) 2
          rw [show P.W ((U eps).u j) = ((U eps).u j) ^ 2 / 2 - Real.cos ((U eps).u j) / 2 from
            nonlinearModelParams_W _]
          linarith [Real.neg_one_le_cos ((U eps).u j)]
        have hψ2 : eps * ((U eps).ψ j) ^ 2 / 2 ≤ 2 := by
          have hsq : ((U eps).ψ j) ^ 2 = 4 := by
            change (ψVal j) ^ 2 = 4; rw [hψVal j, mul_pow, sgnGrid_sq]; norm_num
          rw [hsq]; nlinarith
        have hq2 : eps * ‖(U eps).q j‖ ^ 2 / 2 ≤ 400 := by
          have hsq : ‖(U eps).q j‖ ^ 2 ≤ 800 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hq_norm j) 2
            rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
          nlinarith
        have hw2 : eps * ((U eps).w j) ^ 2 / 2 ≤ 15000 := by
          have hsq : ((U eps).w j) ^ 2 ≤ 161 ^ 2 := by
            rw [← sq_abs ((U eps).w j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hw_bnd hp hl j) 2
          nlinarith
        have hp2 : P.gamma * ‖(U eps).p j‖ ^ 2 / 2 ≤ 1 := by
          have hsq : ‖(U eps).p j‖ ^ 2 = 1 / 2 := by
            have h := norm_sq_const_sgnGrid (-1 / 2 : ℝ) j ((U eps).p j) (hpVal j)
            norm_num at h; exact h
          rw [hsq, show P.gamma = 1 from nonlinearModelParams_gamma]; norm_num
        linarith
    have hcard : (Finset.univ : Finset (Fin 2 → ZMod 2)).card = 4 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
    have hsum : ∑ j : Fin 2 → ZMod 2,
        (P.W ((U eps).u j) + (eps * ((U eps).ψ j) ^ 2) / 2 + (eps * ‖(U eps).q j‖ ^ 2) / 2 +
          (eps * ((U eps).w j) ^ 2) / 2 + (P.gamma * ‖(U eps).p j‖ ^ 2) / 2) ≤ 80000 :=
      (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq (by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num)
    rw [show G.dx ^ 2 = 1 from by simp [G]]; dsimp only; linarith
  · intro eps hp hl
    let j0 : Fin 2 → ZMod 2 := fun _ ↦ 0
    let j1 : Fin 2 → ZMod 2 := Function.update j0 0 1
    have hs0 : sgnGrid j0 = 1 := by simp [sgnGrid, j0]
    have hs1 : sgnGrid j1 = -1 := by
      have hj01 : j1 = gridShiftIdx j0 0 1 := by
        ext α; by_cases h : α = 0
        · subst h; simp [j1, j0]
        · simp [j1, j0, h]
      rw [hj01, sgnGrid_shift j0 0 (Or.inl rfl), hs0]
    have hu_ne : (U eps).u j0 ≠ (U eps).u j1 := by
      change uVal j0 ≠ uVal j1; dsimp [uVal]; rw [hs0, hs1]; norm_num
    have hψ_ne : (U eps).ψ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun f ↦ f j0) h
      change ψVal j0 = 0 at h0; rw [hψVal j0, hs0] at h0; norm_num at h0
    have hp_ne : (U eps).p ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun f ↦ f j0 0) h
      change pVal j0 0 = 0 at h0; rw [hpVal j0 0, hs0] at h0; norm_num at h0
    have hdiff_q : ∀ k (α : Fin 2), sgnGrid k = 1 →
        (3 / 2 : ℝ) * 3 < qVal k α ∧ qVal (gridShiftIdx k α (-1)) α < -((3 / 2 : ℝ) * 3) := by
      intro k α hk
      have hu_range : ∀ m, (3 / 4 : ℝ) ≤ uVal m ∧ uVal m ≤ 5 / 4 := fun m ↦ by
        have hm := abs_sgnGrid m
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hm with h1 | h1 <;>
          simp only [uVal, h1] <;> constructor <;> norm_num
      have hgap : ∀ x y : ℝ, (3 / 4 : ℝ) ≤ x → x ≤ 5 / 4 → (3 / 4 : ℝ) ≤ y → y ≤ 5 / 4 →
          (3 : ℝ) < (P.pressure x + 2) - (P.pressure y - 2) := fun x y hx1 hx2 hy1 hy2 ↦ by
        rw [nonlinearModelParams_pressure, nonlinearModelParams_pressure]
        have hsx : 0 < Real.sin x :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
        have hsy : Real.sin y ≤ 1 := Real.sin_le_one y
        linarith
      have hk_sh : sgnGrid (gridShiftIdx k α (-1)) = -1 := by
        rw [sgnGrid_shift k α (Or.inr rfl), hk]
      have hsh2 : gridShiftIdx (gridShiftIdx k α (-1)) α 1 = k := by
        rw [gridShiftIdx_add]; simp
      have hg1 : gradFwd G.dx (fun m ↦ P.pressure (uVal m) + ψVal m) k α < -3 := by
        rw [gradFwd_apply, diffFwd_apply, show G.dx = 1 from rfl, div_one, hψVal k, hk, mul_one,
          hψVal (gridShiftIdx k α 1), sgnGrid_shift k α (Or.inl rfl), hk, mul_neg_one]
        have hgap1 := hgap (uVal k) (uVal (gridShiftIdx k α 1))
          (hu_range k).1 (hu_range k).2 (hu_range _).1 (hu_range _).2
        linarith
      have hg2 : (3 : ℝ) < gradFwd G.dx (fun m ↦ P.pressure (uVal m) + ψVal m)
          (gridShiftIdx k α (-1)) α := by
        rw [gradFwd_apply, diffFwd_apply, show G.dx = 1 from rfl, div_one, hsh2,
          hψVal k, hk, mul_one, hψVal (gridShiftIdx k α (-1)), hk_sh, mul_neg_one]
        exact hgap (uVal k) (uVal (gridShiftIdx k α (-1)))
          (hu_range k).1 (hu_range k).2 (hu_range _).1 (hu_range _).2
      have hq1 : qVal k α = -P.M (uVal k) *
          gradFwd G.dx (fun m ↦ P.pressure (uVal m) + ψVal m) k α := rfl
      have hq2 : qVal (gridShiftIdx k α (-1)) α = -P.M (uVal (gridShiftIdx k α (-1))) *
          gradFwd G.dx (fun m ↦ P.pressure (uVal m) + ψVal m) (gridShiftIdx k α (-1)) α := rfl
      constructor
      · rw [hq1]; nlinarith [(hM_ge (uVal k)).1]
      · rw [hq2]; nlinarith [(hM_ge (uVal (gridShiftIdx k α (-1)))).1]
    have hq_ne : (U eps).q ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun f ↦ f j0 0) h
      have hpos := (hdiff_q j0 0 hs0).1
      change qVal j0 0 = 0 at h0; linarith
    have hw_ne : (U eps).w ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun f ↦ f j0) h
      have hdiv : 18 < divBwd G.dx qVal j0 := by
        rw [divBwd_apply, show G.dx = 1 from rfl]
        have ht : ∀ α : Fin 2, 9 < diffBwd 1 α (fun k ↦ qVal k α) j0 := fun α ↦ by
          rw [diffBwd_apply, div_one]; linarith [(hdiff_q j0 α hs0).1, (hdiff_q j0 α hs0).2]
        have hsum := Finset.sum_lt_sum_of_nonempty ⟨(0 : Fin 2), Finset.mem_univ _⟩
          fun α _ ↦ ht α
        have hconst : ∑ _α : Fin 2, (9 : ℝ) = 18 := by norm_num
        linarith
      have hw0 : (U eps).w j0 = -divBwd G.dx qVal j0 + eps * sgnGrid j0 := rfl
      have hzero : (U eps).w j0 = 0 := h0
      rw [hs0, mul_one] at hw0; linarith
    exact ⟨hu_ne, hψ_ne, hq_ne, hw_ne, hp_ne⟩

private noncomputable def fourthModel : ModelParams where
  M u := u ^ 3
  pressure := id
  W u := u ^ 2 / 2
  gamma := 1
  gamma_pos := zero_lt_one
  W_deriv u := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by simp)

/-- Well-prepared initial data instantiation (`WellPreparedFamily`) for `u0Fourth` on `[0, 2]`
with $\mathcal{M}(u) = u^3$, $\Pi(u) = u$,
$\gamma = 1$, exact zero relaxation residuals, Bochner integrability, and uniform energy bound. -/
theorem u0Fourth_wellPreparedFamily :
    ∃ (P : ModelParams) (ψ0 w0 : ℝ → (EuclideanSpace ℝ (Fin 1)) → ℝ)
      (q0 p0 : ℝ → (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)) (C eps0 : ℝ),
      P.M = (fun u ↦ u ^ 3) ∧ P.pressure = id ∧ P.gamma = 1 ∧
      WellPreparedFamily P 0 2 (fun _ x ↦ u0Fourth (x 0)) ψ0 w0 q0 p0 C eps0 := by
  let P := fourthModel
  let u1 : ℝ → ℝ := u0Fourth
  let du1 : ℝ → ℝ := fun t ↦ 0.005 * Real.pi * Real.cos (Real.pi * t)
  let ψ1 : ℝ → ℝ := fun t ↦ 0.005 * Real.pi ^ 2 * Real.sin (Real.pi * t)
  let dg1 : ℝ → ℝ := fun t ↦ 0.005 * Real.pi * (1 + Real.pi ^ 2) * Real.cos (Real.pi * t)
  let q1 : ℝ → ℝ := fun t ↦ -(u1 t) ^ 3 * dg1 t
  let w1 : ℝ → ℝ := fun t ↦
    3 * (u1 t) ^ 2 * du1 t * dg1 t - (u1 t) ^ 3 * (0.005 * Real.pi ^ 2 * (1 + Real.pi ^ 2) *
      Real.sin (Real.pi * t))
  let u0 : ℝ → (EuclideanSpace ℝ (Fin 1)) → ℝ := fun _ x ↦ u1 (x 0)
  let ψ0 : ℝ → (EuclideanSpace ℝ (Fin 1)) → ℝ := fun _ x ↦ ψ1 (x 0)
  let w0 : ℝ → (EuclideanSpace ℝ (Fin 1)) → ℝ := fun _ x ↦ w1 (x 0)
  let q0 : ℝ → (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x ↦ WithLp.toLp 2 fun _ ↦ q1 (x 0)
  let p0 : ℝ → (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x ↦ WithLp.toLp 2 fun _ ↦ du1 (x 0)
  have hu1_d : ∀ t : ℝ, HasDerivAt u1 (du1 t) t := fun t ↦ by
    have h := (hasDerivAt_const t (1.0 : ℝ)).add
      (((Real.hasDerivAt_sin (Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul Real.pi)).const_mul 0.005)
    refine h.congr_deriv ?_; simp only [du1, mul_one]; ring
  have hdu1_d : ∀ t : ℝ, HasDerivAt du1 (-ψ1 t) t := fun t ↦ by
    have h := ((Real.hasDerivAt_cos (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)).const_mul (0.005 * Real.pi)
    refine h.congr_deriv ?_; simp only [ψ1, mul_one]; ring
  have hψ1_d : ∀ t : ℝ, HasDerivAt ψ1 (0.005 * Real.pi ^ 3 * Real.cos (Real.pi * t)) t :=
    fun t ↦ by
      have h := ((Real.hasDerivAt_sin (Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul Real.pi)).const_mul (0.005 * Real.pi ^ 2)
      refine h.congr_deriv ?_; simp only [mul_one]; ring
  have hdg1_d : ∀ t : ℝ,
      HasDerivAt dg1 (-0.005 * Real.pi ^ 2 * (1 + Real.pi ^ 2) * Real.sin (Real.pi * t)) t :=
    fun t ↦ by
      have h := ((Real.hasDerivAt_cos (Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul Real.pi)).const_mul (0.005 * Real.pi * (1 + Real.pi ^ 2))
      refine h.congr_deriv ?_; simp only [mul_one]; ring
  have hq1_d : ∀ t : ℝ, HasDerivAt q1 (-w1 t) t := fun t ↦ by
    have hneg : HasDerivAt (fun s ↦ -(u1 s) ^ 3) (-3 * (u1 t) ^ 2 * du1 t) t := by
      have hp := ((hu1_d t).pow 3).neg
      refine hp.congr_deriv ?_; ring
    have hmul := hneg.mul (hdg1_d t)
    refine hmul.congr_deriv ?_; simp only [w1]; ring
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (α : Fin 1),
      (x + t • EuclideanSpace.single α (1 : ℝ)) 0 = x 0 + t := fun x t α ↦ by
    have hα : α = 0 := Subsingleton.elim α 0; subst hα; simp
  have hper_arg : ∀ (x : EuclideanSpace ℝ (Fin 1)) (α : Fin 1),
      (x + (2 - 0 : ℝ) • EuclideanSpace.single α (1 : ℝ)) 0 = x 0 + 2 :=
    fun x α ↦ by simpa [sub_zero] using hcoord x 2 α
  have hsin2 : ∀ y : ℝ, Real.sin (Real.pi * (y + 2)) = Real.sin (Real.pi * y) := fun y ↦ by
    rw [show Real.pi * (y + 2) = Real.pi * y + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hcos2 : ∀ y : ℝ, Real.cos (Real.pi * (y + 2)) = Real.cos (Real.pi * y) := fun y ↦ by
    rw [show Real.pi * (y + 2) = Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi]
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x : EuclideanSpace ℝ (Fin 1) | ∀ α : Fin 1, (0 : ℝ) < x α ∧ x α < 2}
  let e := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  have hΩ_eq : Ω = e.symm ⁻¹' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 2) := by
    ext x; simp [Ω, e]
  have hΩ_meas : MeasurableSet Ω := by
    rw [hΩ_eq]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage e.symm.measurable
  have hΩ_vol : MeasureTheory.volume Ω = ENNReal.ofReal 2 := by
    rw [hΩ_eq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 1)).measure_preimage_equiv, Real.volume_pi_Ioo]
    simp
  have hΩ_ne_top : MeasureTheory.volume Ω ≠ (⊤ : ENNReal) := by rw [hΩ_vol]; simp
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 := hx 0
    have hnorm : ‖x‖ = |x 0| := by
      have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      rw [← sq_abs (x 0)] at hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnorm, abs_le]; exact ⟨by linarith [hx0.1], hx0.2.le⟩
  let piB : ℝ := Real.pi + 1
  have hpiB : 0 ≤ piB := by positivity
  have hu1_bnd : ∀ t : ℝ, |u1 t| ≤ 2 := fun t ↦ by
    have hu4 : u1 t = 1 + 0.005 * Real.sin (Real.pi * t) := by
      rw [show u1 t = u0Fourth t from rfl, u0Fourth_def]; norm_num
    rw [hu4]
    have := Real.abs_sin_le_one (Real.pi * t)
    linarith [abs_add_le (1 : ℝ) (0.005 * Real.sin (Real.pi * t)),
      show |0.005 * Real.sin (Real.pi * t)| ≤ 1 by
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith]
  have hdu1_bnd : ∀ t : ℝ, |du1 t| ≤ piB := fun t ↦ by
    dsimp [du1]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos Real.pi_pos]
    have := Real.abs_cos_le_one (Real.pi * t)
    dsimp [piB]; nlinarith [Real.pi_pos]
  have hψ1_bnd : ∀ t : ℝ, |ψ1 t| ≤ piB ^ 2 := fun t ↦ by
    dsimp [ψ1]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow, abs_of_pos Real.pi_pos]
    have := Real.abs_sin_le_one (Real.pi * t)
    dsimp [piB]; nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  have hdg1_bnd : ∀ t : ℝ, |dg1 t| ≤ piB ^ 3 := fun t ↦ by
    have hpi2 : 1 + Real.pi ^ 2 ≤ piB ^ 2 := by dsimp [piB]; nlinarith [Real.pi_pos]
    have h0 : 0 < 0.005 * Real.pi * (1 + Real.pi ^ 2) := by positivity
    dsimp [dg1]; rw [abs_mul, abs_of_pos h0]
    have hc := Real.abs_cos_le_one (Real.pi * t)
    have hpi1 : 0.005 * Real.pi ≤ piB := by dsimp [piB]; linarith [Real.pi_pos]
    calc 0.005 * Real.pi * (1 + Real.pi ^ 2) * |Real.cos (Real.pi * t)|
        ≤ (piB * piB ^ 2) * 1 := by gcongr
      _ = piB ^ 3 := by ring
  have hq1_bnd : ∀ t : ℝ, |q1 t| ≤ 8 * piB ^ 3 := fun t ↦ by
    dsimp [q1]; rw [abs_mul, abs_neg, abs_pow]
    calc |u1 t| ^ 3 * |dg1 t| ≤ 2 ^ 3 * piB ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu1_bnd t) 3) (hdg1_bnd t) (abs_nonneg _)
            (by norm_num)
      _ = 8 * piB ^ 3 := by ring
  have hw1_bnd : ∀ t : ℝ, |w1 t| ≤ 20 * piB ^ 4 := fun t ↦ by
    have h1 : |3 * (u1 t) ^ 2 * du1 t * dg1 t| ≤ 12 * piB ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      have hsq : |u1 t| ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (abs_nonneg _) (hu1_bnd t) 2).trans_eq (by norm_num)
      have hm1 : 3 * |u1 t| ^ 2 * |du1 t| ≤ 3 * 4 * piB := by
        gcongr; exact hdu1_bnd t
      calc 3 * |u1 t| ^ 2 * |du1 t| * |dg1 t| ≤ (3 * 4 * piB) * piB ^ 3 :=
            mul_le_mul hm1 (hdg1_bnd t) (abs_nonneg _) (by positivity)
        _ = 12 * piB ^ 4 := by ring
    have h2 : |(u1 t) ^ 3 * (0.005 * Real.pi ^ 2 * (1 + Real.pi ^ 2) *
        Real.sin (Real.pi * t))| ≤ 8 * piB ^ 4 := by
      have hpi2 : 1 + Real.pi ^ 2 ≤ piB ^ 2 := by dsimp [piB]; nlinarith [Real.pi_pos]
      have h0 : 0 < 0.005 * Real.pi ^ 2 * (1 + Real.pi ^ 2) := by positivity
      rw [abs_mul, abs_pow, abs_mul, abs_of_pos h0]
      have hcu : |u1 t| ^ 3 ≤ 8 :=
        (pow_le_pow_left₀ (abs_nonneg _) (hu1_bnd t) 3).trans_eq (by norm_num)
      have hfac : 0.005 * Real.pi ^ 2 * (1 + Real.pi ^ 2) * |Real.sin (Real.pi * t)| ≤ piB ^ 4 := by
        have hs := Real.abs_sin_le_one (Real.pi * t)
        have hpi2' : 0.005 * Real.pi ^ 2 ≤ piB ^ 2 := by
          dsimp [piB]; nlinarith [Real.pi_pos, sq_nonneg Real.pi]
        calc 0.005 * Real.pi ^ 2 * (1 + Real.pi ^ 2) * |Real.sin (Real.pi * t)|
            ≤ (piB ^ 2 * piB ^ 2) * 1 := by gcongr
          _ = piB ^ 4 := by ring
      exact mul_le_mul hcu hfac (by positivity) (by norm_num)
    exact (abs_sub _ _).trans (by linarith)
  let B : ℝ := 2 + piB ^ 4 / 2 + (8 * piB ^ 3) ^ 2 / 2 + (20 * piB ^ 4) ^ 2 / 2 + piB ^ 2 / 2
  have hB_nn : 0 ≤ B := by positivity
  have hderiv_at_0 : ∀ (g : ℝ → ℝ) (d x0 : ℝ), HasDerivAt g d x0 →
      deriv (fun t : ℝ ↦ g (x0 + t)) 0 = d := fun g d x0 hg ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ x0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add x0
    have hg0 : HasDerivAt g d (x0 + 0) := by simpa using hg
    have hc := (hg0.comp (0 : ℝ) ha).congr_deriv (by ring)
    exact hc.deriv
  have hΩ_int : ∀ eps : ℝ, MeasureTheory.IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
      P.W (u0 eps x) + (eps * (ψ0 eps x) ^ 2) / 2 + (eps * ‖q0 eps x‖ ^ 2) / 2 +
        (eps * (w0 eps x) ^ 2) / 2 + (P.gamma * ‖p0 eps x‖ ^ 2) / 2) Ω := fun eps ↦ by
    have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hcu1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ u1 (x 0)) := by
      dsimp [u1, u0Fourth]
      exact continuous_const.add (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul hx0)))
    have hcdu1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ du1 (x 0)) := by
      dsimp [du1]
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hx0))
    have hcψ1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ1 (x 0)) := by
      dsimp [ψ1]
      exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hx0))
    have hcdg1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ dg1 (x 0)) := by
      dsimp [dg1]
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hx0))
    have htoLp : Continuous (@WithLp.toLp 2 (Fin 1 → ℝ)) :=
      PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)
    have hcq : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ q0 eps x) := by
      have hq1_c : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ q1 (x 0)) :=
        (hcu1.pow 3).neg.mul hcdg1
      exact htoLp.comp (continuous_pi fun _ ↦ hq1_c)
    have hcp : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ p0 eps x) :=
      htoLp.comp (continuous_pi fun _ ↦ hcdu1)
    have hc_int : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        P.W (u0 eps x) + (eps * (ψ0 eps x) ^ 2) / 2 + (eps * ‖q0 eps x‖ ^ 2) / 2 +
          (eps * (w0 eps x) ^ 2) / 2 + (P.gamma * ‖p0 eps x‖ ^ 2) / 2) := by
      have hcw1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ w1 (x 0)) :=
        (((continuous_const.mul (hcu1.pow 2)).mul hcdu1).mul hcdg1).sub
          ((hcu1.pow 3).mul (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul hx0))))
      have hW_c : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ P.W (u0 eps x)) :=
        (hcu1.pow 2).div_const 2
      exact ((((hW_c.add ((continuous_const.mul (hcψ1.pow 2)).div_const 2)).add
        ((continuous_const.mul ((hcq.norm).pow 2)).div_const 2)).add
        ((continuous_const.mul (hcw1.pow 2)).div_const 2)).add
        ((continuous_const.mul ((hcp.norm).pow 2)).div_const 2))
    exact hc_int.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall 0 2)
      hΩ_meas hΩ_sub hΩ_ne_top
  have hdiff_at_0 : ∀ (g : ℝ → ℝ) (d x0 : ℝ), HasDerivAt g d x0 →
      DifferentiableAt ℝ (fun t : ℝ ↦ g (x0 + t)) 0 := fun g d x0 hg ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ x0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add x0
    have hg0 : HasDerivAt g d (x0 + 0) := by simpa using hg
    exact (hg0.comp (0 : ℝ) ha).differentiableAt
  refine ⟨P, ψ0, w0, q0, p0, 2 * B, 1, rfl, rfl, rfl,
    ⟨by norm_num, by positivity, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro eps _ _ x α
    have h0 : (x + (2 - 0 : ℝ) • EuclideanSpace.single α (1 : ℝ)) 0 = x 0 + 2 := hper_arg x α
    change u1 ((x + (2 - 0 : ℝ) • EuclideanSpace.single α (1 : ℝ)) 0) = u1 (x 0)
    rw [h0]; exact u0Fourth_periodic (x 0)
  · intro eps _ _ x α; simp only [ψ0, ψ1, hper_arg x α, hsin2]
  · intro eps _ _ x α; ext β; simp only [q0, q1, u1, dg1, hper_arg x α, u0Fourth_periodic, hcos2]
  · intro eps _ _ x α; simp only [w0, w1, u1, du1, dg1, hper_arg x α, u0Fourth_periodic, hsin2,
      hcos2]
  · intro eps _ _ x α; ext β; simp only [p0, du1, hper_arg x α, hcos2]
  · intro eps _ _ x α
    have hf : (fun t : ℝ ↦ u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) =
        fun t ↦ u1 (x 0 + t) := by ext t; simp only [u0, hcoord x t α]
    rw [hf]; exact hdiff_at_0 u1 (du1 (x 0)) (x 0) (hu1_d (x 0))
  · intro eps _ _ x α
    have hf : (fun t : ℝ ↦ ψ0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) =
        fun t ↦ ψ1 (x 0 + t) := by ext t; simp only [ψ0, hcoord x t α]
    rw [hf]; exact hdiff_at_0 ψ1 _ (x 0) (hψ1_d (x 0))
  · intro eps _ _ x α
    have hf : (fun t : ℝ ↦ P.pressure (u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) +
        ψ0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) =
        fun t ↦ u1 (x 0 + t) + ψ1 (x 0 + t) := by
      ext t; simp only [P, fourthModel, id_eq, u0, ψ0, hcoord x t α]
    rw [hf]; exact hdiff_at_0 (fun s ↦ u1 s + ψ1 s) _ (x 0) ((hu1_d (x 0)).add (hψ1_d (x 0)))
  · intro eps _ _ x α
    have hf : (fun t : ℝ ↦ q0 eps (x + t • EuclideanSpace.single α (1 : ℝ)) α) =
        fun t ↦ q1 (x 0 + t) := by ext t; simp only [q0, hcoord x t α]
    rw [hf]; exact hdiff_at_0 q1 (-w1 (x 0)) (x 0) (hq1_d (x 0))
  · intro eps _ _ x α
    have hf : (fun t : ℝ ↦ p0 eps (x + t • EuclideanSpace.single α (1 : ℝ)) α) =
        fun t ↦ du1 (x 0 + t) := by ext t; simp only [p0, hcoord x t α]
    rw [hf]; exact hdiff_at_0 du1 (-ψ1 (x 0)) (x 0) (hdu1_d (x 0))
  · intro eps _ _ x
    rw [Fin.sum_univ_one]
    have hd : deriv (fun t : ℝ ↦ q0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ)) 0) 0 =
        -w1 (x 0) := by
      have hf : (fun t : ℝ ↦ q0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ)) 0) =
          fun t ↦ q1 (x 0 + t) := by ext t; simp only [q0, hcoord x t 0]
      rw [hf]; exact hderiv_at_0 q1 (-w1 (x 0)) (x 0) (hq1_d (x 0))
    rw [hd]; change |-w1 (x 0) + w1 (x 0)| ≤ (2 * B) * eps
    rw [neg_add_cancel, abs_zero]; positivity
  · intro eps _ _ x
    have h0 : (WithLp.toLp 2 fun α : Fin 1 ↦ deriv (fun t : ℝ ↦
        P.pressure (u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) +
          ψ0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) 0) =
        WithLp.toLp 2 fun _ : Fin 1 ↦ dg1 (x 0) := by
      ext α
      have hα : α = 0 := Subsingleton.elim α 0; subst hα
      have hf : (fun t : ℝ ↦ P.pressure (u0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ))) +
          ψ0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ))) =
          fun t ↦ u1 (x 0 + t) + ψ1 (x 0 + t) := by
        ext t; simp only [P, fourthModel, id_eq, u0, ψ0, hcoord x t 0]
      change deriv (fun t : ℝ ↦ P.pressure (u0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ))) +
        ψ0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ))) 0 = dg1 (x 0)
      rw [hf]
      have hd := hderiv_at_0 (fun s ↦ u1 s + ψ1 s) (du1 (x 0) +
        0.005 * Real.pi ^ 3 * Real.cos (Real.pi * x 0)) (x 0)
        ((hu1_d (x 0)).add (hψ1_d (x 0)))
      rw [hd]; simp only [du1, dg1]; ring
    rw [h0]
    have hsum : q0 eps x + P.M (u0 eps x) • WithLp.toLp 2 (fun _ : Fin 1 ↦ dg1 (x 0)) = 0 := by
      ext α; simp [q0, q1, u0, P, fourthModel]
    rw [hsum, norm_zero]; positivity
  · intro eps _ _ x
    rw [Fin.sum_univ_one]
    have hd : deriv (fun t : ℝ ↦ p0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ)) 0) 0 =
        -ψ1 (x 0) := by
      have hf : (fun t : ℝ ↦ p0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ)) 0) =
          fun t ↦ du1 (x 0 + t) := by ext t; simp only [p0, hcoord x t 0]
      rw [hf]; exact hderiv_at_0 du1 (-ψ1 (x 0)) (x 0) (hdu1_d (x 0))
    rw [hd]; change |ψ1 (x 0) + 1 * -ψ1 (x 0)| ≤ (2 * B) * eps
    rw [one_mul, add_neg_cancel, abs_zero]; positivity
  · intro eps _ _ x
    have h0 : (WithLp.toLp 2 fun α : Fin 1 ↦
        deriv (fun t : ℝ ↦ u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) 0) = p0 eps x := by
      ext α
      have hα : α = 0 := Subsingleton.elim α 0; subst hα
      have hf : (fun t : ℝ ↦ u0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ))) =
          fun t ↦ u1 (x 0 + t) := by ext t; simp only [u0, hcoord x t 0]
      change deriv (fun t : ℝ ↦ u0 eps (x + t • EuclideanSpace.single 0 (1 : ℝ))) 0 = p0 eps x 0
      rw [hf, hderiv_at_0 u1 (du1 (x 0)) (x 0) (hu1_d (x 0))]
    rw [h0, sub_self, norm_zero]; positivity
  · intro eps _ _; exact hΩ_int eps
  · intro eps hp hl
    rw [continuousEnergy_def]
    have hpt : ∀ x ∈ Ω,
        P.W (u0 eps x) + (eps * (ψ0 eps x) ^ 2) / 2 + (eps * ‖q0 eps x‖ ^ 2) / 2 +
          (eps * (w0 eps x) ^ 2) / 2 + (P.gamma * ‖p0 eps x‖ ^ 2) / 2 ≤ B := fun x _ ↦ by
      have hW : P.W (u0 eps x) ≤ 2 := by
        rw [show P.W (u0 eps x) = (u1 (x 0)) ^ 2 / 2 from rfl]
        have hsq : (u1 (x 0)) ^ 2 ≤ 4 := by
          rw [← sq_abs (u1 (x 0))]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hu1_bnd (x 0)) 2).trans_eq (by norm_num)
        linarith
      have hψ2 : eps * (ψ0 eps x) ^ 2 / 2 ≤ piB ^ 4 / 2 := by
        have hsq : (ψ0 eps x) ^ 2 ≤ piB ^ 4 := by
          change (ψ1 (x 0)) ^ 2 ≤ piB ^ 4
          rw [← sq_abs (ψ1 (x 0))]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hψ1_bnd (x 0)) 2).trans_eq (by ring)
        nlinarith [sq_nonneg piB]
      have hq2 : eps * ‖q0 eps x‖ ^ 2 / 2 ≤ (8 * piB ^ 3) ^ 2 / 2 := by
        have hsq : ‖q0 eps x‖ ^ 2 = (q1 (x 0)) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        have hle : (q1 (x 0)) ^ 2 ≤ (8 * piB ^ 3) ^ 2 := by
          rw [← sq_abs (q1 (x 0))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hq1_bnd (x 0)) 2
        nlinarith [sq_nonneg (8 * piB ^ 3)]
      have hw2 : eps * (w0 eps x) ^ 2 / 2 ≤ (20 * piB ^ 4) ^ 2 / 2 := by
        have hle : (w1 (x 0)) ^ 2 ≤ (20 * piB ^ 4) ^ 2 := by
          rw [← sq_abs (w1 (x 0))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hw1_bnd (x 0)) 2
        nlinarith [sq_nonneg (20 * piB ^ 4)]
      have hp2 : P.gamma * ‖p0 eps x‖ ^ 2 / 2 ≤ piB ^ 2 / 2 := by
        have hsq : ‖p0 eps x‖ ^ 2 = (du1 (x 0)) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        have hle : (du1 (x 0)) ^ 2 ≤ piB ^ 2 := by
          rw [← sq_abs (du1 (x 0))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdu1_bnd (x 0)) 2
        rw [show P.gamma = 1 from rfl, hsq]; linarith
      dsimp [B]; linarith
    have hmono := MeasureTheory.setIntegral_mono_on (μ := MeasureTheory.volume)
      (s := Ω) (hΩ_int eps) (MeasureTheory.integrableOn_const hΩ_ne_top) hΩ_meas hpt
    have hcst : ∫ _x in Ω, B ∂MeasureTheory.volume = (MeasureTheory.volume Ω).toReal * B := by
      simp [MeasureTheory.measureReal_def, smul_eq_mul]
    rw [hcst, hΩ_vol, ENNReal.toReal_ofReal (by norm_num)] at hmono
    exact hmono

/-- Dynamic non-trivial witness instantiating `asymptotic_preserving_property` on
`nonlinearModelParams` (`d = 2, N = 2`) with a non-zero decaying divergence-free flux mode
`q^{n,ε} ≠ 0` and exact `ImexStep` evolution for all `n : ℕ` and `ε ∈ (0, 1]`. -/
theorem asymptotic_preserving_witness :
    ∃ (G : PeriodicDiffGrid 2 2) (S : SchemeParams 2 2)
      (U Ustar : ℕ → ℝ → GridState 2 2) (U0 Ustar0 : ℕ → GridState 2 2) (C_n : ℕ → ℝ)
      (C_wp eps0 M_high K_der : ℝ),
      S.G = G ∧ S.cq = 1 ∧ S.cw = 1 ∧ S.cu = 2 ∧ S.cψ = 2 ∧ S.cp = 2 ∧
      S.gamma = nonlinearModelParams.gamma ∧ 0 < eps0 ∧ eps0 ≤ 1 ∧
      (∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → (U 0 eps).q ≠ 0 ∧ (Ustar 0 eps).q ≠ 0) ∧
      WellPreparedDiscreteFamily nonlinearModelParams G (U 0) C_wp eps0 ∧
      (∀ n : ℕ, AsymptoticExpansion (U n) (U0 n) (C_n n) eps0) ∧
      (∀ n : ℕ, AsymptoticExpansion (Ustar n) (Ustar0 n) (C_n n) eps0) ∧
      (∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin 2 → ZMod 2,
        0 ≤ (U n eps).u j) ∧
      (∀ n : ℕ, ∀ j : Fin 2 → ZMod 2, nonlinearModelParams.M ((U0 n).u j) ≤ M_high) ∧
      (∃ heps0_le : eps0 ≤ 1, ∀ n : ℕ, ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
        ImexStep nonlinearModelParams (S.withEps eps hpos (hle.trans heps0_le))
          (U n eps) (Ustar n eps) (U (n + 1) eps)) ∧
      (∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin 2 → ZMod 2,
        ‖vecLaplacian S.dx (Ustar n eps).q j‖ ≤ K_der) ∧
      (∀ n : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin 2 → ZMod 2,
        ‖gradFwd S.dx (laplacian S.dx (divBwd S.dx (Ustar n eps).q)) j‖ ≤ K_der) := by
  let G : PeriodicDiffGrid 2 2 := ⟨by decide, by decide, 1, zero_lt_one⟩
  let P := nonlinearModelParams
  let S := SchemeParams.canonical G 1 1 1 zero_lt_one zero_lt_one zero_lt_one le_rfl
  let qDF : (Fin 2 → ZMod 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ WithLp.toLp 2 fun α ↦ if α = 0 then (if j 1 = 0 then (1 : ℝ) else -1) else 0
  let lam : ℝ → ℝ := fun eps ↦ eps / (eps + (1 / P.M 1 + 4))
  let mkQ : ℕ → ℝ → GridState 2 2 := fun n eps ↦
    { u := fun _ ↦ 1, ψ := fun _ ↦ 0,
      q := fun j ↦ (eps * lam eps ^ n) • qDF j,
      w := fun _ ↦ 0, p := fun _ ↦ 0 }
  let Ueq : GridState 2 2 :=
    { u := fun _ ↦ 1, ψ := fun _ ↦ 0, q := fun _ ↦ 0, w := fun _ ↦ 0, p := fun _ ↦ 0 }
  let U : ℕ → ℝ → GridState 2 2 := fun n eps ↦ mkQ n eps
  let Ustar : ℕ → ℝ → GridState 2 2 := fun n eps ↦ mkQ (n + 1) eps
  have hM1_pos : 0 < P.M 1 := nonlinearModelParams_assumptionA.M_pos zero_le_one
  have hlam_bnd : ∀ {eps : ℝ}, 0 < eps → eps ≤ 1 → 0 < lam eps ∧ lam eps ≤ 1 :=
    fun {eps} hp _ ↦ by
      have hden : 0 < eps + (1 / P.M 1 + 4) := by positivity
      exact ⟨div_pos hp hden, (div_le_one hden).mpr (by linarith [one_div_pos.mpr hM1_pos])⟩
  have hqDF_norm : ∀ j : Fin 2 → ZMod 2, ‖qDF j‖ = 1 := fun j ↦ by
    have hsq : ‖qDF j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (if (0 : Fin 2) = 0 then (if j 1 = 0 then (1 : ℝ) else -1) else 0) ^ 2 +
        (if (1 : Fin 2) = 0 then (if j 1 = 0 then (1 : ℝ) else -1) else 0) ^ 2 = 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10]; split_ifs <;> norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have hqDF_div : ∀ j : Fin 2 → ZMod 2, divBwd S.dx qDF j = 0 := fun j ↦ by
    rw [divBwd_apply, Fin.sum_univ_two, show S.dx = 1 from rfl]
    have h0 : diffBwd 1 0 (fun k ↦ qDF k 0) j = 0 := by
      have hcoord1 : (gridShiftIdx j 0 (-1)) 1 = j 1 := gridShiftIdx_apply_ne j (by decide) (-1)
      rw [diffBwd_apply]
      change (qDF j 0 - qDF (gridShiftIdx j 0 (-1)) 0) / 1 = 0
      simp only [qDF, ↓reduceIte, hcoord1]; ring
    have h1 : diffBwd 1 1 (fun k ↦ qDF k 1) j = 0 := by
      rw [diffBwd_apply]
      change (qDF j 1 - qDF (gridShiftIdx j 1 (-1)) 1) / 1 = 0
      simp [qDF]
    rw [h0, h1, add_zero]
  have hqDF_lap : ∀ j : Fin 2 → ZMod 2, vecLaplacian S.dx qDF j = (-4 : ℝ) • qDF j := fun j ↦ by
    ext α; rw [vecLaplacian_apply, show S.dx = 1 from rfl, laplacian_eq_stencil, Fin.sum_univ_two]
    by_cases hα : α = 0
    · subst hα
      have ht0 : (qDF (gridShiftIdx j 0 1) 0 - 2 * qDF j 0 + qDF (gridShiftIdx j 0 (-1)) 0) /
          1 ^ 2 = 0 := by
        have h1 : (gridShiftIdx j 0 1) 1 = j 1 := gridShiftIdx_apply_ne j (by decide) 1
        have h2 : (gridShiftIdx j 0 (-1)) 1 = j 1 := gridShiftIdx_apply_ne j (by decide) (-1)
        simp only [qDF, ↓reduceIte, h1, h2]; ring
      have ht1 : (qDF (gridShiftIdx j 1 1) 0 - 2 * qDF j 0 + qDF (gridShiftIdx j 1 (-1)) 0) /
          1 ^ 2 = -4 * qDF j 0 := by
        have h1 : (gridShiftIdx j 1 1) 1 = j 1 + 1 := gridShiftIdx_apply_self j 1 1
        have h2 : (gridShiftIdx j 1 (-1)) 1 = j 1 + 1 := by
          rw [gridShiftIdx_apply_self]; congr 1
        simp only [qDF, ↓reduceIte, h1, h2]
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (j 1) with hz | hz <;>
          simp [hz, show (1 : ZMod 2) ≠ 0 from by decide,
            show (1 : ZMod 2) + 1 = 0 from by decide] <;>
          ring
      rw [ht0, ht1, zero_add]; rfl
    · have hα1 : α = 1 := by fin_cases α <;> simp_all
      subst hα1; simp [qDF]
  have hdiv_mkQ : ∀ n eps j, divBwd S.dx (mkQ n eps).q j = 0 := fun n eps j ↦ by
    rw [divBwd_apply, show S.dx = 1 from rfl]
    have hsum : ∀ α : Fin 2, diffBwd 1 α (fun k ↦ (mkQ n eps).q k α) j =
        (eps * lam eps ^ n) * diffBwd 1 α (fun k ↦ qDF k α) j := fun α ↦ by
      rw [diffBwd_apply, diffBwd_apply]; simp only [mkQ, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hsum, ← Finset.mul_sum]
    have hd0 := hqDF_div j
    rw [divBwd_apply, show S.dx = 1 from rfl] at hd0
    rw [hd0, mul_zero]
  have hlap_mkQ : ∀ n eps j, vecLaplacian S.dx (mkQ n eps).q j =
      (-4 * (eps * lam eps ^ n)) • qDF j := fun n eps j ↦ by
    ext α
    have hcomp : (fun k ↦ (mkQ n eps).q k α) = (eps * lam eps ^ n) • (fun k ↦ qDF k α) := by
      ext k; simp [mkQ]
    rw [vecLaplacian_apply, hcomp, laplacian_smul, ← vecLaplacian_apply, hqDF_lap j]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hExp : ∀ n : ℕ, AsymptoticExpansion (U n) Ueq 1 1 := fun n ↦
    { C_nonneg := zero_le_one, eps0_pos := zero_lt_one
      u_bound := fun _ _ j ↦ by simp only [U, mkQ, Ueq, sub_self, abs_zero]; positivity
      ψ_bound := fun _ _ j ↦ by simp only [U, mkQ, Ueq, sub_self, abs_zero]; positivity
      q_bound := fun hp hl j ↦ by
        simp only [U, mkQ, Ueq, sub_zero, norm_smul, Real.norm_eq_abs, hqDF_norm j, mul_one]
        have hlb := hlam_bnd hp hl
        rw [abs_mul, abs_of_pos hp, abs_of_pos (pow_pos hlb.1 n)]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hlb.1.le hlb.2) hp.le).trans_eq
          (by ring)
      w_bound := fun _ _ j ↦ by simp only [U, mkQ, Ueq, sub_self, abs_zero]; positivity
      p_bound := fun _ _ j ↦ by simp only [U, mkQ, Ueq, sub_self, norm_zero]; positivity }
  refine ⟨G, S, U, Ustar, (fun _ ↦ Ueq), (fun _ ↦ Ueq), (fun _ ↦ 1), 100, 1, 3, 4,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, zero_lt_one, le_rfl,
    ?_, ?_, hExp, fun n ↦ hExp (n + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro eps hp hl
    have hlb := hlam_bnd hp hl
    constructor <;> intro h
    · have h0 := congrArg (fun f ↦ f (fun _ ↦ 0) 0) h
      simp [U, mkQ, qDF] at h0; linarith
    · have h0 := congrArg (fun f ↦ f (fun _ ↦ 0) 0) h
      simp [Ustar, mkQ, qDF] at h0
      exact h0.elim hp.ne' hlb.1.ne'
  · refine ⟨by norm_num, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
    · intro eps hp hl j
      rw [show G.dx = S.dx from rfl, hdiv_mkQ 0 eps j]
      simp only [U, mkQ, zero_add, abs_zero]; positivity
    · intro eps hp hl j
      have hgrad : gradFwd G.dx (fun k ↦ P.pressure ((U 0 eps).u k) + (U 0 eps).ψ k) j = 0 := by
        ext α; simp [U, mkQ, gradFwd_apply, diffFwd_apply]
      rw [hgrad, smul_zero, add_zero, show (U 0 eps).q j = (eps * 1) • qDF j by simp [U, mkQ],
        norm_smul, Real.norm_eq_abs, hqDF_norm j, mul_one, mul_one, abs_of_pos hp]; linarith
    · intro eps _ _ j
      simp only [U, mkQ, divBwd_apply, diffBwd_apply, PiLp.zero_apply, sub_self, zero_div,
        Finset.sum_const_zero, mul_zero, zero_add, abs_zero]
      positivity
    · intro eps _ _ j
      have h0 : (U 0 eps).p j - gradFwd G.dx (U 0 eps).u j = 0 := by
        ext α; simp [U, mkQ, gradFwd_apply, diffFwd_apply]
      rw [h0, norm_zero]; positivity
    · intro eps hp hl
      have hcell : ∀ j : Fin 2 → ZMod 2,
          P.W ((U 0 eps).u j) + (eps * ((U 0 eps).ψ j) ^ 2) / 2 +
            (eps * ‖(U 0 eps).q j‖ ^ 2) / 2 + (eps * ((U 0 eps).w j) ^ 2) / 2 +
            (P.gamma * ‖(U 0 eps).p j‖ ^ 2) / 2 ≤ 2 := fun j ↦ by
        have hq : ‖(U 0 eps).q j‖ ^ 2 ≤ 1 := by
          have := (hExp 0).q_bound hp hl j
          simp only [Ueq, sub_zero] at this
          have hle : ‖(U 0 eps).q j‖ ≤ 1 := this.trans (by linarith)
          rw [← one_pow 2]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hW : P.W 1 ≤ 1 := by
          simp only [P, nonlinearModelParams_W]; linarith [Real.neg_one_le_cos 1]
        change P.W 1 + eps * 0 ^ 2 / 2 + eps * ‖(U 0 eps).q j‖ ^ 2 / 2 + eps * 0 ^ 2 / 2 +
          P.gamma * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 2 ≤ 2
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
          add_zero, norm_zero]
        nlinarith
      have hcard : (Finset.univ : Finset (Fin 2 → ZMod 2)).card = 4 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2 → ZMod 2))) fun j _ ↦
        hcell j
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
      rw [show G.dx ^ 2 = 1 from by simp [G]]; dsimp only; linarith
  · intro n eps _ _ j; simp [U, mkQ]
  · intro n j; simp [Ueq, nonlinearModelParams_M]; linarith [Real.sin_le_one 1]
  · refine ⟨le_rfl, fun n {eps} hpos hle ↦ ?_⟩
    let Se := S.withEps eps hpos (hle.trans le_rfl)
    have hdt : Se.dt = 1 := rfl; have hdx : Se.dx = 1 := rfl
    have heps : Se.eps = eps := rfl
    have hr : Se.r = 1 := SchemeParams.canonical_r zero_lt_one zero_lt_one hpos _
    have hgam : Se.gamma = 1 := rfl
    have hdiv_star : ∀ j, divBwd Se.dx (Ustar n eps).q j = 0 := hdiv_mkQ (n + 1) eps
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> intro j
    · simp [U, Ustar, mkQ]
    · simp only [U, Ustar, mkQ]; rw [heps, hdiv_star j]; ring
    · have hgrad : gradFwd Se.dx (fun k ↦ P.pressure ((Ustar n eps).u k) +
          (Ustar n eps).ψ k) j = 0 := by
        ext α; simp [Ustar, mkQ, gradFwd_apply, diffFwd_apply]
      rw [hdt, heps, hr, hgrad, smul_zero, add_zero, SchemeParams.withEps_dx,
        hlap_mkQ (n + 1) eps j]
      have hden_ne : eps + (1 / P.M 1 + 4) ≠ 0 := by positivity
      have hscalar : (eps * lam eps ^ (n + 1) - eps * lam eps ^ n) =
          -(1 / eps) * ((1 / P.M 1) * (eps * lam eps ^ (n + 1)) -
            (-4 * (eps * lam eps ^ (n + 1)))) := by
        rw [pow_succ]; dsimp [lam]; field_simp [hpos.ne', hden_ne]; ring
      ext α
      simp only [U, Ustar, mkQ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_mul]
      calc eps * lam eps ^ (n + 1) * (qDF j).ofLp α - eps * lam eps ^ n * (qDF j).ofLp α
          = (eps * lam eps ^ (n + 1) - eps * lam eps ^ n) * (qDF j).ofLp α := by ring
        _ = (-(1 / eps) * ((1 / P.M 1) * (eps * lam eps ^ (n + 1)) -
              (-4 * (eps * lam eps ^ (n + 1))))) * (qDF j).ofLp α := by rw [hscalar]
        _ = -(1 / eps) * (1 / P.M 1 * (eps * lam eps ^ (n + 1) * (qDF j).ofLp α) -
              -4 * (eps * lam eps ^ (n + 1)) * (qDF j).ofLp α) := by ring
    · simp [U, Ustar, mkQ, divBwd_apply, diffBwd_apply]
    · simp [U, Ustar, mkQ]
    · rw [hdiv_star j]; simp [U, Ustar, mkQ, sub_self, zero_div, diffFwd_apply]
    · rw [hdiv_star j]; simp [U, Ustar, mkQ, sub_self, zero_div]
    · have hgrad : gradFwd Se.dx (fun k ↦ P.pressure ((Ustar n eps).u k) +
          (Ustar n eps).ψ k) j = 0 := by
        ext α; simp [Ustar, mkQ, gradFwd_apply, diffFwd_apply]
      rw [hgrad, add_zero]; simp [U, Ustar, mkQ]
    · simp [U, Ustar, mkQ, divBwd_apply, diffBwd_apply]
    · ext α; simp [U, Ustar, mkQ, gradFwd_apply, diffFwd_apply, vecLaplacian_apply]
  · intro n eps hp hl j
    rw [hlap_mkQ (n + 1) eps j, norm_smul, Real.norm_eq_abs, hqDF_norm j, mul_one,
      show |-4 * (eps * lam eps ^ (n + 1))| = 4 * (eps * lam eps ^ (n + 1)) from by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hlb := hlam_bnd hp hl
        rw [abs_of_pos (mul_pos hp (pow_pos hlb.1 (n + 1)))]]
    have hlb := hlam_bnd hp hl
    have hle1 : eps * lam eps ^ (n + 1) ≤ 1 := by
      have := pow_le_one₀ hlb.1.le hlb.2 (n := n + 1)
      nlinarith
    linarith
  · intro n eps hp hl j
    have h0 : divBwd S.dx (Ustar n eps).q = 0 := funext (hdiv_mkQ (n + 1) eps)
    have hz : gradFwd S.dx (laplacian S.dx (divBwd S.dx (Ustar n eps).q)) j = 0 := by
      rw [h0]; ext α; simp [gradFwd_apply, diffFwd_apply]
    rw [hz, norm_zero]; norm_num

/-- Direct non-vacuity instantiation of `asymptotic_preserving_property` (Theorem 3.3,
`main.tex:936-1040`) on `nonlinearModelParams` (`d = 2, N = 2`) with non-zero decaying flux
`q^{n,ε} ≠ 0`, confirming that the updated hypothesis set jointly satisfies and yields the
conclusions of `asymptotic_preserving_property` without needing an assumed intermediate expansion
or uniform mobility upper bound. -/
theorem asymptotic_preserving_property_witness :
    ∃ (G : PeriodicDiffGrid 2 2) (S : SchemeParams 2 2)
      (U Ustar : ℕ → ℝ → GridState 2 2) (U0 Ustar0 : ℕ → GridState 2 2)
      (C_n : ℕ → ℝ) (C_wp eps0 K_der : ℝ),
      let P := nonlinearModelParams
      S.G = G ∧ S.cq = 1 ∧ S.cw = 1 ∧ S.cu = 2 ∧ S.cψ = 2 ∧ S.cp = 2 ∧
      S.gamma = P.gamma ∧ 0 < eps0 ∧ eps0 ≤ 1 ∧
      (∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → (U 0 eps).q ≠ 0 ∧ (Ustar 0 eps).q ≠ 0) ∧
      WellPreparedDiscreteFamily P G (U 0) C_wp eps0 ∧
      (∀ n : ℕ, AsymptoticExpansion (U n) (U0 n) (C_n n) eps0) ∧
      (∀ n : ℕ, ∃ Cstar : ℝ, AsymptoticExpansion (Ustar n) (Ustar0 n) Cstar eps0) ∧
      (∀ n : ℕ, ∀ j : Fin 2 → ZMod 2,
        ((U0 (n + 1)).u j - (U0 n).u j) / S.dt + divBwd S.dx (Ustar0 n).q j = 0) ∧
      (∀ n : ℕ, ∀ j : Fin 2 → ZMod 2, (U0 n).p j = gradFwd S.dx (U0 n).u j) ∧
      (∀ n : ℕ, ∃ C_eps : ℝ, 0 ≤ C_eps ∧
        ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin 2 → ZMod 2,
          let M_max := Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩
            (fun k ↦ P.M ((U0 n).u k))
          ‖(Ustar n eps).q j -
              (-P.M ((U0 n).u j) • gradFwd S.dx (fun k ↦ P.pressure ((U0 n).u k) -
                  P.gamma * laplacian S.dx (U0 n).u k) j)‖ ≤
            ((S.cq + S.cw) * M_max * K_der) * S.dx + C_eps * eps) := by
  obtain ⟨G, S, U, Ustar, U0, _, C_n, C_wp, eps0, _, K_der,
    hG, hcq, hcw, hcu, hcψ, hcp, hgam, heps0_pos, heps0_le, hq_ne,
    hWP, hExp, _, hu_nn, _, ⟨heps0_le', hStep⟩, hLap_q, hGradLapDiv_q⟩ :=
    asymptotic_preserving_witness
  obtain ⟨Ustar0, hExpStar, hLim, _, _, hCons, hGrad, _⟩ :=
    asymptotic_preserving_property nonlinearModelParams_assumptionA heps0_le' (hG ▸ hWP) hExp hu_nn
      hStep hLap_q hGradLapDiv_q
  exact ⟨G, S, U, Ustar, U0, Ustar0, C_n, C_wp, eps0, K_der,
    hG, hcq, hcw, hcu, hcψ, hcp, hgam, heps0_pos, heps0_le, hq_ne,
    hWP, hExp, hExpStar, hLim, hGrad, hCons⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2609_05939

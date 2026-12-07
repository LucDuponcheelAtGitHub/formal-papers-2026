module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wang, Zhaoyang Yin, "Normalized
   solutions to critical and supercritical Schrödinger equations in a ball", arXiv:2610.04935,
   https://arxiv.org/abs/2610.04935v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04935.RadialReduction
public import Papers.arxiv_2610_04935.RadialShootingEnergy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Critical Fowler Transformation, Energy Quotient Bound, and Uniform Mass Bound

This module formalizes Section 2.1 of `arXiv:2610.04935`: the critical radial shooting reduction,
the critical Fowler change of variables and non-autonomous energy `H(t)`, the exact identity
relating the `L²` mass at a shooting zero `R = e^T` to the quotient `H(T) / η(T)` (Lemma 2.2),
the uniform bound `0 ≤ H(t) / η(t) ≤ C_N` via Gronwall on `(0, η₀]` and coercivity on `[η₀, ∞)`
(Proposition 2.3), and the uniform mass bound and large-mass nonexistence for radial normalized
solutions on `B₁ ⊂ ℝ^N` (`N ≥ 3`) at the Sobolev critical power (Theorem 1.1 and Remark 1.2).

## Main declarations

* `Papers.arxiv_2610_04935.critShootSol`, `Papers.arxiv_2610_04935.critShootSol_ode`:
  normalized critical radial shooting solution `v_γ` on `ℝ`.
* `Papers.arxiv_2610_04935.critRescaleProfile`,
  `Papers.arxiv_2610_04935.isRadialDirichletSol_critRescaleProfile`,
  `Papers.arxiv_2610_04935.exists_critShootSol_of_isRadialDirichletSol`: bijection between
  nontrivial classical radial Dirichlet solutions on `B₁` and positive zeros of `critShootSol`.
* `Papers.arxiv_2610_04935.critFowlerW`, `Papers.arxiv_2610_04935.critFowlerEta`,
  `Papers.arxiv_2610_04935.critFowlerEnergy`: critical Fowler variables `(w, η)` and energy `H`.
* `Papers.arxiv_2610_04935.lem_mass_at_zero_eq_quotient`: Lemma 2.2
  (`ballMass u = |𝕊^{N-1}| H / η`).
* `Papers.arxiv_2610_04935.prop_crit_fowler_quotient_bound`: Proposition 2.3 (`0 ≤ H/η ≤ C_N`).
* `Papers.arxiv_2610_04935.thm_main_critical_mass_bound`: Theorem 1.1 (`ballMass u ≤ ρ_N` and
  nonexistence for `ρ > ρ_N`).
* `Papers.arxiv_2610_04935.rem_oneDim_critical_mass_bound`: Remark 1.2 one-dimensional radial
  profile mass bound.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 184–214, 318–500;
  `\label{thm:main}`).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Critical Shooting Solution and Rescaling Bijection -/

/-- The critical normalized radial shooting solution `v_γ` solving
`v'' + ((N - 1) / r) v' + γ v + |v|^(4 / (N - 2)) v = 0` with `v(0) = 1`, `v'(0) = 0`. -/
noncomputable def critShootSol (N : ℕ) (γ : ℝ) : ℝ → ℝ :=
  radialShootSol N (sobolevCritPower N) γ 1 1

/-- Unapplied unfolding identity for `critShootSol`. -/
theorem critShootSol_def (N : ℕ) (γ : ℝ) :
    critShootSol N γ = radialShootSol N (sobolevCritPower N) γ 1 1 := by rfl

/-- Pointwise evaluation of `critShootSol`. -/
@[simp]
theorem critShootSol_apply (N : ℕ) (γ r : ℝ) :
    critShootSol N γ r = radialShootSol N (sobolevCritPower N) γ 1 1 r := by rfl

/-- Global `C²` regularity of `critShootSol N γ` on `ℝ`. -/
theorem contDiff_two_critShootSol {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    ContDiff ℝ 2 (critShootSol N γ) :=
  contDiff_two_radialShootSol hN (one_lt_sobolevCritPower hN) hγ zero_le_one 1

/-- Even symmetry of `critShootSol N γ` on `ℝ`. -/
theorem even_critShootSol {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    Function.Even (critShootSol N γ) :=
  even_radialShootSol hN (one_lt_sobolevCritPower hN) hγ zero_le_one 1

/-- Initial value `critShootSol N γ 0 = 1`. -/
theorem critShootSol_zero {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    critShootSol N γ 0 = 1 :=
  radialShootSol_zero hN (one_lt_sobolevCritPower hN) hγ zero_le_one 1

/-- Initial derivative `deriv (critShootSol N γ) 0 = 0`. -/
theorem deriv_critShootSol_zero {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    deriv (critShootSol N γ) 0 = 0 :=
  deriv_radialShootSol_zero hN (one_lt_sobolevCritPower hN) hγ zero_le_one 1

/-- Second derivative at the origin `-(N : ℝ) * v_γ''(0) = γ + 1`. -/
private lemma deriv_two_critShootSol_zero {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    -(N : ℝ) * deriv (deriv (critShootSol N γ)) 0 = γ + 1 := by
  have h := deriv_two_radialShootSol_zero hN (one_lt_sobolevCritPower hN) hγ zero_le_one 1
  rw [← critShootSol_def, powerNonlin_one_right, mul_one, mul_one] at h
  exact h

/-- Critical shooting ODE `v'' + ((N - 1)/r) v' + γ v + |v|^(4/(N - 2)) v = 0` for `r > 0`. -/
theorem critShootSol_ode {N : ℕ} {γ r : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) (hr : 0 < r) :
    deriv (deriv (critShootSol N γ)) r +
      ((N : ℝ) - 1) / r * deriv (critShootSol N γ) r +
      γ * critShootSol N γ r +
      |critShootSol N γ r| ^ (4 / ((N : ℝ) - 2)) * critShootSol N γ r = 0 := by
  have h := radialShootSol_ode hN (one_lt_sobolevCritPower hN) hγ zero_le_one 1 hr
  rw [← critShootSol_def, one_mul, powerNonlin_def, sobolevCritPower_sub_one hN] at h
  exact h

/-- Rescaled Euclidean profile `u(x) = R^((N - 2) / 2) v_γ(R ‖x‖)` on `ℝ^N`. -/
noncomputable def critRescaleProfile (N : ℕ) (γ R : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  R ^ critAlpha N * critShootSol N γ (R * ‖x‖)

/-- Unapplied unfolding identity for `critRescaleProfile`. -/
theorem critRescaleProfile_def (N : ℕ) (γ R : ℝ) :
    critRescaleProfile N γ R = fun x ↦ R ^ critAlpha N * critShootSol N γ (R * ‖x‖) := by rfl

/-- Pointwise evaluation of `critRescaleProfile`. -/
@[simp]
theorem critRescaleProfile_apply (N : ℕ) (γ R : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    critRescaleProfile N γ R x = R ^ critAlpha N * critShootSol N γ (R * ‖x‖) := by rfl

private lemma critAlpha_mul_sobolevCritPower {N : ℕ} (hN : 3 ≤ N) :
    critAlpha N * sobolevCritPower N = critAlpha N + 2 := by
  calc
    critAlpha N * sobolevCritPower N
      = critAlpha N * (sobolevCritPower N - 1) + critAlpha N := by ring
    _ = critAlpha N * (4 / ((N : ℝ) - 2)) + critAlpha N := by rw [sobolevCritPower_sub_one hN]
    _ = critAlpha N + 2 := by linarith [critAlpha_mul_four_div hN]

private lemma rpow_critAlpha_sobolevCritPower {N : ℕ} (hN : 3 ≤ N) {R : ℝ} (hR : 0 < R) :
    (R ^ critAlpha N) ^ sobolevCritPower N = R ^ critAlpha N * R ^ 2 := by
  rw [← Real.rpow_mul hR.le, critAlpha_mul_sobolevCritPower hN, Real.rpow_add hR, Real.rpow_two]

private lemma rescaled_oneDim_profile_props {N : ℕ} {γ R : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ)
    (hR : 0 < R) :
    let v : ℝ → ℝ := fun r ↦ R ^ critAlpha N * critShootSol N γ (R * r)
    ContDiff ℝ 2 v ∧
      Function.Even v ∧
      deriv v 0 = 0 ∧
      (∀ r > 0, -deriv (deriv v) r - ((N : ℝ) - 1) / r * deriv v r + (-γ * R ^ 2) * v r =
        powerNonlin (sobolevCritPower N) (v r)) ∧
      (-(N : ℝ) * deriv (deriv v) 0 + (-γ * R ^ 2) * v 0 =
        powerNonlin (sobolevCritPower N) (v 0)) := by
  intro v
  let y := critShootSol N γ
  have hy2 : ContDiff ℝ 2 y := contDiff_two_critShootSol hN hγ
  have hy1 : ContDiff ℝ 1 y := hy2.of_le one_le_two
  have hdy1 : ContDiff ℝ 1 (deriv y) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) y from hy2)).2.2
  have hv2 : ContDiff ℝ 2 v :=
    contDiff_const.mul (hy2.comp (contDiff_const.mul contDiff_id))
  have heven : Function.Even v := fun r ↦ by
    dsimp [v]
    rw [mul_neg, even_critShootSol hN hγ (R * r)]
  have hdv : deriv v = fun r ↦ R ^ critAlpha N * R * deriv y (R * r) := funext fun r ↦ by
    have hd_in : HasDerivAt (fun s ↦ y (R * s)) (deriv y (R * r) * R) r :=
      (hy1.differentiable one_ne_zero (R * r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul R) |>.congr_deriv (by ring)
    exact ((hd_in.const_mul (R ^ critAlpha N)).congr_deriv (by ring)).deriv
  have hd2v : ∀ r, deriv (deriv v) r = R ^ critAlpha N * R ^ 2 * deriv (deriv y) (R * r) := by
    intro r
    rw [hdv]
    have hd_in : HasDerivAt (fun s ↦ deriv y (R * s)) (deriv (deriv y) (R * r) * R) r :=
      (hdy1.differentiable one_ne_zero (R * r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul R) |>.congr_deriv (by ring)
    exact ((hd_in.const_mul (R ^ critAlpha N * R)).congr_deriv (by ring)).deriv
  have hdv0 : deriv v 0 = 0 := by
    rw [hdv]
    dsimp [y]
    rw [mul_zero, deriv_critShootSol_zero hN hγ, mul_zero]
  have hp1 : 1 < sobolevCritPower N := one_lt_sobolevCritPower hN
  have hRα_pos : 0 < R ^ critAlpha N := Real.rpow_pos_of_pos hR _
  refine ⟨hv2, heven, hdv0, ?_, ?_⟩
  · intro r hr
    have hode := radialShootSol_ode hN hp1 hγ zero_le_one 1 (mul_pos hR hr)
    rw [← critShootSol_def, one_mul] at hode
    have hdrift : ((N : ℝ) - 1) / r * (R ^ critAlpha N * R * deriv y (R * r)) =
        R ^ critAlpha N * R ^ 2 * (((N : ℝ) - 1) / (R * r) * deriv y (R * r)) := by
      have hR_ne : R ≠ 0 := hR.ne'
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp
    have hnl : powerNonlin (sobolevCritPower N) (v r) =
        R ^ critAlpha N * R ^ 2 * powerNonlin (sobolevCritPower N) (y (R * r)) := by
      dsimp [v]
      rw [powerNonlin_mul_nonneg hp1 hRα_pos.le, rpow_critAlpha_sobolevCritPower hN hR]
    rw [hd2v r, hdv, hdrift, hnl]
    dsimp [v, y] at hode ⊢
    linear_combination -(R ^ critAlpha N * R ^ 2) * hode
  · have h0 := deriv_two_critShootSol_zero hN hγ
    have hv0 : v 0 = R ^ critAlpha N := by
      dsimp [v]; rw [mul_zero, critShootSol_zero hN hγ, mul_one]
    have hnl0 : powerNonlin (sobolevCritPower N) (v 0) = R ^ critAlpha N * R ^ 2 := by
      rw [hv0]
      calc
        powerNonlin (sobolevCritPower N) (R ^ critAlpha N)
          = powerNonlin (sobolevCritPower N) (R ^ critAlpha N * 1) := by rw [mul_one]
        _ = (R ^ critAlpha N) ^ sobolevCritPower N * powerNonlin (sobolevCritPower N) 1 :=
            powerNonlin_mul_nonneg hp1 hRα_pos.le
        _ = R ^ critAlpha N * R ^ 2 := by
            rw [powerNonlin_one_right, mul_one, rpow_critAlpha_sobolevCritPower hN hR]
    rw [hd2v 0, mul_zero, hnl0, hv0]
    dsimp [y]
    linear_combination R ^ critAlpha N * R ^ 2 * h0

/-- Every positive zero `R > 0` of `critShootSol N γ` (`γ > 0`) generates a nontrivial classical
radial Dirichlet solution `critRescaleProfile N γ R` on `B₁` with `λ = -γ R²`. -/
theorem isRadialDirichletSol_critRescaleProfile {N : ℕ} {γ R : ℝ}
    (hN : 3 ≤ N) (hγ : 0 < γ) (hR : 0 < R) (hz : critShootSol N γ R = 0) :
    IsRadialDirichletSol N (sobolevCritPower N) (critRescaleProfile N γ R) (-γ * R ^ 2) ∧
      IsNontrivialOnUnitBall (critRescaleProfile N γ R) := by
  let v : ℝ → ℝ := fun r ↦ R ^ critAlpha N * critShootSol N γ (R * r)
  have hprops := rescaled_oneDim_profile_props hN hγ hR
  rcases hprops with ⟨hv2, heven, _, hode_pos, hode_zero⟩
  have hv1 : v 1 = 0 := by dsimp [v]; rw [mul_one, hz, mul_zero]
  have heq_lift : critRescaleProfile N γ R = radialLift v := by
    ext x
    rw [radialLift_apply]
    rfl
  rw [heq_lift]
  refine ⟨isRadialDirichletSol_radialLift hv2 heven hv1 (fun r hr ↦ hode_pos r hr.1) hode_zero, ?_⟩
  rw [isNontrivialOnUnitBall_iff]
  refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
  rw [radialLift_apply, norm_zero]
  dsimp [v]
  rw [mul_zero, critShootSol_zero hN hγ, mul_one]
  exact (Real.rpow_pos_of_pos hR _).ne'

/-- Every nontrivial classical radial Dirichlet solution `(u, λ)` on `B₁` at `p = p_c` arises up
to sign `σ ∈ {1, -1}` by rescaling `critShootSol N γ` at a positive zero `R > 0` with
`λ = -γ R²`. -/
theorem exists_critShootSol_of_isRadialDirichletSol {N : ℕ} (hN : 3 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N (sobolevCritPower N) u lam)
    (hnt : IsNontrivialOnUnitBall u) :
    ∃ γ > 0, ∃ R > 0, ∃ σ : ℝ,
      (σ = 1 ∨ σ = -1) ∧
      lam = -γ * R ^ 2 ∧
      critShootSol N γ R = 0 ∧
      (∀ x ∈ Metric.closedBall 0 1, u x = σ * critRescaleProfile N γ R x) ∧
      ballMass u = ballMass (critRescaleProfile N γ R) := by
  have hp1 : 1 < sobolevCritPower N := one_lt_sobolevCritPower hN
  have hlam_neg : lam < 0 := crit_lam_neg_of_isRadialDirichletSol hN hsol hnt
  have hu0_ne : u 0 ≠ 0 := eval_zero_ne_zero_of_isRadialDirichletSol hN hp1 hsol hnt
  let a : ℝ := |u 0|
  have ha_pos : 0 < a := abs_pos.mpr hu0_ne
  let σ : ℝ := if 0 < u 0 then 1 else -1
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    dsimp [σ]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ_cases with h | h <;> simp [h]
  let u₁ : EuclideanSpace ℝ (Fin N) → ℝ := if 0 < u 0 then u else -u
  have hsol₁ : IsRadialDirichletSol N (sobolevCritPower N) u₁ lam := by
    dsimp [u₁]
    split_ifs
    · exact hsol
    · exact hsol.neg
  have hrad₁ : Function.IsRadial u₁ := (isRadialDirichletSol_iff.mp hsol₁).1
  have hu₁_eq : ∀ x, u x = σ * u₁ x := fun x ↦ by
    dsimp [σ, u₁]
    split_ifs <;> simp
  have hu₁_zero : u₁ 0 = a := by
    dsimp [u₁, a]
    split_ifs with h
    · exact (abs_of_pos h).symm
    · have hlt : u 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hu0_ne
      simp [abs_of_neg hlt]
  have hα_pos : 0 < critAlpha N := critAlpha_pos hN
  let R : ℝ := a ^ (1 / critAlpha N)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ha_pos _
  have hR_alpha : R ^ critAlpha N = a := by
    dsimp [R]
    rw [← Real.rpow_mul ha_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  let γ : ℝ := (-lam) / R ^ 2
  have hγ_pos : 0 < γ := div_pos (neg_pos.mpr hlam_neg) (sq_pos_of_pos hR_pos)
  have hlam_eq : lam = -γ * R ^ 2 := by
    dsimp [γ]
    have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR_pos).ne'
    field_simp
  have h1d : IsOneDimRadialSol N (sobolevCritPower N) lam (radialSlice (by omega) u₁) :=
    hsol₁.isOneDimRadialSol hN
  rw [isOneDimRadialSol_iff] at h1d
  rcases h1d with ⟨hU2, hU1, hU'0, hU1_bdry, hU_ode⟩
  let V : ℝ → ℝ := fun r ↦ R ^ critAlpha N * critShootSol N γ (R * r)
  rcases rescaled_oneDim_profile_props hN hγ_pos hR_pos with ⟨hV2, _, hV'0, hV_ode, _⟩
  have hV'0_within : derivWithin V (Icc 0 1) 0 = 0 := by
    have hdV0 := ((hV2.of_le one_le_two).differentiable one_ne_zero 0).hasDerivAt
    rw [hdV0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩),
      hV'0]
  have heq_on : Set.EqOn (radialSlice (by omega) u₁) V (Icc 0 1) := by
    refine eqOn_of_radialODE_origin_cauchy hN hp1 zero_lt_one hU2 hU1 hV2.contDiffOn
      (hV2.of_le one_le_two).contDiffOn (γ := -lam) (κ := 1) ?_ ?_ ?_ hU'0 hV'0_within
    · intro r hr
      linarith [hU_ode r hr]
    · intro r hr
      have hv := hV_ode r hr.1
      rw [← hlam_eq] at hv
      linarith
    · rw [radialSlice_zero, hu₁_zero]
      dsimp [V]
      rw [mul_zero, critShootSol_zero hN hγ_pos, mul_one, hR_alpha]
  have hz : critShootSol N γ R = 0 := by
    have h1 := heq_on ⟨zero_le_one, le_rfl⟩
    rw [hU1_bdry] at h1
    dsimp [V] at h1
    rw [mul_one, hR_alpha] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left ha_pos.ne'
  have hu_cb : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      u x = σ * critRescaleProfile N γ R x := by
    intro x hx
    have hnx : ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩
    rw [hu₁_eq x, ← radialSlice_norm (hN := by omega) hrad₁ x, heq_on hnx]
    rfl
  refine ⟨γ, hγ_pos, R, hR_pos, σ, hσ_cases, hlam_eq, hz, hu_cb, ?_⟩
  rw [ballMass_eq_integral_sq, ballMass_eq_integral_sq]
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  rw [hu_cb x (Metric.ball_subset_closedBall hx)]
  calc
    (σ * critRescaleProfile N γ R x) ^ 2 = σ ^ 2 * (critRescaleProfile N γ R x) ^ 2 := by ring
    _ = (critRescaleProfile N γ R x) ^ 2 := by rw [hσ_sq, one_mul]

/-! ### 2. Critical Fowler Variables and Non-Autonomous Energy -/

/-- Critical Fowler profile `w(t) = e^(α t) v_γ(e^t)` with `α = (N - 2) / 2`. -/
noncomputable def critFowlerW (N : ℕ) (γ t : ℝ) : ℝ :=
  Real.exp (critAlpha N * t) * critShootSol N γ (Real.exp t)

/-- Unfolding identity for `critFowlerW`. -/
theorem critFowlerW_def (N : ℕ) (γ t : ℝ) :
    critFowlerW N γ t = Real.exp (critAlpha N * t) * critShootSol N γ (Real.exp t) := by rfl

/-- Critical Fowler variable `η(t) = γ e^(2t)`. -/
noncomputable def critFowlerEta (γ t : ℝ) : ℝ :=
  γ * Real.exp (2 * t)

/-- Unfolding identity for `critFowlerEta`. -/
theorem critFowlerEta_def (γ t : ℝ) :
    critFowlerEta γ t = γ * Real.exp (2 * t) := by rfl

/-- Non-autonomous critical Fowler energy
`H(t) = w'(t)² / 2 - (α² / 2) w(t)² + (η(t) / 2) w(t)² + |w(t)|^(2*) / 2*`. -/
noncomputable def critFowlerEnergy (N : ℕ) (γ t : ℝ) : ℝ :=
  (deriv (critFowlerW N γ) t) ^ 2 / 2 - (critAlpha N) ^ 2 / 2 * (critFowlerW N γ t) ^ 2 +
    critFowlerEta γ t / 2 * (critFowlerW N γ t) ^ 2 +
    |critFowlerW N γ t| ^ sobolevCritTwoStar N / sobolevCritTwoStar N

/-- Unfolding identity for `critFowlerEnergy`. -/
theorem critFowlerEnergy_def (N : ℕ) (γ t : ℝ) :
    critFowlerEnergy N γ t =
      (deriv (critFowlerW N γ) t) ^ 2 / 2 - (critAlpha N) ^ 2 / 2 * (critFowlerW N γ t) ^ 2 +
        critFowlerEta γ t / 2 * (critFowlerW N γ t) ^ 2 +
        |critFowlerW N γ t| ^ sobolevCritTwoStar N / sobolevCritTwoStar N := by rfl

/-- Strict positivity of `critFowlerEta γ t` for `γ > 0`. -/
theorem critFowlerEta_pos {γ : ℝ} (hγ : 0 < γ) (t : ℝ) : 0 < critFowlerEta γ t :=
  mul_pos hγ (Real.exp_pos _)

/-- Exact derivative of `critFowlerEta`: `η'(t) = 2 η(t)`. -/
theorem hasDerivAt_critFowlerEta (γ t : ℝ) :
    HasDerivAt (critFowlerEta γ) (2 * critFowlerEta γ t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ γ * Real.exp (2 * s)) (γ * (Real.exp (2 * t) * 2)) t :=
    (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)).exp.const_mul γ
  exact hd.congr_deriv (by rw [critFowlerEta_def]; ring)

/-- Pointwise derivative identity `deriv (critFowlerEta γ) t = 2 * critFowlerEta γ t`. -/
theorem deriv_critFowlerEta (γ t : ℝ) :
    deriv (critFowlerEta γ) t = 2 * critFowlerEta γ t :=
  (hasDerivAt_critFowlerEta γ t).deriv

/-- Global `C²` regularity of `critFowlerW N γ` on `ℝ`. -/
theorem contDiff_two_critFowlerW {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    ContDiff ℝ 2 (critFowlerW N γ) := by
  have he1 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (critAlpha N * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have he2 : ContDiff ℝ 2 (fun t : ℝ ↦ critShootSol N γ (Real.exp t)) :=
    (contDiff_two_critShootSol hN hγ).comp Real.contDiff_exp
  exact he1.mul he2

/-- First-derivative formula `w'(t) = α w(t) + e^((α + 1) t) v_γ'(e^t)`. -/
theorem deriv_critFowlerW {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) (t : ℝ) :
    deriv (critFowlerW N γ) t =
      critAlpha N * critFowlerW N γ t +
        Real.exp ((critAlpha N + 1) * t) * deriv (critShootSol N γ) (Real.exp t) := by
  have hv1 : ContDiff ℝ 1 (critShootSol N γ) :=
    (contDiff_two_critShootSol hN hγ).of_le one_le_two
  have hlin_d : HasDerivAt (fun s : ℝ ↦ critAlpha N * s) (critAlpha N) t := by
    simpa using (hasDerivAt_id t).const_mul (critAlpha N)
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (critAlpha N * s))
      (critAlpha N * Real.exp (critAlpha N * t)) t :=
    hlin_d.exp.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ critShootSol N γ (Real.exp s))
      (deriv (critShootSol N γ) (Real.exp t) * Real.exp t) t :=
    (hv1.differentiable one_ne_zero (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t)
  have hmul := hd1.mul hd2
  refine (hmul.congr_deriv ?_).deriv
  rw [critFowlerW_def, add_mul, one_mul, Real.exp_add]
  ring

/-- Critical Fowler ODE `w'' - α² w + η w + |w|^(2* - 2) w = 0` on `ℝ`. -/
theorem critFowlerW_ode {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) (t : ℝ) :
    deriv (deriv (critFowlerW N γ)) t - (critAlpha N) ^ 2 * critFowlerW N γ t +
      critFowlerEta γ t * critFowlerW N γ t +
      |critFowlerW N γ t| ^ (sobolevCritTwoStar N - 2) * critFowlerW N γ t = 0 := by
  let v := critShootSol N γ
  let w := critFowlerW N γ
  have hv2 := contDiff_two_critShootSol hN hγ
  have hdv1 : ContDiff ℝ 1 (deriv v) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) v from hv2)).2.2
  have hw1 : ContDiff ℝ 1 w := (contDiff_two_critFowlerW hN hγ).of_le one_le_two
  have hdw_eq : deriv w = fun s ↦ critAlpha N * w s +
      Real.exp ((critAlpha N + 1) * s) * deriv v (Real.exp s) :=
    funext fun s ↦ deriv_critFowlerW hN hγ s
  have hd_term1 : HasDerivAt (fun s ↦ critAlpha N * w s)
      (critAlpha N * deriv w t) t :=
    (hw1.differentiable one_ne_zero t).hasDerivAt.const_mul (critAlpha N)
  have hlin_exp : HasDerivAt (fun s : ℝ ↦ (critAlpha N + 1) * s) (critAlpha N + 1) t := by
    simpa using (hasDerivAt_id t).const_mul (critAlpha N + 1)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp ((critAlpha N + 1) * s))
      ((critAlpha N + 1) * Real.exp ((critAlpha N + 1) * t)) t :=
    hlin_exp.exp.congr_deriv (by ring)
  have hd_dv : HasDerivAt (fun s : ℝ ↦ deriv v (Real.exp s))
      (deriv (deriv v) (Real.exp t) * Real.exp t) t :=
    (hdv1.differentiable one_ne_zero (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t)
  have hd2w : deriv (deriv w) t = critAlpha N * deriv w t +
      ((critAlpha N + 1) * Real.exp ((critAlpha N + 1) * t) * deriv v (Real.exp t) +
        Real.exp ((critAlpha N + 1) * t) * (deriv (deriv v) (Real.exp t) * Real.exp t)) := by
    have hsum : HasDerivAt (deriv w)
        (critAlpha N * deriv w t +
          ((critAlpha N + 1) * Real.exp ((critAlpha N + 1) * t) * deriv v (Real.exp t) +
            Real.exp ((critAlpha N + 1) * t) * (deriv (deriv v) (Real.exp t) * Real.exp t))) t :=
      (hd_term1.add (hd_exp.mul hd_dv)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ congrFun hdw_eq s)
    exact hsum.deriv
  have hode := critShootSol_ode hN hγ (Real.exp_pos t)
  have hexp_split : Real.exp ((critAlpha N + 2) * t) =
      Real.exp (critAlpha N * t) * Real.exp (2 * t) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_step : Real.exp ((critAlpha N + 1) * t) * Real.exp t =
      Real.exp ((critAlpha N + 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  have hdrift : (2 * critAlpha N + 1) * Real.exp ((critAlpha N + 1) * t) *
      deriv v (Real.exp t) = Real.exp ((critAlpha N + 2) * t) *
        (((N : ℝ) - 1) / Real.exp t * deriv v (Real.exp t)) := by
    rw [two_mul_critAlpha_add_one N, ← hexp_step]
    have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    field_simp
  have hnl : |w t| ^ (sobolevCritTwoStar N - 2) * w t =
      Real.exp ((critAlpha N + 2) * t) * (|v (Real.exp t)| ^ (4 / ((N : ℝ) - 2)) *
        v (Real.exp t)) := by
    dsimp [w]
    rw [critFowlerW_def, sobolevCritTwoStar_sub_two hN, abs_mul,
      abs_of_pos (Real.exp_pos (critAlpha N * t)),
      Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
      ← Real.exp_mul, show critAlpha N * t * (4 / ((N : ℝ) - 2)) =
        critAlpha N * (4 / ((N : ℝ) - 2)) * t by ring,
      critAlpha_mul_four_div hN, hexp_split]
    dsimp [v]
    ring
  have hlin : critFowlerEta γ t * w t =
      Real.exp ((critAlpha N + 2) * t) * (γ * v (Real.exp t)) := by
    dsimp [w, v]
    rw [critFowlerEta_def, critFowlerW_def, hexp_split]
    ring
  rw [hd2w, deriv_critFowlerW hN hγ t]
  dsimp [w, v] at hdrift hnl hlin hode ⊢
  have hsub : critAlpha N * (critAlpha N * critFowlerW N γ t +
        Real.exp ((critAlpha N + 1) * t) * deriv (critShootSol N γ) (Real.exp t)) +
      ((critAlpha N + 1) * Real.exp ((critAlpha N + 1) * t) *
          deriv (critShootSol N γ) (Real.exp t) +
        Real.exp ((critAlpha N + 1) * t) *
          (deriv (deriv (critShootSol N γ)) (Real.exp t) * Real.exp t)) -
      critAlpha N ^ 2 * critFowlerW N γ t =
      Real.exp ((critAlpha N + 2) * t) *
        (deriv (deriv (critShootSol N γ)) (Real.exp t) +
          ((N : ℝ) - 1) / Real.exp t * deriv (critShootSol N γ) (Real.exp t)) := by
    linear_combination hdrift + deriv (deriv (critShootSol N γ)) (Real.exp t) * hexp_step
  rw [hsub, hlin, hnl]
  linear_combination Real.exp ((critAlpha N + 2) * t) * hode

private lemma tendsto_critFowlerW_atBot {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    Tendsto (critFowlerW N γ) atBot (𝓝 0) := by
  have hα : 0 < critAlpha N := critAlpha_pos hN
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (critAlpha N * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hα tendsto_id)
  have hv : Tendsto (fun t : ℝ ↦ critShootSol N γ (Real.exp t)) atBot (𝓝 1) := by
    rw [← critShootSol_zero hN hγ]
    exact (contDiff_two_critShootSol hN hγ).continuous.continuousAt.tendsto.comp
      Real.tendsto_exp_atBot
  have hmul := hexp1.mul hv
  rw [zero_mul] at hmul
  exact hmul

private lemma tendsto_deriv_critFowlerW_atBot {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    Tendsto (deriv (critFowlerW N γ)) atBot (𝓝 0) := by
  have hα1 : 0 < critAlpha N + 1 := by linarith [critAlpha_pos hN]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((critAlpha N + 1) * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hα1 tendsto_id)
  have hdv_cont : Continuous (deriv (critShootSol N γ)) :=
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ (1 + 1) (critShootSol N γ) from
        contDiff_two_critShootSol hN hγ)).2.2).continuous
  have hdv : Tendsto (fun t : ℝ ↦ deriv (critShootSol N γ) (Real.exp t)) atBot (𝓝 0) := by
    rw [← deriv_critShootSol_zero hN hγ]
    exact hdv_cont.continuousAt.tendsto.comp Real.tendsto_exp_atBot
  have h1 : Tendsto (fun t : ℝ ↦ critAlpha N * critFowlerW N γ t) atBot (𝓝 0) := by
    simpa using (tendsto_critFowlerW_atBot hN hγ).const_mul (critAlpha N)
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp ((critAlpha N + 1) * t) *
      deriv (critShootSol N γ) (Real.exp t)) atBot (𝓝 0) := by
    simpa using hexp.mul hdv
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr' (Eventually.of_forall fun t ↦ (deriv_critFowlerW hN hγ t).symm)

/-- Asymptotic vanishing `critFowlerEnergy N γ t → 0` as `t → -∞`. -/
theorem tendsto_critFowlerEnergy_atBot {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    Tendsto (critFowlerEnergy N γ) atBot (𝓝 0) := by
  have hw := tendsto_critFowlerW_atBot hN hγ
  have hdw := tendsto_deriv_critFowlerW_atBot hN hγ
  have hη : Tendsto (critFowlerEta γ) atBot (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot zero_lt_two tendsto_id)
    have hmul := h2.const_mul γ
    rw [mul_zero] at hmul
    exact hmul
  have hq_pos : 0 < sobolevCritTwoStar N := sobolevCritTwoStar_pos hN
  have ht1 : Tendsto (fun t ↦ (deriv (critFowlerW N γ) t) ^ 2 / 2) atBot (𝓝 0) := by
    simpa using (hdw.pow 2).div_const 2
  have ht2 : Tendsto (fun t ↦ (critAlpha N) ^ 2 / 2 * (critFowlerW N γ t) ^ 2) atBot (𝓝 0) := by
    simpa using (hw.pow 2).const_mul ((critAlpha N) ^ 2 / 2)
  have ht3 : Tendsto (fun t ↦ critFowlerEta γ t / 2 * (critFowlerW N γ t) ^ 2) atBot (𝓝 0) := by
    simpa using (hη.div_const 2).mul (hw.pow 2)
  have ht4 : Tendsto (fun t ↦ |critFowlerW N γ t| ^ sobolevCritTwoStar N / sobolevCritTwoStar N)
      atBot (𝓝 0) := by
    have habs : Tendsto (fun t ↦ |critFowlerW N γ t|) atBot (𝓝 0) := by simpa using hw.abs
    have hrpow : Tendsto (fun t ↦ |critFowlerW N γ t| ^ sobolevCritTwoStar N) atBot (𝓝 0) := by
      rw [← Real.zero_rpow hq_pos.ne']
      exact (Real.continuousAt_rpow_const 0 _ (Or.inr hq_pos.le)).tendsto.comp habs
    simpa using hrpow.div_const (sobolevCritTwoStar N)
  have htot := ((ht1.sub ht2).add ht3).add ht4
  rw [sub_zero, add_zero, add_zero] at htot
  exact htot

/-- Exact derivative identity `H'(t) = η(t) w(t)²` for the non-autonomous critical Fowler energy. -/
theorem hasDerivAt_critFowlerEnergy {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) (t : ℝ) :
    HasDerivAt (critFowlerEnergy N γ) (critFowlerEta γ t * (critFowlerW N γ t) ^ 2) t := by
  let w := critFowlerW N γ
  have hw2 := contDiff_two_critFowlerW hN hγ
  have hw1 : ContDiff ℝ 1 w := hw2.of_le one_le_two
  have hdw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) w from hw2)).2.2
  have hdw : HasDerivAt (fun s ↦ w s) (deriv w t) t :=
    (hw1.differentiable one_ne_zero t).hasDerivAt
  have hd2w : HasDerivAt (fun s ↦ deriv w s) (deriv (deriv w) t) t :=
    (hdw1.differentiable one_ne_zero t).hasDerivAt
  have hd1 : HasDerivAt (fun s ↦ (deriv w s) ^ 2 / 2) (deriv w t * deriv (deriv w) t) t :=
    ((hd2w.pow 2).div_const 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s ↦ (critAlpha N) ^ 2 / 2 * (w s) ^ 2)
      ((critAlpha N) ^ 2 * w t * deriv w t) t :=
    (((hdw.pow 2).const_mul ((critAlpha N) ^ 2 / 2)).congr_deriv (by ring))
  have hd3 : HasDerivAt (fun s ↦ critFowlerEta γ s / 2 * (w s) ^ 2)
      (critFowlerEta γ t * (w t) ^ 2 + critFowlerEta γ t * w t * deriv w t) t := by
    have hη_half : HasDerivAt (fun s ↦ critFowlerEta γ s / 2) (critFowlerEta γ t) t :=
      ((hasDerivAt_critFowlerEta γ t).div_const 2).congr_deriv (by ring)
    exact (hη_half.mul (hdw.pow 2)).congr_deriv (by dsimp; ring)
  have hp1 : 1 < sobolevCritPower N := one_lt_sobolevCritPower hN
  have hd4 : HasDerivAt (fun s ↦ |w s| ^ sobolevCritTwoStar N / sobolevCritTwoStar N)
      (|w t| ^ (sobolevCritTwoStar N - 2) * w t * deriv w t) t := by
    have hrw_fn : (fun s ↦ |w s| ^ sobolevCritTwoStar N / sobolevCritTwoStar N) =
        fun s ↦ |w s| ^ (sobolevCritPower N + 1) / (sobolevCritPower N + 1) := by
      ext s; rw [sobolevCritPower_add_one hN]
    rw [hrw_fn]
    have hc := (hasDerivAt_abs_rpow_div hp1 (s := w t)).comp t hdw
    rw [powerNonlin_sobolevCritPower hN] at hc
    exact hc
  have hode := critFowlerW_ode hN hγ t
  refine (((hd1.sub hd2).add hd3).add hd4).congr_deriv ?_
  dsimp [w] at hode ⊢
  linear_combination deriv (critFowlerW N γ) t * hode

/-- Monotonicity of `critFowlerEnergy N γ` on `ℝ`. -/
private lemma monotone_critFowlerEnergy {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    Monotone (critFowlerEnergy N γ) := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_critFowlerEnergy hN hγ t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_critFowlerEnergy hN hγ t).deriv]
  exact mul_nonneg (critFowlerEta_pos hγ t).le (sq_nonneg _)

/-- Nonnegativity `0 ≤ critFowlerEnergy N γ t` for all `t ∈ ℝ`. -/
theorem critFowlerEnergy_nonneg {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) (t : ℝ) :
    0 ≤ critFowlerEnergy N γ t := by
  have hmono := monotone_critFowlerEnergy hN hγ
  have hev : ∀ᶠ s in atBot, critFowlerEnergy N γ s ≤ critFowlerEnergy N γ t :=
    Filter.eventually_atBot.mpr ⟨t, fun s hs ↦ hmono hs⟩
  exact le_of_tendsto (tendsto_critFowlerEnergy_atBot hN hγ) hev

/-- Strict positivity `0 < critFowlerEnergy N γ t` for all `t ∈ ℝ` and `γ > 0`. -/
theorem critFowlerEnergy_pos {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) (t : ℝ) :
    0 < critFowlerEnergy N γ t := by
  rcases lt_or_eq_of_le (critFowlerEnergy_nonneg hN hγ t) with hpos | hzero
  · exact hpos
  · exfalso
    have hzero_le : ∀ s ≤ t, critFowlerEnergy N γ s = 0 := fun s hs ↦
      le_antisymm ((monotone_critFowlerEnergy hN hγ hs).trans hzero.symm.le)
        (critFowlerEnergy_nonneg hN hγ s)
    have hv_zero : ∀ s < t, critShootSol N γ (Real.exp s) = 0 := by
      intro s hs
      have heq : critFowlerEnergy N γ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs] with u hu using hzero_le u hu.le
      have hd0 : deriv (critFowlerEnergy N γ) s = 0 := by
        rw [heq.deriv_eq, deriv_const]
      rw [(hasDerivAt_critFowlerEnergy hN hγ s).deriv] at hd0
      have hw0 : critFowlerW N γ s = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hd0).resolve_left (critFowlerEta_pos hγ s).ne')
      rw [critFowlerW_def] at hw0
      exact (mul_eq_zero.mp hw0).resolve_left (Real.exp_pos _).ne'
    have ht1 : Tendsto (fun s : ℝ ↦ critShootSol N γ (Real.exp s)) atBot (𝓝 1) := by
      rw [← critShootSol_zero hN hγ]
      exact (contDiff_two_critShootSol hN hγ).continuous.continuousAt.tendsto.comp
        Real.tendsto_exp_atBot
    have ht0 : Tendsto (fun s : ℝ ↦ critShootSol N γ (Real.exp s)) atBot (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_atBot.mpr ⟨t - 1, fun s hs ↦ (hv_zero s (by linarith)).symm⟩)
    exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

/-! ### 3. Exact Mass-to-Quotient Identity at Shooting Zeros -/

/-- If `R = e^T` is a zero of `critShootSol N γ`, then the `L²` mass of the rescaled Dirichlet
solution `u(x) = R^((N - 2) / 2) v_γ(R ‖x‖)` equals `|𝕊^{N-1}| * H(T) / η(T)`. -/
theorem lem_mass_at_zero_eq_quotient {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) (T : ℝ)
    (hz : critShootSol N γ (Real.exp T) = 0) :
    ballMass (critRescaleProfile N γ (Real.exp T)) =
      unitSphereArea N * (critFowlerEnergy N γ T / critFowlerEta γ T) := by
  let R := Real.exp T
  have hR : 0 < R := Real.exp_pos T
  let v := critShootSol N γ
  have hv2 := contDiff_two_critShootSol hN hγ
  have hv1 : ContDiff ℝ 1 v := hv2.of_le one_le_two
  have hp1 : 1 < sobolevCritPower N := one_lt_sobolevCritPower hN
  have hdv_0 : derivWithin v (Icc 0 R) 0 = 0 := by
    rw [(hv1.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩)]
    exact deriv_critShootSol_zero hN hγ
  have hdv_R : derivWithin v (Icc 0 R) R = deriv v R :=
    (hv1.differentiable one_ne_zero R).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hR R ⟨hR.le, le_rfl⟩)
  have hpoho := radial_pohozaev_identity hN hp1 hR hv2.contDiffOn hv1.contDiffOn hdv_0 hz
    (γ := γ) (κ := 1) fun r hr ↦ by
      have h := radialShootSol_ode hN hp1 hγ zero_le_one 1 hr.1
      rwa [← critShootSol_def] at h
  have hcrit_cancel : (N : ℝ) / (sobolevCritPower N + 1) - ((N : ℝ) - 2) / 2 = 0 := by
    rw [sobolevCritPower_add_one hN, div_sobolevCritTwoStar_eq hN, sub_self]
  rw [hdv_R, hcrit_cancel, mul_zero, zero_mul, add_zero] at hpoho
  have hwT : critFowlerW N γ T = 0 := by
    rw [critFowlerW_def, hz, mul_zero]
  have hdwT : (deriv (critFowlerW N γ) T) ^ 2 = R ^ N * (deriv v R) ^ 2 := by
    rw [deriv_critFowlerW hN hγ T, hwT, mul_zero, zero_add, mul_pow]
    congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    rw [critAlpha_def]
    push_cast
    ring
  have hHT : critFowlerEnergy N γ T = γ * ∫ r in (0 : ℝ)..R, r ^ (N - 1) * v r ^ 2 := by
    rw [critFowlerEnergy_def, hwT, abs_zero, Real.zero_rpow (sobolevCritTwoStar_pos hN).ne',
      hdwT, zero_pow two_ne_zero, mul_zero, mul_zero, zero_div]
    dsimp [v] at hpoho ⊢
    linarith [hpoho]
  have hηT : critFowlerEta γ T = γ * R ^ 2 := by
    dsimp [R]
    rw [critFowlerEta_def, ← Real.exp_nat_mul]
    push_cast
    ring
  have heq_lift : critRescaleProfile N γ R =
      radialLift (fun s ↦ R ^ critAlpha N * v (R * s)) := by
    ext x
    rw [radialLift_apply]
    rfl
  have hcont_lift : ContinuousOn (fun s ↦ R ^ critAlpha N * v (R * s)) (Icc 0 1) :=
    (continuous_const.mul (hv2.continuous.comp (continuous_const.mul continuous_id))).continuousOn
  rw [heq_lift, ballMass_radialLift (by omega) hcont_lift]
  congr 1
  have hR_alpha_sq : (R ^ critAlpha N) ^ 2 = R ^ (N - 2) := by
    dsimp [R]
    rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hN2, critAlpha_def]
    ring
  have hint_congr : (∫ s in (0 : ℝ)..1, s ^ (N - 1) * (R ^ critAlpha N * v (R * s)) ^ 2) =
      R⁻¹ * ∫ s in (0 : ℝ)..1, (fun r ↦ r ^ (N - 1) * v r ^ 2) (R * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only
    rw [mul_pow, hR_alpha_sq, mul_pow]
    have hRN1 : R ^ (N - 1) = R ^ (N - 2) * R := by
      rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
    rw [hRN1]
    have hR_ne : R ≠ 0 := hR.ne'
    field_simp
  rw [hint_congr, intervalIntegral.integral_comp_mul_left (fun r ↦ r ^ (N - 1) * v r ^ 2) hR.ne',
    mul_zero, mul_one, smul_eq_mul, hHT, hηT]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hR_ne : R ≠ 0 := hR.ne'
  field_simp

/-! ### 4. Proposition 2.3: Uniform Bound on `H(t) / η(t)` via `η`-Variable Gronwall & Coercivity -/

private noncomputable def critEtaEnergy (N : ℕ) (γ η : ℝ) : ℝ :=
  if 0 < η then critFowlerEnergy N γ (Real.log (η / γ) / 2) else 0

private noncomputable def critEtaW (N : ℕ) (γ η : ℝ) : ℝ :=
  if 0 < η then critFowlerW N γ (Real.log (η / γ) / 2) else 0

private lemma critEtaEnergy_of_pos {N : ℕ} {γ η : ℝ} (hη : 0 < η) :
    critEtaEnergy N γ η = critFowlerEnergy N γ (Real.log (η / γ) / 2) := by
  simp [critEtaEnergy, hη]

private lemma critEtaW_of_pos {N : ℕ} {γ η : ℝ} (hη : 0 < η) :
    critEtaW N γ η = critFowlerW N γ (Real.log (η / γ) / 2) := by
  simp [critEtaW, hη]

private lemma critEtaEnergy_zero (N : ℕ) (γ : ℝ) : critEtaEnergy N γ 0 = 0 := by
  simp [critEtaEnergy]

private lemma critEtaW_zero (N : ℕ) (γ : ℝ) : critEtaW N γ 0 = 0 := by
  simp [critEtaW]

private lemma critEtaEnergy_nonneg {N : ℕ} {γ η : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    0 ≤ critEtaEnergy N γ η := by
  by_cases hη : 0 < η
  · rw [critEtaEnergy_of_pos hη]
    exact critFowlerEnergy_nonneg hN hγ _
  · simp [critEtaEnergy, hη]

private lemma critEtaEnergy_comp_eta (N : ℕ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    critEtaEnergy N γ (critFowlerEta γ t) = critFowlerEnergy N γ t := by
  rw [critEtaEnergy_of_pos (critFowlerEta_pos hγ t), critFowlerEta_def,
    mul_div_cancel_left₀ _ hγ.ne', Real.log_exp]
  ring_nf

private lemma critFowlerEta_log_div {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    critFowlerEta γ (Real.log (η / γ) / 2) = η := by
  rw [critFowlerEta_def, show 2 * (Real.log (η / γ) / 2) = Real.log (η / γ) by ring,
    Real.exp_log (div_pos hη hγ), mul_div_cancel₀ _ hγ.ne']

private lemma tendsto_log_div_two_nhdsGT_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun η : ℝ ↦ Real.log (η / γ) / 2) (𝓝[>] 0) atBot := by
  have hdiv : Tendsto (fun η : ℝ ↦ η / γ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun η : ℝ ↦ η / γ) 0 := continuousAt_id.div_const γ
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη using div_pos hη hγ
  have hlog : Tendsto (fun η : ℝ ↦ Real.log (η / γ)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hdiv
  simpa [div_eq_inv_mul] using Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2⁻¹) hlog

private lemma continuousOn_critEtaEnergy {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    ContinuousOn (critEtaEnergy N γ) (Ici 0) := by
  intro η hη
  rcases eq_or_lt_of_le (mem_Ici.mp hη) with rfl | hη_pos
  · have ht_gt : Tendsto (critEtaEnergy N γ) (𝓝[>] 0) (𝓝 0) :=
      ((tendsto_critFowlerEnergy_atBot hN hγ).comp (tendsto_log_div_two_nhdsGT_zero hγ)).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun ξ hξ ↦ (critEtaEnergy_of_pos hξ).symm)
    rw [ContinuousWithinAt, critEtaEnergy_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases (Metric.tendsto_nhdsWithin_nhds.mp ht_gt) ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun ξ hξ hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hξ) with rfl | hξ_pos
    · simp [critEtaEnergy_zero, hε]
    · exact hball hξ_pos hdist
  · have hcont_H : Continuous (critFowlerEnergy N γ) :=
      Differentiable.continuous fun t ↦ (hasDerivAt_critFowlerEnergy hN hγ t).differentiableAt
    have hcont_log : ContinuousAt (fun ξ : ℝ ↦ Real.log (ξ / γ) / 2) η :=
      ((continuousAt_id.div_const γ).log (div_pos hη_pos hγ).ne').div_const 2
    have heq : critEtaEnergy N γ =ᶠ[𝓝 η] fun ξ ↦ critFowlerEnergy N γ (Real.log (ξ / γ) / 2) := by
      filter_upwards [lt_mem_nhds hη_pos] with ξ hξ using critEtaEnergy_of_pos hξ
    exact (ContinuousAt.congr (hcont_H.continuousAt.comp hcont_log) heq.symm).continuousWithinAt

private lemma continuousOn_critEtaW {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    ContinuousOn (critEtaW N γ) (Ici 0) := by
  intro η hη
  rcases eq_or_lt_of_le (mem_Ici.mp hη) with rfl | hη_pos
  · have ht_gt : Tendsto (critEtaW N γ) (𝓝[>] 0) (𝓝 0) :=
      ((tendsto_critFowlerW_atBot hN hγ).comp (tendsto_log_div_two_nhdsGT_zero hγ)).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun ξ hξ ↦ (critEtaW_of_pos hξ).symm)
    rw [ContinuousWithinAt, critEtaW_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases (Metric.tendsto_nhdsWithin_nhds.mp ht_gt) ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun ξ hξ hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hξ) with rfl | hξ_pos
    · simp [critEtaW_zero, hε]
    · exact hball hξ_pos hdist
  · have hcont_W : Continuous (critFowlerW N γ) := (contDiff_two_critFowlerW hN hγ).continuous
    have hcont_log : ContinuousAt (fun ξ : ℝ ↦ Real.log (ξ / γ) / 2) η :=
      ((continuousAt_id.div_const γ).log (div_pos hη_pos hγ).ne').div_const 2
    have heq : critEtaW N γ =ᶠ[𝓝 η] fun ξ ↦ critFowlerW N γ (Real.log (ξ / γ) / 2) := by
      filter_upwards [lt_mem_nhds hη_pos] with ξ hξ using critEtaW_of_pos hξ
    exact (ContinuousAt.congr (hcont_W.continuousAt.comp hcont_log) heq.symm).continuousWithinAt

private lemma hasDerivAt_critEtaEnergy {N : ℕ} {γ η : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ)
    (hη : 0 < η) :
    HasDerivAt (critEtaEnergy N γ) ((1 / 2) * (critEtaW N γ η) ^ 2) η := by
  let τ : ℝ → ℝ := fun ξ ↦ Real.log (ξ / γ) / 2
  have hd_div : HasDerivAt (fun ξ : ℝ ↦ ξ / γ) (1 / γ) η :=
    ((hasDerivAt_id η).div_const γ).congr_deriv (by ring)
  have hd_τ : HasDerivAt τ (((1 / γ) / (η / γ)) / 2) η :=
    (hd_div.log (div_pos hη hγ).ne').div_const 2
  have hd_comp := (hasDerivAt_critFowlerEnergy hN hγ (τ η)).comp η hd_τ
  have heq : critEtaEnergy N γ =ᶠ[𝓝 η] fun ξ ↦ critFowlerEnergy N γ (τ ξ) := by
    filter_upwards [lt_mem_nhds hη] with ξ hξ using critEtaEnergy_of_pos hξ
  refine (hd_comp.congr_of_eventuallyEq heq).congr_deriv ?_
  have hη_eq : critFowlerEta γ (τ η) = η := critFowlerEta_log_div hγ hη
  have hw_eq : critFowlerW N γ (τ η) = critEtaW N γ η := (critEtaW_of_pos hη).symm
  rw [hη_eq, hw_eq]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  field_simp

private lemma critEtaEnergy_eq_integral {N : ℕ} {γ η : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ)
    (hη : 0 ≤ η) :
    critEtaEnergy N γ η = (1 / 2) * ∫ ξ in (0 : ℝ)..η, (critEtaW N γ ξ) ^ 2 := by
  have hcont_H : ContinuousOn (critEtaEnergy N γ) (Icc 0 η) :=
    (continuousOn_critEtaEnergy hN hγ).mono Icc_subset_Ici_self
  have hcont_w2 : ContinuousOn (fun ξ ↦ (1 / 2) * (critEtaW N γ ξ) ^ 2) (uIcc 0 η) := by
    rw [Set.uIcc_of_le hη]
    exact continuousOn_const.mul (((continuousOn_critEtaW hN hγ).mono Icc_subset_Ici_self).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη hcont_H
    (fun ξ hξ ↦ hasDerivAt_critEtaEnergy hN hγ hξ.1) hcont_w2.intervalIntegrable
  rw [critEtaEnergy_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

private lemma sq_le_eps_rpow_add {q ε : ℝ} (hq : 2 < q) (hε : 0 < ε) :
    ∃ M > 0, ∀ s : ℝ, s ^ 2 ≤ ε * |s| ^ q + M := by
  let R : ℝ := max 1 ((1 / ε) ^ (1 / (q - 2)))
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  refine ⟨R ^ 2, sq_pos_of_pos hR_pos, fun s ↦ ?_⟩
  rcases le_or_gt |s| R with hle | hgt
  · have hs2 : s ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg s) hle 2
    have hnn : 0 ≤ ε * |s| ^ q := mul_nonneg hε.le (Real.rpow_nonneg (abs_nonneg s) q)
    linarith
  · have habs_pos : 0 < |s| := lt_trans hR_pos hgt
    have hq2 : 0 < q - 2 := by linarith
    have hbase : (1 / ε) ^ (1 / (q - 2)) ≤ |s| := le_trans (le_max_right _ _) hgt.le
    have hrpow : 1 / ε ≤ |s| ^ (q - 2) := by
      calc
        1 / ε = ((1 / ε) ^ (1 / (q - 2))) ^ (q - 2) := by
          rw [← Real.rpow_mul (div_pos zero_lt_one hε).le, one_div_mul_cancel hq2.ne',
            Real.rpow_one]
        _ ≤ |s| ^ (q - 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (div_pos zero_lt_one hε).le _) hbase hq2.le
    have hmul1 : 1 ≤ ε * |s| ^ (q - 2) := by
      have h := mul_le_mul_of_nonneg_left hrpow hε.le
      rwa [mul_one_div_cancel hε.ne'] at h
    have hq_split : |s| ^ q = |s| ^ (q - 2) * s ^ 2 := by
      have h := Real.rpow_add habs_pos (q - 2) 2
      rw [sub_add_cancel, Real.rpow_two, sq_abs] at h
      exact h
    have hs2_le : s ^ 2 ≤ ε * |s| ^ q := by
      rw [hq_split, ← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg s) hmul1
    have hM_nn : 0 ≤ R ^ 2 := sq_nonneg R
    linarith

private lemma sq_le_one_add_rpow {q : ℝ} (hq : 2 ≤ q) (s : ℝ) :
    s ^ 2 ≤ 1 + |s| ^ q := by
  rcases le_or_gt |s| 1 with hle | hgt
  · have hs2 : s ^ 2 ≤ 1 := by
      rw [← sq_abs]
      calc
        |s| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hle 2
        _ = 1 := one_pow 2
    linarith [Real.rpow_nonneg (abs_nonneg s) q]
  · have hs2 : s ^ 2 ≤ |s| ^ q := by
      rw [← sq_abs, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hgt.le hq
    linarith

private lemma critEtaW_sq_le_one_add_energy {N : ℕ} (hN : 3 ≤ N) :
    ∃ K_N > 0, ∀ γ > 0, ∀ η > 0,
      (critEtaW N γ η) ^ 2 ≤ K_N * (1 + critEtaEnergy N γ η) := by
  let q := sobolevCritTwoStar N
  let α := critAlpha N
  have hq_gt : 2 < q := two_lt_sobolevCritTwoStar hN
  have hq_pos : 0 < q := sobolevCritTwoStar_pos hN
  have hα_pos : 0 < α := critAlpha_pos hN
  have hε_pos : 0 < 1 / (α ^ 2 * q) :=
    div_pos zero_lt_one (mul_pos (sq_pos_of_pos hα_pos) hq_pos)
  rcases sq_le_eps_rpow_add hq_gt hε_pos with ⟨M, hM_pos, hM⟩
  let C₁ : ℝ := α ^ 2 / 2 * M
  have hC₁_pos : 0 < C₁ := mul_pos (div_pos (sq_pos_of_pos hα_pos) zero_lt_two) hM_pos
  let K_N : ℝ := 1 + 2 * q * C₁ + 2 * q
  have hK_pos : 0 < K_N := by positivity
  refine ⟨K_N, hK_pos, fun γ hγ η hη ↦ ?_⟩
  let t := Real.log (η / γ) / 2
  have hH_eq : critEtaEnergy N γ η = critFowlerEnergy N γ t := critEtaEnergy_of_pos hη
  have hw_eq : critEtaW N γ η = critFowlerW N γ t := critEtaW_of_pos hη
  have hη_t : critFowlerEta γ t = η := critFowlerEta_log_div hγ hη
  rw [hw_eq, hH_eq]
  let w := critFowlerW N γ t
  have hkin : 0 ≤ (deriv (critFowlerW N γ) t) ^ 2 / 2 := by positivity
  have hη_term : 0 ≤ critFowlerEta γ t / 2 * w ^ 2 := by
    rw [hη_t]; exact mul_nonneg (div_nonneg hη.le zero_le_two) (sq_nonneg w)
  have hyoung := hM w
  have hα_mul : α ^ 2 / 2 * w ^ 2 ≤ 1 / (2 * q) * |w| ^ q + C₁ := by
    have hmul := mul_le_mul_of_nonneg_left hyoung
      (div_nonneg (sq_nonneg α) zero_le_two)
    have hsimp : α ^ 2 / 2 * (1 / (α ^ 2 * q) * |w| ^ q + M) =
        1 / (2 * q) * |w| ^ q + C₁ := by
      dsimp [C₁]
      have hα_ne : α ≠ 0 := hα_pos.ne'
      have hq_ne : q ≠ 0 := hq_pos.ne'
      field_simp
    rwa [hsimp] at hmul
  have hcoercive : 1 / (2 * q) * |w| ^ q - C₁ ≤ critFowlerEnergy N γ t := by
    rw [critFowlerEnergy_def]
    dsimp [α, q, w] at hkin hη_term hα_mul ⊢
    have hq_ne : sobolevCritTwoStar N ≠ 0 := hq_pos.ne'
    have hhalf_q : |critFowlerW N γ t| ^ sobolevCritTwoStar N / sobolevCritTwoStar N -
        1 / (2 * sobolevCritTwoStar N) * |critFowlerW N γ t| ^ sobolevCritTwoStar N =
        1 / (2 * sobolevCritTwoStar N) * |critFowlerW N γ t| ^ sobolevCritTwoStar N := by
      field_simp; ring
    linarith
  have hrpow_le : |w| ^ q ≤ 2 * q * (critFowlerEnergy N γ t + C₁) := by
    have h1 : 1 / (2 * q) * |w| ^ q ≤ critFowlerEnergy N γ t + C₁ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos zero_lt_two hq_pos).le
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hcancel : 2 * q * (1 / (2 * q) * |w| ^ q) = |w| ^ q := by field_simp
    rwa [hcancel] at h2
  have hw2_le : w ^ 2 ≤ 1 + |w| ^ q := sq_le_one_add_rpow hq_gt.le w
  have hH_nn : 0 ≤ critFowlerEnergy N γ t := critFowlerEnergy_nonneg hN hγ t
  calc
    w ^ 2 ≤ 1 + |w| ^ q := hw2_le
    _ ≤ 1 + 2 * q * (critFowlerEnergy N γ t + C₁) := by linarith
    _ = (1 + 2 * q * C₁) + 2 * q * critFowlerEnergy N γ t := by ring
    _ ≤ K_N * 1 + K_N * critFowlerEnergy N γ t :=
      add_le_add (by dsimp [K_N]; linarith)
        (mul_le_mul_of_nonneg_right (by dsimp [K_N]; linarith [mul_pos hq_pos hC₁_pos]) hH_nn)
    _ = K_N * (1 + critFowlerEnergy N γ t) := by ring

/-- For every `N ≥ 3`, there exists a constant `C_N > 0` depending only on `N` such that for all
`γ > 0` and all `t ∈ ℝ`, `0 ≤ critFowlerEnergy N γ t / critFowlerEta γ t ≤ C_N`. -/
theorem prop_crit_fowler_quotient_bound {N : ℕ} (hN : 3 ≤ N) :
    ∃ C_N > 0, ∀ γ > 0, ∀ t : ℝ,
      0 ≤ critFowlerEnergy N γ t / critFowlerEta γ t ∧
        critFowlerEnergy N γ t / critFowlerEta γ t ≤ C_N := by
  let α := critAlpha N
  let η₀ : ℝ := 1 + 2 * α ^ 2
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀_sub_pos : 0 < η₀ - α ^ 2 := by
    have h : η₀ - α ^ 2 = 1 + α ^ 2 := by dsimp [η₀]; ring
    rw [h]; positivity
  rcases critEtaW_sq_le_one_add_energy hN with ⟨K_N, hK_pos, hK_bound⟩
  let C_small : ℝ := (K_N / 2) * Real.exp ((K_N / 2) * η₀)
  have hC_small_pos : 0 < C_small := mul_pos (half_pos hK_pos) (Real.exp_pos _)
  let C_N : ℝ := max C_small (C_small * η₀ / (η₀ - α ^ 2))
  have hC_N_pos : 0 < C_N := lt_of_lt_of_le hC_small_pos (le_max_left _ _)
  have h_eta_small : ∀ γ > 0, ∀ η ∈ Icc 0 η₀, critEtaEnergy N γ η ≤ C_small * η := by
    intro γ hγ η hη_mem
    rcases eq_or_lt_of_le hη_mem.1 with rfl | hη_pos
    · simp [critEtaEnergy_zero]
    · have hf_cont : ContinuousOn (critEtaEnergy N γ) (Icc 0 η) :=
        (continuousOn_critEtaEnergy hN hγ).mono Icc_subset_Ici_self
      have hf_deriv : ∀ ξ ∈ Ioo 0 η,
          HasDerivAt (critEtaEnergy N γ) ((1 / 2) * (critEtaW N γ ξ) ^ 2) ξ :=
        fun ξ hξ ↦ hasDerivAt_critEtaEnergy hN hγ hξ.1
      have hinit : ‖critEtaEnergy N γ 0‖ ≤ 0 := by simp [critEtaEnergy_zero]
      have hbd : ∀ ξ ∈ Ioo 0 η,
          ‖(1 / 2) * (critEtaW N γ ξ) ^ 2‖ ≤
            (K_N / 2) * ‖critEtaEnergy N γ ξ‖ + K_N / 2 := by
        intro ξ hξ
        have hH_nn : 0 ≤ critEtaEnergy N γ ξ := critEtaEnergy_nonneg hN hγ
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
          abs_of_nonneg hH_nn]
        have hw_bd := hK_bound γ hγ ξ hξ.1
        linarith
      have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ⟨le_rfl, hη_pos.le⟩
        hf_cont hf_deriv hinit hbd η ⟨hη_pos.le, le_rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (critEtaEnergy_nonneg hN hγ),
        sub_zero, abs_of_pos hη_pos] at hgron
      have hgron2 := hgron.trans
        (TauCeti.gronwallBound_zero_le_mul_exp (x := η) (half_pos hK_pos).le (half_pos hK_pos).le)
      have hexp_mono : Real.exp ((K_N / 2) * η) ≤ Real.exp ((K_N / 2) * η₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη_mem.2 (half_pos hK_pos).le)
      calc
        critEtaEnergy N γ η ≤ K_N / 2 * η * Real.exp (K_N / 2 * η) := hgron2
        _ ≤ K_N / 2 * η * Real.exp (K_N / 2 * η₀) :=
          mul_le_mul_of_nonneg_left hexp_mono (mul_nonneg (half_pos hK_pos).le hη_pos.le)
        _ = C_small * η := by dsimp [C_small]; ring
  have h_eta_large : ∀ γ > 0, ∀ η ≥ η₀,
      critEtaEnergy N γ η ≤ (C_small * η₀ / (η₀ - α ^ 2)) * η := by
    intro γ hγ η hη_ge
    let Q : ℝ → ℝ := fun ξ ↦ critEtaEnergy N γ ξ / (ξ - α ^ 2)
    have hQ_cont : ContinuousOn Q (Ici η₀) := by
      refine ((continuousOn_critEtaEnergy hN hγ).mono
        (Ici_subset_Ici.mpr hη₀_pos.le)).div (continuousOn_id.sub continuousOn_const) ?_
      intro ξ hξ
      have hgt : 0 < ξ - α ^ 2 := lt_of_lt_of_le hη₀_sub_pos (sub_le_sub_right hξ _)
      exact hgt.ne'
    have hQ_anti : AntitoneOn Q (Ici η₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun ξ ↦
          ((1 / 2) * (critEtaW N γ ξ) ^ 2 * (ξ - α ^ 2) - critEtaEnergy N γ ξ) /
            (ξ - α ^ 2) ^ 2)
        (convex_Ici η₀) hQ_cont (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
      · rw [interior_Ici] at hξ
        have hξ_pos : 0 < ξ := lt_trans hη₀_pos hξ
        have hsub_ne : ξ - α ^ 2 ≠ 0 :=
          (lt_trans hη₀_sub_pos (sub_lt_sub_right hξ _)).ne'
        have hd_num := hasDerivAt_critEtaEnergy hN hγ hξ_pos
        have hd_den : HasDerivAt (fun u : ℝ ↦ u - α ^ 2) 1 ξ :=
          (hasDerivAt_id ξ).sub_const (α ^ 2)
        exact ((hd_num.div hd_den hsub_ne).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Ici] at hξ
        have hξ_pos : 0 < ξ := lt_trans hη₀_pos hξ
        let t := Real.log (ξ / γ) / 2
        have hH_eq : critEtaEnergy N γ ξ = critFowlerEnergy N γ t := critEtaEnergy_of_pos hξ_pos
        have hw_eq : critEtaW N γ ξ = critFowlerW N γ t := critEtaW_of_pos hξ_pos
        have hη_t : critFowlerEta γ t = ξ := critFowlerEta_log_div hγ hξ_pos
        have hlow : (1 / 2) * (critEtaW N γ ξ) ^ 2 * (ξ - α ^ 2) ≤ critEtaEnergy N γ ξ := by
          rw [hw_eq, hH_eq, critFowlerEnergy_def, hη_t]
          have hkin : 0 ≤ (deriv (critFowlerW N γ) t) ^ 2 / 2 := by positivity
          have hpot : 0 ≤ |critFowlerW N γ t| ^ sobolevCritTwoStar N / sobolevCritTwoStar N :=
            div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sobolevCritTwoStar_pos hN).le
          dsimp [α]
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hQ_le : Q η ≤ Q η₀ := hQ_anti (le_rfl : η₀ ∈ Ici η₀) hη_ge hη_ge
    have hη_sub_pos : 0 < η - α ^ 2 := lt_of_lt_of_le hη₀_sub_pos (sub_le_sub_right hη_ge _)
    have hH_η₀ : critEtaEnergy N γ η₀ ≤ C_small * η₀ := h_eta_small γ hγ η₀ ⟨hη₀_pos.le, le_rfl⟩
    have hstep1 : critEtaEnergy N γ η ≤ (critEtaEnergy N γ η₀ / (η₀ - α ^ 2)) * (η - α ^ 2) :=
      (div_le_iff₀ hη_sub_pos).mp hQ_le
    have hstep2 : critEtaEnergy N γ η₀ / (η₀ - α ^ 2) ≤ C_small * η₀ / (η₀ - α ^ 2) :=
      div_le_div_of_nonneg_right hH_η₀ hη₀_sub_pos.le
    have hsub_le_self : η - α ^ 2 ≤ η := sub_le_self η (sq_nonneg α)
    calc
      critEtaEnergy N γ η ≤ (critEtaEnergy N γ η₀ / (η₀ - α ^ 2)) * (η - α ^ 2) := hstep1
      _ ≤ (C_small * η₀ / (η₀ - α ^ 2)) * η :=
        mul_le_mul hstep2 hsub_le_self hη_sub_pos.le
          (div_nonneg (mul_pos hC_small_pos hη₀_pos).le hη₀_sub_pos.le)
  refine ⟨C_N, hC_N_pos, fun γ hγ t ↦ ?_⟩
  have hη_pos : 0 < critFowlerEta γ t := critFowlerEta_pos hγ t
  refine ⟨div_nonneg (critFowlerEnergy_nonneg hN hγ t) hη_pos.le, ?_⟩
  rw [div_le_iff₀ hη_pos, ← critEtaEnergy_comp_eta N hγ t]
  rcases le_or_gt (critFowlerEta γ t) η₀ with hle | hgt
  · calc
      critEtaEnergy N γ (critFowlerEta γ t) ≤ C_small * critFowlerEta γ t :=
        h_eta_small γ hγ _ ⟨hη_pos.le, hle⟩
      _ ≤ C_N * critFowlerEta γ t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hη_pos.le
  · calc
      critEtaEnergy N γ (critFowlerEta γ t)
        ≤ (C_small * η₀ / (η₀ - α ^ 2)) * critFowlerEta γ t := h_eta_large γ hγ _ hgt.le
      _ ≤ C_N * critFowlerEta γ t :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hη_pos.le

/-! ### 5. Uniform Critical Mass Bound and Nonexistence -/

/-- For every dimension `N ≥ 3`, there exists a finite constant `ρ_N > 0` such that every
nontrivial classical radial Dirichlet solution `(u, λ)` on `B₁` at the Sobolev critical power
`p_c = (N + 2) / (N - 2)` satisfies `∫_{B₁} |u|² dx ≤ ρ_N`; consequently, for every `ρ > ρ_N`, no
radial normalized solution of mass `ρ` exists. -/
theorem thm_main_critical_mass_bound {N : ℕ} (hN : 3 ≤ N) :
    ∃ ρ_N > 0,
      (∀ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
        IsRadialDirichletSol N (sobolevCritPower N) u lam →
        IsNontrivialOnUnitBall u →
        ballMass u ≤ ρ_N) ∧
      (∀ ρ > ρ_N,
        ¬ ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
          IsNormalizedRadialSol N (sobolevCritPower N) ρ u lam) := by
  rcases prop_crit_fowler_quotient_bound hN with ⟨C_N, hC_pos, hC_bound⟩
  have hω_pos : 0 < unitSphereArea N := unitSphereArea_pos (by omega)
  refine ⟨unitSphereArea N * C_N, mul_pos hω_pos hC_pos, ?_⟩
  have hmain : ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
      IsRadialDirichletSol N (sobolevCritPower N) u lam →
      IsNontrivialOnUnitBall u →
      ballMass u ≤ unitSphereArea N * C_N := by
    intro u lam hsol hnt
    rcases exists_critShootSol_of_isRadialDirichletSol hN hsol hnt with
      ⟨γ, hγ, R, hR, _, _, _, hz, _, hmass_eq⟩
    let T := Real.log R
    have hexpT : Real.exp T = R := Real.exp_log hR
    have hzT : critShootSol N γ (Real.exp T) = 0 := by rwa [hexpT]
    have hlem := lem_mass_at_zero_eq_quotient hN hγ T hzT
    rw [hexpT] at hlem
    rw [hmass_eq, hlem]
    exact mul_le_mul_of_nonneg_left (hC_bound γ hγ T).2 hω_pos.le
  refine ⟨hmain, fun ρ hρ ⟨u, lam, hnorm⟩ ↦ ?_⟩
  rw [isNormalizedRadialSol_iff] at hnorm
  rcases hnorm with ⟨hsol, hmass⟩
  have hpos_mass : 0 < ballMass u := by
    rw [hmass]; exact lt_trans (mul_pos hω_pos hC_pos) hρ
  have hle := hmain u lam hsol (isNontrivialOnUnitBall_of_ballMass_pos hpos_mass)
  linarith

/-- For every `N ≥ 3`, the uniform critical mass bound `ρ_N > 0` holds for any nontrivial
one-dimensional radial profile `U ∈ C²((0, 1)) ∩ C¹([0, 1])` with `U'(0) = 0` and `U(1) = 0`
solving the critical radial ODE on `(0, 1)`. -/
theorem rem_oneDim_critical_mass_bound {N : ℕ} (hN : 3 ≤ N) :
    ∃ ρ_N > 0, ∀ (U : ℝ → ℝ) (lam : ℝ),
      IsOneDimRadialSol N (sobolevCritPower N) lam U →
      (∃ r ∈ Ico (0 : ℝ) 1, U r ≠ 0) →
      unitSphereArea N * (∫ r in (0 : ℝ)..1, r ^ (N - 1) * U r ^ 2) ≤ ρ_N := by
  rcases thm_main_critical_mass_bound hN with ⟨ρ_N, hρ_pos, hbound, _⟩
  refine ⟨ρ_N, hρ_pos, fun U lam hU ⟨r₀, hr₀, hUr₀⟩ ↦ ?_⟩
  rcases exists_even_c2_and_isRadialDirichletSol_of_isOneDimRadialSol hN
    (one_lt_sobolevCritPower hN) hU with ⟨V, _, hV2, hVU, hsol⟩
  have hN1 : 1 ≤ N := by omega
  have hnt : IsNontrivialOnUnitBall (radialLift (N := N) V) := by
    rw [isNontrivialOnUnitBall_iff]
    let x₀ : EuclideanSpace ℝ (Fin N) := r₀ • radialBasisZero hN1
    have hnorm : ‖x₀‖ = r₀ := by
      simp [x₀, norm_smul, abs_of_nonneg hr₀.1]
    refine ⟨x₀, ?_, ?_⟩
    · rw [mem_ball_zero_iff, hnorm]; exact hr₀.2
    · rw [radialLift_apply, hnorm, hVU ⟨hr₀.1, hr₀.2.le⟩]
      exact hUr₀
  have hmass_le := hbound (radialLift V) lam hsol hnt
  rw [ballMass_radialLift hN1 hV2.continuous.continuousOn] at hmass_le
  have hint_eq : (∫ r in (0 : ℝ)..1, r ^ (N - 1) * V r ^ 2) =
      ∫ r in (0 : ℝ)..1, r ^ (N - 1) * U r ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    rw [hVU hr]
  rwa [hint_eq] at hmass_le

end Papers.arxiv_2610_04935

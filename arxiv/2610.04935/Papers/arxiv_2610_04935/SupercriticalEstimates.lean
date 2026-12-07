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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_04935.Defs
public import Papers.arxiv_2610_04935.RadialShootingODE
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2610_04935.OscillationAndZeros
import Papers.arxiv_2610_04935.RadialReduction
import Papers.arxiv_2610_04935.RadialShootingEnergy

/-!
# Supercritical Radial Shooting Reduction, Fowler Exchange Bound, and Outer Decay

This module formalizes the supercritical ODE mechanism for `-Δu + λu = |u|^(p - 1) u` on the
Euclidean unit ball `B₁ ⊂ ℝ^N` (`N ≥ 3`, `p > (N + 2) / (N - 2)`): the equivalence between
nontrivial radial Dirichlet solutions and zeros of the regular nonlinear Helmholtz shooting
profile `z_A`, the uniform Fowler core estimate on `(0, R]` via integrating factors from `-∞`,
the outer Liouville energy decay `O(s^(-(N - 1)/2))` on `[R₀, ∞)`, and the resulting global
pointwise envelope and uniform weighted `L²` integral bounds.

## Main declarations

* `Papers.arxiv_2610_04935.superShootSol`,
  `Papers.arxiv_2610_04935.superRescaleProfile`: supercritical nonlinear Helmholtz shooting
  profile `z_A` and rescaled ball profile `u(x) = S^α z_A(S ‖x‖)`.
* `Papers.arxiv_2610_04935.isRadialDirichletSol_superRescaleProfile`,
  `Papers.arxiv_2610_04935.exists_superShootSol_of_isRadialDirichletSol`,
  `Papers.arxiv_2610_04935.existsUnique_superRescaleProfile_of_pos`: bijection between
  nontrivial classical radial Dirichlet solutions on `B₁` and positive zeros of `z_A`, with
  uniqueness under `u(0) > 0`.
* `Papers.arxiv_2610_04935.superFowlerW`,
  `Papers.arxiv_2610_04935.superFowlerEnergy`,
  `Papers.arxiv_2610_04935.lem_exchange_core_bound`: supercritical Fowler transformation,
  energy identity, coercivity, integrating factor from `-∞`, and uniform core bound on `(0, R]`.
* `Papers.arxiv_2610_04935.lem_outer_energy_decay`: uniform outer Liouville energy decay
  `|z_A(s)| + |z_A'(s)| ≤ C s^(-(N - 1)/2)` on `[R₀, ∞)`.
* `Papers.arxiv_2610_04935.superShootSol_envelope_bound`,
  `Papers.arxiv_2610_04935.superShootSol_weighted_integral_bound`: global envelope
  `min(A, s^(-α))` and uniform `S^(N - 2α)` weighted `L²` integral estimate.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 717–938, 980–1015;
  `\label{eq:superproblem}`).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Supercritical Helmholtz Shooting Profile and Radial PDE Bijection -/

/-- Regular supercritical nonlinear Helmholtz shooting solution `z_A` solving
`z_A''(s) + ((N - 1) / s) z_A'(s) + z_A(s) + |z_A(s)|^(p - 1) z_A(s) = 0` (`s > 0`) with
`z_A(0) = A` and `z_A'(0) = 0`. -/
noncomputable def superShootSol (N : ℕ) (p A : ℝ) : ℝ → ℝ :=
  radialShootSol N p 1 1 A

theorem superShootSol_def (N : ℕ) (p A : ℝ) :
    superShootSol N p A = radialShootSol N p 1 1 A := by rfl

@[simp]
theorem superShootSol_apply (N : ℕ) (p A s : ℝ) :
    superShootSol N p A s = radialShootSol N p 1 1 A s := by rfl

/-- `superShootSol N p A` is `C²` on all of `ℝ` for `N ≥ 3` and `p > 1`. -/
theorem contDiff_two_superShootSol {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A : ℝ) :
    ContDiff ℝ 2 (superShootSol N p A) := by
  rw [superShootSol_def]
  exact contDiff_two_radialShootSol hN hp zero_lt_one zero_le_one A

/-- `superShootSol N p A` is an even function on `ℝ` for `N ≥ 3` and `p > 1`. -/
theorem even_superShootSol {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A : ℝ) :
    Function.Even (superShootSol N p A) := by
  rw [superShootSol_def]
  exact even_radialShootSol hN hp zero_lt_one zero_le_one A

/-- Origin value `z_A(0) = A` of `superShootSol N p A`. -/
theorem superShootSol_zero {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A : ℝ) :
    superShootSol N p A 0 = A := by
  rw [superShootSol_apply]
  exact radialShootSol_zero hN hp zero_lt_one zero_le_one A

/-- Vanishing radial slope `z_A'(0) = 0` of `superShootSol N p A` at the origin. -/
theorem deriv_superShootSol_zero {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A : ℝ) :
    deriv (superShootSol N p A) 0 = 0 := by
  rw [superShootSol_def]
  exact deriv_radialShootSol_zero hN hp zero_lt_one zero_le_one A

/-- `superShootSol N p A` satisfies the nonlinear radial Helmholtz ODE on `(0, ∞)`. -/
theorem superShootSol_ode {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A : ℝ) {s : ℝ}
    (hs : 0 < s) :
    deriv (deriv (superShootSol N p A)) s +
      ((N : ℝ) - 1) / s * deriv (superShootSol N p A) s +
      superShootSol N p A s +
      powerNonlin p (superShootSol N p A s) = 0 := by
  have hode := radialShootSol_ode hN hp zero_lt_one zero_le_one A hs
  rw [← superShootSol_def] at hode
  linarith

/-- Global amplitude bound `|z_A(s)| ≤ A` for `A > 0` from radial mechanical energy dissipation. -/
theorem abs_superShootSol_le {N : ℕ} {p A : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hA : 0 < A) (s : ℝ) :
    |superShootSol N p A s| ≤ A := by
  rw [superShootSol_apply]
  exact (abs_radialShootSol_le_init hN hp zero_lt_one zero_le_one A s).trans_eq (abs_of_pos hA)

/-- Rescaled Euclidean ball profile `u(x) = S^α z_A(S ‖x‖)` (`α = 2 / (p - 1)`). -/
noncomputable def superRescaleProfile (N : ℕ) (p A S : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  S ^ superAlpha p * superShootSol N p A (S * ‖x‖)

theorem superRescaleProfile_def (N : ℕ) (p A S : ℝ) :
    superRescaleProfile N p A S =
      fun x ↦ S ^ superAlpha p * superShootSol N p A (S * ‖x‖) := by rfl

@[simp]
theorem superRescaleProfile_apply (N : ℕ) (p A S : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    superRescaleProfile N p A S x = S ^ superAlpha p * superShootSol N p A (S * ‖x‖) := by rfl

private lemma radialShootSol_super_rescale_eq {N : ℕ} {p A S : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hS : 0 < S) :
    (fun r ↦ S ^ superAlpha p * superShootSol N p A (S * r)) =
      radialShootSol N p (S ^ 2) 1 (S ^ superAlpha p * A) := by
  have h1 := radialShootSol_mul_r hN hp zero_lt_one zero_le_one hS A
  simp only [mul_one] at h1
  have hSα : 0 < S ^ superAlpha p := Real.rpow_pos_of_pos hS _
  have h2 := radialShootSol_mul_amp hN hp (sq_pos_of_pos hS) (sq_nonneg S) hSα A
  have hpow : (S ^ superAlpha p) ^ (p - 1) = S ^ 2 := by
    rw [← Real.rpow_mul hS.le, superAlpha_mul_sub_one hp, Real.rpow_two]
  have hdiv : S ^ 2 / (S ^ superAlpha p) ^ (p - 1) = 1 := by
    rw [hpow, div_self (sq_pos_of_pos hS).ne']
  rw [hdiv] at h2
  ext r
  rw [superShootSol_apply]
  exact (congrFun (funext fun t ↦ congrArg (S ^ superAlpha p * ·) (congrFun h1 t)) r).trans
    (congrFun h2 r)

/-- Polar `L²` mass formula for `superRescaleProfile N p A S` on the Euclidean unit ball `B₁`. -/
theorem ballMass_superRescaleProfile {N : ℕ} (hN : 3 ≤ N) {p A S : ℝ} (hp : 1 < p)
    (hS : 0 < S) :
    ballMass (superRescaleProfile N p A S) =
      unitSphereArea N * S ^ (2 * superAlpha p - (N : ℝ)) *
        ∫ s in (0 : ℝ)..S, (superShootSol N p A s) ^ 2 * s ^ (N - 1) := by
  let v : ℝ → ℝ := fun r ↦ S ^ superAlpha p * superShootSol N p A (S * r)
  have hv_cont : Continuous v :=
    continuous_const.mul
      ((contDiff_two_superShootSol hN hp A).continuous.comp (continuous_const.mul continuous_id))
  have hlift : superRescaleProfile N p A S = radialLift (N := N) v := by
    ext x; simp [v]
  rw [hlift, ballMass_radialLift (by omega : 1 ≤ N) hv_cont.continuousOn]
  have hsub := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ (superShootSol N p A s) ^ 2 * s ^ (N - 1)) (c := S)
  simp only [mul_zero, mul_one] at hsub
  have hint_rew : (∫ r in (0 : ℝ)..1, r ^ (N - 1) * v r ^ 2) =
      S ^ (2 * superAlpha p) * S ^ (-(N : ℝ)) *
        (S * ∫ r in (0 : ℝ)..1, (superShootSol N p A (S * r)) ^ 2 * (S * r) ^ (N - 1)) := by
    have hS_pow : S * S ^ (N - 1) = S ^ N := by
      rw [mul_comm, ← pow_succ, show N - 1 + 1 = N by omega]
    have hSN_inv : S ^ (-(N : ℝ)) * S ^ N = 1 := by
      rw [← Real.rpow_natCast S N, ← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero]
    have hS2α : (S ^ superAlpha p) ^ 2 = S ^ (2 * superAlpha p) := by
      rw [← Real.rpow_natCast (S ^ superAlpha p) 2, ← Real.rpow_mul hS.le]
      congr 1; push_cast; ring
    have hcongr : (fun r : ℝ ↦ (superShootSol N p A (S * r)) ^ 2 * (S * r) ^ (N - 1)) =
        fun r ↦ S ^ (N - 1) * (r ^ (N - 1) * (superShootSol N p A (S * r)) ^ 2) := by
      ext r; rw [mul_pow]; ring
    have hv_congr : (fun r : ℝ ↦ r ^ (N - 1) * v r ^ 2) =
        fun r ↦ (S ^ superAlpha p) ^ 2 * (r ^ (N - 1) * (superShootSol N p A (S * r)) ^ 2) := by
      ext r; dsimp [v]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, hv_congr, intervalIntegral.integral_const_mul,
      hS2α]
    set I := ∫ r in (0 : ℝ)..1, r ^ (N - 1) * (superShootSol N p A (S * r)) ^ 2
    calc
      S ^ (2 * superAlpha p) * I
        = S ^ (2 * superAlpha p) * (S ^ (-(N : ℝ)) * S ^ N) * I := by rw [hSN_inv, mul_one]
      _ = S ^ (2 * superAlpha p) * S ^ (-(N : ℝ)) * (S * (S ^ (N - 1) * I)) := by
          rw [← hS_pow]; ring
  rw [hint_rew, hsub, ← Real.rpow_add hS]
  have hexp : 2 * superAlpha p + -(N : ℝ) = 2 * superAlpha p - (N : ℝ) := by ring
  rw [hexp, mul_assoc]

/-- Every positive zero `S > 0` of `superShootSol N p A` (`A > 0`) yields a nontrivial classical
radial Dirichlet solution `(superRescaleProfile N p A S, -S²)` on the Euclidean unit ball `B₁`. -/
theorem isRadialDirichletSol_superRescaleProfile {N : ℕ} (hN : 3 ≤ N) {p A S : ℝ}
    (hp : sobolevCritPower N < p) (hA : 0 < A) (hS : 0 < S)
    (hz : superShootSol N p A S = 0) :
    IsRadialDirichletSol N p (superRescaleProfile N p A S) (-S ^ 2) ∧
      IsNontrivialOnUnitBall (superRescaleProfile N p A S) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  let y₀ := S ^ superAlpha p * A
  let y := radialShootSol N p (S ^ 2) 1 y₀
  have hy_eq : (fun r ↦ S ^ superAlpha p * superShootSol N p A (S * r)) = y :=
    radialShootSol_super_rescale_eq hN hp1 hS
  have hlift : superRescaleProfile N p A S = radialLift (N := N) y := by
    ext x; rw [superRescaleProfile_apply, radialLift_apply, ← congrFun hy_eq ‖x‖]
  have hy_c2 := contDiff_two_radialShootSol hN hp1 (sq_pos_of_pos hS) zero_le_one y₀
  have hy_even := even_radialShootSol hN hp1 (sq_pos_of_pos hS) zero_le_one y₀
  have hy1 : y 1 = 0 := by
    rw [← congrFun hy_eq 1, mul_one, hz, mul_zero]
  have hsol : IsRadialDirichletSol N p (superRescaleProfile N p A S) (-S ^ 2) := by
    rw [hlift]
    refine isRadialDirichletSol_radialLift hy_c2 hy_even hy1 (fun r hr ↦ ?_) ?_
    · have hode := radialShootSol_ode hN hp1 (sq_pos_of_pos hS) zero_le_one y₀ hr.1
      dsimp only [y] at hode ⊢
      linarith
    · have h0 := deriv_two_radialShootSol_zero hN hp1 (sq_pos_of_pos hS) zero_le_one y₀
      have hy0 : y 0 = y₀ := radialShootSol_zero hN hp1 (sq_pos_of_pos hS) zero_le_one y₀
      dsimp only [y] at h0 hy0 ⊢
      rw [hy0]
      linarith
  refine ⟨hsol, isNontrivialOnUnitBall_iff.mpr ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩⟩
  rw [superRescaleProfile_apply, norm_zero, mul_zero, superShootSol_zero hN hp1 A]
  exact (mul_pos (Real.rpow_pos_of_pos hS _) hA).ne'

private lemma eq_superRescaleProfile_of_pos {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N p u lam) (hu0 : 0 < u 0) :
    let S := √(-lam)
    let A := S ^ (-superAlpha p) * u 0
    lam < 0 ∧ 0 < S ∧ 0 < A ∧ superShootSol N p A S = 0 ∧
      ∀ x ∈ Metric.closedBall 0 1, u x = superRescaleProfile N p A S x := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  have hnt : IsNontrivialOnUnitBall u :=
    isNontrivialOnUnitBall_iff.mpr ⟨0, Metric.mem_ball_self zero_lt_one, hu0.ne'⟩
  have hlam : lam < 0 := lam_neg_of_isRadialDirichletSol hN hp.le hsol hnt
  let S := √(-lam)
  have hS : 0 < S := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hS2 : S ^ 2 = -lam := Real.sq_sqrt (neg_nonneg.mpr hlam.le)
  let A := S ^ (-superAlpha p) * u 0
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hS _) hu0
  have hSA : S ^ superAlpha p * A = u 0 := by
    dsimp only [A]
    rw [← mul_assoc, ← Real.rpow_add hS, add_neg_cancel, Real.rpow_zero, one_mul]
  have h1 : 1 ≤ N := by omega
  rcases isOneDimRadialSol_iff.mp (hsol.isOneDimRadialSol hN) with
    ⟨hU2, hU1, hU'0, hU1_val, hode_orig⟩
  rcases isRadialDirichletSol_iff.mp hsol with ⟨hrad, _⟩
  let U : ℝ → ℝ := radialSlice h1 u
  have hU_eq : Set.EqOn U (radialShootSol N p (S ^ 2) 1 (u 0)) (Icc 0 1) := by
    refine eqOn_radialShootSol_of_ode hN hp1 (sq_pos_of_pos hS) zero_le_one zero_lt_one
      hU2 hU1 (radialSlice_zero h1 u) hU'0 fun r hr ↦ ?_
    have h := hode_orig r hr
    rw [hS2]
    dsimp only [U]
    linarith
  have hshoot_eq : radialShootSol N p (S ^ 2) 1 (u 0) =
      fun r ↦ S ^ superAlpha p * superShootSol N p A (S * r) := by
    rw [← hSA]
    exact (radialShootSol_super_rescale_eq hN hp1 hS).symm
  have hU_prof : ∀ r ∈ Icc (0 : ℝ) 1, U r = S ^ superAlpha p * superShootSol N p A (S * r) := by
    intro r hr
    rw [hU_eq hr, hshoot_eq]
  have hzS : superShootSol N p A S = 0 := by
    have h1_eq := hU_prof 1 ⟨zero_le_one, le_rfl⟩
    dsimp only [U] at h1_eq
    rw [hU1_val, mul_one] at h1_eq
    exact (mul_eq_zero.mp h1_eq.symm).resolve_left (Real.rpow_pos_of_pos hS _).ne'
  refine ⟨hlam, hS, hA, hzS, fun x hx ↦ ?_⟩
  have hnorm : ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩
  rw [← radialSlice_norm (hN := h1) hrad x]
  change U ‖x‖ = superRescaleProfile N p A S x
  rw [hU_prof ‖x‖ hnorm, superRescaleProfile_apply]

/-- Every nontrivial classical radial Dirichlet solution `(u, λ)` on `B₁` in the supercritical
regime satisfies `λ < 0`, `u(0) ≠ 0`, and is represented up to sign `σ ∈ {1, -1}` by
`superRescaleProfile N p A S` at a positive zero `S = √(-λ)` of `superShootSol N p A` with
`A = S^(-α) |u(0)|`. -/
theorem exists_superShootSol_of_isRadialDirichletSol {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N p u lam) (hnt : IsNontrivialOnUnitBall u) :
    let S := √(-lam)
    let A := S ^ (-superAlpha p) * |u 0|
    let σ : ℝ := if 0 < u 0 then 1 else -1
    lam < 0 ∧ u 0 ≠ 0 ∧ 0 < S ∧ 0 < A ∧ superShootSol N p A S = 0 ∧
      (∀ x ∈ Metric.closedBall 0 1, u x = σ * superRescaleProfile N p A S x) ∧
      ballMass u = ballMass (superRescaleProfile N p A S) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  have hu0_ne : u 0 ≠ 0 := eval_zero_ne_zero_of_isRadialDirichletSol hN hp1 hsol hnt
  let S := √(-lam)
  let A := S ^ (-superAlpha p) * |u 0|
  let σ : ℝ := if 0 < u 0 then 1 else -1
  have hmain : lam < 0 ∧ 0 < S ∧ 0 < A ∧ superShootSol N p A S = 0 ∧
      ∀ x ∈ Metric.closedBall 0 1, u x = σ * superRescaleProfile N p A S x := by
    by_cases hpos : 0 < u 0
    · have hσ : σ = 1 := by simp [σ, hpos]
      have habs : A = S ^ (-superAlpha p) * u 0 := by dsimp [A]; rw [abs_of_pos hpos]
      rcases eq_superRescaleProfile_of_pos hN hp hsol hpos with ⟨hlam, hS, hA, hz, heq⟩
      rw [← habs] at hA hz heq
      exact ⟨hlam, hS, hA, hz, fun x hx ↦ by rw [hσ, one_mul, heq x hx]⟩
    · have hσ : σ = -1 := by simp [σ, hpos]
      have hu0_neg : u 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu0_ne
      have hneg_pos : 0 < (-u) 0 := by simp [hu0_neg]
      have habs : A = S ^ (-superAlpha p) * (-u) 0 := by
        change S ^ (-superAlpha p) * |u 0| = S ^ (-superAlpha p) * (-u 0)
        rw [abs_of_neg hu0_neg]
      rcases eq_superRescaleProfile_of_pos hN hp hsol.neg hneg_pos with ⟨hlam, hS, hA, hz, heq⟩
      rw [← habs] at hA hz heq
      refine ⟨hlam, hS, hA, hz, fun x hx ↦ ?_⟩
      have hx_eq := heq x hx
      simp only [Pi.neg_apply] at hx_eq
      rw [hσ]
      linarith
  rcases hmain with ⟨hlam, hS, hA, hz, heq⟩
  refine ⟨hlam, hu0_ne, hS, hA, hz, heq, ?_⟩
  rw [ballMass_def, ballMass_def]
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  rw [heq x (Metric.ball_subset_closedBall hx), abs_mul]
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  rw [hσ_abs, one_mul]

/-- Under the positive origin normalization `u(0) > 0`, the representation parameters `(A, S)` of
a classical radial Dirichlet solution `(u, λ)` are uniquely determined by `S = √(-λ)` and
`A = S^(-α) u(0)`. -/
theorem existsUnique_superRescaleProfile_of_pos {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N p u lam) (hu0 : 0 < u 0) :
    ∃! q : ℝ × ℝ, 0 < q.1 ∧ 0 < q.2 ∧ lam = -q.2 ^ 2 ∧
      superShootSol N p q.1 q.2 = 0 ∧
      ∀ x ∈ Metric.closedBall 0 1, u x = superRescaleProfile N p q.1 q.2 x := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  rcases eq_superRescaleProfile_of_pos hN hp hsol hu0 with ⟨hlam, hS, hA, hz, heq⟩
  let S := √(-lam)
  let A := S ^ (-superAlpha p) * u 0
  have hlam_eq : lam = -S ^ 2 := by
    have hsq : S ^ 2 = -lam := Real.sq_sqrt (neg_nonneg.mpr hlam.le)
    linarith
  refine ⟨(A, S), ⟨hA, hS, hlam_eq, hz, heq⟩, ?_⟩
  rintro ⟨A', S'⟩ ⟨_, hS', hlam', _, heq'⟩
  have hS'_eq : S' = S := by
    have hsq : -lam = S' ^ 2 := by linarith
    dsimp [S]
    rw [hsq, Real.sqrt_sq hS'.le]
  have hA'_eq : A' = A := by
    have h0 := heq' 0 (Metric.mem_closedBall_self zero_le_one)
    rw [superRescaleProfile_apply, norm_zero, mul_zero, superShootSol_zero hN hp1 A'] at h0
    rw [hS'_eq] at h0
    dsimp [A]
    rw [h0, ← mul_assoc, ← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero, one_mul]
  exact Prod.ext hA'_eq hS'_eq

/-! ### 2. Supercritical Fowler Transformation, Coercivity, and Core Exchange Bound -/

/-- Supercritical Fowler profile `w_A(t) = e^(α t) z_A(e^t)` (`s = e^t`, `α = 2 / (p - 1)`). -/
noncomputable def superFowlerW (N : ℕ) (p A t : ℝ) : ℝ :=
  Real.exp (superAlpha p * t) * superShootSol N p A (Real.exp t)

theorem superFowlerW_def (N : ℕ) (p A : ℝ) :
    superFowlerW N p A =
      fun t ↦ Real.exp (superAlpha p * t) * superShootSol N p A (Real.exp t) := by rfl

@[simp]
theorem superFowlerW_apply (N : ℕ) (p A t : ℝ) :
    superFowlerW N p A t = Real.exp (superAlpha p * t) * superShootSol N p A (Real.exp t) := by rfl

/-- Supercritical Fowler energy
`ℋ_A(t) = w_A'(t)² / 2 - (c / 2) w_A(t)² + (e^(2t) / 2) w_A(t)² + |w_A(t)|^(p + 1) / (p + 1)`. -/
noncomputable def superFowlerEnergy (N : ℕ) (p A t : ℝ) : ℝ :=
  (deriv (superFowlerW N p A) t) ^ 2 / 2 -
    superFowlerC N p / 2 * (superFowlerW N p A t) ^ 2 +
    Real.exp (2 * t) / 2 * (superFowlerW N p A t) ^ 2 +
    |superFowlerW N p A t| ^ (p + 1) / (p + 1)

theorem superFowlerEnergy_def (N : ℕ) (p A : ℝ) :
    superFowlerEnergy N p A = fun t ↦
      (deriv (superFowlerW N p A) t) ^ 2 / 2 -
        superFowlerC N p / 2 * (superFowlerW N p A t) ^ 2 +
        Real.exp (2 * t) / 2 * (superFowlerW N p A t) ^ 2 +
        |superFowlerW N p A t| ^ (p + 1) / (p + 1) := by rfl

@[simp]
theorem superFowlerEnergy_apply (N : ℕ) (p A t : ℝ) :
    superFowlerEnergy N p A t =
      (deriv (superFowlerW N p A) t) ^ 2 / 2 -
        superFowlerC N p / 2 * (superFowlerW N p A t) ^ 2 +
        Real.exp (2 * t) / 2 * (superFowlerW N p A t) ^ 2 +
        |superFowlerW N p A t| ^ (p + 1) / (p + 1) := by rfl

private lemma hasDerivAt_superFowlerW {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A t : ℝ) :
    HasDerivAt (superFowlerW N p A)
      (superAlpha p * superFowlerW N p A t +
        Real.exp ((superAlpha p + 1) * t) * deriv (superShootSol N p A) (Real.exp t)) t := by
  let z := superShootSol N p A
  have hz_diff : Differentiable ℝ z :=
    (contDiff_two_superShootSol hN hp A).of_le one_le_two |>.differentiable one_ne_zero
  have hd1 : HasDerivAt (fun τ ↦ Real.exp (superAlpha p * τ))
      (superAlpha p * Real.exp (superAlpha p * t)) t :=
    ((Real.hasDerivAt_exp (superAlpha p * t)).comp t
      ((hasDerivAt_id t).const_mul (superAlpha p))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ ↦ z (Real.exp τ))
      (deriv z (Real.exp t) * Real.exp t) t :=
    (hz_diff (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t)
  rw [superFowlerW_apply, superFowlerW_def]
  refine (hd1.mul hd2).congr_deriv ?_
  rw [show (superAlpha p + 1) * t = superAlpha p * t + t by ring, Real.exp_add]
  dsimp [z]
  ring

private lemma deriv_superFowlerW_eq {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A t : ℝ) :
    deriv (superFowlerW N p A) t =
      superAlpha p * superFowlerW N p A t +
        Real.exp ((superAlpha p + 1) * t) * deriv (superShootSol N p A) (Real.exp t) :=
  (hasDerivAt_superFowlerW hN hp A t).deriv

private lemma hasDerivAt_deriv_superFowlerW {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (A t : ℝ) :
    HasDerivAt (deriv (superFowlerW N p A))
      (-superBeta N p * deriv (superFowlerW N p A) t +
        superFowlerC N p * superFowlerW N p A t -
        Real.exp (2 * t) * superFowlerW N p A t -
        powerNonlin p (superFowlerW N p A t)) t := by
  let z := superShootSol N p A
  let w := superFowlerW N p A
  let α := superAlpha p
  have hz_c2 := contDiff_two_superShootSol hN hp A
  have hdz_diff : Differentiable ℝ (deriv z) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) z from hz_c2)).2.2.differentiable
      one_ne_zero
  have hdw_eq : deriv w = fun τ ↦ α * w τ + Real.exp ((α + 1) * τ) * deriv z (Real.exp τ) :=
    funext fun τ ↦ deriv_superFowlerW_eq hN hp A τ
  have hd_w : HasDerivAt w (deriv w t) t :=
    (hasDerivAt_superFowlerW hN hp A t).congr_deriv (deriv_superFowlerW_eq hN hp A t).symm
  have hd_exp : HasDerivAt (fun τ ↦ Real.exp ((α + 1) * τ))
      ((α + 1) * Real.exp ((α + 1) * t)) t :=
    ((Real.hasDerivAt_exp ((α + 1) * t)).comp t
      ((hasDerivAt_id t).const_mul (α + 1))).congr_deriv (by ring)
  have hd_dz : HasDerivAt (fun τ ↦ deriv z (Real.exp τ))
      (deriv (deriv z) (Real.exp t) * Real.exp t) t :=
    (hdz_diff (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t)
  have hd_sum := (hd_w.const_mul α).fun_add (hd_exp.fun_mul hd_dz)
  rw [← hdw_eq] at hd_sum
  refine hd_sum.congr_deriv ?_
  set s := Real.exp t
  have hs_pos : 0 < s := Real.exp_pos t
  have hode := superShootSol_ode hN hp A hs_pos
  have hexp_s : Real.exp ((α + 1) * t) * s = Real.exp (α * t) * s ^ 2 := by
    dsimp [s]; rw [show (α + 1) * t = α * t + t by ring, Real.exp_add]; ring
  have hnonlin : powerNonlin p (w t) = Real.exp (α * t) * s ^ 2 * powerNonlin p (z s) := by
    dsimp [w, z, s]
    rw [superFowlerW_apply, powerNonlin_mul_nonneg hp (Real.exp_nonneg _),
      ← Real.exp_mul, show α * t * p = (α * p) * t by ring,
      superAlpha_mul_eq_add_two hp, show (α + 2) * t = α * t + 2 * t by ring,
      Real.exp_add, show 2 * t = t + t by ring, Real.exp_add, sq]
  have hlin_s : Real.exp (2 * t) * w t = Real.exp (α * t) * s ^ 2 * z s := by
    dsimp [w, z, s]
    rw [superFowlerW_apply, show 2 * t = t + t by ring, Real.exp_add, sq]
    ring
  have hdrift : Real.exp (α * t) * s ^ 2 * (((N : ℝ) - 1) / s * deriv z s) =
      ((N : ℝ) - 1) * (deriv w t - α * w t) := by
    have hdw_t := deriv_superFowlerW_eq hN hp A t
    have hexp1 : Real.exp ((α + 1) * t) = Real.exp (α * t) * s := by
      dsimp [s]; rw [show (α + 1) * t = α * t + t by ring, Real.exp_add]
    have hsub : Real.exp (α * t) * s * deriv z s = deriv w t - α * w t := by
      dsimp [w, z, α] at hdw_t ⊢; rw [← hexp1]; linarith
    have hs_ne : s ≠ 0 := hs_pos.ne'
    calc
      Real.exp (α * t) * s ^ 2 * (((N : ℝ) - 1) / s * deriv z s)
        = ((N : ℝ) - 1) * (Real.exp (α * t) * s * deriv z s) := by field_simp
      _ = ((N : ℝ) - 1) * (deriv w t - α * w t) := by rw [hsub]
  have hdw_sub : Real.exp ((α + 1) * t) * deriv z s = deriv w t - α * w t := by
    have hdw_t := deriv_superFowlerW_eq hN hp A t
    dsimp [w, z, α] at hdw_t ⊢
    linarith
  have hmul_ode : Real.exp (α * t) * s ^ 2 *
      (deriv (deriv z) s + ((N : ℝ) - 1) / s * deriv z s + z s + powerNonlin p (z s)) = 0 := by
    dsimp [z, s]; rw [hode, mul_zero]
  rw [superBeta_def, superFowlerC_def]
  dsimp [α, w, z, s] at hdw_sub hnonlin hlin_s hexp_s hdrift hmul_ode ⊢
  linear_combination (superAlpha p + 1) * hdw_sub +
    deriv (deriv (superShootSol N p A)) (Real.exp t) * hexp_s + hmul_ode - hdrift +
    hlin_s + hnonlin

/-- Exact second-order ODE for the supercritical Fowler profile `w_A = superFowlerW N p A`. -/
theorem superFowlerW_ode {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp : 1 < p) (A t : ℝ) :
    deriv (deriv (superFowlerW N p A)) t +
      superBeta N p * deriv (superFowlerW N p A) t -
      superFowlerC N p * superFowlerW N p A t +
      Real.exp (2 * t) * superFowlerW N p A t +
      powerNonlin p (superFowlerW N p A t) = 0 := by
  rw [(hasDerivAt_deriv_superFowlerW hN hp A t).deriv]
  ring

/-- Derivative identity `ℋ_A'(t) = -β w_A'(t)² + e^(2t) w_A(t)²` for `superFowlerEnergy`. -/
theorem hasDerivAt_superFowlerEnergy {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp : 1 < p) (A t : ℝ) :
    HasDerivAt (superFowlerEnergy N p A)
      (-superBeta N p * (deriv (superFowlerW N p A) t) ^ 2 +
        Real.exp (2 * t) * (superFowlerW N p A t) ^ 2) t := by
  let w := superFowlerW N p A
  have hdw : HasDerivAt w (deriv w t) t :=
    (hasDerivAt_superFowlerW hN hp A t).congr_deriv (deriv_superFowlerW_eq hN hp A t).symm
  have hd2w := hasDerivAt_deriv_superFowlerW hN hp A t
  have hd1 : HasDerivAt (fun τ ↦ (deriv w τ) ^ 2 / 2)
      (deriv w t * (-superBeta N p * deriv w t + superFowlerC N p * w t -
        Real.exp (2 * t) * w t - powerNonlin p (w t))) t :=
    ((hd2w.pow 2).div_const 2).congr_deriv (by dsimp [w]; ring)
  have hd2 : HasDerivAt (fun τ ↦ superFowlerC N p / 2 * (w τ) ^ 2)
      (superFowlerC N p * w t * deriv w t) t :=
    ((hdw.pow 2).const_mul (superFowlerC N p / 2)).congr_deriv (by ring)
  have hd_e2 : HasDerivAt (fun τ ↦ Real.exp (2 * τ) / 2) (Real.exp (2 * t)) t :=
    (((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).div_const 2).congr_deriv
      (by ring)
  have hd3 : HasDerivAt (fun τ ↦ Real.exp (2 * τ) / 2 * (w τ) ^ 2)
      (Real.exp (2 * t) * (w t) ^ 2 + Real.exp (2 * t) * w t * deriv w t) t :=
    (hd_e2.mul (hdw.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have hd4 : HasDerivAt (fun τ ↦ |w τ| ^ (p + 1) / (p + 1))
      (powerNonlin p (w t) * deriv w t) t :=
    (hasDerivAt_abs_rpow_div hp (s := w t)).comp t hdw
  rw [superFowlerEnergy_def]
  exact (((hd1.sub hd2).add hd3).add hd4).congr_deriv (by dsimp [w]; ring)

/-- As `t → -∞`, `superFowlerEnergy N p A t → 0` for every fixed `A`. -/
theorem tendsto_superFowlerEnergy_atBot {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp : 1 < p) (A : ℝ) :
    Tendsto (superFowlerEnergy N p A) atBot (𝓝 0) := by
  let z := superShootSol N p A
  have hz_c2 := contDiff_two_superShootSol hN hp A
  have hdz_cont : Continuous (deriv z) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) z from hz_c2)).2.2.continuous
  have ht_exp : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot
  have ht_α : Tendsto (fun t : ℝ ↦ Real.exp (superAlpha p * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (superAlpha_pos hp))
  have ht_2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot zero_lt_two)
  have ht_α1 : Tendsto (fun t : ℝ ↦ Real.exp ((superAlpha p + 1) * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith [superAlpha_pos hp]))
  have ht_z : Tendsto (fun t ↦ z (Real.exp t)) atBot (𝓝 (z 0)) :=
    hz_c2.continuous.continuousAt.tendsto.comp ht_exp
  have ht_dz : Tendsto (fun t ↦ deriv z (Real.exp t)) atBot (𝓝 (deriv z 0)) :=
    hdz_cont.continuousAt.tendsto.comp ht_exp
  have ht_w : Tendsto (superFowlerW N p A) atBot (𝓝 0) := by
    rw [superFowlerW_def]
    have hmul := ht_α.mul ht_z
    rwa [zero_mul] at hmul
  have ht_dw : Tendsto (deriv (superFowlerW N p A)) atBot (𝓝 0) := by
    have heq : deriv (superFowlerW N p A) = fun t ↦
        superAlpha p * superFowlerW N p A t +
          Real.exp ((superAlpha p + 1) * t) * deriv z (Real.exp t) :=
      funext fun t ↦ deriv_superFowlerW_eq hN hp A t
    rw [heq]
    have hsum := (ht_w.const_mul (superAlpha p)).add (ht_α1.mul ht_dz)
    rwa [mul_zero, zero_mul, add_zero] at hsum
  have ht_pow : Tendsto (fun t ↦ |superFowlerW N p A t| ^ (p + 1) / (p + 1)) atBot (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ |x| ^ (p + 1) / (p + 1)) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _
    have hcomp : Tendsto ((fun x : ℝ ↦ |x| ^ (p + 1) / (p + 1)) ∘ superFowlerW N p A) atBot
        (𝓝 (|(0 : ℝ)| ^ (p + 1) / (p + 1))) :=
      hc.continuousAt.tendsto.comp ht_w
    rwa [abs_zero, Real.zero_rpow (by linarith : p + 1 ≠ 0), zero_div] at hcomp
  rw [superFowlerEnergy_def]
  have hlim := ((((ht_dw.pow 2).div_const 2).sub
    ((ht_w.pow 2).const_mul (superFowlerC N p / 2))).add
    ((ht_2.div_const 2).mul (ht_w.pow 2))).add ht_pow
  convert hlim using 2
  norm_num

private lemma sq_le_one_add_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    x ^ 2 ≤ 1 + |x| ^ (p + 1) := by
  have hnn : 0 ≤ |x| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg x) _
  rcases le_or_gt |x| 1 with hx | hx
  · have hsq : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  · have h2 : x ^ 2 = |x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
    have hle : |x| ^ (2 : ℝ) ≤ |x| ^ (p + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    linarith

private lemma quad_le_half_rpow_add_const {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    ∃ K₀ > 0, ∀ x : ℝ, c / 2 * x ^ 2 ≤ |x| ^ (p + 1) / (2 * (p + 1)) + K₀ := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hp_add_pos : 0 < p + 1 := by linarith
  let B : ℝ := (c * (p + 1)) ^ (1 / (p - 1))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (mul_pos hc hp_add_pos) _
  refine ⟨c / 2 * B ^ 2 + 1, by positivity, fun x ↦ ?_⟩
  rcases le_or_gt |x| B with hx | hx
  · have hsq : x ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h1 : c / 2 * x ^ 2 ≤ c / 2 * B ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : 0 ≤ |x| ^ (p + 1) / (2 * (p + 1)) := by positivity
    linarith
  · have hx_pos : 0 < |x| := hB_pos.trans hx
    have hB_pow : B ^ (p - 1) = c * (p + 1) := by
      dsimp [B]
      rw [← Real.rpow_mul (mul_pos hc hp_add_pos).le, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    have hx_pow : c * (p + 1) ≤ |x| ^ (p - 1) := by
      rw [← hB_pow]
      exact Real.rpow_le_rpow hB_pos.le hx.le hp1_pos.le
    have hmul : c * (p + 1) * x ^ 2 ≤ |x| ^ (p + 1) := by
      calc
        c * (p + 1) * x ^ 2 ≤ |x| ^ (p - 1) * |x| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs]
          exact mul_le_mul_of_nonneg_right hx_pow (sq_nonneg _)
        _ = |x| ^ (p - 1 + 2) := (Real.rpow_add hx_pos (p - 1) 2).symm
        _ = |x| ^ (p + 1) := by ring_nf
    have hdiv : c / 2 * x ^ 2 ≤ |x| ^ (p + 1) / (2 * (p + 1)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (p + 1))]
      linarith
    have hK_pos : 0 ≤ c / 2 * B ^ 2 + 1 := by positivity
    linarith

/-- Uniform Fowler coercivity and integrating-factor bound from `-∞`: there exist `K > 0` and
`C > 0` depending only on `(N, p)` such that `F_A(t) = superFowlerEnergy N p A t + K` controls
`1 + w_A(t)² + w_A'(t)² + |w_A(t)|^(p + 1)`, `t ↦ F_A(t) exp(-(C / 2) e^(2t))` is antitone on `ℝ`
with limit `K` at `-∞`, and `F_A(t) ≤ K exp((C / 2) e^(2t))` for all `A, t ∈ ℝ`. -/
theorem exists_superFowlerEnergy_gronwall {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    ∃ K > 0, ∃ C > 0, ∀ A : ℝ,
      Antitone (fun t ↦
        (superFowlerEnergy N p A t + K) * Real.exp (-(C / 2) * Real.exp (2 * t))) ∧
      (∀ t : ℝ,
        1 + (superFowlerW N p A t) ^ 2 + (deriv (superFowlerW N p A) t) ^ 2 +
            |superFowlerW N p A t| ^ (p + 1) ≤
          C * (superFowlerEnergy N p A t + K)) ∧
      (∀ t : ℝ,
        superFowlerEnergy N p A t + K ≤ K * Real.exp ((C / 2) * Real.exp (2 * t))) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  have hc_pos : 0 < superFowlerC N p := superFowlerC_pos hN hp
  have hβ_pos : 0 < superBeta N p := superBeta_pos hN hp
  obtain ⟨K₀, hK₀_pos, hquad⟩ := quad_le_half_rpow_add_const hp1 hc_pos
  let K : ℝ := K₀ + 1
  let C : ℝ := 4 * (p + 1)
  have hK_pos : 0 < K := by positivity
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨K, hK_pos, C, hC_pos, fun A ↦ ?_⟩
  let w := superFowlerW N p A
  let F : ℝ → ℝ := fun t ↦ superFowlerEnergy N p A t + K
  have hcoerc : ∀ t : ℝ,
      1 + (w t) ^ 2 + (deriv w t) ^ 2 + |w t| ^ (p + 1) ≤ C * F t := fun t ↦ by
    have hF_low : 1 + (deriv w t) ^ 2 / 2 + |w t| ^ (p + 1) / (2 * (p + 1)) ≤ F t := by
      dsimp [F, K]
      rw [superFowlerEnergy_apply]
      have hq := hquad (w t)
      have he2 : 0 ≤ Real.exp (2 * t) / 2 * (w t) ^ 2 := by positivity
      have hrp : |w t| ^ (p + 1) / (p + 1) - |w t| ^ (p + 1) / (2 * (p + 1)) =
          |w t| ^ (p + 1) / (2 * (p + 1)) := by
        have hp_ne : p + 1 ≠ 0 := by linarith
        field_simp; ring
      linarith
    have hw_sq := sq_le_one_add_abs_rpow hp1 (w t)
    have h1 : 2 + (deriv w t) ^ 2 + 2 * |w t| ^ (p + 1) ≤ C * F t := by
      have hmul := mul_le_mul_of_nonneg_left hF_low hC_pos.le
      have hexpand : C * (1 + (deriv w t) ^ 2 / 2 + |w t| ^ (p + 1) / (2 * (p + 1))) =
          4 * (p + 1) + 2 * (p + 1) * (deriv w t) ^ 2 + 2 * |w t| ^ (p + 1) := by
        dsimp [C]; have : p + 1 ≠ 0 := by linarith
        field_simp; ring
      rw [hexpand] at hmul
      nlinarith [sq_nonneg (deriv w t)]
    linarith
  let G : ℝ → ℝ := fun t ↦ F t * Real.exp (-(C / 2) * Real.exp (2 * t))
  have hdG : ∀ t : ℝ, HasDerivAt G
      ((-superBeta N p * (deriv w t) ^ 2 + Real.exp (2 * t) * (w t) ^ 2 -
          C * Real.exp (2 * t) * F t) *
        Real.exp (-(C / 2) * Real.exp (2 * t))) t := fun t ↦ by
    have hdF : HasDerivAt F
        (-superBeta N p * (deriv w t) ^ 2 + Real.exp (2 * t) * (w t) ^ 2) t :=
      (hasDerivAt_superFowlerEnergy hN hp1 A t).add_const K
    have hd_in : HasDerivAt (fun τ ↦ -(C / 2) * Real.exp (2 * τ))
        (-C * Real.exp (2 * t)) t :=
      (((Real.hasDerivAt_exp (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)).const_mul (-(C / 2))).congr_deriv (by ring)
    exact (hdF.mul hd_in.exp).congr_deriv (by ring)
  have hG_anti : Antitone G := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hdG t).differentiableAt) fun t ↦ ?_
    rw [(hdG t).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_nonneg _)
    have hw_le : (w t) ^ 2 ≤ C * F t := by
      have hc := hcoerc t
      have hnn1 : 0 ≤ (deriv w t) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ |w t| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
      linarith
    have he_le : Real.exp (2 * t) * (w t) ^ 2 ≤ C * Real.exp (2 * t) * F t := by
      calc
        Real.exp (2 * t) * (w t) ^ 2 ≤ Real.exp (2 * t) * (C * F t) :=
          mul_le_mul_of_nonneg_left hw_le (Real.exp_nonneg _)
        _ = C * Real.exp (2 * t) * F t := by ring
    have hβ_nn : 0 ≤ superBeta N p * (deriv w t) ^ 2 := mul_nonneg hβ_pos.le (sq_nonneg _)
    linarith
  have hG_lim : Tendsto G atBot (𝓝 K) := by
    have htF : Tendsto F atBot (𝓝 K) := by
      simpa [F] using (tendsto_superFowlerEnergy_atBot hN hp1 A).add_const K
    have ht_exp : Tendsto (fun t ↦ Real.exp (-(C / 2) * Real.exp (2 * t))) atBot (𝓝 1) := by
      have ht2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot zero_lt_two)
      have hc : Tendsto (Real.exp ∘ fun t : ℝ ↦ -(C / 2) * Real.exp (2 * t)) atBot
          (𝓝 (Real.exp (-(C / 2) * 0))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (ht2.const_mul (-(C / 2)))
      rwa [mul_zero, Real.exp_zero] at hc
    simpa [G] using htF.mul ht_exp
  refine ⟨hG_anti, hcoerc, fun t ↦ ?_⟩
  have hGt_le : G t ≤ K :=
    ge_of_tendsto hG_lim ((eventually_le_atBot t).mono fun T hT ↦ hG_anti hT)
  have hmul := mul_le_mul_of_nonneg_right hGt_le (Real.exp_nonneg ((C / 2) * Real.exp (2 * t)))
  dsimp [G] at hmul
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Uniform supercritical Fowler bound on `(-∞, log R]` (`R > 0`): `|w_A(t)| + |w_A'(t)|` is
bounded uniformly in `A > 0` and `t ≤ log R`. -/
theorem lem_exchange_fowler_bound {N : ℕ} (hN : 3 ≤ N) {p R : ℝ}
    (hp : sobolevCritPower N < p) (hR : 0 < R) :
    ∃ C > 0, ∀ A > 0, ∀ t ≤ Real.log R,
      |superFowlerW N p A t| + |deriv (superFowlerW N p A) t| ≤ C := by
  obtain ⟨K, hK_pos, C₀, hC₀_pos, hgron⟩ := exists_superFowlerEnergy_gronwall hN hp
  let C : ℝ := C₀ * (K * Real.exp ((C₀ / 2) * R ^ 2))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun A _ t ht ↦ ?_⟩
  have hexp_t_le : Real.exp t ≤ R := by
    rw [← Real.exp_log hR]
    exact Real.exp_le_exp.mpr ht
  have hexp_2t_le : Real.exp (2 * t) ≤ R ^ 2 := by
    have he2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
      rw [show 2 * t = t + t by ring, Real.exp_add, sq]
    rw [he2]
    exact pow_le_pow_left₀ (Real.exp_nonneg t) hexp_t_le 2
  rcases hgron A with ⟨_, hcoerc, hF_bd⟩
  have hFt_le : C₀ * (superFowlerEnergy N p A t + K) ≤ C := by
    refine mul_le_mul_of_nonneg_left ((hF_bd t).trans ?_) hC₀_pos.le
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp_2t_le (by positivity))) hK_pos.le
  let w := superFowlerW N p A t
  let q := deriv (superFowlerW N p A) t
  have hc := (hcoerc t).trans hFt_le
  have h1 : |w| ≤ (1 + w ^ 2) / 2 := by nlinarith [sq_abs w, sq_nonneg (|w| - 1)]
  have h2 : |q| ≤ (1 + q ^ 2) / 2 := by nlinarith [sq_abs q, sq_nonneg (|q| - 1)]
  have h3 : 0 ≤ |w| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg w) _
  have h4 : 0 ≤ w ^ 2 := sq_nonneg w
  have h5 : 0 ≤ q ^ 2 := sq_nonneg q
  dsimp [w, q, C] at hc h1 h2 h3 h4 h5 ⊢
  linarith

/-- Uniform core exchange bound on bounded radial intervals `(0, R]`: for every `R > 0`,
`s^α (|z_A(s)| + s |z_A'(s)|)` is bounded uniformly in `A > 0` and `s ∈ (0, R]`. -/
theorem lem_exchange_core_bound {N : ℕ} (hN : 3 ≤ N) {p R : ℝ}
    (hp : sobolevCritPower N < p) (hR : 0 < R) :
    ∃ C > 0, ∀ A > 0, ∀ s ∈ Ioc 0 R,
      s ^ superAlpha p * (|superShootSol N p A s| + s * |deriv (superShootSol N p A) s|) ≤ C := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  have hα_pos : 0 < superAlpha p := superAlpha_pos hp1
  obtain ⟨C₁, hC₁_pos, hfow⟩ := lem_exchange_fowler_bound hN hp hR
  let M : ℝ := (1 + superAlpha p) * C₁
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM_pos, fun A hA s hs ↦ ?_⟩
  let t : ℝ := Real.log s
  have ht_le : t ≤ Real.log R := Real.log_le_log hs.1 hs.2
  have hwq_le := hfow A hA t ht_le
  have hexp_t : Real.exp t = s := Real.exp_log hs.1
  have hexp_αt : Real.exp (superAlpha p * t) = s ^ superAlpha p := by
    rw [Real.rpow_def_of_pos hs.1, mul_comm]
  let w := superFowlerW N p A t
  let q := deriv (superFowlerW N p A) t
  have hw_eq : s ^ superAlpha p * superShootSol N p A s = w := by
    dsimp [w]; rw [superFowlerW_apply, hexp_αt, hexp_t]
  have hdz_eq : s ^ superAlpha p * (s * deriv (superShootSol N p A) s) = q - superAlpha p * w := by
    have hd := deriv_superFowlerW_eq hN hp1 A t
    have hexp_α1 : Real.exp ((superAlpha p + 1) * t) = s ^ superAlpha p * s := by
      rw [show (superAlpha p + 1) * t = superAlpha p * t + t by ring, Real.exp_add, hexp_αt, hexp_t]
    rw [hexp_α1, hexp_t] at hd
    dsimp [w, q]
    linarith
  have h_abs1 : s ^ superAlpha p * |superShootSol N p A s| = |w| := by
    rw [← hw_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
  have h_abs2 : s ^ superAlpha p * (s * |deriv (superShootSol N p A) s|) ≤
      |q| + superAlpha p * |w| := by
    have hlhs : s ^ superAlpha p * (s * |deriv (superShootSol N p A) s|) =
        |s ^ superAlpha p * (s * deriv (superShootSol N p A) s)| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), abs_of_pos hs.1]
    rw [hlhs, hdz_eq]
    calc
      |q - superAlpha p * w| ≤ |q| + |superAlpha p * w| := abs_sub _ _
      _ = |q| + superAlpha p * |w| := by rw [abs_mul, abs_of_pos hα_pos]
  calc
    s ^ superAlpha p * (|superShootSol N p A s| + s * |deriv (superShootSol N p A) s|)
      = s ^ superAlpha p * |superShootSol N p A s| +
          s ^ superAlpha p * (s * |deriv (superShootSol N p A) s|) := by ring
    _ ≤ |w| + (|q| + superAlpha p * |w|) := add_le_add (le_of_eq h_abs1) h_abs2
    _ ≤ (1 + superAlpha p) * (|w| + |q|) := by nlinarith [abs_nonneg q, hα_pos]
    _ ≤ M := mul_le_mul_of_nonneg_left hwq_le (by positivity)

/-! ### 3. Outer Liouville Energy and Uniform Decay on `[R₀, ∞)` -/

private lemma two_lt_liouvilleM_mul_sub_one {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    2 < liouvilleM N * (p - 1) := by
  have hN2 : 0 < (N : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hp_sub : 4 / ((N : ℝ) - 2) < p - 1 := by
    linarith [sobolevCritPower_sub_one hN]
  have hm_gt : ((N : ℝ) - 2) / 2 < liouvilleM N := by
    rw [liouvilleM_def]; linarith
  calc
    (2 : ℝ) = (((N : ℝ) - 2) / 2) * (4 / ((N : ℝ) - 2)) := by field_simp; ring
    _ < liouvilleM N * (p - 1) :=
      mul_lt_mul'' hm_gt hp_sub (by positivity) (by positivity)

/-- Uniform outer Liouville energy decay: there exist `R₀ > 0` and `C > 0` depending only on
`(N, p)` such that `|z_A(s)| + |z_A'(s)| ≤ C s^(-(N - 1)/2)` for all `A > 0` and `s ≥ R₀`. -/
theorem lem_outer_energy_decay {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    ∃ R₀ > 0, ∃ C > 0, ∀ A > 0, ∀ s ≥ R₀,
      |superShootSol N p A s| + |deriv (superShootSol N p A) s| ≤
        C * s ^ (-liouvilleM N) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  let m := liouvilleM N
  let k := liouvilleK N
  let a := m * (p - 1)
  have hm_pos : 0 < m := liouvilleM_pos hN
  have hk_nn : 0 ≤ k := liouvilleK_nonneg hN
  have ha_pos : 0 < a := lt_trans zero_lt_two (two_lt_liouvilleM_mul_sub_one hN hp)
  let R₀ : ℝ := max 1 (√(2 * k) + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hcoeff_half : ∀ {s : ℝ}, R₀ ≤ s → 1 / 2 ≤ 1 - k / s ^ 2 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hR₀_pos hs
    have hs_gt : √(2 * k) < s := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hs)
    have h2k_le : 2 * k ≤ s ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * k)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_gt.le 2
    have hdiv : k / s ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) zero_lt_two]
      linarith
    linarith
  obtain ⟨C₁, hC₁_pos, hcore⟩ := lem_exchange_core_bound hN hp hR₀_pos
  let B₀ : ℝ := (m + 1) * R₀ ^ (m - superAlpha p) * C₁
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
  let E_init : ℝ := B₀ ^ 2 / 2 + B₀ ^ 2 / 2 + R₀ ^ (-a) * (B₀ ^ (p + 1) / (p + 1))
  let M_E : ℝ := E_init * Real.exp (2 * k / R₀ ^ 2)
  have hM_E_pos : 0 < M_E := by
    have hE_pos : 0 < E_init := by dsimp [E_init]; positivity
    dsimp [M_E]; positivity
  let C_out : ℝ := (m + 2) * (2 * √M_E)
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  refine ⟨R₀, hR₀_pos, C_out, hC_out_pos, fun A hA s hs ↦ ?_⟩
  let z := superShootSol N p A
  let ψ := liouvilleTransform N z
  have hz_c2 := contDiff_two_superShootSol hN hp1 A
  have hz_diff : Differentiable ℝ z := (hz_c2.of_le one_le_two).differentiable one_ne_zero
  have hψ_c2 : ContDiffOn ℝ 2 ψ (Ioi 0) := contDiffOn_two_liouvilleTransform N hz_c2.contDiffOn
  have hψ_c1_d : ContDiffOn ℝ 1 (deriv ψ) (Ioi 0) :=
    hψ_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  let E : ℝ → ℝ := fun r ↦
    (deriv ψ r) ^ 2 / 2 + (1 - k / r ^ 2) / 2 * (ψ r) ^ 2 +
      r ^ (-a) * (|ψ r| ^ (p + 1) / (p + 1))
  let H : ℝ → ℝ := fun r ↦ E r * Real.exp (2 * k / r ^ 2)
  have hE_coerc : ∀ {r : ℝ}, R₀ ≤ r →
      (deriv ψ r) ^ 2 / 2 + (ψ r) ^ 2 / 4 ≤ E r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
    have hc := hcoeff_half hr
    have hpot_nn : 0 ≤ r ^ (-a) * (|ψ r| ^ (p + 1) / (p + 1)) := by positivity
    have hq : (ψ r) ^ 2 / 4 ≤ (1 - k / r ^ 2) / 2 * (ψ r) ^ 2 := by
      nlinarith [sq_nonneg (ψ r)]
    dsimp [E]
    linarith
  have hdE : ∀ {r : ℝ}, 0 < r → HasDerivAt E
      (k / r ^ 3 * (ψ r) ^ 2 - a / (p + 1) * r ^ (-a - 1) * |ψ r| ^ (p + 1)) r := by
    intro r hr
    have hdψ : HasDerivAt ψ (deriv ψ r) r :=
      ((hψ_c2.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by decide)).hasDerivAt
    have hd2ψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) r) r :=
      ((hψ_c1_d.contDiffAt (Ioi_mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
    have hd1 : HasDerivAt (fun x ↦ (deriv ψ x) ^ 2 / 2) (deriv ψ r * deriv (deriv ψ) r) r :=
      ((hd2ψ.pow 2).div_const 2).congr_deriv (by ring)
    have hd_c : HasDerivAt (fun x ↦ (1 - k / x ^ 2) / 2) (k / r ^ 3) r := by
      have hd_inv := (hasDerivAt_const r k).div (hasDerivAt_pow 2 r) (sq_pos_of_pos hr).ne'
      exact (((hasDerivAt_const r (1 : ℝ)).sub hd_inv).div_const 2).congr_deriv
        (by have : r ≠ 0 := hr.ne'; field_simp; ring)
    have hd2 : HasDerivAt (fun x ↦ (1 - k / x ^ 2) / 2 * (ψ x) ^ 2)
        (k / r ^ 3 * (ψ r) ^ 2 + (1 - k / r ^ 2) * ψ r * deriv ψ r) r :=
      (hd_c.mul (hdψ.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)
    have hd_rp : HasDerivAt (fun x ↦ x ^ (-a)) (-a * r ^ (-a - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hd_pot : HasDerivAt (fun x ↦ |ψ x| ^ (p + 1) / (p + 1))
        (powerNonlin p (ψ r) * deriv ψ r) r :=
      (hasDerivAt_abs_rpow_div hp1 (s := ψ r)).comp r hdψ
    have hd3 : HasDerivAt (fun x ↦ x ^ (-a) * (|ψ x| ^ (p + 1) / (p + 1)))
        (-a / (p + 1) * r ^ (-a - 1) * |ψ r| ^ (p + 1) +
          r ^ (-a) * powerNonlin p (ψ r) * deriv ψ r) r :=
      (hd_rp.mul hd_pot).congr_deriv (by ring)
    have hode_z : deriv (deriv z) r + ((N : ℝ) - 1) / r * deriv z r +
        1 * z r + 1 * powerNonlin p (z r) = 0 := by
      dsimp [z]; linarith [superShootSol_ode hN hp1 A hr]
    have hode_ψ := liouvilleTransform_ode hp1 hz_c2 hr hode_z
    have hexp_a : -liouvilleM N * (p - 1) = -a := by dsimp [a, m]; ring
    rw [hexp_a, one_mul] at hode_ψ
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    dsimp [ψ, k] at hode_ψ ⊢
    linear_combination deriv (liouvilleTransform N z) r * hode_ψ
  have hH_cont : ContinuousOn H (Ici R₀) := by
    intro r (hr : R₀ ≤ r)
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
    have hdH_at : DifferentiableAt ℝ H r := by
      have hd_exp := (hasDerivAt_const r (2 * k)).div (hasDerivAt_pow 2 r)
        (sq_pos_of_pos hr_pos).ne'
      exact ((hdE hr_pos).mul hd_exp.exp).differentiableAt
    exact hdH_at.continuousAt.continuousWithinAt
  have hH_anti : AntitoneOn H (Ici R₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦
        (k / r ^ 3 * (ψ r) ^ 2 - a / (p + 1) * r ^ (-a - 1) * |ψ r| ^ (p + 1) -
            4 * k / r ^ 3 * E r) *
          Real.exp (2 * k / r ^ 2))
      (convex_Ici R₀) hH_cont (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Ici] at hr
      have hr_pos : 0 < r := lt_trans hR₀_pos hr
      have hd_in : HasDerivAt (fun x ↦ 2 * k / x ^ 2) (-4 * k / r ^ 3) r :=
        ((hasDerivAt_const r (2 * k)).div (hasDerivAt_pow 2 r)
          (sq_pos_of_pos hr_pos).ne').congr_deriv
          (by have : r ≠ 0 := hr_pos.ne'; field_simp; ring)
      exact ((hdE hr_pos).mul hd_in.exp).congr_deriv
        (by ring) |>.hasDerivWithinAt
    · rw [interior_Ici] at hr
      have hr_pos : 0 < r := lt_trans hR₀_pos hr
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_nonneg _)
      have hψ_le_E : (ψ r) ^ 2 ≤ 4 * E r := by
        have hc := hE_coerc hr.le
        nlinarith [sq_nonneg (deriv ψ r)]
      have hterm1 : k / r ^ 3 * (ψ r) ^ 2 ≤ 4 * k / r ^ 3 * E r := by
        calc
          k / r ^ 3 * (ψ r) ^ 2 ≤ k / r ^ 3 * (4 * E r) :=
            mul_le_mul_of_nonneg_left hψ_le_E (div_nonneg hk_nn (pow_nonneg hr_pos.le 3))
          _ = 4 * k / r ^ 3 * E r := by ring
      have hterm2 : 0 ≤ a / (p + 1) * r ^ (-a - 1) * |ψ r| ^ (p + 1) := by positivity
      linarith
  have hER₀_le : E R₀ ≤ E_init := by
    have hcR₀ := hcore A hA R₀ ⟨hR₀_pos, le_rfl⟩
    have hzR₀ : R₀ ^ superAlpha p * |z R₀| ≤ C₁ := by
      have hnn : 0 ≤ R₀ ^ superAlpha p * (R₀ * |deriv (superShootSol N p A) R₀|) := by positivity
      dsimp [z]; linarith
    have hdzR₀ : R₀ ^ superAlpha p * (R₀ * |deriv z R₀|) ≤ C₁ := by
      have hnn : 0 ≤ R₀ ^ superAlpha p * |superShootSol N p A R₀| := by positivity
      dsimp [z]; linarith
    have hψR₀ : |ψ R₀| ≤ B₀ := by
      dsimp [ψ, B₀]
      rw [liouvilleTransform_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR₀_pos m)]
      have h1 : R₀ ^ m * |z R₀| ≤ R₀ ^ (m - superAlpha p) * C₁ := by
        rw [show m - superAlpha p = m + -superAlpha p by ring, Real.rpow_add hR₀_pos]
        have hz' : |z R₀| ≤ R₀ ^ (-superAlpha p) * C₁ := by
          calc
            |z R₀| = R₀ ^ (-superAlpha p) * (R₀ ^ superAlpha p * |z R₀|) := by
              rw [← mul_assoc, ← Real.rpow_add hR₀_pos, neg_add_cancel, Real.rpow_zero, one_mul]
            _ ≤ R₀ ^ (-superAlpha p) * C₁ :=
              mul_le_mul_of_nonneg_left hzR₀ (Real.rpow_nonneg hR₀_pos.le _)
        calc
          R₀ ^ m * |z R₀| ≤ R₀ ^ m * (R₀ ^ (-superAlpha p) * C₁) :=
            mul_le_mul_of_nonneg_left hz' (Real.rpow_nonneg hR₀_pos.le _)
          _ = R₀ ^ m * R₀ ^ (-superAlpha p) * C₁ := by ring
      nlinarith [Real.rpow_pos_of_pos hR₀_pos (m - superAlpha p), hm_pos, hC₁_pos]
    have hdψR₀ : |deriv ψ R₀| ≤ B₀ := by
      dsimp [ψ]
      rw [deriv_liouvilleTransform N hR₀_pos (hz_diff R₀)]
      have htri : |m * R₀ ^ (m - 1) * z R₀ + R₀ ^ m * deriv z R₀| ≤
          m * R₀ ^ (m - 1) * |z R₀| + R₀ ^ m * |deriv z R₀| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos hm_pos,
            abs_of_pos (Real.rpow_pos_of_pos hR₀_pos _)]
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR₀_pos _)]
      have ht1 : R₀ ^ (m - 1) * |z R₀| ≤ R₀ ^ (m - superAlpha p) * C₁ := by
        have hpow_le : R₀ ^ (m - 1) ≤ R₀ ^ m :=
          Real.rpow_le_rpow_of_exponent_le hR₀_ge1 (by linarith)
        have h1 : R₀ ^ m * |z R₀| ≤ R₀ ^ (m - superAlpha p) * C₁ := by
          calc
            R₀ ^ m * |z R₀| = R₀ ^ (m - superAlpha p) * (R₀ ^ superAlpha p * |z R₀|) := by
              rw [← mul_assoc, ← Real.rpow_add hR₀_pos, sub_add_cancel]
            _ ≤ R₀ ^ (m - superAlpha p) * C₁ :=
              mul_le_mul_of_nonneg_left hzR₀ (Real.rpow_nonneg hR₀_pos.le _)
        exact (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)).trans h1
      have ht2 : R₀ ^ m * |deriv z R₀| ≤ R₀ ^ (m - superAlpha p) * C₁ := by
        have hrew : R₀ ^ m * |deriv z R₀| =
            R₀ ^ (m - 1 - superAlpha p) * (R₀ ^ superAlpha p * (R₀ * |deriv z R₀|)) := by
          have hr1 : R₀ ^ (m - 1 - superAlpha p) * R₀ ^ superAlpha p * R₀ = R₀ ^ m := by
            rw [← Real.rpow_add hR₀_pos, sub_add_cancel, ← Real.rpow_add_one hR₀_pos.ne',
              sub_add_cancel]
          calc
            R₀ ^ m * |deriv z R₀|
              = (R₀ ^ (m - 1 - superAlpha p) * R₀ ^ superAlpha p * R₀) * |deriv z R₀| := by
                rw [hr1]
            _ = R₀ ^ (m - 1 - superAlpha p) * (R₀ ^ superAlpha p * (R₀ * |deriv z R₀|)) := by ring
        rw [hrew]
        calc
          R₀ ^ (m - 1 - superAlpha p) * (R₀ ^ superAlpha p * (R₀ * |deriv z R₀|))
            ≤ R₀ ^ (m - 1 - superAlpha p) * C₁ :=
              mul_le_mul_of_nonneg_left hdzR₀ (Real.rpow_nonneg hR₀_pos.le _)
          _ ≤ R₀ ^ (m - superAlpha p) * C₁ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hR₀_ge1 (by linarith)) hC₁_pos.le
      dsimp [B₀]
      linarith [mul_le_mul_of_nonneg_left ht1 hm_pos.le]
    have hsq1 : (deriv ψ R₀) ^ 2 ≤ B₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdψR₀ 2
    have hsq2 : (ψ R₀) ^ 2 ≤ B₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hψR₀ 2
    have hc_le1 : (1 - k / R₀ ^ 2) / 2 ≤ 1 / 2 := by
      have : 0 ≤ k / R₀ ^ 2 := div_nonneg hk_nn (sq_nonneg R₀)
      linarith
    have hterm2 : (1 - k / R₀ ^ 2) / 2 * (ψ R₀) ^ 2 ≤ B₀ ^ 2 / 2 := by
      calc
        (1 - k / R₀ ^ 2) / 2 * (ψ R₀) ^ 2 ≤ (1 / 2) * (ψ R₀) ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg _)
        _ ≤ B₀ ^ 2 / 2 := by linarith
    have hterm3 : R₀ ^ (-a) * (|ψ R₀| ^ (p + 1) / (p + 1)) ≤
        R₀ ^ (-a) * (B₀ ^ (p + 1) / (p + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR₀_pos.le _)
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hψR₀ (by linarith)) (by linarith)
    dsimp [E, E_init]
    linarith
  have hEs_le : E s ≤ M_E := by
    have hHs := hH_anti (le_rfl : R₀ ∈ Ici R₀) hs hs
    have hexp_ge1 : 1 ≤ Real.exp (2 * k / s ^ 2) :=
      Real.one_le_exp (div_nonneg (by positivity) (sq_nonneg s))
    have hEs_nn : 0 ≤ E s := by
      linarith [hE_coerc hs, sq_nonneg (deriv ψ s), sq_nonneg (ψ s)]
    calc
      E s = E s * 1 := (mul_one _).symm
      _ ≤ H s := mul_le_mul_of_nonneg_left hexp_ge1 hEs_nn
      _ ≤ H R₀ := hHs
      _ ≤ M_E := mul_le_mul_of_nonneg_right hER₀_le (Real.exp_nonneg _)
  have hψs_le : |ψ s| ≤ 2 * √M_E := by
    have hsq : (ψ s) ^ 2 ≤ (2 * √M_E) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM_E_pos.le]
      linarith [hE_coerc hs, sq_nonneg (deriv ψ s), hEs_le]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * √M_E)]
    exact Real.sqrt_le_sqrt hsq
  have hdψs_le : |deriv ψ s| ≤ 2 * √M_E := by
    have hsq : (deriv ψ s) ^ 2 ≤ (2 * √M_E) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM_E_pos.le]
      linarith [hE_coerc hs, sq_nonneg (ψ s), hEs_le, hM_E_pos]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * √M_E)]
    exact Real.sqrt_le_sqrt hsq
  have hs_pos : 0 < s := lt_of_lt_of_le hR₀_pos hs
  have hs_ge1 : 1 ≤ s := hR₀_ge1.trans hs
  have hz_s : z s = s ^ (-m) * ψ s := by
    dsimp [ψ]; rw [liouvilleTransform_def, ← mul_assoc, ← Real.rpow_add hs_pos,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hdz_s : deriv z s = s ^ (-m) * (deriv ψ s - m / s * ψ s) := by
    have hd := deriv_liouvilleTransform N hs_pos (hz_diff s)
    dsimp [ψ] at hd ⊢
    have hr1 : s ^ (m - 1) * z s = liouvilleTransform N z s / s := by
      rw [liouvilleTransform_def, sub_eq_add_neg, Real.rpow_add hs_pos, Real.rpow_neg_one]
      ring
    have hsub : s ^ m * deriv z s = deriv (liouvilleTransform N z) s -
        m / s * liouvilleTransform N z s := by
      have : m * s ^ (m - 1) * z s = m / s * liouvilleTransform N z s := by
        rw [mul_assoc, hr1]; ring
      linarith
    calc
      deriv z s = s ^ (-m) * (s ^ m * deriv z s) := by
        rw [← mul_assoc, ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = s ^ (-m) * (deriv (liouvilleTransform N z) s - m / s * liouvilleTransform N z s) := by
        rw [hsub]
  have h_abs_z : |z s| ≤ 2 * √M_E * s ^ (-m) := by
    rw [hz_s, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right hψs_le (Real.rpow_nonneg hs_pos.le _)
  have h_abs_dz : |deriv z s| ≤ (m + 1) * (2 * √M_E) * s ^ (-m) := by
    rw [hdz_s, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
    have hms_le : m / s ≤ m := div_le_self hm_pos.le hs_ge1
    have htri : |deriv ψ s - m / s * ψ s| ≤ (m + 1) * (2 * √M_E) := by
      calc
        |deriv ψ s - m / s * ψ s| ≤ |deriv ψ s| + |m / s * ψ s| := abs_sub _ _
        _ = |deriv ψ s| + m / s * |ψ s| := by
            rw [abs_mul, abs_of_pos (div_pos hm_pos hs_pos)]
        _ ≤ 2 * √M_E + m * (2 * √M_E) :=
            add_le_add hdψs_le (mul_le_mul hms_le hψs_le (abs_nonneg _) hm_pos.le)
        _ = (m + 1) * (2 * √M_E) := by ring
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg hs_pos.le _)
  dsimp [z, C_out, m] at h_abs_z h_abs_dz ⊢
  linarith

/-! ### 4. Global Supercritical Envelope and Uniform Weighted `L²` Integral Bound -/

/-- Global supercritical envelope estimate: `|z_A(s)| ≤ C min(A, s^(-α))` for all `A > 0` and
`s > 0`, with `C > 0` depending only on `(N, p)`. -/
theorem superShootSol_envelope_bound {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    ∃ C > 0, ∀ A > 0, ∀ s > 0,
      |superShootSol N p A s| ≤ C * min A (s ^ (-superAlpha p)) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  obtain ⟨R₀, hR₀_pos, C_out, hCout_pos, hout⟩ := lem_outer_energy_decay hN hp
  let R₁ : ℝ := max 1 R₀
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C_in, hCin_pos, hin⟩ := lem_exchange_core_bound hN hp hR₁_pos
  let C : ℝ := max 1 (max C_in C_out)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun A hA s hs ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ hC_pos.le]
  refine le_min ?_ ?_
  · calc
      |superShootSol N p A s| ≤ 1 * A := by
        rw [one_mul]; exact abs_superShootSol_le hN hp1 hA s
      _ ≤ C * A := mul_le_mul_of_nonneg_right (le_max_left _ _) hA.le
  · rcases le_or_gt s R₁ with hs_le | hs_gt
    · have hc := hin A hA s ⟨hs, hs_le⟩
      have hz_le : s ^ superAlpha p * |superShootSol N p A s| ≤ C_in := by
        have hnn : 0 ≤ s ^ superAlpha p * (s * |deriv (superShootSol N p A) s|) := by positivity
        linarith
      have hCin_le : C_in ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc
        |superShootSol N p A s|
          = (s ^ superAlpha p * |superShootSol N p A s|) * s ^ (-superAlpha p) := by
            rw [mul_comm, ← mul_assoc, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ C_in * s ^ (-superAlpha p) :=
            mul_le_mul_of_nonneg_right hz_le (Real.rpow_nonneg hs.le _)
        _ ≤ C * s ^ (-superAlpha p) :=
            mul_le_mul_of_nonneg_right hCin_le (Real.rpow_nonneg hs.le _)
    · have hs_ge1 : 1 ≤ s := (le_max_left _ _).trans hs_gt.le
      have hs_geR₀ : R₀ ≤ s := (le_max_right _ _).trans hs_gt.le
      have ho := hout A hA s hs_geR₀
      have hz_le : |superShootSol N p A s| ≤ C_out * s ^ (-liouvilleM N) := by
        linarith [abs_nonneg (deriv (superShootSol N p A) s)]
      have hexp_le : -liouvilleM N ≤ -superAlpha p := by
        have hlt := superAlpha_lt_critAlpha hN hp
        rw [critAlpha_def] at hlt
        rw [liouvilleM_def]
        linarith
      have hrpow_le : s ^ (-liouvilleM N) ≤ s ^ (-superAlpha p) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_le
      have hCout_le : C_out ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc
        |superShootSol N p A s| ≤ C_out * s ^ (-liouvilleM N) := hz_le
        _ ≤ C_out * s ^ (-superAlpha p) := mul_le_mul_of_nonneg_left hrpow_le hCout_pos.le
        _ ≤ C * s ^ (-superAlpha p) :=
            mul_le_mul_of_nonneg_right hCout_le (Real.rpow_nonneg hs.le _)

/-- Uniform weighted `L²` integral bound: there exists `C > 0` depending only on `(N, p)` such
that `∫₀^S z_A(s)² s^(N - 1) ds ≤ C S^(N - 2α)` for all `A > 0` and `S > 0`. -/
theorem superShootSol_weighted_integral_bound {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N < p) :
    ∃ C > 0, ∀ A > 0, ∀ S > 0,
      ∫ s in (0 : ℝ)..S, (superShootSol N p A s) ^ 2 * s ^ (N - 1) ≤
        C * S ^ ((N : ℝ) - 2 * superAlpha p) := by
  have hp1 : 1 < p := (one_lt_sobolevCritPower hN).trans hp
  obtain ⟨C₀, hC₀_pos, henv⟩ := superShootSol_envelope_bound hN hp
  let q : ℝ := (N : ℝ) - 1 - 2 * superAlpha p
  have hq_pos : 0 < q := by
    have hlt := superAlpha_lt_critAlpha hN hp
    rw [critAlpha_def] at hlt
    dsimp [q]
    linarith
  have hq1_pos : 0 < q + 1 := by linarith
  have hq1_eq : q + 1 = (N : ℝ) - 2 * superAlpha p := by dsimp [q]; ring
  let C : ℝ := C₀ ^ 2 / ((N : ℝ) - 2 * superAlpha p)
  have hC_pos : 0 < C := by dsimp [C]; rw [← hq1_eq]; positivity
  refine ⟨C, hC_pos, fun A hA S hS ↦ ?_⟩
  have hf_int : IntervalIntegrable
      (fun s ↦ (superShootSol N p A s) ^ 2 * s ^ (N - 1)) volume 0 S :=
    (((contDiff_two_superShootSol hN hp1 A).continuous.pow 2).mul
      (continuous_pow (N - 1))).intervalIntegrable 0 S
  have hg_int : IntervalIntegrable (fun s : ℝ ↦ C₀ ^ 2 * s ^ q) volume 0 S :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q)).const_mul (C₀ ^ 2)
  have hmono : ∫ s in (0 : ℝ)..S, (superShootSol N p A s) ^ 2 * s ^ (N - 1) ≤
      ∫ s in (0 : ℝ)..S, C₀ ^ 2 * s ^ q := by
    rw [intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_of_le hS.le]
    refine setIntegral_mono_on hf_int.1 hg_int.1
      measurableSet_Ioc fun s hs ↦ ?_
    have he := (henv A hA s hs.1).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_pos.le)
    have hsq : (superShootSol N p A s) ^ 2 ≤ (C₀ * s ^ (-superAlpha p)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) he 2
    have hrpow_eq : (C₀ * s ^ (-superAlpha p)) ^ 2 * s ^ (N - 1) = C₀ ^ 2 * s ^ q := by
      rw [mul_pow, ← Real.rpow_natCast (s ^ (-superAlpha p)) 2, ← Real.rpow_mul hs.1.le,
        mul_assoc, ← Real.rpow_natCast s (N - 1), ← Real.rpow_add hs.1,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      congr 2
      dsimp [q]
      ring
    rw [← hrpow_eq]
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hs.1.le _)
  have hg_eval : (∫ s in (0 : ℝ)..S, C₀ ^ 2 * s ^ q) = C * S ^ ((N : ℝ) - 2 * superAlpha p) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < q)),
      Real.zero_rpow hq1_pos.ne', sub_zero, hq1_eq]
    dsimp [C]
    ring
  exact hmono.trans_eq hg_eval

end Papers.arxiv_2610_04935

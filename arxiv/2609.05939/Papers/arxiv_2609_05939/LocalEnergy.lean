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

public import Papers.arxiv_2609_05939.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Basic.Real.Basic

/-!
# Local Cellwise Discrete Energy Identity (`arXiv:2609.05939`)

This module formalizes the second-order Taylor remainder representation of the potential `W` and
Lemma 3.5 (`main.tex:1080-1190`)
from Barthwal and Ghorai, *"A structure-preserving implicit-explicit method for a hyperbolic
approximation of fourth-order PDEs"* (`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.contDiff_W_of_contDiff_pressure`,
  `Papers.arxiv_2609_05939.exists_potential_taylor_point`,
  `Papers.arxiv_2609_05939.exists_potential_taylor_uMid`: smoothness transfer and Lagrange
  mean-value Taylor points `u^{n+1/2}_j ∈ ⟦u^n_j, u^{n+1}_j⟧` for `W`.
* `Papers.arxiv_2609_05939.localRemainder`,
  `Papers.arxiv_2609_05939.localRemainder_def`: cellwise remainder $R_{\mathbf{j}}^{n+1}$.
* `Papers.arxiv_2609_05939.local_energy_id`: Lemma 3.5 (`main.tex:1080-1190`).

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Lemma 3.5, Eq. (3.24) (`main.tex:1080-1190`): `localRemainder`, `local_energy_id`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Potential Taylor Remainder and Local Energy Identity -/

section LocalEnergyIdentity

private lemma deriv_potential_eq (P : ModelParams) : deriv P.W = P.pressure := funext P.deriv_W

private lemma differentiable_potential (P : ModelParams) : Differentiable ℝ P.W :=
  fun u ↦ (P.W_deriv u).differentiableAt

/-- Smoothness transfer from `P.pressure` to `P.W` via `W' = pressure`. -/
theorem contDiff_W_of_contDiff_pressure (P : ModelParams) {n : ℕ∞}
    (hp : ContDiff ℝ n P.pressure) : ContDiff ℝ ((n : ℕ∞ω) + 1) P.W := by
  refine contDiff_succ_iff_deriv.mpr ⟨differentiable_potential P, ?_, ?_⟩
  · intro hn; exact absurd hn WithTop.coe_ne_top
  · rwa [deriv_potential_eq P]

/-- Second-order Taylor remainder formula for `P.W` on `Set.uIcc a b`. -/
theorem exists_potential_taylor_point (P : ModelParams) (hW : ContDiff ℝ 2 P.W) (a b : ℝ) :
    ∃ c ∈ Set.uIcc a b,
      P.W b - P.W a = P.pressure a * (b - a) + (b - a) ^ 2 / 2 * deriv P.pressure c := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · have hW' : ContDiffOn ℝ ((1 + 1 : ℕ)) P.W (Set.uIcc a b) := hW.contDiffOn
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := P.W) (x := b) (x₀ := a) (n := 1) hab hW'
    refine ⟨c, Set.Ioo_subset_Icc_self hc_mem, ?_⟩
    have hpoly : taylorWithinEval P.W 1 (Set.uIcc a b) a b = P.W a + P.pressure a * (b - a) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one, iteratedDerivWithin_one, smul_eq_mul]
      rw [(P.W_deriv a).hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hab a Set.left_mem_uIcc)]
      ring
    have hiter2 : iteratedDeriv 2 P.W c = deriv P.pressure c := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_potential_eq P]
    rw [hpoly, hiter2] at hc_eq
    have hfact : ((Nat.factorial (1 + 1)) : ℝ) = 2 := by norm_num
    rw [hfact] at hc_eq; linarith

/-- Simultaneous choice of Taylor intermediate states `uMid j ∈ ⟦u^n_j, u^{n+1}_j⟧`. -/
theorem exists_potential_taylor_uMid {d N : ℕ} (P : ModelParams) (hW : ContDiff ℝ 2 P.W)
    (Un Unext : GridState d N) :
    ∃ uMid : (Fin d → ZMod N) → ℝ,
      (∀ j : Fin d → ZMod N, uMid j ∈ Set.uIcc (Un.u j) (Unext.u j)) ∧
      (∀ j : Fin d → ZMod N, P.W (Unext.u j) - P.W (Un.u j) =
        P.pressure (Un.u j) * (Unext.u j - Un.u j) +
          (Unext.u j - Un.u j) ^ 2 / 2 * deriv P.pressure (uMid j)) := by
  choose uMid hm heq using
    fun j : Fin d → ZMod N ↦ exists_potential_taylor_point P hW (Un.u j) (Unext.u j)
  exact ⟨uMid, hm, heq⟩

/-- Cellwise remainder term $R_{\mathbf{j}}^{n+1}$. -/
noncomputable def localRemainder {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) (uMid : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) : ℝ :=
  (Unext.u j - Un.u j) ^ 2 / (2 * S.dt) * deriv P.pressure (uMid j) +
    S.eps * (Unext.ψ j - Ustar.ψ j) ^ 2 / (2 * S.dt) -
    S.eps * (Ustar.ψ j - Un.ψ j) ^ 2 / (2 * S.dt) +
    S.eps * ‖Unext.q j - Ustar.q j‖ ^ 2 / (2 * S.dt) -
    S.eps * ‖Ustar.q j - Un.q j‖ ^ 2 / (2 * S.dt) +
    S.eps * (Unext.w j - Ustar.w j) ^ 2 / (2 * S.dt) -
    S.eps * (Ustar.w j - Un.w j) ^ 2 / (2 * S.dt) +
    S.gamma * ‖Unext.p j - Ustar.p j‖ ^ 2 / (2 * S.dt) +
    S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j * P.pressure (Ustar.u j) +
    S.eps * S.r2 * laplacian S.dx Ustar.ψ j * Ustar.ψ j +
    S.gamma * S.r3 * ⟪vecLaplacian S.dx Ustar.p j, Ustar.p j⟫ +
    S.r * ⟪vecLaplacian S.dx Ustar.q j, Ustar.q j⟫ +
    S.s * laplacian S.dx Ustar.w j * Ustar.w j

/-- Explicit defining formula for `localRemainder`. -/
theorem localRemainder_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) (uMid : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) :
    localRemainder P S Un Ustar Unext uMid j =
      (Unext.u j - Un.u j) ^ 2 / (2 * S.dt) * deriv P.pressure (uMid j) +
        S.eps * (Unext.ψ j - Ustar.ψ j) ^ 2 / (2 * S.dt) -
        S.eps * (Ustar.ψ j - Un.ψ j) ^ 2 / (2 * S.dt) +
        S.eps * ‖Unext.q j - Ustar.q j‖ ^ 2 / (2 * S.dt) -
        S.eps * ‖Ustar.q j - Un.q j‖ ^ 2 / (2 * S.dt) +
        S.eps * (Unext.w j - Ustar.w j) ^ 2 / (2 * S.dt) -
        S.eps * (Ustar.w j - Un.w j) ^ 2 / (2 * S.dt) +
        S.gamma * ‖Unext.p j - Ustar.p j‖ ^ 2 / (2 * S.dt) +
        S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j * P.pressure (Ustar.u j) +
        S.eps * S.r2 * laplacian S.dx Ustar.ψ j * Ustar.ψ j +
        S.gamma * S.r3 * ⟪vecLaplacian S.dx Ustar.p j, Ustar.p j⟫ +
        S.r * ⟪vecLaplacian S.dx Ustar.q j, Ustar.q j⟫ +
        S.s * laplacian S.dx Ustar.w j * Ustar.w j := by rfl

private lemma real_sq_diff_fst (a b : ℝ) : (a ^ 2 - b ^ 2) / 2 = (a - b) * b + (a - b) ^ 2 / 2 := by
  ring

private lemma real_sq_diff_snd (a b : ℝ) : (a ^ 2 - b ^ 2) / 2 = (a - b) * a - (a - b) ^ 2 / 2 := by
  ring

private lemma norm_sq_diff_fst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : (‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 = ⟪a - b, b⟫ + ‖a - b‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real a b; rw [inner_sub_left, real_inner_self_eq_norm_sq]; linarith

private lemma norm_sq_diff_snd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : (‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 = ⟪a - b, a⟫ - ‖a - b‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real a b
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm a b]; linarith

private lemma scaled_sq_diff_split (eps dt a b c : ℝ) :
    ((eps * a ^ 2) / 2 - (eps * c ^ 2) / 2) / dt =
      (eps * ((a - b) / dt) + eps * ((b - c) / dt)) * b +
        eps * (a - b) ^ 2 / (2 * dt) - eps * (b - c) ^ 2 / (2 * dt) := by
  rw [show ((eps * a ^ 2) / 2 - (eps * c ^ 2) / 2) / dt =
      (eps * ((a ^ 2 - b ^ 2) / 2 + (b ^ 2 - c ^ 2) / 2)) / dt by ring,
    real_sq_diff_fst, real_sq_diff_snd]; ring

/-- Local cellwise discrete energy identity. -/
theorem local_energy_id {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) (uMid : (Fin d → ZMod N) → ℝ)
    (hstep : ImexStep P S Un Ustar Unext) (j : Fin d → ZMod N)
    (htaylor : P.W (Unext.u j) - P.W (Un.u j) =
      P.pressure (Un.u j) * (Unext.u j - Un.u j) +
        (Unext.u j - Un.u j) ^ 2 / 2 * deriv P.pressure (uMid j)) :
    (localEnergy P S Unext j - localEnergy P S Un j) / S.dt +
      divBwd S.dx Ustar.q j * (P.pressure (Un.u j) + Ustar.ψ j) +
      ⟪gradFwd S.dx (fun k ↦ P.pressure (Un.u k) + Ustar.ψ k) j, Ustar.q j⟫ -
      S.gamma * divBwd S.dx Ustar.p j * Ustar.w j -
      S.gamma * ⟪gradFwd S.dx Ustar.w j, Ustar.p j⟫ =
      -‖Ustar.q j‖ ^ 2 / P.M (Un.u j) + localRemainder P S Un Ustar Unext uMid j := by
  have heps : S.eps ≠ 0 := S.eps_pos.ne'
  have hu_eq : ∀ k : Fin d → ZMod N, Ustar.u k = Un.u k := hstep.predictor.u_eq
  have hp_eq : Ustar.p j = Un.p j := hstep.predictor.p_eq_vec j
  have hgrad_eq : gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j =
      gradFwd S.dx (fun k ↦ P.pressure (Un.u k) + Ustar.ψ k) j := by
    congr 1; ext k; rw [hu_eq k]
  have hE_u : (P.W (Unext.u j) - P.W (Un.u j)) / S.dt =
      -divBwd S.dx Ustar.q j * P.pressure (Un.u j) +
        S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j * P.pressure (Ustar.u j) +
        (Unext.u j - Un.u j) ^ 2 / (2 * S.dt) * deriv P.pressure (uMid j) := by
    have hcorr_u : (Unext.u j - Un.u j) / S.dt =
        -divBwd S.dx Ustar.q j + S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j := by
      have h1 := hstep.corrector.h_eq j; rw [hu_eq j] at h1; linarith
    rw [htaylor, show (P.pressure (Un.u j) * (Unext.u j - Un.u j) +
        (Unext.u j - Un.u j) ^ 2 / 2 * deriv P.pressure (uMid j)) / S.dt =
      (Unext.u j - Un.u j) / S.dt * P.pressure (Un.u j) +
        (Unext.u j - Un.u j) ^ 2 / (2 * S.dt) * deriv P.pressure (uMid j) by ring,
      hcorr_u, ← hu_eq j]; ring
  have hE_ψ : ((S.eps * Unext.ψ j ^ 2) / 2 - (S.eps * Un.ψ j ^ 2) / 2) / S.dt =
      -divBwd S.dx Ustar.q j * Ustar.ψ j + S.eps * S.r2 * laplacian S.dx Ustar.ψ j * Ustar.ψ j -
        Ustar.w j * Ustar.ψ j + S.eps * (Unext.ψ j - Ustar.ψ j) ^ 2 / (2 * S.dt) -
        S.eps * (Ustar.ψ j - Un.ψ j) ^ 2 / (2 * S.dt) := by
    have hpred : S.eps * ((Ustar.ψ j - Un.ψ j) / S.dt) =
        -(Ustar.w j + (1 - S.eps) * divBwd S.dx Ustar.q j) := by
      rw [hstep.predictor.ψ_eq j]; field_simp [heps]
    have hcorr : S.eps * ((Unext.ψ j - Ustar.ψ j) / S.dt) =
        -S.eps * divBwd S.dx Ustar.q j + S.eps * S.r2 * laplacian S.dx Ustar.ψ j := by
      have h1 := hstep.corrector.ψ_eq j
      rw [show (Unext.ψ j - Ustar.ψ j) / S.dt =
        -divBwd S.dx Ustar.q j + S.r2 * laplacian S.dx Ustar.ψ j by linarith]; ring
    rw [scaled_sq_diff_split S.eps S.dt (Unext.ψ j) (Ustar.ψ j) (Un.ψ j), hcorr, hpred]; ring
  have hE_q : ((S.eps * ‖Unext.q j‖ ^ 2) / 2 - (S.eps * ‖Un.q j‖ ^ 2) / 2) / S.dt =
      -⟪gradFwd S.dx (fun k ↦ P.pressure (Un.u k) + Ustar.ψ k) j, Ustar.q j⟫ +
        S.r * ⟪vecLaplacian S.dx Ustar.q j, Ustar.q j⟫ - ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) +
        S.eps * ‖Unext.q j - Ustar.q j‖ ^ 2 / (2 * S.dt) -
        S.eps * ‖Ustar.q j - Un.q j‖ ^ 2 / (2 * S.dt) := by
    have hsum_q : (S.eps / S.dt) • (Unext.q j - Ustar.q j) +
          (S.eps / S.dt) • (Ustar.q j - Un.q j) =
        -gradFwd S.dx (fun k ↦ P.pressure (Un.u k) + Ustar.ψ k) j +
          S.r • vecLaplacian S.dx Ustar.q j - (1 / P.M (Un.u j)) • Ustar.q j := by
      have hcq := eq_neg_of_add_eq_zero_left (hstep.corrector.q_eq j)
      have hmul : ∀ v : EuclideanSpace ℝ (Fin d), (S.eps / S.dt) • v = S.eps • ((1 / S.dt) • v) :=
        fun v ↦ by rw [smul_smul]; congr 1; ring
      rw [hmul, hmul, hstep.predictor.q_eq j, hcq, smul_neg, smul_smul,
        show S.eps * -(1 / S.eps) = -1 by field_simp [heps], neg_one_smul, hgrad_eq]; module
    have hsplit : ((S.eps * ‖Unext.q j‖ ^ 2) / 2 - (S.eps * ‖Un.q j‖ ^ 2) / 2) / S.dt =
        ⟪(S.eps / S.dt) • (Unext.q j - Ustar.q j) + (S.eps / S.dt) • (Ustar.q j - Un.q j),
          Ustar.q j⟫ + S.eps * ‖Unext.q j - Ustar.q j‖ ^ 2 / (2 * S.dt) -
          S.eps * ‖Ustar.q j - Un.q j‖ ^ 2 / (2 * S.dt) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
        show ((S.eps * ‖Unext.q j‖ ^ 2) / 2 - (S.eps * ‖Un.q j‖ ^ 2) / 2) / S.dt =
          (S.eps * ((‖Unext.q j‖ ^ 2 - ‖Ustar.q j‖ ^ 2) / 2 +
            (‖Ustar.q j‖ ^ 2 - ‖Un.q j‖ ^ 2) / 2)) / S.dt by ring,
        norm_sq_diff_fst, norm_sq_diff_snd]; ring
    rw [hsplit, hsum_q, inner_sub_left, inner_add_left, inner_neg_left, inner_smul_left,
      inner_smul_left, conj_trivial, conj_trivial, real_inner_self_eq_norm_sq]; ring
  have hE_w : ((S.eps * Unext.w j ^ 2) / 2 - (S.eps * Un.w j ^ 2) / 2) / S.dt =
      S.gamma * divBwd S.dx Ustar.p j * Ustar.w j + S.s * laplacian S.dx Ustar.w j * Ustar.w j +
        Ustar.ψ j * Ustar.w j + S.eps * (Unext.w j - Ustar.w j) ^ 2 / (2 * S.dt) -
        S.eps * (Ustar.w j - Un.w j) ^ 2 / (2 * S.dt) := by
    have hpred : S.eps * ((Ustar.w j - Un.w j) / S.dt) =
        Ustar.ψ j + S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
          S.s * laplacian S.dx Ustar.w j := by rw [hstep.predictor.w_eq j]; field_simp [heps]
    have hcorr : S.eps * ((Unext.w j - Ustar.w j) / S.dt) =
        S.eps * S.gamma * divBwd S.dx Ustar.p j := by
      have h1 := hstep.corrector.w_eq j
      rw [show (Unext.w j - Ustar.w j) / S.dt = S.gamma * divBwd S.dx Ustar.p j by linarith]; ring
    rw [scaled_sq_diff_split S.eps S.dt (Unext.w j) (Ustar.w j) (Un.w j), hcorr, hpred]; ring
  have hE_p : ((S.gamma * ‖Unext.p j‖ ^ 2) / 2 - (S.gamma * ‖Un.p j‖ ^ 2) / 2) / S.dt =
      S.gamma * ⟪gradFwd S.dx Ustar.w j, Ustar.p j⟫ +
        S.gamma * S.r3 * ⟪vecLaplacian S.dx Ustar.p j, Ustar.p j⟫ +
        S.gamma * ‖Unext.p j - Ustar.p j‖ ^ 2 / (2 * S.dt) := by
    have hcorr := (eq_add_of_sub_eq (hstep.corrector.p_eq j)).trans (add_comm _ _)
    have hsplit : ((S.gamma * ‖Unext.p j‖ ^ 2) / 2 - (S.gamma * ‖Un.p j‖ ^ 2) / 2) / S.dt =
        S.gamma * ⟪(1 / S.dt) • (Unext.p j - Ustar.p j), Ustar.p j⟫ +
          S.gamma * ‖Unext.p j - Ustar.p j‖ ^ 2 / (2 * S.dt) := by
      rw [← hp_eq, inner_smul_left, conj_trivial,
        show ((S.gamma * ‖Unext.p j‖ ^ 2) / 2 - (S.gamma * ‖Ustar.p j‖ ^ 2) / 2) / S.dt =
          (S.gamma * ((‖Unext.p j‖ ^ 2 - ‖Ustar.p j‖ ^ 2) / 2)) / S.dt by ring,
        norm_sq_diff_fst]; ring
    rw [hsplit, hcorr, inner_add_left, inner_smul_left, conj_trivial]; ring
  rw [show (localEnergy P S Unext j - localEnergy P S Un j) / S.dt =
      (P.W (Unext.u j) - P.W (Un.u j)) / S.dt +
        ((S.eps * Unext.ψ j ^ 2) / 2 - (S.eps * Un.ψ j ^ 2) / 2) / S.dt +
        ((S.eps * ‖Unext.q j‖ ^ 2) / 2 - (S.eps * ‖Un.q j‖ ^ 2) / 2) / S.dt +
        ((S.eps * Unext.w j ^ 2) / 2 - (S.eps * Un.w j ^ 2) / 2) / S.dt +
        ((S.gamma * ‖Unext.p j‖ ^ 2) / 2 - (S.gamma * ‖Un.p j‖ ^ 2) / 2) / S.dt by
      simp only [localEnergy_def, ← hstep.gamma_eq]; ring,
    hE_u, hE_ψ, hE_q, hE_w, hE_p, localRemainder_def]; ring

end LocalEnergyIdentity

end Papers.arxiv_2609_05939

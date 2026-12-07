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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_05939.LocalEnergy

import Mathlib.Basic.Real.Basic

/-!
# Global Discrete Energy Stability (`arXiv:2609.05939`)

This module formalizes the five remainder blocks (Eq. (3.38)–(3.42), `main.tex:1228-1266`), their
non-positivity under the CFL bounds, and Theorem 3.4 (`main.tex:1052-1078`) under
`RepairedCflCondition` (all `d ≥ 1`) as well as the verbatim
1D special case under `CflCondition` from Barthwal and Ghorai, *"A structure-preserving
implicit-explicit method for a hyperbolic approximation of fourth-order PDEs"* (`arXiv:2609.05939`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.remainderU`, `Papers.arxiv_2609_05939.remainderPsi`,
  `Papers.arxiv_2609_05939.remainderQ`, `Papers.arxiv_2609_05939.remainderW`,
  `Papers.arxiv_2609_05939.remainderP` (with `_def` and non-positivity lemmas): the five
  weighted remainder blocks in the global discrete energy estimate.
* `Papers.arxiv_2609_05939.vecGradDissipation_eq`,
  `Papers.arxiv_2609_05939.scalarGradDissipation_eq`: equivalences between the paper's squared
  gradient dissipation terms and `theta * S.r * discreteVecGradNormSq` / `discreteGradNormSq`.
* `Papers.arxiv_2609_05939.discrete_energy_stability_repaired`,
  `Papers.arxiv_2609_05939.discrete_energy_stability_repaired_normSq`,
  `Papers.arxiv_2609_05939.discrete_energy_stability_of_contDiff`,
  `Papers.arxiv_2609_05939.discrete_energy_stability_1d`: Theorem 3.4 (`main.tex:1052-1078`).

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Theorem 3.4, Eq. (3.23) (`main.tex:1052-1078,1196-1318`): `remainderU`–`remainderP`,
    `discrete_energy_stability_repaired`, `discrete_energy_stability_1d`.

## Formalization Notes

The fifth CFL branch printed in Eq. (3.22) (`main.tex:1063`),
$4\sqrt{d\gamma}\,\Delta t/\Delta x \le 1 - \theta$, is missing a factor of $\sqrt{d}$ for
$d \ge 2$; see `Papers.arxiv_2609_05939.energy_stability_cfl_counterexample` in
`ConcreteModels.lean` and `README.md#formalization-notes`.
-/

public section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Global Discrete Energy Stability -/

section EnergyStability

/-- Scalar remainder block $R^{n+1}(u)$ (Eq. (3.38), `main.tex:1234`, weighted by $\Delta x^d$). -/
noncomputable def remainderU {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (uMid : (Fin d → ZMod N) → ℝ) : ℝ :=
  let _ := S.neZeroN
  S.dt * S.r1 ^ 2 * (S.dx ^ d * ∑ j : Fin d → ZMod N,
      laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j ^ 2 * deriv P.pressure (uMid j)) -
    S.r1 * discreteGradNormSq S.dx (fun k ↦ P.pressure (Ustar.u k)) +
    S.dt * S.eps * discreteGradNormSq S.dx (fun k ↦ P.pressure (Ustar.u k))

/-- Explicit defining formula for `remainderU`. -/
theorem remainderU_def {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (uMid : (Fin d → ZMod N) → ℝ) :
    remainderU P S Ustar uMid =
      S.dt * S.r1 ^ 2 * (S.dx ^ d * ∑ j : Fin d → ZMod N,
          laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j ^ 2 * deriv P.pressure (uMid j)) -
        S.r1 * discreteGradNormSq S.dx (fun k ↦ P.pressure (Ustar.u k)) +
        S.dt * S.eps * discreteGradNormSq S.dx (fun k ↦ P.pressure (Ustar.u k)) := by rfl

/-- Scalar remainder block $R^{n+1}(\psi)$
(Eq. (3.39), `main.tex:1241`, weighted by $\Delta x^d$). -/
noncomputable def remainderPsi {d N : ℕ} (S : SchemeParams d N) (Ustar : GridState d N) : ℝ :=
  let _ := S.neZeroN
  S.dt * S.eps * S.r2 ^ 2 * discreteNormSq S.dx (laplacian S.dx Ustar.ψ) -
    S.eps * S.r2 * discreteGradNormSq S.dx Ustar.ψ +
    S.dt * S.eps * discreteGradNormSq S.dx Ustar.ψ

/-- Explicit defining formula for `remainderPsi`. -/
theorem remainderPsi_def {d N : ℕ} [NeZero N] (S : SchemeParams d N) (Ustar : GridState d N) :
    remainderPsi S Ustar =
      S.dt * S.eps * S.r2 ^ 2 * discreteNormSq S.dx (laplacian S.dx Ustar.ψ) -
        S.eps * S.r2 * discreteGradNormSq S.dx Ustar.ψ +
        S.dt * S.eps * discreteGradNormSq S.dx Ustar.ψ := by rfl

/-- Flux remainder block $R^{n+1}(\mathbf{q})$
(Eq. (3.40), `main.tex:1248`, weighted by $\Delta x^d$). -/
noncomputable def remainderQ {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (uMid : (Fin d → ZMod N) → ℝ) : ℝ :=
  let _ := S.neZeroN
  S.dt * (S.dx ^ d * ∑ j : Fin d → ZMod N,
      divBwd S.dx Ustar.q j ^ 2 * deriv P.pressure (uMid j)) +
    S.dt * S.eps * discreteNormSq S.dx (divBwd S.dx Ustar.q) -
    S.r * discreteVecGradNormSq S.dx Ustar.q

/-- Explicit defining formula for `remainderQ`. -/
theorem remainderQ_def {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (uMid : (Fin d → ZMod N) → ℝ) :
    remainderQ P S Ustar uMid =
      S.dt * (S.dx ^ d * ∑ j : Fin d → ZMod N,
          divBwd S.dx Ustar.q j ^ 2 * deriv P.pressure (uMid j)) +
        S.dt * S.eps * discreteNormSq S.dx (divBwd S.dx Ustar.q) -
        S.r * discreteVecGradNormSq S.dx Ustar.q := by rfl

/-- Auxiliary $w$ remainder block $R^{n+1}(w)$
(Eq. (3.41), `main.tex:1254`, weighted by $\Delta x^d$). -/
noncomputable def remainderW {d N : ℕ} (S : SchemeParams d N) (Ustar : GridState d N) : ℝ :=
  let _ := S.neZeroN
  S.dt * S.gamma * discreteGradNormSq S.dx Ustar.w - S.s * discreteGradNormSq S.dx Ustar.w

/-- Explicit defining formula for `remainderW`. -/
theorem remainderW_def {d N : ℕ} [NeZero N] (S : SchemeParams d N) (Ustar : GridState d N) :
    remainderW S Ustar =
      S.dt * S.gamma * discreteGradNormSq S.dx Ustar.w -
        S.s * discreteGradNormSq S.dx Ustar.w := by rfl

/-- Auxiliary vector remainder block $R^{n+1}(\mathbf{p})$. -/
noncomputable def remainderP {d N : ℕ} (S : SchemeParams d N) (Ustar : GridState d N) : ℝ :=
  let _ := S.neZeroN
  S.dt * S.gamma * S.r3 ^ 2 * discreteVecNormSq S.dx (vecLaplacian S.dx Ustar.p) +
    S.dt * S.eps * S.gamma ^ 2 * discreteNormSq S.dx (divBwd S.dx Ustar.p) -
    S.gamma * S.r3 * discreteVecGradNormSq S.dx Ustar.p

/-- Explicit defining formula for `remainderP`. -/
theorem remainderP_def {d N : ℕ} [NeZero N] (S : SchemeParams d N) (Ustar : GridState d N) :
    remainderP S Ustar =
      S.dt * S.gamma * S.r3 ^ 2 * discreteVecNormSq S.dx (vecLaplacian S.dx Ustar.p) +
        S.dt * S.eps * S.gamma ^ 2 * discreteNormSq S.dx (divBwd S.dx Ustar.p) -
        S.gamma * S.r3 * discreteVecGradNormSq S.dx Ustar.p := by rfl

private lemma sub_sq_le_two_mul_sq_add_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

private lemma norm_add_sq_le_two_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 := norm_add_sq_real a b; have h2 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h3 := norm_sub_sq_real a b; linarith

private lemma sq_sub_div_le {dt a b d : ℝ} (hdt : 0 < dt) (hd : d = dt * (a - b)) :
    d ^ 2 / (2 * dt) ≤ dt * a ^ 2 + dt * b ^ 2 := by
  rw [hd, mul_pow, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (sub_sq_le_two_mul_sq_add_sq a b) (sq_nonneg dt)]

private lemma norm_sq_add_div_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {dt c : ℝ} (hdt : 0 < dt) (hc : 0 ≤ c) (s : ℝ) (hs : |s| = dt) {d x y : E}
    (hd : d = s • (x + y)) : c * ‖d‖ ^ 2 / (2 * dt) ≤ dt * c * ‖x‖ ^ 2 + dt * c * ‖y‖ ^ 2 := by
  rw [hd, norm_smul, Real.norm_eq_abs, hs, mul_pow, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (norm_add_sq_le_two_mul_norm_sq x y)
    (mul_nonneg hc (sq_nonneg dt))]

private lemma sum_localRemainder_le {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) (uMid : (Fin d → ZMod N) → ℝ)
    (hstep : ImexStep P S Un Ustar Unext)
    (hw'' : ∀ j : Fin d → ZMod N, 0 ≤ deriv P.pressure (uMid j)) :
    S.dx ^ d * ∑ j : Fin d → ZMod N, localRemainder P S Un Ustar Unext uMid j ≤
      remainderU P S Ustar uMid + remainderPsi S Ustar + remainderQ P S Ustar uMid +
        remainderW S Ustar + remainderP S Ustar := by
  let piStar : (Fin d → ZMod N) → ℝ := fun k ↦ P.pressure (Ustar.u k)
  have hdt := S.dt_pos; have heps := S.eps_pos.le; have hgamma := S.gamma_pos.le
  have hcell : ∀ j : Fin d → ZMod N,
      localRemainder P S Un Ustar Unext uMid j ≤
        (S.dt * S.r1 ^ 2 * (laplacian S.dx piStar j ^ 2 * deriv P.pressure (uMid j)) +
          S.dt * (divBwd S.dx Ustar.q j ^ 2 * deriv P.pressure (uMid j))) +
        (S.dt * S.eps * S.r2 ^ 2 * laplacian S.dx Ustar.ψ j ^ 2 +
          S.dt * S.eps * divBwd S.dx Ustar.q j ^ 2) +
        (S.dt * S.eps * ‖gradFwd S.dx piStar j‖ ^ 2 +
          S.dt * S.eps * ‖gradFwd S.dx Ustar.ψ j‖ ^ 2) +
        S.dt * S.eps * S.gamma ^ 2 * divBwd S.dx Ustar.p j ^ 2 +
        (S.dt * S.gamma * ‖gradFwd S.dx Ustar.w j‖ ^ 2 +
          S.dt * S.gamma * S.r3 ^ 2 * ‖vecLaplacian S.dx Ustar.p j‖ ^ 2) +
        (S.r1 * (laplacian S.dx piStar j * piStar j) +
          (S.eps * S.r2) * (laplacian S.dx Ustar.ψ j * Ustar.ψ j) +
          (S.gamma * S.r3) * ⟪vecLaplacian S.dx Ustar.p j, Ustar.p j⟫ +
          S.r * ⟪vecLaplacian S.dx Ustar.q j, Ustar.q j⟫ +
          S.s * (laplacian S.dx Ustar.w j * Ustar.w j)) := fun j ↦ by
    have hu : (Unext.u j - Un.u j) ^ 2 / (2 * S.dt) * deriv P.pressure (uMid j) ≤
        S.dt * S.r1 ^ 2 * (laplacian S.dx piStar j ^ 2 * deriv P.pressure (uMid j)) +
          S.dt * (divBwd S.dx Ustar.q j ^ 2 * deriv P.pressure (uMid j)) := by
      have hsq := sq_sub_div_le hdt (a := S.r1 * laplacian S.dx piStar j)
        (b := divBwd S.dx Ustar.q j) (d := Unext.u j - Un.u j) <| by
        have h1 := hstep.corrector.h_eq j; rw [hstep.predictor.u_eq j] at h1
        field_simp [hdt.ne'] at h1 ⊢; linarith
      exact (mul_le_mul_of_nonneg_right hsq (hw'' j)).trans_eq (by ring)
    have hψ : S.eps * (Unext.ψ j - Ustar.ψ j) ^ 2 / (2 * S.dt) ≤
        S.dt * S.eps * S.r2 ^ 2 * laplacian S.dx Ustar.ψ j ^ 2 +
          S.dt * S.eps * divBwd S.dx Ustar.q j ^ 2 := by
      have hsq := sq_sub_div_le hdt (a := S.r2 * laplacian S.dx Ustar.ψ j)
        (b := divBwd S.dx Ustar.q j) (d := Unext.ψ j - Ustar.ψ j) <| by
        have h1 := hstep.corrector.ψ_eq j; field_simp [hdt.ne'] at h1 ⊢; linarith
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hsq heps).trans_eq (by ring)
    have hq := norm_sq_add_div_le hdt heps (-S.dt) (by rw [abs_neg, abs_of_pos hdt])
      (d := Unext.q j - Ustar.q j) (x := gradFwd S.dx piStar j) (y := gradFwd S.dx Ustar.ψ j) <| by
        have h2 : (1 / S.dt) • (Unext.q j - Ustar.q j) =
            -(gradFwd S.dx piStar j + gradFwd S.dx Ustar.ψ j) := by
          rw [← gradFwd_add S.dx piStar Ustar.ψ j]
          exact eq_neg_of_add_eq_zero_left (hstep.corrector.q_eq j)
        rw [← one_smul ℝ (Unext.q j - Ustar.q j), ← mul_one_div_cancel hdt.ne', mul_smul, h2]
        module
    have hw : S.eps * (Unext.w j - Ustar.w j) ^ 2 / (2 * S.dt) ≤
        S.dt * S.eps * S.gamma ^ 2 * divBwd S.dx Ustar.p j ^ 2 := by
      have h1 := hstep.corrector.w_eq j
      have hdiff : Unext.w j - Ustar.w j = S.dt * (S.gamma * divBwd S.dx Ustar.p j) := by
        field_simp [hdt.ne'] at h1 ⊢; linarith
      rw [hdiff, div_le_iff₀ (by linarith)]
      nlinarith [show 0 ≤ S.dt * S.eps * S.gamma ^ 2 * divBwd S.dx Ustar.p j ^ 2 by positivity]
    have hp := norm_sq_add_div_le hdt hgamma S.dt (abs_of_pos hdt)
      (d := Unext.p j - Ustar.p j) (x := gradFwd S.dx Ustar.w j)
      (y := S.r3 • vecLaplacian S.dx Ustar.p j) <| by
        have h1 := (eq_add_of_sub_eq (hstep.corrector.p_eq j)).trans (add_comm _ _)
        rw [← h1, smul_smul, mul_one_div_cancel hdt.ne', one_smul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos S.r3_pos, mul_pow] at hp
    rw [localRemainder_def]
    linarith [show 0 ≤ S.eps * (Ustar.ψ j - Un.ψ j) ^ 2 / (2 * S.dt) by positivity,
      show 0 ≤ S.eps * ‖Ustar.q j - Un.q j‖ ^ 2 / (2 * S.dt) by positivity,
      show 0 ≤ S.eps * (Ustar.w j - Un.w j) ^ 2 / (2 * S.dt) by positivity]
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → ZMod N))) fun j _ ↦ hcell j)
    (pow_nonneg S.dx_pos.le d)
  refine hsum.trans_eq ?_
  have hsbp_s (f : (Fin d → ZMod N) → ℝ) :
      S.dx ^ d * ∑ j : Fin d → ZMod N, laplacian S.dx f j * f j =
        -(S.dx ^ d * ∑ j : Fin d → ZMod N, ‖gradFwd S.dx f j‖ ^ 2) := by
    rw [← discreteInner_def, discreteInner_laplacian_self,
      discreteGradNormSq_def, discreteVecNormSq_def]
  have hsbp_v (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
      S.dx ^ d * ∑ j : Fin d → ZMod N, ⟪vecLaplacian S.dx v j, v j⟫ =
        -discreteVecGradNormSq S.dx v := by
    rw [← discreteVecInner_def, discreteVecInner_laplacian_self]
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  simp_rw [mul_left_comm (S.dx ^ d)]
  rw [hsbp_s piStar, hsbp_s Ustar.ψ, hsbp_v Ustar.p, hsbp_v Ustar.q, hsbp_s Ustar.w,
    remainderU_def, remainderPsi_def, remainderQ_def, remainderW_def, remainderP_def]
  simp only [discreteNormSq_def, discreteGradNormSq_def, discreteVecNormSq_def]
  dsimp only [piStar]; ring

private lemma exists_max_uMid_deriv {d N : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℝ) :
    ∃ k₀ : Fin d → ZMod N, ∀ j : Fin d → ZMod N, f j ≤ f k₀ := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.univ.exists_max_image f ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  exact ⟨k₀, fun j ↦ hk₀ j (Finset.mem_univ j)⟩

private lemma discrete_sq_mul_le_max {d N : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 ≤ dx)
    (f g : (Fin d → ZMod N) → ℝ) (k₀ : Fin d → ZMod N) (hk₀ : ∀ j, g j ≤ g k₀) :
    dx ^ d * ∑ j : Fin d → ZMod N, f j ^ 2 * g j ≤ g k₀ * discreteNormSq dx f := by
  rw [discreteNormSq_def]
  have hpt : ∀ j, f j ^ 2 * g j ≤ g k₀ * f j ^ 2 := fun j ↦ by
    rw [mul_comm (g k₀)]; exact mul_le_mul_of_nonneg_left (hk₀ j) (sq_nonneg _)
  calc dx ^ d * ∑ j, f j ^ 2 * g j ≤ dx ^ d * ∑ j, g k₀ * f j ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (pow_nonneg hdx d)
    _ = g k₀ * (dx ^ d * ∑ j, f j ^ 2) := by rw [← Finset.mul_sum]; ring

private lemma sq_le_one_of_nonneg_le_one {a : ℝ} (ha : 0 ≤ a) (hle : a ≤ 1) : a ^ 2 ≤ 1 := by
  simpa using sq_le_sq' (by linarith) hle

/-- Non-positivity of $R^{n+1}(u)$ when $c_u = 2$ and Branch 1 of the CFL holds. -/
theorem remainderU_nonpos {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (uMid : (Fin d → ZMod N) → ℝ) {theta : ℝ}
    (hcu : S.cu = 2) (htheta0 : 0 < theta)
    (hw'' : ∀ j : Fin d → ZMod N, 0 ≤ deriv P.pressure (uMid j))
    (hbnd : ∀ j : Fin d → ZMod N,
      4 * Real.sqrt (d : ℝ) * Real.sqrt (deriv P.pressure (uMid j)) * (S.dt / S.dx) ≤
        1 - theta) :
    remainderU P S Ustar uMid ≤ 0 := by
  let _ := S.neZeroN; let piStar : (Fin d → ZMod N) → ℝ := fun k ↦ P.pressure (Ustar.u k)
  obtain ⟨k₀, hk₀⟩ := exists_max_uMid_deriv (fun j ↦ deriv P.pressure (uMid j))
  set Wmax := deriv P.pressure (uMid k₀); have hWmax_nn : 0 ≤ Wmax := hw'' k₀
  have hdt := S.dt_pos; have hdx := S.dx_pos; have heps := S.eps_pos
  have hsum_max := discrete_sq_mul_le_max hdx.le (laplacian S.dx piStar)
    (fun j ↦ deriv P.pressure (uMid j)) k₀ hk₀
  have hinv := discreteNormSq_laplacian_le (N := N) hdx piStar
  have hr1 : S.r1 = 2 * S.eps * S.dt := by rw [S.r1_def, hcu]
  have heps_cfl : 16 * (d : ℝ) * S.eps * Wmax * (S.dt / S.dx) ^ 2 ≤ 1 := by
    have h3 := sq_le_one_of_nonneg_le_one (by positivity) ((hbnd k₀).trans (by linarith))
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
      Real.sq_sqrt hWmax_nn] at h3
    linarith [mul_le_mul_of_nonneg_right S.eps_le_one
      (by positivity : 0 ≤ 16 * (d : ℝ) * Wmax * (S.dt / S.dx) ^ 2)]
  have hrem_bound : remainderU P S Ustar uMid ≤
      S.dt * S.eps * (16 * (d : ℝ) * S.eps * Wmax * (S.dt / S.dx) ^ 2 - 1) *
        discreteGradNormSq S.dx piStar := by
    rw [remainderU_def]
    have h1 := mul_le_mul_of_nonneg_left (hsum_max.trans (mul_le_mul_of_nonneg_left hinv hWmax_nn))
      (mul_nonneg hdt.le (sq_nonneg S.r1))
    have hfac : S.dt * S.r1 ^ 2 *
          (Wmax * ((4 * (d : ℝ) / S.dx ^ 2) * discreteGradNormSq S.dx piStar)) -
        S.r1 * discreteGradNormSq S.dx piStar + S.dt * S.eps * discreteGradNormSq S.dx piStar =
        S.dt * S.eps * (16 * (d : ℝ) * S.eps * Wmax * (S.dt / S.dx) ^ 2 - 1) *
          discreteGradNormSq S.dx piStar := by rw [hr1]; field_simp [hdx.ne']; ring
    dsimp only [piStar] at hfac h1; linarith
  exact hrem_bound.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdt.le heps.le) (by linarith))
    (discreteGradNormSq_nonneg hdx.le piStar))

/-- Non-positivity of $R^{n+1}(\psi)$ when $c_\psi = 2$ and Branch 2 of the CFL holds. -/
theorem remainderPsi_nonpos {d N : ℕ} (S : SchemeParams d N) (Ustar : GridState d N)
    {theta : ℝ} (hcψ : S.cψ = 2) (htheta0 : 0 < theta)
    (hbnd : 4 * (d : ℝ) * Real.sqrt (d : ℝ) * (S.dt / S.dx) ≤ 1 - theta) :
    remainderPsi S Ustar ≤ 0 := by
  let _ := S.neZeroN; have hdt := S.dt_pos; have hdx := S.dx_pos; have heps := S.eps_pos
  have hinv := discreteNormSq_laplacian_le (N := N) hdx Ustar.ψ
  have hr2 : S.r2 = 2 * S.dt := by rw [S.r2_def, hcψ]
  have hcfl_sq : 16 * (d : ℝ) * (S.dt / S.dx) ^ 2 ≤ 1 := by
    have hsqrt : 4 * Real.sqrt (d : ℝ) * (S.dt / S.dx) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast S.dim_pos)
        (by positivity : 0 ≤ 4 * Real.sqrt (d : ℝ) * (S.dt / S.dx)); linarith
    have h3 := sq_le_one_of_nonneg_le_one (by positivity) hsqrt
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at h3; linarith
  have hrem_bound : remainderPsi S Ustar ≤
      S.dt * S.eps * (16 * (d : ℝ) * (S.dt / S.dx) ^ 2 - 1) *
        discreteGradNormSq S.dx Ustar.ψ := by
    rw [remainderPsi_def]
    have h1 := mul_le_mul_of_nonneg_left hinv
      (mul_nonneg (mul_nonneg hdt.le heps.le) (sq_nonneg S.r2))
    have hfac : S.dt * S.eps * S.r2 ^ 2 *
          ((4 * (d : ℝ) / S.dx ^ 2) * discreteGradNormSq S.dx Ustar.ψ) -
        S.eps * S.r2 * discreteGradNormSq S.dx Ustar.ψ +
        S.dt * S.eps * discreteGradNormSq S.dx Ustar.ψ =
        S.dt * S.eps * (16 * (d : ℝ) * (S.dt / S.dx) ^ 2 - 1) *
          discreteGradNormSq S.dx Ustar.ψ := by rw [hr2]; field_simp [hdx.ne']; ring
    linarith
  exact hrem_bound.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdt.le heps.le) (by linarith))
    (discreteGradNormSq_nonneg hdx.le Ustar.ψ))

/-- Non-positivity of $R^{n+1}(\mathbf{q}) + \theta r \|\nabla_h^+ \mathbf{q}^*\|_{2,\Delta}^2$
when $c_{\mathbf{q}} = 1$ and Branch 3 of the CFL holds. -/
theorem remainderQ_add_diss_nonpos {d N : ℕ} [NeZero N] (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (uMid : (Fin d → ZMod N) → ℝ) {theta : ℝ} (hcq : S.cq = 1)
    (hw'' : ∀ j : Fin d → ZMod N, 0 ≤ deriv P.pressure (uMid j))
    (hbnd : ∀ j : Fin d → ZMod N,
      (d : ℝ) * (S.eps + deriv P.pressure (uMid j)) * (S.dt / S.dx) ≤ 1 - theta) :
    remainderQ P S Ustar uMid + theta * S.r * discreteVecGradNormSq S.dx Ustar.q ≤ 0 := by
  have hdt := S.dt_pos; have hdx := S.dx_pos; have heps := S.eps_pos
  obtain ⟨k₀, hk₀⟩ := exists_max_uMid_deriv (fun j ↦ deriv P.pressure (uMid j))
  set Wmax := deriv P.pressure (uMid k₀)
  have hsum_max := discrete_sq_mul_le_max hdx.le (divBwd S.dx Ustar.q)
    (fun j ↦ deriv P.pressure (uMid j)) k₀ hk₀
  have hdiv := discreteNormSq_divBwd_le (N := N) hdx.le Ustar.q
  have hr : S.r = S.dx := by rw [S.r_def, hcq, one_mul]
  have hgrad_nn : 0 ≤ discreteVecGradNormSq S.dx Ustar.q :=
    Finset.sum_nonneg fun β _ ↦ discreteGradNormSq_nonneg hdx.le (fun j ↦ Ustar.q j β)
  have hrem_bound : remainderQ P S Ustar uMid + theta * S.r * discreteVecGradNormSq S.dx Ustar.q ≤
      ((d : ℝ) * (S.eps + Wmax) * (S.dt / S.dx) - (1 - theta)) * S.dx *
        discreteVecGradNormSq S.dx Ustar.q := by
    rw [remainderQ_def]
    have h1 := mul_le_mul_of_nonneg_left hsum_max hdt.le
    have h3 := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hdt.le (add_nonneg heps.le (hw'' k₀)))
    have hfac : S.dt * (S.eps + Wmax) * ((d : ℝ) * discreteVecGradNormSq S.dx Ustar.q) -
          S.r * discreteVecGradNormSq S.dx Ustar.q +
          theta * S.r * discreteVecGradNormSq S.dx Ustar.q =
        ((d : ℝ) * (S.eps + Wmax) * (S.dt / S.dx) - (1 - theta)) * S.dx *
          discreteVecGradNormSq S.dx Ustar.q := by rw [hr]; field_simp [hdx.ne']; ring
    linarith
  have hcfl := hbnd k₀
  exact hrem_bound.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hdx.le) hgrad_nn)

/-- Non-positivity of $R^{n+1}(w) + \theta s \|\nabla_h^+ w^*\|_{2,\Delta}^2$ when
$c_w = 1$ and Branch 4 of the CFL holds. -/
theorem remainderW_add_diss_nonpos {d N : ℕ} [NeZero N] (S : SchemeParams d N)
    (Ustar : GridState d N) {theta : ℝ} (hcw : S.cw = 1)
    (hbnd : S.gamma * (S.dt / S.dx) ≤ 1 - theta) :
    remainderW S Ustar + theta * S.s * discreteGradNormSq S.dx Ustar.w ≤ 0 := by
  have hdx := S.dx_pos; have hs : S.s = S.dx := by rw [S.s_def, hcw, one_mul]
  rw [show remainderW S Ustar + theta * S.s * discreteGradNormSq S.dx Ustar.w =
      (S.gamma * (S.dt / S.dx) - (1 - theta)) * S.dx * discreteGradNormSq S.dx Ustar.w by
    rw [remainderW_def, hs]; field_simp [hdx.ne']; ring]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hdx.le)
    (discreteGradNormSq_nonneg hdx.le Ustar.w)

/-- Non-positivity of $R^{n+1}(\mathbf{p})$ when $c_{\mathbf{p}} = 2$ and the repaired Branch 5
(`4 d √γ Δt / Δx ≤ 1 - θ`) holds. -/
theorem remainderP_nonpos {d N : ℕ} (S : SchemeParams d N) (Ustar : GridState d N)
    {theta : ℝ} (hcp : S.cp = 2) (htheta0 : 0 < theta)
    (hbnd : 4 * (d : ℝ) * Real.sqrt S.gamma * (S.dt / S.dx) ≤ 1 - theta) :
    remainderP S Ustar ≤ 0 := by
  let _ := S.neZeroN
  have hdt := S.dt_pos; have hdx := S.dx_pos; have heps := S.eps_pos; have hgamma := S.gamma_pos
  have hinv := discreteVecNormSq_laplacian_le (N := N) hdx Ustar.p
  have hdiv := discreteNormSq_divBwd_le (N := N) hdx.le Ustar.p
  have hr3 : S.r3 = 2 * S.eps * (d : ℝ) * S.gamma * S.dt := by rw [S.r3_def, hcp]
  have heps_cfl : 16 * (d : ℝ) ^ 2 * S.eps * S.gamma * (S.dt / S.dx) ^ 2 ≤ 1 := by
    have h3 := sq_le_one_of_nonneg_le_one (by positivity) (hbnd.trans (by linarith))
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hgamma.le] at h3
    linarith [mul_le_mul_of_nonneg_right S.eps_le_one
      (by positivity : 0 ≤ 16 * (d : ℝ) ^ 2 * S.gamma * (S.dt / S.dx) ^ 2)]
  have hgrad_nn : 0 ≤ discreteVecGradNormSq S.dx Ustar.p :=
    Finset.sum_nonneg fun β _ ↦ discreteGradNormSq_nonneg hdx.le (fun j ↦ Ustar.p j β)
  have hrem_bound : remainderP S Ustar ≤
      S.eps * (d : ℝ) * S.gamma ^ 2 * S.dt *
        (16 * (d : ℝ) ^ 2 * S.eps * S.gamma * (S.dt / S.dx) ^ 2 - 1) *
        discreteVecGradNormSq S.dx Ustar.p := by
    rw [remainderP_def]
    have h1 := mul_le_mul_of_nonneg_left hinv
      (mul_nonneg (mul_nonneg hdt.le hgamma.le) (sq_nonneg S.r3))
    have h2 := mul_le_mul_of_nonneg_left hdiv
      (mul_nonneg (mul_nonneg hdt.le heps.le) (sq_nonneg S.gamma))
    have hfac : S.dt * S.gamma * S.r3 ^ 2 *
          ((4 * (d : ℝ) / S.dx ^ 2) * discreteVecGradNormSq S.dx Ustar.p) +
        S.dt * S.eps * S.gamma ^ 2 * ((d : ℝ) * discreteVecGradNormSq S.dx Ustar.p) -
        S.gamma * S.r3 * discreteVecGradNormSq S.dx Ustar.p =
        S.eps * (d : ℝ) * S.gamma ^ 2 * S.dt *
          (16 * (d : ℝ) ^ 2 * S.eps * S.gamma * (S.dt / S.dx) ^ 2 - 1) *
          discreteVecGradNormSq S.dx Ustar.p := by rw [hr3]; field_simp [hdx.ne']; ring
    linarith
  exact hrem_bound.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hgrad_nn)

/-- Equivalence between the vector-gradient dissipation term in Eq. (3.23) and
`theta * S.r * discreteVecGradNormSq S.dx v`. -/
theorem vecGradDissipation_eq {d N : ℕ} [NeZero N] (S : SchemeParams d N)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) (theta : ℝ) :
    (theta / S.r) * (S.dx ^ d * ∑ j : Fin d → ZMod N,
        ∑ β : Fin d, ‖S.r • gradFwd S.dx (fun k ↦ v k β) j‖ ^ 2) =
      theta * S.r * discreteVecGradNormSq S.dx v := by
  have hnorm : ∀ j β, ‖S.r • gradFwd S.dx (fun k ↦ v k β) j‖ ^ 2 =
      S.r ^ 2 * ‖gradFwd S.dx (fun k ↦ v k β) j‖ ^ 2 := fun j β ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos S.r_pos, mul_pow]
  simp_rw [hnorm, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [discreteVecGradNormSq_def, discreteGradNormSq_def, discreteVecNormSq_def,
    ← Finset.mul_sum]; field_simp [S.r_pos.ne']

/-- Equivalence between the scalar-gradient dissipation term in Eq. (3.23) and
`theta * S.s * discreteGradNormSq S.dx f`. -/
theorem scalarGradDissipation_eq {d N : ℕ} [NeZero N] (S : SchemeParams d N)
    (f : (Fin d → ZMod N) → ℝ) (theta : ℝ) :
    (theta / S.s) * (S.dx ^ d * ∑ j : Fin d → ZMod N, ‖S.s • gradFwd S.dx f j‖ ^ 2) =
      theta * S.s * discreteGradNormSq S.dx f := by
  have hnorm : ∀ j, ‖S.s • gradFwd S.dx f j‖ ^ 2 = S.s ^ 2 * ‖gradFwd S.dx f j‖ ^ 2 := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos S.s_pos, mul_pow]
  simp_rw [hnorm, ← Finset.mul_sum]; rw [discreteGradNormSq_def, discreteVecNormSq_def]
  field_simp [S.s_pos.ne']

/-- Discrete energy dissipation inequality
under `RepairedCflCondition` for any dimension `d ≥ 1`. -/
theorem discrete_energy_stability_repaired {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) {theta : ℝ} (uMid : (Fin d → ZMod N) → ℝ)
    (hstep : ImexStep P S Un Ustar Unext)
    (hcq : S.cq = 1) (hcw : S.cw = 1) (hcu : S.cu = 2) (hcψ : S.cψ = 2) (hcp : S.cp = 2)
    (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j))
    (hcfl : RepairedCflCondition P S Un Unext theta uMid)
    (htaylor : ∀ j : Fin d → ZMod N, P.W (Unext.u j) - P.W (Un.u j) =
      P.pressure (Un.u j) * (Unext.u j - Un.u j) +
        (Unext.u j - Un.u j) ^ 2 / 2 * deriv P.pressure (uMid j)) :
    let _ := S.neZeroN
    (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt +
      (theta / S.r) * (S.dx ^ d * ∑ j : Fin d → ZMod N,
        ∑ β : Fin d, ‖S.r • gradFwd S.dx (fun k ↦ Ustar.q k β) j‖ ^ 2) +
      (theta / S.s) * (S.dx ^ d * ∑ j : Fin d → ZMod N,
        ‖S.s • gradFwd S.dx Ustar.w j‖ ^ 2) +
      S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) ≤ 0 := by
  dsimp only; let _ := S.neZeroN
  have hsbp1 : S.dx ^ d * ∑ j : Fin d → ZMod N,
        divBwd S.dx Ustar.q j * (P.pressure (Un.u j) + Ustar.ψ j) +
      S.dx ^ d * ∑ j : Fin d → ZMod N,
        ⟪gradFwd S.dx (fun k ↦ P.pressure (Un.u k) + Ustar.ψ k) j, Ustar.q j⟫ = 0 := by
    rw [← discreteInner_def, ← discreteVecInner_def, discreteInner_gradFwd_eq_neg_divBwd]
    simp only [discreteInner_def, mul_comm]; ring
  have hsbp2 : S.dx ^ d * ∑ j : Fin d → ZMod N, S.gamma * divBwd S.dx Ustar.p j * Ustar.w j +
      S.dx ^ d * ∑ j : Fin d → ZMod N, S.gamma * ⟪gradFwd S.dx Ustar.w j, Ustar.p j⟫ = 0 := by
    have h1 : S.dx ^ d * ∑ j : Fin d → ZMod N, S.gamma * divBwd S.dx Ustar.p j * Ustar.w j =
        S.gamma * discreteInner S.dx Ustar.w (divBwd S.dx Ustar.p) := by
      simp only [discreteInner_def, mul_assoc, ← Finset.mul_sum, mul_comm (divBwd _ _ _)]; ring
    have h2 : S.dx ^ d * ∑ j : Fin d → ZMod N, S.gamma * ⟪gradFwd S.dx Ustar.w j, Ustar.p j⟫ =
        S.gamma * discreteVecInner S.dx (gradFwd S.dx Ustar.w) Ustar.p := by
      simp only [discreteVecInner_def, ← Finset.mul_sum]; ring
    rw [h1, h2, discreteInner_gradFwd_eq_neg_divBwd]; ring
  have hsum_id : (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt =
      -(S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) +
        S.dx ^ d * ∑ j : Fin d → ZMod N, localRemainder P S Un Ustar Unext uMid j := by
    have hsum := congrArg (fun x ↦ S.dx ^ d * x)
      (Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
        local_energy_id P S Un Ustar Unext uMid hstep j (htaylor j))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, mul_add, mul_sub]
      at hsum
    have hsplit : ∀ j, divBwd S.dx Ustar.q j * (P.pressure (Un.u j) + Ustar.ψ j) =
        divBwd S.dx Ustar.q j * P.pressure (Un.u j) + divBwd S.dx Ustar.q j * Ustar.ψ j :=
      fun j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, mul_add] at hsbp1
    have hE : S.dx ^ d * ((∑ j : Fin d → ZMod N, localEnergy P S Unext j -
        ∑ j : Fin d → ZMod N, localEnergy P S Un j) / S.dt) =
        (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt := by
      simp only [discreteEnergy_def]; ring
    have hneg : S.dx ^ d * ∑ j : Fin d → ZMod N, (-‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) =
        -(S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j)) := by
      simp_rw [neg_div, Finset.sum_neg_distrib]; ring
    linarith
  have hM_nn : 0 ≤ S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) :=
    mul_nonneg (pow_nonneg S.dx_pos.le d)
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hM j).le)
  rw [vecGradDissipation_eq, scalarGradDissipation_eq]
  linarith [sum_localRemainder_le P S Un Ustar Unext uMid hstep hcfl.w''_nonneg,
    remainderU_nonpos P S Ustar uMid hcu hcfl.theta_pos hcfl.w''_nonneg hcfl.bound_u,
    remainderPsi_nonpos S Ustar hcψ hcfl.theta_pos hcfl.bound_ψ,
    remainderQ_add_diss_nonpos P S Ustar uMid hcq hcfl.w''_nonneg hcfl.bound_q,
    remainderW_add_diss_nonpos S Ustar hcw (hstep.gamma_eq.symm ▸ hcfl.bound_w),
    remainderP_nonpos S Ustar hcp hcfl.theta_pos (hstep.gamma_eq.symm ▸ hcfl.bound_p_repaired)]

/-- Simplified norm-squared form of discrete energy stability under `RepairedCflCondition`. -/
theorem discrete_energy_stability_repaired_normSq {d N : ℕ} (P : ModelParams)
    (G : PeriodicDiffGrid d N) {gamma dt eps theta : ℝ}
    (hg : 0 < gamma) (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1)
    (Un Ustar Unext : GridState d N) (uMid : (Fin d → ZMod N) → ℝ)
    (hstep : ImexStep P (SchemeParams.canonical G gamma dt eps hg hdt he he1) Un Ustar Unext)
    (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j))
    (hcfl : RepairedCflCondition P (SchemeParams.canonical G gamma dt eps hg hdt he he1)
      Un Unext theta uMid)
    (htaylor : ∀ j : Fin d → ZMod N, P.W (Unext.u j) - P.W (Un.u j) =
      P.pressure (Un.u j) * (Unext.u j - Un.u j) +
        (Unext.u j - Un.u j) ^ 2 / 2 * deriv P.pressure (uMid j)) :
    let S := SchemeParams.canonical G gamma dt eps hg hdt he he1; let _ := S.neZeroN
    (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt +
      theta * S.r * discreteVecGradNormSq S.dx Ustar.q +
      theta * S.s * discreteGradNormSq S.dx Ustar.w +
      S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) ≤ 0 := by
  dsimp only; let S := SchemeParams.canonical G gamma dt eps hg hdt he he1; let _ := S.neZeroN
  have hmain := discrete_energy_stability_repaired P S Un Ustar Unext uMid hstep
    rfl rfl rfl rfl rfl hM hcfl htaylor
  dsimp only at hmain; rwa [vecGradDissipation_eq, scalarGradDissipation_eq] at hmain

/-- Discrete energy stability assuming $W \in C^2(\mathbb{R})$ and
uniform CFL bounds over $\llbracket u_{\mathbf{j}}^n, u_{\mathbf{j}}^{n+1} \rrbracket$. -/
theorem discrete_energy_stability_of_contDiff {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) {theta : ℝ}
    (hW : ContDiff ℝ 2 P.W) (hstep : ImexStep P S Un Ustar Unext)
    (hcq : S.cq = 1) (hcw : S.cw = 1) (hcu : S.cu = 2) (hcψ : S.cψ = 2) (hcp : S.cp = 2)
    (hM : ∀ j : Fin d → ZMod N, 0 < P.M (Un.u j)) (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hw'' : ∀ j : Fin d → ZMod N, ∀ x ∈ Set.uIcc (Un.u j) (Unext.u j), 0 ≤ deriv P.pressure x)
    (hbu : ∀ j : Fin d → ZMod N, ∀ x ∈ Set.uIcc (Un.u j) (Unext.u j),
      4 * Real.sqrt (d : ℝ) * Real.sqrt (deriv P.pressure x) * (S.dt / S.dx) ≤ 1 - theta)
    (hbψ : 4 * (d : ℝ) * Real.sqrt (d : ℝ) * (S.dt / S.dx) ≤ 1 - theta)
    (hbq : ∀ j : Fin d → ZMod N, ∀ x ∈ Set.uIcc (Un.u j) (Unext.u j),
      (d : ℝ) * (S.eps + deriv P.pressure x) * (S.dt / S.dx) ≤ 1 - theta)
    (hbw : P.gamma * (S.dt / S.dx) ≤ 1 - theta)
    (hbp : 4 * (d : ℝ) * Real.sqrt P.gamma * (S.dt / S.dx) ≤ 1 - theta) :
    let _ := S.neZeroN
    (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt +
      (theta / S.r) * (S.dx ^ d * ∑ j : Fin d → ZMod N,
        ∑ β : Fin d, ‖S.r • gradFwd S.dx (fun k ↦ Ustar.q k β) j‖ ^ 2) +
      (theta / S.s) * (S.dx ^ d * ∑ j : Fin d → ZMod N,
        ‖S.s • gradFwd S.dx Ustar.w j‖ ^ 2) +
      S.dx ^ d * ∑ j : Fin d → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) ≤ 0 := by
  obtain ⟨uMid, huMid_mem, htaylor⟩ := exists_potential_taylor_uMid P hW Un Unext
  exact discrete_energy_stability_repaired P S Un Ustar Unext uMid hstep hcq hcw hcu hcψ hcp hM
    { theta_pos := htheta0, theta_lt_one := htheta1, uMid_mem := huMid_mem
      w''_nonneg := fun j ↦ hw'' j (uMid j) (huMid_mem j)
      bound_u := fun j ↦ hbu j (uMid j) (huMid_mem j), bound_ψ := hbψ
      bound_q := fun j ↦ hbq j (uMid j) (huMid_mem j), bound_w := hbw, bound_p_repaired := hbp }
    htaylor

/-- In 1D (`d = 1`), `CflCondition` implies `RepairedCflCondition`, so Theorem 3.4
holds verbatim. -/
theorem discrete_energy_stability_1d {N : ℕ} (P : ModelParams) (S : SchemeParams 1 N)
    (Un Ustar Unext : GridState 1 N) {theta : ℝ} (uMid : (Fin 1 → ZMod N) → ℝ)
    (hstep : ImexStep P S Un Ustar Unext)
    (hcq : S.cq = 1) (hcw : S.cw = 1) (hcu : S.cu = 2) (hcψ : S.cψ = 2) (hcp : S.cp = 2)
    (hM : ∀ j : Fin 1 → ZMod N, 0 < P.M (Un.u j)) (hcfl : CflCondition P S Un Unext theta uMid)
    (htaylor : ∀ j : Fin 1 → ZMod N, P.W (Unext.u j) - P.W (Un.u j) =
      P.pressure (Un.u j) * (Unext.u j - Un.u j) +
        (Unext.u j - Un.u j) ^ 2 / 2 * deriv P.pressure (uMid j)) :
    let _ := S.neZeroN
    (discreteEnergy P S Unext - discreteEnergy P S Un) / S.dt +
      (theta / S.r) * (S.dx ^ 1 * ∑ j : Fin 1 → ZMod N,
        ∑ β : Fin 1, ‖S.r • gradFwd S.dx (fun k ↦ Ustar.q k β) j‖ ^ 2) +
      (theta / S.s) * (S.dx ^ 1 * ∑ j : Fin 1 → ZMod N,
        ‖S.s • gradFwd S.dx Ustar.w j‖ ^ 2) +
      S.dx ^ 1 * ∑ j : Fin 1 → ZMod N, ‖Ustar.q j‖ ^ 2 / P.M (Un.u j) ≤ 0 :=
  discrete_energy_stability_repaired P S Un Ustar Unext uMid hstep hcq hcw hcu hcψ hcp hM
    { theta_pos := hcfl.theta_pos, theta_lt_one := hcfl.theta_lt_one, uMid_mem := hcfl.uMid_mem
      w''_nonneg := hcfl.w''_nonneg, bound_u := hcfl.bound_u, bound_ψ := hcfl.bound_ψ
      bound_q := hcfl.bound_q, bound_w := hcfl.bound_w
      bound_p_repaired := by simpa using hcfl.bound_p }
    htaylor

end EnergyStability

end Papers.arxiv_2609_05939

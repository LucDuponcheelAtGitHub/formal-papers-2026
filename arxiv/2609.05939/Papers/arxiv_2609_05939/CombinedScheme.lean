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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic

/-!
# Combined IMEX Equations and Asymptotic Expansions (`arXiv:2609.05939`)

This module formalizes the combined predictor--corrector step equations,
pre-asymptotic gradient-defect propagation identity, `eps`-rescaled scheme parameters, Lipschitz
regularity bounds from `AssumptionA`, and the formal asymptotic expansion Eq. (3.12)
(`main.tex:938`) from Section 3.2 (`main.tex:931-1040`) of Barthwal and Ghorai,
*"A structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
PDEs"* (`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.CombinedImexStep`,
  `Papers.arxiv_2609_05939.ImexStep.combined_u`,
  `Papers.arxiv_2609_05939.ImexStep.combined_ψ`,
  `Papers.arxiv_2609_05939.ImexStep.combined_q`,
  `Papers.arxiv_2609_05939.ImexStep.combined_w`,
  `Papers.arxiv_2609_05939.ImexStep.combined_p`,
  `Papers.arxiv_2609_05939.ImexStep.toCombined`,
  `ImexStep.p_sub_grad_u_step`: combined one-step equations and exact gradient defect identity.
* `Papers.arxiv_2609_05939.SchemeParams.withEps`,
  `Papers.arxiv_2609_05939.AssumptionA.M_lipschitz`,
  `Papers.arxiv_2609_05939.AssumptionA.pressure_lipschitz`,
  `Papers.arxiv_2609_05939.AsymptoticExpansion`,
  `Papers.arxiv_2609_05939.AsymptoticExpansion.of_two_term`: `eps`-parameterization and
  $\mathcal{O}(\epsilon)$ expansion Eq. (3.12) (`main.tex:938`).
* Finite-difference linearity and operator-norm bounds (`gradFwd_sub`, `divBwd_sub`,
  `laplacian_sub`, `vecLaplacian_sub`, `norm_gradFwd_le`, `abs_divBwd_le`, `abs_laplacian_le`,
  `norm_vecLaplacian_le`, `vecSupNorm`, `discreteLinftyNorm_nonneg`).

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Eq. (3.12) (`main.tex:937-948`): `AsymptoticExpansion`, `AsymptoticExpansion.of_two_term`
  * Eq. (3.14a)–(3.14e) (`main.tex:952-977`): `CombinedImexStep`, `ImexStep.combined_*`,
    `ImexStep.toCombined`

## Formalization Notes

None.
-/

public section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### 1. Finite-Difference Linearity and Norm Bounds -/

section FiniteDifferenceBounds

variable {d N : ℕ}

private lemma diffBwd_sub (dx : ℝ) (α : Fin d) (f g : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) :
    diffBwd dx α (f - g) j = diffBwd dx α f j - diffBwd dx α g j := by
  simp only [diffBwd_apply, Pi.sub_apply]; ring

/-- Linearity of `gradFwd` under subtraction of scalar grid functions. -/
lemma gradFwd_sub (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    gradFwd dx (f - g) j = gradFwd dx f j - gradFwd dx g j := by
  ext α; simp only [gradFwd_apply, PiLp.sub_apply]; exact diffFwd_sub dx α f g j

/-- Linearity of `divBwd` under subtraction of vector grid functions. -/
lemma divBwd_sub (dx : ℝ) (u v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) :
    divBwd dx (u - v) j = divBwd dx u j - divBwd dx v j := by
  simp only [divBwd_apply, Pi.sub_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ diffBwd_sub dx α (fun k ↦ u k α) (fun k ↦ v k α) j

/-- Linearity of `laplacian` under subtraction of scalar grid functions. -/
lemma laplacian_sub (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    laplacian dx (f - g) j = laplacian dx f j - laplacian dx g j := by
  simp only [laplacian_def]
  rw [show gradFwd dx (f - g) = gradFwd dx f - gradFwd dx g from funext (gradFwd_sub dx f g)]
  exact divBwd_sub dx (gradFwd dx f) (gradFwd dx g) j

/-- Linearity of `vecLaplacian` under subtraction of vector grid functions. -/
lemma vecLaplacian_sub (dx : ℝ) (u v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) :
    vecLaplacian dx (u - v) j = vecLaplacian dx u j - vecLaplacian dx v j := by
  ext β; simp only [vecLaplacian_apply, PiLp.sub_apply, Pi.sub_apply]
  exact laplacian_sub dx (fun k ↦ u k β) (fun k ↦ v k β) j

private lemma abs_diffFwd_le {dx B : ℝ} (hdx : 0 < dx) {α : Fin d}
    {f : (Fin d → ZMod N) → ℝ} (hf : ∀ k, |f k| ≤ B) (j : Fin d → ZMod N) :
    |diffFwd dx α f j| ≤ (2 / dx) * B := by
  rw [diffFwd_apply, abs_div, abs_of_pos hdx]
  have hsub : |f (gridShiftIdx j α 1) - f j| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hf (gridShiftIdx j α 1), hf j])
  exact (div_le_div_of_nonneg_right hsub hdx.le).trans_eq (by ring)

/-- Pointwise Euclidean bound on `gradFwd dx f j` from a uniform `L^∞` bound `∀ k, |f k| ≤ B`. -/
lemma norm_gradFwd_le {dx B : ℝ} (hdx : 0 < dx) (hB : 0 ≤ B)
    {f : (Fin d → ZMod N) → ℝ} (hf : ∀ k, |f k| ≤ B) (j : Fin d → ZMod N) :
    ‖gradFwd dx f j‖ ≤ (2 * Real.sqrt (d : ℝ) / dx) * B := by
  have h2B : 0 ≤ (2 / dx) * B := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  calc ∑ α : Fin d, ‖gradFwd dx f j α‖ ^ 2
      ≤ ∑ _α : Fin d, ((2 / dx) * B) ^ 2 := Finset.sum_le_sum fun α _ ↦ by
        rw [gradFwd_apply, Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) h2B).mpr (abs_diffFwd_le hdx hf j)
    _ = ((2 * Real.sqrt (d : ℝ) / dx) * B) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, div_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Pointwise bound on `|divBwd dx v j|` from a uniform vector norm bound `∀ k, ‖v k‖ ≤ B`. -/
lemma abs_divBwd_le {dx B : ℝ} (hdx : 0 < dx)
    {v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)} (hv : ∀ k, ‖v k‖ ≤ B)
    (j : Fin d → ZMod N) :
    |divBwd dx v j| ≤ (2 * (d : ℝ) / dx) * B := by
  rw [divBwd_apply]
  calc |∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j|
      ≤ ∑ α : Fin d, |diffBwd dx α (fun k ↦ v k α) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : Fin d, (2 / dx) * B := Finset.sum_le_sum fun α _ ↦ by
        rw [diffBwd_eq_diffFwd_shift]
        exact abs_diffFwd_le hdx (fun k ↦ (by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) α : |v k α| ≤ ‖v k‖).trans
          (hv k)) _
    _ = (2 * (d : ℝ) / dx) * B := by simp; ring

/-- Pointwise bound on `|laplacian dx f j|` from a uniform `L^∞` bound `∀ k, |f k| ≤ B`. -/
lemma abs_laplacian_le {dx B : ℝ} (hdx : 0 < dx)
    {f : (Fin d → ZMod N) → ℝ} (hf : ∀ k, |f k| ≤ B) (j : Fin d → ZMod N) :
    |laplacian dx f j| ≤ (4 * (d : ℝ) / dx ^ 2) * B := by
  rw [laplacian_eq_stencil]
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_pos hdx
  calc |∑ α : Fin d, (f (gridShiftIdx j α 1) - 2 * f j + f (gridShiftIdx j α (-1))) / dx ^ 2|
      ≤ ∑ α : Fin d,
          |(f (gridShiftIdx j α 1) - 2 * f j + f (gridShiftIdx j α (-1))) / dx ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : Fin d, (4 / dx ^ 2) * B := Finset.sum_le_sum fun α _ ↦ by
        rw [abs_div, abs_of_pos hdx2]
        have ht1 := abs_add_le (f (gridShiftIdx j α 1) - 2 * f j) (f (gridShiftIdx j α (-1)))
        have ht2 := abs_sub (f (gridShiftIdx j α 1)) (2 * f j)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht2
        have hnum : |f (gridShiftIdx j α 1) - 2 * f j + f (gridShiftIdx j α (-1))| ≤ 4 * B := by
          linarith [hf (gridShiftIdx j α 1), hf j, hf (gridShiftIdx j α (-1))]
        exact (div_le_div_of_nonneg_right hnum hdx2.le).trans_eq (by ring)
    _ = (4 * (d : ℝ) / dx ^ 2) * B := by simp; ring

/-- Pointwise Euclidean bound on `‖vecLaplacian dx v j‖` from `∀ k, ‖v k‖ ≤ B`. -/
lemma norm_vecLaplacian_le {dx B : ℝ} (hdx : 0 < dx) (hB : 0 ≤ B)
    {v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)} (hv : ∀ k, ‖v k‖ ≤ B)
    (j : Fin d → ZMod N) :
    ‖vecLaplacian dx v j‖ ≤ (4 * (d : ℝ) * Real.sqrt (d : ℝ) / dx ^ 2) * B := by
  have hcomp_nn : 0 ≤ (4 * (d : ℝ) / dx ^ 2) * B := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  calc ∑ β : Fin d, ‖vecLaplacian dx v j β‖ ^ 2
      ≤ ∑ _β : Fin d, ((4 * (d : ℝ) / dx ^ 2) * B) ^ 2 := Finset.sum_le_sum fun β _ ↦ by
        rw [vecLaplacian_apply, Real.norm_eq_abs]
        have h1 := abs_laplacian_le hdx (f := fun k ↦ v k β) (fun k ↦ (by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) β : |v k β| ≤ ‖v k‖).trans
          (hv k)) j
        exact (sq_le_sq₀ (abs_nonneg _) hcomp_nn).mpr h1
    _ = ((4 * (d : ℝ) * Real.sqrt (d : ℝ) / dx ^ 2) * B) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, div_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Discrete `L^∞` supremum norm `sup_j ‖v j‖` for vector-valued grid functions. -/
@[expose] noncomputable def vecSupNorm [NeZero N]
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (fun j ↦ ‖v j‖)

/-- Explicit defining formula for `vecSupNorm`. -/
lemma vecSupNorm_def [NeZero N] (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    vecSupNorm v = Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (fun j ↦ ‖v j‖) := rfl

/-- Pointwise dominance `‖v j‖ ≤ vecSupNorm v`. -/
lemma norm_le_vecSupNorm [NeZero N]
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) (j : Fin d → ZMod N) :
    ‖v j‖ ≤ vecSupNorm v :=
  Finset.le_sup' (fun k ↦ ‖v k‖) (Finset.mem_univ j)

/-- Nonnegativity of `vecSupNorm v`. -/
lemma vecSupNorm_nonneg [NeZero N]
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) : 0 ≤ vecSupNorm v :=
  le_trans (norm_nonneg (v (fun _ ↦ 0))) (norm_le_vecSupNorm v (fun _ ↦ 0))

/-- Nonnegativity of `discreteLinftyNorm f`. -/
lemma discreteLinftyNorm_nonneg [NeZero N] (f : (Fin d → ZMod N) → ℝ) :
    0 ≤ discreteLinftyNorm f :=
  le_trans (abs_nonneg (f (fun _ ↦ 0))) (abs_le_discreteLinftyNorm f (fun _ ↦ 0))

end FiniteDifferenceBounds

/-! ### 2. Combined Predictor--Corrector Scheme -/

section CombinedScheme

variable {d N : ℕ}

/-- Combined one-step IMEX equations (Eq. (3.14a)–(3.14e), `main.tex:954-977`) obtained by
summing the implicit predictor (`PredictorStep`) and explicit corrector (`CorrectorStep`). -/
structure CombinedImexStep (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) : Prop where
  /-- Conservation equation: `(u^{n+1} - u^n) / Δt + ∇_h^- · q^* = r1 Δ_h Π(u^*)`. -/
  u_eq : ∀ j : Fin d → ZMod N,
    (Unext.u j - Un.u j) / S.dt + divBwd S.dx Ustar.q j =
      S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j
  /-- Combined `ψ` equation:
  `(ψ^{n+1} - ψ^n) / Δt = -(1/ε) (w^* + ∇_h^- · q^*) + r2 Δ_h ψ^*`. -/
  ψ_eq : ∀ j : Fin d → ZMod N,
    (Unext.ψ j - Un.ψ j) / S.dt =
      -(1 / S.eps) * (Ustar.w j + divBwd S.dx Ustar.q j) + S.r2 * laplacian S.dx Ustar.ψ j
  /-- Combined `q` equation:
  `(q^{n+1} - q^n) / Δt = -(1/ε) (q^*/M(u^n) + ∇_h^+(Π(u^*) + ψ^*) - r Δ_h q^*)`. -/
  q_eq : ∀ j : Fin d → ZMod N,
    (1 / S.dt) • (Unext.q j - Un.q j) =
      -(1 / S.eps) •
        ((1 / P.M (Un.u j)) • Ustar.q j +
          gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j -
          S.r • vecLaplacian S.dx Ustar.q j)
  /-- Combined `w` equation:
  `(w^{n+1} - w^n) / Δt = (1/ε) (ψ^* + γ ∇_h^- · p^* + s Δ_h w^*)`. -/
  w_eq : ∀ j : Fin d → ZMod N,
    (Unext.w j - Un.w j) / S.dt =
      (1 / S.eps) * (Ustar.ψ j + S.gamma * divBwd S.dx Ustar.p j +
        S.s * laplacian S.dx Ustar.w j)
  /-- Combined `p` equation:
  `(p^{n+1} - p^n) / Δt - ∇_h^+ w^* = r3 Δ_h p^*`. -/
  p_eq : ∀ j : Fin d → ZMod N,
    (1 / S.dt) • (Unext.p j - Un.p j) - gradFwd S.dx Ustar.w j =
      S.r3 • vecLaplacian S.dx Ustar.p j

/-- Combined `u` update equation (Eq. (3.14a), `main.tex:956`). -/
theorem ImexStep.combined_u {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) (j : Fin d → ZMod N) :
    (Unext.u j - Un.u j) / S.dt + divBwd S.dx Ustar.q j =
      S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j := by
  simpa [h.predictor.u_eq j] using h.corrector.h_eq j

/-- Combined `ψ` update equation (Eq. (3.14b), `main.tex:957-960`). -/
theorem ImexStep.combined_ψ {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) (j : Fin d → ZMod N) :
    (Unext.ψ j - Un.ψ j) / S.dt =
      -(1 / S.eps) * (Ustar.w j + divBwd S.dx Ustar.q j) + S.r2 * laplacian S.dx Ustar.ψ j := by
  have h1 := h.predictor.ψ_eq j; have h2 := h.corrector.ψ_eq j
  have h2' : (Unext.ψ j - Ustar.ψ j) / S.dt =
      S.r2 * laplacian S.dx Ustar.ψ j - divBwd S.dx Ustar.q j := by linarith
  rw [show (Unext.ψ j - Un.ψ j) / S.dt =
      (Ustar.ψ j - Un.ψ j) / S.dt + (Unext.ψ j - Ustar.ψ j) / S.dt by ring, h1, h2']
  field_simp [S.eps_pos.ne']; ring

/-- Combined `q` update equation (Eq. (3.14c), `main.tex:961-967`). -/
theorem ImexStep.combined_q {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) (j : Fin d → ZMod N) :
    (1 / S.dt) • (Unext.q j - Un.q j) =
      -(1 / S.eps) •
        ((1 / P.M (Un.u j)) • Ustar.q j +
          gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j -
          S.r • vecLaplacian S.dx Ustar.q j) := by
  ext α
  have h1α := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (h.predictor.q_eq j)
  have h2α := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (h.corrector.q_eq j)
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply,
    smul_eq_mul] at h1α h2α ⊢
  have h2α' : (1 / S.dt) * (Unext.q j α - Ustar.q j α) =
      -(gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j α) := by linarith
  rw [show (1 / S.dt) * (Unext.q j α - Un.q j α) =
      (1 / S.dt) * (Ustar.q j α - Un.q j α) + (1 / S.dt) * (Unext.q j α - Ustar.q j α) by ring,
    h1α, h2α']; field_simp [S.eps_pos.ne']; ring

/-- Combined `w` update equation (Eq. (3.14d), `main.tex:968-974`). -/
theorem ImexStep.combined_w {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) (j : Fin d → ZMod N) :
    (Unext.w j - Un.w j) / S.dt =
      (1 / S.eps) * (Ustar.ψ j + S.gamma * divBwd S.dx Ustar.p j +
        S.s * laplacian S.dx Ustar.w j) := by
  have h1 := h.predictor.w_eq j; have h2 := h.corrector.w_eq j
  have h2' : (Unext.w j - Ustar.w j) / S.dt = S.gamma * divBwd S.dx Ustar.p j := by linarith
  rw [show (Unext.w j - Un.w j) / S.dt =
      (Ustar.w j - Un.w j) / S.dt + (Unext.w j - Ustar.w j) / S.dt by ring, h1, h2']
  field_simp [S.eps_pos.ne']; ring

/-- Combined `p` update equation (Eq. (3.14e), `main.tex:975`). -/
theorem ImexStep.combined_p {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) (j : Fin d → ZMod N) :
    (1 / S.dt) • (Unext.p j - Un.p j) - gradFwd S.dx Ustar.w j =
      S.r3 • vecLaplacian S.dx Ustar.p j := by
  simpa [h.predictor.p_eq_vec j] using h.corrector.p_eq j

/-- Every `ImexStep` satisfies the combined system `CombinedImexStep`. -/
theorem ImexStep.toCombined {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) :
    CombinedImexStep P S Un Ustar Unext :=
  ⟨h.combined_u, h.combined_ψ, h.combined_q, h.combined_w, h.combined_p⟩

/-- Exact pre-asymptotic one-step evolution identity for the gradient defect
$\mathbf{p}_{\mathbf{j}} - (\nabla_h^+ u)_{\mathbf{j}}$ under a single IMEX step. -/
theorem ImexStep.p_sub_grad_u_step {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) (j : Fin d → ZMod N) :
    (Unext.p j - gradFwd S.dx Unext.u j) - (Un.p j - gradFwd S.dx Un.u j) =
      (S.dt * S.r3) • vecLaplacian S.dx Un.p j -
        (S.dt * S.r1) • gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure (Un.u k))) j +
        (S.dt * S.eps) • gradFwd S.dx (fun k ↦
          S.r2 * laplacian S.dx Ustar.ψ k - (Unext.ψ k - Un.ψ k) / S.dt) j := by
  have hu_star : Ustar.u = Un.u := funext h.predictor.u_eq
  have hw_expr : Ustar.w = fun k ↦ (Unext.u k - Un.u k) / S.dt -
      S.r1 * laplacian S.dx (fun m ↦ P.pressure (Un.u m)) k +
      S.eps * (S.r2 * laplacian S.dx Ustar.ψ k - (Unext.ψ k - Un.ψ k) / S.dt) := by
    ext k
    have hu := h.combined_u k; have hψ := h.combined_ψ k; rw [hu_star] at hu
    have h1 : (1 / S.eps) * (Ustar.w k + divBwd S.dx Ustar.q k) =
        S.r2 * laplacian S.dx Ustar.ψ k - (Unext.ψ k - Un.ψ k) / S.dt := by linarith
    have hψ' : Ustar.w k + divBwd S.dx Ustar.q k =
        S.eps * (S.r2 * laplacian S.dx Ustar.ψ k - (Unext.ψ k - Un.ψ k) / S.dt) := by
      rw [← h1]; field_simp [S.eps_pos.ne']
    linarith
  have hp := h.combined_p j; rw [funext h.predictor.p_eq_vec] at hp
  ext α
  have hpα := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) hp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradFwd_apply,
    diffFwd_apply] at hpα ⊢
  rw [hw_expr] at hpα; dsimp only at hpα
  field_simp [S.dt_pos.ne', S.dx_pos.ne'] at hpα ⊢; linarith

end CombinedScheme

/-! ### 3. Parameter Rescaling, Lipschitz Bounds, and Asymptotic Expansion -/

section ExpansionDefs

variable {d N : ℕ}

/-- Replace the relaxation parameter `eps` in `S : SchemeParams d N` while keeping the grid,
timestep, capillarity, and artificial-viscosity constants fixed. -/
@[expose] def SchemeParams.withEps (S : SchemeParams d N) (eps : ℝ) (heps : 0 < eps)
    (heps1 : eps ≤ 1) : SchemeParams d N where
  G := S.G; gamma := S.gamma; gamma_pos := S.gamma_pos; dt := S.dt; dt_pos := S.dt_pos
  eps := eps; eps_pos := heps; eps_le_one := heps1
  cq := S.cq; cq_pos := S.cq_pos; cw := S.cw; cw_pos := S.cw_pos
  cu := S.cu; cu_gt_one := S.cu_gt_one; cψ := S.cψ; cψ_gt_one := S.cψ_gt_one
  cp := S.cp; cp_gt_one := S.cp_gt_one

@[simp] lemma SchemeParams.withEps_G (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).G = S.G := rfl
@[simp] lemma SchemeParams.withEps_dx (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).dx = S.dx := rfl
@[simp] lemma SchemeParams.withEps_dt (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).dt = S.dt := rfl
@[simp] lemma SchemeParams.withEps_gamma (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).gamma = S.gamma := rfl
@[simp] lemma SchemeParams.withEps_eps (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).eps = eps := rfl
@[simp] lemma SchemeParams.withEps_r (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).r = S.r := rfl
@[simp] lemma SchemeParams.withEps_s (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).s = S.s := rfl
@[simp] lemma SchemeParams.withEps_r1 (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).r1 = S.cu * eps * S.dt := rfl
@[simp] lemma SchemeParams.withEps_r2 (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).r2 = S.r2 := rfl
@[simp] lemma SchemeParams.withEps_r3 (S : SchemeParams d N) (eps : ℝ) (he : 0 < eps)
    (he1 : eps ≤ 1) : (S.withEps eps he he1).r3 = S.cp * eps * (d : ℝ) * S.gamma * S.dt := rfl

private lemma lipschitz_of_smooth_deriv_lt {f : ℝ → ℝ} {L : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hL : ∀ v : ℝ, |deriv f v| < L) (a b : ℝ) :
    |f a - f b| ≤ L * |a - b| := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by decide)
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv f x‖ ≤ L := fun x _ ↦ by
    rw [Real.norm_eq_abs]; exact (hL x).le
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x) hbound convex_univ
      (Set.mem_univ b) (Set.mem_univ a)

/-- Global Lipschitz bound for mobility $\mathcal{M}$ from standing assumption `AssumptionA`. -/
theorem AssumptionA.M_lipschitz {P : ModelParams} {L m0 delta : ℝ}
    (hA : AssumptionA P L m0 delta) (a b : ℝ) : |P.M a - P.M b| ≤ L * |a - b| :=
  lipschitz_of_smooth_deriv_lt hA.M_smooth hA.M_deriv_lt a b

/-- Global Lipschitz bound for pressure $\Pi$ from standing assumption `AssumptionA`. -/
theorem AssumptionA.pressure_lipschitz {P : ModelParams} {L m0 delta : ℝ}
    (hA : AssumptionA P L m0 delta) (a b : ℝ) :
    |P.pressure a - P.pressure b| ≤ L * |a - b| :=
  lipschitz_of_smooth_deriv_lt hA.pressure_smooth hA.pressure_deriv_lt a b

/-- First-order asymptotic expansion $\mathbf{U}^\epsilon = \mathbf{U}^{(0)} +
\mathcal{O}(\epsilon)$ on `(0, eps0]` (Eq. (3.12), `main.tex:937-948`). -/
structure AsymptoticExpansion (U : ℝ → GridState d N) (U0 : GridState d N)
    (C eps0 : ℝ) : Prop where
  /-- Uniform remainder constant nonnegativity `0 ≤ C`. -/
  C_nonneg : 0 ≤ C
  /-- Positive asymptotic radius `0 < eps0`. -/
  eps0_pos : 0 < eps0
  /-- `|u^ε_j - u^(0)_j| ≤ C ε`. -/
  u_bound : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
    |(U eps).u j - U0.u j| ≤ C * eps
  /-- `|ψ^ε_j - ψ^(0)_j| ≤ C ε`. -/
  ψ_bound : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
    |(U eps).ψ j - U0.ψ j| ≤ C * eps
  /-- `‖q^ε_j - q^(0)_j‖ ≤ C ε`. -/
  q_bound : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
    ‖(U eps).q j - U0.q j‖ ≤ C * eps
  /-- `|w^ε_j - w^(0)_j| ≤ C ε`. -/
  w_bound : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
    |(U eps).w j - U0.w j| ≤ C * eps
  /-- `‖p^ε_j - p^(0)_j‖ ≤ C ε`. -/
  p_bound : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
    ‖(U eps).p j - U0.p j‖ ≤ C * eps

/-- Weakening the uniform remainder constant in an `AsymptoticExpansion`. -/
lemma AsymptoticExpansion.weaken {U : ℝ → GridState d N} {U0 : GridState d N}
    {C C' eps0 : ℝ} (h : AsymptoticExpansion U U0 C eps0) (hle : C ≤ C') :
    AsymptoticExpansion U U0 C' eps0 where
  C_nonneg := h.C_nonneg.trans hle
  eps0_pos := h.eps0_pos
  u_bound hp hl j := (h.u_bound hp hl j).trans (mul_le_mul_of_nonneg_right hle hp.le)
  ψ_bound hp hl j := (h.ψ_bound hp hl j).trans (mul_le_mul_of_nonneg_right hle hp.le)
  q_bound hp hl j := (h.q_bound hp hl j).trans (mul_le_mul_of_nonneg_right hle hp.le)
  w_bound hp hl j := (h.w_bound hp hl j).trans (mul_le_mul_of_nonneg_right hle hp.le)
  p_bound hp hl j := (h.p_bound hp hl j).trans (mul_le_mul_of_nonneg_right hle hp.le)

/-- Any explicit two-term expansion $\mathbf{U}^\epsilon = \mathbf{U}^{(0)} +
\epsilon \mathbf{U}^{(1)} + \epsilon^2 \mathbf{R}^\epsilon$ with uniformly bounded remainder
$\mathbf{R}^\epsilon$ on `(0, eps0]` satisfies `AsymptoticExpansion`. -/
theorem AsymptoticExpansion.of_two_term [NeZero N] {U rem : ℝ → GridState d N}
    {U0 U1 : GridState d N} {Crem eps0 : ℝ} (hCrem : 0 ≤ Crem) (heps0 : 0 < eps0)
    (hu : ∀ {eps}, 0 < eps → eps ≤ eps0 → ∀ j,
      (U eps).u j = U0.u j + eps * U1.u j + eps ^ 2 * (rem eps).u j ∧ |(rem eps).u j| ≤ Crem)
    (hψ : ∀ {eps}, 0 < eps → eps ≤ eps0 → ∀ j,
      (U eps).ψ j = U0.ψ j + eps * U1.ψ j + eps ^ 2 * (rem eps).ψ j ∧ |(rem eps).ψ j| ≤ Crem)
    (hq : ∀ {eps}, 0 < eps → eps ≤ eps0 → ∀ j,
      (U eps).q j = U0.q j + eps • U1.q j + (eps ^ 2) • (rem eps).q j ∧ ‖(rem eps).q j‖ ≤ Crem)
    (hw : ∀ {eps}, 0 < eps → eps ≤ eps0 → ∀ j,
      (U eps).w j = U0.w j + eps * U1.w j + eps ^ 2 * (rem eps).w j ∧ |(rem eps).w j| ≤ Crem)
    (hp : ∀ {eps}, 0 < eps → eps ≤ eps0 → ∀ j,
      (U eps).p j = U0.p j + eps • U1.p j + (eps ^ 2) • (rem eps).p j ∧ ‖(rem eps).p j‖ ≤ Crem) :
    ∃ C : ℝ, AsymptoticExpansion U U0 C eps0 := by
  let B := max (max (discreteLinftyNorm U1.u) (discreteLinftyNorm U1.ψ))
    (max (max (vecSupNorm U1.q) (discreteLinftyNorm U1.w)) (vecSupNorm U1.p))
  have hB : 0 ≤ B := le_trans (discreteLinftyNorm_nonneg U1.u)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hs : ∀ {u u0 u1 r e : ℝ}, 0 < e → e ≤ eps0 → |u1| ≤ B → |r| ≤ Crem →
      u = u0 + e * u1 + e ^ 2 * r → |u - u0| ≤ (B + eps0 * Crem) * e :=
    fun {u u0 u1 r e} hp hl h1 h2 heq ↦ by
    have hsq : e ^ 2 ≤ e * eps0 := by rw [sq]; exact mul_le_mul_of_nonneg_left hl hp.le
    rw [show u - u0 = e * u1 + e ^ 2 * r by linarith]
    calc _ ≤ |e * u1| + |e ^ 2 * r| := abs_add_le _ _
      _ = e * |u1| + e ^ 2 * |r| := by
          rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (sq_pos_of_pos hp)]
      _ ≤ e * B + (e * eps0) * Crem := add_le_add (mul_le_mul_of_nonneg_left h1 hp.le)
          (mul_le_mul hsq h2 (abs_nonneg _) (mul_nonneg hp.le (hp.le.trans hl)))
      _ = (B + eps0 * Crem) * e := by ring
  have hv : ∀ {u u0 u1 r : EuclideanSpace ℝ (Fin d)} {e : ℝ}, 0 < e → e ≤ eps0 →
      ‖u1‖ ≤ B → ‖r‖ ≤ Crem → u = u0 + e • u1 + (e ^ 2) • r →
      ‖u - u0‖ ≤ (B + eps0 * Crem) * e := fun {u u0 u1 r e} hp hl h1 h2 heq ↦ by
    have hsq : e ^ 2 ≤ e * eps0 := by rw [sq]; exact mul_le_mul_of_nonneg_left hl hp.le
    rw [show u - u0 = e • u1 + (e ^ 2) • r by rw [heq]; abel]
    calc _ ≤ ‖e • u1‖ + ‖(e ^ 2) • r‖ := norm_add_le _ _
      _ = e * ‖u1‖ + e ^ 2 * ‖r‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
            abs_of_pos (sq_pos_of_pos hp)]
      _ ≤ e * B + (e * eps0) * Crem := add_le_add (mul_le_mul_of_nonneg_left h1 hp.le)
          (mul_le_mul hsq h2 (norm_nonneg _) (mul_nonneg hp.le (hp.le.trans hl)))
      _ = (B + eps0 * Crem) * e := by ring
  refine ⟨B + eps0 * Crem, ⟨by positivity, heps0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun hp hl j ↦ hs hp hl ((abs_le_discreteLinftyNorm U1.u j).trans
      (le_trans (le_max_left _ _) (le_max_left _ _))) (hu hp hl j).2 (hu hp hl j).1
  · exact fun hp hl j ↦ hs hp hl ((abs_le_discreteLinftyNorm U1.ψ j).trans
      (le_trans (le_max_right _ _) (le_max_left _ _))) (hψ hp hl j).2 (hψ hp hl j).1
  · exact fun hp hl j ↦ hv hp hl ((norm_le_vecSupNorm U1.q j).trans
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
      (hq hp hl j).2 (hq hp hl j).1
  · exact fun hp hl j ↦ hs hp hl ((abs_le_discreteLinftyNorm U1.w j).trans
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
      (hw hp hl j).2 (hw hp hl j).1
  · exact fun heps hl j ↦ hv heps hl ((norm_le_vecSupNorm U1.p j).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))) (hp heps hl j).2 (hp heps hl j).1

end ExpansionDefs

end Papers.arxiv_2609_05939

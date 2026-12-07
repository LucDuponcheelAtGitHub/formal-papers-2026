module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_06808.MatrixDLR

import Mathlib.Analysis.ODE.Gronwall
import Papers.arxiv_2602_06808.MatrixIntegrators
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Matrix Unconventional Integrator (Algorithm 4) and Sign Erratum

This module formalizes Algorithm 4 (the unconventional / basis-update & Galerkin dynamical low-rank
integrator) from Appendix A of `arXiv:2602.06808v2`. All statements are proved in Lean under
standard Lean axioms.

## Main declarations

- Printed unconventional integrator (with the printed minus sign in Step 2):
  `Papers.«arxiv-2602.06808».IsUnconvPrintedStep`,
  `Papers.«arxiv-2602.06808».IsUnconvPrintedRollout`,
  `Papers.«arxiv-2602.06808».exists_isUnconvPrintedStep`, closed-form linear response
  `Papers.«arxiv-2602.06808».unconvPrinted_linear_step_eq`, linear sign-error theorem
  `Papers.«arxiv-2602.06808».unconvPrinted_erratum_linear`, and concrete $2 \times 2$ rank-$1$
  witness `Papers.«arxiv-2602.06808».unconvPrinted_erratum_witness_fin2_fin1`.
- Repaired unconventional integrator (Ceruti–Lubich 2022, positive sign in Step 2):
  `Papers.«arxiv-2602.06808».IsUnconvRepairedStep`,
  `Papers.«arxiv-2602.06808».IsUnconvRepairedRollout`,
  `Papers.«arxiv-2602.06808».exists_isUnconvRepairedStep`, basis-choice invariance
  `Papers.«arxiv-2602.06808».unconvRepaired_qr_gauge_invariant`, exact exponential reproduction
  `Papers.«arxiv-2602.06808».unconvRepaired_linear_step_eq`, and first-order consistency
  `Papers.«arxiv-2602.06808».unconvRepaired_first_order_consistent`.

## Source correspondence

- `Appendix.tex`, `\label{Sec: DLR_matrix}`,
  `\label{alg: unconventional integrator}`:
  `Papers.«arxiv-2602.06808».IsUnconvPrintedStep`,
  `Papers.«arxiv-2602.06808».IsUnconvRepairedStep`,
  `Papers.«arxiv-2602.06808».unconvRepaired_qr_gauge_invariant`,
  `Papers.«arxiv-2602.06808».unconvRepaired_first_order_consistent`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Topology NNReal

namespace Papers.arxiv_2602_06808

section UnconventionalIntegrator

private lemma hasDerivAt_matrix_iff {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ} {t : ℝ} :
    HasDerivAt A dA t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (dA i j) t :=
  hasDerivAt_iff_tendsto_slope_zero.trans
    (tendsto_pi_nhds.trans
      (forall_congr' fun i ↦ tendsto_pi_nhds.trans
        (forall_congr' fun j ↦
          (Filter.tendsto_congr fun h ↦ by simp only [Matrix.smul_apply, Matrix.sub_apply]).trans
            hasDerivAt_iff_tendsto_slope_zero.symm)))

private lemma hasDerivAt_matrix_transpose {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hA : HasDerivAt A dA t) :
    HasDerivAt (fun s ↦ (A s)ᵀ) dAᵀ t := by
  rw [hasDerivAt_matrix_iff] at hA ⊢
  exact fun i j ↦ hA j i

private lemma hasDerivAt_matrix_mul {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {B : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {dA : Matrix (Fin m) (Fin k) ℝ} {dB : Matrix (Fin k) (Fin n) ℝ}
    {t : ℝ} (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s ↦ A s * B s) (dA * B t + A t * dB) t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ ↦ (hA i l).mul (hB l j)

private lemma hasDerivAt_matrix_mul_const {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {dA : Matrix (Fin m) (Fin k) ℝ}
    (B : Matrix (Fin k) (Fin n) ℝ) {t : ℝ} (hA : HasDerivAt A dA t) :
    HasDerivAt (fun s ↦ A s * B) (dA * B) t := by
  simpa only [Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul hA (hasDerivAt_const t B)

private lemma hasDerivAt_matrix_const_mul {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {B : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {dB : Matrix (Fin k) (Fin n) ℝ} {t : ℝ} (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s ↦ A * B s) (A * dB) t := by
  simpa only [Matrix.zero_mul, zero_add] using hasDerivAt_matrix_mul (hasDerivAt_const t A) hB

private lemma eq_of_hasDerivAt_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g df dg : ℝ → E} {a b L : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (dg t) t)
    (h0 : f a = g a)
    (hbound : ∀ t ∈ Set.Icc a b, ‖df t - dg t‖ ≤ L * ‖f t - g t‖) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  intro t ht
  have hdiff : ∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ f u - g u) (df s - dg s) s :=
    fun s hs ↦ (hf s hs).sub (hg s hs)
  have hcont : ContinuousOn (fun u ↦ f u - g u) (Set.Icc a b) :=
    fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont
    (fun s hs ↦ (hdiff s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (sub_eq_zero.mpr h0) (fun s hs ↦ hbound s (Set.Ico_subset_Icc_self hs)) t ht
  exact sub_eq_zero.mp hzero

private lemma ode_taylor_one_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hv_lip : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖)
    {γ : ℝ → E} {t₀ dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    (hγ : ∀ t ∈ Set.Icc t₀ (t₀ + dt), HasDerivAt γ (v (γ t)) t)
    (hinit : ‖v (γ t₀)‖ ≤ M) :
    let B := gronwallBound 0 L M 1
    let C₁ := L * B + M
    (∀ t ∈ Set.Icc t₀ (t₀ + dt), ‖γ t - γ t₀‖ ≤ C₁ * dt) ∧
      ‖γ (t₀ + dt) - γ t₀ - dt • v (γ t₀)‖ ≤ (L * C₁) * dt ^ 2 := by
  dsimp only
  set B := gronwallBound 0 L M 1
  set C₁ := L * B + M
  have hsub_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      HasDerivAt (fun s ↦ γ s - γ t₀) (v (γ t)) t :=
    fun t ht ↦ (hγ t ht).sub_const (γ t₀)
  have hsub_cont : ContinuousOn (fun s ↦ γ s - γ t₀) (Set.Icc t₀ (t₀ + dt)) :=
    fun t ht ↦ (hsub_deriv t ht).continuousAt.continuousWithinAt
  have hv_norm : ∀ s, ‖v (γ s)‖ ≤ L * ‖γ s - γ t₀‖ + M := fun s ↦ by
    calc ‖v (γ s)‖ = ‖(v (γ s) - v (γ t₀)) + v (γ t₀)‖ := by rw [sub_add_cancel]
      _ ≤ ‖v (γ s) - v (γ t₀)‖ + ‖v (γ t₀)‖ := norm_add_le _ _
      _ ≤ L * ‖γ s - γ t₀‖ + M := add_le_add (hv_lip _ _) hinit
  have hgron : ∀ t ∈ Set.Icc t₀ (t₀ + dt), ‖γ t - γ t₀‖ ≤ B := by
    intro t ht
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hsub_cont
      (fun s hs ↦ (hsub_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp) (fun s _ ↦ hv_norm s) t ht
    exact h1.trans (gronwallBound_mono le_rfl hM hL (by linarith [ht.2]))
  have hstep1 : ∀ t ∈ Set.Icc t₀ (t₀ + dt), ‖γ t - γ t₀‖ ≤ C₁ * dt := by
    intro t ht
    have hmvt := (convex_Icc t₀ (t₀ + dt)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hγ s hs).hasDerivWithinAt)
      (fun s hs ↦ (hv_norm s).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hgron s hs) hL) le_rfl))
      ⟨le_rfl, by linarith⟩ ht
    have hB_nn : 0 ≤ B := (norm_nonneg (γ t₀ - γ t₀)).trans (hgron t₀ ⟨le_rfl, by linarith⟩)
    have hC₁_nn : 0 ≤ C₁ := by positivity
    calc ‖γ t - γ t₀‖ ≤ C₁ * ‖t - t₀‖ := hmvt
      _ = C₁ * (t - t₀) := by rw [Real.norm_of_nonneg (by linarith [ht.1])]
      _ ≤ C₁ * dt := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC₁_nn
  refine ⟨hstep1, ?_⟩
  let g : ℝ → E := fun s ↦ γ s - γ t₀ - (s - t₀) • v (γ t₀)
  have hg_deriv : ∀ s ∈ Set.Icc t₀ (t₀ + dt), HasDerivAt g (v (γ s) - v (γ t₀)) s := by
    intro s hs
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - t₀) • v (γ t₀)) (v (γ t₀)) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).sub_const t₀).smul_const (v (γ t₀))
    exact ((hγ s hs).sub_const (γ t₀)).sub hlin
  have hmvt2 := (convex_Icc t₀ (t₀ + dt)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt)
    (fun s hs ↦ (hv_lip (γ s) (γ t₀)).trans (mul_le_mul_of_nonneg_left (hstep1 s hs) hL))
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hg0 : g t₀ = 0 := by simp [g]
  have hg1 : g (t₀ + dt) = γ (t₀ + dt) - γ t₀ - dt • v (γ t₀) := by simp [g]
  rw [hg0, hg1, sub_zero, Real.norm_eq_abs, add_sub_cancel_left,
    abs_of_nonneg hdt0] at hmvt2
  exact hmvt2.trans (by
    have hB_nn : 0 ≤ B := (norm_nonneg (γ t₀ - γ t₀)).trans (hgron t₀ ⟨le_rfl, by linarith⟩)
    have hC₁_nn : 0 ≤ C₁ := by positivity
    nlinarith)

private lemma exists_autonomous_ode_on_Icc {m n : ℕ}
    {v : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (t₀ : ℝ) (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    ∃ γ : ℝ → Matrix (Fin m) (Fin n) ℝ, γ t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := by
  refine ⟨fun t ↦ ODE.globalSolution v hv x₀ (t - t₀), ?_, fun t ↦ ?_⟩
  · dsimp only; rw [sub_self, ODE.globalSolution_zero]
  · have hc := (ODE.hasDerivAt_globalSolution v hv x₀ (t - t₀)).scomp t
      ((hasDerivAt_id' t).sub_const t₀)
    have hd : (1 : ℝ) • v (ODE.globalSolution v hv x₀ (t - t₀)) =
        v (ODE.globalSolution v hv x₀ (t - t₀)) := one_smul _ _
    exact hd ▸ hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

private lemma lipschitzWith_kStep {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (V : Matrix (Fin n) (Fin r) ℝ) :
    LipschitzWith (Lf * ‖Vᵀ‖₊ * ‖V‖₊) (fun K : Matrix (Fin m) (Fin r) ℝ ↦ F (K * Vᵀ) * V) := by
  refine LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦ ?_
  simp only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, ← Matrix.sub_mul]
  calc ‖(F (K₁ * Vᵀ) - F (K₂ * Vᵀ)) * V‖
      ≤ ‖F (K₁ * Vᵀ) - F (K₂ * Vᵀ)‖ * ‖V‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ((Lf : ℝ) * ‖(K₁ - K₂) * Vᵀ‖) * ‖V‖ := by
        gcongr; simpa only [dist_eq_norm, Matrix.sub_mul] using hF.dist_le_mul (K₁ * Vᵀ) (K₂ * Vᵀ)
    _ ≤ ((Lf : ℝ) * (‖K₁ - K₂‖ * ‖Vᵀ‖)) * ‖V‖ := by
        gcongr; exact Matrix.frobenius_norm_mul _ _
    _ = ((Lf : ℝ) * ‖Vᵀ‖ * ‖V‖) * ‖K₁ - K₂‖ := by ring

private lemma lipschitzWith_lStep {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (U : Matrix (Fin m) (Fin r) ℝ) :
    LipschitzWith (Lf * ‖U‖₊ * ‖U‖₊)
      (fun L : Matrix (Fin n) (Fin r) ℝ ↦ (F (U * Lᵀ))ᵀ * U) := by
  refine LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ ?_
  simp only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, ← Matrix.sub_mul, ← Matrix.transpose_sub]
  calc ‖(F (U * L₁ᵀ) - F (U * L₂ᵀ))ᵀ * U‖
      ≤ ‖(F (U * L₁ᵀ) - F (U * L₂ᵀ))ᵀ‖ * ‖U‖ := Matrix.frobenius_norm_mul _ _
    _ = ‖F (U * L₁ᵀ) - F (U * L₂ᵀ)‖ * ‖U‖ := by rw [Matrix.frobenius_norm_transpose]
    _ ≤ ((Lf : ℝ) * ‖U * (L₁ - L₂)ᵀ‖) * ‖U‖ := by
        gcongr
        simpa only [dist_eq_norm, Matrix.transpose_sub, Matrix.mul_sub] using
          hF.dist_le_mul (U * L₁ᵀ) (U * L₂ᵀ)
    _ ≤ ((Lf : ℝ) * (‖U‖ * ‖L₁ - L₂‖)) * ‖U‖ := by
        gcongr
        simpa only [Matrix.frobenius_norm_transpose] using Matrix.frobenius_norm_mul U (L₁ - L₂)ᵀ
    _ = ((Lf : ℝ) * ‖U‖ * ‖U‖) * ‖L₁ - L₂‖ := by ring

private lemma lipschitzWith_sStep {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (sgn : ℝ) (hsgn : |sgn| = 1)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    LipschitzWith (Lf * ‖Uᵀ‖₊ * ‖U‖₊ * ‖Vᵀ‖₊ * ‖V‖₊)
      (fun S : Matrix (Fin r) (Fin r) ℝ ↦ sgn • (Uᵀ * F (U * S * Vᵀ) * V)) := by
  refine LipschitzWith.of_dist_le_mul fun S₁ S₂ ↦ ?_
  simp only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    hsgn, one_mul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  calc ‖Uᵀ * (F (U * S₁ * Vᵀ) - F (U * S₂ * Vᵀ)) * V‖
      ≤ ‖Uᵀ * (F (U * S₁ * Vᵀ) - F (U * S₂ * Vᵀ))‖ * ‖V‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖Uᵀ‖ * ‖F (U * S₁ * Vᵀ) - F (U * S₂ * Vᵀ)‖) * ‖V‖ := by
        gcongr; exact Matrix.frobenius_norm_mul _ _
    _ ≤ (‖Uᵀ‖ * ((Lf : ℝ) * ‖U * (S₁ - S₂) * Vᵀ‖)) * ‖V‖ := by
        gcongr
        simpa only [dist_eq_norm, Matrix.mul_sub, Matrix.sub_mul] using
          hF.dist_le_mul (U * S₁ * Vᵀ) (U * S₂ * Vᵀ)
    _ ≤ (‖Uᵀ‖ * ((Lf : ℝ) * (‖U‖ * ‖S₁ - S₂‖ * ‖Vᵀ‖))) * ‖V‖ := by
        gcongr
        calc ‖U * (S₁ - S₂) * Vᵀ‖ ≤ ‖U * (S₁ - S₂)‖ * ‖Vᵀ‖ := Matrix.frobenius_norm_mul _ _
          _ ≤ ‖U‖ * ‖S₁ - S₂‖ * ‖Vᵀ‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ = ((Lf : ℝ) * ‖Uᵀ‖ * ‖U‖ * ‖Vᵀ‖ * ‖V‖) * ‖S₁ - S₂‖ := by ring

private lemma ode_family_taylor_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {γ : ℝ → ℝ → E} {x₀ : E} {t₀ L M₀ C₀ : ℝ}
    (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀)
    (hv_lip : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ∀ x y, ‖v dt x - v dt y‖ ≤ L * ‖x - y‖)
    (hv_0 : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ‖v dt x₀‖ ≤ M₀)
    (hγ_init : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ‖γ dt t₀ - x₀‖ ≤ C₀ * dt)
    (hγ : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      HasDerivAt (γ dt) (v dt (γ dt t)) t) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      ‖γ dt (t₀ + dt) - x₀‖ ≤ C₁ * dt ∧
        ‖γ dt (t₀ + dt) - γ dt t₀ - dt • v dt x₀‖ ≤ C₂ * dt ^ 2 := by
  let M : ℝ := L * C₀ + M₀
  have hM : 0 ≤ M := by positivity
  let B : ℝ := gronwallBound 0 L M 1
  let K₁ : ℝ := L * B + M
  have hB_nn : 0 ≤ B := by
    have h0 := gronwallBound_x0 0 L M
    have hm := gronwallBound_mono le_rfl hM hL zero_le_one
    linarith
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨K₁ + C₀, by positivity, L * K₁ + L * C₀, by positivity, fun dt hdt ↦ ?_⟩
  have hdt0 : 0 ≤ dt := hdt.1.le
  have hdt1 : dt ≤ 1 := hdt.2
  have hinit_dt : ‖γ dt t₀ - x₀‖ ≤ C₀ :=
    (hγ_init dt hdt).trans (mul_le_of_le_one_right hC₀ hdt1)
  have hv_init : ‖v dt (γ dt t₀)‖ ≤ M := by
    calc ‖v dt (γ dt t₀)‖ = ‖(v dt (γ dt t₀) - v dt x₀) + v dt x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v dt (γ dt t₀) - v dt x₀‖ + ‖v dt x₀‖ := norm_add_le _ _
      _ ≤ L * ‖γ dt t₀ - x₀‖ + M₀ := add_le_add (hv_lip dt hdt _ _) (hv_0 dt hdt)
      _ ≤ L * C₀ + M₀ := add_le_add (mul_le_mul_of_nonneg_left hinit_dt hL) le_rfl
  obtain ⟨hst1, hst2⟩ := ode_taylor_one_bound hL hM (hv_lip dt hdt) hdt0 hdt1 (hγ dt hdt) hv_init
  have hend1 : ‖γ dt (t₀ + dt) - γ dt t₀‖ ≤ K₁ * dt := hst1 (t₀ + dt) ⟨by linarith, le_rfl⟩
  refine ⟨?_, ?_⟩
  · calc ‖γ dt (t₀ + dt) - x₀‖ = ‖(γ dt (t₀ + dt) - γ dt t₀) + (γ dt t₀ - x₀)‖ := by abel_nf
      _ ≤ ‖γ dt (t₀ + dt) - γ dt t₀‖ + ‖γ dt t₀ - x₀‖ := norm_add_le _ _
      _ ≤ K₁ * dt + C₀ * dt := add_le_add hend1 (hγ_init dt hdt)
      _ = (K₁ + C₀) * dt := by ring
  · have hsplit : γ dt (t₀ + dt) - γ dt t₀ - dt • v dt x₀ =
        (γ dt (t₀ + dt) - γ dt t₀ - dt • v dt (γ dt t₀)) +
          dt • (v dt (γ dt t₀) - v dt x₀) := by rw [smul_sub]; abel
    rw [hsplit]
    have hshift : ‖dt • (v dt (γ dt t₀) - v dt x₀)‖ ≤ (L * C₀) * dt ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hdt0]
      calc dt * ‖v dt (γ dt t₀) - v dt x₀‖ ≤ dt * (L * ‖γ dt t₀ - x₀‖) :=
            mul_le_mul_of_nonneg_left (hv_lip dt hdt _ _) hdt0
        _ ≤ dt * (L * (C₀ * dt)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hγ_init dt hdt) hL) hdt0
        _ = (L * C₀) * dt ^ 2 := by ring
    calc ‖(γ dt (t₀ + dt) - γ dt t₀ - dt • v dt (γ dt t₀)) + dt • (v dt (γ dt t₀) - v dt x₀)‖
        ≤ ‖γ dt (t₀ + dt) - γ dt t₀ - dt • v dt (γ dt t₀)‖ +
            ‖dt • (v dt (γ dt t₀) - v dt x₀)‖ := norm_add_le _ _
      _ ≤ (L * K₁) * dt ^ 2 + (L * C₀) * dt ^ 2 := add_le_add hst2 hshift
      _ = (L * K₁ + L * C₀) * dt ^ 2 := by ring

private lemma tendsto_slope_of_sq_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → E} {Y₀ P : E} {C : ℝ}
    (hbound : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ‖Y dt - Y₀ - dt • P‖ ≤ C * dt ^ 2) :
    Filter.Tendsto (fun dt : ℝ ↦ dt⁻¹ • (Y dt - Y₀)) (𝓝[>] 0) (𝓝 P) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun dt : ℝ ↦ C * dt) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun dt : ℝ ↦ C * dt) := continuous_const.mul continuous_id'
    simpa only [mul_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with dt hdt
  have hdt_pos : 0 < dt := hdt.1
  have hrewrite : dt⁻¹ • (Y dt - Y₀) - P = dt⁻¹ • (Y dt - Y₀ - dt • P) := by
    rw [smul_sub (dt⁻¹) (Y dt - Y₀) (dt • P), inv_smul_smul₀ hdt_pos.ne']
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdt_pos.le)]
  calc dt⁻¹ * ‖Y dt - Y₀ - dt • P‖ ≤ dt⁻¹ * (C * dt ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound dt hdt) (inv_nonneg.mpr hdt_pos.le)
    _ = C * dt := by field_simp [hdt_pos.ne']

/-- Single-step trajectory relation of the **printed unconventional integrator**, using the leading
minus sign in the core $S$-step ODE
$\dot{S}(t) = -U_1^{\mathsf{T}} G(t, U_1 S(t) V_1^{\mathsf{T}}) V_1$. -/
def IsUnconvPrintedStep {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
    (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℝ),
    K t₀ = U₀ * S₀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (G t (K t * V₀ᵀ) * V₀) t) ∧
    U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K t₁ = U₁ * S_hat ∧
    L t₀ = V₀ * S₀ᵀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((G t (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
    V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L t₁ = V₁ * S_tilde ∧
    S t₀ = (U₁ᵀ * U₀) * S₀ * (V₁ᵀ * V₀)ᵀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (-U₁ᵀ * G t (U₁ * S t * V₁ᵀ) * V₁) t) ∧
    S₁ = S t₁

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsUnconvPrintedStep`. -/
theorem isUnconvPrintedStep_def {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin r) ℝ) :
    IsUnconvPrintedStep G t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁ ↔
      ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
        (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
        (S : ℝ → Matrix (Fin r) (Fin r) ℝ),
        K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (G t (K t * V₀ᵀ) * V₀) t) ∧
        U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K t₁ = U₁ * S_hat ∧
        L t₀ = V₀ * S₀ᵀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((G t (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
        V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L t₁ = V₁ * S_tilde ∧
        S t₀ = (U₁ᵀ * U₀) * S₀ * (V₁ᵀ * V₀)ᵀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (-U₁ᵀ * G t (U₁ * S t * V₁ᵀ) * V₁) t) ∧
        S₁ = S t₁ := Iff.rfl

/-- Multi-step rollout of `IsUnconvPrintedStep` over $N$ uniform steps of size $\Delta t$. -/
def IsUnconvPrintedRollout {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ dt : ℝ) (N : ℕ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ k < N, IsUnconvPrintedStep G (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
    (U k) (S k) (V k) (U (k + 1)) (S (k + 1)) (V (k + 1))

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsUnconvPrintedRollout`. -/
theorem isUnconvPrintedRollout_def {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ dt : ℝ) (N : ℕ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin r) ℝ) :
    IsUnconvPrintedRollout G t₀ dt N U S V ↔
      ∀ k < N, IsUnconvPrintedStep G (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
        (U k) (S k) (V k) (U (k + 1)) (S (k + 1)) (V (k + 1)) := Iff.rfl

/-- Single-step trajectory relation of the **repaired unconventional integrator** (Ceruti and
Lubich, 2022), using the positive sign in the core $S$-step ODE
$\dot{S}(t) = +U_1^{\mathsf{T}} G(t, U_1 S(t) V_1^{\mathsf{T}}) V_1$. -/
def IsUnconvRepairedStep {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
    (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℝ),
    K t₀ = U₀ * S₀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (G t (K t * V₀ᵀ) * V₀) t) ∧
    U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K t₁ = U₁ * S_hat ∧
    L t₀ = V₀ * S₀ᵀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((G t (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
    V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L t₁ = V₁ * S_tilde ∧
    S t₀ = (U₁ᵀ * U₀) * S₀ * (V₁ᵀ * V₀)ᵀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (U₁ᵀ * G t (U₁ * S t * V₁ᵀ) * V₁) t) ∧
    S₁ = S t₁

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsUnconvRepairedStep`. -/
theorem isUnconvRepairedStep_def {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin r) ℝ) :
    IsUnconvRepairedStep G t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁ ↔
      ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
        (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
        (S : ℝ → Matrix (Fin r) (Fin r) ℝ),
        K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (G t (K t * V₀ᵀ) * V₀) t) ∧
        U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K t₁ = U₁ * S_hat ∧
        L t₀ = V₀ * S₀ᵀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((G t (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
        V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L t₁ = V₁ * S_tilde ∧
        S t₀ = (U₁ᵀ * U₀) * S₀ * (V₁ᵀ * V₀)ᵀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (U₁ᵀ * G t (U₁ * S t * V₁ᵀ) * V₁) t) ∧
        S₁ = S t₁ := Iff.rfl

/-- Multi-step rollout of `IsUnconvRepairedStep` over $N$ uniform steps of size $\Delta t$. -/
def IsUnconvRepairedRollout {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ dt : ℝ) (N : ℕ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ k < N, IsUnconvRepairedStep G (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
    (U k) (S k) (V k) (U (k + 1)) (S (k + 1)) (V (k + 1))

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsUnconvRepairedRollout`. -/
theorem isUnconvRepairedRollout_def {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ dt : ℝ) (N : ℕ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin r) ℝ) :
    IsUnconvRepairedRollout G t₀ dt N U S V ↔
      ∀ k < N, IsUnconvRepairedStep G (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
        (U k) (S k) (V k) (U (k + 1)) (S (k + 1)) (V (k + 1)) := Iff.rfl

private lemma exists_unconv_signed_step {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (sgn : ℝ) (hsgn : |sgn| = 1) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    ∃ (U₁ : Matrix (Fin m) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
      (V₁ : Matrix (Fin n) (Fin r) ℝ)
      (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
      (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
      (S : ℝ → Matrix (Fin r) (Fin r) ℝ),
      K t₀ = U₀ * S₀ ∧
      (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (F (K t * V₀ᵀ) * V₀) t) ∧
      U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K t₁ = U₁ * S_hat ∧
      L t₀ = V₀ * S₀ᵀ ∧
      (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((F (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
      V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L t₁ = V₁ * S_tilde ∧
      S t₀ = (U₁ᵀ * U₀) * S₀ * (V₁ᵀ * V₀)ᵀ ∧
      (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (sgn • (U₁ᵀ * F (U₁ * S t * V₁ᵀ) * V₁)) t) ∧
      S₁ = S t₁ := by
  obtain ⟨K, hK0, hK⟩ := exists_autonomous_ode_on_Icc (lipschitzWith_kStep hF V₀) t₀ (U₀ * S₀)
  obtain ⟨U₁, S_hat, hU₁, _, _, hK_qr⟩ := exists_isThinQR hrm (K t₁)
  obtain ⟨L, hL0, hL⟩ := exists_autonomous_ode_on_Icc (lipschitzWith_lStep hF U₀) t₀ (V₀ * S₀ᵀ)
  obtain ⟨V₁, S_tilde, hV₁, _, _, hL_qr⟩ := exists_isThinQR hrn (L t₁)
  obtain ⟨S, hS0, hS⟩ := exists_autonomous_ode_on_Icc (lipschitzWith_sStep hF sgn hsgn U₁ V₁) t₀
    ((U₁ᵀ * U₀) * S₀ * (V₁ᵀ * V₀)ᵀ)
  exact ⟨U₁, S t₁, V₁, K, S_hat, L, S_tilde, S, hK0, fun t _ ↦ hK t, hU₁, hK_qr, hL0,
    fun t _ ↦ hL t, hV₁, hL_qr, hS0, fun t _ ↦ hS t, rfl⟩

/-- Existence of a thin-QR single step of the printed unconventional integrator for any Lipschitz
autonomous vector field $F$ whenever $r \le m$ and $r \le n$. -/
theorem exists_isUnconvPrintedStep {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    ∃ U₁ S₁ V₁, IsUnconvPrintedStep (fun _ ↦ F) t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁ := by
  obtain ⟨U₁, S₁, V₁, K, S_hat, L, S_tilde, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_unconv_signed_step hrm hrn hF (-1) (by norm_num) t₀ t₁ U₀ S₀ V₀
  refine ⟨U₁, S₁, V₁, K, S_hat, L, S_tilde, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11⟩
  intro t ht
  have heq : (-1 : ℝ) • (U₁ᵀ * F (U₁ * S t * V₁ᵀ) * V₁) = -U₁ᵀ * F (U₁ * S t * V₁ᵀ) * V₁ := by
    rw [neg_one_smul, Matrix.neg_mul, Matrix.neg_mul]
  exact heq ▸ h10 t ht

/-- Existence of a thin-QR single step of the repaired unconventional integrator for any Lipschitz
autonomous vector field $F$ whenever $r \le m$ and $r \le n$. -/
theorem exists_isUnconvRepairedStep {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    ∃ U₁ S₁ V₁, IsUnconvRepairedStep (fun _ ↦ F) t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁ := by
  obtain ⟨U₁, S₁, V₁, K, S_hat, L, S_tilde, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_unconv_signed_step hrm hrn hF 1 (by norm_num) t₀ t₁ U₀ S₀ V₀
  refine ⟨U₁, S₁, V₁, K, S_hat, L, S_tilde, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11⟩
  intro t ht
  have heq : (1 : ℝ) • (U₁ᵀ * F (U₁ * S t * V₁ᵀ) * V₁) = U₁ᵀ * F (U₁ * S t * V₁ᵀ) * V₁ :=
    one_smul _ _
  exact heq ▸ h10 t ht

private lemma eq_exp_smul_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {x₀ : E} {t₀ t₁ μ : ℝ}
    (h0 : γ t₀ = x₀) (hγ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt γ (μ • γ t) t) :
    ∀ t ∈ Set.Icc t₀ t₁, γ t = Real.exp (μ * (t - t₀)) • x₀ := by
  refine eq_of_hasDerivAt_sub_le (dg := fun t ↦ μ • (Real.exp (μ * (t - t₀)) • x₀))
    (L := |μ|) hγ (fun t _ ↦ ?_) (by simp [h0]) (fun t _ ↦ ?_)
  · have hexp : HasDerivAt (fun s ↦ Real.exp (μ * (s - t₀)))
        (μ * Real.exp (μ * (t - t₀))) t := by
      have h1 := (((hasDerivAt_id' t).sub_const t₀).const_mul μ).exp
      have hd : Real.exp (μ * (t - t₀)) * (μ * 1) = μ * Real.exp (μ * (t - t₀)) := by ring
      exact hd ▸ h1
    have h2 := hexp.smul_const x₀
    have hd2 : (μ * Real.exp (μ * (t - t₀))) • x₀ = μ • (Real.exp (μ * (t - t₀)) • x₀) :=
      mul_smul _ _ _
    exact hd2 ▸ h2
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]

private lemma unconv_linear_step_eq_aux {m n r : ℕ}
    {lam sgn t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {U₀ U₁ : Matrix (Fin m) (Fin r) ℝ} {S₀ S₁ S_hat S_tilde : Matrix (Fin r) (Fin r) ℝ}
    {V₀ V₁ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS₀ : IsUnit S₀)
    (hK0 : K t₀ = U₀ * S₀)
    (hK : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K ((lam • (K t * V₀ᵀ)) * V₀) t)
    (hU₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r)) (hK_qr : K t₁ = U₁ * S_hat)
    (hL0 : L t₀ = V₀ * S₀ᵀ)
    (hL : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((lam • (U₀ * (L t)ᵀ))ᵀ * U₀) t)
    (hV₁ : V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hL_qr : L t₁ = V₁ * S_tilde)
    (hS0 : S t₀ = (U₁ᵀ * U₀) * S₀ * (V₁ᵀ * V₀)ᵀ)
    (hS : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt S (sgn • (U₁ᵀ * (lam • (U₁ * S t * V₁ᵀ)) * V₁)) t)
    (hS₁ : S₁ = S t₁) :
    U₁ * S₁ * V₁ᵀ = Real.exp ((sgn * lam) * (t₁ - t₀)) • (U₀ * S₀ * V₀ᵀ) := by
  have ht₁ : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht, le_rfl⟩
  have hK_lin : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (lam • K t) t := by
    intro t ht_m
    have heq : (lam • (K t * V₀ᵀ)) * V₀ = lam • K t := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, mem_stiefel_iff.mp hV₀, Matrix.mul_one]
    exact heq ▸ hK t ht_m
  have hL_lin : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L (lam • L t) t := by
    intro t ht_m
    have heq : (lam • (U₀ * (L t)ᵀ))ᵀ * U₀ = lam • L t := by
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul,
        Matrix.mul_assoc, mem_stiefel_iff.mp hU₀, Matrix.mul_one]
    exact heq ▸ hL t ht_m
  have hS_lin : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S ((sgn * lam) • S t) t := by
    intro t ht_m
    have heq : sgn • (U₁ᵀ * (lam • (U₁ * S t * V₁ᵀ)) * V₁) = (sgn * lam) • S t := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      calc U₁ᵀ * (U₁ * S t * V₁ᵀ) * V₁ = (U₁ᵀ * U₁) * S t * (V₁ᵀ * V₁) := by
            simp only [Matrix.mul_assoc]
        _ = S t := by
            rw [mem_stiefel_iff.mp hU₁, mem_stiefel_iff.mp hV₁, Matrix.one_mul,
              Matrix.mul_one]
    exact heq ▸ hS t ht_m
  have hK₁ := eq_exp_smul_of_hasDerivAt hK0 hK_lin t₁ ht₁
  have hL₁ := eq_exp_smul_of_hasDerivAt hL0 hL_lin t₁ ht₁
  have hS_end := eq_exp_smul_of_hasDerivAt hS0 hS_lin t₁ ht₁
  let eL : ℝ := Real.exp (lam * (t₁ - t₀))
  have heL_unit : IsUnit eL := Ne.isUnit (Real.exp_ne_zero _)
  have hS₀_det : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp hS₀
  have heL_S₀ : IsUnit (eL • S₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
    exact (heL_unit.pow r).mul hS₀_det
  have heL_S₀T : IsUnit (eL • S₀ᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose]
    exact (heL_unit.pow r).mul hS₀_det
  have hPU : orthProjRange U₁ = orthProjRange U₀ :=
    stiefel_colspace_eq_of_mul_isUnit hU₁ hU₀ heL_S₀
      (by rw [← hK_qr, hK₁, Matrix.mul_smul])
  have hPV : orthProjRange V₁ = orthProjRange V₀ :=
    stiefel_colspace_eq_of_mul_isUnit hV₁ hV₀ heL_S₀T
      (by rw [← hL_qr, hL₁, Matrix.mul_smul])
  rw [hS₁, hS_end, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.transpose_mul]
  calc U₁ * ((U₁ᵀ * U₀) * S₀ * (V₀ᵀ * V₁)) * V₁ᵀ
      = (orthProjRange U₁ * U₀) * S₀ * (orthProjRange V₁ * V₀)ᵀ := by
          rw [orthProjRange_def, orthProjRange_def, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
    _ = U₀ * S₀ * V₀ᵀ := by
          rw [hPU, hPV, orthProjRange_mul_self_right hU₀, orthProjRange_mul_self_right hV₀]

/-- Closed-form output of one step of the **printed unconventional integrator** on the linear test
field $F(Y) = \lambda Y$: for $\Delta t \ge 0$, every printed step produces
$Y_1^{\mathrm{printed}}(\Delta t) = e^{-\lambda \Delta t} Y_0$. -/
theorem unconvPrinted_linear_step_eq {m n r : ℕ}
    {lam t₀ dt : ℝ} (hdt : 0 ≤ dt)
    {U₀ U₁ : Matrix (Fin m) (Fin r) ℝ} {S₀ S₁ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ V₁ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS₀ : IsUnit S₀)
    (hstep : IsUnconvPrintedStep (fun _ Y ↦ lam • Y) t₀ (t₀ + dt) U₀ S₀ V₀ U₁ S₁ V₁) :
    U₁ * S₁ * V₁ᵀ = Real.exp (-lam * dt) • (U₀ * S₀ * V₀ᵀ) := by
  rcases hstep with ⟨K, S_hat, L, S_tilde, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have h := unconv_linear_step_eq_aux (sgn := -1) (by linarith) hU₀ hV₀ hS₀
    h1 h2 h3 h4 h5 h6 h7 h8 h9
    (fun t ht ↦ by
      have heq : -U₁ᵀ * (lam • (U₁ * S t * V₁ᵀ)) * V₁ =
          (-1 : ℝ) • (U₁ᵀ * (lam • (U₁ * S t * V₁ᵀ)) * V₁) := by
        rw [neg_one_smul, Matrix.neg_mul, Matrix.neg_mul]
      exact heq ▸ h10 t ht) h11
  simpa only [neg_one_mul, add_sub_cancel_left] using h

private lemma lipschitzWith_linear_field {m n : ℕ} (lam : ℝ) :
    LipschitzWith ‖lam‖₊ (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ lam • Y) := by
  refine LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_
  simp only [dist_eq_norm, coe_nnNorm, ← smul_sub, norm_smul]
  exact le_rfl

/-- **Sign discrepancy of the printed unconventional integrator on linear matrix ODEs**: for
$1 \le r \le \min(m, n)$, $\lambda \neq 0$, $F(Y) = \lambda Y$, and any factored point
$(U_0, S_0, V_0)$ of $Y_0 = U_0 S_0 V_0^{\mathsf{T}} \in \mathcal{M}_r$:
1. The exact ODE curve $A(t) = e^{\lambda (t - t_0)} Y_0$ stays in $\mathcal{M}_r$ and satisfies
   $\dot{A}(t) = F(A(t))$ with $A(t_0) = Y_0$;
2. For every $\Delta t > 0$, a thin-QR step of `IsUnconvPrintedStep` exists, and every printed step
   yields $Y_1^{\mathrm{printed}}(\Delta t) = e^{-\lambda \Delta t} Y_0 \neq e^{\lambda \Delta t}
   Y_0 = A(t_0 + \Delta t)$;
3. For any family of printed steps $(U_1(\Delta t), S_1(\Delta t), V_1(\Delta t))$ ($\Delta t > 0$),
   the time-step difference quotient converges to $-F(Y_0) \neq P(Y_0) F(Y_0)$ as
   $\Delta t \to 0^+$. -/
theorem unconvPrinted_erratum_linear {m n r : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hrn : r ≤ n)
    {lam : ℝ} (hlam : lam ≠ 0) (t₀ : ℝ)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS₀ : IsUnit S₀) :
    let Y₀ := U₀ * S₀ * V₀ᵀ
    let F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ := fun Y ↦ lam • Y
    let A : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ Real.exp (lam * (t - t₀)) • Y₀
    (A t₀ = Y₀ ∧ (∀ t, A t ∈ matrixLowRankManifold m n r) ∧ ∀ t, HasDerivAt A (F (A t)) t) ∧
      (∀ dt > 0, (∃ U₁ S₁ V₁, IsUnconvPrintedStep (fun _ ↦ F) t₀ (t₀ + dt) U₀ S₀ V₀ U₁ S₁ V₁) ∧
        ∀ U₁ S₁ V₁, IsUnconvPrintedStep (fun _ ↦ F) t₀ (t₀ + dt) U₀ S₀ V₀ U₁ S₁ V₁ →
          U₁ * S₁ * V₁ᵀ = Real.exp (-lam * dt) • Y₀ ∧
            U₁ * S₁ * V₁ᵀ ≠ A (t₀ + dt)) ∧
      (∀ (U₁ : ℝ → Matrix (Fin m) (Fin r) ℝ) (S₁ : ℝ → Matrix (Fin r) (Fin r) ℝ)
          (V₁ : ℝ → Matrix (Fin n) (Fin r) ℝ),
        (∀ dt > 0, IsUnconvPrintedStep (fun _ ↦ F) t₀ (t₀ + dt) U₀ S₀ V₀
          (U₁ dt) (S₁ dt) (V₁ dt)) →
        Filter.Tendsto (fun dt : ℝ ↦ dt⁻¹ • (U₁ dt * S₁ dt * (V₁ dt)ᵀ - Y₀))
          (𝓝[>] 0) (𝓝 (-F Y₀)) ∧
          -F Y₀ ≠ matrixTangentProj U₀ V₀ (F Y₀)) := by
  dsimp only
  set Y₀ := U₀ * S₀ * V₀ᵀ
  have hY₀_mem : Y₀ ∈ matrixLowRankManifold m n r := ⟨U₀, S₀, V₀, hU₀, hV₀, hS₀, rfl⟩
  have hY₀_ne : Y₀ ≠ 0 := ne_zero_of_mem_matrixLowRankManifold hr hY₀_mem
  have hS₀_det : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp hS₀
  refine ⟨⟨by simp, fun t ↦ ?_, fun t ↦ ?_⟩, fun dt hdt ↦ ⟨?_, fun U₁ S₁ V₁ hst ↦ ?_⟩,
    fun U₁ S₁ V₁ hst_fam ↦ ⟨?_, ?_⟩⟩
  · refine ⟨U₀, Real.exp (lam * (t - t₀)) • S₀, V₀, hU₀, hV₀, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
      exact ((Ne.isUnit (Real.exp_ne_zero _)).pow r).mul hS₀_det
    · rw [Matrix.mul_smul, Matrix.smul_mul]
  · have hexp : HasDerivAt (fun s ↦ Real.exp (lam * (s - t₀)))
        (lam * Real.exp (lam * (t - t₀))) t := by
      have h1 := (((hasDerivAt_id' t).sub_const t₀).const_mul lam).exp
      have hd : Real.exp (lam * (t - t₀)) * (lam * 1) = lam * Real.exp (lam * (t - t₀)) := by ring
      exact hd ▸ h1
    have h2 := hexp.smul_const Y₀
    have hd2 : (lam * Real.exp (lam * (t - t₀))) • Y₀ = lam • (Real.exp (lam * (t - t₀)) • Y₀) :=
      mul_smul _ _ _
    exact hd2 ▸ h2
  · exact exists_isUnconvPrintedStep hrm hrn (lipschitzWith_linear_field lam) t₀ (t₀ + dt) U₀ S₀ V₀
  · have hout := unconvPrinted_linear_step_eq hdt.le hU₀ hV₀ hS₀ hst
    refine ⟨hout, ?_⟩
    rw [hout, add_sub_cancel_left]
    intro heq
    have hsub : (Real.exp (-lam * dt) - Real.exp (lam * dt)) • Y₀ = 0 := by
      rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp hsub with hexp_eq | hY0
    · have hinj := Real.exp_injective (sub_eq_zero.mp hexp_eq)
      have hmul0 : lam * dt = 0 := by linarith
      exact (mul_ne_zero hlam hdt.ne') hmul0
    · exact hY₀_ne hY0
  · have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x))
          (Real.exp (-lam * 0) * (-lam * 1)) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_mul (-lam)).exp)
      simpa only [mul_zero, Real.exp_zero, mul_one, one_mul] using h1
    have hsl : Filter.Tendsto (fun dt : ℝ ↦ dt⁻¹ * (Real.exp (-lam * dt) - 1))
        (𝓝[>] 0) (𝓝 (-lam)) := by
      have hne := hasDerivAt_iff_tendsto_slope_zero.mp hd_exp
      simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul] at hne
      exact hne.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have hlim := hsl.smul_const Y₀
    rw [neg_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    have hout := unconvPrinted_linear_step_eq (le_of_lt hdt) hU₀ hV₀ hS₀ (hst_fam dt hdt)
    rw [hout, ← one_smul ℝ Y₀, ← sub_smul, one_smul, smul_smul]
  · have hFY₀_tan : lam • Y₀ ∈ matrixLowRankTangent U₀ S₀ V₀ := by
      rw [mem_matrixLowRankTangent_iff]
      refine ⟨0, lam • S₀, 0, by simp, by simp, ?_⟩
      simp only [Y₀, Matrix.zero_mul, zero_add, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [(mem_matrixLowRankTangent_iff_matrixTangentProj_eq hU₀ hV₀ hS₀).mp hFY₀_tan]
    intro heq
    have h2 : (2 * lam) • Y₀ = 0 := by
      have hadd : lam • Y₀ + lam • Y₀ = 0 := by nth_rw 1 [← heq]; exact neg_add_cancel _
      rwa [← add_smul, ← two_mul] at hadd
    rcases smul_eq_zero.mp h2 with h2lam | hY0
    · exact (mul_ne_zero two_ne_zero hlam) h2lam
    · exact hY₀_ne hY0

/-- **Concrete $2 \times 2$ rank-$1$ witness for the unconventional integrator sign discrepancy**:
for $U_0 = V_0 = E_{0,0} \in \mathcal{V}_{2,1}$, $S_0 = I_1$, $Y_0 = E_{0,0} \in \mathcal{M}_1$,
and $F(Y) = Y$ ($\lambda = 1$), every printed step over $\Delta t > 0$ produces
$e^{-\Delta t} Y_0 \neq e^{\Delta t} Y_0$ and has first-order slope $-Y_0 \neq P(Y_0) Y_0$. -/
theorem unconvPrinted_erratum_witness_fin2_fin1 :
    ∃ (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ),
      U₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      V₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧ IsUnit S₀ ∧
      let Y₀ := U₀ * S₀ * V₀ᵀ
      Y₀ ∈ matrixLowRankManifold 2 2 1 ∧
      ∀ dt > 0,
        (∃ U₁ S₁ V₁, IsUnconvPrintedStep (fun _ Y ↦ Y) 0 dt U₀ S₀ V₀ U₁ S₁ V₁) ∧
        ∀ U₁ S₁ V₁, IsUnconvPrintedStep (fun _ Y ↦ Y) 0 dt U₀ S₀ V₀ U₁ S₁ V₁ →
          U₁ * S₁ * V₁ᵀ = Real.exp (-dt) • Y₀ ∧
            U₁ * S₁ * V₁ᵀ ≠ Real.exp dt • Y₀ := by
  let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.single 0 0 1
  have hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefel_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]
  have herr := unconvPrinted_erratum_linear (m := 2) (n := 2) (r := 1) le_rfl (by omega) (by omega)
    one_ne_zero 0 hU₀ hU₀ isUnit_one
  dsimp only at herr
  refine ⟨U₀, 1, U₀, hU₀, hU₀, isUnit_one, ⟨U₀, 1, U₀, hU₀, hU₀, isUnit_one, rfl⟩,
    fun dt hdt ↦ ?_⟩
  have hdt_step := herr.2.1 dt hdt
  simpa only [one_smul, zero_add, neg_one_mul, one_mul, sub_zero] using hdt_step

/-- **QR basis-choice invariance of the repaired unconventional integrator**: when $G(t, \cdot)$ is
Lipschitz on $[t_0, t_1]$ ($t_0 \le t_1$), any two repaired steps whose $K$- and $L$-step Stiefel
factors are related by $U_1' = U_1 Q_U$ and $V_1' = V_1 Q_V$ ($Q_U, Q_V \in \mathcal{V}_{r,r}$)
reconstruct the exact same matrix $U_1' S_1' (V_1')^{\mathsf{T}} = U_1 S_1 V_1^{\mathsf{T}}$. -/
theorem unconvRepaired_qr_gauge_invariant {m n r : ℕ}
    {G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hG : ∀ t ∈ Set.Icc t₀ t₁, LipschitzWith Lf (G t))
    {U₀ U₁ U₁' : Matrix (Fin m) (Fin r) ℝ} {S₀ S₁ S₁' Q_U Q_V : Matrix (Fin r) (Fin r) ℝ}
    {V₀ V₁ V₁' : Matrix (Fin n) (Fin r) ℝ}
    (hQU : Q_U ∈ Matrix.stiefelMatrixSet (Fin r) (Fin r))
    (hQV : Q_V ∈ Matrix.stiefelMatrixSet (Fin r) (Fin r))
    (hU_rel : U₁' = U₁ * Q_U) (hV_rel : V₁' = V₁ * Q_V)
    (hstep : IsUnconvRepairedStep G t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁)
    (hstep' : IsUnconvRepairedStep G t₀ t₁ U₀ S₀ V₀ U₁' S₁' V₁') :
    U₁' * S₁' * V₁'ᵀ = U₁ * S₁ * V₁ᵀ := by
  rcases hstep with ⟨_, _, _, _, S, _, _, _, _, _, _, _, _, hS0, hS, rfl⟩
  rcases hstep' with ⟨_, _, _, _, S', _, _, _, _, _, _, _, _, hS0', hS', rfl⟩
  have hQU_sym : Q_U * Q_Uᵀ = 1 := mul_transpose_eq_one_of_mem_stiefel hQU
  have hQV_sym : Q_V * Q_Vᵀ = 1 := mul_transpose_eq_one_of_mem_stiefel hQV
  have hS_rot_init : S' t₀ = Q_Uᵀ * S t₀ * Q_V := by
    rw [hS0', hS0, hU_rel, hV_rel]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hS_rot_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ Q_Uᵀ * S s * Q_V)
        (U₁'ᵀ * G t (U₁' * (Q_Uᵀ * S t * Q_V) * V₁'ᵀ) * V₁') t := by
    intro t ht_m
    have h1 := hasDerivAt_matrix_mul_const Q_V (hasDerivAt_matrix_const_mul Q_Uᵀ (hS t ht_m))
    have harg : U₁' * (Q_Uᵀ * S t * Q_V) * V₁'ᵀ = U₁ * S t * V₁ᵀ := by
      rw [hU_rel, hV_rel, Matrix.transpose_mul]
      calc (U₁ * Q_U) * (Q_Uᵀ * S t * Q_V) * (Q_Vᵀ * V₁ᵀ)
          = U₁ * (Q_U * Q_Uᵀ) * S t * (Q_V * Q_Vᵀ) * V₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = U₁ * S t * V₁ᵀ := by rw [hQU_sym, hQV_sym, Matrix.mul_one, Matrix.mul_one]
    have hrhs : Q_Uᵀ * (U₁ᵀ * G t (U₁ * S t * V₁ᵀ) * V₁) * Q_V =
        U₁'ᵀ * G t (U₁' * (Q_Uᵀ * S t * Q_V) * V₁'ᵀ) * V₁' := by
      rw [harg, hU_rel, hV_rel, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    exact hrhs ▸ h1
  have hS_eq : S' t₁ = Q_Uᵀ * S t₁ * Q_V := by
    refine eq_of_hasDerivAt_sub_le
      (L := (Lf : ℝ) * ‖U₁'ᵀ‖ * ‖U₁'‖ * ‖V₁'ᵀ‖ * ‖V₁'‖) hS' hS_rot_deriv hS_rot_init
      (fun t ht_m ↦ ?_) t₁ ⟨ht, le_rfl⟩
    simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, one_smul] using
      (lipschitzWith_sStep (hG t ht_m) 1 (by norm_num) U₁' V₁').dist_le_mul (S' t)
        (Q_Uᵀ * S t * Q_V)
  rw [hS_eq, hU_rel, hV_rel, Matrix.transpose_mul]
  calc (U₁ * Q_U) * (Q_Uᵀ * S t₁ * Q_V) * (Q_Vᵀ * V₁ᵀ)
      = U₁ * (Q_U * Q_Uᵀ) * S t₁ * (Q_V * Q_Vᵀ) * V₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = U₁ * S t₁ * V₁ᵀ := by rw [hQU_sym, hQV_sym, Matrix.mul_one, Matrix.mul_one]

/-- **Exact exponential reproduction of the repaired unconventional integrator** on
$F(Y) = \lambda Y$: for $\Delta t \ge 0$, every repaired step yields
$Y_1^{\mathrm{repaired}}(\Delta t) = e^{\lambda \Delta t} Y_0$. -/
theorem unconvRepaired_linear_step_eq {m n r : ℕ}
    {lam t₀ dt : ℝ} (hdt : 0 ≤ dt)
    {U₀ U₁ : Matrix (Fin m) (Fin r) ℝ} {S₀ S₁ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ V₁ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS₀ : IsUnit S₀)
    (hstep : IsUnconvRepairedStep (fun _ Y ↦ lam • Y) t₀ (t₀ + dt) U₀ S₀ V₀ U₁ S₁ V₁) :
    U₁ * S₁ * V₁ᵀ = Real.exp (lam * dt) • (U₀ * S₀ * V₀ᵀ) := by
  rcases hstep with ⟨K, S_hat, L, S_tilde, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have h := unconv_linear_step_eq_aux (sgn := 1) (by linarith) hU₀ hV₀ hS₀
    h1 h2 h3 h4 h5 h6 h7 h8 h9
    (fun t ht ↦ by
      have heq : U₁ᵀ * (lam • (U₁ * S t * V₁ᵀ)) * V₁ =
          (1 : ℝ) • (U₁ᵀ * (lam • (U₁ * S t * V₁ᵀ)) * V₁) := (one_smul _ _).symm
      exact heq ▸ h10 t ht) h11
  simpa only [one_mul, add_sub_cancel_left] using h

private lemma unconvRepaired_init_sq_bound {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {t₀ CK1 CK2 CL1 CL2 : ℝ}
    (hCK1 : 0 ≤ CK1) (hCL1 : 0 ≤ CL1)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS₀ : IsUnit S₀)
    {U₁ : ℝ → Matrix (Fin m) (Fin r) ℝ} {V₁ : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → ℝ → Matrix (Fin m) (Fin r) ℝ} {L : ℝ → ℝ → Matrix (Fin n) (Fin r) ℝ}
    {S : ℝ → ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hU₁ : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, U₁ dt ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₁ : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, V₁ dt ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hK_qr : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ∃ S_hat, K dt (t₀ + dt) = U₁ dt * S_hat)
    (hL_qr : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, ∃ S_tilde, L dt (t₀ + dt) = V₁ dt * S_tilde)
    (hS0 : ∀ dt ∈ Set.Ioc (0 : ℝ) 1, S dt t₀ = ((U₁ dt)ᵀ * U₀) * S₀ * ((V₁ dt)ᵀ * V₀)ᵀ)
    (hK_tay : ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      ‖K dt (t₀ + dt) - U₀ * S₀‖ ≤ CK1 * dt ∧
        ‖K dt (t₀ + dt) - U₀ * S₀ - dt • (F (U₀ * S₀ * V₀ᵀ) * V₀)‖ ≤ CK2 * dt ^ 2)
    (hL_tay : ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      ‖L dt (t₀ + dt) - V₀ * S₀ᵀ‖ ≤ CL1 * dt ∧
        ‖L dt (t₀ + dt) - V₀ * S₀ᵀ - dt • ((F (U₀ * S₀ * V₀ᵀ))ᵀ * U₀)‖ ≤ CL2 * dt ^ 2) :
    let Y₀ := U₀ * S₀ * V₀ᵀ
    let sr := Real.sqrt r
    let cU := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * ‖S₀⁻¹‖
    let cV := (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r) * ‖(S₀ᵀ)⁻¹‖
    let CPU := 2 * sr * cU * CK1
    let CPV := 2 * sr * cV * CL1
    let CS0 := (cU * CK1) * ‖S₀‖ * sr + sr * ‖S₀‖ * (cV * CL1) +
      (cU * CK1) * ‖S₀‖ * (cV * CL1)
    let C_init := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * CK2 * sr + CPU * ‖F Y₀‖ * r +
      sr * CL2 * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r) + r * ‖F Y₀‖ * CPV +
      (cU * CK1) * ‖S₀‖ * (cV * CL1)
    (∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      ‖orthProjRange (U₁ dt) - orthProjRange U₀‖ ≤ CPU * dt ∧
        ‖orthProjRange (V₁ dt) - orthProjRange V₀‖ ≤ CPV * dt ∧
        ‖U₁ dt * S dt t₀ * (V₁ dt)ᵀ - Y₀‖ ≤ CS0 * dt ∧
        ‖U₁ dt * S dt t₀ * (V₁ dt)ᵀ - Y₀ -
          dt • (orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
            orthProjRange U₀ * F Y₀ * orthProjCompl V₀)‖ ≤ C_init * dt ^ 2) := by
  dsimp only
  set Y₀ := U₀ * S₀ * V₀ᵀ
  set sr := Real.sqrt r
  set cU := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * ‖S₀⁻¹‖
  set cV := (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r) * ‖(S₀ᵀ)⁻¹‖
  set CPU := 2 * sr * cU * CK1
  set CPV := 2 * sr * cV * CL1
  have hU₀_norm : ‖U₀‖ = sr := frobenius_norm_of_mem_stiefel hU₀
  have hV₀_norm : ‖V₀‖ = sr := frobenius_norm_of_mem_stiefel hV₀
  have hV₀T_norm : ‖V₀ᵀ‖ = sr := (Matrix.frobenius_norm_transpose V₀).trans hV₀_norm
  have hPU₀_le : ‖orthProjRange U₀‖ ≤ (r : ℝ) := norm_orthProjRange_le hU₀
  have hPV₀_le : ‖orthProjRange V₀‖ ≤ (r : ℝ) := norm_orthProjRange_le hV₀
  have hS₀T : IsUnit S₀ᵀ :=
    (Matrix.isUnit_iff_isUnit_det S₀ᵀ).mpr
      (by simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det S₀).mp hS₀)
  intro dt hdt
  have hdt0 : 0 ≤ dt := hdt.1.le
  have hdt1 : dt ≤ 1 := hdt.2
  obtain ⟨S_hat, hK_fac⟩ := hK_qr dt hdt
  obtain ⟨S_tilde, hL_fac⟩ := hL_qr dt hdt
  obtain ⟨hU_id, hEU_norm, hPU_diff0⟩ := stiefel_proj_perturbation_le hU₀ (hU₁ dt hdt) hS₀ hK_fac
  obtain ⟨hV_id0, hEV_norm, hPV_diff0⟩ := stiefel_proj_perturbation_le hV₀ (hV₁ dt hdt) hS₀T hL_fac
  have hEU : ‖orthProjCompl (U₁ dt) * U₀‖ ≤ (cU * CK1) * dt := by
    refine hEU_norm.trans ?_
    rw [show (cU * CK1) * dt = cU * (CK1 * dt) by ring]
    exact mul_le_mul_of_nonneg_left (hK_tay dt hdt).1 (by positivity)
  have hPU_diff : ‖orthProjRange (U₁ dt) - orthProjRange U₀‖ ≤ CPU * dt := by
    refine hPU_diff0.trans ?_
    rw [show CPU * dt = (2 * sr * cU) * (CK1 * dt) by dsimp only [CPU]; ring]
    exact mul_le_mul_of_nonneg_left (hK_tay dt hdt).1 (by positivity)
  have hEV : ‖orthProjCompl (V₁ dt) * V₀‖ ≤ (cV * CL1) * dt := by
    refine hEV_norm.trans ?_
    rw [show (cV * CL1) * dt = cV * (CL1 * dt) by ring]
    exact mul_le_mul_of_nonneg_left (hL_tay dt hdt).1 (by positivity)
  have hPV_diff : ‖orthProjRange (V₁ dt) - orthProjRange V₀‖ ≤ CPV * dt := by
    refine hPV_diff0.trans ?_
    rw [show CPV * dt = (2 * sr * cV) * (CL1 * dt) by dsimp only [CPV]; ring]
    exact mul_le_mul_of_nonneg_left (hL_tay dt hdt).1 (by positivity)
  have hYS_alg : U₁ dt * S dt t₀ * (V₁ dt)ᵀ =
      (U₀ - orthProjCompl (U₁ dt) * U₀) * S₀ * (V₀ᵀ - (orthProjCompl (V₁ dt) * V₀)ᵀ) := by
    rw [hS0 dt hdt, orthProjCompl_def, orthProjCompl_def]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, sub_sub_cancel, Matrix.mul_assoc]
  let EU := orthProjCompl (U₁ dt) * U₀
  let EV := orthProjCompl (V₁ dt) * V₀
  have hYS_lin : ‖U₁ dt * S dt t₀ * (V₁ dt)ᵀ - Y₀‖ ≤
      ((cU * CK1) * ‖S₀‖ * sr + sr * ‖S₀‖ * (cV * CL1) + (cU * CK1) * ‖S₀‖ * (cV * CL1)) * dt := by
    have hexp : U₁ dt * S dt t₀ * (V₁ dt)ᵀ - Y₀ =
        -(EU * S₀ * V₀ᵀ) - U₀ * S₀ * EVᵀ + EU * S₀ * EVᵀ := by
      rw [hYS_alg]; dsimp only [EU, EV, Y₀]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    have hEV_1 : ‖EVᵀ‖ ≤ cV * CL1 := by
      rw [Matrix.frobenius_norm_transpose]
      exact hEV.trans (mul_le_of_le_one_right (by positivity) hdt1)
    have hb1 : ‖-(EU * S₀ * V₀ᵀ)‖ ≤ ((cU * CK1) * ‖S₀‖ * sr) * dt := by
      rw [norm_neg]
      calc ‖EU * S₀ * V₀ᵀ‖ ≤ (‖EU‖ * ‖S₀‖) * ‖V₀ᵀ‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (((cU * CK1) * dt) * ‖S₀‖) * sr := by rw [hV₀T_norm]; gcongr
        _ = ((cU * CK1) * ‖S₀‖ * sr) * dt := by ring
    have hb2 : ‖U₀ * S₀ * EVᵀ‖ ≤ (sr * ‖S₀‖ * (cV * CL1)) * dt := by
      calc ‖U₀ * S₀ * EVᵀ‖ ≤ (‖U₀‖ * ‖S₀‖) * ‖EVᵀ‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (sr * ‖S₀‖) * ((cV * CL1) * dt) := by
            rw [hU₀_norm, Matrix.frobenius_norm_transpose]; gcongr
        _ = (sr * ‖S₀‖ * (cV * CL1)) * dt := by ring
    have hb3 : ‖EU * S₀ * EVᵀ‖ ≤ ((cU * CK1) * ‖S₀‖ * (cV * CL1)) * dt := by
      calc ‖EU * S₀ * EVᵀ‖ ≤ (‖EU‖ * ‖S₀‖) * ‖EVᵀ‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (((cU * CK1) * dt) * ‖S₀‖) * (cV * CL1) := by gcongr
        _ = ((cU * CK1) * ‖S₀‖ * (cV * CL1)) * dt := by ring
    rw [hexp]
    have htri : ‖-(EU * S₀ * V₀ᵀ) - U₀ * S₀ * EVᵀ + EU * S₀ * EVᵀ‖ ≤
        ‖-(EU * S₀ * V₀ᵀ)‖ + ‖U₀ * S₀ * EVᵀ‖ + ‖EU * S₀ * EVᵀ‖ := by
      linarith [norm_add_le (-(EU * S₀ * V₀ᵀ) - U₀ * S₀ * EVᵀ) (EU * S₀ * EVᵀ),
        norm_sub_le (-(EU * S₀ * V₀ᵀ)) (U₀ * S₀ * EVᵀ)]
    linarith
  refine ⟨hPU_diff, hPV_diff, hYS_lin, ?_⟩
  let rU1 := orthProjCompl (U₁ dt) * (K dt (t₀ + dt) - U₀ * S₀ - dt • (F Y₀ * V₀)) * V₀ᵀ
  let rU2 := -(dt • ((orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀))
  let rV1 := U₀ * (L dt (t₀ + dt) - V₀ * S₀ᵀ - dt • ((F Y₀)ᵀ * U₀))ᵀ * orthProjCompl (V₁ dt)
  let rV2 := -(dt • (orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀)))
  let rUV := EU * S₀ * EVᵀ
  have hsplit_init : U₁ dt * S dt t₀ * (V₁ dt)ᵀ - Y₀ -
      dt • (orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
        orthProjRange U₀ * F Y₀ * orthProjCompl V₀) = rU1 + rU2 + rV1 + rV2 + rUV := by
    rw [hYS_alg]
    have hV_id : S₀ * EVᵀ = -((L dt (t₀ + dt) - V₀ * S₀ᵀ)ᵀ * orthProjCompl (V₁ dt)) := by
      have h := congrArg Matrix.transpose hV_id0
      simpa only [EV, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
        (isSymm_orthProjCompl (V₁ dt)).eq, Matrix.mul_assoc] using h
    have hexp1 : (U₀ - EU) * S₀ * (V₀ᵀ - EVᵀ) - Y₀ =
        -((EU * S₀) * V₀ᵀ) - U₀ * (S₀ * EVᵀ) + EU * S₀ * EVᵀ := by
      dsimp only [Y₀]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have hsplit_U : orthProjCompl (U₁ dt) * (K dt (t₀ + dt) - U₀ * S₀) * V₀ᵀ =
        rU1 + dt • (orthProjCompl (U₁ dt) * F Y₀ * orthProjRange V₀) := by
      dsimp only [rU1]; rw [orthProjRange_def]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      abel
    have hsplit_V : U₀ * ((L dt (t₀ + dt) - V₀ * S₀ᵀ)ᵀ * orthProjCompl (V₁ dt)) =
        rV1 + dt • (orthProjRange U₀ * F Y₀ * orthProjCompl (V₁ dt)) := by
      dsimp only [rV1]; rw [orthProjRange_def]
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
      abel
    have hswapU : orthProjCompl (U₁ dt) * F Y₀ * orthProjRange V₀ =
        orthProjCompl U₀ * F Y₀ * orthProjRange V₀ -
          (orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀ := by
      simp only [orthProjCompl_def, orthProjRange_def, Matrix.sub_mul, Matrix.one_mul]
      abel
    have hswapV : orthProjRange U₀ * F Y₀ * orthProjCompl (V₁ dt) =
        orthProjRange U₀ * F Y₀ * orthProjCompl V₀ -
          orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀) := by
      simp only [orthProjCompl_def, orthProjRange_def, Matrix.mul_sub, Matrix.mul_one]
      abel
    change (U₀ - EU) * S₀ * (V₀ᵀ - EVᵀ) - Y₀ -
        dt • (orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
          orthProjRange U₀ * F Y₀ * orthProjCompl V₀) =
      rU1 + rU2 + rV1 + rV2 + rUV
    rw [hexp1, show EU * S₀ = -(orthProjCompl (U₁ dt) * (K dt (t₀ + dt) - U₀ * S₀)) from hU_id,
      hV_id, Matrix.neg_mul, neg_neg, Matrix.mul_neg, sub_neg_eq_add,
      show -(orthProjCompl (U₁ dt) * (K dt (t₀ + dt) - U₀ * S₀)) * EVᵀ = rUV from by
        dsimp only [rUV]; rw [← hU_id],
      hsplit_U, hsplit_V, hswapU, hswapV]
    dsimp only [rU2, rV2]
    rw [smul_add, smul_sub, smul_sub]
    abel
  rw [hsplit_init]
  have hrU1 : ‖rU1‖ ≤ ((‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * CK2 * sr) * dt ^ 2 := by
    dsimp only [rU1]
    have hK_nn : 0 ≤ (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * (CK2 * dt ^ 2) :=
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
        (mul_le_mul (norm_orthProjCompl_le (hU₁ dt hdt)) (hK_tay dt hdt).2
          (norm_nonneg _) (by positivity))
    calc ‖orthProjCompl (U₁ dt) * (K dt (t₀ + dt) - U₀ * S₀ - dt • (F Y₀ * V₀)) * V₀ᵀ‖
        ≤ (‖orthProjCompl (U₁ dt)‖ * ‖K dt (t₀ + dt) - U₀ * S₀ - dt • (F Y₀ * V₀)‖) * ‖V₀ᵀ‖ :=
          (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ ≤ ((‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * (CK2 * dt ^ 2)) * sr := by
          rw [hV₀T_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (norm_orthProjCompl_le (hU₁ dt hdt)) (hK_tay dt hdt).2
              (norm_nonneg _) (by positivity))
            (Real.sqrt_nonneg _)
      _ = ((‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * CK2 * sr) * dt ^ 2 := by ring
  have hrU2 : ‖rU2‖ ≤ (CPU * ‖F Y₀‖ * r) * dt ^ 2 := by
    dsimp only [rU2]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hdt0]
    have hp : ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀‖ ≤
        (CPU * dt) * ‖F Y₀‖ * r := by
      calc ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀‖
          ≤ (‖orthProjRange (U₁ dt) - orthProjRange U₀‖ * ‖F Y₀‖) * ‖orthProjRange V₀‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (CPU * dt) * ‖F Y₀‖ * r := by gcongr
    calc dt * ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀‖
        ≤ dt * ((CPU * dt) * ‖F Y₀‖ * r) := mul_le_mul_of_nonneg_left hp hdt0
      _ = (CPU * ‖F Y₀‖ * r) * dt ^ 2 := by ring
  have hrV1 : ‖rV1‖ ≤ (sr * CL2 * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r)) * dt ^ 2 := by
    dsimp only [rV1]
    have hL_nn : 0 ≤ sr * (CL2 * dt ^ 2) :=
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hL_tay dt hdt).2 (Real.sqrt_nonneg _))
    calc ‖U₀ * (L dt (t₀ + dt) - V₀ * S₀ᵀ - dt • ((F Y₀)ᵀ * U₀))ᵀ * orthProjCompl (V₁ dt)‖
        ≤ (‖U₀‖ * ‖(L dt (t₀ + dt) - V₀ * S₀ᵀ - dt • ((F Y₀)ᵀ * U₀))ᵀ‖) *
            ‖orthProjCompl (V₁ dt)‖ :=
          (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ ≤ (sr * (CL2 * dt ^ 2)) * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r) := by
          rw [hU₀_norm, Matrix.frobenius_norm_transpose]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hL_tay dt hdt).2 (Real.sqrt_nonneg _))
            (norm_orthProjCompl_le (hV₁ dt hdt)) (norm_nonneg _) hL_nn
      _ = (sr * CL2 * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r)) * dt ^ 2 := by ring
  have hrV2 : ‖rV2‖ ≤ (r * ‖F Y₀‖ * CPV) * dt ^ 2 := by
    dsimp only [rV2]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hdt0]
    have hp : ‖orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀)‖ ≤
        r * ‖F Y₀‖ * (CPV * dt) := by
      calc ‖orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀)‖
          ≤ (‖orthProjRange U₀‖ * ‖F Y₀‖) * ‖orthProjRange (V₁ dt) - orthProjRange V₀‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (r * ‖F Y₀‖) * (CPV * dt) := by gcongr
        _ = r * ‖F Y₀‖ * (CPV * dt) := by ring
    calc dt * ‖orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀)‖
        ≤ dt * (r * ‖F Y₀‖ * (CPV * dt)) := mul_le_mul_of_nonneg_left hp hdt0
      _ = (r * ‖F Y₀‖ * CPV) * dt ^ 2 := by ring
  have hrUV : ‖rUV‖ ≤ ((cU * CK1) * ‖S₀‖ * (cV * CL1)) * dt ^ 2 := by
    dsimp only [rUV]
    calc ‖EU * S₀ * EVᵀ‖ ≤ (‖EU‖ * ‖S₀‖) * ‖EVᵀ‖ :=
          (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ ≤ (((cU * CK1) * dt) * ‖S₀‖) * ((cV * CL1) * dt) := by
          rw [Matrix.frobenius_norm_transpose]; gcongr
      _ = ((cU * CK1) * ‖S₀‖ * (cV * CL1)) * dt ^ 2 := by ring
  have htri : ‖rU1 + rU2 + rV1 + rV2 + rUV‖ ≤
      ‖rU1‖ + ‖rU2‖ + ‖rV1‖ + ‖rV2‖ + ‖rUV‖ := by
    linarith [norm_add_le (rU1 + rU2 + rV1 + rV2) rUV,
      norm_add_le (rU1 + rU2 + rV1) rV2, norm_add_le (rU1 + rU2) rV1, norm_add_le rU1 rU2]
  linarith

/-- **First-order consistency of the repaired unconventional integrator**: for a Lipschitz
autonomous vector field $F$ and $(U_0, S_0, V_0)$ with $U_0 \in \mathcal{V}_{m,r}$,
$V_0 \in \mathcal{V}_{n,r}$, and nonsingular $S_0$, any family of repaired steps
$(U_1(\Delta t), S_1(\Delta t), V_1(\Delta t))$ ($\Delta t > 0$) satisfies
$(\Delta t)^{-1} (Y_1^{\mathrm{repaired}}(\Delta t) - Y_0) \to P(Y_0) F(Y_0)$ as
$\Delta t \to 0^+$. -/
theorem unconvRepaired_first_order_consistent {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (t₀ : ℝ)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS₀ : IsUnit S₀)
    {U₁ : ℝ → Matrix (Fin m) (Fin r) ℝ} {S₁ : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {V₁ : ℝ → Matrix (Fin n) (Fin r) ℝ}
    (hstep : ∀ dt > 0, IsUnconvRepairedStep (fun _ ↦ F) t₀ (t₀ + dt) U₀ S₀ V₀
      (U₁ dt) (S₁ dt) (V₁ dt)) :
    let Y₀ := U₀ * S₀ * V₀ᵀ
    Filter.Tendsto (fun dt : ℝ ↦ dt⁻¹ • (U₁ dt * S₁ dt * (V₁ dt)ᵀ - Y₀))
      (𝓝[>] 0) (𝓝 (matrixTangentProj U₀ V₀ (F Y₀))) := by
  dsimp only
  set Y₀ := U₀ * S₀ * V₀ᵀ
  classical
  have hex : ∀ dt : ℝ, ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
      (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
      (S : ℝ → Matrix (Fin r) (Fin r) ℝ),
      dt > 0 →
        K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + dt), HasDerivAt K (F (K t * V₀ᵀ) * V₀) t) ∧
        U₁ dt ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K (t₀ + dt) = U₁ dt * S_hat ∧
        L t₀ = V₀ * S₀ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + dt), HasDerivAt L ((F (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
        V₁ dt ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L (t₀ + dt) = V₁ dt * S_tilde ∧
        S t₀ = ((U₁ dt)ᵀ * U₀) * S₀ * ((V₁ dt)ᵀ * V₀)ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + dt),
          HasDerivAt S ((U₁ dt)ᵀ * F (U₁ dt * S t * (V₁ dt)ᵀ) * V₁ dt) t) ∧
        S₁ dt = S (t₀ + dt) := by
    intro dt
    by_cases hdt : dt > 0
    · obtain ⟨K, S_hat, L, S_tilde, S, h⟩ := hstep dt hdt
      exact ⟨K, S_hat, L, S_tilde, S, fun _ ↦ h⟩
    · exact ⟨fun _ ↦ 0, 0, fun _ ↦ 0, 0, fun _ ↦ 0, fun h ↦ absurd h hdt⟩
  choose K S_hat L S_tilde S hspec using hex
  set sr := Real.sqrt r
  have hF_lip : ∀ A B, ‖F A - F B‖ ≤ (Lf : ℝ) * ‖A - B‖ := fun A B ↦ by
    simpa only [dist_eq_norm] using hF.dist_le_mul A B
  have hU₀_norm : ‖U₀‖ = sr := frobenius_norm_of_mem_stiefel hU₀
  have hV₀_norm : ‖V₀‖ = sr := frobenius_norm_of_mem_stiefel hV₀
  have hV₀T_norm : ‖V₀ᵀ‖ = sr := (Matrix.frobenius_norm_transpose V₀).trans hV₀_norm
  obtain ⟨CK1, hCK1, CK2, _, hK_tay⟩ := ode_family_taylor_one
    (v := fun _ X ↦ F (X * V₀ᵀ) * V₀) (γ := K) (x₀ := U₀ * S₀) (t₀ := t₀)
    (L := (Lf : ℝ) * sr * sr) (M₀ := ‖F Y₀‖ * sr) (C₀ := 0)
    (by positivity) (by positivity) le_rfl
    (fun _ _ X₁ X₂ ↦ by
      have h := (lipschitzWith_kStep hF V₀).dist_le_mul X₁ X₂
      simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, hV₀_norm, hV₀T_norm] using h)
    (fun _ _ ↦ (Matrix.frobenius_norm_mul (F Y₀) V₀).trans (by rw [hV₀_norm]))
    (fun dt hdt ↦ by simp [(hspec dt hdt.1).1])
    (fun dt hdt ↦ (hspec dt hdt.1).2.1)
  obtain ⟨CL1, hCL1, CL2, _, hL_tay⟩ := ode_family_taylor_one
    (v := fun _ X ↦ (F (U₀ * Xᵀ))ᵀ * U₀) (γ := L) (x₀ := V₀ * S₀ᵀ) (t₀ := t₀)
    (L := (Lf : ℝ) * sr * sr) (M₀ := ‖F Y₀‖ * sr) (C₀ := 0)
    (by positivity) (by positivity) le_rfl
    (fun _ _ X₁ X₂ ↦ by
      have h := (lipschitzWith_lStep hF U₀).dist_le_mul X₁ X₂
      simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, hU₀_norm] using h)
    (fun _ _ ↦ by
      have hy : U₀ * (V₀ * S₀ᵀ)ᵀ = Y₀ := by simp [Y₀, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hy]
      calc ‖(F Y₀)ᵀ * U₀‖ ≤ ‖(F Y₀)ᵀ‖ * ‖U₀‖ := Matrix.frobenius_norm_mul _ _
        _ = ‖F Y₀‖ * sr := by rw [Matrix.frobenius_norm_transpose, hU₀_norm])
    (fun dt hdt ↦ by simp [(hspec dt hdt.1).2.2.2.2.1])
    (fun dt hdt ↦ (hspec dt hdt.1).2.2.2.2.2.1)
  have hK_tay' : ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      ‖K dt (t₀ + dt) - U₀ * S₀‖ ≤ CK1 * dt ∧
        ‖K dt (t₀ + dt) - U₀ * S₀ - dt • (F Y₀ * V₀)‖ ≤ CK2 * dt ^ 2 := by
    intro dt hdt
    simpa only [(hspec dt hdt.1).1, show U₀ * S₀ * V₀ᵀ = Y₀ from rfl] using hK_tay dt hdt
  have hL_tay' : ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      ‖L dt (t₀ + dt) - V₀ * S₀ᵀ‖ ≤ CL1 * dt ∧
        ‖L dt (t₀ + dt) - V₀ * S₀ᵀ - dt • ((F Y₀)ᵀ * U₀)‖ ≤ CL2 * dt ^ 2 := by
    intro dt hdt
    have hy : U₀ * (V₀ * S₀ᵀ)ᵀ = Y₀ := by simp [Y₀, Matrix.transpose_mul, Matrix.mul_assoc]
    simpa only [(hspec dt hdt.1).2.2.2.2.1, hy] using hL_tay dt hdt
  have hinit_all := unconvRepaired_init_sq_bound (F := F) (t₀ := t₀)
    hCK1 hCL1 hU₀ hV₀ hS₀
    (fun dt hdt ↦ (hspec dt hdt.1).2.2.1) (fun dt hdt ↦ (hspec dt hdt.1).2.2.2.2.2.2.1)
    (fun dt hdt ↦ ⟨S_hat dt, (hspec dt hdt.1).2.2.2.1⟩)
    (fun dt hdt ↦ ⟨S_tilde dt, (hspec dt hdt.1).2.2.2.2.2.2.2.1⟩)
    (fun dt hdt ↦ (hspec dt hdt.1).2.2.2.2.2.2.2.2.1) hK_tay' hL_tay'
  dsimp only at hinit_all
  let cU := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * ‖S₀⁻¹‖
  let cV := (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r) * ‖(S₀ᵀ)⁻¹‖
  let CPU := 2 * sr * cU * CK1
  let CPV := 2 * sr * cV * CL1
  let CS0 := (cU * CK1) * ‖S₀‖ * sr + sr * ‖S₀‖ * (cV * CL1) +
    (cU * CK1) * ‖S₀‖ * (cV * CL1)
  let C_init := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * CK2 * sr + CPU * ‖F Y₀‖ * r +
    sr * CL2 * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + r) + r * ‖F Y₀‖ * CPV +
    (cU * CK1) * ‖S₀‖ * (cV * CL1)
  let Y_S : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ := fun dt t ↦ U₁ dt * S dt t * (V₁ dt)ᵀ
  have hCS0_nn : 0 ≤ CS0 := by
    have h1 := (hinit_all 1 ⟨zero_lt_one, le_rfl⟩).2.2.1
    linarith [norm_nonneg (U₁ 1 * S 1 t₀ * (V₁ 1)ᵀ - Y₀)]
  obtain ⟨_, _, CS2, _, hYS_tay⟩ := ode_family_taylor_one
    (v := fun dt Y ↦ orthProjRange (U₁ dt) * F Y * orthProjRange (V₁ dt))
    (γ := Y_S) (x₀ := Y₀) (t₀ := t₀)
    (L := r * (Lf : ℝ) * r) (M₀ := r * ‖F Y₀‖ * r) (C₀ := CS0)
    (by positivity) (by positivity) hCS0_nn
    (fun dt hdt X₁ X₂ ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _, _, _, hV₁, _⟩
      have hPU₁ := norm_orthProjRange_le hU₁
      have hPV₁ := norm_orthProjRange_le hV₁
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      calc ‖orthProjRange (U₁ dt) * (F X₁ - F X₂) * orthProjRange (V₁ dt)‖
          ≤ (‖orthProjRange (U₁ dt)‖ * ‖F X₁ - F X₂‖) * ‖orthProjRange (V₁ dt)‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (r * ((Lf : ℝ) * ‖X₁ - X₂‖)) * r := by gcongr; exact hF_lip X₁ X₂
        _ = (r * (Lf : ℝ) * r) * ‖X₁ - X₂‖ := by ring)
    (fun dt hdt ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _, _, _, hV₁, _⟩
      have hPU₁ := norm_orthProjRange_le hU₁
      have hPV₁ := norm_orthProjRange_le hV₁
      calc ‖orthProjRange (U₁ dt) * F Y₀ * orthProjRange (V₁ dt)‖
          ≤ (‖orthProjRange (U₁ dt)‖ * ‖F Y₀‖) * ‖orthProjRange (V₁ dt)‖ :=
            (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (r * ‖F Y₀‖) * r := by gcongr
        _ = r * ‖F Y₀‖ * r := by ring)
    (fun dt hdt ↦ (hinit_all dt hdt).2.2.1)
    (fun dt hdt t ht ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, _, _, _, _, _, _, _, hS, _⟩
      have h1 := hasDerivAt_matrix_mul_const (V₁ dt)ᵀ
        (hasDerivAt_matrix_const_mul (U₁ dt) (hS t ht))
      have hrhs : U₁ dt * ((U₁ dt)ᵀ * F (Y_S dt t) * V₁ dt) * (V₁ dt)ᵀ =
          orthProjRange (U₁ dt) * F (Y_S dt t) * orthProjRange (V₁ dt) := by
        rw [orthProjRange_def, orthProjRange_def]; simp only [Matrix.mul_assoc]
      exact hrhs ▸ h1)
  let C_S := CS2 + CPU * ‖F Y₀‖ * r + r * ‖F Y₀‖ * CPV
  refine tendsto_slope_of_sq_bound (C := C_init + C_S) fun dt hdt ↦ ?_
  have hdt0 : 0 ≤ dt := hdt.1.le
  obtain ⟨hPU_diff, hPV_diff, _, h_init_sq⟩ := hinit_all dt hdt
  have hPU₀_le : ‖orthProjRange U₀‖ ≤ (r : ℝ) := norm_orthProjRange_le hU₀
  have hPV₁_le : ‖orthProjRange (V₁ dt)‖ ≤ (r : ℝ) :=
    norm_orthProjRange_le (hspec dt hdt.1).2.2.2.2.2.2.1
  have h_S_sq : ‖Y_S dt (t₀ + dt) - Y_S dt t₀ -
      dt • (orthProjRange U₀ * F Y₀ * orthProjRange V₀)‖ ≤ C_S * dt ^ 2 := by
    let s1 := Y_S dt (t₀ + dt) - Y_S dt t₀ -
      dt • (orthProjRange (U₁ dt) * F Y₀ * orthProjRange (V₁ dt))
    let s2 := dt • ((orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange (V₁ dt))
    let s3 := dt • (orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀))
    have hsplit_S : Y_S dt (t₀ + dt) - Y_S dt t₀ -
        dt • (orthProjRange U₀ * F Y₀ * orthProjRange V₀) = s1 + s2 + s3 := by
      dsimp only [s1, s2, s3]; simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub]; abel
    rw [hsplit_S]
    have hs1 := (hYS_tay dt hdt).2
    have hs2 : ‖s2‖ ≤ (CPU * ‖F Y₀‖ * r) * dt ^ 2 := by
      dsimp only [s2]; rw [norm_smul, Real.norm_of_nonneg hdt0]
      have hp : ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange (V₁ dt)‖ ≤
          (CPU * dt) * ‖F Y₀‖ * r := by
        calc ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange (V₁ dt)‖
            ≤ (‖orthProjRange (U₁ dt) - orthProjRange U₀‖ * ‖F Y₀‖) *
                ‖orthProjRange (V₁ dt)‖ :=
              (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
          _ ≤ (CPU * dt) * ‖F Y₀‖ * r := by gcongr
      calc dt * ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange (V₁ dt)‖
          ≤ dt * ((CPU * dt) * ‖F Y₀‖ * r) := mul_le_mul_of_nonneg_left hp hdt0
        _ = (CPU * ‖F Y₀‖ * r) * dt ^ 2 := by ring
    have hs3 : ‖s3‖ ≤ (r * ‖F Y₀‖ * CPV) * dt ^ 2 := by
      dsimp only [s3]; rw [norm_smul, Real.norm_of_nonneg hdt0]
      have hp : ‖orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀)‖ ≤
          r * ‖F Y₀‖ * (CPV * dt) := by
        calc ‖orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀)‖
            ≤ (‖orthProjRange U₀‖ * ‖F Y₀‖) * ‖orthProjRange (V₁ dt) - orthProjRange V₀‖ :=
              (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
          _ ≤ (r * ‖F Y₀‖) * (CPV * dt) := by gcongr
          _ = r * ‖F Y₀‖ * (CPV * dt) := by ring
      calc dt * ‖orthProjRange U₀ * F Y₀ * (orthProjRange (V₁ dt) - orthProjRange V₀)‖
          ≤ dt * (r * ‖F Y₀‖ * (CPV * dt)) := mul_le_mul_of_nonneg_left hp hdt0
        _ = (r * ‖F Y₀‖ * CPV) * dt ^ 2 := by ring
    have htri : ‖s1 + s2 + s3‖ ≤ ‖s1‖ + ‖s2‖ + ‖s3‖ := by
      linarith [norm_add_le (s1 + s2) s3, norm_add_le s1 s2]
    dsimp only [C_S]; linarith
  have hP_sum : (orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
      orthProjRange U₀ * F Y₀ * orthProjCompl V₀) +
      orthProjRange U₀ * F Y₀ * orthProjRange V₀ = matrixTangentProj U₀ V₀ (F Y₀) := by
    rw [matrixTangentProj_def, orthProjCompl_def, orthProjCompl_def, ← orthProjRange_def,
      ← orthProjRange_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hY_out : U₁ dt * S₁ dt * (V₁ dt)ᵀ = Y_S dt (t₀ + dt) := by
    rw [(hspec dt hdt.1).2.2.2.2.2.2.2.2.2.2]
  rw [hY_out, ← hP_sum]
  have htel : Y_S dt (t₀ + dt) - Y₀ -
      dt • ((orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
        orthProjRange U₀ * F Y₀ * orthProjCompl V₀) +
        orthProjRange U₀ * F Y₀ * orthProjRange V₀) =
      (Y_S dt t₀ - Y₀ - dt • (orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
        orthProjRange U₀ * F Y₀ * orthProjCompl V₀)) +
        (Y_S dt (t₀ + dt) - Y_S dt t₀ - dt • (orthProjRange U₀ * F Y₀ * orthProjRange V₀)) := by
    rw [smul_add]; abel
  rw [htel]
  calc ‖(Y_S dt t₀ - Y₀ - dt • (orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
          orthProjRange U₀ * F Y₀ * orthProjCompl V₀)) +
          (Y_S dt (t₀ + dt) - Y_S dt t₀ - dt • (orthProjRange U₀ * F Y₀ * orthProjRange V₀))‖
      ≤ ‖Y_S dt t₀ - Y₀ - dt • (orthProjCompl U₀ * F Y₀ * orthProjRange V₀ +
          orthProjRange U₀ * F Y₀ * orthProjCompl V₀)‖ +
          ‖Y_S dt (t₀ + dt) - Y_S dt t₀ - dt • (orthProjRange U₀ * F Y₀ * orthProjRange V₀)‖ :=
        norm_add_le _ _
    _ ≤ C_init * dt ^ 2 + C_S * dt ^ 2 := add_le_add h_init_sq h_S_sq
    _ = (C_init + C_S) * dt ^ 2 := by ring

end UnconventionalIntegrator

end Papers.arxiv_2602_06808

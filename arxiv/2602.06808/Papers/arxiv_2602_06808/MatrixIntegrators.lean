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
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Matrix Projector-Splitting Integrator (Algorithm 3)

This module formalizes thin QR factorization and the projector-splitting integrator (Algorithm 3)
from Appendix A of `arXiv:2602.06808v2`. All statements are proved in Lean under standard Lean
axioms.

## Main declarations

- Thin QR factorization `Papers.«arxiv-2602.06808».IsThinQR` and existence
  `Papers.«arxiv-2602.06808».exists_isThinQR`.
- Single-step and multi-step trajectory relations `Papers.«arxiv-2602.06808».IsProjSplitStep` and
  `Papers.«arxiv-2602.06808».IsProjSplitRollout`, with existence theorems
  `Papers.«arxiv-2602.06808».exists_isProjSplitStep` and
  `Papers.«arxiv-2602.06808».exists_isProjSplitRollout`.
- QR gauge invariance `Papers.«arxiv-2602.06808».projSplit_qr_gauge_invariant`, Lubich–Oseledets
  rank-$r$ exactness `Papers.«arxiv-2602.06808».projSplit_exact_of_rank_r`, and first-order
  consistency `Papers.«arxiv-2602.06808».projSplit_first_order_consistent`.

## Source correspondence

- `Appendix.tex`, `\label{Sec: DLR_matrix}`,
  `\label{alg: projector splitting integrator}`:
  `Papers.«arxiv-2602.06808».IsProjSplitStep`,
  `Papers.«arxiv-2602.06808».exists_isProjSplitStep`,
  `Papers.«arxiv-2602.06808».projSplit_qr_gauge_invariant`,
  `Papers.«arxiv-2602.06808».projSplit_exact_of_rank_r`,
  `Papers.«arxiv-2602.06808».projSplit_first_order_consistent`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Topology NNReal

namespace Papers.arxiv_2602_06808

section ProjectorSplittingIntegrator

/-- Thin QR factorization predicate $A = Q R$ with $Q \in \mathcal{V}_{m,r}$, upper-triangular $R$,
and nonnegative diagonal entries of $R$. -/
def IsThinQR {m r : ℕ} (A Q : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  Q ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧ A = Q * R

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsThinQR`. -/
theorem isThinQR_def {m r : ℕ} (A Q : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ) :
    IsThinQR A Q R ↔ Q ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ R.IsUpperTriangular ∧
      (∀ j, 0 ≤ R j j) ∧ A = Q * R :=
  Iff.rfl

/-- Existence of a thin QR factorization whenever $r \le m$. -/
theorem exists_isThinQR {m r : ℕ} (hrm : r ≤ m) (A : Matrix (Fin m) (Fin r) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ), IsThinQR A Q R := by
  obtain ⟨Q, R, hQ, hR_tri, hR_nn, hA, _⟩ := Matrix.exists_thin_qr_factorization hrm A
  exact ⟨Q, R, mem_stiefel_iff_isUnitaryCols.mpr hQ, hR_tri, hR_nn, hA⟩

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

/-- Single-step trajectory relation of the **projector-splitting integrator**: starting from
$(U_0, S_0, V_0)$ on $[t_0, t_1]$, integrate the $K$-step ODE, factor $K(t_1) = U_1 \hat{S}$,
integrate the backward-sign $S$-step ODE from $\hat{S}$, integrate the $L$-step ODE from
$V_0 S(t_1)^{\mathsf{T}}$, and factor $L(t_1) = V_1 S_1^{\mathsf{T}}$. -/
def IsProjSplitStep {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (L : ℝ → Matrix (Fin n) (Fin r) ℝ),
    K t₀ = U₀ * S₀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (G t (K t * V₀ᵀ) * V₀) t) ∧
    U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K t₁ = U₁ * S_hat ∧
    S t₀ = S_hat ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (-U₁ᵀ * G t (U₁ * S t * V₀ᵀ) * V₀) t) ∧
    L t₀ = V₀ * (S t₁)ᵀ ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((G t (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
    V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L t₁ = V₁ * S₁ᵀ

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsProjSplitStep`. -/
theorem isProjSplitStep_def {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin r) ℝ) :
    IsProjSplitStep G t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁ ↔
      ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
        (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (L : ℝ → Matrix (Fin n) (Fin r) ℝ),
        K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (G t (K t * V₀ᵀ) * V₀) t) ∧
        U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K t₁ = U₁ * S_hat ∧
        S t₀ = S_hat ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (-U₁ᵀ * G t (U₁ * S t * V₀ᵀ) * V₀) t) ∧
        L t₀ = V₀ * (S t₁)ᵀ ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((G t (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
        V₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L t₁ = V₁ * S₁ᵀ := Iff.rfl

/-- Multi-step rollout of `IsProjSplitStep` over $N$ uniform steps of size $\Delta t$ starting at
$t_0$. -/
def IsProjSplitRollout {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ dt : ℝ) (N : ℕ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ k < N, IsProjSplitStep G (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
    (U k) (S k) (V k) (U (k + 1)) (S (k + 1)) (V (k + 1))

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsProjSplitRollout`. -/
theorem isProjSplitRollout_def {m n r : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ dt : ℝ) (N : ℕ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin r) ℝ) :
    IsProjSplitRollout G t₀ dt N U S V ↔
      ∀ k < N, IsProjSplitStep G (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
        (U k) (S k) (V k) (U (k + 1)) (S (k + 1)) (V (k + 1)) := Iff.rfl

/-- Existence of a thin-QR single step of the projector-splitting integrator for any Lipschitz
autonomous vector field $F$ whenever $r \le m$ and $r \le n$. -/
theorem exists_isProjSplitStep {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (t₀ t₁ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    ∃ U₁ S₁ V₁, IsProjSplitStep (fun _ ↦ F) t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁ := by
  obtain ⟨K, hK0, hK⟩ := exists_autonomous_ode_on_Icc (lipschitzWith_kStep hF V₀) t₀ (U₀ * S₀)
  obtain ⟨U₁, S_hat, hU₁, _, _, hK_qr⟩ := exists_isThinQR hrm (K t₁)
  have hSlip := lipschitzWith_sStep hF (-1) (by norm_num) U₁ V₀
  obtain ⟨S, hS0, hS⟩ := exists_autonomous_ode_on_Icc hSlip t₀ S_hat
  obtain ⟨L, hL0, hL⟩ := exists_autonomous_ode_on_Icc (lipschitzWith_lStep hF U₁) t₀ (V₀ * (S t₁)ᵀ)
  obtain ⟨V₁, R_L, hV₁, _, _, hL_qr⟩ := exists_isThinQR hrn (L t₁)
  refine ⟨U₁, R_Lᵀ, V₁, K, S_hat, S, L, hK0, fun t _ ↦ hK t, hU₁, hK_qr, hS0, ?_, hL0,
    fun t _ ↦ hL t, hV₁, by rwa [Matrix.transpose_transpose]⟩
  intro t _
  have heq : (-1 : ℝ) • (U₁ᵀ * F (U₁ * S t * V₀ᵀ) * V₀) = -U₁ᵀ * F (U₁ * S t * V₀ᵀ) * V₀ := by
    rw [neg_one_smul, Matrix.neg_mul, Matrix.neg_mul]
  exact heq ▸ hS t

/-- Existence of an $N$-step rollout of the projector-splitting integrator for any Lipschitz
autonomous vector field $F$ whenever $r \le m$ and $r \le n$. -/
theorem exists_isProjSplitRollout {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (t₀ dt : ℝ) (N : ℕ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    ∃ U S V, U 0 = U₀ ∧ S 0 = S₀ ∧ V 0 = V₀ ∧
      IsProjSplitRollout (fun _ ↦ F) t₀ dt N U S V := by
  induction N with
  | zero =>
    exact ⟨fun _ ↦ U₀, fun _ ↦ S₀, fun _ ↦ V₀, rfl, rfl, rfl, fun _ hk ↦ absurd hk (by omega)⟩
  | succ N ih =>
    obtain ⟨U, S, V, hU0, hS0, hV0, hroll⟩ := ih
    obtain ⟨U₁, S₁, V₁, hstep⟩ := exists_isProjSplitStep hrm hrn hF
      (t₀ + N * dt) (t₀ + (N + 1 : ℕ) * dt) (U N) (S N) (V N)
    refine ⟨fun k ↦ if k ≤ N then U k else U₁,
      fun k ↦ if k ≤ N then S k else S₁,
      fun k ↦ if k ≤ N then V k else V₁,
      by simp [hU0], by simp [hS0], by simp [hV0], fun k hk ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | hk_eq
    · simp only [hlt.le, Nat.succ_le_of_lt hlt, ↓reduceIte]
      exact hroll k hlt
    · subst hk_eq
      simp only [le_rfl, show ¬(k + 1 ≤ k) by omega, ↓reduceIte]
      exact hstep

/-- **QR gauge invariance of the projector-splitting integrator**: when $G(t, \cdot)$ is
Lipschitz on $[t_0, t_1]$ ($t_0 \le t_1$), any two valid steps whose $K$-step orthonormal factors
are related by $U_1' = U_1 Q$ ($Q \in \mathcal{V}_{r,r}$) reconstruct the exact same matrix
$U_1' S_1' (V_1')^{\mathsf{T}} = U_1 S_1 V_1^{\mathsf{T}}$. -/
theorem projSplit_qr_gauge_invariant {m n r : ℕ}
    {G : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hG : ∀ t ∈ Set.Icc t₀ t₁, LipschitzWith Lf (G t))
    {U₀ U₁ U₁' : Matrix (Fin m) (Fin r) ℝ} {S₀ S₁ S₁' Q : Matrix (Fin r) (Fin r) ℝ}
    {V₀ V₁ V₁' : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin r) (Fin r)) (hU_rel : U₁' = U₁ * Q)
    (hstep : IsProjSplitStep G t₀ t₁ U₀ S₀ V₀ U₁ S₁ V₁)
    (hstep' : IsProjSplitStep G t₀ t₁ U₀ S₀ V₀ U₁' S₁' V₁') :
    U₁' * S₁' * V₁'ᵀ = U₁ * S₁ * V₁ᵀ := by
  rcases hstep with ⟨K, S_hat, S, L, hK0, hK, hU₁, hK_qr, hS0, hS, hL0, hL, _, hL_qr⟩
  rcases hstep' with ⟨K', S_hat', S', L', hK0', hK', hU₁', hK_qr', hS0', hS', hL0', hL', _, hL_qr'⟩
  have ht₁_mem : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht, le_rfl⟩
  have hQQT : Q * Qᵀ = 1 := mul_transpose_eq_one_of_mem_stiefel hQ
  have hK_eq : K t₁ = K' t₁ := by
    refine eq_of_hasDerivAt_sub_le (L := (Lf : ℝ) * ‖V₀ᵀ‖ * ‖V₀‖) hK hK' (hK0.trans hK0'.symm)
      (fun t ht_m ↦ ?_) t₁ ht₁_mem
    simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm] using
      (lipschitzWith_kStep (hG t ht_m) V₀).dist_le_mul (K t) (K' t)
  have hS_hat_rel : S_hat' = Qᵀ * S_hat := by
    calc S_hat' = U₁'ᵀ * (U₁' * S_hat') := by
          rw [← Matrix.mul_assoc, mem_stiefel_iff.mp hU₁', Matrix.one_mul]
      _ = Qᵀ * (U₁ᵀ * U₁) * S_hat := by
          rw [← hK_qr', ← hK_eq, hK_qr, hU_rel, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * S_hat := by rw [mem_stiefel_iff.mp hU₁, Matrix.mul_one]
  have hS_rot_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ Qᵀ * S s) (-U₁'ᵀ * G t (U₁' * (Qᵀ * S t) * V₀ᵀ) * V₀) t := by
    intro t ht_m
    have h1 := hasDerivAt_matrix_const_mul Qᵀ (hS t ht_m)
    have hrhs : Qᵀ * (-U₁ᵀ * G t (U₁ * S t * V₀ᵀ) * V₀) =
        -U₁'ᵀ * G t (U₁' * (Qᵀ * S t) * V₀ᵀ) * V₀ := by
      have harg : U₁' * (Qᵀ * S t) = U₁ * S t := by
        calc U₁' * (Qᵀ * S t) = U₁ * (Q * Qᵀ) * S t := by
              rw [hU_rel]; simp only [Matrix.mul_assoc]
          _ = U₁ * S t := by rw [hQQT, Matrix.mul_one]
      rw [harg, hU_rel, Matrix.transpose_mul]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact hrhs ▸ h1
  have hS_eq : S' t₁ = Qᵀ * S t₁ := by
    refine eq_of_hasDerivAt_sub_le
      (L := (Lf : ℝ) * ‖U₁'ᵀ‖ * ‖U₁'‖ * ‖V₀ᵀ‖ * ‖V₀‖) hS' hS_rot_deriv
      (by rw [hS0', hS0, hS_hat_rel]) (fun t ht_m ↦ ?_) t₁ ht₁_mem
    simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, neg_one_smul, Matrix.neg_mul] using
      (lipschitzWith_sStep (hG t ht_m) (-1) (by norm_num) U₁' V₀).dist_le_mul (S' t) (Qᵀ * S t)
  have hL_rot_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ L s * Q) ((G t (U₁' * (L t * Q)ᵀ))ᵀ * U₁') t := by
    intro t ht_m
    have h1 := hasDerivAt_matrix_mul_const Q (hL t ht_m)
    have hrhs : ((G t (U₁ * (L t)ᵀ))ᵀ * U₁) * Q = (G t (U₁' * (L t * Q)ᵀ))ᵀ * U₁' := by
      have harg : U₁' * (L t * Q)ᵀ = U₁ * (L t)ᵀ := by
        rw [hU_rel, Matrix.transpose_mul]
        calc U₁ * Q * (Qᵀ * (L t)ᵀ) = U₁ * (Q * Qᵀ) * (L t)ᵀ := by simp only [Matrix.mul_assoc]
          _ = U₁ * (L t)ᵀ := by rw [hQQT, Matrix.mul_one]
      rw [harg, hU_rel, Matrix.mul_assoc]
    exact hrhs ▸ h1
  have hL_eq : L' t₁ = L t₁ * Q := by
    refine eq_of_hasDerivAt_sub_le (L := (Lf : ℝ) * ‖U₁'‖ * ‖U₁'‖) hL' hL_rot_deriv
      (by rw [hL0', hS_eq, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        hL0])
      (fun t ht_m ↦ ?_) t₁ ht₁_mem
    simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm] using
      (lipschitzWith_lStep (hG t ht_m) U₁').dist_le_mul (L' t) (L t * Q)
  calc U₁' * S₁' * V₁'ᵀ = U₁' * (V₁' * S₁'ᵀ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (U₁ * Q) * (Qᵀ * (L t₁)ᵀ) := by rw [← hL_qr', hL_eq, hU_rel, Matrix.transpose_mul]
    _ = U₁ * (Q * Qᵀ) * (L t₁)ᵀ := by simp only [Matrix.mul_assoc]
    _ = U₁ * S₁ * V₁ᵀ := by
        rw [hQQT, Matrix.mul_one, hL_qr, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]

/-- **Lubich–Oseledets rank-$r$ exactness theorem**: if $A : \mathbb{R} \to \mathbb{R}^{m \times n}$
is differentiable on $[t_0, t_1]$ ($t_0 \le t_1$) and lies on $\mathcal{M}_r$ as
$A(t) = U_{\mathrm{ex}}(t) S_{\mathrm{ex}}(t) V_{\mathrm{ex}}(t)^{\mathsf{T}}$ with nonsingular
right-basis overlap $V_{\mathrm{ex}}(t_1)^{\mathsf{T}} V_{\mathrm{ex}}(t_0)$, then for the
state-independent source $G(t, \_) = \dot{A}(t)$ starting from
$(U_{\mathrm{ex}}(t_0), S_{\mathrm{ex}}(t_0), V_{\mathrm{ex}}(t_0))$, one step of the
projector-splitting integrator reproduces $A(t_1)$ **exactly**. -/
theorem projSplit_exact_of_rank_r {m n r : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {U_ex : ℝ → Matrix (Fin m) (Fin r) ℝ} {S_ex : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {V_ex : ℝ → Matrix (Fin n) (Fin r) ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hdiff : ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ A t)
    (hA : ∀ t ∈ Set.Icc t₀ t₁, A t = U_ex t * S_ex t * (V_ex t)ᵀ)
    (hU_ex : ∀ t ∈ Set.Icc t₀ t₁, U_ex t ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV_ex : ∀ t ∈ Set.Icc t₀ t₁, V_ex t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hS_ex : ∀ t ∈ Set.Icc t₀ t₁, IsUnit (S_ex t))
    (hoverlap : IsUnit ((V_ex t₁)ᵀ * V_ex t₀))
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S₁ : Matrix (Fin r) (Fin r) ℝ}
    {V₁ : Matrix (Fin n) (Fin r) ℝ}
    (hstep : IsProjSplitStep (fun t _ ↦ deriv A t) t₀ t₁
      (U_ex t₀) (S_ex t₀) (V_ex t₀) U₁ S₁ V₁) :
    U₁ * S₁ * V₁ᵀ = A t₁ := by
  rcases hstep with ⟨K, S_hat, S, L, hK0, hK, hU₁, hK_qr, hS0, hS, hL0, hL, _, hL_qr⟩
  have ht₀ : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht⟩
  have ht₁ : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht, le_rfl⟩
  set V₀ := V_ex t₀
  have hK_exact : ∀ t ∈ Set.Icc t₀ t₁, K t = A t * V₀ := by
    refine eq_of_hasDerivAt_sub_le (L := 0) hK
      (fun t ht_m ↦ hasDerivAt_matrix_mul_const V₀ (hdiff t ht_m).hasDerivAt) ?_
      (fun _ _ ↦ by
        dsimp only; rw [zero_mul]; exact le_of_eq (norm_eq_zero.mpr (sub_eq_zero.mpr rfl)))
    rw [hK0, hA t₀ ht₀, Matrix.mul_assoc, mem_stiefel_iff.mp (hV_ex t₀ ht₀), Matrix.mul_one]
  have hK₁ : U₁ * S_hat = U_ex t₁ * (S_ex t₁ * ((V_ex t₁)ᵀ * V₀)) := by
    rw [← hK_qr, hK_exact t₁ ht₁, hA t₁ ht₁]
    simp only [Matrix.mul_assoc]
  have hPU₁ : orthProjRange U₁ = orthProjRange (U_ex t₁) :=
    stiefel_colspace_eq_of_mul_isUnit hU₁ (hU_ex t₁ ht₁) ((hS_ex t₁ ht₁).mul hoverlap) hK₁
  have hS_hat_eq : S_hat = U₁ᵀ * A t₁ * V₀ := by
    calc S_hat = U₁ᵀ * (U₁ * S_hat) := by
          rw [← Matrix.mul_assoc, mem_stiefel_iff.mp hU₁, Matrix.one_mul]
      _ = U₁ᵀ * A t₁ * V₀ := by rw [← hK_qr, hK_exact t₁ ht₁, Matrix.mul_assoc]
  have hS_exact : ∀ t ∈ Set.Icc t₀ t₁, S t = U₁ᵀ * (A t₁ + A t₀ - A t) * V₀ := by
    refine eq_of_hasDerivAt_sub_le (dg := fun t ↦ -U₁ᵀ * deriv A t * V₀) (L := 0) hS
      (fun t ht_m ↦ ?_)
      (by rw [hS0, hS_hat_eq, add_sub_cancel_right])
      (fun _ _ ↦ by
        dsimp only; rw [zero_mul]; exact le_of_eq (norm_eq_zero.mpr (sub_eq_zero.mpr rfl)))
    have hsub : HasDerivAt (fun s ↦ A t₁ + A t₀ - A s) (-deriv A t) t := by
      have h1 := (hasDerivAt_const t (A t₁ + A t₀)).sub (hdiff t ht_m).hasDerivAt
      have hz : 0 - deriv A t = -deriv A t := zero_sub _
      exact hz ▸ h1
    have hm := hasDerivAt_matrix_mul_const V₀ (hasDerivAt_matrix_const_mul U₁ᵀ hsub)
    have hneg : U₁ᵀ * (-deriv A t) * V₀ = -U₁ᵀ * deriv A t * V₀ := by
      simp only [Matrix.mul_neg, Matrix.neg_mul]
    exact hneg ▸ hm
  have hS₁ : S t₁ = U₁ᵀ * A t₀ * V₀ := by
    rw [hS_exact t₁ ht₁, add_sub_cancel_left]
  have hL0_eq : L t₀ = (A t₀)ᵀ * U₁ := by
    rw [hL0, hS₁, hA t₀ ht₀]
    simp only [V₀, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc V_ex t₀ * ((V_ex t₀)ᵀ * (V_ex t₀ * ((S_ex t₀)ᵀ * (U_ex t₀)ᵀ) * U₁))
        = V_ex t₀ * ((V_ex t₀)ᵀ * V_ex t₀) * ((S_ex t₀)ᵀ * (U_ex t₀)ᵀ) * U₁ := by
          simp only [Matrix.mul_assoc]
      _ = V_ex t₀ * ((S_ex t₀)ᵀ * (U_ex t₀)ᵀ) * U₁ := by
          rw [mem_stiefel_iff.mp (hV_ex t₀ ht₀), Matrix.mul_one]
  have hL_exact : ∀ t ∈ Set.Icc t₀ t₁, L t = (A t)ᵀ * U₁ :=
    eq_of_hasDerivAt_sub_le (L := 0) hL
      (fun t ht_m ↦ hasDerivAt_matrix_mul_const U₁
        (hasDerivAt_matrix_transpose (hdiff t ht_m).hasDerivAt))
      hL0_eq
      (fun _ _ ↦ by
        dsimp only; rw [zero_mul]; exact le_of_eq (norm_eq_zero.mpr (sub_eq_zero.mpr rfl)))
  calc U₁ * S₁ * V₁ᵀ = U₁ * (V₁ * S₁ᵀ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = orthProjRange U₁ * A t₁ := by
        rw [← hL_qr, hL_exact t₁ ht₁, Matrix.transpose_mul, Matrix.transpose_transpose,
          ← Matrix.mul_assoc, ← orthProjRange_def]
    _ = (orthProjRange (U_ex t₁) * U_ex t₁) * S_ex t₁ * (V_ex t₁)ᵀ := by
        rw [hPU₁, hA t₁ ht₁]; simp only [Matrix.mul_assoc]
    _ = A t₁ := by rw [orthProjRange_mul_self_right (hU_ex t₁ ht₁), ← hA t₁ ht₁]

/-- **First-order consistency of the projector-splitting integrator**: for a Lipschitz autonomous
vector field $F$ and $(U_0, S_0, V_0)$ with $U_0 \in \mathcal{V}_{m,r}$,
$V_0 \in \mathcal{V}_{n,r}$, and nonsingular $S_0$, any family of steps $(U_1(\Delta t),
S_1(\Delta t), V_1(\Delta t))$ ($\Delta t > 0$) satisfies
$(\Delta t)^{-1} (Y_1(\Delta t) - Y_0) \to P(Y_0) F(Y_0)$ as $\Delta t \to 0^+$. -/
theorem projSplit_first_order_consistent {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Lf : ℝ≥0}
    (hF : LipschitzWith Lf F) (t₀ : ℝ)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV₀ : V₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS₀ : IsUnit S₀)
    {U₁ : ℝ → Matrix (Fin m) (Fin r) ℝ} {S₁ : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {V₁ : ℝ → Matrix (Fin n) (Fin r) ℝ}
    (hstep : ∀ dt > 0, IsProjSplitStep (fun _ ↦ F) t₀ (t₀ + dt) U₀ S₀ V₀
      (U₁ dt) (S₁ dt) (V₁ dt)) :
    let Y₀ := U₀ * S₀ * V₀ᵀ
    Filter.Tendsto (fun dt : ℝ ↦ dt⁻¹ • (U₁ dt * S₁ dt * (V₁ dt)ᵀ - Y₀))
      (𝓝[>] 0) (𝓝 (matrixTangentProj U₀ V₀ (F Y₀))) := by
  dsimp only
  set Y₀ := U₀ * S₀ * V₀ᵀ
  classical
  have hex : ∀ dt : ℝ, ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
      (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (L : ℝ → Matrix (Fin n) (Fin r) ℝ),
      dt > 0 →
        K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + dt), HasDerivAt K (F (K t * V₀ᵀ) * V₀) t) ∧
        U₁ dt ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧ K (t₀ + dt) = U₁ dt * S_hat ∧
        S t₀ = S_hat ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + dt), HasDerivAt S (-(U₁ dt)ᵀ * F (U₁ dt * S t * V₀ᵀ) * V₀) t) ∧
        L t₀ = V₀ * (S (t₀ + dt))ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + dt), HasDerivAt L ((F (U₁ dt * (L t)ᵀ))ᵀ * U₁ dt) t) ∧
        V₁ dt ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ L (t₀ + dt) = V₁ dt * (S₁ dt)ᵀ := by
    intro dt
    by_cases hdt : dt > 0
    · obtain ⟨K, S_hat, S, L, h⟩ := hstep dt hdt
      exact ⟨K, S_hat, S, L, fun _ ↦ h⟩
    · exact ⟨fun _ ↦ 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ absurd h hdt⟩
  choose K S_hat S L hspec using hex
  have hF_lip : ∀ A B, ‖F A - F B‖ ≤ (Lf : ℝ) * ‖A - B‖ := fun A B ↦ by
    simpa only [dist_eq_norm] using hF.dist_le_mul A B
  have hPV₀_le : ‖orthProjRange V₀‖ ≤ (r : ℝ) := norm_orthProjRange_le hV₀
  have hV₀_norm : ‖V₀‖ = Real.sqrt r := frobenius_norm_of_mem_stiefel hV₀
  have hV₀T_norm : ‖V₀ᵀ‖ = Real.sqrt r := (Matrix.frobenius_norm_transpose V₀).trans hV₀_norm
  let Y_I : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ := fun dt t ↦ K dt t * V₀ᵀ
  obtain ⟨CI1, hCI1, CI2, _, hYI_tay⟩ := ode_family_taylor_one
    (v := fun _ Y ↦ F Y * orthProjRange V₀) (γ := Y_I) (x₀ := Y₀) (t₀ := t₀)
    (L := (Lf : ℝ) * r) (M₀ := ‖F Y₀‖ * r) (C₀ := 0)
    (by positivity) (by positivity) le_rfl
    (fun _ _ X₁ X₂ ↦ by
      rw [← Matrix.sub_mul]
      calc ‖(F X₁ - F X₂) * orthProjRange V₀‖
          ≤ ‖F X₁ - F X₂‖ * ‖orthProjRange V₀‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ((Lf : ℝ) * ‖X₁ - X₂‖) * r := by gcongr; exact hF_lip X₁ X₂
        _ = ((Lf : ℝ) * r) * ‖X₁ - X₂‖ := by ring)
    (fun _ _ ↦ (Matrix.frobenius_norm_mul (F Y₀) _).trans
      (mul_le_mul_of_nonneg_left hPV₀_le (norm_nonneg _)))
    (fun dt hdt ↦ by rcases hspec dt hdt.1 with ⟨hK0, _⟩; simp [Y_I, Y₀, hK0])
    (fun dt hdt t ht ↦ by
      rcases hspec dt hdt.1 with ⟨hK0, hK, _⟩
      exact (kStep_subproblem_converse F hV₀ hK0 hK).2.1 t ht)
  obtain ⟨CK1, hCK1, _, _, hK_tay⟩ := ode_family_taylor_one
    (v := fun _ X ↦ F (X * V₀ᵀ) * V₀) (γ := K) (x₀ := U₀ * S₀) (t₀ := t₀)
    (L := (Lf : ℝ) * Real.sqrt r * Real.sqrt r) (M₀ := ‖F Y₀‖ * Real.sqrt r) (C₀ := 0)
    (by positivity) (by positivity) le_rfl
    (fun _ _ X₁ X₂ ↦ by
      have h := (lipschitzWith_kStep hF V₀).dist_le_mul X₁ X₂
      simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, hV₀_norm, hV₀T_norm] using h)
    (fun _ _ ↦ (Matrix.frobenius_norm_mul (F Y₀) V₀).trans (by rw [hV₀_norm]))
    (fun dt hdt ↦ by simp [(hspec dt hdt.1).1])
    (fun dt hdt ↦ (hspec dt hdt.1).2.1)
  let cU := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * ‖S₀⁻¹‖
  have hPU_diff : ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      ‖orthProjRange (U₁ dt) - orthProjRange U₀‖ ≤ (2 * Real.sqrt r * cU * CK1) * dt := by
    intro dt hdt
    rcases hspec dt hdt.1 with ⟨_, _, hU₁, hK_qr, _⟩
    have hp := (stiefel_proj_perturbation_le hU₀ hU₁ hS₀ hK_qr).2.2
    refine hp.trans ?_
    rw [show (2 * Real.sqrt r * cU * CK1) * dt = (2 * Real.sqrt r * cU) * (CK1 * dt) by ring]
    exact mul_le_mul_of_nonneg_left (hK_tay dt hdt).1 (by positivity)
  let Y_II : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ := fun dt t ↦ U₁ dt * S dt t * V₀ᵀ
  obtain ⟨CII1, hCII1, CII2, _, hYII_tay⟩ := ode_family_taylor_one
    (v := fun dt Y ↦ -orthProjRange (U₁ dt) * F Y * orthProjRange V₀)
    (γ := Y_II) (x₀ := Y₀) (t₀ := t₀)
    (L := r * (Lf : ℝ) * r) (M₀ := r * ‖F Y₀‖ * r) (C₀ := CI1)
    (by positivity) (by positivity) hCI1
    (fun dt hdt X₁ X₂ ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _⟩
      have hPU₁ := norm_orthProjRange_le hU₁
      have hsub : -orthProjRange (U₁ dt) * F X₁ * orthProjRange V₀ -
          (-orthProjRange (U₁ dt) * F X₂ * orthProjRange V₀) =
          -(orthProjRange (U₁ dt) * (F X₁ - F X₂) * orthProjRange V₀) := by
        simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [hsub, norm_neg]
      calc ‖orthProjRange (U₁ dt) * (F X₁ - F X₂) * orthProjRange V₀‖
          ≤ (‖orthProjRange (U₁ dt)‖ * ‖F X₁ - F X₂‖) * ‖orthProjRange V₀‖ := by
            refine (Matrix.frobenius_norm_mul _ _).trans ?_
            gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ (r * ((Lf : ℝ) * ‖X₁ - X₂‖)) * r := by gcongr; exact hF_lip X₁ X₂
        _ = (r * (Lf : ℝ) * r) * ‖X₁ - X₂‖ := by ring)
    (fun dt hdt ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _⟩
      have hPU₁ := norm_orthProjRange_le hU₁
      rw [Matrix.neg_mul, Matrix.neg_mul, norm_neg]
      calc ‖orthProjRange (U₁ dt) * F Y₀ * orthProjRange V₀‖
          ≤ (‖orthProjRange (U₁ dt)‖ * ‖F Y₀‖) * ‖orthProjRange V₀‖ := by
            refine (Matrix.frobenius_norm_mul _ _).trans ?_
            gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ (r * ‖F Y₀‖) * r := by gcongr
        _ = r * ‖F Y₀‖ * r := by ring)
    (fun dt hdt ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, _, hK_qr, hS0, _⟩
      have heq : Y_II dt t₀ = Y_I dt (t₀ + dt) := by simp [Y_II, Y_I, hS0, hK_qr]
      rw [heq]; exact (hYI_tay dt hdt).1)
    (fun dt hdt t ht ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _, hS0, hS, _⟩
      exact (sStep_subproblem_converse F hU₁ hV₀ hS0 hS).2.1 t ht)
  let Y_III : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ := fun dt t ↦ U₁ dt * (L dt t)ᵀ
  obtain ⟨_, _, CIII2, _, hYIII_tay⟩ := ode_family_taylor_one
    (v := fun dt Y ↦ orthProjRange (U₁ dt) * F Y)
    (γ := Y_III) (x₀ := Y₀) (t₀ := t₀)
    (L := r * (Lf : ℝ)) (M₀ := r * ‖F Y₀‖) (C₀ := CII1)
    (by positivity) (by positivity) hCII1
    (fun dt hdt X₁ X₂ ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _⟩
      have hPU₁ := norm_orthProjRange_le hU₁
      rw [← Matrix.mul_sub]
      calc ‖orthProjRange (U₁ dt) * (F X₁ - F X₂)‖
          ≤ ‖orthProjRange (U₁ dt)‖ * ‖F X₁ - F X₂‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ r * ((Lf : ℝ) * ‖X₁ - X₂‖) := by gcongr; exact hF_lip X₁ X₂
        _ = (r * (Lf : ℝ)) * ‖X₁ - X₂‖ := by ring)
    (fun dt hdt ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _⟩
      exact (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (norm_orthProjRange_le hU₁) (norm_nonneg _)))
    (fun dt hdt ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, _, _, _, _, hL0, _⟩
      have heq : Y_III dt t₀ = Y_II dt (t₀ + dt) := by
        simp [Y_III, Y_II, hL0, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [heq]; exact (hYII_tay dt hdt).1)
    (fun dt hdt t ht ↦ by
      rcases hspec dt hdt.1 with ⟨_, _, hU₁, _, _, _, hL0, hL, _⟩
      exact (lStep_subproblem_converse F hU₁ hL0 hL).2.1 t ht)
  let CP := 2 * Real.sqrt r * cU * CK1
  refine tendsto_slope_of_sq_bound
    (C := CI2 + CII2 + CP * ‖F Y₀‖ * r + CIII2 + CP * ‖F Y₀‖) fun dt hdt ↦ ?_
  rcases hspec dt hdt.1 with ⟨hK0, _, _, hK_qr, hS0, _, hL0, _, _, hL_qr⟩
  have hdt0 : 0 ≤ dt := hdt.1.le
  have hY0_I : Y_I dt t₀ = Y₀ := by simp [Y_I, Y₀, hK0]
  have hY0_II : Y_II dt t₀ = Y_I dt (t₀ + dt) := by simp [Y_II, Y_I, hS0, hK_qr]
  have hY0_III : Y_III dt t₀ = Y_II dt (t₀ + dt) := by
    simp [Y_III, Y_II, hL0, Matrix.transpose_mul, Matrix.mul_assoc]
  have hY1_III : U₁ dt * S₁ dt * (V₁ dt)ᵀ = Y_III dt (t₀ + dt) := by
    simp [Y_III, hL_qr, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hY1_III, matrixTangentProj_def]
  let e1 := Y_I dt (t₀ + dt) - Y_I dt t₀ - dt • (F Y₀ * orthProjRange V₀)
  let e2 := Y_II dt (t₀ + dt) - Y_II dt t₀ -
    dt • (-orthProjRange (U₁ dt) * F Y₀ * orthProjRange V₀)
  let e3 := -(dt • ((orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀))
  let e4 := Y_III dt (t₀ + dt) - Y_III dt t₀ - dt • (orthProjRange (U₁ dt) * F Y₀)
  let e5 := dt • ((orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀)
  have hdecomp : Y_III dt (t₀ + dt) - Y₀ -
      dt • (F Y₀ * orthProjRange V₀ - orthProjRange U₀ * F Y₀ * orthProjRange V₀ +
        orthProjRange U₀ * F Y₀) = e1 + e2 + e3 + e4 + e5 := by
    dsimp only [e1, e2, e3, e4, e5]
    rw [hY0_I, hY0_II, hY0_III]
    simp only [Matrix.sub_mul, Matrix.neg_mul, smul_add, smul_sub, smul_neg]
    abel
  rw [hdecomp]
  have he3 : ‖e3‖ ≤ (CP * ‖F Y₀‖ * r) * dt ^ 2 := by
    dsimp only [e3]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hdt0]
    have hp : ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀‖ ≤
        (CP * dt) * ‖F Y₀‖ * r := by
      calc ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀‖
          ≤ (‖orthProjRange (U₁ dt) - orthProjRange U₀‖ * ‖F Y₀‖) * ‖orthProjRange V₀‖ := by
            refine (Matrix.frobenius_norm_mul _ _).trans ?_
            gcongr; exact Matrix.frobenius_norm_mul _ _
        _ ≤ (CP * dt) * ‖F Y₀‖ * r := by gcongr; exact hPU_diff dt hdt
    calc dt * ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀ * orthProjRange V₀‖
        ≤ dt * ((CP * dt) * ‖F Y₀‖ * r) := mul_le_mul_of_nonneg_left hp hdt0
      _ = (CP * ‖F Y₀‖ * r) * dt ^ 2 := by ring
  have he5 : ‖e5‖ ≤ (CP * ‖F Y₀‖) * dt ^ 2 := by
    dsimp only [e5]
    rw [norm_smul, Real.norm_of_nonneg hdt0]
    have hp : ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀‖ ≤ (CP * dt) * ‖F Y₀‖ := by
      calc ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀‖
          ≤ ‖orthProjRange (U₁ dt) - orthProjRange U₀‖ * ‖F Y₀‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (CP * dt) * ‖F Y₀‖ := by gcongr; exact hPU_diff dt hdt
    calc dt * ‖(orthProjRange (U₁ dt) - orthProjRange U₀) * F Y₀‖
        ≤ dt * ((CP * dt) * ‖F Y₀‖) := mul_le_mul_of_nonneg_left hp hdt0
      _ = (CP * ‖F Y₀‖) * dt ^ 2 := by ring
  have he1 := (hYI_tay dt hdt).2
  have he2 := (hYII_tay dt hdt).2
  have he4 := (hYIII_tay dt hdt).2
  have htri : ‖e1 + e2 + e3 + e4 + e5‖ ≤ ‖e1‖ + ‖e2‖ + ‖e3‖ + ‖e4‖ + ‖e5‖ := by
    linarith [norm_add_le (e1 + e2 + e3 + e4) e5, norm_add_le (e1 + e2 + e3) e4,
      norm_add_le (e1 + e2) e3, norm_add_le e1 e2]
  linarith

end ProjectorSplittingIntegrator

end Papers.arxiv_2602_06808

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13631.DPAlgorithm

/-!
# Single-Iteration Bound and Pathwise Ergodic Telescoping for DP-Fed DRO

Formalizes Section 6 (Lemma 3 / Eq. (12)), Appendix A.4, and the deterministic
telescoping / skew-symmetric dual maximization steps of Appendix A.7 of
`arXiv:2610.13631v1` (*"Private and Distributionally Robust Federated Multiclass Classification"*):

1. **Constrained feasibility comparison**: `localAugmentedObj_le_of_dualNormPenalty_le` and
   `localAugmentedObj_eq_of_dualNormPenalty_eq_zero`, proving that any feasible point
   `λ_g^* ≥ φ(M^*)` satisfies `R_g(M^*, λ_g^*; τ_g) ≤ 0` for all `τ_g ≥ 0`.
2. **Single-iteration bound (Lemma 3)**: `single_iteration_client_bound`
   and `single_iteration_bound`, establishing the exact one-round proximal-ADMM descent inequality
   with Gaussian perturbation cross-terms and quadratic noise error terms.
3. **Time-averaged iterates and pathwise ergodic bound**: `ergodicAverageClientM`,
   `ergodicAverageGlobalM`, `ergodicConvergenceMetric`, and `ergodic_pathwise_bound`, telescoping
   the single-iteration bound over `T ≥ 1` rounds and optimizing the comparison consensus dual
   variable over `‖μ_g‖_F ≤ β / ρ`.

## Main declarations

- `Papers.arxiv_2610_13631.localAugmentedObj_le_of_dualNormPenalty_le`,
  `Papers.arxiv_2610_13631.localAugmentedObj_eq_of_dualNormPenalty_eq_zero`.
- `Papers.arxiv_2610_13631.single_iteration_client_bound`,
  `Papers.arxiv_2610_13631.single_iteration_bound`.
- `Papers.arxiv_2610_13631.ergodicAverageClientM`,
  `Papers.arxiv_2610_13631.ergodicAverageGlobalM`,
  `Papers.arxiv_2610_13631.ergodicConvergenceMetric`,
  `Papers.arxiv_2610_13631.ergodic_pathwise_bound`.

## Source correspondence

- `main.tex`, Section 6 (lines 514–596), Appendix A.4 (lines 1090–1683), and Appendix A.7
  (lines 2605–3011).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2610_13631

section SingleIterationBound

/-- For any feasible comparison point `dualNormPenalty e M_star ≤ lam_star` and `τ_g ≥ 0`, the
Bertsekas penalty satisfies `R_g(M_star, lam_star; τ_g) ≤ 0`, so `localAugmentedObj` is bounded
above by the unpenalized constrained local DRO objective `λ_g^* r_g + N_g⁻¹ ∑ n, L_n`. -/
theorem localAugmentedObj_le_of_dualNormPenalty_le {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ : ℝ) {γ τ_g : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ_g)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    {M_star : Matrix (Fin K) (Fin P) ℝ} {lam_star : ℝ}
    (hfeas : dualNormPenalty e M_star ≤ lam_star) :
    localAugmentedObj e r_g κ γ samples τ_g M_star lam_star ≤
      lam_star * r_g +
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_star (samples n).1 (samples n).2 lam_star := by
  rw [localAugmentedObj_def, localNonsmoothObj_def]
  linarith [bertsekasPenalty_nonpos_of_dualNormPenalty_le e hγ hτ hfeas]

/-- When the dual-norm constraint `dualNormPenalty e M_star = lam_star` is active, `0 < γ`, and
`τ_g = 0`, `localAugmentedObj` equals the unpenalized constrained local DRO objective. -/
theorem localAugmentedObj_eq_of_dualNormPenalty_eq_zero {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ : ℝ) {γ : ℝ} (hγ : 0 < γ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    {M_star : Matrix (Fin K) (Fin P) ℝ} {lam_star : ℝ}
    (hact : dualNormPenalty e M_star = lam_star) :
    localAugmentedObj e r_g κ γ samples 0 M_star lam_star =
      lam_star * r_g +
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_star (samples n).1 (samples n).2 lam_star := by
  have hpen : bertsekasPenalty e γ 0 M_star lam_star = 0 := by
    rw [bertsekasPenalty_def, hact, sub_self, mul_zero, zero_add, max_self,
      zero_pow two_ne_zero, sub_self, ← div_eq_inv_mul,
      div_eq_iff (mul_ne_zero two_ne_zero hγ.ne'), zero_mul]
  rw [localAugmentedObj_def, localNonsmoothObj_def, hpen, add_zero]

private lemma two_mul_inner_sub_eq {K P : ℕ} (A B C : Matrix (Fin K) (Fin P) ℝ) :
    2 * ⟪A - B, A - C⟫ = ‖A - B‖ ^ 2 + ‖A - C‖ ^ 2 - ‖B - C‖ ^ 2 := by
  have h : ‖B - C‖ ^ 2 = ‖(A - C) - (A - B)‖ ^ 2 := by
    congr 1
    abel_nf
  rw [norm_sub_sq_real (A - C) (A - B), real_inner_comm (A - B) (A - C)] at h
  linarith

private lemma inner_sub_eq_three_point {K P : ℕ} (A B C : Matrix (Fin K) (Fin P) ℝ) :
    ⟪B - A, A - C⟫ = (1 / 2 : ℝ) * (‖C - B‖ ^ 2 - ‖C - A‖ ^ 2 - ‖A - B‖ ^ 2) := by
  have h := two_mul_inner_sub_eq A B C
  have hneg : ⟪B - A, A - C⟫ = -⟪A - B, A - C⟫ := by
    rw [← neg_sub A B, inner_neg_left]
  rw [norm_sub_rev C B, norm_sub_rev C A]
  linarith

private lemma inner_diff_diff_eq {K P : ℕ}
    (M_tilde M_g M_prev M_curr : Matrix (Fin K) (Fin P) ℝ) :
    ⟪M_tilde - M_g, M_prev - M_curr⟫ =
      (1 / 2 : ℝ) * (‖M_g - M_prev‖ ^ 2 - ‖M_g - M_curr‖ ^ 2 +
        ‖M_tilde - M_curr‖ ^ 2 - ‖M_tilde - M_prev‖ ^ 2) := by
  have h1 := two_mul_inner_sub_eq M_curr M_prev M_g
  have h2 := two_mul_inner_sub_eq M_curr M_prev M_tilde
  have hsub : ⟪M_tilde - M_g, M_prev - M_curr⟫ =
      ⟪M_curr - M_prev, M_curr - M_tilde⟫ - ⟪M_curr - M_prev, M_curr - M_g⟫ := by
    rw [← inner_sub_right]
    have hA : (M_curr - M_tilde) - (M_curr - M_g) = M_g - M_tilde := by abel
    rw [hA, real_inner_comm]
    have h1' : M_prev - M_curr = -(M_curr - M_prev) := by abel
    have h2' : M_g - M_tilde = -(M_tilde - M_g) := by abel
    rw [h1', h2', inner_neg_right, inner_neg_left]
  rw [norm_sub_rev M_g M_prev, norm_sub_rev M_g M_curr,
    norm_sub_rev M_tilde M_curr, norm_sub_rev M_tilde M_prev]
  linarith

private lemma inner_le_young {K P : ℕ} (A B : Matrix (Fin K) (Fin P) ℝ)
    {η : ℝ} (hη : 0 < η) :
    ⟪A, B⟫ ≤ (η / 2) * ‖A‖ ^ 2 + (2 * η)⁻¹ * ‖B‖ ^ 2 := by
  have hcs : ⟪A, B⟫ ≤ ‖A‖ * ‖B‖ := (abs_le.mp (abs_real_inner_le_norm A B)).2
  have hyoung : ‖A‖ * ‖B‖ ≤ (η / 2) * ‖A‖ ^ 2 + (2 * η)⁻¹ * ‖B‖ ^ 2 := by
    have hsq : 0 ≤ (η * ‖A‖ - ‖B‖) ^ 2 := sq_nonneg _
    have hdiff : ((η / 2) * ‖A‖ ^ 2 + (2 * η)⁻¹ * ‖B‖ ^ 2) - ‖A‖ * ‖B‖ =
        (η * ‖A‖ - ‖B‖) ^ 2 / (2 * η) := by
      field_simp [hη.ne']
      ring
    linarith [div_nonneg hsq (by positivity : 0 ≤ 2 * η)]
  exact hcs.trans hyoung

private lemma mul_le_young (a b : ℝ) {ν : ℝ} (hν : 0 < ν) :
    a * b ≤ (ν / 2) * |a| ^ 2 + (2 * ν)⁻¹ * b ^ 2 := by
  have hab : a * b ≤ |a| * |b| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hyoung : |a| * |b| ≤ (ν / 2) * |a| ^ 2 + (2 * ν)⁻¹ * b ^ 2 := by
    have hsq : 0 ≤ (ν * |a| - |b|) ^ 2 := sq_nonneg _
    have hdiff : ((ν / 2) * |a| ^ 2 + (2 * ν)⁻¹ * b ^ 2) - |a| * |b| =
        (ν * |a| - |b|) ^ 2 / (2 * ν) := by
      rw [← sq_abs b]
      field_simp [hν.ne']
      ring
    linarith [div_nonneg hsq (by positivity : 0 ≤ 2 * ν)]
  exact hab.trans hyoung

/-- Per-client single-iteration inequality (Appendix A.4, Eqs. (71) and (74)) for any client
`g : Fin G` at round `t` along `dpFedDROTrace`. -/
theorem single_iteration_client_bound {G K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ : ℝ) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    {η ν : Fin G → ℝ} (hη : ∀ g : Fin G, 0 < η g) (hν : ∀ g : Fin G, 0 < ν g)
    (α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) (t : ℕ) (g : Fin G)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (mu_g : Matrix (Fin K) (Fin P) ℝ) :
    let st_prev := dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t
    let st_curr := dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ (t + 1)
    let gM := subgradAugmentedObjM e κ γ (samples g) (st_prev.tau g)
      (st_prev.MTilde g) (st_prev.lamTilde g)
    let glam := subgradAugmentedObjLam e (r g) κ γ (samples g) (st_prev.tau g)
      (st_prev.MTilde g) (st_prev.lamTilde g)
    localAugmentedObj e (r g) κ γ (samples g) (st_prev.tau g)
        (st_prev.MTilde g) (st_prev.lamTilde g) -
      localAugmentedObj e (r g) κ γ (samples g) (st_prev.tau g) M_g lam_g +
      ρ * ⟪st_curr.MTilde g - M_g, st_curr.mu g⟫ +
      ρ * ⟪mu_g - st_curr.mu g, st_curr.MTilde g - st_curr.M⟫ ≤
    (η g / 2) * ‖gM - (ρ + (η g)⁻¹) • ξ t g‖ ^ 2 +
      (ν g / 2) * |glam - (ν g)⁻¹ * ζ t g| ^ 2 -
      (ρ + (η g)⁻¹) * ⟪ξ t g, M_g - st_prev.MTilde g⟫ -
      (ν g)⁻¹ * ζ t g * (lam_g - st_prev.lamTilde g) +
      (2 * η g)⁻¹ * (‖M_g - st_prev.MTilde g‖ ^ 2 - ‖M_g - st_curr.MTilde g‖ ^ 2) +
      (2 * ν g)⁻¹ * ((lam_g - st_prev.lamTilde g) ^ 2 -
        (lam_g - st_curr.lamTilde g) ^ 2) +
      (ρ / 2) * (‖M_g - st_prev.M‖ ^ 2 - ‖M_g - st_curr.M‖ ^ 2) +
      (ρ / 2) * (‖mu_g - st_prev.mu g‖ ^ 2 - ‖mu_g - st_curr.mu g‖ ^ 2) := by
  intro st_prev st_curr gM glam
  have hηg : 0 < η g := hη g
  have hνg : 0 < ν g := hν g
  have hconv :
      localAugmentedObj e (r g) κ γ (samples g) (st_prev.tau g)
          (st_prev.MTilde g) (st_prev.lamTilde g) -
        localAugmentedObj e (r g) κ γ (samples g) (st_prev.tau g) M_g lam_g ≤
      ⟪gM, st_prev.MTilde g - M_g⟫ + glam * (st_prev.lamTilde g - lam_g) := by
    have hineq := subgradAugmentedObj_ineq e (r g) κ hγ (samples g) (st_prev.tau g)
      (st_prev.MTilde g) M_g (st_prev.lamTilde g) lam_g
    have hM_neg : M_g - st_prev.MTilde g = -(st_prev.MTilde g - M_g) := by abel
    have hM_inner : ⟪gM, M_g - st_prev.MTilde g⟫ =
        -⟪gM, st_prev.MTilde g - M_g⟫ := by
      rw [hM_neg, inner_neg_right]
    change ⟪gM, M_g - st_prev.MTilde g⟫ + glam * (lam_g - st_prev.lamTilde g) ≤ _
      at hineq
    rw [hM_inner] at hineq
    linarith
  have hM_step : st_curr.MTilde g =
      dpClientUpdateM e κ γ ρ (η g) (samples g) st_prev.M (st_prev.MTilde g)
        (st_prev.lamTilde g) (st_prev.mu g) (st_prev.tau g) + ξ t g := rfl
  have hlam_step : st_curr.lamTilde g =
      dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
        (st_prev.MTilde g) (st_prev.lamTilde g) (st_prev.tau g) + ζ t g := rfl
  have hmu_step : st_curr.mu g = st_prev.mu g + st_curr.MTilde g - st_curr.M := rfl
  have hcM : ρ + (η g)⁻¹ ≠ 0 := by positivity
  have hstatM : (ρ + (η g)⁻¹) • (st_curr.MTilde g - ξ t g) =
      -gM + ρ • (st_prev.M - st_prev.mu g) + (η g)⁻¹ • st_prev.MTilde g := by
    have heq : st_curr.MTilde g - ξ t g =
        dpClientUpdateM e κ γ ρ (η g) (samples g) st_prev.M (st_prev.MTilde g)
          (st_prev.lamTilde g) (st_prev.mu g) (st_prev.tau g) := by
      rw [hM_step, add_sub_cancel_right]
    rw [heq, dpClientUpdateM_def]
    exact smul_inv_smul₀ hcM _
  let cM : ℝ := ρ + (η g)⁻¹
  let cLam : ℝ := (ν g)⁻¹
  let dM : Matrix (Fin K) (Fin P) ℝ := gM - cM • ξ t g
  let dLam : ℝ := glam - cLam * ζ t g
  have hdM_eq : dM + ρ • (st_curr.MTilde g - st_prev.M + st_prev.mu g) =
      (η g)⁻¹ • (st_prev.MTilde g - st_curr.MTilde g) := by
    ext i j
    have hij := congrArg (fun A : Matrix (Fin K) (Fin P) ℝ ↦ A i j) hstatM
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul] at hij ⊢
    change (gM i j - (ρ + (η g)⁻¹) * ξ t g i j) +
        ρ * (st_curr.MTilde g i j - st_prev.M i j + st_prev.mu g i j) =
      (η g)⁻¹ * (st_prev.MTilde g i j - st_curr.MTilde g i j)
    linarith
  have hdLam_eq : dLam = (ν g)⁻¹ * (st_prev.lamTilde g - st_curr.lamTilde g) := by
    have hlam_upd : st_curr.lamTilde g - ζ t g = st_prev.lamTilde g - ν g * glam := by
      rw [hlam_step, add_sub_cancel_right, dpClientUpdateLam_def]
      rfl
    dsimp [dLam, cLam]
    field_simp [hνg.ne']
    linarith
  have hM_prox :
      ⟪dM + ρ • (st_curr.MTilde g - st_prev.M + st_prev.mu g),
          st_curr.MTilde g - M_g⟫ =
        (2 * η g)⁻¹ * (‖M_g - st_prev.MTilde g‖ ^ 2 - ‖M_g - st_curr.MTilde g‖ ^ 2 -
          ‖st_curr.MTilde g - st_prev.MTilde g‖ ^ 2) := by
    rw [hdM_eq, Matrix.frobenius_inner_smul_left, conj_trivial,
      inner_sub_eq_three_point (st_curr.MTilde g) (st_prev.MTilde g) M_g]
    ring
  have hlam_prox :
      dLam * (st_curr.lamTilde g - lam_g) =
        (2 * ν g)⁻¹ * ((lam_g - st_prev.lamTilde g) ^ 2 - (lam_g - st_curr.lamTilde g) ^ 2 -
          (st_curr.lamTilde g - st_prev.lamTilde g) ^ 2) := by
    rw [hdLam_eq]
    field_simp [hνg.ne']
    ring
  have hM_drift :
      ρ * ⟪st_curr.MTilde g - M_g, st_prev.M - st_curr.M⟫ ≤
        (ρ / 2) * (‖M_g - st_prev.M‖ ^ 2 - ‖M_g - st_curr.M‖ ^ 2) +
          (ρ / 2) * ‖st_curr.mu g - st_prev.mu g‖ ^ 2 := by
    rw [inner_diff_diff_eq (st_curr.MTilde g) M_g st_prev.M st_curr.M]
    have hmu_diff : st_curr.mu g - st_prev.mu g = st_curr.MTilde g - st_curr.M := by
      rw [hmu_step]; abel
    rw [hmu_diff]
    have hnonneg : 0 ≤ (ρ / 2) * ‖st_curr.MTilde g - st_prev.M‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  have hmu_drift :
      ρ * ⟪mu_g - st_curr.mu g, st_curr.MTilde g - st_curr.M⟫ =
        (ρ / 2) * (‖mu_g - st_prev.mu g‖ ^ 2 - ‖mu_g - st_curr.mu g‖ ^ 2 -
          ‖st_curr.mu g - st_prev.mu g‖ ^ 2) := by
    have hmu_diff : st_curr.MTilde g - st_curr.M = st_curr.mu g - st_prev.mu g := by
      rw [hmu_step]; abel
    have h3pt := inner_sub_eq_three_point (st_curr.mu g) (st_prev.mu g) mu_g
    have hflip : ⟪mu_g - st_curr.mu g, st_curr.mu g - st_prev.mu g⟫ =
        ⟪st_prev.mu g - st_curr.mu g, st_curr.mu g - mu_g⟫ := by
      have ha : mu_g - st_curr.mu g = -(st_curr.mu g - mu_g) := by abel
      have hb : st_curr.mu g - st_prev.mu g = -(st_prev.mu g - st_curr.mu g) := by abel
      rw [ha, hb, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
    rw [hmu_diff, hflip, h3pt]
    ring
  have hM_young :
      ⟪dM, st_prev.MTilde g - st_curr.MTilde g⟫ ≤
        (η g / 2) * ‖dM‖ ^ 2 + (2 * η g)⁻¹ * ‖st_curr.MTilde g - st_prev.MTilde g‖ ^ 2 := by
    rw [norm_sub_rev (st_curr.MTilde g) (st_prev.MTilde g)]
    exact inner_le_young dM (st_prev.MTilde g - st_curr.MTilde g) hηg
  have hlam_young :
      dLam * (st_prev.lamTilde g - st_curr.lamTilde g) ≤
        (ν g / 2) * |dLam| ^ 2 +
          (2 * ν g)⁻¹ * (st_curr.lamTilde g - st_prev.lamTilde g) ^ 2 := by
    have hsq : (st_prev.lamTilde g - st_curr.lamTilde g) ^ 2 =
        (st_curr.lamTilde g - st_prev.lamTilde g) ^ 2 := by ring
    rw [← hsq]
    exact mul_le_young dLam (st_prev.lamTilde g - st_curr.lamTilde g) hνg
  have halg :
      ⟪gM, st_prev.MTilde g - M_g⟫ + glam * (st_prev.lamTilde g - lam_g) +
        ρ * ⟪st_curr.MTilde g - M_g, st_curr.mu g⟫ =
      ⟪dM, st_prev.MTilde g - st_curr.MTilde g⟫ +
        dLam * (st_prev.lamTilde g - st_curr.lamTilde g) -
        cM * ⟪ξ t g, M_g - st_prev.MTilde g⟫ -
        cLam * ζ t g * (lam_g - st_prev.lamTilde g) +
        ⟪dM + ρ • (st_curr.MTilde g - st_prev.M + st_prev.mu g),
          st_curr.MTilde g - M_g⟫ +
        dLam * (st_curr.lamTilde g - lam_g) +
        ρ * ⟪st_curr.MTilde g - M_g, st_prev.M - st_curr.M⟫ := by
    have hgM_part : ⟪gM, st_prev.MTilde g - M_g⟫ =
        ⟪dM, st_prev.MTilde g - st_curr.MTilde g⟫ +
          ⟪dM, st_curr.MTilde g - M_g⟫ -
          cM * ⟪ξ t g, M_g - st_prev.MTilde g⟫ := by
      have hgM_eq : gM = dM + cM • ξ t g := by dsimp [dM]; abel
      have hsplit : st_prev.MTilde g - M_g =
          (st_prev.MTilde g - st_curr.MTilde g) + (st_curr.MTilde g - M_g) := by abel
      have hneg : st_prev.MTilde g - M_g = -(M_g - st_prev.MTilde g) := by abel
      rw [hgM_eq, inner_add_left, Matrix.frobenius_inner_smul_left, conj_trivial]
      nth_rw 1 [hsplit]
      rw [inner_add_right, hneg, inner_neg_right]
      ring
    have hglam_part : glam * (st_prev.lamTilde g - lam_g) =
        dLam * (st_prev.lamTilde g - st_curr.lamTilde g) +
          dLam * (st_curr.lamTilde g - lam_g) -
          cLam * ζ t g * (lam_g - st_prev.lamTilde g) := by
      have hglam_eq : glam = dLam + cLam * ζ t g := by dsimp [dLam]; ring
      rw [hglam_eq]
      ring
    have hmu_part : ρ * ⟪st_curr.MTilde g - M_g, st_curr.mu g⟫ =
        ρ * ⟪st_curr.MTilde g - M_g,
          st_curr.MTilde g - st_prev.M + st_prev.mu g⟫ +
          ρ * ⟪st_curr.MTilde g - M_g, st_prev.M - st_curr.M⟫ := by
      have hmu_eq : st_curr.mu g =
          (st_curr.MTilde g - st_prev.M + st_prev.mu g) + (st_prev.M - st_curr.M) := by
        rw [hmu_step]; abel
      rw [hmu_eq, inner_add_right, mul_add]
    have hcomb : ⟪dM + ρ • (st_curr.MTilde g - st_prev.M + st_prev.mu g),
        st_curr.MTilde g - M_g⟫ =
        ⟪dM, st_curr.MTilde g - M_g⟫ +
          ρ * ⟪st_curr.MTilde g - M_g,
            st_curr.MTilde g - st_prev.M + st_prev.mu g⟫ := by
      rw [inner_add_left, Matrix.frobenius_inner_smul_left, conj_trivial,
        real_inner_comm (st_curr.MTilde g - st_prev.M + st_prev.mu g) (st_curr.MTilde g - M_g)]
    rw [hgM_part, hglam_part, hmu_part, hcomb]
    ring
  dsimp [cM, cLam, dM, dLam] at halg hM_prox hlam_prox hM_young hlam_young
  linarith

/-- **Lemma 3 (Single-iteration bound)**:
for convex local objectives (`0 < γ`), consensus penalty `0 < ρ`, positive proximal step sizes
`η_g, ν_g > 0`, and nonnegative client weights `α_g ≥ 0`, the iterates generated by Algorithm 2
(`dpFedDROTrace`) satisfy the weighted single-iteration descent bound for any comparison points
`z_g = (M_g, λ_g)` and `μ_g`. -/
theorem single_iteration_bound {G K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ : ℝ) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    {η ν : Fin G → ℝ} (hη : ∀ g : Fin G, 0 < η g) (hν : ∀ g : Fin G, 0 < ν g)
    {α : Fin G → ℝ} (hα : ∀ g : Fin G, 0 ≤ α g) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) (t : ℕ)
    (M_g : Fin G → Matrix (Fin K) (Fin P) ℝ) (lam_g : Fin G → ℝ)
    (mu_g : Fin G → Matrix (Fin K) (Fin P) ℝ) :
    let st_prev := dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t
    let st_curr := dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ (t + 1)
    ∑ g : Fin G, α g * (
      localAugmentedObj e (r g) κ γ (samples g) (st_prev.tau g)
          (st_prev.MTilde g) (st_prev.lamTilde g) -
        localAugmentedObj e (r g) κ γ (samples g) (st_prev.tau g) (M_g g) (lam_g g) +
        ρ * ⟪st_curr.MTilde g - M_g g, st_curr.mu g⟫ +
        ρ * ⟪mu_g g - st_curr.mu g, st_curr.MTilde g - st_curr.M⟫) ≤
    ∑ g : Fin G, α g * (
      (η g / 2) * ‖subgradAugmentedObjM e κ γ (samples g) (st_prev.tau g)
          (st_prev.MTilde g) (st_prev.lamTilde g) - (ρ + (η g)⁻¹) • ξ t g‖ ^ 2 +
        (ν g / 2) * |subgradAugmentedObjLam e (r g) κ γ (samples g) (st_prev.tau g)
          (st_prev.MTilde g) (st_prev.lamTilde g) - (ν g)⁻¹ * ζ t g| ^ 2 -
        (ρ + (η g)⁻¹) * ⟪ξ t g, M_g g - st_prev.MTilde g⟫ -
        (ν g)⁻¹ * ζ t g * (lam_g g - st_prev.lamTilde g) +
        (2 * η g)⁻¹ * (‖M_g g - st_prev.MTilde g‖ ^ 2 - ‖M_g g - st_curr.MTilde g‖ ^ 2) +
        (2 * ν g)⁻¹ * ((lam_g g - st_prev.lamTilde g) ^ 2 -
          (lam_g g - st_curr.lamTilde g) ^ 2) +
        (ρ / 2) * (‖M_g g - st_prev.M‖ ^ 2 - ‖M_g g - st_curr.M‖ ^ 2) +
        (ρ / 2) * (‖mu_g g - st_prev.mu g‖ ^ 2 - ‖mu_g g - st_curr.mu g‖ ^ 2)) :=
  Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
    (single_iteration_client_bound e r κ hγ hρ hη hν α N samples ξ ζ t g
      (M_g g) (lam_g g) (mu_g g))
    (hα g)

/-- Time-averaged local client model `(1 / T) ∑_{t=1}^T M̃_g^t` over `T` rounds. -/
@[expose]
noncomputable def ergodicAverageClientM {G K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) (T : ℕ) (g : Fin G) :
    Matrix (Fin K) (Fin P) ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T,
    (dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ (t.1 + 1)).MTilde g

/-- Time-averaged global consensus model `(1 / T) ∑_{t=1}^T M^t` over `T` rounds. -/
@[expose]
noncomputable def ergodicAverageGlobalM {G K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ) (T : ℕ) :
    Matrix (Fin K) (Fin P) ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T,
    (dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ (t.1 + 1)).M

/-- Combined ergodic convergence metric evaluated on a realized noise trajectory `(ξ, ζ)`:
`(1 / T) ∑_{t=1}^T ∑_{g=1}^G α_g (h_g^t(z̃_g^{t-1}) - h_g^t(z_g^*)) +
 β ∑_{g=1}^G α_g ‖M̃_g^{-T} - M^{-T}‖_F`. -/
@[expose]
noncomputable def ergodicConvergenceMetric {G K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ)
    (T : ℕ) (β : ℝ) (M_star : Matrix (Fin K) (Fin P) ℝ) (lam_star : Fin G → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
    (localAugmentedObj e (r g) κ γ (samples g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t.1).tau g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t.1).MTilde g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t.1).lamTilde g) -
      localAugmentedObj e (r g) κ γ (samples g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ t.1).tau g)
        M_star (lam_star g)) +
  β * ∑ g : Fin G, α g *
    ‖ergodicAverageClientM e r κ γ ρ η ν α N samples ξ ζ T g -
      ergodicAverageGlobalM e r κ γ ρ η ν α N samples ξ ζ T‖

private lemma sum_fin_telescope_nonneg (T : ℕ) (f : ℕ → ℝ) (hf : 0 ≤ f T) :
    ∑ t : Fin T, (f t.1 - f (t.1 + 1)) ≤ f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f k - f (k + 1)), Finset.sum_range_sub' f T]
  linarith

private lemma avg_double_sum_eight_split {T G : ℕ} (c : ℝ)
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : Fin T → Fin G → ℝ) :
    c * ∑ t : Fin T, ∑ g : Fin G,
      (f₁ t g + f₂ t g - f₃ t g - f₄ t g + f₅ t g + f₆ t g + f₇ t g + f₈ t g) =
    c * ∑ t : Fin T, ∑ g : Fin G, f₁ t g +
      c * ∑ t : Fin T, ∑ g : Fin G, f₂ t g -
      c * ∑ t : Fin T, ∑ g : Fin G, f₃ t g -
      c * ∑ t : Fin T, ∑ g : Fin G, f₄ t g +
      c * ∑ t : Fin T, ∑ g : Fin G, f₅ t g +
      c * ∑ t : Fin T, ∑ g : Fin G, f₆ t g +
      c * ∑ t : Fin T, ∑ g : Fin G, f₇ t g +
      c * ∑ t : Fin T, ∑ g : Fin G, f₈ t g := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Pathwise `T`-round ergodic bound:
for any realized noise trajectory `(ξ, ζ)` and any comparison point `(M_star, lam_star)`,
averaging Lemma 3 over `t = 1, ..., T`, telescoping the squared norm differences from zero
initialization, and maximizing over `‖μ_g‖_F ≤ β / ρ` yields the exact pathwise inequality
before taking expectations. -/
theorem ergodic_pathwise_bound {G K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ : ℝ) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    {η ν : Fin G → ℝ} (hη : ∀ g : Fin G, 0 < η g) (hν : ∀ g : Fin G, 0 < ν g)
    {α : Fin G → ℝ} (hα : ∀ g : Fin G, 0 ≤ α g) (hα_sum : ∑ g : Fin G, α g = 1)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (ξ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : ℕ → Fin G → ℝ)
    {T : ℕ} (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β)
    (M_star : Matrix (Fin K) (Fin P) ℝ) (lam_star : Fin G → ℝ) :
    let st := dpFedDROTrace e r κ γ ρ η ν α N samples ξ ζ
    ergodicConvergenceMetric e r κ γ ρ η ν α N samples ξ ζ T β M_star lam_star ≤
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g * ((η g / 2) *
        ‖subgradAugmentedObjM e κ γ (samples g) ((st t.1).tau g)
          ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ρ + (η g)⁻¹) • ξ t.1 g‖ ^ 2) +
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g * ((ν g / 2) *
        |subgradAugmentedObjLam e (r g) κ γ (samples g) ((st t.1).tau g)
          ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ν g)⁻¹ * ζ t.1 g| ^ 2) -
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
        ((ρ + (η g)⁻¹) * ⟪ξ t.1 g, M_star - (st t.1).MTilde g⟫) -
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
        ((ν g)⁻¹ * ζ t.1 g * (lam_star g - (st t.1).lamTilde g)) +
      (‖M_star‖ ^ 2 / (T : ℝ)) * ∑ g : Fin G, α g * (2 * η g)⁻¹ +
      (2 * (T : ℝ))⁻¹ * ∑ g : Fin G, α g * ((lam_star g) ^ 2 / ν g) +
      (ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2 +
      β ^ 2 / (2 * ρ * (T : ℝ)) := by
  intro st
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let Mbar_client : Fin G → Matrix (Fin K) (Fin P) ℝ := fun g ↦
    ergodicAverageClientM e r κ γ ρ η ν α N samples ξ ζ T g
  let Mbar_global : Matrix (Fin K) (Fin P) ℝ :=
    ergodicAverageGlobalM e r κ γ ρ η ν α N samples ξ ζ T
  let d_T : Fin G → Matrix (Fin K) (Fin P) ℝ := fun g ↦ Mbar_client g - Mbar_global
  let mu_hat : Fin G → Matrix (Fin K) (Fin P) ℝ := fun g ↦
    if ‖d_T g‖ = 0 then 0 else ((β / ρ) / ‖d_T g‖) • d_T g
  have hmu_inner : ∀ g : Fin G, ρ * ⟪mu_hat g, d_T g⟫ = β * ‖d_T g‖ := fun g ↦ by
    dsimp [mu_hat]
    split_ifs with hd
    · rw [inner_zero_left, mul_zero, hd, mul_zero]
    · rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hρ.ne', hd]
  have hmu_norm_sq : ∀ g : Fin G, ‖mu_hat g‖ ^ 2 ≤ (β / ρ) ^ 2 := fun g ↦ by
    dsimp [mu_hat]
    split_ifs with hd
    · rw [norm_zero, sq_eq_zero_iff.mpr rfl]
      exact sq_nonneg _
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd]
  have hdual_sum : ∀ t : Fin T,
      ∑ g : Fin G, α g * ⟪(st (t.1 + 1)).M - M_star, (st (t.1 + 1)).mu g⟫ = 0 :=
    fun t ↦ by
      have h0 : ∑ g : Fin G, α g • (st (t.1 + 1)).mu g = 0 :=
        dpFedDROTrace_dual_sum_eq_zero e r κ γ ρ η ν α N samples ξ ζ hα_sum t.1
      have h1 : ∑ g : Fin G, α g * ⟪(st (t.1 + 1)).M - M_star, (st (t.1 + 1)).mu g⟫ =
          ⟪(st (t.1 + 1)).M - M_star, ∑ g : Fin G, α g • (st (t.1 + 1)).mu g⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [real_inner_comm (α g • (st (t.1 + 1)).mu g) ((st (t.1 + 1)).M - M_star),
          Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
      rw [h1, h0, inner_zero_right]
  have hcons_round : ∀ t : Fin T,
      ∑ g : Fin G, α g *
        (ρ * ⟪(st (t.1 + 1)).MTilde g - M_star, (st (t.1 + 1)).mu g⟫ +
          ρ * ⟪mu_hat g - (st (t.1 + 1)).mu g,
            (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫) =
      ∑ g : Fin G, α g *
        (ρ * ⟪mu_hat g, (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫) := fun t ↦ by
    have hsplit : ∀ g : Fin G,
        ρ * ⟪(st (t.1 + 1)).MTilde g - M_star, (st (t.1 + 1)).mu g⟫ +
          ρ * ⟪mu_hat g - (st (t.1 + 1)).mu g,
            (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫ =
        ρ * ⟪mu_hat g, (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫ +
          ρ * ⟪(st (t.1 + 1)).M - M_star, (st (t.1 + 1)).mu g⟫ := fun g ↦ by
      rw [inner_sub_left ((st (t.1 + 1)).MTilde g) M_star ((st (t.1 + 1)).mu g),
        inner_sub_left (mu_hat g) ((st (t.1 + 1)).mu g)
          ((st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M),
        inner_sub_right ((st (t.1 + 1)).mu g) ((st (t.1 + 1)).MTilde g) ((st (t.1 + 1)).M),
        inner_sub_left ((st (t.1 + 1)).M) M_star ((st (t.1 + 1)).mu g),
        real_inner_comm ((st (t.1 + 1)).mu g) ((st (t.1 + 1)).MTilde g),
        real_inner_comm ((st (t.1 + 1)).mu g) ((st (t.1 + 1)).M)]
      ring
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    have hvan : ∑ g : Fin G, α g *
        (ρ * ⟪(st (t.1 + 1)).M - M_star, (st (t.1 + 1)).mu g⟫) = 0 := by
      have hcomm : ∀ g : Fin G,
          α g * (ρ * ⟪(st (t.1 + 1)).M - M_star, (st (t.1 + 1)).mu g⟫) =
            ρ * (α g * ⟪(st (t.1 + 1)).M - M_star, (st (t.1 + 1)).mu g⟫) :=
        fun g ↦ by ring
      simp_rw [hcomm, ← Finset.mul_sum, hdual_sum t, mul_zero]
    linarith
  have hcons_avg :
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
        (ρ * ⟪mu_hat g, (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫) =
      β * ∑ g : Fin G, α g * ‖d_T g‖ := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hinner_avg :
        (T : ℝ)⁻¹ * ∑ t : Fin T,
          α g * (ρ * ⟪mu_hat g, (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫) =
        α g * (ρ * ⟪mu_hat g, d_T g⟫) := by
      have hd_eq : d_T g = (T : ℝ)⁻¹ •
          ∑ t : Fin T, ((st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M) := by
        change (T : ℝ)⁻¹ • ∑ t : Fin T, (st (t.1 + 1)).MTilde g -
            (T : ℝ)⁻¹ • ∑ t : Fin T, (st (t.1 + 1)).M = _
        rw [← smul_sub, ← Finset.sum_sub_distrib]
      rw [hd_eq, real_inner_comm _ (mu_hat g), Matrix.frobenius_inner_smul_left, conj_trivial,
        real_inner_comm, inner_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hinner_avg, hmu_inner g]
    ring
  have hstep_sum :
      ∑ t : Fin T, ∑ g : Fin G, α g * (
        localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g)
            ((st t.1).MTilde g) ((st t.1).lamTilde g) -
          localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g) M_star (lam_star g) +
          ρ * ⟪(st (t.1 + 1)).MTilde g - M_star, (st (t.1 + 1)).mu g⟫ +
          ρ * ⟪mu_hat g - (st (t.1 + 1)).mu g,
            (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫) ≤
      ∑ t : Fin T, ∑ g : Fin G, α g * (
        (η g / 2) * ‖subgradAugmentedObjM e κ γ (samples g) ((st t.1).tau g)
            ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ρ + (η g)⁻¹) • ξ t.1 g‖ ^ 2 +
          (ν g / 2) * |subgradAugmentedObjLam e (r g) κ γ (samples g) ((st t.1).tau g)
            ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ν g)⁻¹ * ζ t.1 g| ^ 2 -
          (ρ + (η g)⁻¹) * ⟪ξ t.1 g, M_star - (st t.1).MTilde g⟫ -
          (ν g)⁻¹ * ζ t.1 g * (lam_star g - (st t.1).lamTilde g) +
          (2 * η g)⁻¹ * (‖M_star - (st t.1).MTilde g‖ ^ 2 -
            ‖M_star - (st (t.1 + 1)).MTilde g‖ ^ 2) +
          (2 * ν g)⁻¹ * ((lam_star g - (st t.1).lamTilde g) ^ 2 -
            (lam_star g - (st (t.1 + 1)).lamTilde g) ^ 2) +
          (ρ / 2) * (‖M_star - (st t.1).M‖ ^ 2 - ‖M_star - (st (t.1 + 1)).M‖ ^ 2) +
          (ρ / 2) * (‖mu_hat g - (st t.1).mu g‖ ^ 2 - ‖mu_hat g - (st (t.1 + 1)).mu g‖ ^ 2)) :=
    Finset.sum_le_sum fun t _ ↦
      single_iteration_bound e r κ hγ hρ hη hν hα N samples ξ ζ t.1
        (fun _ ↦ M_star) lam_star mu_hat
  have hlhs_eq :
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g * (
        localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g)
            ((st t.1).MTilde g) ((st t.1).lamTilde g) -
          localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g) M_star (lam_star g) +
          ρ * ⟪(st (t.1 + 1)).MTilde g - M_star, (st (t.1 + 1)).mu g⟫ +
          ρ * ⟪mu_hat g - (st (t.1 + 1)).mu g,
            (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫) =
      ergodicConvergenceMetric e r κ γ ρ η ν α N samples ξ ζ T β M_star lam_star := by
    have hsplit_round : ∀ t : Fin T,
        ∑ g : Fin G, α g * (
          localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g)
              ((st t.1).MTilde g) ((st t.1).lamTilde g) -
            localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g) M_star (lam_star g) +
            ρ * ⟪(st (t.1 + 1)).MTilde g - M_star, (st (t.1 + 1)).mu g⟫ +
            ρ * ⟪mu_hat g - (st (t.1 + 1)).mu g,
              (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫) =
        (∑ g : Fin G, α g * (
          localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g)
              ((st t.1).MTilde g) ((st t.1).lamTilde g) -
            localAugmentedObj e (r g) κ γ (samples g) ((st t.1).tau g) M_star (lam_star g))) +
        (∑ g : Fin G, α g *
          (ρ * ⟪mu_hat g, (st (t.1 + 1)).MTilde g - (st (t.1 + 1)).M⟫)) := fun t ↦ by
      rw [← hcons_round t, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    simp_rw [hsplit_round, Finset.sum_add_distrib, mul_add, hcons_avg]
    rfl
  have htel1 :
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
        ((2 * η g)⁻¹ * (‖M_star - (st t.1).MTilde g‖ ^ 2 -
          ‖M_star - (st (t.1 + 1)).MTilde g‖ ^ 2)) ≤
      (‖M_star‖ ^ 2 / (T : ℝ)) * ∑ g : Fin G, α g * (2 * η g)⁻¹ := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hfactor :
        (T : ℝ)⁻¹ * ∑ t : Fin T, α g *
          ((2 * η g)⁻¹ * (‖M_star - (st t.1).MTilde g‖ ^ 2 -
            ‖M_star - (st (t.1 + 1)).MTilde g‖ ^ 2)) =
        (T : ℝ)⁻¹ * (α g * (2 * η g)⁻¹) *
          ∑ t : Fin T, (‖M_star - (st t.1).MTilde g‖ ^ 2 -
            ‖M_star - (st (t.1 + 1)).MTilde g‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hfactor]
    have htel := sum_fin_telescope_nonneg T
      (fun k ↦ ‖M_star - (st k).MTilde g‖ ^ 2) (sq_nonneg _)
    have h0 : ‖M_star - (st 0).MTilde g‖ ^ 2 = ‖M_star‖ ^ 2 := by
      have hm0 : (st 0).MTilde g = 0 := by simp [st]
      rw [hm0, sub_zero]
    rw [h0] at htel
    have hcoef : 0 ≤ (T : ℝ)⁻¹ * (α g * (2 * η g)⁻¹) :=
      mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (mul_nonneg (hα g) (inv_nonneg.mpr (by linarith [hη g])))
    calc (T : ℝ)⁻¹ * (α g * (2 * η g)⁻¹) * _
        ≤ (T : ℝ)⁻¹ * (α g * (2 * η g)⁻¹) * ‖M_star‖ ^ 2 :=
          mul_le_mul_of_nonneg_left htel hcoef
      _ = (‖M_star‖ ^ 2 / (T : ℝ)) * (α g * (2 * η g)⁻¹) := by ring
  have htel2 :
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
        ((2 * ν g)⁻¹ * ((lam_star g - (st t.1).lamTilde g) ^ 2 -
          (lam_star g - (st (t.1 + 1)).lamTilde g) ^ 2)) ≤
      (2 * (T : ℝ))⁻¹ * ∑ g : Fin G, α g * ((lam_star g) ^ 2 / ν g) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hfactor :
        (T : ℝ)⁻¹ * ∑ t : Fin T, α g *
          ((2 * ν g)⁻¹ * ((lam_star g - (st t.1).lamTilde g) ^ 2 -
            (lam_star g - (st (t.1 + 1)).lamTilde g) ^ 2)) =
        (T : ℝ)⁻¹ * (α g * (2 * ν g)⁻¹) *
          ∑ t : Fin T, ((lam_star g - (st t.1).lamTilde g) ^ 2 -
            (lam_star g - (st (t.1 + 1)).lamTilde g) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hfactor]
    have htel := sum_fin_telescope_nonneg T
      (fun k ↦ (lam_star g - (st k).lamTilde g) ^ 2) (sq_nonneg _)
    have h0 : (lam_star g - (st 0).lamTilde g) ^ 2 = (lam_star g) ^ 2 := by
      have hl0 : (st 0).lamTilde g = 0 := by simp [st]
      rw [hl0, sub_zero]
    rw [h0] at htel
    have hcoef : 0 ≤ (T : ℝ)⁻¹ * (α g * (2 * ν g)⁻¹) :=
      mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (mul_nonneg (hα g) (inv_nonneg.mpr (by linarith [hν g])))
    calc (T : ℝ)⁻¹ * (α g * (2 * ν g)⁻¹) * _
        ≤ (T : ℝ)⁻¹ * (α g * (2 * ν g)⁻¹) * (lam_star g) ^ 2 :=
          mul_le_mul_of_nonneg_left htel hcoef
      _ = (2 * (T : ℝ))⁻¹ * (α g * ((lam_star g) ^ 2 / ν g)) := by ring
  have htel3 :
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
        ((ρ / 2) * (‖M_star - (st t.1).M‖ ^ 2 - ‖M_star - (st (t.1 + 1)).M‖ ^ 2)) ≤
      (ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hle : ∑ g : Fin G, (T : ℝ)⁻¹ * ∑ t : Fin T, α g *
          ((ρ / 2) * (‖M_star - (st t.1).M‖ ^ 2 - ‖M_star - (st (t.1 + 1)).M‖ ^ 2)) ≤
        ∑ g : Fin G, α g * ((ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2) := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      have hfactor :
          (T : ℝ)⁻¹ * ∑ t : Fin T, α g *
            ((ρ / 2) * (‖M_star - (st t.1).M‖ ^ 2 - ‖M_star - (st (t.1 + 1)).M‖ ^ 2)) =
          (T : ℝ)⁻¹ * (α g * (ρ / 2)) *
            ∑ t : Fin T, (‖M_star - (st t.1).M‖ ^ 2 - ‖M_star - (st (t.1 + 1)).M‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hfactor]
      have htel := sum_fin_telescope_nonneg T
        (fun k ↦ ‖M_star - (st k).M‖ ^ 2) (sq_nonneg _)
      have h0 : ‖M_star - (st 0).M‖ ^ 2 = ‖M_star‖ ^ 2 := by
        have hm0 : (st 0).M = 0 := by simp [st]
        rw [hm0, sub_zero]
      rw [h0] at htel
      have hcoef : 0 ≤ (T : ℝ)⁻¹ * (α g * (ρ / 2)) :=
        mul_nonneg (inv_nonneg.mpr hT_pos.le) (mul_nonneg (hα g) (by positivity))
      calc (T : ℝ)⁻¹ * (α g * (ρ / 2)) * _
          ≤ (T : ℝ)⁻¹ * (α g * (ρ / 2)) * ‖M_star‖ ^ 2 :=
            mul_le_mul_of_nonneg_left htel hcoef
        _ = α g * ((ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2) := by ring
    have hsum_eq : ∑ g : Fin G, α g * ((ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2) =
        (ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2 := by
      rw [← Finset.sum_mul, hα_sum, one_mul]
    linarith
  have htel4 :
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ g : Fin G, α g *
        ((ρ / 2) * (‖mu_hat g - (st t.1).mu g‖ ^ 2 - ‖mu_hat g - (st (t.1 + 1)).mu g‖ ^ 2)) ≤
      β ^ 2 / (2 * ρ * (T : ℝ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hle : ∑ g : Fin G, (T : ℝ)⁻¹ * ∑ t : Fin T, α g *
          ((ρ / 2) * (‖mu_hat g - (st t.1).mu g‖ ^ 2 -
            ‖mu_hat g - (st (t.1 + 1)).mu g‖ ^ 2)) ≤
        ∑ g : Fin G, α g * (β ^ 2 / (2 * ρ * (T : ℝ))) := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      have hfactor :
          (T : ℝ)⁻¹ * ∑ t : Fin T, α g *
            ((ρ / 2) * (‖mu_hat g - (st t.1).mu g‖ ^ 2 -
              ‖mu_hat g - (st (t.1 + 1)).mu g‖ ^ 2)) =
          (T : ℝ)⁻¹ * (α g * (ρ / 2)) *
            ∑ t : Fin T, (‖mu_hat g - (st t.1).mu g‖ ^ 2 -
              ‖mu_hat g - (st (t.1 + 1)).mu g‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hfactor]
      have htel := sum_fin_telescope_nonneg T
        (fun k ↦ ‖mu_hat g - (st k).mu g‖ ^ 2) (sq_nonneg _)
      have h0 : ‖mu_hat g - (st 0).mu g‖ ^ 2 = ‖mu_hat g‖ ^ 2 := by
        have hmu0 : (st 0).mu g = 0 := by simp [st]
        rw [hmu0, sub_zero]
      rw [h0] at htel
      have htel_bd : ‖mu_hat g‖ ^ 2 ≤ (β / ρ) ^ 2 := hmu_norm_sq g
      have hcoef : 0 ≤ (T : ℝ)⁻¹ * (α g * (ρ / 2)) :=
        mul_nonneg (inv_nonneg.mpr hT_pos.le) (mul_nonneg (hα g) (by positivity))
      calc (T : ℝ)⁻¹ * (α g * (ρ / 2)) * _
          ≤ (T : ℝ)⁻¹ * (α g * (ρ / 2)) * (β / ρ) ^ 2 :=
            mul_le_mul_of_nonneg_left (htel.trans htel_bd) hcoef
        _ = α g * (β ^ 2 / (2 * ρ * (T : ℝ))) := by
            field_simp [hρ.ne', hT_pos.ne']
    have hsum_eq : ∑ g : Fin G, α g * (β ^ 2 / (2 * ρ * (T : ℝ))) =
        β ^ 2 / (2 * ρ * (T : ℝ)) := by
      rw [← Finset.sum_mul, hα_sum, one_mul]
    linarith
  have hrhs_decomp : ∀ t : Fin T, ∀ g : Fin G,
      α g * (
        (η g / 2) * ‖subgradAugmentedObjM e κ γ (samples g) ((st t.1).tau g)
            ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ρ + (η g)⁻¹) • ξ t.1 g‖ ^ 2 +
          (ν g / 2) * |subgradAugmentedObjLam e (r g) κ γ (samples g) ((st t.1).tau g)
            ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ν g)⁻¹ * ζ t.1 g| ^ 2 -
          (ρ + (η g)⁻¹) * ⟪ξ t.1 g, M_star - (st t.1).MTilde g⟫ -
          (ν g)⁻¹ * ζ t.1 g * (lam_star g - (st t.1).lamTilde g) +
          (2 * η g)⁻¹ * (‖M_star - (st t.1).MTilde g‖ ^ 2 -
            ‖M_star - (st (t.1 + 1)).MTilde g‖ ^ 2) +
          (2 * ν g)⁻¹ * ((lam_star g - (st t.1).lamTilde g) ^ 2 -
            (lam_star g - (st (t.1 + 1)).lamTilde g) ^ 2) +
          (ρ / 2) * (‖M_star - (st t.1).M‖ ^ 2 - ‖M_star - (st (t.1 + 1)).M‖ ^ 2) +
          (ρ / 2) * (‖mu_hat g - (st t.1).mu g‖ ^ 2 - ‖mu_hat g - (st (t.1 + 1)).mu g‖ ^ 2)) =
      α g * ((η g / 2) * ‖subgradAugmentedObjM e κ γ (samples g) ((st t.1).tau g)
          ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ρ + (η g)⁻¹) • ξ t.1 g‖ ^ 2) +
        α g * ((ν g / 2) * |subgradAugmentedObjLam e (r g) κ γ (samples g) ((st t.1).tau g)
          ((st t.1).MTilde g) ((st t.1).lamTilde g) - (ν g)⁻¹ * ζ t.1 g| ^ 2) -
        α g * ((ρ + (η g)⁻¹) * ⟪ξ t.1 g, M_star - (st t.1).MTilde g⟫) -
        α g * ((ν g)⁻¹ * ζ t.1 g * (lam_star g - (st t.1).lamTilde g)) +
        α g * ((2 * η g)⁻¹ * (‖M_star - (st t.1).MTilde g‖ ^ 2 -
            ‖M_star - (st (t.1 + 1)).MTilde g‖ ^ 2)) +
        α g * ((2 * ν g)⁻¹ * ((lam_star g - (st t.1).lamTilde g) ^ 2 -
            (lam_star g - (st (t.1 + 1)).lamTilde g) ^ 2)) +
        α g * ((ρ / 2) * (‖M_star - (st t.1).M‖ ^ 2 - ‖M_star - (st (t.1 + 1)).M‖ ^ 2)) +
        α g * ((ρ / 2) * (‖mu_hat g - (st t.1).mu g‖ ^ 2 -
            ‖mu_hat g - (st (t.1 + 1)).mu g‖ ^ 2)) := fun t g ↦ by ring
  have hmul_step := mul_le_mul_of_nonneg_left hstep_sum (inv_nonneg.mpr hT_pos.le)
  rw [hlhs_eq] at hmul_step
  simp_rw [hrhs_decomp] at hmul_step
  rw [avg_double_sum_eight_split] at hmul_step
  linarith

end SingleIterationBound

end Papers.arxiv_2610_13631

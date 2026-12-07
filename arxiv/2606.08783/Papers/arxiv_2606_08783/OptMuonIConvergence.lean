module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.OptMuonIBounds

import Mathlib.Analysis.MeanInequalities

/-!
# Weighted Momentum Bridge and Convergence Guarantee for OptMuon-I

Formalization of the weighted momentum-energy bridge (`lemma:weighted:bridge:MuonI`,
`main.tex:773-776`, Appendix D.7 `main.tex:2109-2162`) and the main noise-adaptive convergence
theorem (`the:it:MuonI`, `main.tex:780-789`, Appendix D.8 `main.tex:2165-2235`) for OptMuon-I
(`q = 2 / 3`) from Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for
Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonICw`, `optMuonICw_def`, `optMuonICw_apply`,
  `optMuonICw_nonneg`: first-moment weighted momentum constant $C_w$.
* `Papers.arxiv_2606_08783.optMuonICx`, `optMuonICx_def`, `optMuonICx_apply`,
  `optMuonICx_nonneg`: second-moment weighted momentum constant $C_x$.
* `Papers.arxiv_2606_08783.optMuonICv`, `optMuonICv_def`, `optMuonICv_apply`,
  `optMuonICv_nonneg`: weighted bridge constant $C_v$.
* `Papers.arxiv_2606_08783.optMuonICz`, `optMuonICz_def`, `optMuonICz_apply`,
  `one_le_optMuonICz`, `optMuonICz_nonneg`: gradient-energy bridge constant $C_z \ge 1$.
* `Papers.arxiv_2606_08783.optMuonICA1`, `optMuonICA1_def`, `optMuonICA1_apply`,
  `optMuonICA1_nonneg`, `optMuonICA2`, `optMuonICA2_def`, `optMuonICA2_apply`,
  `optMuonICA2_nonneg`: leading convergence constants $C_{A,1}$ and $C_{A,2}$.
* `Papers.arxiv_2606_08783.optMuonI_sqrt_alpha_sum_M_sq_expect_le`: weighted momentum-energy
  bridge $\mathbb{E}[\sqrt{\alpha_T} \sum_{t=1}^T \|M_t\|_F^2] \le C_v \ln^2(e + T)$.
* `Papers.arxiv_2606_08783.optMuonI_convergence`,
  `Papers.arxiv_2606_08783.optMuonI_convergence_uniform_output`: noise-adaptive expected
  gradient norm bounds $\mathcal{O}(\ln^{3/2}(e + T) T^{-1/2} + \sigma^{1/3} \ln(e + T) T^{-1/3})$
  for both the Cesàro average and an independent uniform random iterate $X_R$.

## Source correspondence

* `lemma:weighted:bridge:MuonI` (`main.tex:773-776`, proof `app:lemma:weighted:bridge:MuonI` at
  `main.tex:2109-2162`): `optMuonICw`, `optMuonICx`, `optMuonICv`,
  `optMuonI_sqrt_alpha_sum_M_sq_expect_le`.
* `the:it:MuonI` (`main.tex:780-789`, proof `app:the:it:MuonI` at `main.tex:2165-2235`):
  `optMuonICz`, `optMuonICA1`, `optMuonICA2`, `optMuonI_convergence`,
  `optMuonI_convergence_uniform_output`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Convergence Constants for OptMuon-I -/

/-- Constant $C_w := c_0^{-1} (F_1 + c_1 C_c + c_2 C_d)$. -/
noncomputable def optMuonICw (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  (1 / (θ / 2)) * (F₁ + ((n : ℝ) * θ / 2) * optMuonICc n L θ hG +
    (L * (n : ℝ) * θ ^ 2 / 2) * optMuonICd n L θ hG)

/-- Unapplied unfolding equation for `optMuonICw`. -/
theorem optMuonICw_def : optMuonICw = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    (1 / (θ / 2)) * (F₁ + ((n : ℝ) * θ / 2) * optMuonICc n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) * optMuonICd n L θ hG) := by rfl

/-- Evaluation of `optMuonICw`. -/
@[simp, grind =] theorem optMuonICw_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonICw n L θ hG F₁ =
    (1 / (θ / 2)) * (F₁ + ((n : ℝ) * θ / 2) * optMuonICc n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) * optMuonICd n L θ hG) := by rfl

/-- Nonnegativity of `optMuonICw` when $L \ge 0$, $\theta > 0$, and $F_1 \ge 0$. -/
theorem optMuonICw_nonneg {n : ℕ} {L θ hG F₁ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ) (hF₁ : 0 ≤ F₁) :
    0 ≤ optMuonICw n L θ hG F₁ := by
  have hc := optMuonICc_nonneg n L θ hG; have hd := optMuonICd_nonneg n L θ hG
  rw [optMuonICw_apply]; positivity

/-- Constant $C_x := 3 c_0^{-2} (F_1^2 + c_1^2 C_u + c_2^2 C_d^2)$. -/
noncomputable def optMuonICx (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  (3 / (θ / 2) ^ 2) * (F₁ ^ 2 + ((n : ℝ) * θ / 2) ^ 2 * optMuonICu n L θ hG +
    (L * (n : ℝ) * θ ^ 2 / 2) ^ 2 * optMuonICd n L θ hG ^ 2)

/-- Unapplied unfolding equation for `optMuonICx`. -/
theorem optMuonICx_def : optMuonICx = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    (3 / (θ / 2) ^ 2) * (F₁ ^ 2 + ((n : ℝ) * θ / 2) ^ 2 * optMuonICu n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) ^ 2 * optMuonICd n L θ hG ^ 2) := by rfl

/-- Evaluation of `optMuonICx`. -/
@[simp, grind =] theorem optMuonICx_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonICx n L θ hG F₁ =
    (3 / (θ / 2) ^ 2) * (F₁ ^ 2 + ((n : ℝ) * θ / 2) ^ 2 * optMuonICu n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) ^ 2 * optMuonICd n L θ hG ^ 2) := by rfl

/-- Nonnegativity of `optMuonICx`. -/
theorem optMuonICx_nonneg (n : ℕ) (L θ hG F₁ : ℝ) : 0 ≤ optMuonICx n L θ hG F₁ := by
  have hu := optMuonICu_nonneg n L θ hG; rw [optMuonICx_apply]; positivity

/-- Weighted bridge constant $C_v := 4 \varpi^2 (C_w + C_x)$, $\varpi = (1 + \hat{G}^2)^{2/3}$. -/
noncomputable def optMuonICv (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  4 * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ 2 * (optMuonICw n L θ hG F₁ + optMuonICx n L θ hG F₁)

/-- Unapplied unfolding equation for `optMuonICv`. -/
theorem optMuonICv_def : optMuonICv = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    4 * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ 2 * (optMuonICw n L θ hG F₁ + optMuonICx n L θ hG F₁) := by
  rfl

/-- Evaluation of `optMuonICv`. -/
@[simp, grind =] theorem optMuonICv_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonICv n L θ hG F₁ =
    4 * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ 2 * (optMuonICw n L θ hG F₁ + optMuonICx n L θ hG F₁) := by
  rfl

/-- Nonnegativity of `optMuonICv` when $L \ge 0$, $\theta > 0$, and $F_1 \ge 0$. -/
theorem optMuonICv_nonneg {n : ℕ} {L θ hG F₁ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ) (hF₁ : 0 ≤ F₁) :
    0 ≤ optMuonICv n L θ hG F₁ := by
  have hw := optMuonICw_nonneg (n := n) (hG := hG) hL hθ hF₁
  have hx := optMuonICx_nonneg n L θ hG F₁; rw [optMuonICv_apply]; positivity

/-- Gradient-energy constant $C_z := \sqrt{2 C_v} + \sqrt{2 C_c} \cdot \varpi^{1/4}$. -/
noncomputable def optMuonICz (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  Real.sqrt (2 * optMuonICv n L θ hG F₁) +
    Real.sqrt (2 * optMuonICc n L θ hG) * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ)

/-- Unapplied unfolding equation for `optMuonICz`. -/
theorem optMuonICz_def : optMuonICz = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    Real.sqrt (2 * optMuonICv n L θ hG F₁) +
      Real.sqrt (2 * optMuonICc n L θ hG) * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) := by rfl

/-- Evaluation of `optMuonICz`. -/
@[simp, grind =] theorem optMuonICz_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonICz n L θ hG F₁ =
    Real.sqrt (2 * optMuonICv n L θ hG F₁) +
      Real.sqrt (2 * optMuonICc n L θ hG) * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) := by rfl

/-- Lower bound $1 \le C_z$ for all parameters. -/
theorem one_le_optMuonICz (n : ℕ) (L θ hG F₁ : ℝ) : 1 ≤ optMuonICz n L θ hG F₁ := by
  have hc : (1 : ℝ) ≤ Real.sqrt (2 * optMuonICc n L θ hG) :=
    Real.one_le_sqrt.mpr (by linarith [optMuonICc_ge_768 n L θ hG])
  have hϖ : (1 : ℝ) ≤ ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (Real.one_le_rpow (by nlinarith [sq_nonneg hG]) (by norm_num)) (by norm_num)
  rw [optMuonICz_apply]; nlinarith [Real.sqrt_nonneg (2 * optMuonICv n L θ hG F₁)]

/-- Nonnegativity of `optMuonICz`. -/
theorem optMuonICz_nonneg (n : ℕ) (L θ hG F₁ : ℝ) : 0 ≤ optMuonICz n L θ hG F₁ :=
  zero_le_one.trans (one_le_optMuonICz n L θ hG F₁)

/-- Leading deterministic-rate constant $C_{A,1} := 4 C_z^2$ for OptMuon-I. -/
noncomputable def optMuonICA1 (n : ℕ) (L θ hG F₁ : ℝ) : ℝ := 4 * optMuonICz n L θ hG F₁ ^ 2

/-- Unapplied unfolding equation for `optMuonICA1`. -/
theorem optMuonICA1_def :
    optMuonICA1 = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦ 4 * optMuonICz n L θ hG F₁ ^ 2 := by rfl

/-- Evaluation of `optMuonICA1`. -/
@[simp, grind =] theorem optMuonICA1_apply (n : ℕ) (L θ hG F₁ : ℝ) :
    optMuonICA1 n L θ hG F₁ = 4 * optMuonICz n L θ hG F₁ ^ 2 := by rfl

/-- Nonnegativity of `optMuonICA1`. -/
theorem optMuonICA1_nonneg (n : ℕ) (L θ hG F₁ : ℝ) : 0 ≤ optMuonICA1 n L θ hG F₁ := by
  rw [optMuonICA1_apply]; positivity

/-- Leading stochastic-rate constant $C_{A,2} := 2 C_z$ for OptMuon-I. -/
noncomputable def optMuonICA2 (n : ℕ) (L θ hG F₁ : ℝ) : ℝ := 2 * optMuonICz n L θ hG F₁

/-- Unapplied unfolding equation for `optMuonICA2`. -/
theorem optMuonICA2_def :
    optMuonICA2 = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦ 2 * optMuonICz n L θ hG F₁ := by rfl

/-- Evaluation of `optMuonICA2`. -/
@[simp, grind =] theorem optMuonICA2_apply (n : ℕ) (L θ hG F₁ : ℝ) :
    optMuonICA2 n L θ hG F₁ = 2 * optMuonICz n L θ hG F₁ := by rfl

/-- Nonnegativity of `optMuonICA2`. -/
theorem optMuonICA2_nonneg (n : ℕ) (L θ hG F₁ : ℝ) : 0 ≤ optMuonICA2 n L θ hG F₁ := by
  have := optMuonICz_nonneg n L θ hG F₁; rw [optMuonICA2_apply]; positivity

/-! ### 2. Private Analytic and Moment Helpers -/

private lemma int_of_sm_nn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} {C : ℝ} (hsm : StronglyMeasurable g) (hnn : ∀ ω, 0 ≤ g ω)
    (hbd : ∀ᵐ ω ∂μ, g ω ≤ C) : Integrable g μ :=
  optMuonI_integrable_of_sm_ae_bound hsm (by
    filter_upwards [hbd] with ω hω; rwa [abs_of_nonneg (hnn ω)])

private lemma int_sq_of_sm_nn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} {C : ℝ} (hsm : StronglyMeasurable g) (hnn : ∀ ω, 0 ≤ g ω)
    (hbd : ∀ᵐ ω ∂μ, g ω ≤ C) : Integrable (fun ω ↦ g ω ^ 2) μ :=
  int_of_sm_nn (hsm.pow 2) (fun _ ↦ sq_nonneg _)
    (by filter_upwards [hbd] with ω hω; exact pow_le_pow_left₀ (hnn ω) hω 2)

private lemma int_sqrt_of_sm_nn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} {C : ℝ} (hsm : StronglyMeasurable g) (hbd : ∀ᵐ ω ∂μ, g ω ≤ C) :
    Integrable (fun ω ↦ Real.sqrt (g ω)) μ :=
  int_of_sm_nn (Real.continuous_sqrt.comp_stronglyMeasurable hsm) (fun _ ↦ Real.sqrt_nonneg _)
    (by filter_upwards [hbd] with ω hω; exact Real.sqrt_le_sqrt hω)

private lemma int_rpow_of_sm_nn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} {C p : ℝ} (hp : 0 ≤ p) (hsm : StronglyMeasurable g) (hnn : ∀ ω, 0 ≤ g ω)
    (hbd : ∀ᵐ ω ∂μ, g ω ≤ C) : Integrable (fun ω ↦ g ω ^ p) μ :=
  int_of_sm_nn (hsm.measurable.pow_const p).stronglyMeasurable (fun ω ↦ Real.rpow_nonneg (hnn ω) p)
    (by filter_upwards [hbd] with ω hω; exact Real.rpow_le_rpow (hnn ω) hω hp)

private lemma integral_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {C : ℝ} (hg : Integrable g μ)
    (hbd : ∀ᵐ ω ∂μ, g ω ≤ C) : ∫ ω, g ω ∂μ ≤ C := by
  simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using
    integral_mono_ae hg (integrable_const C) hbd

private lemma sum_Icc_sq_le_mul {α : Type*} [NormedAddCommGroup α] {T : ℕ} {f : ℕ → α} {C : ℝ}
    (hf : ∀ t ∈ Icc 1 T, ‖f t‖ ≤ C) : ∑ t ∈ Icc 1 T, ‖f t‖ ^ 2 ≤ (T : ℝ) * C ^ 2 := by
  have hc : (Icc 1 T).card = T := by simp [Nat.card_Icc]
  simpa only [Finset.sum_const, nsmul_eq_mul, hc] using
    Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hf t ht) 2

private lemma sum_Icc_mul_le_sum {T : ℕ} {w a : ℕ → ℝ} (hw : ∀ t ∈ Icc 1 T, w t ≤ 1)
    (ha : ∀ t ∈ Icc 1 T, 0 ≤ a t) : ∑ t ∈ Icc 1 T, w t * a t ≤ ∑ t ∈ Icc 1 T, a t :=
  Finset.sum_le_sum fun t ht ↦
    (mul_le_mul_of_nonneg_right (hw t ht) (ha t ht)).trans_eq (one_mul _)

private lemma sum_norm_sq_le_two {E : Type*} [SeminormedAddCommGroup E] {T : ℕ}
    {f g h : ℕ → E} (hfg : ∀ t ∈ Icc 1 T, ‖f t‖ ≤ ‖g t‖ + ‖h t‖) :
    ∑ t ∈ Icc 1 T, ‖f t‖ ^ 2 ≤ 2 * ∑ t ∈ Icc 1 T, ‖g t‖ ^ 2 + 2 * ∑ t ∈ Icc 1 T, ‖h t‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t ht ↦ by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hfg t ht) 2, sq_nonneg (‖g t‖ - ‖h t‖)]

private lemma integral_le_mul_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} {h f g : Ω → ℝ} (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hpw : ∀ ω, h ω ≤ a * f ω + b * g ω) :
    ∫ ω, h ω ∂μ ≤ a * (∫ ω, f ω ∂μ) + b * (∫ ω, g ω ∂μ) := by
  have hr : Integrable (fun ω ↦ a * f ω + b * g ω) μ := (hf.const_mul a).add (hg.const_mul b)
  have hm := integral_mono hh hr hpw
  rwa [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul] at hm

private lemma integral_le_const_add_mul_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b c d : ℝ} {h f g : Ω → ℝ}
    (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hpw : ∀ ω, h ω ≤ d * (a + b * f ω + c * g ω)) :
    ∫ ω, h ω ∂μ ≤ d * (a + b * (∫ ω, f ω ∂μ) + c * (∫ ω, g ω ∂μ)) := by
  have h1 : Integrable (fun ω ↦ a + b * f ω) μ := (integrable_const a).add (hf.const_mul b)
  have h2 : Integrable (fun ω ↦ a + b * f ω + c * g ω) μ := h1.add (hg.const_mul c)
  have hm := integral_mono hh (h2.const_mul d) hpw
  rwa [integral_const_mul, integral_add h1 (hg.const_mul c),
    integral_add (integrable_const a) (hf.const_mul b), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul, integral_const_mul] at hm

private lemma sum_Icc_telescope (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, (g (t + 1) - g t) = g (T + 1) - g 1 := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), ih]; ring

private lemma integral_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (hA_nn : ∀ ω, 0 ≤ A ω) (hB_nn : ∀ ω, 0 ≤ B ω)
    (hA_int : Integrable A μ) (hB_int : Integrable B μ)
    (hAB_int : Integrable (fun ω ↦ Real.sqrt (A ω * B ω)) μ) :
    ∫ ω, Real.sqrt (A ω * B ω) ∂μ ≤ Real.sqrt ((∫ ω, A ω ∂μ) * (∫ ω, B ω ∂μ)) := by
  have hEA : 0 ≤ ∫ ω, A ω ∂μ := integral_nonneg hA_nn
  have hEB : 0 ≤ ∫ ω, B ω ∂μ := integral_nonneg hB_nn
  rcases hEA.eq_or_lt with hA0 | hApos
  · have h0 : (fun ω ↦ Real.sqrt (A ω * B ω)) =ᵐ[μ] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg hA_nn hA_int).mp hA0.symm] with ω hω
      simp [hω]
    rw [integral_congr_ae h0]; simp
  rcases hEB.eq_or_lt with hB0 | hBpos
  · have h0 : (fun ω ↦ Real.sqrt (A ω * B ω)) =ᵐ[μ] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg hB_nn hB_int).mp hB0.symm] with ω hω
      simp [hω]
    rw [integral_congr_ae h0]; simp
  let c : ℝ := Real.sqrt (∫ ω, B ω ∂μ) / Real.sqrt (∫ ω, A ω ∂μ)
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
  have hm := integral_le_mul_add_mul (a := c / 2) (b := c⁻¹ / 2) hAB_int hA_int hB_int fun ω ↦ by
    have h3 : Real.sqrt (c * A ω) * Real.sqrt (c⁻¹ * B ω) = Real.sqrt (A ω * B ω) := by
      rw [← Real.sqrt_mul (mul_nonneg hc.le (hA_nn ω))]; congr 1; field_simp [hc.ne']
    nlinarith [sq_nonneg (Real.sqrt (c * A ω) - Real.sqrt (c⁻¹ * B ω)),
      Real.sq_sqrt (mul_nonneg hc.le (hA_nn ω)),
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hc.le) (hB_nn ω))]
  refine hm.trans_eq ?_
  have hsA := Real.sqrt_pos.mpr hApos; have hsB := Real.sqrt_pos.mpr hBpos
  rw [Real.sqrt_mul hApos.le]; dsimp only [c]; field_simp [hsA.ne', hsB.ne']
  rw [Real.sq_sqrt hApos.le, Real.sq_sqrt hBpos.le]; ring

private lemma integral_rpow_le_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ)
    (hXp_int : Integrable (fun ω ↦ X ω ^ p) μ) : ∫ ω, X ω ^ p ∂μ ≤ (∫ ω, X ω ∂μ) ^ p := by
  have hE : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg hX_nn
  rcases hE.eq_or_lt with hE0 | hEpos
  · have h0 : (fun ω ↦ X ω ^ p) =ᵐ[μ] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg hX_nn hX_int).mp hE0.symm] with ω hω
      simp [hω, Real.zero_rpow hp0.ne']
    rw [integral_congr_ae h0, ← hE0]; simp [Real.zero_rpow hp0.ne']
  set E : ℝ := ∫ ω, X ω ∂μ; have hEp : 0 < E ^ p := Real.rpow_pos_of_pos hEpos p
  have hm := integral_le_const_add_mul_add_mul (a := 1 - p) (b := p / E) (c := 0) (d := E ^ p)
    hXp_int hX_int hX_int fun ω ↦ by
      have ham := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1.le)
        (div_nonneg (hX_nn ω) hEpos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (hX_nn ω) hEpos.le] at ham
      have hmul := mul_le_mul_of_nonneg_left ham hEp.le
      rw [mul_div_cancel₀ _ hEp.ne'] at hmul; exact hmul.trans_eq (by ring)
  refine hm.trans_eq ?_; change E ^ p * (1 - p + (p / E) * E + 0 * E) = E ^ p
  rw [div_mul_cancel₀ _ hEpos.ne']; ring

private lemma add_rpow_le_rpow_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  have hterm : ∀ {x : ℝ}, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ (x / (a + b)) ^ p := fun hx hxab ↦ by
    rcases hx.eq_or_lt with rfl | hxpos
    · simp [Real.zero_rpow hp0.ne']
    · simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hxpos hpos) ((div_le_one hpos).mpr hxab) hp1
  have h1 := hterm ha (by linarith); have h2 := hterm hb (by linarith)
  rw [Real.div_rpow ha hpos.le] at h1; rw [Real.div_rpow hb hpos.le] at h2
  have hsum : (1 : ℝ) ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
    rw [add_div]; linarith
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos p)).mp hsum |>.trans_eq' (one_mul _)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

section OptMuonIHelpers

variable {Ω Ξ : Type*} {m n : ℕ}
  {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
  {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
  {θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}

private lemma optMuonIGamma_pos {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    0 < optMuonIGamma sgrad orth θ X₁ ξ t ω := by
  rw [optMuonIGamma_eq sgrad orth θ X₁ ξ ht ω]
  have hs : 0 ≤ ∑ j ∈ Icc 1 t, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
      ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
  exact lt_min (Real.sqrt_pos.mpr (optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω))
    (Real.rpow_pos_of_pos (by linarith) _)

private lemma ae_sum_Icc_M_sq_le [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω}
    {𝒟 : Measure Ξ} {hG : ℝ} (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      (T : ℝ) * (2 * (T : ℝ) * hG) ^ 2 := by
  have hhG : 0 ≤ hG := (isBoundedStochGrad_iff.mp hBG).1.le
  filter_upwards [optMuonI_ae_norm_M_le (T := T) hBG hIID] with ω hM
  exact sum_Icc_sq_le_mul fun t ht ↦ (hM t (Finset.mem_Icc.mp ht).2).trans (by
    have : (t : ℝ) ≤ T := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2; nlinarith)

private lemma ae_sum_Icc_S_sq_le [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω}
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {σ hG : ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Icc 1 T, ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      (T : ℝ) * ((2 * (T : ℝ) + 1) * hG) ^ 2 := by
  filter_upwards [(Icc 1 T).eventually_all.mpr fun t ht ↦
    optMuonIS_norm_le_ae (orth := orth) θ X₁ hsgrad_meas hVar hBG hIID T t
      (Finset.mem_Icc.mp ht).2] with ω hS
  exact sum_Icc_sq_le_mul hS

/-! ### 3. Weighted Momentum-Energy Bridge (`lemma:weighted:bridge:MuonI`) -/

private lemma optMuonI_bridge_pathwise {T : ℕ} {hG : ℝ} {ω : Ω} (hT : 1 ≤ T)
    (hprelim : ∀ k t, 1 ≤ k → k ≤ t → t ≤ T →
      optMuonIAlpha sgrad orth θ X₁ ξ t ω / optMuonIAlpha sgrad orth θ X₁ ξ k ω ≤
        (1 + hG ^ 2) ^ (2 / 3 : ℝ) ∧
      optMuonIGamma sgrad orth θ X₁ ξ t ω / optMuonIGamma sgrad orth θ X₁ ξ k ω ≤
        Real.sqrt ((1 + hG ^ 2) ^ (2 / 3 : ℝ))) :
    let W := ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ t ω *
      ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) *
        ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      4 * ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ 2 * (W + W ^ 2) := by
  intro W
  set α : ℕ → ℝ := fun t ↦ optMuonIAlpha sgrad orth θ X₁ ξ t ω
  set γ : ℕ → ℝ := fun t ↦ optMuonIGamma sgrad orth θ X₁ ξ t ω
  set M_sum : ℝ := ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2
  set ϖ : ℝ := (1 + hG ^ 2) ^ (2 / 3 : ℝ); set X : ℝ := Real.sqrt (α T) * M_sum
  have hϖ1 : 1 ≤ ϖ := Real.one_le_rpow (by nlinarith [sq_nonneg hG]) (by norm_num)
  have hsϖ1 : 1 ≤ Real.sqrt ϖ := Real.one_le_sqrt.mpr hϖ1
  have hαT_pos := optMuonIAlpha_pos sgrad orth θ X₁ ξ T ω
  have hαT_le1 := optMuonIAlpha_le_one sgrad orth θ X₁ ξ T ω
  have hsαT_pos := Real.sqrt_pos.mpr hαT_pos
  have hγT_pos : 0 < γ T := optMuonIGamma_pos hT ω
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun t _ ↦
    mul_nonneg (optMuonIGamma_nonneg sgrad orth θ X₁ ξ t ω) (sq_nonneg _)
  have hX_nn : 0 ≤ X := mul_nonneg hsαT_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hstep1 : X ≤ Real.sqrt ϖ * W * (Real.sqrt (α T) / γ T) := by
    have hγM : γ T * M_sum ≤ Real.sqrt ϖ * W := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
      have hrat := (div_le_iff₀ (optMuonIGamma_pos (sgrad := sgrad) (orth := orth) (θ := θ)
        (X₁ := X₁) (ξ := ξ) ht1 ω)).mp (hprelim t T ht1 htT le_rfl).2
      exact (mul_le_mul_of_nonneg_right hrat (sq_nonneg _)).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_right hγM (div_nonneg hsαT_pos.le hγT_pos.le)
    have hL : γ T * M_sum * (Real.sqrt (α T) / γ T) = X := by
      dsimp only [X]; field_simp [hγT_pos.ne']
    linarith
  set D : ℝ := 1 + ∑ j ∈ Icc 1 T, (Real.sqrt (α j))⁻¹ * ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2
  have hD_ge1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _))
  have hstep2 : Real.sqrt (α T) / γ T ≤ max 1 (Real.sqrt (α T) * Real.sqrt D) := by
    dsimp only [γ]; rw [optMuonIGamma_eq sgrad orth θ X₁ ξ hT ω, Real.rpow_neg (by linarith),
      ← Real.sqrt_eq_rpow]
    rcases le_total (Real.sqrt (α T)) (Real.sqrt D)⁻¹ with hcmp | hcmp
    · rw [min_eq_left hcmp, div_self hsαT_pos.ne']; exact le_max_left _ _
    · rw [min_eq_right hcmp, div_inv_eq_mul]; exact le_max_right _ _
  have hD_le : D ≤ Real.sqrt ϖ * (1 + (Real.sqrt (α T))⁻¹ * M_sum) := by
    have hsum : ∑ j ∈ Icc 1 T, (Real.sqrt (α j))⁻¹ * ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 ≤
        Real.sqrt ϖ * ((Real.sqrt (α T))⁻¹ * M_sum) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjT⟩
      have hsαj_pos := Real.sqrt_pos.mpr (optMuonIAlpha_pos sgrad orth θ X₁ ξ j ω)
      have hrat := Real.sqrt_le_sqrt (hprelim j T hj1 hjT le_rfl).1
      rw [Real.sqrt_div hαT_pos.le] at hrat
      have hinv : (Real.sqrt (α j))⁻¹ ≤ Real.sqrt ϖ * (Real.sqrt (α T))⁻¹ := by
        dsimp only [α]
        calc (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹
            = (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) /
                Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω)) *
                (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω))⁻¹ := by
              field_simp [hsαT_pos.ne', hsαj_pos.ne']
          _ ≤ Real.sqrt ϖ * (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω))⁻¹ :=
              mul_le_mul_of_nonneg_right hrat (inv_nonneg.mpr hsαT_pos.le)
      exact (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)).trans_eq (by ring)
    dsimp only [D]; nlinarith
  have hstep3 : Real.sqrt (α T) * Real.sqrt D ≤ Real.sqrt ϖ * Real.sqrt (α T + X) := by
    have hsD := Real.sqrt_le_sqrt hD_le; rw [Real.sqrt_mul (Real.sqrt_nonneg ϖ)] at hsD
    have h1 : Real.sqrt D ≤ Real.sqrt ϖ * Real.sqrt (1 + (Real.sqrt (α T))⁻¹ * M_sum) :=
      hsD.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) (Real.sqrt_nonneg _))
    have h2 : Real.sqrt (α T) * Real.sqrt (1 + (Real.sqrt (α T))⁻¹ * M_sum) =
        Real.sqrt (α T + X) := by
      rw [← Real.sqrt_mul hαT_pos.le]; congr 1; dsimp only [X, α]
      rw [mul_add, mul_one, ← mul_assoc,
        show optMuonIAlpha sgrad orth θ X₁ ξ T ω *
          (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω))⁻¹ =
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) by
          field_simp [hsαT_pos.ne']; exact (Real.sq_sqrt hαT_pos.le).symm]
    exact (mul_le_mul_of_nonneg_left h1 hsαT_pos.le).trans_eq (by rw [← h2]; ring)
  have hmax : max 1 (Real.sqrt (α T) * Real.sqrt D) ≤ Real.sqrt ϖ * (2 * max 2 (Real.sqrt X)) := by
    refine max_le (by nlinarith [le_max_left (2 : ℝ) (Real.sqrt X)])
      (hstep3.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg ϖ)))
    have h1 : Real.sqrt (α T + X) ≤ 1 + Real.sqrt X := by
      simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (by linarith : α T + X ≤ 1 + X)).trans
        (sqrt_add_le_sqrt_add_sqrt zero_le_one hX_nn)
    rcases le_total (Real.sqrt X) 2 with hle | hge
    · rw [max_eq_left hle]; linarith
    · rw [max_eq_right hge]; linarith
  have hX_self : X ≤ 2 * ϖ * W * max 2 (Real.sqrt X) :=
    (hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hmax)
      (mul_nonneg (Real.sqrt_nonneg ϖ) hW_nn))).trans_eq (by
        rw [show Real.sqrt ϖ * W * (Real.sqrt ϖ * (2 * max 2 (Real.sqrt X))) =
          2 * (Real.sqrt ϖ * Real.sqrt ϖ) * W * max 2 (Real.sqrt X) by ring,
          Real.mul_self_sqrt (by linarith)])
  rcases le_total (Real.sqrt X) 2 with hle | hge
  · rw [max_eq_left hle] at hX_self
    nlinarith [sq_nonneg W, mul_nonneg (show 0 ≤ ϖ - 1 by linarith) hW_nn]
  · rw [max_eq_right hge] at hX_self
    have hsX_le : Real.sqrt X ≤ 2 * ϖ * W := by nlinarith [Real.sq_sqrt hX_nn]
    have hX_sq : X ≤ 4 * ϖ ^ 2 * W ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg X) hsX_le 2
      rw [Real.sq_sqrt hX_nn] at this; linarith
    nlinarith [mul_nonneg (show 0 ≤ 4 * ϖ ^ 2 by positivity) hW_nn]

private lemma inv_sqrt_optMuonIAlpha_le_one_add_G_rpow (T : ℕ) (ω : Ω) :
    (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω))⁻¹ ≤
      (1 + ∑ t ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ t ω‖ ^ 2) ^ (1 / 3 : ℝ) := by
  let g : ℕ → ℝ := fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖
  have hN := runningMaxSq_nonneg g (T - 1); have hS := runningSumSq_nonneg g (T - 1)
  have hS_mono := runningSumSq_mono g (Nat.sub_le T 1)
  have hinv_le : (optMuonIAlpha sgrad orth θ X₁ ξ T ω)⁻¹ ≤
      (1 + runningSumSq g T) ^ (2 / 3 : ℝ) := by
    rw [optMuonIAlpha_eq_rho, rho_def,
      ← Real.inv_rpow (div_nonneg (by linarith) (by linarith)), inv_div]
    exact Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
      ((div_le_self (by linarith) (by linarith)).trans (by linarith)) (by norm_num)
  have hsq := Real.sqrt_le_sqrt hinv_le; rw [Real.sqrt_inv] at hsq
  have hr : Real.sqrt ((1 + runningSumSq g T) ^ (2 / 3 : ℝ)) =
      (1 + runningSumSq g T) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [runningSumSq_nonneg g T])]; norm_num
  rwa [hr, runningSumSq_def] at hsq

end OptMuonIHelpers

/-- Weighted momentum-energy bridge for OptMuon-I:
$\mathbb{E}\bigl[\sqrt{\alpha_T}\sum_{t=1}^T \|M_t\|_F^2\bigr] \le C_v \ln^2(e + T)$ for all
$T \in \mathbb{N}$. -/
theorem optMuonI_sqrt_alpha_sum_M_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    [IsProbabilityMeasure 𝒟] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} (hθ : 0 < θ) {σ hG fStar : ℝ} (hLower : IsLowerBounded f fStar)
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∫ ω, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) *
        ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      optMuonICv n L θ hG (f X₁ - fStar) * Real.log (Real.exp 1 + T) ^ 2 := by
  have hF₁ : 0 ≤ f X₁ - fStar := sub_nonneg.mpr ((isLowerBounded_iff.mp hLower) X₁)
  have hL : 0 ≤ L := (isIndividualSmooth_iff.mp hsmooth).1
  by_cases hT0 : T = 0
  · subst hT0; simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, mul_zero, integral_zero]
    exact mul_nonneg (optMuonICv_nonneg hL hθ hF₁) (sq_nonneg _)
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
  let ℱ := sampleFiltration ξ hIID.measurable
  have hlip := hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad hlip
  set F₁ : ℝ := f X₁ - fStar; set c0 : ℝ := θ / 2
  set c1 : ℝ := (n : ℝ) * θ / 2; set c2 : ℝ := L * (n : ℝ) * θ ^ 2 / 2
  have hc0 : 0 < c0 := by dsimp only [c0]; linarith
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp only [c2]; positivity
  let U : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T,
    optMuonIGamma sgrad orth θ X₁ ξ t ω * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2
  let W : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T,
    optMuonIGamma sgrad orth θ X₁ ξ t ω * ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2
  let DM : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T,
    optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 * ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2
  let Xm : Ω → ℝ := fun ω ↦ Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) *
    ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2
  have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (optMuonIGamma_nonneg sgrad orth θ X₁ ξ t ω) (sq_nonneg _)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (optMuonIGamma_nonneg sgrad orth θ X₁ ξ t ω) (sq_nonneg _)
  have hDM_nn : ∀ ω, 0 ≤ DM ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hγ_sm := fun t ↦ (stronglyMeasurable_optMuonIGamma hsgrad_meas horth.measurable θ X₁
    hIID.measurable t).mono (ℱ.le t)
  have hM_sm := fun t ↦ (continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIM
    hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t))).pow 2
  have hS_sm := fun t ↦ (continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIS
    hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t))).pow 2
  have hW_sm : StronglyMeasurable W := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
    (hγ_sm t).mul (hM_sm t)
  have hDM_sm : StronglyMeasurable DM := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
    ((hγ_sm t).pow 2).mul (hM_sm t)
  have hU_sm : StronglyMeasurable U := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
    (hγ_sm t).mul (hS_sm t)
  have hXm_sm : StronglyMeasurable Xm := (Real.continuous_sqrt.comp_stronglyMeasurable
    ((stronglyMeasurable_optMuonIAlpha hsgrad_meas horth.measurable θ X₁ hIID.measurable T).mono
      (ℱ.le (T - 1)))).mul (Finset.stronglyMeasurable_fun_sum _ fun t _ ↦ hM_sm t)
  have hM_bdd := ae_sum_Icc_M_sq_le (orth := orth) (θ := θ) (X₁ := X₁) hBG hIID T
  have hW_bdd : ∀ᵐ ω ∂μ, W ω ≤ (T : ℝ) * (2 * (T : ℝ) * hG) ^ 2 := by
    filter_upwards [hM_bdd] with ω hω
    exact (sum_Icc_mul_le_sum (fun t _ ↦ optMuonIGamma_le_one sgrad orth θ X₁ ξ t ω)
      (fun _ _ ↦ sq_nonneg _)).trans hω
  have hW_int := int_of_sm_nn hW_sm hW_nn hW_bdd; have hW2_int := int_sq_of_sm_nn hW_sm hW_nn hW_bdd
  have hXm_int : Integrable Xm μ := int_of_sm_nn hXm_sm
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by
      filter_upwards [hM_bdd] with ω hω
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr
        (optMuonIAlpha_le_one sgrad orth θ X₁ ξ T ω))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ((one_mul _).trans_le hω))
  have hU_bdd : ∀ᵐ ω ∂μ, U ω ≤ (T : ℝ) * ((2 * (T : ℝ) + 1) * hG) ^ 2 := by
    filter_upwards [ae_sum_Icc_S_sq_le (orth := orth) (θ := θ) (X₁ := X₁) hsgrad_meas hVar hBG
      hIID T] with ω hω
    exact (sum_Icc_mul_le_sum (fun t _ ↦ optMuonIGamma_le_one sgrad orth θ X₁ ξ t ω)
      (fun _ _ ↦ sq_nonneg _)).trans hω
  have hU_int := int_of_sm_nn hU_sm hU_nn hU_bdd; have hU2_int := int_sq_of_sm_nn hU_sm hU_nn hU_bdd
  have hDM_ae := optMuonI_sum_gamma_sq_M_sq_le (θ := θ) (X₁ := X₁) hsmooth hBG horth hIID T
  have hDM_int := int_of_sm_nn hDM_sm hDM_nn hDM_ae
  have hDM2_int := int_sq_of_sm_nn hDM_sm hDM_nn hDM_ae
  have hW_pw : ∀ ω, W ω ≤ (1 / c0) * (F₁ + c1 * U ω + c2 * DM ω) := fun ω ↦ by
    have hsum := Finset.sum_le_sum (s := Icc 1 T) fun t ht ↦
      optMuonI_one_step_descent_pointwise (sgrad := sgrad) (ξ := ξ) (X₁ := X₁)
        (Finset.mem_Icc.mp ht).1 hθ.le hlip horth ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_Icc_telescope (fun t ↦ f (optMuonIX sgrad orth θ X₁ ξ t ω)) T, optMuonIX_one] at hsum
    simp_rw [mul_assoc, ← Finset.mul_sum] at hsum; rw [← mul_assoc L (n : ℝ)] at hsum
    have hlow : fStar ≤ f (optMuonIX sgrad orth θ X₁ ξ (T + 1) ω) :=
      (isLowerBounded_iff.mp hLower) _
    have hcW : c0 * W ω ≤ F₁ + c1 * U ω + c2 * DM ω := by
      dsimp only [F₁, c0, c1, c2, W, U, DM]; linarith
    have := mul_le_mul_of_nonneg_left hcW (inv_nonneg.mpr hc0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul] at this; rwa [one_div]
  have hlogT := optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)
  have hS_bd := optMuonI_sum_gamma_S_sq_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth
    hsgrad_meas hIID T
  have hEU := hS_bd.1.trans hS_bd.2
  have hEU2 := optMuonI_U_sq_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth hsgrad_meas hIID T
  have hEDM := integral_le_of_ae_le hDM_int hDM_ae
  have hEDM2 : ∫ ω, DM ω ^ 2 ∂μ ≤
      optMuonICd n L θ hG ^ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 :=
    integral_le_of_ae_le hDM2_int (by
      filter_upwards [hDM_ae] with ω hω
      exact (pow_le_pow_left₀ (hDM_nn ω) hω 2).trans_eq (mul_pow ..))
  have hEW : ∫ ω, W ω ∂μ ≤ optMuonICw n L θ hG F₁ * Real.log (Real.exp 1 + (T : ℝ)) := by
    have hm := integral_le_const_add_mul_add_mul (a := F₁) (b := c1) (c := c2) (d := 1 / c0)
      hW_int hU_int hDM_int hW_pw
    have hcomb : F₁ + c1 * (∫ ω, U ω ∂μ) + c2 * (∫ ω, DM ω ∂μ) ≤
        (F₁ + c1 * optMuonICc n L θ hG + c2 * optMuonICd n L θ hG) *
          Real.log (Real.exp 1 + (T : ℝ)) := by
      nlinarith [le_mul_of_one_le_right hF₁ hlogT, mul_le_mul_of_nonneg_left hEU hc1,
        mul_le_mul_of_nonneg_left hEDM hc2]
    rw [optMuonICw_apply]
    exact hm.trans ((mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring))
  have hEW2 : ∫ ω, W ω ^ 2 ∂μ ≤ optMuonICx n L θ hG F₁ * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    have hm := integral_le_const_add_mul_add_mul (a := F₁ ^ 2) (b := c1 ^ 2) (c := c2 ^ 2)
      (d := 3 / c0 ^ 2) hW2_int hU2_int hDM2_int fun ω ↦ by
        have hsq := pow_le_pow_left₀ (hW_nn ω) (hW_pw ω) 2
        have h3 : (F₁ + c1 * U ω + c2 * DM ω) ^ 2 ≤
            3 * (F₁ ^ 2 + c1 ^ 2 * U ω ^ 2 + c2 ^ 2 * DM ω ^ 2) := by
          nlinarith [sq_nonneg (F₁ - c1 * U ω), sq_nonneg (F₁ - c2 * DM ω),
            sq_nonneg (c1 * U ω - c2 * DM ω)]
        rw [mul_pow, one_div, inv_pow] at hsq
        exact hsq.trans ((mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (sq_nonneg c0))).trans_eq
          (by ring))
    have hcomb : F₁ ^ 2 + c1 ^ 2 * (∫ ω, U ω ^ 2 ∂μ) + c2 ^ 2 * (∫ ω, DM ω ^ 2 ∂μ) ≤
        (F₁ ^ 2 + c1 ^ 2 * optMuonICu n L θ hG + c2 ^ 2 * optMuonICd n L θ hG ^ 2) *
          Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
      nlinarith [le_mul_of_one_le_right (sq_nonneg F₁) (show 1 ≤ Real.log (Real.exp 1 + (T : ℝ)) ^ 2
        by nlinarith), mul_le_mul_of_nonneg_left hEU2 (sq_nonneg c1),
        mul_le_mul_of_nonneg_left hEDM2 (sq_nonneg c2)]
    rw [optMuonICx_apply]
    exact hm.trans ((mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring))
  set ϖ : ℝ := (1 + hG ^ 2) ^ (2 / 3 : ℝ)
  have hXm_le : ∫ ω, Xm ω ∂μ ≤ 4 * ϖ ^ 2 * ((∫ ω, W ω ∂μ) + ∫ ω, W ω ^ 2 ∂μ) := by
    have hWW2 : Integrable (fun ω ↦ W ω + W ω ^ 2) μ := hW_int.add hW2_int
    have hm := integral_mono_ae hXm_int (hWW2.const_mul (4 * ϖ ^ 2)) (by
      filter_upwards [optMuonI_prelim_bounds (T := T) (θ := θ) (X₁ := X₁) (orth := orth)
        hsgrad_meas hVar hBG hIID] with ω hpre
      exact optMuonI_bridge_pathwise hT1 hpre.2)
    rwa [integral_const_mul, integral_add hW_int hW2_int] at hm
  have hsum_le : (∫ ω, W ω ∂μ) + ∫ ω, W ω ^ 2 ∂μ ≤
      (optMuonICw n L θ hG F₁ + optMuonICx n L θ hG F₁) * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (Real.exp 1 + (T : ℝ)) ≤
      Real.log (Real.exp 1 + (T : ℝ)) ^ 2 by nlinarith)
      (optMuonICw_nonneg (n := n) (hG := hG) hL hθ hF₁)]
  rw [optMuonICv_apply]
  exact hXm_le.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))

/-! ### 4. Convergence Guarantee (`the:it:MuonI`) -/

private lemma optMuonI_self_consistent_Z {Z Cz L_log T σ : ℝ}
    (hZ : 0 ≤ Z) (hCz : 1 ≤ Cz) (hL : 1 ≤ L_log) (hT : 0 ≤ T)
    (hineq : Z ≤ 1 + 2 * (Cz ^ (2 / 3 : ℝ) * L_log ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ)) +
      2 * (T * σ ^ 2) ^ (1 / 3 : ℝ)) :
    Z ≤ 4 * (T * σ ^ 2) ^ (1 / 3 : ℝ) + 10 * Cz * L_log := by
  set P : ℝ := 1 + 2 * (T * σ ^ 2) ^ (1 / 3 : ℝ)
  set Q : ℝ := 2 * Cz ^ (2 / 3 : ℝ) * L_log ^ (2 / 3 : ℝ)
  have hP0 : 0 ≤ P := by dsimp only [P]; positivity
  have hstep : Z ≤ 2 * P + 8 * Cz * L_log := by
    rcases le_total (Q * Z ^ (1 / 3 : ℝ)) P with hle | hge
    · have : Z ≤ 2 * P := by dsimp only [P, Q] at hle ⊢; linarith
      nlinarith
    · have hZQ : Z ≤ 2 * Q * Z ^ (1 / 3 : ℝ) := by dsimp only [P, Q] at hge ⊢; linarith
      rcases hZ.eq_or_lt with rfl | hZpos
      · positivity
      have hZ23 : Z ^ (2 / 3 : ℝ) ≤ 2 * Q :=
        le_of_mul_le_mul_right ((by rw [← Real.rpow_add hZpos]; norm_num :
          Z ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ) = Z).trans_le hZQ) (Real.rpow_pos_of_pos hZpos _)
      have hZ_le : Z ≤ (2 * Q) ^ (3 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hZ _) hZ23 (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rwa [← Real.rpow_mul hZ, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
          Real.rpow_one] at h1
      have h2Q : (2 * Q) ^ (3 / 2 : ℝ) = 8 * Cz * L_log := by
        dsimp only [Q]
        rw [show 2 * (2 * Cz ^ (2 / 3 : ℝ) * L_log ^ (2 / 3 : ℝ)) =
            (4 : ℝ) * (Cz ^ (2 / 3 : ℝ) * L_log ^ (2 / 3 : ℝ)) by ring,
          Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
          show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num]
        norm_num; ring
      linarith
  dsimp only [P] at hstep; nlinarith

/-- Noise-adaptive convergence guarantee for OptMuon-I: for every $T \ge 1$,
$$\mathbb{E}\left[\frac{1}{T}\sum_{t=1}^T \|\nabla f(X_t)\|_F\right] \le
C_{A,1} \frac{\ln^{3/2}(e + T)}{T^{1/2}} + C_{A,2} \frac{\sigma^{1/3}\ln(e + T)}{T^{1/3}}.$$ -/
theorem optMuonI_convergence {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} (hθ : 0 < θ) {σ hG fStar : ℝ} (hLower : IsLowerBounded f fStar)
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖ ∂μ ≤
      optMuonICA1 n L θ hG (f X₁ - fStar) *
          Real.log (Real.exp 1 + T) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonICA2 n L θ hG (f X₁ - fStar) * σ ^ (1 / 3 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hlip := hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad hlip
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hL := (isIndividualSmooth_iff.mp hsmooth).1; have hσ := (isUnbiasedBoundedVar_iff.mp hVar).1
  have hF₁ : 0 ≤ f X₁ - fStar := sub_nonneg.mpr ((isLowerBounded_iff.mp hLower) X₁)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogT := optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)
  have hcard : (Icc 1 T).card = T := by simp [Nat.card_Icc]
  set F₁ : ℝ := f X₁ - fStar; set ϖ : ℝ := (1 + hG ^ 2) ^ (2 / 3 : ℝ)
  set L_log : ℝ := Real.log (Real.exp 1 + (T : ℝ))
  let M_sum : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2
  let S_sum : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2
  let G_sum : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ t ω‖ ^ 2
  let g_sum : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖ ^ 2
  let e_sum : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2
  let invA : Ω → ℝ := fun ω ↦ (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω))⁻¹
  let Zf : Ω → ℝ := fun ω ↦ (1 + G_sum ω) ^ (1 / 3 : ℝ)
  have hM_nn : ∀ ω, 0 ≤ M_sum ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_nn : ∀ ω, 0 ≤ S_sum ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG_nn : ∀ ω, 0 ≤ G_sum ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_nn : ∀ ω, 0 ≤ g_sum ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he_nn : ∀ ω, 0 ≤ e_sum ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinvA_nn : ∀ ω, 0 ≤ invA ω := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hS_t_sm := fun t ↦ (continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIS
    hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t))).pow 2
  have he_t_sm := fun t ↦ (continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIEps
    hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t))).pow 2
  have hM_sm : StronglyMeasurable M_sum := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
    (continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIM hsgrad_meas
      horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t))).pow 2
  have hS_sm : StronglyMeasurable S_sum := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦ hS_t_sm t
  have hG_sm : StronglyMeasurable G_sum := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
    (continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIG hsgrad_meas
      horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t))).pow 2
  have hgradX_sm := fun t ↦ continuous_norm.comp_stronglyMeasurable
    (stronglyMeasurable_of_measurable_matrix (hgrad_meas.comp ((stronglyMeasurable_optMuonIX
      hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le (t - 1))).measurable))
  have hg_sm : StronglyMeasurable g_sum := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
    (hgradX_sm t).pow 2
  have he_sm : StronglyMeasurable e_sum := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦ he_t_sm t
  have hα_t_sm := fun t ↦ (stronglyMeasurable_optMuonIAlpha hsgrad_meas horth.measurable θ X₁
    hIID.measurable t).mono (ℱ.le (t - 1))
  have hinvA_sm : StronglyMeasurable invA :=
    ((Real.continuous_sqrt.comp_stronglyMeasurable (hα_t_sm T)).measurable.inv).stronglyMeasurable
  have hinvA_int : Integrable invA μ := int_of_sm_nn hinvA_sm hinvA_nn
    (Eventually.of_forall (inv_sqrt_optMuonIAlpha_le sgrad orth θ X₁ ξ T))
  have hZf_int : Integrable Zf μ := int_rpow_of_sm_nn (by norm_num)
    (stronglyMeasurable_const.add hG_sm) (fun ω ↦ by linarith [hG_nn ω]) (by
      filter_upwards [optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID T] with ω hG_all
      exact add_le_add_right (sum_Icc_sq_le_mul fun t ht ↦ (hG_all t ht).1) 1)
  set Z : ℝ := ∫ ω, Zf ω ∂μ
  have hZ_nn : 0 ≤ Z := integral_nonneg fun ω ↦ Real.rpow_nonneg (by linarith [hG_nn ω]) _
  have hEinvA_le_Z : ∫ ω, invA ω ∂μ ≤ Z := integral_mono hinvA_int hZf_int
    (inv_sqrt_optMuonIAlpha_le_one_add_G_rpow T)
  have hM_bdd := ae_sum_Icc_M_sq_le (orth := orth) (θ := θ) (X₁ := X₁) hBG hIID T
  have hsqM_int := int_sqrt_of_sm_nn hM_sm hM_bdd
  have hαM_int : Integrable (fun ω ↦ Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) * M_sum ω) μ :=
    int_of_sm_nn ((Real.continuous_sqrt.comp_stronglyMeasurable (hα_t_sm T)).mul hM_sm)
      (fun ω ↦ mul_nonneg (Real.sqrt_nonneg _) (hM_nn ω)) (by
        filter_upwards [hM_bdd] with ω hω
        exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr
          (optMuonIAlpha_le_one sgrad orth θ X₁ ξ T ω)) (hM_nn ω)).trans ((one_mul _).trans_le hω))
  have hE_sqM : ∫ ω, Real.sqrt (M_sum ω) ∂μ ≤
      Real.sqrt (optMuonICv n L θ hG F₁) * L_log * Real.sqrt Z := by
    have hrew : (fun ω ↦ Real.sqrt (M_sum ω)) = fun ω ↦
        Real.sqrt ((Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) * M_sum ω) * invA ω) := by
      ext ω; congr 1; dsimp only [invA]
      field_simp [(Real.sqrt_pos.mpr (optMuonIAlpha_pos sgrad orth θ X₁ ξ T ω)).ne']
    have hcs : ∫ ω, Real.sqrt (M_sum ω) ∂μ ≤
        Real.sqrt ((∫ ω, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ T ω) * M_sum ω ∂μ) *
          (∫ ω, invA ω ∂μ)) := by
      rw [hrew]; exact integral_sqrt_mul_le (fun ω ↦ mul_nonneg (Real.sqrt_nonneg _) (hM_nn ω))
        hinvA_nn hαM_int hinvA_int (hrew ▸ hsqM_int)
    have hprod := mul_le_mul (optMuonI_sqrt_alpha_sum_M_sq_expect_le hθ hLower hsmooth hVar hBG
      horth X₁ hsgrad_meas hIID T) hEinvA_le_Z (integral_nonneg hinvA_nn)
      (mul_nonneg (optMuonICv_nonneg hL hθ hF₁) (sq_nonneg _))
    refine hcs.trans ((Real.sqrt_le_sqrt hprod).trans_eq ?_)
    rw [Real.sqrt_mul (mul_nonneg (optMuonICv_nonneg hL hθ hF₁) (sq_nonneg _)),
      Real.sqrt_mul (optMuonICv_nonneg hL hθ hF₁), Real.sqrt_sq (by linarith)]
  have hS_bdd := ae_sum_Icc_S_sq_le (orth := orth) (θ := θ) (X₁ := X₁) hsgrad_meas hVar hBG hIID T
  have hsqS_int := int_sqrt_of_sm_nn hS_sm hS_bdd
  let αS : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
    ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2
  have hαS_int : Integrable αS μ := optMuonI_sum_weight_S_sq_int X₁ (θ := θ) hgrad_meas hsgrad_meas
    horth.measurable hVar hBG hIID T
    (fun t ↦ (Real.continuous_sqrt.comp_stronglyMeasurable
      (stronglyMeasurable_optMuonIAlpha hsgrad_meas horth.measurable θ X₁ hIID.measurable t)).mono
      (ℱ.mono (Nat.sub_le t 1)))
    (fun t ω ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
      (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω)⟩)
  have hαS_sm : StronglyMeasurable αS := Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
    (Real.continuous_sqrt.comp_stronglyMeasurable (hα_t_sm t)).mul (hS_t_sm t)
  have hsqαS_int : Integrable (fun ω ↦ Real.sqrt ((Real.sqrt ϖ * αS ω) * invA ω)) μ :=
    int_sqrt_of_sm_nn ((hαS_sm.const_mul _).mul hinvA_sm) (by
      filter_upwards [hS_bdd] with ω hω
      have hαS_le : αS ω ≤ S_sum ω := sum_Icc_mul_le_sum
        (fun t _ ↦ Real.sqrt_le_one.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω))
        (fun _ _ ↦ sq_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hαS_le.trans hω) (Real.sqrt_nonneg _))
        (inv_sqrt_optMuonIAlpha_le sgrad orth θ X₁ ξ T ω) (hinvA_nn ω) (by positivity))
  have hE_sqS : ∫ ω, Real.sqrt (S_sum ω) ∂μ ≤
      Real.sqrt (optMuonICc n L θ hG) * ϖ ^ (1 / 4 : ℝ) * L_log * Real.sqrt Z := by
    have h1 := integral_mono_ae hsqS_int hsqαS_int (by
      filter_upwards [optMuonI_prelim_bounds (T := T) (θ := θ) (X₁ := X₁) (orth := orth)
        hsgrad_meas hVar hBG hIID] with ω hpre
      refine Real.sqrt_le_sqrt ?_
      have hαT_pos := optMuonIAlpha_pos sgrad orth θ X₁ ξ T ω
      have hsαT_pos := Real.sqrt_pos.mpr hαT_pos
      dsimp only [S_sum, αS, invA]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
      have hsαt_pos := Real.sqrt_pos.mpr (optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω)
      have hrat := Real.sqrt_le_sqrt (hpre.2 t T ht1 htT le_rfl).1
      rw [Real.sqrt_div hαT_pos.le] at hrat
      have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hsαt_pos).mp hrat)
        (inv_nonneg.mpr hsαT_pos.le)
      rw [mul_inv_cancel₀ hsαT_pos.ne'] at h2
      exact (le_mul_of_one_le_left (sq_nonneg _) h2).trans_eq (by ring))
    have hcs := integral_sqrt_mul_le (fun ω ↦ mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))) hinvA_nn
      (hαS_int.const_mul _) hinvA_int hsqαS_int
    rw [integral_const_mul] at hcs
    have hc0 := optMuonICc_nonneg n L θ hG
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left (optMuonI_sum_gamma_S_sq_expect_le (θ := θ)
      (X₁ := X₁) hsmooth hVar hBG horth hsgrad_meas hIID T).2 (Real.sqrt_nonneg ϖ)) hEinvA_le_Z
      (integral_nonneg hinvA_nn) (by positivity)
    have hprod2 : Real.sqrt ϖ * (optMuonICc n L θ hG * L_log) * Z ≤
        Real.sqrt ϖ * (optMuonICc n L θ hG * L_log ^ 2) * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith) hc0) (Real.sqrt_nonneg ϖ)) hZ_nn
    refine (h1.trans (hcs.trans (Real.sqrt_le_sqrt (hprod.trans hprod2)))).trans_eq ?_
    have hss : Real.sqrt (Real.sqrt ϖ) = ϖ ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by dsimp only [ϖ]; positivity)]
      norm_num
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.sqrt_nonneg ϖ),
      Real.sqrt_mul hc0, Real.sqrt_sq (by linarith), hss]; ring
  have hg_ub : ∀ ω, g_sum ω ≤ (T : ℝ) * hG ^ 2 := fun _ ↦ sum_Icc_sq_le_mul fun _ _ ↦ hgrad_bdd _
  have hsqg_int : Integrable (fun ω ↦ Real.sqrt (g_sum ω)) μ :=
    int_sqrt_of_sm_nn hg_sm (Eventually.of_forall hg_ub)
  set A : ℝ := ∫ ω, Real.sqrt (g_sum ω) ∂μ; set Cz : ℝ := optMuonICz n L θ hG F₁
  have hCz1 := one_le_optMuonICz n L θ hG F₁
  have hA_le : A ≤ Cz * L_log * Real.sqrt Z := by
    have hm := integral_le_mul_add_mul hsqg_int hsqM_int hsqS_int (a := Real.sqrt 2)
      (b := Real.sqrt 2) fun ω ↦ by
        have hg_le : g_sum ω ≤ 2 * M_sum ω + 2 * S_sum ω := sum_norm_sq_le_two fun t _ ↦ by
          rw [show gradf (optMuonIX sgrad orth θ X₁ ξ t ω) = optMuonIM sgrad orth θ X₁ ξ t ω -
            optMuonIS gradf sgrad orth θ X₁ ξ t ω by rw [optMuonIS_apply]; abel]
          exact norm_sub_le _ _
        have h1 := (Real.sqrt_le_sqrt hg_le).trans
          (sqrt_add_le_sqrt_add_sqrt (by linarith [hM_nn ω]) (by linarith [hS_nn ω]))
        rwa [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two] at h1
    have h1 := (mul_le_mul_of_nonneg_left hE_sqM (Real.sqrt_nonneg 2)).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, ← Real.sqrt_mul zero_le_two])
    have h2 := (mul_le_mul_of_nonneg_left hE_sqS (Real.sqrt_nonneg 2)).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.sqrt_mul zero_le_two])
    dsimp only [A, Cz]; rw [optMuonICz_apply]; dsimp only [ϖ] at h2; linarith
  have hg13_int : Integrable (fun ω ↦ g_sum ω ^ (1 / 3 : ℝ)) μ :=
    int_rpow_of_sm_nn (p := (1 / 3 : ℝ)) (by norm_num) hg_sm hg_nn
      (Eventually.of_forall hg_ub)
  have he_bdd : ∀ᵐ ω ∂μ, e_sum ω ≤ (T : ℝ) * (2 * hG) ^ 2 := by
    filter_upwards [optMuonI_prelim_bounds (T := T) (θ := θ) (X₁ := X₁) (orth := orth)
      hsgrad_meas hVar hBG hIID] with ω hpre
    exact sum_Icc_sq_le_mul fun t ht ↦ (hpre.1 t ht).1
  have he_int := int_of_sm_nn he_sm he_nn he_bdd
  have he13_int := int_rpow_of_sm_nn (p := (1 / 3 : ℝ)) (by norm_num) he_sm he_nn he_bdd
  have hEe_le : ∫ ω, e_sum ω ∂μ ≤ (T : ℝ) * σ ^ 2 := by
    have hterm_int : ∀ t ∈ Icc 1 T,
        Integrable (fun ω ↦ ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2) μ := fun t ht ↦
      int_of_sm_nn (he_t_sm t) (fun _ ↦ sq_nonneg _) (by
        filter_upwards [optMuonI_prelim_bounds (T := T) (θ := θ) (X₁ := X₁) (orth := orth)
          hsgrad_meas hVar hBG hIID] with ω hpre
        exact pow_le_pow_left₀ (norm_nonneg _) (hpre.1 t ht).1 2)
    dsimp only [e_sum]; rw [integral_finsetSum (Icc 1 T) hterm_int]
    have hsum : ∑ t ∈ Icc 1 T, ∫ ω, ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
        ∑ _ ∈ Icc 1 T, σ ^ 2 := Finset.sum_le_sum fun t ht ↦ by
      have ht1 := (Finset.mem_Icc.mp ht).1
      rw [show (fun ω ↦ ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2) = fun ω ↦
          ‖sgrad (optMuonIX sgrad orth θ X₁ ξ t ω) (ξ t ω) -
            gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖ ^ 2 by
        ext ω; rw [optMuonIEps_apply, optMuonIG_eq sgrad orth θ X₁ ξ ht1 ω]]
      exact integral_norm_sgrad_sub_gradf_sq_le hgrad_meas hsgrad_meas hVar hBG hIID ht1
        (stronglyMeasurable_optMuonIX hsgrad_meas horth.measurable θ X₁ hIID.measurable t)
    simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using hsum
  have hZ_self : Z ≤ 4 * ((T : ℝ) * σ ^ 2) ^ (1 / 3 : ℝ) + 10 * Cz * L_log := by
    have h2_13 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hm := integral_le_const_add_mul_add_mul (a := 1) (b := 2) (c := 2) (d := 1)
      hZf_int hg13_int he13_int fun ω ↦ by
        rw [one_mul]
        have hG_sum : G_sum ω ≤ 2 * g_sum ω + 2 * e_sum ω := sum_norm_sq_le_two fun t _ ↦ by
          rw [show optMuonIG sgrad orth θ X₁ ξ t ω = gradf (optMuonIX sgrad orth θ X₁ ξ t ω) +
            optMuonIEps gradf sgrad orth θ X₁ ξ t ω by rw [optMuonIEps_apply]; abel]
          exact norm_add_le _ _
        have hG_le : 1 + G_sum ω ≤ 1 + (2 * g_sum ω + 2 * e_sum ω) := by linarith
        have h1 := (Real.rpow_le_rpow (by linarith [hG_nn ω]) hG_le (by norm_num)).trans
          (add_rpow_le_rpow_add (p := (1 / 3 : ℝ)) zero_le_one (by linarith [hg_nn ω, he_nn ω])
            (by norm_num) (by norm_num))
        rw [Real.one_rpow] at h1
        have h2 := add_rpow_le_rpow_add (a := 2 * g_sum ω) (b := 2 * e_sum ω) (p := (1 / 3 : ℝ))
          (by linarith [hg_nn ω]) (by linarith [he_nn ω]) (by norm_num) (by norm_num)
        rw [Real.mul_rpow zero_le_two (hg_nn ω), Real.mul_rpow zero_le_two (he_nn ω)] at h2
        nlinarith [mul_le_mul_of_nonneg_right h2_13 (Real.rpow_nonneg (hg_nn ω) (1 / 3 : ℝ)),
          mul_le_mul_of_nonneg_right h2_13 (Real.rpow_nonneg (he_nn ω) (1 / 3 : ℝ))]
    rw [one_mul] at hm
    have hg_jen : ∫ ω, (g_sum ω) ^ (1 / 3 : ℝ) ∂μ ≤ A ^ (2 / 3 : ℝ) := by
      have hrew : (fun ω ↦ (g_sum ω) ^ (1 / 3 : ℝ)) =
          fun ω ↦ (Real.sqrt (g_sum ω)) ^ (2 / 3 : ℝ) := by
        ext ω; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hg_nn ω)]; norm_num
      rw [hrew]; exact integral_rpow_le_rpow_integral (by norm_num) (by norm_num)
        (fun _ ↦ Real.sqrt_nonneg _) hsqg_int (hrew ▸ hg13_int)
    have he_jen : ∫ ω, (e_sum ω) ^ (1 / 3 : ℝ) ∂μ ≤ ((T : ℝ) * σ ^ 2) ^ (1 / 3 : ℝ) :=
      (integral_rpow_le_rpow_integral (by norm_num) (by norm_num) he_nn he_int he13_int).trans
        (Real.rpow_le_rpow (integral_nonneg he_nn) hEe_le (by norm_num))
    have hA23 : A ^ (2 / 3 : ℝ) ≤ Cz ^ (2 / 3 : ℝ) * L_log ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ) := by
      refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) hA_le
        (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg Z),
        Real.mul_rpow (by linarith) (by linarith), Real.sqrt_eq_rpow, ← Real.rpow_mul hZ_nn]
      norm_num
    exact optMuonI_self_consistent_Z hZ_nn hCz1 hlogT hT_pos.le (by linarith)
  have havg_int : Integrable (fun ω ↦
      (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖) μ :=
    int_of_sm_nn ((Finset.stronglyMeasurable_fun_sum _ fun t _ ↦ hgradX_sm t).const_mul _)
      (fun _ ↦ mul_nonneg (inv_nonneg.mpr hT_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (Eventually.of_forall fun ω ↦ by
        have hsum : ∑ t ∈ Icc 1 T, ‖gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖ ≤ (T : ℝ) * hG :=
          (Finset.sum_le_sum fun t _ ↦ hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ t ω)).trans_eq (by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard])
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hT_pos.ne' hG))
  have hdisc : ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖ ∂μ ≤
      (Real.sqrt (T : ℝ))⁻¹ * A := by
    have hm := integral_mono havg_int (hsqg_int.const_mul (Real.sqrt (T : ℝ))⁻¹) fun ω ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 T) (fun _ ↦ (1 : ℝ))
        (fun t ↦ ‖gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, hcard, mul_one] at hcs
      have hsq := Real.le_sqrt_of_sq_le hcs; rw [Real.sqrt_mul hT_pos.le] at hsq
      refine (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
      rw [← mul_assoc]; congr 1
      field_simp [(Real.sqrt_pos.mpr hT_pos).ne']; exact Real.sq_sqrt hT_pos.le
    rw [integral_const_mul (Real.sqrt (T : ℝ))⁻¹] at hm; exact hm
  have hsqrtZ : Real.sqrt Z ≤
      Real.sqrt (10 * Cz * L_log) + 2 * (T : ℝ) ^ (1 / 6 : ℝ) * σ ^ (1 / 3 : ℝ) := by
    have h1 := (Real.sqrt_le_sqrt (show Z ≤ 10 * Cz * L_log + 4 * ((T : ℝ) * σ ^ 2) ^ (1 / 3 : ℝ)
      by linarith)).trans (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
    refine h1.trans_eq ?_; congr 1
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.mul_rpow hT_pos.le (sq_nonneg σ),
      show σ ^ 2 = σ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hσ]; norm_num; ring
  have hmain := mul_le_mul_of_nonneg_left
    (hA_le.trans (mul_le_mul_of_nonneg_left hsqrtZ (by positivity)))
    (inv_nonneg.mpr (Real.sqrt_nonneg (T : ℝ)))
  have hterm1 : (Real.sqrt (T : ℝ))⁻¹ * (Cz * L_log * Real.sqrt (10 * Cz * L_log)) ≤
      optMuonICA1 n L θ hG F₁ * L_log ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq10 : Real.sqrt (10 * Cz) ≤ 4 * Cz := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hL32 : L_log * Real.sqrt L_log = L_log ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
    have heq : (Real.sqrt (T : ℝ))⁻¹ * (Cz * L_log * Real.sqrt (10 * Cz * L_log)) =
        (Cz * Real.sqrt (10 * Cz)) * L_log ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by linarith : 0 ≤ 10 * Cz), Real.sqrt_eq_rpow, div_eq_inv_mul, ← hL32]
      ring
    rw [heq, optMuonICA1_apply]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hT_pos.le _)
  have hterm2 : (Real.sqrt (T : ℝ))⁻¹ *
      (Cz * L_log * (2 * (T : ℝ) ^ (1 / 6 : ℝ) * σ ^ (1 / 3 : ℝ))) =
      optMuonICA2 n L θ hG F₁ * σ ^ (1 / 3 : ℝ) * L_log / (T : ℝ) ^ (1 / 3 : ℝ) := by
    have hTpow : (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ) ^ (1 / 6 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos,
        ← Real.rpow_add hT_pos]; norm_num
    rw [optMuonICA2_apply, eq_div_iff (Real.rpow_pos_of_pos hT_pos _).ne']
    calc (Real.sqrt (T : ℝ))⁻¹ * (Cz * L_log * (2 * (T : ℝ) ^ (1 / 6 : ℝ) * σ ^ (1 / 3 : ℝ))) *
          (T : ℝ) ^ (1 / 3 : ℝ)
        = 2 * Cz * σ ^ (1 / 3 : ℝ) * L_log *
            ((Real.sqrt (T : ℝ))⁻¹ * (T : ℝ) ^ (1 / 6 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = 2 * Cz * σ ^ (1 / 3 : ℝ) * L_log := by rw [hTpow, mul_one]
  linarith [hdisc, hmain, hterm1, hterm2,
    show (Real.sqrt (T : ℝ))⁻¹ * (Cz * L_log *
      (Real.sqrt (10 * Cz * L_log) + 2 * (T : ℝ) ^ (1 / 6 : ℝ) * σ ^ (1 / 3 : ℝ))) =
      (Real.sqrt (T : ℝ))⁻¹ * (Cz * L_log * Real.sqrt (10 * Cz * L_log)) +
      (Real.sqrt (T : ℝ))⁻¹ * (Cz * L_log *
        (2 * (T : ℝ) ^ (1 / 6 : ℝ) * σ ^ (1 / 3 : ℝ))) by ring]

/-- Uniform random iterate convergence guarantee for OptMuon-I: if $R \sim \mathrm{Unif}\{1, \dots,
T\}$ is independent of the sample filtration $\mathcal{F}_T$, then $X_{\mathrm{out}} = X_R$
satisfies the same expected gradient norm bound. -/
theorem optMuonI_convergence_uniform_output {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    [IsProbabilityMeasure 𝒟] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} (hθ : 0 < θ) {σ hG fStar : ℝ} (hLower : IsLowerBounded f fStar)
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    {T : ℕ} (hT : 1 ≤ T) {R : Ω → ℕ} (hR_meas : Measurable R)
    (hR_law : Measure.map R μ = Measure.uniformOfFinset (Icc 1 T))
    (hR_indep : Indep (MeasurableSpace.comap R inferInstance)
      (sampleFiltration ξ hIID.measurable T) μ) :
    ∫ ω, ‖gradf (optMuonIX sgrad orth θ X₁ ξ (R ω) ω)‖ ∂μ ≤
      optMuonICA1 n L θ hG (f X₁ - fStar) *
          Real.log (Real.exp 1 + T) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonICA2 n L θ hG (f X₁ - fStar) * σ ^ (1 / 3 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad
    (hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG)
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  rw [integral_norm_gradf_uniform_output_eq hgrad_meas hgrad_bdd
    (fun t _ _ ↦ stronglyMeasurable_optMuonIX hsgrad_meas horth.measurable θ X₁ hIID.measurable t)
    hR_meas hR_law hR_indep]
  exact optMuonI_convergence hθ hLower hsmooth hVar hBG horth X₁ hsgrad_meas hIID hT

end Papers.arxiv_2606_08783

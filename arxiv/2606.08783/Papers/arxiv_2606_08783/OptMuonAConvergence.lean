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

public import Papers.arxiv_2606_08783.OptMuonABounds

/-!
# Convergence Analysis (`R_R` and `the:it:MuonA`) for OptMuon-A

Formalization of the scaled-momentum energy bound (`R_R`) and the main convergence theorem
(`the:it:MuonA`) for OptMuon-A (`q = 1 / 2`) from Section 5.1 and Appendix C of Ganzhao Yuan,
*OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise
Optimality* (`arXiv:2606.08783`, v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonACw`, `optMuonACw_def`, `optMuonACw_apply`,
  `optMuonACw_nonneg`: explicit constant $C_w$.
* `Papers.arxiv_2606_08783.optMuonACx`, `optMuonACx_def`, `optMuonACx_apply`,
  `optMuonACx_nonneg`: explicit constant $C_x$.
* `Papers.arxiv_2606_08783.optMuonACv`, `optMuonACv_def`, `optMuonACv_apply`,
  `optMuonACv_nonneg`: explicit constant $C_v$.
* `Papers.arxiv_2606_08783.optMuonACz`, `optMuonACz_def`, `optMuonACz_apply`,
  `optMuonACz_nonneg`: explicit constant $C_z$.
* `Papers.arxiv_2606_08783.optMuonACA1`, `optMuonACA1_def`, `optMuonACA1_apply`,
  `optMuonACA1_nonneg`: explicit constant $C_{A,1}$.
* `Papers.arxiv_2606_08783.optMuonACA2`, `optMuonACA2_def`, `optMuonACA2_apply`,
  `optMuonACA2_nonneg`: explicit constant $C_{A,2}$.
* `Papers.arxiv_2606_08783.optMuonA_alpha_sum_V_sq_expect_le`: Lemma `R_R`.
* `Papers.arxiv_2606_08783.optMuonA_convergence`: Theorem `the:it:MuonA` (time-averaged).
* `Papers.arxiv_2606_08783.optMuonA_convergence_uniform_output`: Theorem `the:it:MuonA`
  (independent uniform random iterate $X_R$).

## Source correspondence

* `R_R` (`main.tex:681-683`, proof at `main.tex:1509-1573`): `optMuonACw`, `optMuonACx`,
  `optMuonACv`, `optMuonA_alpha_sum_V_sq_expect_le`.
* `the:it:MuonA` (`main.tex:690-702`, proof at `main.tex:1580-1651`): `optMuonACz`, `optMuonACA1`,
  `optMuonACA2`, `optMuonA_convergence`, `optMuonA_convergence_uniform_output`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Explicit Convergence Constants for OptMuon-A -/

/-- Constant $C_w := c_0^{-1} (F_1 + c_1 C_c + c_2 C_d)$. -/
noncomputable def optMuonACw (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  (1 / (θ / 2)) * (F₁ + (θ * (n : ℝ) / 2) * optMuonACc n L θ hG +
    (L * (n : ℝ) * θ ^ 2 / 2) * optMuonACd hG)

/-- Unapplied unfolding equation for `optMuonACw`. -/
theorem optMuonACw_def : optMuonACw = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    (1 / (θ / 2)) * (F₁ + (θ * (n : ℝ) / 2) * optMuonACc n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) * optMuonACd hG) := by rfl

/-- Evaluation of `optMuonACw`. -/
@[simp, grind =] theorem optMuonACw_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonACw n L θ hG F₁ =
    (1 / (θ / 2)) * (F₁ + (θ * (n : ℝ) / 2) * optMuonACc n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) * optMuonACd hG) := by rfl

/-- Nonnegativity of `optMuonACw`. -/
theorem optMuonACw_nonneg (n : ℕ) {L θ hG F₁ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ) (hhG : 0 ≤ hG)
    (hF₁ : 0 ≤ F₁) : 0 ≤ optMuonACw n L θ hG F₁ := by
  rw [optMuonACw_apply]; have := optMuonACc_nonneg n L θ hhG; have := optMuonACd_nonneg hhG
  positivity

/-- Constant $C_x := 3 c_0^{-2} (F_1^2 + c_1^2 C_u + c_2^2 C_d^2)$. -/
noncomputable def optMuonACx (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  (3 / (θ / 2) ^ 2) * (F₁ ^ 2 + (θ * (n : ℝ) / 2) ^ 2 * optMuonACu n L θ hG +
    (L * (n : ℝ) * θ ^ 2 / 2) ^ 2 * optMuonACd hG ^ 2)

/-- Unapplied unfolding equation for `optMuonACx`. -/
theorem optMuonACx_def : optMuonACx = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    (3 / (θ / 2) ^ 2) * (F₁ ^ 2 + (θ * (n : ℝ) / 2) ^ 2 * optMuonACu n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) ^ 2 * optMuonACd hG ^ 2) := by rfl

/-- Evaluation of `optMuonACx`. -/
@[simp, grind =] theorem optMuonACx_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonACx n L θ hG F₁ =
    (3 / (θ / 2) ^ 2) * (F₁ ^ 2 + (θ * (n : ℝ) / 2) ^ 2 * optMuonACu n L θ hG +
      (L * (n : ℝ) * θ ^ 2 / 2) ^ 2 * optMuonACd hG ^ 2) := by rfl

/-- Nonnegativity of `optMuonACx`. -/
theorem optMuonACx_nonneg (n : ℕ) (L θ : ℝ) {hG : ℝ} (hhG : 0 ≤ hG) (F₁ : ℝ) :
    0 ≤ optMuonACx n L θ hG F₁ := by
  rw [optMuonACx_apply]; have := optMuonACu_nonneg n L θ hhG; positivity

/-- Constant $C_v := 4 \varpi^4 (C_w + C_x)$. -/
noncomputable def optMuonACv (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  4 * Real.sqrt (1 + hG ^ 2) ^ 4 * (optMuonACw n L θ hG F₁ + optMuonACx n L θ hG F₁)

/-- Unapplied unfolding equation for `optMuonACv`. -/
theorem optMuonACv_def : optMuonACv = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    4 * Real.sqrt (1 + hG ^ 2) ^ 4 * (optMuonACw n L θ hG F₁ + optMuonACx n L θ hG F₁) := by rfl

/-- Evaluation of `optMuonACv`. -/
@[simp, grind =] theorem optMuonACv_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonACv n L θ hG F₁ =
    4 * Real.sqrt (1 + hG ^ 2) ^ 4 * (optMuonACw n L θ hG F₁ + optMuonACx n L θ hG F₁) := by rfl

/-- Nonnegativity of `optMuonACv`. -/
theorem optMuonACv_nonneg (n : ℕ) {L θ hG F₁ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ) (hhG : 0 ≤ hG)
    (hF₁ : 0 ≤ F₁) : 0 ≤ optMuonACv n L θ hG F₁ := by
  rw [optMuonACv_apply]
  have := optMuonACw_nonneg n hL hθ hhG hF₁; have := optMuonACx_nonneg n L θ hhG F₁; positivity

/-- Constant $C_z := \sqrt{2 C_v} + \sqrt{2 \varpi C_c}$. -/
noncomputable def optMuonACz (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  Real.sqrt (2 * optMuonACv n L θ hG F₁) +
    Real.sqrt (2 * Real.sqrt (1 + hG ^ 2) * optMuonACc n L θ hG)

/-- Unapplied unfolding equation for `optMuonACz`. -/
theorem optMuonACz_def : optMuonACz = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    Real.sqrt (2 * optMuonACv n L θ hG F₁) +
      Real.sqrt (2 * Real.sqrt (1 + hG ^ 2) * optMuonACc n L θ hG) := by rfl

/-- Evaluation of `optMuonACz`. -/
@[simp, grind =] theorem optMuonACz_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonACz n L θ hG F₁ =
    Real.sqrt (2 * optMuonACv n L θ hG F₁) +
      Real.sqrt (2 * Real.sqrt (1 + hG ^ 2) * optMuonACc n L θ hG) := by rfl

/-- Nonnegativity of `optMuonACz`. -/
theorem optMuonACz_nonneg (n : ℕ) (L θ hG F₁ : ℝ) : 0 ≤ optMuonACz n L θ hG F₁ := by
  rw [optMuonACz_apply]; positivity

/-- Constant $C_{A,1} := C_z \sqrt{2 + 8 C_z^2}$. -/
noncomputable def optMuonACA1 (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  optMuonACz n L θ hG F₁ * Real.sqrt (2 + 8 * optMuonACz n L θ hG F₁ ^ 2)

/-- Unapplied unfolding equation for `optMuonACA1`. -/
theorem optMuonACA1_def : optMuonACA1 = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    optMuonACz n L θ hG F₁ * Real.sqrt (2 + 8 * optMuonACz n L θ hG F₁ ^ 2) := by rfl

/-- Evaluation of `optMuonACA1`. -/
@[simp, grind =] theorem optMuonACA1_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonACA1 n L θ hG F₁ =
    optMuonACz n L θ hG F₁ * Real.sqrt (2 + 8 * optMuonACz n L θ hG F₁ ^ 2) := by rfl

/-- Nonnegativity of `optMuonACA1`. -/
theorem optMuonACA1_nonneg (n : ℕ) (L θ hG F₁ : ℝ) : 0 ≤ optMuonACA1 n L θ hG F₁ := by
  rw [optMuonACA1_apply]; exact mul_nonneg (optMuonACz_nonneg n L θ hG F₁) (Real.sqrt_nonneg _)

/-- Constant $C_{A,2} := 2^{3/4} C_z$. -/
noncomputable def optMuonACA2 (n : ℕ) (L θ hG F₁ : ℝ) : ℝ :=
  (2 : ℝ) ^ (3 / 4 : ℝ) * optMuonACz n L θ hG F₁

/-- Unapplied unfolding equation for `optMuonACA2`. -/
theorem optMuonACA2_def : optMuonACA2 = fun (n : ℕ) (L θ hG F₁ : ℝ) ↦
    (2 : ℝ) ^ (3 / 4 : ℝ) * optMuonACz n L θ hG F₁ := by rfl

/-- Evaluation of `optMuonACA2`. -/
@[simp, grind =] theorem optMuonACA2_apply (n : ℕ) (L θ hG F₁ : ℝ) : optMuonACA2 n L θ hG F₁ =
    (2 : ℝ) ^ (3 / 4 : ℝ) * optMuonACz n L θ hG F₁ := by rfl

/-- Nonnegativity of `optMuonACA2`. -/
theorem optMuonACA2_nonneg (n : ℕ) (L θ hG F₁ : ℝ) : 0 ≤ optMuonACA2 n L θ hG F₁ := by
  rw [optMuonACA2_apply]
  exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (optMuonACz_nonneg n L θ hG F₁)

/-! ### 2. Private Elementary Inequalities and Cauchy--Schwarz Helpers -/

private lemma sum_Icc_sub_telescope (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, (g (t + 1) - g t) = g (T + 1) - g 1 := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), ih]; ring

private lemma sum_Icc_le_mul_of_le {f : ℕ → ℝ} {C : ℝ} {T : ℕ}
    (h : ∀ t ∈ Icc 1 T, f t ≤ C) : ∑ t ∈ Icc 1 T, f t ≤ (T : ℝ) * C := by
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using
    Finset.sum_le_sum h

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma le_max_of_le_two_max_mul_sqrt {Z A B : ℝ} (hZ : 0 ≤ Z) (hA : 0 ≤ A)
    (h : Z ≤ 2 * max (A * Real.sqrt Z) B) : Z ≤ max (4 * A ^ 2) (2 * B) := by
  rcases le_total (A * Real.sqrt Z) B with hle | hle
  · rw [max_eq_right hle] at h; exact h.trans (le_max_right _ _)
  · rw [max_eq_left hle] at h; refine le_trans ?_ (le_max_left _ _)
    by_cases hs : Real.sqrt Z = 0
    · rw [show Z = 0 by nlinarith [Real.sq_sqrt hZ]]; positivity
    · have : 0 < Real.sqrt Z := lt_of_le_of_ne (Real.sqrt_nonneg Z) (Ne.symm hs)
      have : Real.sqrt Z ≤ 2 * A := by nlinarith [Real.sq_sqrt hZ]
      nlinarith [Real.sq_sqrt hZ]

private lemma sm_sum_norm_sq {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {F : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} (hF : ∀ t, StronglyMeasurable (F t)) (T : ℕ) :
    StronglyMeasurable (fun ω ↦ ∑ t ∈ Icc 1 T, ‖F t ω‖ ^ 2) :=
  Finset.stronglyMeasurable_fun_sum (Icc 1 T) fun t _ ↦
    (continuous_norm.comp_stronglyMeasurable (hF t)).pow 2

private lemma integrable_nn_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : StronglyMeasurable g) (C : ℝ)
    (h0 : ∀ ω, 0 ≤ g ω) (hC : ∀ᵐ ω ∂μ, g ω ≤ C) : Integrable g μ :=
  optMuonA_integrable_of_sm_nonneg_bdd hg C <| by filter_upwards [hC] with ω hω; exact ⟨h0 ω, hω⟩

private lemma integrable_sqrt_of_sm_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : StronglyMeasurable g) (C : ℝ)
    (hC : ∀ᵐ ω ∂μ, g ω ≤ C) : Integrable (fun ω ↦ Real.sqrt (g ω)) μ :=
  integrable_nn_bdd (Real.continuous_sqrt.comp_stronglyMeasurable hg) (Real.sqrt C)
    (fun _ ↦ Real.sqrt_nonneg _) (by filter_upwards [hC] with ω hω; exact Real.sqrt_le_sqrt hω)

private lemma integral_le_const_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b : ℝ) (h : ∀ᵐ ω ∂μ, f ω ≤ a + b * g ω) : ∫ ω, f ω ∂μ ≤ a + b * ∫ ω, g ω ∂μ :=
  (integral_mono_ae hf ((integrable_const a).add (hg.const_mul b)) h).trans_eq (by
    change ∫ ω, (a + b * g ω) ∂μ = _
    rw [integral_add (integrable_const a) (hg.const_mul b), integral_const_mul, integral_const,
      smul_eq_mul, MeasureTheory.probReal_univ, one_mul])

private lemma integral_le_mul_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g₁ g₂ : Ω → ℝ} (hf : Integrable f μ) (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (b₁ b₂ : ℝ) (h : ∀ ω, f ω ≤ b₁ * g₁ ω + b₂ * g₂ ω) :
    ∫ ω, f ω ∂μ ≤ b₁ * ∫ ω, g₁ ω ∂μ + b₂ * ∫ ω, g₂ ω ∂μ :=
  (integral_mono hf ((hg₁.const_mul b₁).add (hg₂.const_mul b₂)) h).trans_eq (by
    change ∫ ω, (b₁ * g₁ ω + b₂ * g₂ ω) ∂μ = _
    rw [integral_add (hg₁.const_mul b₁) (hg₂.const_mul b₂), integral_const_mul, integral_const_mul])

private lemma integral_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (hA_int : Integrable A μ) (hB_int : Integrable B μ)
    (hAB_int : Integrable (fun ω ↦ Real.sqrt (A ω * B ω)) μ)
    (hA_nn : ∀ᵐ ω ∂μ, 0 ≤ A ω) (hB_nn : ∀ᵐ ω ∂μ, 0 ≤ B ω) :
    ∫ ω, Real.sqrt (A ω * B ω) ∂μ ≤ Real.sqrt ((∫ ω, A ω ∂μ) * (∫ ω, B ω ∂μ)) := by
  set IA := ∫ ω, A ω ∂μ; set IB := ∫ ω, B ω ∂μ
  have hIA : 0 ≤ IA := integral_nonneg_of_ae hA_nn
  have hIB : 0 ≤ IB := integral_nonneg_of_ae hB_nn
  by_cases hIA0 : IA = 0
  · have hA0 : (fun ω ↦ Real.sqrt (A ω * B ω)) =ᵐ[μ] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hA_nn hA_int).mp hIA0] with ω hω
      simp [hω]
    rw [integral_congr_ae hA0]; simp [hIA0]
  by_cases hIB0 : IB = 0
  · have hB0 : (fun ω ↦ Real.sqrt (A ω * B ω)) =ᵐ[μ] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hB_nn hB_int).mp hIB0] with ω hω
      simp [hω]
    rw [integral_congr_ae hB0]; simp [hIB0]
  have hIA_pos : 0 < IA := lt_of_le_of_ne hIA (Ne.symm hIA0)
  have hIB_pos : 0 < IB := lt_of_le_of_ne hIB (Ne.symm hIB0)
  set c := Real.sqrt (IB / IA); have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hIB_pos hIA_pos)
  have hae : (fun ω ↦ Real.sqrt (A ω * B ω)) ≤ᵐ[μ] fun ω ↦ (c * A ω + c⁻¹ * B ω) / 2 := by
    filter_upwards [hA_nn, hB_nn] with ω hAω hBω
    have h3 : Real.sqrt (c * A ω) * Real.sqrt (c⁻¹ * B ω) = Real.sqrt (A ω * B ω) := by
      rw [← Real.sqrt_mul (mul_nonneg hc_pos.le hAω)]; congr 1; field_simp [hc_pos.ne']
    nlinarith [sq_nonneg (Real.sqrt (c * A ω) - Real.sqrt (c⁻¹ * B ω)),
      Real.sq_sqrt (mul_nonneg hc_pos.le hAω),
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hc_pos.le) hBω)]
  have hint := (integral_mono_ae hAB_int
    (((hA_int.const_mul c).add (hB_int.const_mul c⁻¹)).div_const 2) hae).trans_eq (by
      change ∫ ω, (c * A ω + c⁻¹ * B ω) / 2 ∂μ = _
      rw [integral_div, integral_add (hA_int.const_mul c) (hB_int.const_mul c⁻¹),
        integral_const_mul, integral_const_mul])
  have hcIA : c * IA = Real.sqrt (IA * IB) := calc
    c * IA = Real.sqrt (IB / IA) * Real.sqrt (IA ^ 2) := by rw [Real.sqrt_sq hIA]
    _ = Real.sqrt (IB / IA * IA ^ 2) := (Real.sqrt_mul (div_nonneg hIB hIA) _).symm
    _ = Real.sqrt (IA * IB) := by congr 1; field_simp [hIA_pos.ne']
  have hcIB : c⁻¹ * IB = Real.sqrt (IA * IB) := calc
    c⁻¹ * IB = Real.sqrt (IA / IB) * Real.sqrt (IB ^ 2) := by
      rw [← Real.sqrt_inv, inv_div, Real.sqrt_sq hIB]
    _ = Real.sqrt (IA / IB * IB ^ 2) := (Real.sqrt_mul (div_nonneg hIA hIB) _).symm
    _ = Real.sqrt (IA * IB) := by congr 1; field_simp [hIB_pos.ne']
  linarith

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA_int : Integrable A μ)
    (hAs_int : Integrable (fun ω ↦ Real.sqrt (A ω)) μ) (hA_nn : ∀ᵐ ω ∂μ, 0 ≤ A ω) :
    ∫ ω, Real.sqrt (A ω) ∂μ ≤ Real.sqrt (∫ ω, A ω ∂μ) := by
  have h := integral_sqrt_mul_le hA_int (integrable_const (1 : ℝ))
    (by simpa only [mul_one] using hAs_int) hA_nn (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
  simpa only [mul_one, integral_const, smul_eq_mul, MeasureTheory.probReal_univ] using h

private lemma optMuonA_alpha_VV_le_pathwise {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (hhG : 0 < hG) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ)
    {T : ℕ} (hT : 1 ≤ T) (ω : Ω)
    (hG_all : ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    optMuonAAlpha sgrad orth θ X₁ ξ T ω *
        ∑ t ∈ Icc 1 T, ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      4 * Real.sqrt (1 + hG ^ 2) ^ 4 *
        ((∑ t ∈ Icc 1 T, optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
            ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2) +
          (∑ t ∈ Icc 1 T, optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
            ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2) ^ 2) := by
  set ϖ := Real.sqrt (1 + hG ^ 2); set α := fun t ↦ optMuonAAlpha sgrad orth θ X₁ ξ t ω
  set γbar := fun t ↦ optMuonAGammaBar sgrad orth θ X₁ ξ t ω
  set V := fun t ↦ optMuonAV sgrad orth θ X₁ ξ t ω
  set M := fun t ↦ optMuonAM sgrad orth θ X₁ ξ t ω
  set W := ∑ t ∈ Icc 1 T, γbar t * ‖V t‖ ^ 2; set VV := ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2
  have hpre := optMuonA_prelim_bounds_pathwise (gradf := fun _ ↦ 0) sgrad orth θ hhG X₁ ξ T ω
    hG_all fun _ ↦ by simpa using hhG.le
  have hϖ_ge1 : 1 ≤ ϖ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg hG])
  have hαT_pos : 0 < α T := optMuonAAlpha_pos sgrad orth θ X₁ ξ T ω
  have hαT_le1 : α T ≤ 1 := optMuonAAlpha_le_one sgrad orth θ X₁ ξ T ω
  have hγT_pos : 0 < γbar T := optMuonAGammaBar_pos sgrad orth θ X₁ ξ hT ω
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun t ht ↦
    mul_nonneg (optMuonAGammaBar_pos sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω).le (sq_nonneg _)
  have hVV_nn : 0 ≤ VV := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hVV_le_W : VV ≤ ϖ * W * (γbar T)⁻¹ := by
    have hsum : VV ≤ ∑ t ∈ Icc 1 T, (ϖ * (γbar T)⁻¹) * (γbar t * ‖V t‖ ^ 2) :=
      Finset.sum_le_sum fun t ht ↦ by
        have h1 : 1 ≤ ϖ * (γbar T)⁻¹ * γbar t := by
          rw [show ϖ * (γbar T)⁻¹ * γbar t = ϖ * γbar t / γbar T by ring, one_le_div hγT_pos]
          exact (div_le_iff₀ (hpre.2.2.1 t ht).1).mp (hpre.2.2.1 t ht).2.2
        exact ((mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖V t‖)).trans_eq' (one_mul _)).trans_eq
          (by ring)
    rw [← Finset.mul_sum] at hsum; linarith
  set B := 1 + ∑ j ∈ Icc 1 T, α j * ‖M j‖ ^ 2
  have hB_pos : 0 < B := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Icc 1 T) ↦
      mul_nonneg (optMuonAAlpha_pos sgrad orth θ X₁ ξ j ω).le (sq_nonneg ‖M j‖)]
  have hinv_γT : (γbar T)⁻¹ ≤ (α T)⁻¹ + Real.sqrt B := by
    have hγT_eq : γbar T = min (α T) ((Real.sqrt B)⁻¹) := by
      have hr : B ^ (-(1 / 2 : ℝ)) = (Real.sqrt B)⁻¹ := by
        rw [Real.rpow_neg hB_pos.le, ← Real.sqrt_eq_rpow]
      dsimp only [γbar]; rw [optMuonAGammaBar_apply, optMuonAGamma_eq sgrad orth θ X₁ ξ hT ω, sq,
        ← mul_min_of_nonneg _ _ hαT_pos.le, mul_div_cancel_left₀ _ hαT_pos.ne', hr]
    rw [hγT_eq]; rcases le_total (α T) ((Real.sqrt B)⁻¹) with hle | hle
    · rw [min_eq_left hle]; linarith [Real.sqrt_nonneg B]
    · rw [min_eq_right hle, inv_inv]; linarith [inv_pos.mpr hαT_pos]
  have hB_ub : B ≤ ϖ ^ 2 * (1 + (α T)⁻¹ * VV) := by
    have hsum : ∑ j ∈ Icc 1 T, α j * ‖M j‖ ^ 2 ≤ ϖ * (α T)⁻¹ * VV := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hαj_pos : 0 < α j := optMuonAAlpha_pos sgrad orth θ X₁ ξ j ω
      have hVj : ‖V j‖ = α j * ‖M j‖ := by
        dsimp only [V, α, M]; rw [optMuonAV_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hαj_pos]
      have hinv : (α j)⁻¹ ≤ ϖ * (α T)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hαj_pos, show ϖ * (α T)⁻¹ * α j = ϖ * α j / α T by ring,
          one_le_div hαT_pos]; exact (div_le_iff₀ hαj_pos).mp (hpre.2.1 j hj)
      rw [show α j * ‖M j‖ ^ 2 = (α j)⁻¹ * ‖V j‖ ^ 2 by rw [hVj, mul_pow]; field_simp [hαj_pos.ne']]
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    have : 0 ≤ (α T)⁻¹ * VV := mul_nonneg (inv_nonneg.mpr hαT_pos.le) hVV_nn
    dsimp only [B]; nlinarith [show 1 ≤ ϖ ^ 2 by nlinarith, show ϖ ≤ ϖ ^ 2 by nlinarith]
  have hinv_le : (γbar T)⁻¹ ≤ ϖ * ((α T)⁻¹ + Real.sqrt (1 + (α T)⁻¹ * VV)) := by
    have := (Real.sqrt_le_sqrt hB_ub).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg ϖ), Real.sqrt_sq (by linarith)])
    linarith [le_mul_of_one_le_left (inv_nonneg.mpr hαT_pos.le) hϖ_ge1]
  set Y := α T * VV; have hY_nn : 0 ≤ Y := mul_nonneg hαT_pos.le hVV_nn
  have hVV_bound : VV ≤ ϖ ^ 2 * W * ((α T)⁻¹ + Real.sqrt (1 + (α T)⁻¹ * VV)) :=
    (hVV_le_W.trans (mul_le_mul_of_nonneg_left hinv_le
      (mul_nonneg (by linarith) hW_nn))).trans_eq (by ring)
  have hY_step : Y ≤ ϖ ^ 2 * W * (2 + Real.sqrt Y) := by
    have hmul := mul_le_mul_of_nonneg_left hVV_bound hαT_pos.le
    have hsqrt_id : α T * Real.sqrt (1 + (α T)⁻¹ * VV) = Real.sqrt (α T ^ 2 + Y) := calc
      α T * Real.sqrt (1 + (α T)⁻¹ * VV) =
          Real.sqrt (α T ^ 2) * Real.sqrt (1 + (α T)⁻¹ * VV) := by rw [Real.sqrt_sq hαT_pos.le]
      _ = Real.sqrt (α T ^ 2 * (1 + (α T)⁻¹ * VV)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (α T ^ 2 + Y) := by congr 1; dsimp only [Y]; field_simp [hαT_pos.ne']
    have hsqrt_le : Real.sqrt (α T ^ 2 + Y) ≤ 1 + Real.sqrt Y :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans
        ((sqrt_add_le zero_le_one hY_nn).trans_eq (by rw [Real.sqrt_one]))
    rw [show α T * (ϖ ^ 2 * W * ((α T)⁻¹ + Real.sqrt (1 + (α T)⁻¹ * VV))) =
        ϖ ^ 2 * W * (1 + α T * Real.sqrt (1 + (α T)⁻¹ * VV)) by field_simp [hαT_pos.ne'],
      hsqrt_id] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hϖ2_le4 : ϖ ^ 2 ≤ ϖ ^ 4 := by nlinarith [sq_nonneg ϖ, show 1 ≤ ϖ ^ 2 by nlinarith]
  rcases le_total (Real.sqrt Y) 2 with hs | hs
  · have : Y ≤ 4 * ϖ ^ 2 * W := by nlinarith [show 0 ≤ ϖ ^ 2 * W by positivity]
    nlinarith [sq_nonneg W, show 0 ≤ ϖ ^ 4 by positivity, show 4 * ϖ ^ 2 * W ≤ 4 * ϖ ^ 4 * W by
      nlinarith]
  · have : Y ≤ 2 * ϖ ^ 2 * W * Real.sqrt Y := by nlinarith [show 0 ≤ ϖ ^ 2 * W by positivity]
    have : 0 < Real.sqrt Y := by linarith
    have : Real.sqrt Y ≤ 2 * ϖ ^ 2 * W := by nlinarith [Real.sq_sqrt hY_nn]
    nlinarith [Real.sq_sqrt hY_nn, show 0 ≤ ϖ ^ 4 * W by positivity]

/-! ### 3. Lemma `R_R`: Scaled-Momentum Energy Bound -/

/-- Lemma `R_R`:
$\mathbb{E}\!\left[\alpha_T \sum_{t=1}^T \|V_t\|_F^2\right] \le C_v \ln^2(e + T)$ for all
$T \in \mathbb{N}$. -/
theorem optMuonA_alpha_sum_V_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) (hθ : 0 < θ) {σ hG fStar : ℝ} (hLower : IsLowerBounded f fStar)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∫ ω, optMuonAAlpha sgrad orth θ X₁ ξ T ω *
        ∑ t ∈ Icc 1 T, ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      optMuonACv n L θ hG (f X₁ - fStar) * Real.log (Real.exp 1 + T) ^ 2 := by
  have hL : 0 ≤ L := (TauCeti.hasLipschitzGrad_iff.mp hsmooth).1
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hF1 : 0 ≤ f X₁ - fStar := sub_nonneg.mpr (isLowerBounded_iff.mp hLower X₁)
  by_cases hT0 : T = 0
  · subst hT0; simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, mul_zero, integral_zero]
    exact mul_nonneg (optMuonACv_nonneg n hL hθ hhG.le hF1) (sq_nonneg _)
  have hT : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
  set ℱ := sampleFiltration ξ hIID.measurable; set ϖ := Real.sqrt (1 + hG ^ 2)
  set F₁ := f X₁ - fStar; set LT := Real.log (Real.exp 1 + T)
  set c₀ := θ / 2; set c₁ := θ * (n : ℝ) / 2; set c₂ := L * (n : ℝ) * θ ^ 2 / 2
  have hc₀_pos : 0 < c₀ := half_pos hθ
  have hgrad_meas := measurable_of_continuous_frob_matrix hsmooth.continuous_grad
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hG_ae := ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T
  let α := optMuonAAlpha sgrad orth θ X₁ ξ; let γbar := optMuonAGammaBar sgrad orth θ X₁ ξ
  let V := optMuonAV sgrad orth θ X₁ ξ; let U := optMuonAU gradf sgrad orth θ X₁ ξ
  let W : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, γbar t ω * ‖V t ω‖ ^ 2
  let D : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, γbar t ω ^ 2 * ‖V t ω‖ ^ 2
  let VV : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖V t ω‖ ^ 2
  have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ Finset.sum_nonneg fun t ht ↦
    mul_nonneg (optMuonAGammaBar_pos sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω).le (sq_nonneg _)
  have hV_sm t : StronglyMeasurable (V t) :=
    (stronglyMeasurable_optMuonAV hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t)
  have hW_sm : StronglyMeasurable W := Finset.stronglyMeasurable_fun_sum (Icc 1 T) fun t _ ↦
    ((stronglyMeasurable_optMuonAGammaBar hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono
      (ℱ.le t)).mul ((continuous_norm.comp_stronglyMeasurable (hV_sm t)).pow 2)
  have hVV_bdd : ∀ᵐ ω ∂μ, VV ω ≤ (T : ℝ) * ϖ ^ 4 := by
    filter_upwards [hG_ae] with ω hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    exact sum_Icc_le_mul_of_le fun t ht ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (hpre.2.2.2.1 t (Finset.mem_Icc.mp ht).2).2 2).trans_eq (show (ϖ ^ 2) ^ 2 = ϖ ^ 4 by ring)
  have hW_bdd : ∀ᵐ ω ∂μ, W ω ≤ (T : ℝ) * ϖ ^ 4 := by
    filter_upwards [hVV_bdd] with ω hVV
    exact (Finset.sum_le_sum fun t ht ↦ mul_le_of_le_one_left (sq_nonneg _)
      ((optMuonAGammaBar_le_alpha sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω).trans
        (optMuonAAlpha_le_one _ _ _ _ _ t ω))).trans hVV
  have hW_int : Integrable W μ := integrable_nn_bdd hW_sm ((T : ℝ) * ϖ ^ 4) hW_nn hW_bdd
  have hW_sq_int : Integrable (fun ω ↦ W ω ^ 2) μ :=
    integrable_nn_bdd (hW_sm.pow 2) (((T : ℝ) * ϖ ^ 4) ^ 2) (fun _ ↦ sq_nonneg _) <| by
      filter_upwards [hW_bdd] with ω hω; exact pow_le_pow_left₀ (hW_nn ω) hω 2
  have hαVV_int : Integrable (fun ω ↦ α T ω * VV ω) μ :=
    integrable_nn_bdd (((stronglyMeasurable_optMuonAAlpha hsgrad_meas horth.measurable θ X₁
      hIID.measurable T).mono (ℱ.le (T - 1))).mul (sm_sum_norm_sq hV_sm T)) ((T : ℝ) * ϖ ^ 4)
      (fun ω ↦ mul_nonneg (optMuonAAlpha_pos _ _ _ _ _ T ω).le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) <| by
      filter_upwards [hVV_bdd] with ω hω
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (optMuonAAlpha_le_one _ _ _ _ _ T ω)).trans hω
  have hUT_int := integrable_optMuonAU θ hgrad_meas horth X₁ hsgrad_meas hVar hBG hIID T
  have hUT_sq_int : Integrable (fun ω ↦ U T ω ^ 2) μ :=
    integrable_nn_bdd (((stronglyMeasurable_optMuonAU hgrad_meas hsgrad_meas horth.measurable θ X₁
      hIID.measurable T).mono (ℱ.le T)).pow 2) (((T : ℝ) * (4 * ϖ ^ 4)) ^ 2)
      (fun _ ↦ sq_nonneg _) <| by
      filter_upwards [hG_ae] with ω hG_all
      have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
      have hU0 : 0 ≤ U T ω := by
        dsimp only [U]; rw [optMuonAU_apply]
        exact Finset.sum_nonneg fun t ht ↦ mul_nonneg (hpre.2.2.1 t ht).1.le (sq_nonneg _)
      refine pow_le_pow_left₀ hU0 ?_ 2
      dsimp only [U]; rw [optMuonAU_apply]; refine sum_Icc_le_mul_of_le fun t ht ↦ ?_
      have hS := (pow_le_pow_left₀ (norm_nonneg _) (hpre.2.2.2.2.1 t (Finset.mem_Icc.mp ht).2)
        2).trans_eq (show (2 * ϖ ^ 2) ^ 2 = 4 * ϖ ^ 4 by ring)
      exact (mul_le_mul ((hpre.2.2.1 t ht).2.1.trans (optMuonAAlpha_le_one _ _ _ _ _ t ω)) hS
        (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hW_pw : ∀ ω, W ω ≤ (1 / c₀) * (F₁ + c₁ * U T ω + c₂ * D ω) := fun ω ↦ by
    have hsum := Finset.sum_le_sum (s := Icc 1 T) fun t ht ↦
      optMuonA_one_step_descent_pointwise sgrad orth (Finset.mem_Icc.mp ht).1 hθ.le hsmooth horth
        X₁ ξ ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_Icc_sub_telescope (fun t ↦ f (optMuonAX sgrad orth θ X₁ ξ t ω)) T, optMuonAX_one,
      show ∑ t ∈ Icc 1 T, c₀ * γbar t ω * ‖V t ω‖ ^ 2 = c₀ * W ω by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring,
      show ∑ t ∈ Icc 1 T, c₁ * γbar t ω * ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 = c₁ * U T ω
        by dsimp only [U]; rw [optMuonAU_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun t _ ↦ by ring,
      show ∑ t ∈ Icc 1 T, c₂ * γbar t ω ^ 2 * ‖V t ω‖ ^ 2 = c₂ * D ω by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring] at hsum
    have hlow := isLowerBounded_iff.mp hLower (optMuonAX sgrad orth θ X₁ ξ (T + 1) ω)
    have hcW : c₀ * W ω ≤ F₁ + c₁ * U T ω + c₂ * D ω := by dsimp only [F₁]; linarith
    have := mul_le_mul_of_nonneg_left hcW (div_nonneg zero_le_one hc₀_pos.le)
    rwa [show (1 / c₀) * (c₀ * W ω) = W ω by field_simp [hc₀_pos.ne']] at this
  have hLT_ge1 : 1 ≤ LT := optMuonA_one_le_log_exp_add (Nat.cast_nonneg T)
  have hLT_sq : LT ≤ LT ^ 2 := by nlinarith
  have hEW : ∫ ω, W ω ∂μ ≤ optMuonACw n L θ hG F₁ * LT := by
    have hU_exp : ∫ ω, U T ω ∂μ ≤ optMuonACc n L θ hG * LT := by
      have h := optMuonA_sum_gammaBar_S_sq_expect_le θ hsmooth horth X₁ hsgrad_meas hVar hBG hIID T
      dsimp only [U]; simp only [optMuonAU_apply]; exact h.1.trans h.2
    have hint := integral_le_const_add_mul hW_int hUT_int
      ((1 / c₀) * (F₁ + c₂ * (optMuonACd hG * LT))) ((1 / c₀) * c₁) <| by
        filter_upwards [optMuonA_sum_gammaBar_sq_V_sq_le orth θ X₁ hBG hIID T] with ω hD
        have h1 : F₁ + c₁ * U T ω + c₂ * D ω ≤ F₁ + c₁ * U T ω + c₂ * (optMuonACd hG * LT) := by
          linarith [mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ c₂)]
        exact (hW_pw ω).trans ((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / c₀)).trans_eq
          (by ring))
    rw [optMuonACw_apply]
    have h1 : F₁ + c₁ * ∫ ω, U T ω ∂μ + c₂ * (optMuonACd hG * LT) ≤
        (F₁ + c₁ * optMuonACc n L θ hG + c₂ * optMuonACd hG) * LT := by
      linarith [le_mul_of_one_le_right hF1 hLT_ge1,
        mul_le_mul_of_nonneg_left hU_exp (by positivity : 0 ≤ c₁)]
    refine hint.trans <|
      ((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / c₀)).trans_eq' (by ring)).trans_eq ?_
    dsimp only [c₀, c₁, c₂]; ring
  have hEW2 : ∫ ω, W ω ^ 2 ∂μ ≤ optMuonACx n L θ hG F₁ * LT ^ 2 := by
    have hU2_exp : ∫ ω, U T ω ^ 2 ∂μ ≤ optMuonACu n L θ hG * LT ^ 2 := by
      have h := optMuonA_U_sq_expect_le θ hsmooth horth X₁ hsgrad_meas hVar hBG hIID T
      dsimp only [U]; simp only [optMuonAU_apply]; exact h
    have hint := integral_le_const_add_mul hW_sq_int hUT_sq_int
      ((3 / c₀ ^ 2) * (F₁ ^ 2 + c₂ ^ 2 * (optMuonACd hG ^ 2 * LT ^ 2))) ((3 / c₀ ^ 2) * c₁ ^ 2) <|
      by filter_upwards [optMuonA_sum_gammaBar_sq_V_sq_le orth θ X₁ hBG hIID T] with ω hD
         have hD_sq : D ω ^ 2 ≤ optMuonACd hG ^ 2 * LT ^ 2 :=
           (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
             hD 2).trans_eq (mul_pow _ _ 2)
         have h3sq : (F₁ + c₁ * U T ω + c₂ * D ω) ^ 2 ≤
             3 * (F₁ ^ 2 + c₁ ^ 2 * U T ω ^ 2 + c₂ ^ 2 * (optMuonACd hG ^ 2 * LT ^ 2)) := by
           have := mul_le_mul_of_nonneg_left hD_sq (sq_nonneg c₂)
           nlinarith [sq_nonneg (F₁ - c₁ * U T ω), sq_nonneg (c₁ * U T ω - c₂ * D ω),
             sq_nonneg (c₂ * D ω - F₁)]
         exact ((pow_le_pow_left₀ (hW_nn ω) (hW_pw ω) 2).trans_eq (by ring)).trans
           ((mul_le_mul_of_nonneg_left h3sq (by positivity : 0 ≤ (1 / c₀) ^ 2)).trans_eq (by ring))
    rw [optMuonACx_apply]
    have h1 : F₁ ^ 2 + c₁ ^ 2 * ∫ ω, U T ω ^ 2 ∂μ + c₂ ^ 2 * (optMuonACd hG ^ 2 * LT ^ 2) ≤
        (F₁ ^ 2 + c₁ ^ 2 * optMuonACu n L θ hG + c₂ ^ 2 * optMuonACd hG ^ 2) * LT ^ 2 := by
      linarith [le_mul_of_one_le_right (sq_nonneg F₁) (show 1 ≤ LT ^ 2 by nlinarith),
        mul_le_mul_of_nonneg_left hU2_exp (sq_nonneg c₁)]
    refine hint.trans <|
      ((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 / c₀ ^ 2)).trans_eq'
        (by ring)).trans_eq ?_
    dsimp only [c₀, c₁, c₂]; ring
  have hfinal : ∫ ω, α T ω * VV ω ∂μ ≤ 4 * ϖ ^ 4 * (∫ ω, W ω ∂μ + ∫ ω, W ω ^ 2 ∂μ) := by
    have h := integral_mono_ae hαVV_int ((hW_int.add hW_sq_int).const_mul (4 * ϖ ^ 4)) <| by
      filter_upwards [hG_ae] with ω hG_all
      exact optMuonA_alpha_VV_le_pathwise sgrad orth θ hhG X₁ ξ hT ω hG_all
    rw [integral_const_mul] at h
    rwa [show ∫ a, (W + fun ω ↦ W ω ^ 2) a ∂μ = ∫ ω, W ω ∂μ + ∫ ω, W ω ^ 2 ∂μ from
      integral_add hW_int hW_sq_int] at h
  rw [optMuonACv_apply]
  have hsum_exp : ∫ ω, W ω ∂μ + ∫ ω, W ω ^ 2 ∂μ ≤
      (optMuonACw n L θ hG F₁ + optMuonACx n L θ hG F₁) * LT ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hLT_sq (optMuonACw_nonneg n hL hθ hhG.le hF1)]
  refine hfinal.trans <|
    (mul_le_mul_of_nonneg_left hsum_exp (by positivity : 0 ≤ 4 * ϖ ^ 4)).trans_eq ?_
  dsimp only [ϖ]; ring

/-! ### 4. Theorem `the:it:MuonA`: Convergence of OptMuon-A -/

/-- Theorem `the:it:MuonA` (averaged gradient norm): for every $T \ge 1$,
$\mathbb{E}\!\left[\frac{1}{T}\sum_{t=1}^T \|\nabla f(X_t)\|_F\right] \le
C_{A,1} \frac{\ln^2(e + T)}{T^{1/2}} + C_{A,2} \frac{\sigma^{1/2} \ln(e + T)}{T^{1/4}}$. -/
theorem optMuonA_convergence {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) (hθ : 0 < θ) {σ hG fStar : ℝ} (hLower : IsLowerBounded f fStar)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (optMuonAX sgrad orth θ X₁ ξ t ω)‖ ∂μ ≤
      optMuonACA1 n L θ hG (f X₁ - fStar) * Real.log (Real.exp 1 + T) ^ 2 /
          (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonACA2 n L θ hG (f X₁ - fStar) * σ ^ (1 / 2 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  have hL : 0 ≤ L := (TauCeti.hasLipschitzGrad_iff.mp hsmooth).1
  have hσ : 0 ≤ σ := (isUnbiasedBoundedVar_iff.mp hVar).1
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hF1 : 0 ≤ f X₁ - fStar := sub_nonneg.mpr (isLowerBounded_iff.mp hLower X₁)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  set ℱ := sampleFiltration ξ hIID.measurable; set ϖ := Real.sqrt (1 + hG ^ 2)
  set F₁ := f X₁ - fStar; set LT := Real.log (Real.exp 1 + T); set Cz := optMuonACz n L θ hG F₁
  have hLT_ge1 : 1 ≤ LT := optMuonA_one_le_log_exp_add (Nat.cast_nonneg T)
  have hLT_nn : 0 ≤ LT := hLT_ge1.trans' zero_le_one; have hLT_sq : LT ≤ LT ^ 2 := by nlinarith
  have hCv_nn := optMuonACv_nonneg n hL hθ hhG.le hF1
  have hCc_nn := optMuonACc_nonneg n L θ hhG.le; have hCz_nn : 0 ≤ Cz := optMuonACz_nonneg ..
  have hgrad_meas := measurable_of_continuous_frob_matrix hsmooth.continuous_grad
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hG_ae := ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T
  let α := optMuonAAlpha sgrad orth θ X₁ ξ; let X := optMuonAX sgrad orth θ X₁ ξ
  let G := optMuonAG sgrad orth θ X₁ ξ; let V := optMuonAV sgrad orth θ X₁ ξ
  let S := optMuonAS gradf sgrad orth θ X₁ ξ; let ε := optMuonAEps gradf sgrad orth θ X₁ ξ
  let VV : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖V t ω‖ ^ 2
  let SS : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖S t ω‖ ^ 2
  let GG : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖G t ω‖ ^ 2
  let Gr2 : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖ ^ 2
  let Ep2 : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ‖ε t ω‖ ^ 2
  let AS : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, α t ω * ‖S t ω‖ ^ 2
  have hα_sm t : StronglyMeasurable (α t) :=
    (stronglyMeasurable_optMuonAAlpha hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono
      (ℱ.le (t - 1))
  have hinv_α_sm : StronglyMeasurable (fun ω ↦ (α T ω)⁻¹) :=
    ((hα_sm T).measurable.inv).stronglyMeasurable
  have hV_sm t : StronglyMeasurable (V t) :=
    (stronglyMeasurable_optMuonAV hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t)
  have hS_sm t : StronglyMeasurable (S t) :=
    (stronglyMeasurable_optMuonAS hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable
      t).mono (ℱ.le t)
  have hG_sm t : StronglyMeasurable (G t) :=
    (stronglyMeasurable_optMuonAG hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t)
  have hε_sm t : StronglyMeasurable (ε t) :=
    (stronglyMeasurable_optMuonAEps hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable
      t).mono (ℱ.le t)
  have hgr_sm t : StronglyMeasurable (fun ω ↦ gradf (X t ω)) :=
    stronglyMeasurable_of_measurable_matrix (hgrad_meas.comp
      (((stronglyMeasurable_optMuonAX hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono
        (ℱ.le (t - 1))).measurable))
  have hAS_sm : StronglyMeasurable AS := Finset.stronglyMeasurable_fun_sum (Icc 1 T) fun t _ ↦
    (hα_sm t).mul ((continuous_norm.comp_stronglyMeasurable (hS_sm t)).pow 2)
  have hinv_α_le : ∀ ω, (α T ω)⁻¹ ≤ Real.sqrt (1 + GG ω) := fun ω ↦ by
    dsimp only [α]; rw [optMuonAAlpha_eq_rho, Real.sqrt_eq_rpow]
    have h1 := inv_rho_le_rpow_one_add_runningSumSq (fun i ↦ ‖G i ω‖) (q := 1 / 2)
      (by norm_num) (T - 1)
    have h2 : runningSumSq (fun i ↦ ‖G i ω‖) (T - 1) ≤ GG ω :=
      (runningSumSq_mono (fun i ↦ ‖G i ω‖) (Nat.sub_le T 1)).trans_eq (runningSumSq_def ..)
    exact h1.trans (Real.rpow_le_rpow
      (by linarith [runningSumSq_nonneg (fun i ↦ ‖G i ω‖) (T - 1)]) (by linarith) (by norm_num))
  have hGG_ub_ae : ∀ᵐ ω ∂μ, GG ω ≤ (T : ℝ) * hG ^ 2 := by
    filter_upwards [hG_ae] with ω hG_all
    exact sum_Icc_le_mul_of_le fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hG_all t ht) 2
  have hZ_int : Integrable (fun ω ↦ Real.sqrt (1 + GG ω)) μ :=
    integrable_sqrt_of_sm_bdd (stronglyMeasurable_const.add (sm_sum_norm_sq hG_sm T))
      (1 + (T : ℝ) * hG ^ 2) <| by filter_upwards [hGG_ub_ae] with ω hω; linarith
  have hinv_α_int : Integrable (fun ω ↦ (α T ω)⁻¹) μ :=
    integrable_nn_bdd hinv_α_sm (Real.sqrt (1 + (T : ℝ) * hG ^ 2))
      (fun ω ↦ inv_nonneg.mpr (optMuonAAlpha_pos _ _ _ _ _ T ω).le) <| by
      filter_upwards [hGG_ub_ae] with ω hω
      exact (hinv_α_le ω).trans (Real.sqrt_le_sqrt (by linarith))
  set Z := ∫ ω, Real.sqrt (1 + GG ω) ∂μ
  have hZ_nn : 0 ≤ Z := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hEinv_le_Z : ∫ ω, (α T ω)⁻¹ ∂μ ≤ Z := integral_mono hinv_α_int hZ_int hinv_α_le
  have hEinv_nn : 0 ≤ ∫ ω, (α T ω)⁻¹ ∂μ :=
    integral_nonneg fun ω ↦ inv_nonneg.mpr (optMuonAAlpha_pos _ _ _ _ _ T ω).le
  have hVV_ub_ae : ∀ᵐ ω ∂μ, VV ω ≤ (T : ℝ) * ϖ ^ 4 := by
    filter_upwards [hG_ae] with ω hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    exact sum_Icc_le_mul_of_le fun t ht ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (hpre.2.2.2.1 t (Finset.mem_Icc.mp ht).2).2 2).trans_eq (show (ϖ ^ 2) ^ 2 = ϖ ^ 4 by ring)
  have hαVV_int : Integrable (fun ω ↦ α T ω * VV ω) μ :=
    integrable_nn_bdd ((hα_sm T).mul (sm_sum_norm_sq hV_sm T)) ((T : ℝ) * ϖ ^ 4)
      (fun ω ↦ mul_nonneg (optMuonAAlpha_pos _ _ _ _ _ T ω).le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) <| by
      filter_upwards [hVV_ub_ae] with ω hω
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (optMuonAAlpha_le_one _ _ _ _ _ T ω)).trans hω
  have hsqrtVV_int := integrable_sqrt_of_sm_bdd (sm_sum_norm_sq hV_sm T) ((T : ℝ) * ϖ ^ 4) hVV_ub_ae
  have hEsqrtVV : ∫ ω, Real.sqrt (VV ω) ∂μ ≤ Real.sqrt (optMuonACv n L θ hG F₁ * LT ^ 2 * Z) := by
    have hprod_eq : (fun ω ↦ Real.sqrt (VV ω)) = fun ω ↦ Real.sqrt ((α T ω * VV ω) * (α T ω)⁻¹) :=
      funext fun ω ↦ by
        congr 1; rw [mul_assoc, mul_comm (VV ω), ← mul_assoc,
          mul_inv_cancel₀ (optMuonAAlpha_pos sgrad orth θ X₁ ξ T ω).ne', one_mul]
    rw [hprod_eq]
    have hcs := integral_sqrt_mul_le hαVV_int hinv_α_int (hprod_eq ▸ hsqrtVV_int)
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (optMuonAAlpha_pos _ _ _ _ _ T ω).le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Filter.Eventually.of_forall fun ω ↦ inv_nonneg.mpr (optMuonAAlpha_pos _ _ _ _ _ T ω).le)
    have hRR := optMuonA_alpha_sum_V_sq_expect_le θ hθ hLower hsmooth horth X₁ hsgrad_meas hVar
      hBG hIID T
    exact hcs.trans (Real.sqrt_le_sqrt (mul_le_mul hRR hEinv_le_Z hEinv_nn (by positivity)))
  have hSS_ub_ae : ∀ᵐ ω ∂μ, SS ω ≤ (T : ℝ) * (4 * ϖ ^ 4) := by
    filter_upwards [hG_ae] with ω hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    exact sum_Icc_le_mul_of_le fun t ht ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (hpre.2.2.2.2.1 t (Finset.mem_Icc.mp ht).2) 2).trans_eq
      (show (2 * ϖ ^ 2) ^ 2 = 4 * ϖ ^ 4 by ring)
  have hAS_ub_ae : ∀ᵐ ω ∂μ, AS ω ≤ (T : ℝ) * (4 * ϖ ^ 4) := by
    filter_upwards [hSS_ub_ae] with ω hSS
    exact (Finset.sum_le_sum fun t _ ↦
      mul_le_of_le_one_left (sq_nonneg _) (optMuonAAlpha_le_one _ _ _ _ _ t ω)).trans hSS
  have hAS_int : Integrable AS μ := integrable_nn_bdd hAS_sm ((T : ℝ) * (4 * ϖ ^ 4))
    (fun ω ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (optMuonAAlpha_pos _ _ _ _ _ t ω).le (sq_nonneg _)) hAS_ub_ae
  have hsqrtSS_int := integrable_sqrt_of_sm_bdd (sm_sum_norm_sq hS_sm T) ((T : ℝ) * (4 * ϖ ^ 4))
    hSS_ub_ae
  have hsqrtAS_inv_int : Integrable (fun ω ↦ Real.sqrt (AS ω * (α T ω)⁻¹)) μ :=
    integrable_sqrt_of_sm_bdd (hAS_sm.mul hinv_α_sm)
      ((T : ℝ) * (4 * ϖ ^ 4) * Real.sqrt (1 + (T : ℝ) * hG ^ 2)) <| by
      filter_upwards [hAS_ub_ae, hGG_ub_ae] with ω hAS hGG
      exact mul_le_mul hAS ((hinv_α_le ω).trans (Real.sqrt_le_sqrt (by linarith)))
        (inv_nonneg.mpr (optMuonAAlpha_pos _ _ _ _ _ T ω).le) (by positivity)
  have hEsqrtSS : ∫ ω, Real.sqrt (SS ω) ∂μ ≤ Real.sqrt (ϖ * optMuonACc n L θ hG * LT * Z) := by
    have hint := (integral_mono_ae hsqrtSS_int (hsqrtAS_inv_int.const_mul (Real.sqrt ϖ)) <| by
      filter_upwards [hG_ae] with ω hG_all
      have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
      have hαT_pos : 0 < α T ω := optMuonAAlpha_pos sgrad orth θ X₁ ξ T ω
      have hsum : SS ω ≤ ϖ * (AS ω * (α T ω)⁻¹) := by
        rw [show ϖ * (AS ω * (α T ω)⁻¹) = (ϖ * (α T ω)⁻¹) * AS ω by ring, Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have h1 : 1 ≤ ϖ * (α T ω)⁻¹ * α t ω := by
          rw [show ϖ * (α T ω)⁻¹ * α t ω = ϖ * α t ω / α T ω by ring, one_le_div hαT_pos]
          exact (div_le_iff₀ (optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω)).mp (hpre.2.1 t ht)
        exact ((mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq' (one_mul _)).trans_eq
          (by ring)
      exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_mul (Real.sqrt_nonneg _) _)).trans_eq
      (integral_const_mul _ _)
    have hcs := integral_sqrt_mul_le hAS_int hinv_α_int hsqrtAS_inv_int
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun t _ ↦
        mul_nonneg (optMuonAAlpha_pos _ _ _ _ _ t ω).le (sq_nonneg _))
      (Filter.Eventually.of_forall fun ω ↦ inv_nonneg.mpr (optMuonAAlpha_pos _ _ _ _ _ T ω).le)
    have hCc := (optMuonA_sum_gammaBar_S_sq_expect_le θ hsmooth horth X₁ hsgrad_meas hVar hBG
      hIID T).2
    have hbd := hcs.trans (Real.sqrt_le_sqrt (mul_le_mul hCc hEinv_le_Z hEinv_nn (by positivity)))
    exact (hint.trans (mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _))).trans_eq
      (by rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]; congr 1; ring)
  have hsqrtGr2_int : Integrable (fun ω ↦ Real.sqrt (Gr2 ω)) μ :=
    integrable_sqrt_of_sm_bdd (sm_sum_norm_sq hgr_sm T) ((T : ℝ) * hG ^ 2) <|
      Filter.Eventually.of_forall fun ω ↦
        sum_Icc_le_mul_of_le fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd _) 2
  have hEsqrtGr2 : ∫ ω, Real.sqrt (Gr2 ω) ∂μ ≤ Cz * Real.sqrt Z * LT := by
    have hint := integral_le_mul_add_mul hsqrtGr2_int hsqrtVV_int hsqrtSS_int
      (Real.sqrt 2) (Real.sqrt 2) fun ω ↦ by
        have hsum : Gr2 ω ≤ 2 * VV ω + 2 * SS ω := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hde : gradf (X t ω) = V t ω - S t ω := by
            dsimp only [S, V, X]; rw [optMuonAS_apply, sub_sub_cancel]
          have htri : ‖gradf (X t ω)‖ ≤ ‖V t ω‖ + ‖S t ω‖ := hde ▸ norm_sub_le _ _
          nlinarith [sq_nonneg (‖V t ω‖ - ‖S t ω‖), norm_nonneg (gradf (X t ω))]
        exact (Real.sqrt_le_sqrt hsum).trans ((sqrt_add_le
          (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq
          (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]))
    have h1 : Real.sqrt 2 * ∫ ω, Real.sqrt (VV ω) ∂μ ≤
        Real.sqrt (2 * optMuonACv n L θ hG F₁) * Real.sqrt Z * LT :=
      (mul_le_mul_of_nonneg_left hEsqrtVV (Real.sqrt_nonneg _)).trans_eq (by
        rw [← Real.sqrt_mul zero_le_two, show 2 * (optMuonACv n L θ hG F₁ * LT ^ 2 * Z) =
          (2 * optMuonACv n L θ hG F₁) * Z * LT ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hLT_nn])
    have h2 : Real.sqrt 2 * ∫ ω, Real.sqrt (SS ω) ∂μ ≤
        Real.sqrt (2 * ϖ * optMuonACc n L θ hG) * Real.sqrt Z * LT :=
      ((mul_le_mul_of_nonneg_left hEsqrtSS (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show ϖ * optMuonACc n L θ hG * LT * Z ≤
          ϖ * optMuonACc n L θ hG * LT ^ 2 * Z by
            nlinarith [show 0 ≤ ϖ * optMuonACc n L θ hG * Z by positivity]))
          (Real.sqrt_nonneg _))).trans_eq (by
        rw [← Real.sqrt_mul zero_le_two, show 2 * (ϖ * optMuonACc n L θ hG * LT ^ 2 * Z) =
          (2 * ϖ * optMuonACc n L θ hG) * Z * LT ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hLT_nn])
    have : Cz = Real.sqrt (2 * optMuonACv n L θ hG F₁) +
        Real.sqrt (2 * ϖ * optMuonACc n L θ hG) := optMuonACz_apply ..
    rw [this]; linarith
  have hEp2_ub_ae : ∀ᵐ ω ∂μ, Ep2 ω ≤ (T : ℝ) * (2 * hG) ^ 2 := by
    filter_upwards [hG_ae] with ω hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    exact sum_Icc_le_mul_of_le fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hpre.2.2.2.2.2 t ht) 2
  have hEp2_int : Integrable Ep2 μ := integrable_nn_bdd (sm_sum_norm_sq hε_sm T)
    ((T : ℝ) * (2 * hG) ^ 2) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hEp2_ub_ae
  have hsqrtEp2_int := integrable_sqrt_of_sm_bdd (sm_sum_norm_sq hε_sm T) ((T : ℝ) * (2 * hG) ^ 2)
    hEp2_ub_ae
  have hEsqrtEp2 : ∫ ω, Real.sqrt (Ep2 ω) ∂μ ≤ σ * Real.sqrt (T : ℝ) := by
    have hE_Ep2 : ∫ ω, Ep2 ω ∂μ ≤ (T : ℝ) * σ ^ 2 := by
      have hterm_int : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ ‖ε t ω‖ ^ 2) μ := fun t ht ↦
        integrable_nn_bdd ((continuous_norm.comp_stronglyMeasurable (hε_sm t)).pow 2)
          ((2 * hG) ^ 2) (fun _ ↦ sq_nonneg _) <| by
            filter_upwards [hG_ae] with ω hG_all
            have hpre :=
              optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
            exact pow_le_pow_left₀ (norm_nonneg _) (hpre.2.2.2.2.2 t ht) 2
      dsimp only [Ep2]; rw [integral_finsetSum (Icc 1 T) hterm_int]
      refine sum_Icc_le_mul_of_le fun t ht ↦ ?_
      have ht1 := (Finset.mem_Icc.mp ht).1
      rw [show (fun ω ↦ ‖ε t ω‖ ^ 2) = fun ω ↦ ‖sgrad (X t ω) (ξ t ω) - gradf (X t ω)‖ ^ 2
        from funext fun ω ↦ by
          dsimp only [ε, X]; rw [optMuonAEps_apply, optMuonAG_eq sgrad orth θ X₁ ξ ht1 ω]]
      exact integral_norm_sgrad_sub_gradf_sq_le hgrad_meas hsgrad_meas hVar hBG hIID ht1
        (stronglyMeasurable_optMuonAX hsgrad_meas horth.measurable θ X₁ hIID.measurable t)
    exact ((integral_sqrt_le_sqrt_integral hEp2_int hsqrtEp2_int
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (Real.sqrt_le_sqrt hE_Ep2)).trans_eq (by rw [Real.sqrt_mul hT_pos.le, Real.sqrt_sq hσ,
        mul_comm])
  have hZ_ub : Z ≤ (2 + 8 * Cz ^ 2) * LT ^ 2 + 2 * Real.sqrt 2 * σ * Real.sqrt (T : ℝ) := by
    have hadd_int : Integrable (fun ω ↦ Real.sqrt (Gr2 ω) + Real.sqrt (Ep2 ω)) μ :=
      hsqrtGr2_int.add hsqrtEp2_int
    have hint := integral_le_const_add_mul hZ_int hadd_int 1 (Real.sqrt 2) <|
      Filter.Eventually.of_forall fun ω ↦ by
        have hsum : GG ω ≤ 2 * Gr2 ω + 2 * Ep2 ω := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hde : G t ω = gradf (X t ω) + ε t ω := by
            dsimp only [ε, G, X]; rw [optMuonAEps_apply, add_sub_cancel]
          have htri : ‖G t ω‖ ≤ ‖gradf (X t ω)‖ + ‖ε t ω‖ := hde ▸ norm_add_le _ _
          nlinarith [sq_nonneg (‖gradf (X t ω)‖ - ‖ε t ω‖), norm_nonneg (G t ω)]
        have h1 : 0 ≤ 2 * Gr2 ω := mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have h2 : 0 ≤ 2 * Ep2 ω := mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have h3 := (Real.sqrt_le_sqrt (by linarith : 1 + GG ω ≤ 1 + (2 * Gr2 ω + 2 * Ep2 ω))).trans
          (sqrt_add_le zero_le_one (add_nonneg h1 h2))
        have h4 := sqrt_add_le h1 h2
        rw [Real.sqrt_one] at h3; rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two] at h4
        linarith
    have hadd_eq : ∫ ω, (Real.sqrt (Gr2 ω) + Real.sqrt (Ep2 ω)) ∂μ =
        ∫ ω, Real.sqrt (Gr2 ω) ∂μ + ∫ ω, Real.sqrt (Ep2 ω) ∂μ :=
      integral_add hsqrtGr2_int hsqrtEp2_int
    rw [hadd_eq] at hint
    have hZ_self : Z ≤ 2 * max ((Real.sqrt 2 * Cz * LT) * Real.sqrt Z)
        (1 + Real.sqrt 2 * σ * Real.sqrt (T : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hEsqrtGr2 (Real.sqrt_nonneg 2)
      have := mul_le_mul_of_nonneg_left hEsqrtEp2 (Real.sqrt_nonneg 2)
      have := le_max_left ((Real.sqrt 2 * Cz * LT) * Real.sqrt Z)
        (1 + Real.sqrt 2 * σ * Real.sqrt (T : ℝ))
      have := le_max_right ((Real.sqrt 2 * Cz * LT) * Real.sqrt Z)
        (1 + Real.sqrt 2 * σ * Real.sqrt (T : ℝ))
      linarith
    refine (le_max_of_le_two_max_mul_sqrt hZ_nn (by positivity) hZ_self).trans (max_le ?_ ?_)
    · rw [show 4 * (Real.sqrt 2 * Cz * LT) ^ 2 = 8 * Cz ^ 2 * LT ^ 2 by
        calc 4 * (Real.sqrt 2 * Cz * LT) ^ 2 = 4 * (Real.sqrt 2) ^ 2 * Cz ^ 2 * LT ^ 2 := by ring
          _ = 8 * Cz ^ 2 * LT ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring]
      nlinarith [show 1 ≤ LT ^ 2 by nlinarith,
        show 0 ≤ 2 * Real.sqrt 2 * σ * Real.sqrt (T : ℝ) by positivity]
    · nlinarith [show 1 ≤ LT ^ 2 by nlinarith, show 0 ≤ 8 * Cz ^ 2 * LT ^ 2 by positivity]
  have havg_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖) μ :=
    integrable_nn_bdd ((Finset.stronglyMeasurable_fun_sum (Icc 1 T) fun t _ ↦
      continuous_norm.comp_stronglyMeasurable (hgr_sm t)).const_mul (T : ℝ)⁻¹) hG
      (fun _ ↦ mul_nonneg (inv_nonneg.mpr hT_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) <|
      Filter.Eventually.of_forall fun ω ↦
        (mul_le_mul_of_nonneg_left (sum_Icc_le_mul_of_le fun t _ ↦ hgrad_bdd _)
          (inv_nonneg.mpr hT_pos.le)).trans_eq (inv_mul_cancel_left₀ hT_pos.ne' hG)
  have hmain : ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖ ∂μ ≤
      (Real.sqrt (T : ℝ))⁻¹ * ∫ ω, Real.sqrt (Gr2 ω) ∂μ :=
    (integral_mono havg_int (hsqrtGr2_int.const_mul (Real.sqrt (T : ℝ))⁻¹) fun ω ↦ by
      have hsq := sq_sum_le_card_mul_sum_sq (s := Icc 1 T) (f := fun t ↦ ‖gradf (X t ω)‖)
      rw [show ((Icc 1 T).card : ℝ) = (T : ℝ) by simp [Nat.card_Icc]] at hsq
      have hle : ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖ ≤ Real.sqrt (T : ℝ) * Real.sqrt (Gr2 ω) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), ← Real.sqrt_mul hT_pos.le]
        exact Real.sqrt_le_sqrt hsq
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT_pos.le)).trans_eq (by
        have hsT : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
        field_simp [hT_pos.ne', hsT]; rw [Real.sq_sqrt hT_pos.le])).trans_eq
      (integral_const_mul _ _)
  have hsqrtZ : Real.sqrt Z ≤ Real.sqrt (2 + 8 * Cz ^ 2) * LT +
      (2 : ℝ) ^ (3 / 4 : ℝ) * σ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.sqrt ((2 + 8 * Cz ^ 2) * LT ^ 2) = Real.sqrt (2 + 8 * Cz ^ 2) * LT := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hLT_nn]
    have h2 : Real.sqrt (2 * Real.sqrt 2 * σ * Real.sqrt (T : ℝ)) =
        (2 : ℝ) ^ (3 / 4 : ℝ) * σ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      have h2c : Real.sqrt (2 * Real.sqrt 2) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          show (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one], ← Real.rpow_mul zero_le_two]; norm_num
      have hTc : Real.sqrt (Real.sqrt (T : ℝ)) = (T : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), h2c, Real.sqrt_eq_rpow σ,
        hTc]
    exact (Real.sqrt_le_sqrt hZ_ub).trans
      ((sqrt_add_le (by positivity) (by positivity)).trans_eq (by rw [h1, h2]))
  have hsT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hT_rpow : (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hT_pos]; norm_num
  have hT4_ne : (T : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  have hT2_ne : (T : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  calc ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖ ∂μ
      ≤ (Real.sqrt (T : ℝ))⁻¹ * ∫ ω, Real.sqrt (Gr2 ω) ∂μ := hmain
    _ ≤ (Real.sqrt (T : ℝ))⁻¹ * (Cz * Real.sqrt Z * LT) :=
        mul_le_mul_of_nonneg_left hEsqrtGr2 (inv_nonneg.mpr hsT_pos.le)
    _ ≤ (Real.sqrt (T : ℝ))⁻¹ * (Cz * (Real.sqrt (2 + 8 * Cz ^ 2) * LT +
          (2 : ℝ) ^ (3 / 4 : ℝ) * σ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) * LT) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrtZ hCz_nn) hLT_nn) (inv_nonneg.mpr hsT_pos.le)
    _ = optMuonACA1 n L θ hG F₁ * LT ^ 2 / (T : ℝ) ^ (1 / 2 : ℝ) +
          optMuonACA2 n L θ hG F₁ * σ ^ (1 / 2 : ℝ) * LT / (T : ℝ) ^ (1 / 4 : ℝ) := by
        rw [optMuonACA1_apply, optMuonACA2_apply, Real.sqrt_eq_rpow]
        dsimp only [Cz]; field_simp [hT2_ne, hT4_ne]; rw [← hT_rpow]; ring

/-- Theorem `the:it:MuonA` (uniform random iterate output): if $R \sim \mathrm{Unif}\{1, \dots, T\}$
is independent of $\mathcal{F}_T$, then $\mathbb{E}[\|\nabla f(X_R)\|_F]$ satisfies the same
explicit convergence bound. -/
theorem optMuonA_convergence_uniform_output {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) (hθ : 0 < θ) {σ hG fStar : ℝ} (hLower : IsLowerBounded f fStar)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) {T : ℕ} (hT : 1 ≤ T)
    {R : Ω → ℕ} (hR_meas : Measurable R)
    (hR_law : Measure.map R μ = Measure.uniformOfFinset (Icc 1 T))
    (hR_indep : Indep (MeasurableSpace.comap R inferInstance)
      (sampleFiltration ξ hIID.measurable T) μ) :
    ∫ ω, ‖gradf (optMuonAX sgrad orth θ X₁ ξ (R ω) ω)‖ ∂μ ≤
      optMuonACA1 n L θ hG (f X₁ - fStar) * Real.log (Real.exp 1 + T) ^ 2 /
          (T : ℝ) ^ (1 / 2 : ℝ) +
        optMuonACA2 n L θ hG (f X₁ - fStar) * σ ^ (1 / 2 : ℝ) *
          Real.log (Real.exp 1 + T) / (T : ℝ) ^ (1 / 4 : ℝ) := by
  have hgrad_meas := measurable_of_continuous_frob_matrix hsmooth.continuous_grad
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  rw [integral_norm_gradf_uniform_output_eq hgrad_meas hgrad_bdd
    (fun t _ _ ↦ stronglyMeasurable_optMuonAX hsgrad_meas horth.measurable θ X₁ hIID.measurable t)
    hR_meas hR_law hR_indep]
  exact optMuonA_convergence θ hθ hLower hsmooth horth X₁ hsgrad_meas hVar hBG hIID hT

end Papers.arxiv_2606_08783

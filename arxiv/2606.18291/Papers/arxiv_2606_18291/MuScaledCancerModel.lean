module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Lopez, Hector Carmenate, Jyrko
   Correa-Morris, "A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics",
   arXiv:2606.18291, https://arxiv.org/abs/2606.18291. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18291.LogisticAlleeGLAP
public import Papers.arxiv_2606_18291.MuScaledTransform

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\mu$-Scaled Generalized Transform Analysis of the Logistic--Allee Cancer Model

Formalizes the $\mu$-scaled Transform--Adomian decomposition for the fractional logistic--Allee
tumor growth model with derivative $G_{T,\mu}^\alpha$ ($\alpha \in (0, 1]$, $\mu > 0$), under
standard Lean axioms.

## Main declarations

* `muGenLaplace_linear_scheme`, `muGlapN0`, `hasMuGenDerivWithinAt_muGlapN0`,
  `muGenLaplace_muGlapN0`, `eqOn_muGlapN0_of_muGenLaplace`: linearized ODE, $N_0$, uniqueness.
* `muGlapA0`, `muGlapB0`, `muGlapI1`, `muGlapI2`, `muGlapN1`, `muGlapS1`: Adomian & $N_1, S_1$.
* `muConv_eigenfunc_mul_eq`, `muConv_eigenfunc_muGlapB0`, `muConv_eigenfunc_muGlapA0`,
  `muGlapI1_eq_integral`, `muGlapI2_eq_integral`, `muGlapI1_eq_integral_E`,
  `muGlapI2_eq_integral_E`, `muGlapN1_eq_muConv`: $\mu$-convolution and substitution identities.
* `hasMuGenDerivWithinAt_muGlapN1`, `hasMuGenDerivWithinAt_muGlapS1`,
  `muGenLaplace_muGlapN1_of_hasMuGenLaplace`, `muGenLaplace_muGlapN1`,
  `muGlap_log_arg_pos_iff`, `muGlap_admissible_Icc_of_endpoints`: ODEs, transforms, admissibility.

## Source correspondence

Corresponds to the cancer-model tail of `\label{sec:mu_transform}` and
`\label{app:computation_N1_mu}` of Lopez, Carmenate, and Correa-Morris (`arXiv:2606.18291`),
using `\label{constant}`, and `\label{t:mu_convolution}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18291

open Filter MeasureTheory Set
open scoped Topology Interval

private lemma muEigenfunc_pos (T : ℝ → ℝ → ℝ) (α μ c t : ℝ) : 0 < muEigenfunc T α μ c t := by
  rw [muEigenfunc_apply]; exact Real.exp_pos _

/-! ### 1. Linearized $\mu$-Scaled Scheme and Zeroth Component `N₀` -/

section ZerothComponent

/-- Linearized $\mu$-scaled transform equation: if `N` is locally absolutely continuous on
`[0, ∞)` with `N 0 = η` and `G_{T,μ}^α N = k₁ N - k₄` on `(0, ∞)`, then
`CC_{T,μ}^α[N](s, μ) = μ η / (s - k₁) - k₄ μ / (s (s - k₁))` for `Re(s) > 0`, `s ≠ k₁`. -/
theorem IsGenLaplaceKernel.muGenLaplace_linear_scheme
    {T : ℝ → ℝ → ℝ} {α μ a b c d η : ℝ} {N : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ)
    (hN_ac : LocallyAbsolutelyContinuousOn N (Ici 0)) (hN0 : N 0 = η)
    (hode : ∀ t ∈ Ioi (0 : ℝ), HasMuGenDerivWithinAt T α μ N
      (alleeK1 a b c d * N t - alleeK4 a b c d) (Ici 0) t)
    (hN_lap : HasMuGenLaplace T α μ N s) (hs : 0 < s.re) (hs_ne : s ≠ (alleeK1 a b c d : ℂ)) :
    muGenLaplace T α μ N s = (μ : ℂ) * (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
      (alleeK4 a b c d : ℂ) * (μ : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))) := by
  have h1 := hK.hasMuGenLaplace_const_one hμ hs
  have hcomb := hasMuGenLaplace_linear_comb (c := alleeK1 a b c d) (k := -alleeK4 a b c d)
    hμ.ne' hN_lap h1
  have hdt := hK.muGenLaplace_muGenDerivWithin hα0 hα1 hμ hN_ac hN_lap
    (hasMuGenLaplace_iff.mpr ((hasMuGenLaplace_iff.mp hcomb).congr_fun (fun t ht ↦ by
      rw [(hode t ht).muGenDerivWithin]; push_cast; ring) measurableSet_Ioi))
  rw [hN0, show muGenLaplace T α μ (muGenDerivWithin T α μ N (Ici 0)) s =
      muGenLaplace T α μ (fun t ↦ alleeK1 a b c d * N t + (-alleeK4 a b c d) * 1) s from by
    simp only [muGenLaplace_apply]
    exact congrArg ((μ : ℂ) * ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [(hode t ht).muGenDerivWithin]; push_cast; ring),
    muGenLaplace_linear_comb hμ.ne' hN_lap h1, hK.muGenLaplace_const_one hμ hs] at hdt
  have hsk1 := sub_ne_zero.mpr hs_ne; have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  push_cast at hdt; apply mul_left_cancel₀ hsk1; field_simp [hs0, hsk1] at hdt ⊢
  linear_combination -hdt

/-- Zeroth-order $\mu$-scaled GLAP solution component `N₀(t, μ)`. -/
noncomputable def muGlapN0 (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) : ℝ :=
  muEigenfunc T α μ (alleeK1 a b c d) t * glapH1 a b c d η + glapH2 a b c d
/-- Definitional unfolding lemma for `muGlapN0`. -/
theorem muGlapN0_def (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) : muGlapN0 T α μ a b c d η =
    fun t ↦ muEigenfunc T α μ (alleeK1 a b c d) t * glapH1 a b c d η + glapH2 a b c d := by rfl
/-- Pointwise evaluation formula for `muGlapN0`. -/
@[grind =] theorem muGlapN0_apply (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapN0 T α μ a b c d η t =
      muEigenfunc T α μ (alleeK1 a b c d) t * glapH1 a b c d η + glapH2 a b c d := by rfl
/-- Expression of `muGlapN0` in terms of `alleeN0Var` and the deformed time `y_μ(t)`. -/
theorem muGlapN0_eq_var (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapN0 T α μ a b c d η t = alleeN0Var a b c d η (muTimeScale T α μ t) := by
  rw [muGlapN0_apply, alleeN0Var_apply, muEigenfunc_apply]; ring
/-- Initial condition preservation `N₀(0, μ) = η`. -/
@[simp] theorem muGlapN0_zero (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapN0 T α μ a b c d η 0 = η := by
  rw [muGlapN0_eq_var, muTimeScale_zero, alleeN0Var_zero]
/-- Rescaled-kernel equivalence `muGlapN0 T α μ = glapN0 (fun ω r ↦ T (ω / μ) r) α`. -/
theorem muGlapN0_eq_glapN0_comp_div {μ : ℝ} (hμ : μ ≠ 0) (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    muGlapN0 T α μ a b c d η t = glapN0 (fun ω r ↦ T (ω / μ) r) α a b c d η t := by
  rw [muGlapN0_eq_var, glapN0_apply, muTimeScale_eq_genTimeScale_comp_div hμ]

/-- Linear $\mu$-scaled generalized ODE satisfied by `N₀(t, μ)` on `(0, ∞)`. -/
theorem IsGenLaplaceKernel.hasMuGenDerivWithinAt_muGlapN0
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) (ht : 0 < t) (hk1 : alleeK1 a b c d ≠ 0) :
    HasMuGenDerivWithinAt T α μ (muGlapN0 T α μ a b c d η)
      (alleeK1 a b c d * muGlapN0 T α μ a b c d η t - alleeK4 a b c d) (Ioi 0) t := by
  rw [hasMuGenDerivWithinAt_def, funext (muGlapN0_eq_glapN0_comp_div hμ.ne' T α a b c d η)]
  exact (hK.comp_div hμ).hasGenDerivWithinAt_glapN0 hα0 hα1 ht hk1

/-- Existence and closed-form $\mu$-scaled transform of `N₀(t, μ)` for `max 0 k₁ < Re(s)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_muGlapN0
    {T : ℝ → ℝ → ℝ} {α μ a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (hk1 : alleeK1 a b c d ≠ 0) (hs : max 0 (alleeK1 a b c d) < s.re) :
    HasMuGenLaplace T α μ (muGlapN0 T α μ a b c d η) s ∧
      muGenLaplace T α μ (muGlapN0 T α μ a b c d η) s =
        (μ : ℂ) * (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
          (alleeK4 a b c d : ℂ) * (μ : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))) := by
  have hfn : muGlapN0 T α μ a b c d η = glapN0 (fun ω r ↦ T (ω / μ) r) α a b c d η :=
    funext (muGlapN0_eq_glapN0_comp_div hμ.ne' T α a b c d η)
  obtain ⟨hhas, heq⟩ := (hK.comp_div hμ).genLaplace_glapN0 (η := η) hk1 hs
  refine ⟨(hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne' _ s).mpr (hfn ▸ hhas), ?_⟩
  rw [muGenLaplace_eq_mul_genLaplace_scaled hμ.ne', hfn, heq]; ring

private lemma laplaceTransform_alleeN0Var {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hk1 : alleeK1 a b c d ≠ 0)
    (hs : max 0 (alleeK1 a b c d) < s.re) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (alleeN0Var a b c d η r : ℂ)) (Ioi 0) ∧
      LaplaceTransform.laplaceTransform (alleeN0Var a b c d η) s =
        (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
          (alleeK4 a b c d : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))) := by
  obtain ⟨hhas, heq⟩ := hK.muGenLaplace_muGlapN0 (μ := 1) one_pos (η := η) hk1 hs
  have hfn : muGlapN0 T α 1 a b c d η = fun t ↦ alleeN0Var a b c d η (muTimeScale T α 1 t) :=
    funext (muGlapN0_eq_var T α 1 a b c d η)
  rw [hfn, hK.hasMuGenLaplace_comp_muTimeScale_iff one_pos] at hhas
  rw [hfn, hK.muGenLaplace_comp_muTimeScale one_pos] at heq; exact ⟨hhas, by simpa using heq⟩

/-- Uniqueness of `N₀(t, μ)` via classical Laplace inversion on `[0, ∞)` when
`CC_{T,μ}^α[N](s, μ) = μ η / (s - k₁) - k₄ μ / (s (s - k₁))` on `Re(s) ≥ σ₀`. -/
theorem IsGenLaplaceKernel.eqOn_muGlapN0_of_muGenLaplace
    {T : ℝ → ℝ → ℝ} {α μ a b c d η σ₀ : ℝ} {N : ℝ → ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hk1 : alleeK1 a b c d ≠ 0)
    (hσ : max 0 (alleeK1 a b c d) < σ₀) (hN_cont : ContinuousOn N (Ici 0))
    (hN_int : HasMuGenLaplace T α μ N (σ₀ : ℂ))
    (heq : ∀ s : ℂ, σ₀ ≤ s.re → muGenLaplace T α μ N s =
      (μ : ℂ) * (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
        (alleeK4 a b c d : ℂ) * (μ : ℂ) / (s * (s - (alleeK1 a b c d : ℂ)))) :
    Set.EqOn N (muGlapN0 T α μ a b c d η) (Ici 0) := by
  have hg_cont : ContinuousOn (alleeN0Var a b c d η) (Ici 0) := by rw [alleeN0Var_def]; fun_prop
  have hg_int_c := (laplaceTransform_alleeN0Var (T := T) (α := α) (η := η) hK hk1
    (by simpa using hσ : max 0 (alleeK1 a b c d) < (σ₀ : ℂ).re)).1
  have hg_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(σ₀ * r)) *
      alleeN0Var a b c d η r) (Ioi 0) :=
    (Complex.reCLM.integrableOn_comp hg_int_c).congr_fun (fun r _ ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [show -(σ₀ : ℂ) * (r : ℂ) = ((-(σ₀ * r) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]) measurableSet_Ioi
  have hinv := hK.eqOn_comp_muTimeScale_of_muGenLaplace_eq_laplaceTransform hμ hN_cont hg_cont
    hN_int hg_int fun σ hσ_le ↦ by
    have h3 : muGenLaplace T α μ N (σ : ℂ) =
        (μ : ℂ) * LaplaceTransform.laplaceTransform (alleeN0Var a b c d η) (σ : ℂ) := by
      rw [heq (σ : ℂ) (by simpa using hσ_le), (laplaceTransform_alleeN0Var (T := T) (α := α)
        (η := η) (s := (σ : ℂ)) hK hk1 (by simpa using hσ.trans_le hσ_le)).2]; ring
    rw [muGenLaplace_ofReal, LaplaceTransform.laplaceTransform_ofReal, ← Complex.ofReal_mul] at h3
    rw [Complex.ofReal_injective h3]; field_simp [hμ.ne']
  intro t ht; rw [muGlapN0_eq_var]; exact hinv ht

end ZerothComponent

/-! ### 2. Adomian Terms `A₀`, `B₀`, Integrals `I₁`, `I₂`, and Components `N₁`, `S₁` -/

section FirstCorrectionDefs

/-- Zeroth-order rational Adomian term `A₀(t, μ) = (N₀(t, μ) + d)⁻¹`. -/
noncomputable def muGlapA0 (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) : ℝ :=
  (muGlapN0 T α μ a b c d η t + d)⁻¹
/-- Definitional unfolding lemma for `muGlapA0`. -/
theorem muGlapA0_def (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapA0 T α μ a b c d η = fun t ↦ (muGlapN0 T α μ a b c d η t + d)⁻¹ := by rfl
/-- Pointwise evaluation formula for `muGlapA0`. -/
@[grind =] theorem muGlapA0_apply (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapA0 T α μ a b c d η t = (muGlapN0 T α μ a b c d η t + d)⁻¹ := by rfl
/-- Initial value `A₀(0, μ) = (η + d)⁻¹`. -/
@[simp] theorem muGlapA0_zero (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapA0 T α μ a b c d η 0 = (η + d)⁻¹ := by rw [muGlapA0_apply, muGlapN0_zero]
/-- Eigenfunction representation `A₀(t, μ) = (h₁ E_α(μ k₁, t/μ) + h₃)⁻¹`. -/
theorem muGlapA0_eq (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) : muGlapA0 T α μ a b c d η t =
    (glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) t + glapH3 a b c d)⁻¹ := by
  rw [muGlapA0_apply, muGlapN0_apply, glapH3_eq_glapH2_add]; ring_nf
/-- Rescaled-kernel equivalence `muGlapA0 T α μ = glapA0 (fun ω r ↦ T (ω / μ) r) α`. -/
theorem muGlapA0_eq_glapA0_comp_div {μ : ℝ} (hμ : μ ≠ 0) (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    muGlapA0 T α μ a b c d η t = glapA0 (fun ω r ↦ T (ω / μ) r) α a b c d η t := by
  rw [muGlapA0_apply, glapA0_apply, muGlapN0_eq_glapN0_comp_div hμ]

/-- Zeroth-order quadratic Adomian term `B₀(t, μ) = N₀(t, μ)^2`. -/
noncomputable def muGlapB0 (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) : ℝ :=
  (muGlapN0 T α μ a b c d η t) ^ 2
/-- Definitional unfolding lemma for `muGlapB0`. -/
theorem muGlapB0_def (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapB0 T α μ a b c d η = fun t ↦ (muGlapN0 T α μ a b c d η t) ^ 2 := by rfl
/-- Pointwise evaluation formula for `muGlapB0`. -/
@[grind =] theorem muGlapB0_apply (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapB0 T α μ a b c d η t = (muGlapN0 T α μ a b c d η t) ^ 2 := by rfl
/-- Initial value `B₀(0, μ) = η ^ 2`. -/
@[simp] theorem muGlapB0_zero (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapB0 T α μ a b c d η 0 = η ^ 2 := by rw [muGlapB0_apply, muGlapN0_zero]
/-- Eigenfunction representation `B₀(t, μ) = (h₁ E_α(μ k₁, t/μ) + h₂)^2`. -/
theorem muGlapB0_eq (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) : muGlapB0 T α μ a b c d η t =
    (glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) t + glapH2 a b c d) ^ 2 := by
  rw [muGlapB0_apply, muGlapN0_apply]; ring_nf
/-- Rescaled-kernel equivalence `muGlapB0 T α μ = glapB0 (fun ω r ↦ T (ω / μ) r) α`. -/
theorem muGlapB0_eq_glapB0_comp_div {μ : ℝ} (hμ : μ ≠ 0) (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    muGlapB0 T α μ a b c d η t = glapB0 (fun ω r ↦ T (ω / μ) r) α a b c d η t := by
  rw [muGlapB0_apply, glapB0_apply, muGlapN0_eq_glapN0_comp_div hμ]

/-- First convolution integral `I₁` as a function of the scaled time variable `y`. -/
noncomputable def muGlapI1 (a b c d η y : ℝ) : ℝ :=
  (1 - Real.exp (-(alleeK1 a b c d) * y)) / (alleeK1 a b c d * glapH3 a b c d) +
    glapH1 a b c d η / (alleeK1 a b c d * glapH3 a b c d ^ 2) *
      Real.log ((glapH1 a b c d η * Real.exp (alleeK1 a b c d * y) + glapH3 a b c d) /
        ((glapH1 a b c d η + glapH3 a b c d) * Real.exp (alleeK1 a b c d * y)))
/-- Definitional unfolding lemma for `muGlapI1`. -/
theorem muGlapI1_def (a b c d η : ℝ) : muGlapI1 a b c d η = fun y ↦
    (1 - Real.exp (-(alleeK1 a b c d) * y)) / (alleeK1 a b c d * glapH3 a b c d) +
      glapH1 a b c d η / (alleeK1 a b c d * glapH3 a b c d ^ 2) *
        Real.log ((glapH1 a b c d η * Real.exp (alleeK1 a b c d * y) + glapH3 a b c d) /
          ((glapH1 a b c d η + glapH3 a b c d) * Real.exp (alleeK1 a b c d * y))) := by rfl
/-- Pointwise evaluation formula for `muGlapI1`. -/
@[grind =] theorem muGlapI1_apply (a b c d η y : ℝ) : muGlapI1 a b c d η y =
    (1 - Real.exp (-(alleeK1 a b c d) * y)) / (alleeK1 a b c d * glapH3 a b c d) +
      glapH1 a b c d η / (alleeK1 a b c d * glapH3 a b c d ^ 2) *
        Real.log ((glapH1 a b c d η * Real.exp (alleeK1 a b c d * y) + glapH3 a b c d) /
          ((glapH1 a b c d η + glapH3 a b c d) * Real.exp (alleeK1 a b c d * y))) := by rfl
/-- Value of `muGlapI1` at `y = 0`. -/
@[simp] theorem muGlapI1_zero (a b c d η : ℝ) : muGlapI1 a b c d η 0 = 0 := by
  rw [muGlapI1_apply]; by_cases h : glapH1 a b c d η + glapH3 a b c d = 0 <;> simp [h]

/-- Second convolution integral `I₂` as a function of the scaled time variable `y`. -/
noncomputable def muGlapI2 (a b c d η y : ℝ) : ℝ :=
  (glapH1 a b c d η ^ 2 / alleeK1 a b c d) * (Real.exp (alleeK1 a b c d * y) - 1) +
    2 * glapH1 a b c d η * glapH2 a b c d * y +
    (glapH2 a b c d ^ 2 / alleeK1 a b c d) * (1 - Real.exp (-(alleeK1 a b c d) * y))
/-- Definitional unfolding lemma for `muGlapI2`. -/
theorem muGlapI2_def (a b c d η : ℝ) : muGlapI2 a b c d η = fun y ↦
    (glapH1 a b c d η ^ 2 / alleeK1 a b c d) * (Real.exp (alleeK1 a b c d * y) - 1) +
      2 * glapH1 a b c d η * glapH2 a b c d * y +
      (glapH2 a b c d ^ 2 / alleeK1 a b c d) * (1 - Real.exp (-(alleeK1 a b c d) * y)) := by rfl
/-- Pointwise evaluation formula for `muGlapI2`. -/
@[grind =] theorem muGlapI2_apply (a b c d η y : ℝ) : muGlapI2 a b c d η y =
    (glapH1 a b c d η ^ 2 / alleeK1 a b c d) * (Real.exp (alleeK1 a b c d * y) - 1) +
      2 * glapH1 a b c d η * glapH2 a b c d * y +
      (glapH2 a b c d ^ 2 / alleeK1 a b c d) * (1 - Real.exp (-(alleeK1 a b c d) * y)) := by rfl
/-- Value of `muGlapI2` at `y = 0`. -/
@[simp] theorem muGlapI2_zero (a b c d η : ℝ) : muGlapI2 a b c d η 0 = 0 := by
  rw [muGlapI2_apply]; simp

private lemma exp_mul_muGlapI1 (a b c d η y : ℝ) :
    Real.exp (alleeK1 a b c d * y) * muGlapI1 a b c d η y =
      (Real.exp (alleeK1 a b c d * y) - 1) / (alleeK1 a b c d * glapH3 a b c d) +
        glapH1 a b c d η * Real.exp (alleeK1 a b c d * y) /
          (alleeK1 a b c d * glapH3 a b c d ^ 2) *
          Real.log ((glapH1 a b c d η + glapH3 a b c d * Real.exp (-(alleeK1 a b c d) * y)) /
            (glapH1 a b c d η + glapH3 a b c d)) := by
  set k1 := alleeK1 a b c d; set h1 := glapH1 a b c d η; set h3 := glapH3 a b c d
  have hE := Real.exp_ne_zero (k1 * y)
  have hlog : (h1 * Real.exp (k1 * y) + h3) / ((h1 + h3) * Real.exp (k1 * y)) =
      (h1 + h3 * Real.exp (-k1 * y)) / (h1 + h3) := by
    rw [neg_mul, Real.exp_neg]
    by_cases h0 : h1 + h3 = 0 <;> first | simp [h0] | field_simp [h0, hE]
  rw [muGlapI1_apply, mul_add, hlog, (show Real.exp (k1 * y) *
    ((1 - Real.exp (-k1 * y)) / (k1 * h3)) = (Real.exp (k1 * y) - 1) / (k1 * h3) from by
      rw [neg_mul, Real.exp_neg, ← mul_div_assoc, mul_sub, mul_one, mul_inv_cancel₀ hE])]; ring

private lemma exp_mul_muGlapI2 (a b c d η y : ℝ) :
    Real.exp (alleeK1 a b c d * y) * muGlapI2 a b c d η y =
      (glapH1 a b c d η ^ 2 / alleeK1 a b c d) *
          (Real.exp (2 * alleeK1 a b c d * y) - Real.exp (alleeK1 a b c d * y)) +
        2 * glapH1 a b c d η * glapH2 a b c d * y * Real.exp (alleeK1 a b c d * y) +
        (glapH2 a b c d ^ 2 / alleeK1 a b c d) * (Real.exp (alleeK1 a b c d * y) - 1) := by
  set k1 := alleeK1 a b c d; set h2 := glapH2 a b c d
  have h2E : Real.exp (2 * k1 * y) = Real.exp (k1 * y) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [muGlapI2_apply, h2E, mul_add, mul_add, (show Real.exp (k1 * y) *
    (h2 ^ 2 / k1 * (1 - Real.exp (-k1 * y))) = h2 ^ 2 / k1 * (Real.exp (k1 * y) - 1) from by
      rw [neg_mul, Real.exp_neg, mul_left_comm, mul_sub, mul_one,
        mul_inv_cancel₀ (Real.exp_ne_zero _)])]; ring

/-- First-order $\mu$-scaled GLAP correction `N₁(t, μ)`. -/
noncomputable def muGlapN1 (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) : ℝ :=
  muEigenfunc T α μ (alleeK1 a b c d) t *
    (alleeK2 a b c d * muGlapI1 a b c d η (muTimeScale T α μ t) -
      alleeK3 a b * muGlapI2 a b c d η (muTimeScale T α μ t))
/-- Definitional unfolding lemma for `muGlapN1`. -/
theorem muGlapN1_def (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapN1 T α μ a b c d η = fun t ↦ muEigenfunc T α μ (alleeK1 a b c d) t *
      (alleeK2 a b c d * muGlapI1 a b c d η (muTimeScale T α μ t) -
        alleeK3 a b * muGlapI2 a b c d η (muTimeScale T α μ t)) := by rfl
/-- Pointwise evaluation formula for `muGlapN1`. -/
@[grind =] theorem muGlapN1_apply (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapN1 T α μ a b c d η t = muEigenfunc T α μ (alleeK1 a b c d) t *
      (alleeK2 a b c d * muGlapI1 a b c d η (muTimeScale T α μ t) -
        alleeK3 a b * muGlapI2 a b c d η (muTimeScale T α μ t)) := by rfl
/-- Expression of `muGlapN1` in terms of `alleeN1Var` and `muTimeScale`. -/
theorem muGlapN1_eq_var (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapN1 T α μ a b c d η t = alleeN1Var a b c d η (muTimeScale T α μ t) := by
  rw [muGlapN1_apply, muEigenfunc_apply, alleeN1Var_apply, mul_sub,
    mul_left_comm _ (alleeK2 a b c d), mul_left_comm _ (alleeK3 a b),
    exp_mul_muGlapI1, exp_mul_muGlapI2]
/-- Initial condition preservation `N₁(0, μ) = 0`. -/
@[simp] theorem muGlapN1_zero (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapN1 T α μ a b c d η 0 = 0 := by
  rw [muGlapN1_eq_var, muTimeScale_zero, alleeN1Var_zero]
/-- Rescaled-kernel equivalence `muGlapN1 T α μ = glapN1 (fun ω r ↦ T (ω / μ) r) α`. -/
theorem muGlapN1_eq_glapN1_comp_div {μ : ℝ} (hμ : μ ≠ 0) (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    muGlapN1 T α μ a b c d η t = glapN1 (fun ω r ↦ T (ω / μ) r) α a b c d η t := by
  rw [muGlapN1_eq_var, glapN1_apply, muTimeScale_eq_genTimeScale_comp_div hμ]

/-- First-order $\mu$-scaled GLAP approximation `S₁(t, μ) = N₀(t, μ) + N₁(t, μ)`. -/
noncomputable def muGlapS1 (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) : ℝ :=
  muGlapN0 T α μ a b c d η t + muGlapN1 T α μ a b c d η t
/-- Definitional unfolding lemma for `muGlapS1`. -/
theorem muGlapS1_def (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) : muGlapS1 T α μ a b c d η =
    fun t ↦ muGlapN0 T α μ a b c d η t + muGlapN1 T α μ a b c d η t := by rfl
/-- Pointwise evaluation formula for `muGlapS1`. -/
@[grind =] theorem muGlapS1_apply (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapS1 T α μ a b c d η t = muGlapN0 T α μ a b c d η t + muGlapN1 T α μ a b c d η t := by rfl
/-- Expression of `muGlapS1` in terms of `alleeS1Var` and `muTimeScale`. -/
theorem muGlapS1_eq_var (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) :
    muGlapS1 T α μ a b c d η t = alleeS1Var a b c d η (muTimeScale T α μ t) := by
  rw [muGlapS1_apply, alleeS1Var_apply, muGlapN0_eq_var, muGlapN1_eq_var]
/-- Initial condition preservation `S₁(0, μ) = η`. -/
@[simp] theorem muGlapS1_zero (T : ℝ → ℝ → ℝ) (α μ a b c d η : ℝ) :
    muGlapS1 T α μ a b c d η 0 = η := by
  rw [muGlapS1_apply, muGlapN0_zero, muGlapN1_zero, add_zero]
/-- Rescaled-kernel equivalence `muGlapS1 T α μ = glapS1 (fun ω r ↦ T (ω / μ) r) α`. -/
theorem muGlapS1_eq_glapS1_comp_div {μ : ℝ} (hμ : μ ≠ 0) (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    muGlapS1 T α μ a b c d η t = glapS1 (fun ω r ↦ T (ω / μ) r) α a b c d η t := by
  rw [muGlapS1_eq_var, glapS1_apply, muTimeScale_eq_genTimeScale_comp_div hμ]

/-- Positivity of the logarithmic denominator `(η + d) E_α(μ k₁, t/μ)` when `η + d > 0`. -/
theorem muGlap_denominator_pos (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) (hηd : 0 < η + d) :
    0 < (η + d) * muEigenfunc T α μ (alleeK1 a b c d) t :=
  mul_pos hηd (muEigenfunc_pos T α μ (alleeK1 a b c d) t)

/-- When `η + d > 0`, positivity of the logarithm argument in `N₁(t, μ)` reduces to positivity
of its numerator `(η - k₄ / k₁) E_α(μ k₁, t/μ) + (k₄ / k₁ + d)`. -/
theorem muGlap_log_arg_pos_iff (T : ℝ → ℝ → ℝ) (α μ a b c d η t : ℝ) (hηd : 0 < η + d) :
    0 < (glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) t + glapH3 a b c d) /
        ((η + d) * muEigenfunc T α μ (alleeK1 a b c d) t) ↔
      0 < glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) t + glapH3 a b c d :=
  div_pos_iff_of_pos_right (muGlap_denominator_pos T α μ a b c d η t hηd)

/-- Endpoint positivity `η + d > 0`, `h₁ E_α(μ k₁, t/μ) + h₃ > 0` extends to `[0, t]`. -/
theorem IsGenLaplaceKernel.muGlap_admissible_Icc_of_endpoints
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hηd : 0 < η + d)
    (hpos : 0 < glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) t + glapH3 a b c d) :
    ∀ ω ∈ Icc (0 : ℝ) t,
      0 < glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) ω + glapH3 a b c d := by
  have h0 : 0 < glapH1 a b c d η + glapH3 a b c d := by rwa [glapH1_add_glapH3]
  have hxpos : 0 < glapH1 a b c d η +
      glapH3 a b c d * Real.exp (-(alleeK1 a b c d) * muTimeScale T α μ t) := by
    have hE := muEigenfunc_pos T α μ (alleeK1 a b c d) t; rw [muEigenfunc_apply] at hpos hE
    convert div_pos hpos hE using 1; rw [neg_mul, Real.exp_neg]; field_simp [hE.ne']
  intro ω hω; simpa only [muEigenfunc_apply] using pos_exp_Icc_of_endpoints h0 hxpos _
    ⟨hK.muTimeScale_nonneg hμ hω.1, (hK.strictMonoOn_muTimeScale hμ).monotoneOn
      (mem_Ici.mpr hω.1) (mem_Ici.mpr ht) hω.2⟩

end FirstCorrectionDefs

/-! ### 3. Appendix Convolution Derivations for `I₁`, `I₂`, and `N₁` -/

section ConvolutionDerivations

/-- Partial-fraction decomposition for `1 / (E^2 (h₁ E + h₃))`. -/
theorem inv_sq_mul_linear_eq {E h₁ h₃ : ℝ} (hE : E ≠ 0) (hh3 : h₃ ≠ 0) (hlin : h₁ * E + h₃ ≠ 0) :
    (E ^ 2 * (h₁ * E + h₃))⁻¹ =
      -(h₁ / h₃ ^ 2) * E⁻¹ + (1 / h₃) * (E ^ 2)⁻¹ + (h₁ ^ 2 / h₃ ^ 2) * (h₁ * E + h₃)⁻¹ := by
  have hlin' : h₃ + E * h₁ ≠ 0 := fun hz ↦ hlin (by linear_combination hz)
  rw [show h₁ * E + h₃ = h₃ + E * h₁ by ring]; field_simp [hE, hh3, hlin']; ring

/-- Algebraic expansion of `(h₁ E + h₂)^2 / E^2`. -/
theorem sq_linear_div_sq {E h₁ h₂ : ℝ} (hE : E ≠ 0) :
    (h₁ * E + h₂) ^ 2 / E ^ 2 = h₁ ^ 2 + 2 * h₁ * h₂ / E + h₂ ^ 2 / E ^ 2 := by
  field_simp [hE]; ring

/-- Factoring out `E_α(μ k₁, t/μ)` from the $\mu$-convolution with any function `g` on `t ≥ 0`. -/
theorem IsGenLaplaceKernel.muConv_eigenfunc_mul_eq
    {T : ℝ → ℝ → ℝ} {α μ : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (k₁ : ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    muConv T α μ (muEigenfunc T α μ k₁) g t = muEigenfunc T α μ k₁ t *
      ∫ ω in (0 : ℝ)..t, muEigenfunc T α μ (-k₁) ω * g ω * (T (ω / μ) α)⁻¹ := by
  rw [muConv_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ω hω ↦ ?_; rw [uIcc_of_le ht] at hω
  rw [muEigenfunc_apply, hK.muTimeScale_muTimeScaleInv hμ (sub_nonneg.mpr
      ((hK.strictMonoOn_muTimeScale hμ).monotoneOn (mem_Ici.mpr hω.1) (mem_Ici.mpr ht) hω.2)),
    show k₁ * (muTimeScale T α μ t - muTimeScale T α μ ω) =
      k₁ * muTimeScale T α μ t + (-k₁) * muTimeScale T α μ ω by ring,
    Real.exp_add, ← muEigenfunc_apply, ← muEigenfunc_apply]; ring

/-- Closed-form $\mu$-convolution `E_α(μ k₁, ·/μ) *_μ B₀ = E_α(μ k₁, t/μ) * I₂(t, μ)`. -/
theorem IsGenLaplaceKernel.muConv_eigenfunc_muGlapB0
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hk1 : alleeK1 a b c d ≠ 0) :
    muConv T α μ (muEigenfunc T α μ (alleeK1 a b c d)) (muGlapB0 T α μ a b c d η) t =
      muEigenfunc T α μ (alleeK1 a b c d) t * muGlapI2 a b c d η (muTimeScale T α μ t) := by
  set y := muTimeScale T α μ t; set k1 := alleeK1 a b c d
  rw [hK.muConv_eq_classical_conv hμ _ _ ht, show (∫ ξ in (0 : ℝ)..y,
      muEigenfunc T α μ k1 (muTimeScaleInv T α μ (y - ξ)) *
        muGlapB0 T α μ a b c d η (muTimeScaleInv T α μ ξ)) = ∫ ξ in (0 : ℝ)..y,
      Real.exp (k1 * (y - ξ)) * (glapH1 a b c d η * Real.exp (k1 * ξ) + glapH2 a b c d) ^ 2 from
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le (hK.muTimeScale_nonneg hμ ht)] at hξ
      rw [muGlapB0_eq, muEigenfunc_apply, muEigenfunc_apply,
        hK.muTimeScale_muTimeScaleInv hμ (sub_nonneg.mpr hξ.2),
        hK.muTimeScale_muTimeScaleInv hμ hξ.1],
    integral_conv_glapB0 hk1, muEigenfunc_apply, exp_mul_muGlapI2]

/-- Closed-form $\mu$-convolution `E_α(μ k₁, ·/μ) *_μ A₀ = E_α(μ k₁, t/μ) * I₁(t, μ)`
when `h₁ E_α(μ k₁, ω/μ) + h₃ ≠ 0` on `[0, t]`. -/
theorem IsGenLaplaceKernel.muConv_eigenfunc_muGlapA0
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (hdenom : ∀ ω ∈ Icc (0 : ℝ) t,
      glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) ω + glapH3 a b c d ≠ 0) :
    muConv T α μ (muEigenfunc T α μ (alleeK1 a b c d)) (muGlapA0 T α μ a b c d η) t =
      muEigenfunc T α μ (alleeK1 a b c d) t * muGlapI1 a b c d η (muTimeScale T α μ t) := by
  set y := muTimeScale T α μ t; set k1 := alleeK1 a b c d
  have hy := hK.muTimeScale_nonneg hμ ht
  have hdenom_ξ : ∀ ξ ∈ Icc (0 : ℝ) y,
      glapH1 a b c d η * Real.exp (k1 * ξ) + glapH3 a b c d ≠ 0 := fun ξ hξ ↦ by
    have hω : muTimeScaleInv T α μ ξ ∈ Icc (0 : ℝ) t := ⟨hK.muTimeScaleInv_mem_Ici hμ hξ.1, by
      simpa only [y, hK.muTimeScaleInv_muTimeScale hμ ht] using
        (hK.strictMonoOn_muTimeScaleInv hμ).monotoneOn (mem_Ici.mpr hξ.1) (mem_Ici.mpr hy) hξ.2⟩
    simpa only [muEigenfunc_apply, hK.muTimeScale_muTimeScaleInv hμ hξ.1] using hdenom _ hω
  rw [hK.muConv_eq_classical_conv hμ _ _ ht, show (∫ ξ in (0 : ℝ)..y,
      muEigenfunc T α μ k1 (muTimeScaleInv T α μ (y - ξ)) *
        muGlapA0 T α μ a b c d η (muTimeScaleInv T α μ ξ)) = ∫ ξ in (0 : ℝ)..y,
      Real.exp (k1 * (y - ξ)) * (glapH1 a b c d η * Real.exp (k1 * ξ) + glapH3 a b c d)⁻¹ from
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hy] at hξ
      rw [muGlapA0_eq, muEigenfunc_apply, muEigenfunc_apply,
        hK.muTimeScale_muTimeScaleInv hμ (sub_nonneg.mpr hξ.2),
        hK.muTimeScale_muTimeScaleInv hμ hξ.1],
    integral_conv_glapA0 hy hk1 hh3 hdenom_ξ, muEigenfunc_apply, exp_mul_muGlapI1]

/-- Endpoint-admissibility corollary for `muConv_eigenfunc_muGlapA0`. -/
theorem IsGenLaplaceKernel.muConv_eigenfunc_muGlapA0_of_endpoints
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0) (hηd : 0 < η + d)
    (hpos : 0 < glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) t + glapH3 a b c d) :
    muConv T α μ (muEigenfunc T α μ (alleeK1 a b c d)) (muGlapA0 T α μ a b c d η) t =
      muEigenfunc T α μ (alleeK1 a b c d) t * muGlapI1 a b c d η (muTimeScale T α μ t) :=
  hK.muConv_eigenfunc_muGlapA0 hμ ht hk1 hh3 fun ω hω ↦
    (hK.muGlap_admissible_Icc_of_endpoints hμ ht hηd hpos ω hω).ne'

/-- Direct integral representation of `I₁(t, μ)` in the time variable `ω`. -/
theorem IsGenLaplaceKernel.muGlapI1_eq_integral
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (hdenom : ∀ ω ∈ Icc (0 : ℝ) t,
      glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) ω + glapH3 a b c d ≠ 0) :
    muGlapI1 a b c d η (muTimeScale T α μ t) =
      ∫ ω in (0 : ℝ)..t, muEigenfunc T α μ (-(alleeK1 a b c d)) ω *
        (glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) ω + glapH3 a b c d)⁻¹ *
          (T (ω / μ) α)⁻¹ := by
  have hc := hK.muConv_eigenfunc_muGlapA0 hμ ht hk1 hh3 hdenom
  rw [hK.muConv_eigenfunc_mul_eq hμ (alleeK1 a b c d) _ ht] at hc
  exact (mul_left_cancel₀ (muEigenfunc_pos T α μ (alleeK1 a b c d) t).ne' hc).symm.trans
    (intervalIntegral.integral_congr fun ω _ ↦ by rw [muGlapA0_eq])

/-- Direct integral representation of `I₂(t, μ)` in the time variable `ω`. -/
theorem IsGenLaplaceKernel.muGlapI2_eq_integral
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hk1 : alleeK1 a b c d ≠ 0) :
    muGlapI2 a b c d η (muTimeScale T α μ t) =
      ∫ ω in (0 : ℝ)..t, muEigenfunc T α μ (-(alleeK1 a b c d)) ω *
        (glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) ω + glapH2 a b c d) ^ 2 *
          (T (ω / μ) α)⁻¹ := by
  have hc := hK.muConv_eigenfunc_muGlapB0 (η := η) hμ ht hk1
  rw [hK.muConv_eigenfunc_mul_eq hμ (alleeK1 a b c d) _ ht] at hc
  exact (mul_left_cancel₀ (muEigenfunc_pos T α μ (alleeK1 a b c d) t).ne' hc).symm.trans
    (intervalIntegral.integral_congr fun ω _ ↦ by rw [muGlapB0_eq])

/-- Substitution integral formula `I₁ = k₁⁻¹ * ∫_1^{E(t)} (E^2 (h₁ E + h₃))⁻¹ dE`. -/
theorem muGlapI1_eq_integral_E {a b c d η y : ℝ} (hk1 : alleeK1 a b c d ≠ 0)
    (hh3 : glapH3 a b c d ≠ 0) (hdenom : ∀ E ∈ uIcc (1 : ℝ) (Real.exp (alleeK1 a b c d * y)),
      glapH1 a b c d η * E + glapH3 a b c d ≠ 0) :
    (alleeK1 a b c d)⁻¹ * ∫ E in (1 : ℝ)..(Real.exp (alleeK1 a b c d * y)),
        (E ^ 2 * (glapH1 a b c d η * E + glapH3 a b c d))⁻¹ = muGlapI1 a b c d η y := by
  set k1 := alleeK1 a b c d; set h1 := glapH1 a b c d η; set h3 := glapH3 a b c d
  have hE_pos : ∀ E ∈ uIcc (1 : ℝ) (Real.exp (k1 * y)), 0 < E := fun _ hE ↦
    (lt_min one_pos (Real.exp_pos _)).trans_le hE.1
  have hF : ∀ E ∈ uIcc (1 : ℝ) (Real.exp (k1 * y)), HasDerivAt (fun E ↦ -(h1 / h3 ^ 2) *
      Real.log E - (1 / h3) * E⁻¹ + (h1 / h3 ^ 2) * Real.log (h1 * E + h3))
      ((E ^ 2 * (h1 * E + h3))⁻¹) E := fun E hE ↦ by
    have hEp := (hE_pos E hE).ne'; have hlin := hdenom E hE
    refine ((((hasDerivAt_id E).log hEp).const_mul (-(h1 / h3 ^ 2))).fun_sub
      ((hasDerivAt_inv hEp).const_mul (1 / h3))).fun_add (((((hasDerivAt_id E).const_mul
        h1).add_const h3).log hlin).const_mul (h1 / h3 ^ 2)) |>.congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [hEp, hh3, hlin]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (ContinuousOn.inv₀ (by fun_prop)
    fun E hE ↦ mul_ne_zero (pow_ne_zero 2 (hE_pos E hE).ne') (hdenom E hE)).intervalIntegrable,
    muGlapI1_apply]
  have h0 : h1 + h3 ≠ 0 := by simpa only [mul_one] using hdenom 1 left_mem_uIcc
  have h1E := hdenom _ right_mem_uIcc; have hEne := Real.exp_ne_zero (k1 * y)
  rw [Real.log_one, mul_zero, inv_one, mul_one, zero_sub, Real.log_exp,
    Real.log_div h1E (mul_ne_zero h0 hEne), Real.log_mul h0 hEne, Real.log_exp]
  dsimp only [k1, h1, h3] at hk1 hh3 ⊢
  simp only [mul_one, neg_mul, Real.exp_neg]; field_simp [hk1, hh3]; ring

/-- Substitution integral formula `I₂ = k₁⁻¹ * ∫_1^{E(t)} (h₁ E + h₂)^2 / E^2 dE`. -/
theorem muGlapI2_eq_integral_E {a b c d η y : ℝ} (hk1 : alleeK1 a b c d ≠ 0) :
    (alleeK1 a b c d)⁻¹ * ∫ E in (1 : ℝ)..(Real.exp (alleeK1 a b c d * y)),
        (glapH1 a b c d η * E + glapH2 a b c d) ^ 2 / E ^ 2 = muGlapI2 a b c d η y := by
  set k1 := alleeK1 a b c d; set h1 := glapH1 a b c d η; set h2 := glapH2 a b c d
  have hE_pos : ∀ E ∈ uIcc (1 : ℝ) (Real.exp (k1 * y)), 0 < E := fun _ hE ↦
    (lt_min one_pos (Real.exp_pos _)).trans_le hE.1
  have hF : ∀ E ∈ uIcc (1 : ℝ) (Real.exp (k1 * y)),
      HasDerivAt (fun E ↦ h1 ^ 2 * E + 2 * h1 * h2 * Real.log E - h2 ^ 2 * E⁻¹)
        ((h1 * E + h2) ^ 2 / E ^ 2) E := fun E hE ↦ by
    have hEp := (hE_pos E hE).ne'
    refine ((((hasDerivAt_id E).const_mul (h1 ^ 2)).fun_add
      (((hasDerivAt_id E).log hEp).const_mul (2 * h1 * h2))).fun_sub
      ((hasDerivAt_inv hEp).const_mul (h2 ^ 2))).congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [hEp]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (ContinuousOn.div (by fun_prop)
    (by fun_prop) fun E hE ↦ pow_ne_zero 2 (hE_pos E hE).ne').intervalIntegrable,
    muGlapI2_apply]
  dsimp only [k1, h1, h2] at hk1 ⊢
  rw [Real.log_one, mul_zero, add_zero, inv_one, mul_one, Real.log_exp, neg_mul, Real.exp_neg]
  field_simp [hk1]; ring

/-- Exact $\mu$-convolution representation of `N₁(t, μ)` for `t ≥ 0`. -/
theorem IsGenLaplaceKernel.muGlapN1_eq_muConv
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (hdenom : ∀ ω ∈ Icc (0 : ℝ) t,
      glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) ω + glapH3 a b c d ≠ 0) :
    muGlapN1 T α μ a b c d η t = alleeK2 a b c d *
        muConv T α μ (muEigenfunc T α μ (alleeK1 a b c d)) (muGlapA0 T α μ a b c d η) t -
      alleeK3 a b *
        muConv T α μ (muEigenfunc T α μ (alleeK1 a b c d)) (muGlapB0 T α μ a b c d η) t := by
  rw [hK.muConv_eigenfunc_muGlapA0 hμ ht hk1 hh3 hdenom,
    hK.muConv_eigenfunc_muGlapB0 hμ ht hk1, muGlapN1_apply]; ring

end ConvolutionDerivations

/-! ### 4. Differential Equation and $\mu$-Transform Identities for `N₁` and `S₁` -/

section FirstCorrectionTransform

/-- Linear correction ODE satisfied by `N₁(t, μ)` on `(0, ∞)`. -/
theorem IsGenLaplaceKernel.hasMuGenDerivWithinAt_muGlapN1
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) (ht : 0 < t) (hk1 : alleeK1 a b c d ≠ 0)
    (hh3 : glapH3 a b c d ≠ 0) (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : glapH1 a b c d η +
      glapH3 a b c d * muEigenfunc T α μ (-alleeK1 a b c d) t ≠ 0) :
    HasMuGenDerivWithinAt T α μ (muGlapN1 T α μ a b c d η)
      (alleeK1 a b c d * muGlapN1 T α μ a b c d η t +
        alleeK2 a b c d * muGlapA0 T α μ a b c d η t -
        alleeK3 a b * muGlapB0 T α μ a b c d η t) (Ioi 0) t := by
  rw [hasMuGenDerivWithinAt_def, funext (muGlapN1_eq_glapN1_comp_div hμ.ne' T α a b c d η),
    muGlapA0_eq_glapA0_comp_div hμ.ne', muGlapB0_eq_glapB0_comp_div hμ.ne']
  exact (hK.comp_div hμ).hasGenDerivWithinAt_glapN1 hα0 hα1 ht hk1 hh3 h0
    (by simpa only [← muEigenfunc_eq_genEigenfunc_comp_div hμ.ne'] using hdenom)

/-- Linearized residual ODE satisfied by `S₁(t, μ) = N₀(t, μ) + N₁(t, μ)` on `(0, ∞)`. -/
theorem IsGenLaplaceKernel.hasMuGenDerivWithinAt_muGlapS1
    {T : ℝ → ℝ → ℝ} {α μ a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) (ht : 0 < t) (hk1 : alleeK1 a b c d ≠ 0)
    (hh3 : glapH3 a b c d ≠ 0) (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : glapH1 a b c d η +
      glapH3 a b c d * muEigenfunc T α μ (-alleeK1 a b c d) t ≠ 0) :
    HasMuGenDerivWithinAt T α μ (muGlapS1 T α μ a b c d η)
      (alleeK1 a b c d * muGlapS1 T α μ a b c d η t +
        alleeK2 a b c d * muGlapA0 T α μ a b c d η t -
        alleeK3 a b * muGlapB0 T α μ a b c d η t - alleeK4 a b c d) (Ioi 0) t := by
  rw [hasMuGenDerivWithinAt_def, funext (muGlapS1_eq_glapS1_comp_div hμ.ne' T α a b c d η),
    muGlapA0_eq_glapA0_comp_div hμ.ne', muGlapB0_eq_glapB0_comp_div hμ.ne']
  exact (hK.comp_div hμ).hasGenDerivWithinAt_glapS1 hα0 hα1 ht hk1 hh3 h0
    (by simpa only [← muEigenfunc_eq_genEigenfunc_comp_div hμ.ne'] using hdenom)

/-- Local absolute continuity of `muGlapN1` on `[0, ∞)` when `h₁ + h₃ E_α(-μ k₁, t/μ) ≠ 0`. -/
theorem IsGenLaplaceKernel.locallyAbsolutelyContinuousOn_muGlapN1
    {T : ℝ → ℝ → ℝ} {α μ a b c d η : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : ∀ t ∈ Ici (0 : ℝ),
      glapH1 a b c d η + glapH3 a b c d * muEigenfunc T α μ (-alleeK1 a b c d) t ≠ 0) :
    LocallyAbsolutelyContinuousOn (muGlapN1 T α μ a b c d η) (Ici 0) := by
  rw [funext (muGlapN1_eq_glapN1_comp_div hμ.ne' T α a b c d η)]
  exact (hK.comp_div hμ).locallyAbsolutelyContinuousOn_glapN1 h0 fun t ht ↦ by
    simpa only [← muEigenfunc_eq_genEigenfunc_comp_div hμ.ne'] using hdenom t ht

/-- Transform identity for `N₁(t, μ)` via the $\mu$-convolution theorem and `muEigenfunc`
evaluation whenever `A₀` and `B₀` admit $\mu$-scaled transforms and `k₁ < Re(s)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_muGlapN1_of_hasMuGenLaplace
    {T : ℝ → ℝ → ℝ} {α μ a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (hdenom : ∀ ω ∈ Ici (0 : ℝ),
      glapH1 a b c d η * muEigenfunc T α μ (alleeK1 a b c d) ω + glapH3 a b c d ≠ 0)
    (hA0 : HasMuGenLaplace T α μ (muGlapA0 T α μ a b c d η) s)
    (hB0 : HasMuGenLaplace T α μ (muGlapB0 T α μ a b c d η) s) (hs : alleeK1 a b c d < s.re) :
    HasMuGenLaplace T α μ (muGlapN1 T α μ a b c d η) s ∧
      muGenLaplace T α μ (muGlapN1 T α μ a b c d η) s =
        ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
            muGenLaplace T α μ (muGlapA0 T α μ a b c d η) s -
          ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
            muGenLaplace T α μ (muGlapB0 T α μ a b c d η) s := by
  have hE := hK.hasMuGenLaplace_muEigenfunc (c := alleeK1 a b c d) hμ hs
  have hcA := hK.hasMuGenLaplace_muConv hμ hE hA0
  have hcB := hK.hasMuGenLaplace_muConv hμ hE hB0
  have hcomb := hasMuGenLaplace_linear_comb (c := alleeK2 a b c d) (k := -alleeK3 a b)
    hμ.ne' hcA hcB
  let rhs : ℝ → ℝ := fun t ↦ alleeK2 a b c d *
      muConv T α μ (muEigenfunc T α μ (alleeK1 a b c d)) (muGlapA0 T α μ a b c d η) t +
    (-alleeK3 a b) *
      muConv T α μ (muEigenfunc T α μ (alleeK1 a b c d)) (muGlapB0 T α μ a b c d η) t
  have heqOn : EqOn (muGlapN1 T α μ a b c d η) rhs (Ioi 0) := fun t ht ↦ by
    rw [hK.muGlapN1_eq_muConv hμ (mem_Ioi.mp ht).le hk1 hh3 fun ω hω ↦ hdenom ω hω.1]
    dsimp only [rhs]; ring
  refine ⟨hasMuGenLaplace_iff.mpr ((hasMuGenLaplace_iff.mp hcomb).congr_fun
    (fun t ht ↦ by rw [heqOn ht]) measurableSet_Ioi), ?_⟩
  rw [show muGenLaplace T α μ (muGlapN1 T α μ a b c d η) s = muGenLaplace T α μ rhs s from by
      simp only [muGenLaplace_apply]
      exact congrArg ((μ : ℂ) * ·)
        (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heqOn ht]),
    muGenLaplace_linear_comb hμ.ne' hcA hcB, hK.muGenLaplace_muConv hμ hE hA0,
    hK.muGenLaplace_muConv hμ hE hB0, hK.muGenLaplace_muEigenfunc hμ hs]
  have hsk1 : s - (alleeK1 a b c d : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by rw [h, Complex.ofReal_re] at hs; exact lt_irrefl _ hs
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hμ.ne', hsk1]; ring

/-- Global $\mu$-scaled transform existence for `muGlapA0` (`0 ≤ h₁`, `0 < h₃`, `0 < Re(s)`). -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_muGlapA0_of_nonneg
    {T : ℝ → ℝ → ℝ} {α μ a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hh1 : 0 ≤ glapH1 a b c d η) (hh3 : 0 < glapH3 a b c d) (hs : 0 < s.re) :
    HasMuGenLaplace T α μ (muGlapA0 T α μ a b c d η) s := by
  rw [funext (muGlapA0_eq_glapA0_comp_div hμ.ne' T α a b c d η),
    hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne']
  exact (hK.comp_div hμ).hasGenLaplace_glapA0_of_nonneg hh1 hh3 hs

/-- Global $\mu$-scaled transform existence for `muGlapB0` when `max 0 (max k₁ (2k₁)) < Re(s)`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_muGlapB0
    {T : ℝ → ℝ → ℝ} {α μ a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hs : max 0 (max (alleeK1 a b c d) (2 * alleeK1 a b c d)) < s.re) :
    HasMuGenLaplace T α μ (muGlapB0 T α μ a b c d η) s := by
  rw [funext (muGlapB0_eq_glapB0_comp_div hμ.ne' T α a b c d η),
    hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne']
  exact (hK.comp_div hμ).hasGenLaplace_glapB0 hs

/-- Global existence and $\mu$-scaled transform identity for `N₁`, `A₀`, and `B₀` under
positive model parameters, `0 ≤ h₁`, and `2 * k₁ < Re(s)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_muGlapN1
    {T : ℝ → ℝ → ℝ} {α μ a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hh1 : 0 ≤ glapH1 a b c d η) (hs : 2 * alleeK1 a b c d < s.re) :
    HasMuGenLaplace T α μ (muGlapN1 T α μ a b c d η) s ∧
      HasMuGenLaplace T α μ (muGlapA0 T α μ a b c d η) s ∧
      HasMuGenLaplace T α μ (muGlapB0 T α μ a b c d η) s ∧
      muGenLaplace T α μ (muGlapN1 T α μ a b c d η) s =
        ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
            muGenLaplace T α μ (muGlapA0 T α μ a b c d η) s -
          ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
            muGenLaplace T α μ (muGlapB0 T α μ a b c d η) s := by
  have hk1 := alleeK1_pos ha hb hc hd; have hh3 := glapH3_pos ha hb hc hd
  have hA0 := hK.hasMuGenLaplace_muGlapA0_of_nonneg hμ hh1 hh3 (by linarith)
  have hB0 := hK.hasMuGenLaplace_muGlapB0 hμ (η := η)
    (max_lt (by linarith) (max_lt (by linarith) hs))
  obtain ⟨hN1, heq⟩ := hK.muGenLaplace_muGlapN1_of_hasMuGenLaplace hμ hk1.ne' hh3.ne'
    (fun ω _ ↦ (add_pos_of_nonneg_of_pos (mul_nonneg hh1 (muEigenfunc_pos _ _ _ _ _).le) hh3).ne')
    hA0 hB0 (by linarith)
  exact ⟨hN1, hA0, hB0, heq⟩

end FirstCorrectionTransform

end Papers.arxiv_2606_18291

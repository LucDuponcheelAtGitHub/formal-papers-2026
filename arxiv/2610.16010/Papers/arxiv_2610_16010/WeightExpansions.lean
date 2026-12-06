module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Comparison and Symmetrised Weights and Asymptotic Expansions

This module formalizes the explicit comparison weight $\Phi_{\boldsymbol{\sigma}}$ and symmetrised
weight $\Omega_{\boldsymbol{\sigma}}$ for low-lying zeros of Dedekind zeta functions, together with
their explicit Taylor remainder bounds, inverse-power expansions in $\gamma^{-2}$, and high-zero
tail negativity criteria in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2610.16010».IsOStar`, `Papers.«arxiv-2610.16010».IsOStarOn`: explicit $O^*$-bounds
  $|f(x)| \le g(x)$ globally and on a subset.
* `Papers.«arxiv-2610.16010».phiWeight`, `Papers.«arxiv-2610.16010».omegaWeight`: the comparison
  weight $\Phi_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta)$ and symmetrised weight
  $\Omega_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta)$.
* `Papers.«arxiv-2610.16010».abs_log_one_add_sub_cubic_le`, `taylor_log_one_add`,
  `taylor_inv_one_add`, `taylor_inv_sq_one_add`, `taylor_inv_cube_one_add`,
  `taylor_one_sub_div_sq_one_add`: explicit Taylor remainder bounds.
* `Papers.«arxiv-2610.16010».expand_log_sub_linear`, `expand_deriv_term`, `phiWeight_expansion`:
  asymptotic expansions with explicit $O^*$-remainders in $\gamma^{-8}$.
* `Papers.«arxiv-2610.16010».coeffJ4_eq_closedForm`, `coeffJ6_le_coeffJ6Star`,
  `coeffJ8_le_coeffJ8Star`, `convex_quad_le_max`, `omegaWeight_nonpos_of_tail`,
  `omegaWeight_nonpos_of_J6_nonpos`: symmetrised coefficients $J_4, J_6, J_8$, uniform bounds
  $J_6^*, J_8^*$, quadratic convexity bound, and pointwise tail negativity
  $\Omega_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta) \le 0$ for $\gamma \ge T_0$.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`).

* §1.1 ($O^*$-notation): `IsOStar`, `IsOStarOn`.
* §3.4 `\label{Phi}`: `phiWeight`, `half_mul_phiWeight_zero`, `phiWeight_eq_grouped_terms`.
* §3.4 `\label{Taylor}`: `abs_log_one_add_sub_cubic_le`, `taylor_log_one_add`,
  `taylor_inv_one_add`, `taylor_inv_sq_one_add`, `taylor_inv_cube_one_add`,
  `taylor_one_sub_div_sq_one_add`, and their `IsOStarOn` counterparts.
* §3.4 `\label{expand:1}`: `tildeC4`, `tildeC6`, `tildeC8`, `coeffC4`, `coeffC6`, `coeffC8`,
  `expand_log_sub_linear_of_pos`, `expand_log_sub_linear`.
* §3.4 `\label{expand:2}`: `coeffD4`, `coeffD6`, `coeffD8`, `expand_deriv_term`.
* §4 `\label{Omega}`, `\label{E_i:def}`: `omegaWeight`, `coeffE4`, `coeffE6`, `coeffE8`,
  `phiWeight_expansion`, `phiWeight_O_inv_gamma_pow_four`, `omegaWeight_O_inv_gamma_pow_four`.
* §5.1 `\label{condition1}`, `\label{convex}`: `coeffJ4`, `coeffJ6`, `coeffJ8`, `coeffJ4Closed`,
  `coeffJ6Star`, `coeffJ8Star`, `coeffJ4_eq_closedForm`, `omegaWeight_expansion`, `coeffJ8_nonneg`,
  `coeffJ8Star_nonneg`, `coeffJ6_le_coeffJ6Star`, `coeffJ8_le_coeffJ8Star`, `convex_quad_le_max`,
  `omegaWeight_nonpos_of_tail`, `omegaWeight_nonpos_of_J6_nonpos`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_16010

/-! ### Explicit $O^*$-notation -/

/-- Explicit $O^*$-bound $f(x) = O^*(g(x))$, meaning $\|f(x)\| \le g(x)$ for all $x$. -/
def IsOStar {α : Type*} (f : α → ℂ) (g : α → ℝ) : Prop :=
  ∀ x, ‖f x‖ ≤ g x

/-- Explicit $O^*$-bound $f(x) = O^*(g(x))$ restricted to a domain $s$, meaning $\|f(x)\| \le g(x)$
for all $x \in s$. -/
def IsOStarOn {α : Type*} (s : Set α) (f : α → ℂ) (g : α → ℝ) : Prop :=
  ∀ x ∈ s, ‖f x‖ ≤ g x

/-- Unfolding equation for `IsOStar`. -/
theorem isOStar_def {α : Type*} (f : α → ℂ) (g : α → ℝ) :
    IsOStar f g = ∀ x, ‖f x‖ ≤ g x := by rfl

/-- Unfolding equation for `IsOStarOn`. -/
theorem isOStarOn_def {α : Type*} (s : Set α) (f : α → ℂ) (g : α → ℝ) :
    IsOStarOn s f g = ∀ x ∈ s, ‖f x‖ ≤ g x := by rfl

/-- Characterization of `IsOStar` via pointwise norm inequalities. -/
@[simp, grind =]
theorem isOStar_iff {α : Type*} {f : α → ℂ} {g : α → ℝ} :
    IsOStar f g ↔ ∀ x, ‖f x‖ ≤ g x := Iff.rfl

/-- Characterization of `IsOStarOn` via pointwise norm inequalities on `s`. -/
@[simp, grind =]
theorem isOStarOn_iff {α : Type*} {s : Set α} {f : α → ℂ} {g : α → ℝ} :
    IsOStarOn s f g ↔ ∀ x ∈ s, ‖f x‖ ≤ g x := Iff.rfl

/-- Specialization of `IsOStar` to real-valued functions coerced to `ℂ`. -/
theorem isOStar_ofReal_iff {α : Type*} {f g : α → ℝ} :
    IsOStar (fun x ↦ ((f x : ℝ) : ℂ)) g ↔ ∀ x, |f x| ≤ g x := by
  simp [IsOStar]

/-- Specialization of `IsOStarOn` to real-valued functions coerced to `ℂ`. -/
theorem isOStarOn_ofReal_iff {α : Type*} {s : Set α} {f g : α → ℝ} :
    IsOStarOn s (fun x ↦ ((f x : ℝ) : ℂ)) g ↔ ∀ x ∈ s, |f x| ≤ g x := by
  simp [IsOStarOn]

/-! ### Comparison weight $\Phi_{\boldsymbol{\sigma}}$ and symmetrised weight
$\Omega_{\boldsymbol{\sigma}}$ -/

/-- The comparison weight $\Phi_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta)$ associated with a
triple $\boldsymbol{\sigma} = (\sigma_0, \sigma_1, \sigma_2)$ and shift parameters $(h, \eta)$. -/
def phiWeight (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) : ℝ :=
  Real.log (((σ.2.1 - β) ^ 2 + γ ^ 2) / ((σ.1 - β) ^ 2 + γ ^ 2)) -
    2 * (σ.2.1 - σ.1) * (σ.1 - β) / ((σ.1 - β) ^ 2 + γ ^ 2) +
    (σ.2.1 - σ.1) ^ 2 * ((σ.2.2 - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 - β) ^ 2) ^ 2 -
    η * Real.log (((σ.2.1 + h - β) ^ 2 + γ ^ 2) / ((σ.1 + h - β) ^ 2 + γ ^ 2)) +
    2 * η * (σ.2.1 - σ.1) * (σ.1 + h - β) / ((σ.1 + h - β) ^ 2 + γ ^ 2) -
    η * (σ.2.1 - σ.1) ^ 2 * ((σ.2.2 + h - β) ^ 2 - γ ^ 2) /
      (γ ^ 2 + (σ.2.2 + h - β) ^ 2) ^ 2

/-- Unfolding equation for `phiWeight`. -/
theorem phiWeight_def (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    phiWeight σ β γ h η =
      Real.log (((σ.2.1 - β) ^ 2 + γ ^ 2) / ((σ.1 - β) ^ 2 + γ ^ 2)) -
        2 * (σ.2.1 - σ.1) * (σ.1 - β) / ((σ.1 - β) ^ 2 + γ ^ 2) +
        (σ.2.1 - σ.1) ^ 2 * ((σ.2.2 - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 - β) ^ 2) ^ 2 -
        η * Real.log (((σ.2.1 + h - β) ^ 2 + γ ^ 2) / ((σ.1 + h - β) ^ 2 + γ ^ 2)) +
        2 * η * (σ.2.1 - σ.1) * (σ.1 + h - β) / ((σ.1 + h - β) ^ 2 + γ ^ 2) -
        η * (σ.2.1 - σ.1) ^ 2 * ((σ.2.2 + h - β) ^ 2 - γ ^ 2) /
          (γ ^ 2 + (σ.2.2 + h - β) ^ 2) ^ 2 := by rfl

private lemma half_log_sq_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * Real.log (a ^ 2 / b ^ 2) = Real.log (a / b) := by
  have hdiv : 0 < a / b := div_pos ha hb
  have hsq : a ^ 2 / b ^ 2 = (a / b) ^ 2 := by ring
  rw [hsq, Real.log_pow]
  ring

/-- Evaluation of $\frac{1}{2}\Phi_{\boldsymbol{\sigma}}(\beta,0;h,\eta)$ at real zeros $\gamma = 0$
in terms of the real zero contributions from the three Stechkin identities. -/
theorem half_mul_phiWeight_zero {σ : ℝ × ℝ × ℝ} {β h η : ℝ}
    (h0 : β < σ.1) (h1 : β < σ.2.1) (h2 : β < σ.2.2) (hh : 0 ≤ h) :
    (1 / 2 : ℝ) * phiWeight σ β 0 h η =
      Real.log ((σ.2.1 - β) / (σ.1 - β)) -
        η * Real.log ((σ.2.1 + h - β) / (σ.1 + h - β)) -
        (σ.2.1 - σ.1) * (1 / (σ.1 - β) - η / (σ.1 + h - β)) +
        (1 / 2) * (σ.2.1 - σ.1) ^ 2 *
          (1 / (σ.2.2 - β) ^ 2 - η / (σ.2.2 + h - β) ^ 2) := by
  have ha0 : 0 < σ.1 - β := sub_pos.mpr h0
  have ha1 : 0 < σ.2.1 - β := sub_pos.mpr h1
  have ha2 : 0 < σ.2.2 - β := sub_pos.mpr h2
  have hb0 : 0 < σ.1 + h - β := by linarith
  have hb1 : 0 < σ.2.1 + h - β := by linarith
  have hb2 : 0 < σ.2.2 + h - β := by linarith
  rw [phiWeight_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero, zero_add]
  have hlog1 := half_log_sq_div_sq ha1 ha0
  have hlog2 := half_log_sq_div_sq hb1 hb0
  have hrational :
      (1 / 2 : ℝ) * (- (2 * (σ.2.1 - σ.1) * (σ.1 - β) / (σ.1 - β) ^ 2) +
        (σ.2.1 - σ.1) ^ 2 * (σ.2.2 - β) ^ 2 / ((σ.2.2 - β) ^ 2) ^ 2 +
        2 * η * (σ.2.1 - σ.1) * (σ.1 + h - β) / (σ.1 + h - β) ^ 2 -
        η * (σ.2.1 - σ.1) ^ 2 * (σ.2.2 + h - β) ^ 2 / ((σ.2.2 + h - β) ^ 2) ^ 2) =
      - (σ.2.1 - σ.1) * (1 / (σ.1 - β) - η / (σ.1 + h - β)) +
        (1 / 2) * (σ.2.1 - σ.1) ^ 2 *
          (1 / (σ.2.2 - β) ^ 2 - η / (σ.2.2 + h - β) ^ 2) := by
    field_simp [ha0.ne', ha2.ne', hb0.ne', hb2.ne']
    ring
  linear_combination hlog1 - η * hlog2 + hrational

/-- Regrouping of $\Phi_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta)$ into the linear combination of
complex-zero summands corresponding to the three Stechkin identities. -/
theorem phiWeight_eq_grouped_terms (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    phiWeight σ β γ h η =
      (Real.log (((σ.2.1 - β) ^ 2 + γ ^ 2) / ((σ.1 - β) ^ 2 + γ ^ 2)) -
        η * Real.log (((σ.2.1 + h - β) ^ 2 + γ ^ 2) / ((σ.1 + h - β) ^ 2 + γ ^ 2))) -
      (σ.2.1 - σ.1) *
        (2 * (σ.1 - β) / ((σ.1 - β) ^ 2 + γ ^ 2) -
          2 * η * (σ.1 + h - β) / ((σ.1 + h - β) ^ 2 + γ ^ 2)) +
      (1 / 2 : ℝ) * (σ.2.1 - σ.1) ^ 2 *
        (2 * ((σ.2.2 - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 - β) ^ 2) ^ 2 -
          2 * η * ((σ.2.2 + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 + h - β) ^ 2) ^ 2) := by
  rw [phiWeight_def]
  ring

/-- Symmetry of `phiWeight` under $\gamma \mapsto -\gamma$. -/
@[simp]
theorem phiWeight_neg_gamma (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    phiWeight σ β (-γ) h η = phiWeight σ β γ h η := by
  simp [phiWeight_def]

/-- The symmetrised comparison weight
$\Omega_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta) =
\Phi_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta) +
\Phi_{\boldsymbol{\sigma}}(1 - \beta,\gamma;h,\eta)$. -/
def omegaWeight (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) : ℝ :=
  phiWeight σ β γ h η + phiWeight σ (1 - β) γ h η

/-- Unfolding equation for `omegaWeight`. -/
theorem omegaWeight_def (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    omegaWeight σ β γ h η = phiWeight σ β γ h η + phiWeight σ (1 - β) γ h η := by rfl

/-- Functional symmetry $\Omega_{\boldsymbol{\sigma}}(1 - \beta, \gamma; h, \eta) =
\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$. -/
@[simp]
theorem omegaWeight_one_sub (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    omegaWeight σ (1 - β) γ h η = omegaWeight σ β γ h η := by
  rw [omegaWeight_def, omegaWeight_def, sub_sub_cancel, add_comm]

/-- Evaluation of $\Omega_{\boldsymbol{\sigma}}(1/2, \gamma; h, \eta)$ on the critical line. -/
theorem omegaWeight_half (σ : ℝ × ℝ × ℝ) (γ h η : ℝ) :
    omegaWeight σ (1 / 2) γ h η = 2 * phiWeight σ (1 / 2) γ h η := by
  rw [omegaWeight_def]
  norm_num
  ring

/-- Symmetry of `omegaWeight` under $\gamma \mapsto -\gamma$. -/
@[simp]
theorem omegaWeight_neg_gamma (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    omegaWeight σ β (-γ) h η = omegaWeight σ β γ h η := by
  rw [omegaWeight_def, phiWeight_neg_gamma, phiWeight_neg_gamma, ← omegaWeight_def]

private lemma continuousOn_phiWeight_branch {σ₀ σ₁ σ₂ b : ℝ}
    (h0 : b < σ₀) (h1 : b < σ₁) (h2 : b < σ₂) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        Real.log (((σ₁ - p.1) ^ 2 + p.2 ^ 2) / ((σ₀ - p.1) ^ 2 + p.2 ^ 2)) -
          2 * (σ₁ - σ₀) * (σ₀ - p.1) / ((σ₀ - p.1) ^ 2 + p.2 ^ 2) +
          (σ₁ - σ₀) ^ 2 * ((σ₂ - p.1) ^ 2 - p.2 ^ 2) / (p.2 ^ 2 + (σ₂ - p.1) ^ 2) ^ 2)
      (Set.Iic b ×ˢ (Set.univ : Set ℝ)) := by
  set s : Set (ℝ × ℝ) := Set.Iic b ×ˢ (Set.univ : Set ℝ)
  have hpos_sq : ∀ {c : ℝ}, b < c → ∀ p ∈ s, (c - p.1) ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro c hc p hp
    have : 0 < c - p.1 := by linarith [show p.1 ≤ b from hp.1]
    positivity
  have hpos_sq' : ∀ {c : ℝ}, b < c → ∀ p ∈ s, (p.2 ^ 2 + (c - p.1) ^ 2) ^ 2 ≠ 0 := by
    intro c hc p hp
    have : 0 < c - p.1 := by linarith [show p.1 ≤ b from hp.1]
    positivity
  have hpos_div : ∀ p ∈ s, ((σ₁ - p.1) ^ 2 + p.2 ^ 2) / ((σ₀ - p.1) ^ 2 + p.2 ^ 2) ≠ 0 :=
    fun p hp ↦ by
      have : 0 < σ₀ - p.1 := by linarith [show p.1 ≤ b from hp.1]
      have : 0 < σ₁ - p.1 := by linarith [show p.1 ≤ b from hp.1]
      positivity
  have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) s := continuous_fst.continuousOn
  have hf2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) s := continuous_snd.continuousOn
  have hsq : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ (c - p.1) ^ 2 + p.2 ^ 2) s := fun c ↦
    ((continuousOn_const.sub hf1).pow 2).add (hf2.pow 2)
  have hsq' : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2 + (σ₂ - p.1) ^ 2) ^ 2) s :=
    ((hf2.pow 2).add ((continuousOn_const.sub hf1).pow 2)).pow 2
  have ht1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.log (((σ₁ - p.1) ^ 2 + p.2 ^ 2) / ((σ₀ - p.1) ^ 2 + p.2 ^ 2))) s :=
    ((hsq σ₁).div (hsq σ₀) (hpos_sq h0)).log hpos_div
  have ht2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ 2 * (σ₁ - σ₀) * (σ₀ - p.1) / ((σ₀ - p.1) ^ 2 + p.2 ^ 2)) s :=
    (continuousOn_const.mul (continuousOn_const.sub hf1)).div (hsq σ₀) (hpos_sq h0)
  have ht3 : ContinuousOn
      (fun p : ℝ × ℝ ↦ (σ₁ - σ₀) ^ 2 * ((σ₂ - p.1) ^ 2 - p.2 ^ 2) /
        (p.2 ^ 2 + (σ₂ - p.1) ^ 2) ^ 2) s :=
    (continuousOn_const.mul (((continuousOn_const.sub hf1).pow 2).sub (hf2.pow 2))).div
      hsq' (hpos_sq' h2)
  exact ((ht1.sub ht2).add ht3).congr fun _ _ ↦ rfl

private lemma continuousOn_phiWeight_of_lt {σ : ℝ × ℝ × ℝ} {h η : ℝ} {b : ℝ}
    (h0 : b < σ.1) (h1 : b < σ.2.1) (h2 : b < σ.2.2) (hh : 0 ≤ h) :
    ContinuousOn (fun p : ℝ × ℝ ↦ phiWeight σ p.1 p.2 h η)
      (Set.Iic b ×ˢ (Set.univ : Set ℝ)) := by
  have hb1 := continuousOn_phiWeight_branch h0 h1 h2
  have hb2 := continuousOn_phiWeight_branch
    (by linarith : b < σ.1 + h) (by linarith : b < σ.2.1 + h) (by linarith : b < σ.2.2 + h)
  have hη : ContinuousOn (fun _ : ℝ × ℝ ↦ η) (Set.Iic b ×ˢ (Set.univ : Set ℝ)) :=
    continuousOn_const
  refine (hb1.sub (hη.mul hb2)).congr fun p _ ↦ ?_
  rw [phiWeight_def]
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Continuity of `(β, γ) ↦ omegaWeight σ β γ h η` on $[1/2, 1] \times \mathbb{R}$ when
$\sigma_0 > 1$, $\sigma_1 > \sigma_0$, $\sigma_2 > 1$, and $h \ge 0$. -/
theorem continuousOn_omegaWeight {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2) (hh : 0 ≤ h) :
    ContinuousOn (fun p : ℝ × ℝ ↦ omegaWeight σ p.1 p.2 h η)
      (Set.Icc (1 / 2) 1 ×ˢ (Set.univ : Set ℝ)) := by
  have hs1 : Set.Icc (1 / 2 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) ⊆ Set.Iic 1 ×ˢ Set.univ :=
    Set.prod_mono Set.Icc_subset_Iic_self Set.Subset.rfl
  have hc1 := (continuousOn_phiWeight_of_lt (η := η) h0 (lt_trans h0 h1) h2 hh).mono hs1
  have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ (1 - p.1, p.2))
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.univ) (Set.Iic 1 ×ˢ Set.univ) := by
    rintro ⟨β, γ⟩ ⟨⟨hβ1, _⟩, _⟩
    exact ⟨by simp only [Set.mem_Iic] at *; linarith, trivial⟩
  have hcont_map : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.1, p.2))
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.univ) :=
    (((continuous_sub_left (1 : ℝ)).comp continuous_fst).prodMk continuous_snd).continuousOn
  have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ phiWeight σ (1 - p.1) p.2 h η)
      (Set.Icc (1 / 2) 1 ×ˢ Set.univ) :=
    ((continuousOn_phiWeight_of_lt (η := η) h0 (lt_trans h0 h1) h2 hh).comp
      hcont_map hmap).congr fun _ _ ↦ rfl
  exact (hc1.add hc2).congr fun p _ ↦ omegaWeight_def σ p.1 p.2 h η

/-! ### Explicit Taylor remainder bounds -/

private lemma hasDerivAt_log_one_add_cubic_rem {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t))
      (x ^ 3 / (1 + x)) x := by
  have hpos : 0 < 1 + x := by linarith
  have hpoly : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3 / 3) (1 - x + x ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) ((3 * x ^ (3 - 1)) / 3) x :=
      (hasDerivAt_pow 3 x).div_const 3
    convert (h1.sub h2).add h3 using 1
    ring
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    convert hadd.log hpos.ne' using 1
  convert hpoly.sub hlog using 1
  field_simp [hpos.ne']
  ring

/-- Explicit quartic Taylor remainder bound for $\log(1 + u)$ valid for all $u \ge 0$:
$|\log(1 + u) - (u - u^2/2 + u^3/3)| \le u^4 / 4$. -/
theorem abs_log_one_add_sub_cubic_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ u ^ 4 / 4 := by
  set f : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  set g : ℝ → ℝ := fun t ↦ t ^ 4 / 4 - f t
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x ^ 3 / (1 + x)) x :=
    fun _ hx ↦ hasDerivAt_log_one_add_cubic_rem hx
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hf_deriv x hx0).deriv]
        positivity)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x ^ 4 / (1 + x)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hpos : 0 < 1 + x := by linarith
    convert ((hasDerivAt_pow 4 x).div_const 4).sub (hf_deriv x hx) using 1
    field_simp [hpos.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hg_deriv x hx0).deriv]
        positivity)
  have h0mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hfu_nonneg : 0 ≤ f u := by simpa [hf0] using hf_mono h0mem hu hu
  have hgu_nonneg : 0 ≤ g u := by simpa [hg0] using hg_mono h0mem hu hu
  have hfu_le : f u ≤ u ^ 4 / 4 := by linarith [show g u = u ^ 4 / 4 - f u from rfl]
  rw [show Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3) = -f u by ring,
    abs_neg, abs_of_nonneg hfu_nonneg]
  exact hfu_le

/-- Explicit $O^*$-form of the cubic Taylor expansion of $\log(1 + u)$ on $[0, 1]$. -/
theorem isOStarOn_taylor_log_one_add :
    IsOStarOn (Set.Icc (0 : ℝ) 1)
      (fun u ↦ ((Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3) : ℝ) : ℂ))
      (fun u ↦ u ^ 4 / 4) :=
  isOStarOn_ofReal_iff.mpr fun _ hu ↦ abs_log_one_add_sub_cubic_le hu.1

/-- Explicit quartic Taylor remainder bound for $\log(1 + u)$ on $[0, 1]$:
$|\log(1 + u) - (u - u^2/2 + u^3/3)| \le u^4 / 4$. -/
theorem taylor_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ u ^ 4 / 4 :=
  (isOStarOn_ofReal_iff.mp isOStarOn_taylor_log_one_add) u ⟨hu0, hu1⟩

/-- Explicit cubic Taylor remainder bound for $(1 + u)^{-1}$ for $u \ge 0$:
$|(1 + u)^{-1} - (1 - u + u^2)| \le u^3$. -/
theorem taylor_inv_one_add {u : ℝ} (hu : 0 ≤ u) :
    |(1 + u)⁻¹ - (1 - u + u ^ 2)| ≤ u ^ 3 := by
  have hpos : 0 < 1 + u := by linarith
  have hid : (1 + u)⁻¹ - (1 - u + u ^ 2) = -(u ^ 3 / (1 + u)) := by
    field_simp [hpos.ne']; ring
  rw [hid, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (by linarith)

/-- Explicit $O^*$-form of the quadratic Taylor expansion of $(1 + u)^{-1}$ on $[0, \infty)$. -/
theorem isOStarOn_taylor_inv_one_add :
    IsOStarOn (Set.Ici (0 : ℝ))
      (fun u ↦ (((1 + u)⁻¹ - (1 - u + u ^ 2) : ℝ) : ℂ)) (fun u ↦ u ^ 3) :=
  isOStarOn_ofReal_iff.mpr fun _ hu ↦ taylor_inv_one_add hu

/-- Explicit quadratic Taylor remainder bound for $(1 + u)^{-2}$ for $u \ge 0$:
$|(1 + u)^{-2} - (1 - 2u)| \le 3u^2$. -/
theorem taylor_inv_sq_one_add {u : ℝ} (hu : 0 ≤ u) :
    |((1 + u) ^ 2)⁻¹ - (1 - 2 * u)| ≤ 3 * u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith
  have hid : ((1 + u) ^ 2)⁻¹ - (1 - 2 * u) = u ^ 2 * (3 + 2 * u) / (1 + u) ^ 2 := by
    field_simp [hpos.ne']; ring
  rw [hid, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg u, pow_nonneg hu 3]

/-- Explicit $O^*$-form of the linear Taylor expansion of $(1 + u)^{-2}$ on $[0, \infty)$. -/
theorem isOStarOn_taylor_inv_sq_one_add :
    IsOStarOn (Set.Ici (0 : ℝ))
      (fun u ↦ ((((1 + u) ^ 2)⁻¹ - (1 - 2 * u) : ℝ) : ℂ)) (fun u ↦ 3 * u ^ 2) :=
  isOStarOn_ofReal_iff.mpr fun _ hu ↦ taylor_inv_sq_one_add hu

/-- Explicit linear Taylor remainder bound for $(1 + u)^{-3}$ for $u \ge 0$:
$|(1 + u)^{-3} - 1| \le 3u$. -/
theorem taylor_inv_cube_one_add {u : ℝ} (hu : 0 ≤ u) :
    |((1 + u) ^ 3)⁻¹ - 1| ≤ 3 * u := by
  have hpos : 0 < 1 + u := by linarith
  have hid : ((1 + u) ^ 3)⁻¹ - 1 = -(u * (3 + 3 * u + u ^ 2) / (1 + u) ^ 3) := by
    field_simp [hpos.ne']; ring
  rw [hid, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg u, pow_nonneg hu 3]

/-- Explicit $O^*$-form of the zeroth-order Taylor expansion of $(1 + u)^{-3}$ on $[0, \infty)$. -/
theorem isOStarOn_taylor_inv_cube_one_add :
    IsOStarOn (Set.Ici (0 : ℝ))
      (fun u ↦ ((((1 + u) ^ 3)⁻¹ - 1 : ℝ) : ℂ)) (fun u ↦ 3 * u) :=
  isOStarOn_ofReal_iff.mpr fun _ hu ↦ taylor_inv_cube_one_add hu

/-- Explicit cubic Taylor remainder bound for $(1 - u)/(1 + u)^2$ for $u \ge 0$:
$|(1 - u)/(1 + u)^2 - (1 - 3u + 5u^2)| \le 7u^3$. -/
theorem taylor_one_sub_div_sq_one_add {u : ℝ} (hu : 0 ≤ u) :
    |(1 - u) / (1 + u) ^ 2 - (1 - 3 * u + 5 * u ^ 2)| ≤ 7 * u ^ 3 := by
  have hpos : 0 < 1 + u := by linarith
  have hid : (1 - u) / (1 + u) ^ 2 - (1 - 3 * u + 5 * u ^ 2) =
      -(u ^ 3 * (7 + 5 * u) / (1 + u) ^ 2) := by
    field_simp [hpos.ne']; ring
  rw [hid, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]

/-- Explicit $O^*$-form of the quadratic Taylor expansion of $(1 - u)/(1 + u)^2$ on
$[0, \infty)$. -/
theorem isOStarOn_taylor_one_sub_div_sq_one_add :
    IsOStarOn (Set.Ici (0 : ℝ))
      (fun u ↦ (((1 - u) / (1 + u) ^ 2 - (1 - 3 * u + 5 * u ^ 2) : ℝ) : ℂ))
      (fun u ↦ 7 * u ^ 3) :=
  isOStarOn_ofReal_iff.mpr fun _ hu ↦ taylor_one_sub_div_sq_one_add hu

/-! ### Expansion of the logarithmic minus linear zero summands -/

/-- Unshifted $\gamma^{-4}$ coefficient $\widetilde{C}_4(\sigma_0, \sigma_1; \beta)$ in the
expansion of the logarithmic minus linear comparison summand. -/
def tildeC4 (σ₀ σ₁ β : ℝ) : ℝ :=
  3 * (σ₀ - β) ^ 2 + 2 * (σ₀ - β) * (σ₁ - σ₀) + (1 / 2) * (σ₁ - σ₀) ^ 2

/-- Unfolding equation for `tildeC4`. -/
theorem tildeC4_def (σ₀ σ₁ β : ℝ) :
    tildeC4 σ₀ σ₁ β =
      3 * (σ₀ - β) ^ 2 + 2 * (σ₀ - β) * (σ₁ - σ₀) + (1 / 2) * (σ₁ - σ₀) ^ 2 := by rfl

/-- Unshifted $\gamma^{-6}$ coefficient $\widetilde{C}_6(\sigma_0, \sigma_1; \beta)$ in the
expansion of the logarithmic minus linear comparison summand. -/
def tildeC6 (σ₀ σ₁ β : ℝ) : ℝ :=
  5 * (σ₀ - β) ^ 4 + (20 / 3) * (σ₀ - β) ^ 3 * (σ₁ - σ₀) +
    5 * (σ₀ - β) ^ 2 * (σ₁ - σ₀) ^ 2 + 2 * (σ₀ - β) * (σ₁ - σ₀) ^ 3 +
    (1 / 3) * (σ₁ - σ₀) ^ 4

/-- Unfolding equation for `tildeC6`. -/
theorem tildeC6_def (σ₀ σ₁ β : ℝ) :
    tildeC6 σ₀ σ₁ β =
      5 * (σ₀ - β) ^ 4 + (20 / 3) * (σ₀ - β) ^ 3 * (σ₁ - σ₀) +
        5 * (σ₀ - β) ^ 2 * (σ₁ - σ₀) ^ 2 + 2 * (σ₀ - β) * (σ₁ - σ₀) ^ 3 +
        (1 / 3) * (σ₁ - σ₀) ^ 4 := by rfl

/-- Unshifted $\gamma^{-8}$ remainder coefficient $\widetilde{C}_8(\sigma_0, \sigma_1; \beta)$ in
the expansion of the logarithmic minus linear comparison summand. -/
def tildeC8 (σ₀ σ₁ β : ℝ) : ℝ :=
  (σ₀ + σ₁ - 2 * β) *
    ((σ₀ - β) ^ 6 + (3 / 2) * (σ₁ - σ₀) * (σ₀ + σ₁ - 2 * β) * (σ₀ - β) ^ 4 +
      (σ₁ - σ₀) ^ 2 * (σ₀ + σ₁ - 2 * β) ^ 2 * (σ₀ - β) ^ 2 +
      (1 / 4) * (σ₁ - σ₀) ^ 3 * (σ₀ + σ₁ - 2 * β) ^ 3) +
    2 * (σ₀ - β) ^ 7

/-- Unfolding equation for `tildeC8`. -/
theorem tildeC8_def (σ₀ σ₁ β : ℝ) :
    tildeC8 σ₀ σ₁ β =
      (σ₀ + σ₁ - 2 * β) *
        ((σ₀ - β) ^ 6 + (3 / 2) * (σ₁ - σ₀) * (σ₀ + σ₁ - 2 * β) * (σ₀ - β) ^ 4 +
          (σ₁ - σ₀) ^ 2 * (σ₀ + σ₁ - 2 * β) ^ 2 * (σ₀ - β) ^ 2 +
          (1 / 4) * (σ₁ - σ₀) ^ 3 * (σ₀ + σ₁ - 2 * β) ^ 3) +
        2 * (σ₀ - β) ^ 7 := by rfl

/-- Stechkin-shifted $\gamma^{-4}$ coefficient $C_4(\sigma_0, \sigma_1; \beta; h, \eta)$. -/
def coeffC4 (σ₀ σ₁ β h η : ℝ) : ℝ :=
  tildeC4 σ₀ σ₁ β - η * tildeC4 (σ₀ + h) (σ₁ + h) β

/-- Unfolding equation for `coeffC4`. -/
theorem coeffC4_def (σ₀ σ₁ β h η : ℝ) :
    coeffC4 σ₀ σ₁ β h η = tildeC4 σ₀ σ₁ β - η * tildeC4 (σ₀ + h) (σ₁ + h) β := by rfl

/-- Stechkin-shifted $\gamma^{-6}$ coefficient $C_6(\sigma_0, \sigma_1; \beta; h, \eta)$. -/
def coeffC6 (σ₀ σ₁ β h η : ℝ) : ℝ :=
  tildeC6 σ₀ σ₁ β - η * tildeC6 (σ₀ + h) (σ₁ + h) β

/-- Unfolding equation for `coeffC6`. -/
theorem coeffC6_def (σ₀ σ₁ β h η : ℝ) :
    coeffC6 σ₀ σ₁ β h η = tildeC6 σ₀ σ₁ β - η * tildeC6 (σ₀ + h) (σ₁ + h) β := by rfl

/-- Stechkin-shifted $\gamma^{-8}$ remainder coefficient
$C_8(\sigma_0, \sigma_1; \beta; h, \eta)$. -/
def coeffC8 (σ₀ σ₁ β h η : ℝ) : ℝ :=
  tildeC8 σ₀ σ₁ β + η * tildeC8 (σ₀ + h) (σ₁ + h) β

/-- Unfolding equation for `coeffC8`. -/
theorem coeffC8_def (σ₀ σ₁ β h η : ℝ) :
    coeffC8 σ₀ σ₁ β h η = tildeC8 σ₀ σ₁ β + η * tildeC8 (σ₀ + h) (σ₁ + h) β := by rfl

private lemma inv_sq_add_taylor {a γ : ℝ} (hγ : 0 < γ) :
    |((a ^ 2 + γ ^ 2)⁻¹) - (1 / γ ^ 2 - a ^ 2 / γ ^ 4 + a ^ 4 / γ ^ 6)| ≤ a ^ 6 / γ ^ 8 := by
  set v : ℝ := a ^ 2 / γ ^ 2
  have hv : 0 ≤ v := by positivity
  have h1v : 0 < 1 + v := by positivity
  have hD : 0 < a ^ 2 + γ ^ 2 := by positivity
  rw [show (a ^ 2 + γ ^ 2)⁻¹ - (1 / γ ^ 2 - a ^ 2 / γ ^ 4 + a ^ 4 / γ ^ 6) =
      ((1 + v)⁻¹ - (1 - v + v ^ 2)) / γ ^ 2 by
      simp only [v]; field_simp [hγ.ne', hD.ne', h1v.ne']; ring,
    abs_div, abs_of_pos (pow_pos hγ 2)]
  calc
    |(1 + v)⁻¹ - (1 - v + v ^ 2)| / γ ^ 2 ≤ v ^ 3 / γ ^ 2 :=
      div_le_div_of_nonneg_right (taylor_inv_one_add hv) (by positivity)
    _ = a ^ 6 / γ ^ 8 := by simp only [v]; field_simp [hγ.ne']

private lemma inv_sq_add_sq_taylor {a γ : ℝ} (hγ : 0 < γ) :
    |(((a ^ 2 + γ ^ 2) ^ 2)⁻¹) - (1 / γ ^ 4 - 2 * a ^ 2 / γ ^ 6)| ≤ 3 * a ^ 4 / γ ^ 8 := by
  set v : ℝ := a ^ 2 / γ ^ 2
  have hv : 0 ≤ v := by positivity
  have h1v : 0 < 1 + v := by positivity
  have hD : 0 < a ^ 2 + γ ^ 2 := by positivity
  rw [show ((a ^ 2 + γ ^ 2) ^ 2)⁻¹ - (1 / γ ^ 4 - 2 * a ^ 2 / γ ^ 6) =
      (((1 + v) ^ 2)⁻¹ - (1 - 2 * v)) / γ ^ 4 by
      simp only [v]; field_simp [hγ.ne', hD.ne', h1v.ne']; ring,
    abs_div, abs_of_pos (pow_pos hγ 4)]
  calc
    |((1 + v) ^ 2)⁻¹ - (1 - 2 * v)| / γ ^ 4 ≤ 3 * v ^ 2 / γ ^ 4 :=
      div_le_div_of_nonneg_right (taylor_inv_sq_one_add hv) (by positivity)
    _ = 3 * a ^ 4 / γ ^ 8 := by simp only [v]; field_simp [hγ.ne']

private lemma inv_sq_add_cube_taylor {a γ : ℝ} (hγ : 0 < γ) :
    |(((a ^ 2 + γ ^ 2) ^ 3)⁻¹) - 1 / γ ^ 6| ≤ 3 * a ^ 2 / γ ^ 8 := by
  set v : ℝ := a ^ 2 / γ ^ 2
  have hv : 0 ≤ v := by positivity
  have h1v : 0 < 1 + v := by positivity
  have hD : 0 < a ^ 2 + γ ^ 2 := by positivity
  rw [show ((a ^ 2 + γ ^ 2) ^ 3)⁻¹ - 1 / γ ^ 6 = (((1 + v) ^ 3)⁻¹ - 1) / γ ^ 6 by
      simp only [v]; field_simp [hγ.ne', hD.ne', h1v.ne']; ring,
    abs_div, abs_of_pos (pow_pos hγ 6)]
  calc
    |((1 + v) ^ 3)⁻¹ - 1| / γ ^ 6 ≤ 3 * v / γ ^ 6 :=
      div_le_div_of_nonneg_right (taylor_inv_cube_one_add hv) (by positivity)
    _ = 3 * a ^ 2 / γ ^ 8 := by simp only [v]; field_simp [hγ.ne']

private lemma expand_log_sub_linear_single {σ₀ σ₁ β γ : ℝ}
    (hβ : β ≤ σ₀) (hσ : σ₀ < σ₁) (hγ : 0 < γ)
    (hlog :
      |Real.log (1 + (2 * (σ₀ - β) * (σ₁ - σ₀) + (σ₁ - σ₀) ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
        ((2 * (σ₀ - β) * (σ₁ - σ₀) + (σ₁ - σ₀) ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2) -
          ((2 * (σ₀ - β) * (σ₁ - σ₀) + (σ₁ - σ₀) ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) ^ 2 / 2 +
          ((2 * (σ₀ - β) * (σ₁ - σ₀) + (σ₁ - σ₀) ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) ^ 3 / 3)| ≤
        ((2 * (σ₀ - β) * (σ₁ - σ₀) + (σ₁ - σ₀) ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) ^ 4 / 4) :
    |Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
        2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) -
        ((σ₁ - σ₀) ^ 2 / γ ^ 2 - (σ₁ - σ₀) ^ 2 * tildeC4 σ₀ σ₁ β / γ ^ 4 +
          (σ₁ - σ₀) ^ 2 * tildeC6 σ₀ σ₁ β / γ ^ 6)| ≤
      (σ₁ - σ₀) * tildeC8 σ₀ σ₁ β / γ ^ 8 := by
  set a : ℝ := σ₀ - β
  set d : ℝ := σ₁ - σ₀
  set N : ℝ := 2 * a * d + d ^ 2
  set D : ℝ := a ^ 2 + γ ^ 2
  have ha : 0 ≤ a := sub_nonneg.mpr hβ
  have hd : 0 < d := sub_pos.mpr hσ
  have hN : 0 ≤ N := by positivity
  have hD : 0 < D := by positivity
  have hγD : γ ^ 2 ≤ D := by linarith [sq_nonneg a]
  have hratio : ((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2) = 1 + N / D := by
    rw [show σ₁ - β = a + d by simp only [a, d]; ring]
    change ((a + d) ^ 2 + γ ^ 2) / D = 1 + N / D
    field_simp [hD.ne']; simp only [N, D]; ring
  set e0 : ℝ := Real.log (1 + N / D) - (N / D - (N / D) ^ 2 / 2 + (N / D) ^ 3 / 3)
  set e1 : ℝ := N * (D⁻¹ - (1 / γ ^ 2 - a ^ 2 / γ ^ 4 + a ^ 4 / γ ^ 6))
  set e2 : ℝ := -(N ^ 2 / 2) * ((D ^ 2)⁻¹ - (1 / γ ^ 4 - 2 * a ^ 2 / γ ^ 6))
  set e3 : ℝ := (N ^ 3 / 3) * ((D ^ 3)⁻¹ - 1 / γ ^ 6)
  set e4 : ℝ := -(2 * a * d) * (D⁻¹ - (1 / γ ^ 2 - a ^ 2 / γ ^ 4 + a ^ 4 / γ ^ 6))
  have he0 : |e0| ≤ N ^ 4 / (4 * γ ^ 8) := by
    have hND : N / D ≤ N / γ ^ 2 := div_le_div_of_nonneg_left hN (pow_pos hγ 2) hγD
    have hpow : (N / D) ^ 4 / 4 ≤ (N / γ ^ 2) ^ 4 / 4 := by gcongr
    have heq : (N / γ ^ 2) ^ 4 / 4 = N ^ 4 / (4 * γ ^ 8) := by field_simp [hγ.ne']
    exact hlog.trans (heq ▸ hpow)
  have he1 : |e1| ≤ N * a ^ 6 / γ ^ 8 := by
    rw [show e1 = N * _ from rfl, abs_mul, abs_of_nonneg hN]
    exact (mul_le_mul_of_nonneg_left (inv_sq_add_taylor hγ) hN).trans_eq (by ring)
  have he2 : |e2| ≤ (3 / 2) * N ^ 2 * a ^ 4 / γ ^ 8 := by
    rw [show e2 = -(N ^ 2 / 2) * _ from rfl, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (inv_sq_add_sq_taylor hγ) (by positivity)).trans_eq (by ring)
  have he3 : |e3| ≤ N ^ 3 * a ^ 2 / γ ^ 8 := by
    rw [show e3 = (N ^ 3 / 3) * _ from rfl, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (inv_sq_add_cube_taylor hγ) (by positivity)).trans_eq (by ring)
  have he4 : |e4| ≤ 2 * a * d * a ^ 6 / γ ^ 8 := by
    rw [show e4 = -(2 * a * d) * _ from rfl, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (inv_sq_add_taylor hγ) (by positivity)).trans_eq (by ring)
  have hdecomp :
      Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
          2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) -
          ((σ₁ - σ₀) ^ 2 / γ ^ 2 - (σ₁ - σ₀) ^ 2 * tildeC4 σ₀ σ₁ β / γ ^ 4 +
            (σ₁ - σ₀) ^ 2 * tildeC6 σ₀ σ₁ β / γ ^ 6) =
        e0 + e1 + e2 + e3 + e4 := by
    rw [hratio, tildeC4_def, tildeC6_def]
    simp only [e0, e1, e2, e3, e4]
    change Real.log (1 + N / D) - 2 * a * d / D -
        (d ^ 2 / γ ^ 2 - d ^ 2 * (3 * a ^ 2 + 2 * a * d + 1 / 2 * d ^ 2) / γ ^ 4 +
          d ^ 2 * (5 * a ^ 4 + 20 / 3 * a ^ 3 * d + 5 * a ^ 2 * d ^ 2 +
            2 * a * d ^ 3 + 1 / 3 * d ^ 4) / γ ^ 6) = _
    simp only [N]; field_simp [hD.ne', hγ.ne']; ring
  have hsum_bound :
      N ^ 4 / (4 * γ ^ 8) + N * a ^ 6 / γ ^ 8 + (3 / 2) * N ^ 2 * a ^ 4 / γ ^ 8 +
          N ^ 3 * a ^ 2 / γ ^ 8 + 2 * a * d * a ^ 6 / γ ^ 8 =
        (σ₁ - σ₀) * tildeC8 σ₀ σ₁ β / γ ^ 8 := by
    rw [tildeC8_def, show σ₀ + σ₁ - 2 * β = 2 * a + d by simp only [a, d]; ring]
    change N ^ 4 / (4 * γ ^ 8) + N * a ^ 6 / γ ^ 8 + (3 / 2) * N ^ 2 * a ^ 4 / γ ^ 8 +
        N ^ 3 * a ^ 2 / γ ^ 8 + 2 * a * d * a ^ 6 / γ ^ 8 =
      d * ((2 * a + d) * (a ^ 6 + 3 / 2 * d * (2 * a + d) * a ^ 4 +
        d ^ 2 * (2 * a + d) ^ 2 * a ^ 2 + 1 / 4 * d ^ 3 * (2 * a + d) ^ 3) +
        2 * a ^ 7) / γ ^ 8
    simp only [N]; ring
  rw [hdecomp, ← hsum_bound]
  linarith [abs_add_le (e0 + e1 + e2 + e3) e4, abs_add_le (e0 + e1 + e2) e3,
    abs_add_le (e0 + e1) e2, abs_add_le e0 e1]

private lemma expand_log_sub_linear_of_single {σ₀ σ₁ β γ h η : ℝ} (hη0 : 0 ≤ η)
    (h1 : |Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
        2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) -
        ((σ₁ - σ₀) ^ 2 / γ ^ 2 - (σ₁ - σ₀) ^ 2 * tildeC4 σ₀ σ₁ β / γ ^ 4 +
          (σ₁ - σ₀) ^ 2 * tildeC6 σ₀ σ₁ β / γ ^ 6)| ≤
      (σ₁ - σ₀) * tildeC8 σ₀ σ₁ β / γ ^ 8)
    (h2 : |Real.log (((σ₁ + h - β) ^ 2 + γ ^ 2) / ((σ₀ + h - β) ^ 2 + γ ^ 2)) -
        2 * (σ₀ + h - β) * (σ₁ - σ₀) / ((σ₀ + h - β) ^ 2 + γ ^ 2) -
        ((σ₁ - σ₀) ^ 2 / γ ^ 2 - (σ₁ - σ₀) ^ 2 * tildeC4 (σ₀ + h) (σ₁ + h) β / γ ^ 4 +
          (σ₁ - σ₀) ^ 2 * tildeC6 (σ₀ + h) (σ₁ + h) β / γ ^ 6)| ≤
      (σ₁ - σ₀) * tildeC8 (σ₀ + h) (σ₁ + h) β / γ ^ 8) :
    |Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
        η * Real.log (((σ₁ + h - β) ^ 2 + γ ^ 2) / ((σ₀ + h - β) ^ 2 + γ ^ 2)) -
        2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) +
        2 * η * (σ₀ + h - β) * (σ₁ - σ₀) / ((σ₀ + h - β) ^ 2 + γ ^ 2) -
        ((1 - η) * (σ₁ - σ₀) ^ 2 / γ ^ 2 -
          (σ₁ - σ₀) ^ 2 * coeffC4 σ₀ σ₁ β h η / γ ^ 4 +
          (σ₁ - σ₀) ^ 2 * coeffC6 σ₀ σ₁ β h η / γ ^ 6)| ≤
      (σ₁ - σ₀) * coeffC8 σ₀ σ₁ β h η / γ ^ 8 := by
  set X : ℝ := Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
    2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) -
    ((σ₁ - σ₀) ^ 2 / γ ^ 2 - (σ₁ - σ₀) ^ 2 * tildeC4 σ₀ σ₁ β / γ ^ 4 +
      (σ₁ - σ₀) ^ 2 * tildeC6 σ₀ σ₁ β / γ ^ 6)
  set Y : ℝ := Real.log (((σ₁ + h - β) ^ 2 + γ ^ 2) / ((σ₀ + h - β) ^ 2 + γ ^ 2)) -
    2 * (σ₀ + h - β) * (σ₁ - σ₀) / ((σ₀ + h - β) ^ 2 + γ ^ 2) -
    ((σ₁ - σ₀) ^ 2 / γ ^ 2 - (σ₁ - σ₀) ^ 2 * tildeC4 (σ₀ + h) (σ₁ + h) β / γ ^ 4 +
      (σ₁ - σ₀) ^ 2 * tildeC6 (σ₀ + h) (σ₁ + h) β / γ ^ 6)
  have hlhs :
      Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
          η * Real.log (((σ₁ + h - β) ^ 2 + γ ^ 2) / ((σ₀ + h - β) ^ 2 + γ ^ 2)) -
          2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) +
          2 * η * (σ₀ + h - β) * (σ₁ - σ₀) / ((σ₀ + h - β) ^ 2 + γ ^ 2) -
          ((1 - η) * (σ₁ - σ₀) ^ 2 / γ ^ 2 -
            (σ₁ - σ₀) ^ 2 * coeffC4 σ₀ σ₁ β h η / γ ^ 4 +
            (σ₁ - σ₀) ^ 2 * coeffC6 σ₀ σ₁ β h η / γ ^ 6) = X - η * Y := by
    rw [coeffC4_def, coeffC6_def]; simp only [X, Y]; ring
  rw [hlhs, show (σ₁ - σ₀) * coeffC8 σ₀ σ₁ β h η / γ ^ 8 =
      (σ₁ - σ₀) * tildeC8 σ₀ σ₁ β / γ ^ 8 +
        η * ((σ₁ - σ₀) * tildeC8 (σ₀ + h) (σ₁ + h) β / γ ^ 8) by rw [coeffC8_def]; ring]
  calc
    |X - η * Y| ≤ |X| + |η * Y| := abs_sub X (η * Y)
    _ = |X| + η * |Y| := by rw [abs_mul, abs_of_nonneg hη0]
    _ ≤ _ := by gcongr

/-- Unconditional inverse-power expansion in $\gamma^{-2}$ of the Stechkin-shifted logarithmic
minus linear comparison summand, valid for $\sigma_1 > \sigma_0 > 1$, $\beta \le 1$, $h \ge 0$,
$\eta \ge 0$, and all $\gamma > 0$. -/
theorem expand_log_sub_linear_of_pos {σ₀ σ₁ β γ h η : ℝ}
    (hσ₀ : 1 < σ₀) (hσ₁ : σ₀ < σ₁) (hβ1 : β ≤ 1)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hγ : 0 < γ) :
    |Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
        η * Real.log (((σ₁ + h - β) ^ 2 + γ ^ 2) / ((σ₀ + h - β) ^ 2 + γ ^ 2)) -
        2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) +
        2 * η * (σ₀ + h - β) * (σ₁ - σ₀) / ((σ₀ + h - β) ^ 2 + γ ^ 2) -
        ((1 - η) * (σ₁ - σ₀) ^ 2 / γ ^ 2 -
          (σ₁ - σ₀) ^ 2 * coeffC4 σ₀ σ₁ β h η / γ ^ 4 +
          (σ₁ - σ₀) ^ 2 * coeffC6 σ₀ σ₁ β h η / γ ^ 6)| ≤
      (σ₁ - σ₀) * coeffC8 σ₀ σ₁ β h η / γ ^ 8 := by
  have ha1 : 0 ≤ σ₀ - β := by linarith
  have ha2 : 0 ≤ σ₀ + h - β := by linarith
  have hd : 0 < σ₁ - σ₀ := sub_pos.mpr hσ₁
  have h1 := expand_log_sub_linear_single (by linarith : β ≤ σ₀) hσ₁ hγ
    (abs_log_one_add_sub_cubic_le (by positivity))
  have h2 := expand_log_sub_linear_single (by linarith : β ≤ σ₀ + h)
    (by linarith : σ₀ + h < σ₁ + h) hγ
    (by rw [show σ₁ + h - (σ₀ + h) = σ₁ - σ₀ by ring]
        exact abs_log_one_add_sub_cubic_le (by positivity))
  rw [show (σ₁ + h) - (σ₀ + h) = σ₁ - σ₀ by ring] at h2
  exact expand_log_sub_linear_of_single hη0 h1 h2

/-- Inverse-power expansion in $\gamma^{-2}$ of the Stechkin-shifted logarithmic minus linear
comparison summand for $\sigma_1 > \sigma_0 > 1$, $\beta < 1$, $h \ge 0$, $\eta \ge 0$, and
$\gamma > 0$ satisfying the unit argument bounds. -/
theorem expand_log_sub_linear {σ₀ σ₁ β γ h η : ℝ}
    (hσ₀ : 1 < σ₀) (hσ₁ : σ₀ < σ₁) (hβ1 : β < 1)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hγ : 0 < γ)
    (hu₁ : (2 * (σ₀ - β) * (σ₁ - σ₀) + (σ₁ - σ₀) ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2) ≤ 1)
    (hu₂ : (2 * (σ₀ + h - β) * (σ₁ - σ₀) + (σ₁ - σ₀) ^ 2) / ((σ₀ + h - β) ^ 2 + γ ^ 2) ≤ 1) :
    |Real.log (((σ₁ - β) ^ 2 + γ ^ 2) / ((σ₀ - β) ^ 2 + γ ^ 2)) -
        η * Real.log (((σ₁ + h - β) ^ 2 + γ ^ 2) / ((σ₀ + h - β) ^ 2 + γ ^ 2)) -
        2 * (σ₀ - β) * (σ₁ - σ₀) / ((σ₀ - β) ^ 2 + γ ^ 2) +
        2 * η * (σ₀ + h - β) * (σ₁ - σ₀) / ((σ₀ + h - β) ^ 2 + γ ^ 2) -
        ((1 - η) * (σ₁ - σ₀) ^ 2 / γ ^ 2 -
          (σ₁ - σ₀) ^ 2 * coeffC4 σ₀ σ₁ β h η / γ ^ 4 +
          (σ₁ - σ₀) ^ 2 * coeffC6 σ₀ σ₁ β h η / γ ^ 6)| ≤
      (σ₁ - σ₀) * coeffC8 σ₀ σ₁ β h η / γ ^ 8 := by
  have ha1 : 0 ≤ σ₀ - β := by linarith
  have ha2 : 0 ≤ σ₀ + h - β := by linarith
  have hd : 0 < σ₁ - σ₀ := sub_pos.mpr hσ₁
  have h1 := expand_log_sub_linear_single (by linarith : β ≤ σ₀) hσ₁ hγ
    (taylor_log_one_add (by positivity) hu₁)
  have h2 := expand_log_sub_linear_single (by linarith : β ≤ σ₀ + h)
    (by linarith : σ₀ + h < σ₁ + h) hγ
    (by rw [show σ₁ + h - (σ₀ + h) = σ₁ - σ₀ by ring]
        exact taylor_log_one_add (by positivity) hu₂)
  rw [show (σ₁ + h) - (σ₀ + h) = σ₁ - σ₀ by ring] at h2
  exact expand_log_sub_linear_of_single hη0 h1 h2

/-! ### Expansion of the differentiated zero summands -/

/-- Coefficient $D_4(\sigma_2; \beta; h, \eta)$ in the $\gamma^{-2}$ expansion of the
differentiated comparison summand. -/
def coeffD4 (σ₂ β h η : ℝ) : ℝ :=
  3 * (σ₂ - β) ^ 2 - 3 * η * (σ₂ + h - β) ^ 2

/-- Unfolding equation for `coeffD4`. -/
theorem coeffD4_def (σ₂ β h η : ℝ) :
    coeffD4 σ₂ β h η = 3 * (σ₂ - β) ^ 2 - 3 * η * (σ₂ + h - β) ^ 2 := by rfl

/-- Coefficient $D_6(\sigma_2; \beta; h, \eta)$ in the $\gamma^{-2}$ expansion of the
differentiated comparison summand. -/
def coeffD6 (σ₂ β h η : ℝ) : ℝ :=
  5 * (σ₂ - β) ^ 4 - 5 * η * (σ₂ + h - β) ^ 4

/-- Unfolding equation for `coeffD6`. -/
theorem coeffD6_def (σ₂ β h η : ℝ) :
    coeffD6 σ₂ β h η = 5 * (σ₂ - β) ^ 4 - 5 * η * (σ₂ + h - β) ^ 4 := by rfl

/-- Remainder coefficient $D_8(\boldsymbol{\sigma}; \beta; h, \eta)$ in the $\gamma^{-2}$
expansion of the differentiated comparison summand. -/
def coeffD8 (σ : ℝ × ℝ × ℝ) (β h η : ℝ) : ℝ :=
  7 * (σ.2.1 - σ.1) * (σ.2.2 - β) ^ 6 + 7 * η * (σ.2.1 - σ.1) * (σ.2.2 + h - β) ^ 6

/-- Unfolding equation for `coeffD8`. -/
theorem coeffD8_def (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffD8 σ β h η =
      7 * (σ.2.1 - σ.1) * (σ.2.2 - β) ^ 6 + 7 * η * (σ.2.1 - σ.1) * (σ.2.2 + h - β) ^ 6 := by
  rfl

private lemma expand_deriv_term_single {a γ : ℝ} (hγ : 0 < γ) :
    |(a ^ 2 - γ ^ 2) / (γ ^ 2 + a ^ 2) ^ 2 -
        (-1 / γ ^ 2 + 3 * a ^ 2 / γ ^ 4 - 5 * a ^ 4 / γ ^ 6)| ≤
      7 * a ^ 6 / γ ^ 8 := by
  set u : ℝ := a ^ 2 / γ ^ 2
  have hu : 0 ≤ u := by positivity
  have h1u : 0 < 1 + u := by positivity
  have hD : 0 < γ ^ 2 + a ^ 2 := by positivity
  rw [show (a ^ 2 - γ ^ 2) / (γ ^ 2 + a ^ 2) ^ 2 -
      (-1 / γ ^ 2 + 3 * a ^ 2 / γ ^ 4 - 5 * a ^ 4 / γ ^ 6) =
      -(((1 - u) / (1 + u) ^ 2 - (1 - 3 * u + 5 * u ^ 2)) / γ ^ 2) by
      simp only [u]; field_simp [hγ.ne', hD.ne', h1u.ne']; ring,
    abs_neg, abs_div, abs_of_pos (pow_pos hγ 2)]
  calc
    |(1 - u) / (1 + u) ^ 2 - (1 - 3 * u + 5 * u ^ 2)| / γ ^ 2 ≤ 7 * u ^ 3 / γ ^ 2 :=
      div_le_div_of_nonneg_right (taylor_one_sub_div_sq_one_add hu) (by positivity)
    _ = 7 * a ^ 6 / γ ^ 8 := by simp only [u]; field_simp [hγ.ne']

/-- Inverse-power expansion in $\gamma^{-2}$ of the Stechkin-shifted differentiated zero summand,
valid for all $\boldsymbol{\sigma} \in \mathbb{R}^3$, $\beta, h \in \mathbb{R}$, $\eta \ge 0$,
and $\gamma > 0$. -/
theorem expand_deriv_term {σ : ℝ × ℝ × ℝ} {β γ h η : ℝ} (hη0 : 0 ≤ η) (hγ : 0 < γ) :
    |(σ.2.1 - σ.1) ^ 2 / 2 *
        (2 * ((σ.2.2 - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 - β) ^ 2) ^ 2 -
          2 * η * ((σ.2.2 + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 + h - β) ^ 2) ^ 2) -
        (-(1 - η) * (σ.2.1 - σ.1) ^ 2 / γ ^ 2 +
          (σ.2.1 - σ.1) ^ 2 * coeffD4 σ.2.2 β h η / γ ^ 4 -
          (σ.2.1 - σ.1) ^ 2 * coeffD6 σ.2.2 β h η / γ ^ 6)| ≤
      (σ.2.1 - σ.1) * coeffD8 σ β h η / γ ^ 8 := by
  have hx := expand_deriv_term_single (a := σ.2.2 - β) hγ
  have hy := expand_deriv_term_single (a := σ.2.2 + h - β) hγ
  set d : ℝ := σ.2.1 - σ.1
  set X : ℝ := ((σ.2.2 - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 - β) ^ 2) ^ 2 -
    (-1 / γ ^ 2 + 3 * (σ.2.2 - β) ^ 2 / γ ^ 4 - 5 * (σ.2.2 - β) ^ 4 / γ ^ 6)
  set Y : ℝ := ((σ.2.2 + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 + h - β) ^ 2) ^ 2 -
    (-1 / γ ^ 2 + 3 * (σ.2.2 + h - β) ^ 2 / γ ^ 4 - 5 * (σ.2.2 + h - β) ^ 4 / γ ^ 6)
  have hlhs :
      d ^ 2 / 2 *
          (2 * ((σ.2.2 - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 - β) ^ 2) ^ 2 -
            2 * η * ((σ.2.2 + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 + h - β) ^ 2) ^ 2) -
          (-(1 - η) * d ^ 2 / γ ^ 2 + d ^ 2 * coeffD4 σ.2.2 β h η / γ ^ 4 -
            d ^ 2 * coeffD6 σ.2.2 β h η / γ ^ 6) = d ^ 2 * (X - η * Y) := by
    rw [coeffD4_def, coeffD6_def]; simp only [X, Y]; ring
  change |d ^ 2 / 2 * _ - _| ≤ d * coeffD8 σ β h η / γ ^ 8
  rw [hlhs, show d * coeffD8 σ β h η / γ ^ 8 =
      d ^ 2 * (7 * (σ.2.2 - β) ^ 6 / γ ^ 8 + η * (7 * (σ.2.2 + h - β) ^ 6 / γ ^ 8)) by
      rw [coeffD8_def]; simp only [d]; ring,
    abs_mul, abs_of_nonneg (sq_nonneg d)]
  gcongr
  calc
    |X - η * Y| ≤ |X| + |η * Y| := abs_sub X (η * Y)
    _ = |X| + η * |Y| := by rw [abs_mul, abs_of_nonneg hη0]
    _ ≤ _ := by gcongr

/-! ### Combined coefficients $E_4, E_6, E_8$ and expansion of $\Phi_{\boldsymbol{\sigma}}$ -/

/-- Combined $\gamma^{-4}$ coefficient $E_4(\boldsymbol{\sigma}; \beta; h, \eta) =
C_4(\sigma_0, \sigma_1; \beta; h, \eta) - D_4(\sigma_2; \beta; h, \eta)$. -/
def coeffE4 (σ : ℝ × ℝ × ℝ) (β h η : ℝ) : ℝ :=
  coeffC4 σ.1 σ.2.1 β h η - coeffD4 σ.2.2 β h η

/-- Unfolding equation for `coeffE4`. -/
theorem coeffE4_def (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffE4 σ β h η = coeffC4 σ.1 σ.2.1 β h η - coeffD4 σ.2.2 β h η := by rfl

/-- Combined $\gamma^{-6}$ coefficient $E_6(\boldsymbol{\sigma}; \beta; h, \eta) =
C_6(\sigma_0, \sigma_1; \beta; h, \eta) - D_6(\sigma_2; \beta; h, \eta)$. -/
def coeffE6 (σ : ℝ × ℝ × ℝ) (β h η : ℝ) : ℝ :=
  coeffC6 σ.1 σ.2.1 β h η - coeffD6 σ.2.2 β h η

/-- Unfolding equation for `coeffE6`. -/
theorem coeffE6_def (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffE6 σ β h η = coeffC6 σ.1 σ.2.1 β h η - coeffD6 σ.2.2 β h η := by rfl

/-- Combined $\gamma^{-8}$ remainder coefficient $E_8(\boldsymbol{\sigma}; \beta; h, \eta) =
C_8(\sigma_0, \sigma_1; \beta; h, \eta) + D_8(\boldsymbol{\sigma}; \beta; h, \eta)$. -/
def coeffE8 (σ : ℝ × ℝ × ℝ) (β h η : ℝ) : ℝ :=
  coeffC8 σ.1 σ.2.1 β h η + coeffD8 σ β h η

/-- Unfolding equation for `coeffE8`. -/
theorem coeffE8_def (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffE8 σ β h η = coeffC8 σ.1 σ.2.1 β h η + coeffD8 σ β h η := by rfl

/-- Inverse-power expansion of the comparison weight
$\Phi_{\boldsymbol{\sigma}}(\beta,\gamma;h,\eta)$ in powers of $\gamma^{-2}$ with cancellation
of the $\gamma^{-2}$ leading term, for $\sigma_1 > \sigma_0 > 1$, $\beta \le 1$, $h \ge 0$,
$\eta \ge 0$, and $\gamma > 0$. -/
theorem phiWeight_expansion {σ : ℝ × ℝ × ℝ} {β γ h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (hβ1 : β ≤ 1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hγ : 0 < γ) :
    |phiWeight σ β γ h η -
        (-(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η / γ ^ 4 +
          (σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η / γ ^ 6)| ≤
      (σ.2.1 - σ.1) * coeffE8 σ β h η / γ ^ 8 := by
  have hc := expand_log_sub_linear_of_pos h0 h1 hβ1 hh hη0 hγ
  have hd := expand_deriv_term (σ := σ) (β := β) (h := h) hη0 hγ
  set X : ℝ :=
    Real.log (((σ.2.1 - β) ^ 2 + γ ^ 2) / ((σ.1 - β) ^ 2 + γ ^ 2)) -
      η * Real.log (((σ.2.1 + h - β) ^ 2 + γ ^ 2) / ((σ.1 + h - β) ^ 2 + γ ^ 2)) -
      2 * (σ.1 - β) * (σ.2.1 - σ.1) / ((σ.1 - β) ^ 2 + γ ^ 2) +
      2 * η * (σ.1 + h - β) * (σ.2.1 - σ.1) / ((σ.1 + h - β) ^ 2 + γ ^ 2) -
      ((1 - η) * (σ.2.1 - σ.1) ^ 2 / γ ^ 2 -
        (σ.2.1 - σ.1) ^ 2 * coeffC4 σ.1 σ.2.1 β h η / γ ^ 4 +
        (σ.2.1 - σ.1) ^ 2 * coeffC6 σ.1 σ.2.1 β h η / γ ^ 6)
  set Y : ℝ :=
    (σ.2.1 - σ.1) ^ 2 / 2 *
      (2 * ((σ.2.2 - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 - β) ^ 2) ^ 2 -
        2 * η * ((σ.2.2 + h - β) ^ 2 - γ ^ 2) / (γ ^ 2 + (σ.2.2 + h - β) ^ 2) ^ 2) -
      (-(1 - η) * (σ.2.1 - σ.1) ^ 2 / γ ^ 2 +
        (σ.2.1 - σ.1) ^ 2 * coeffD4 σ.2.2 β h η / γ ^ 4 -
        (σ.2.1 - σ.1) ^ 2 * coeffD6 σ.2.2 β h η / γ ^ 6)
  have hlhs :
      phiWeight σ β γ h η -
          (-(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η / γ ^ 4 +
            (σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η / γ ^ 6) = X + Y := by
    rw [phiWeight_def, coeffE4_def, coeffE6_def]; simp only [X, Y]; ring
  rw [hlhs, show (σ.2.1 - σ.1) * coeffE8 σ β h η / γ ^ 8 =
      (σ.2.1 - σ.1) * coeffC8 σ.1 σ.2.1 β h η / γ ^ 8 +
        (σ.2.1 - σ.1) * coeffD8 σ β h η / γ ^ 8 by rw [coeffE8_def]; ring]
  exact (abs_add_le X Y).trans (add_le_add hc hd)

private lemma continuous_coeffE4 (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    Continuous (fun β : ℝ ↦ coeffE4 σ β h η) := by
  simp only [coeffE4_def, coeffC4_def, tildeC4_def, coeffD4_def]; fun_prop

private lemma continuous_coeffE6 (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    Continuous (fun β : ℝ ↦ coeffE6 σ β h η) := by
  simp only [coeffE6_def, coeffC6_def, tildeC6_def, coeffD6_def]; fun_prop

private lemma continuous_coeffE8 (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    Continuous (fun β : ℝ ↦ coeffE8 σ β h η) := by
  simp only [coeffE8_def, coeffC8_def, tildeC8_def, coeffD8_def]; fun_prop

/-- Uniform $O(\gamma^{-4})$ decay bound for $\Phi_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$
over $\beta \in [0, 1]$ and $\gamma \ge 1$, assuming $\sigma_1 > \sigma_0 > 1$, $h \ge 0$, and
$\eta \ge 0$. -/
theorem phiWeight_O_inv_gamma_pow_four {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    ∃ M ≥ 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℝ, 1 ≤ γ →
      |phiWeight σ β γ h η| ≤ M / γ ^ 4 := by
  set B : ℝ → ℝ := fun β ↦
    |(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η| +
      |(σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η| +
      |(σ.2.1 - σ.1) * coeffE8 σ β h η|
  have hB_cont : Continuous B := by
    have h4 := (continuous_const (y := (σ.2.1 - σ.1) ^ 2)).mul (continuous_coeffE4 σ h η)
    have h6 := (continuous_const (y := (σ.2.1 - σ.1) ^ 2)).mul (continuous_coeffE6 σ h η)
    have h8 := (continuous_const (y := σ.2.1 - σ.1)).mul (continuous_coeffE8 σ h η)
    exact ((h4.abs.add h6.abs).add h8.abs).congr fun _ ↦ rfl
  obtain ⟨β₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hB_cont.continuousOn
  refine ⟨B β₀, by positivity, fun β hβ γ hγ1 ↦ ?_⟩
  have hγ : 0 < γ := by linarith
  have hexp := phiWeight_expansion h0 h1 hβ.2 hh hη0 hγ
  have hmain := abs_sub_abs_le_abs_sub (phiWeight σ β γ h η)
    (-(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η / γ ^ 4 +
      (σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η / γ ^ 6)
  have hγ4 : γ ^ 4 ≤ γ ^ 6 := pow_le_pow_right₀ hγ1 (by norm_num)
  have hγ8 : γ ^ 4 ≤ γ ^ 8 := pow_le_pow_right₀ hγ1 (by norm_num)
  have hle1 :
      |-(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η / γ ^ 4 +
        (σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η / γ ^ 6| ≤
        |(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η| / γ ^ 4 +
          |(σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η| / γ ^ 6 := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [show -(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η / γ ^ 4 =
      -(((σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η) / γ ^ 4) by ring,
      abs_neg, abs_div, abs_div, abs_of_pos (pow_pos hγ 4), abs_of_pos (pow_pos hγ 6)]
  have hle2 : |(σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η| / γ ^ 6 ≤
      |(σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η| / γ ^ 4 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hγ 4) hγ4
  have hle3 : (σ.2.1 - σ.1) * coeffE8 σ β h η / γ ^ 8 ≤
      |(σ.2.1 - σ.1) * coeffE8 σ β h η| / γ ^ 4 :=
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hγ 4) hγ8)
  have hBdiv : B β / γ ^ 4 ≤ B β₀ / γ ^ 4 := div_le_div_of_nonneg_right (hmax hβ) (by positivity)
  have hBsplit : B β / γ ^ 4 =
      |(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η| / γ ^ 4 +
        |(σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η| / γ ^ 4 +
        |(σ.2.1 - σ.1) * coeffE8 σ β h η| / γ ^ 4 := by simp only [B]; ring
  linarith

/-- Uniform $O(\gamma^{-4})$ decay bound for $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$
over $\beta \in [0, 1]$ and $\gamma \ge 1$, assuming $\sigma_1 > \sigma_0 > 1$, $h \ge 0$, and
$\eta \ge 0$. -/
theorem omegaWeight_O_inv_gamma_pow_four {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    ∃ M ≥ 0, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℝ, 1 ≤ γ →
      |omegaWeight σ β γ h η| ≤ M / γ ^ 4 := by
  obtain ⟨M, hM, hbound⟩ := phiWeight_O_inv_gamma_pow_four h0 h1 hh hη0
  refine ⟨2 * M, by positivity, fun β hβ γ hγ ↦ ?_⟩
  have h1β : 1 - β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  rw [omegaWeight_def]
  calc
    |phiWeight σ β γ h η + phiWeight σ (1 - β) γ h η|
        ≤ |phiWeight σ β γ h η| + |phiWeight σ (1 - β) γ h η| := abs_add_le _ _
    _ ≤ M / γ ^ 4 + M / γ ^ 4 := add_le_add (hbound β hβ γ hγ) (hbound (1 - β) h1β γ hγ)
    _ = 2 * M / γ ^ 4 := by ring

/-! ### Symmetrised coefficients $J_4, J_6, J_8$, uniform bounds $J_6^*, J_8^*$, and tail
negativity -/

/-- Symmetrised $\gamma^{-4}$ coefficient $J_4(\boldsymbol{\sigma}; \beta; h, \eta) =
E_4(\boldsymbol{\sigma}; \beta; h, \eta) + E_4(\boldsymbol{\sigma}; 1 - \beta; h, \eta)$. -/
def coeffJ4 (σ : ℝ × ℝ × ℝ) (β h η : ℝ) : ℝ :=
  coeffE4 σ β h η + coeffE4 σ (1 - β) h η

/-- Unfolding equation for `coeffJ4`. -/
theorem coeffJ4_def (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffJ4 σ β h η = coeffE4 σ β h η + coeffE4 σ (1 - β) h η := by rfl

/-- Symmetrised $\gamma^{-6}$ coefficient $J_6(\boldsymbol{\sigma}; \beta; h, \eta) =
E_6(\boldsymbol{\sigma}; \beta; h, \eta) + E_6(\boldsymbol{\sigma}; 1 - \beta; h, \eta)$. -/
def coeffJ6 (σ : ℝ × ℝ × ℝ) (β h η : ℝ) : ℝ :=
  coeffE6 σ β h η + coeffE6 σ (1 - β) h η

/-- Unfolding equation for `coeffJ6`. -/
theorem coeffJ6_def (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffJ6 σ β h η = coeffE6 σ β h η + coeffE6 σ (1 - β) h η := by rfl

/-- Symmetrised $\gamma^{-8}$ remainder coefficient $J_8(\boldsymbol{\sigma}; \beta; h, \eta) =
E_8(\boldsymbol{\sigma}; \beta; h, \eta) + E_8(\boldsymbol{\sigma}; 1 - \beta; h, \eta)$. -/
def coeffJ8 (σ : ℝ × ℝ × ℝ) (β h η : ℝ) : ℝ :=
  coeffE8 σ β h η + coeffE8 σ (1 - β) h η

/-- Unfolding equation for `coeffJ8`. -/
theorem coeffJ8_def (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffJ8 σ β h η = coeffE8 σ β h η + coeffE8 σ (1 - β) h η := by rfl

/-- Closed $\beta$-independent formula for the symmetrised $\gamma^{-4}$ coefficient
$J_4(\boldsymbol{\sigma}; h, \eta)$. -/
def coeffJ4Closed (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  (1 - η) * (3 * σ.1 ^ 2 + 2 * σ.1 * σ.2.1 - 4 * σ.1 + σ.2.1 ^ 2 - 2 * σ.2.1 -
      6 * σ.2.2 ^ 2 + 6 * σ.2.2) -
    4 * η * h * (2 * σ.1 + σ.2.1 - 3 * σ.2.2)

/-- Unfolding equation for `coeffJ4Closed`. -/
theorem coeffJ4Closed_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    coeffJ4Closed σ h η =
      (1 - η) * (3 * σ.1 ^ 2 + 2 * σ.1 * σ.2.1 - 4 * σ.1 + σ.2.1 ^ 2 - 2 * σ.2.1 -
          6 * σ.2.2 ^ 2 + 6 * σ.2.2) -
        4 * η * h * (2 * σ.1 + σ.2.1 - 3 * σ.2.2) := by rfl

/-- The symmetrised $\gamma^{-4}$ coefficient $J_4$ is independent of $\beta$ and equals
`coeffJ4Closed`. -/
theorem coeffJ4_eq_closedForm (σ : ℝ × ℝ × ℝ) (β h η : ℝ) :
    coeffJ4 σ β h η = coeffJ4Closed σ h η := by
  rw [coeffJ4_def, coeffE4_def, coeffE4_def, coeffC4_def, coeffC4_def,
    tildeC4_def, tildeC4_def, tildeC4_def, tildeC4_def,
    coeffD4_def, coeffD4_def, coeffJ4Closed_def]
  ring

/-- Uniform upper bound $J_6^*(\boldsymbol{\sigma}; h, \eta)$ for
$J_6(\boldsymbol{\sigma}; \beta; h, \eta)$ over $\beta \in [1/2, 1]$. -/
def coeffJ6Star (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  5 * (σ.1 - 1 / 2) ^ 4 + (20 / 3) * (σ.1 - 1 / 2) ^ 3 * (σ.2.1 - σ.1) +
    5 * (σ.1 - 1 / 2) ^ 2 * (σ.2.1 - σ.1) ^ 2 + 2 * (σ.1 - 1 / 2) * (σ.2.1 - σ.1) ^ 3 +
    (2 / 3) * (σ.2.1 - σ.1) ^ 4 - 5 * (σ.2.2 - 1) ^ 4 +
    5 * σ.1 ^ 4 + (20 / 3) * σ.1 ^ 3 * (σ.2.1 - σ.1) +
    5 * σ.1 ^ 2 * (σ.2.1 - σ.1) ^ 2 + 2 * σ.1 * (σ.2.1 - σ.1) ^ 3 -
    5 * (σ.2.2 - 1 / 2) ^ 4 - (2 / 3) * η * (σ.2.1 - σ.1) ^ 4 +
    5 * η * (σ.2.2 + h - 1 / 2) ^ 4 + 5 * η * (σ.2.2 + h) ^ 4 -
    η * (5 * (σ.1 + h - 1) ^ 4 + (20 / 3) * (σ.1 + h - 1) ^ 3 * (σ.2.1 - σ.1) +
      5 * (σ.1 + h - 1) ^ 2 * (σ.2.1 - σ.1) ^ 2 + 2 * (σ.1 + h - 1) * (σ.2.1 - σ.1) ^ 3) -
    η * (5 * (σ.1 + h - 1 / 2) ^ 4 + (20 / 3) * (σ.1 + h - 1 / 2) ^ 3 * (σ.2.1 - σ.1) +
      5 * (σ.1 + h - 1 / 2) ^ 2 * (σ.2.1 - σ.1) ^ 2 +
      2 * (σ.1 + h - 1 / 2) * (σ.2.1 - σ.1) ^ 3)

/-- Unfolding equation for `coeffJ6Star`. -/
theorem coeffJ6Star_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    coeffJ6Star σ h η =
      5 * (σ.1 - 1 / 2) ^ 4 + (20 / 3) * (σ.1 - 1 / 2) ^ 3 * (σ.2.1 - σ.1) +
        5 * (σ.1 - 1 / 2) ^ 2 * (σ.2.1 - σ.1) ^ 2 + 2 * (σ.1 - 1 / 2) * (σ.2.1 - σ.1) ^ 3 +
        (2 / 3) * (σ.2.1 - σ.1) ^ 4 - 5 * (σ.2.2 - 1) ^ 4 +
        5 * σ.1 ^ 4 + (20 / 3) * σ.1 ^ 3 * (σ.2.1 - σ.1) +
        5 * σ.1 ^ 2 * (σ.2.1 - σ.1) ^ 2 + 2 * σ.1 * (σ.2.1 - σ.1) ^ 3 -
        5 * (σ.2.2 - 1 / 2) ^ 4 - (2 / 3) * η * (σ.2.1 - σ.1) ^ 4 +
        5 * η * (σ.2.2 + h - 1 / 2) ^ 4 + 5 * η * (σ.2.2 + h) ^ 4 -
        η * (5 * (σ.1 + h - 1) ^ 4 + (20 / 3) * (σ.1 + h - 1) ^ 3 * (σ.2.1 - σ.1) +
          5 * (σ.1 + h - 1) ^ 2 * (σ.2.1 - σ.1) ^ 2 + 2 * (σ.1 + h - 1) * (σ.2.1 - σ.1) ^ 3) -
        η * (5 * (σ.1 + h - 1 / 2) ^ 4 + (20 / 3) * (σ.1 + h - 1 / 2) ^ 3 * (σ.2.1 - σ.1) +
          5 * (σ.1 + h - 1 / 2) ^ 2 * (σ.2.1 - σ.1) ^ 2 +
          2 * (σ.1 + h - 1 / 2) * (σ.2.1 - σ.1) ^ 3) := by rfl

/-- Uniform upper bound $J_8^*(\boldsymbol{\sigma}; h, \eta)$ for
$J_8(\boldsymbol{\sigma}; \beta; h, \eta)$ over $\beta \in [1/2, 1]$. -/
def coeffJ8Star (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  (σ.1 + σ.2.1 - 1) * ((σ.1 - 1 / 2) ^ 6 +
      (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1 - 1) * (σ.1 - 1 / 2) ^ 4 +
      (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1 - 1) ^ 2 * (σ.1 - 1 / 2) ^ 2 +
      (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1 - 1) ^ 3) +
  (σ.1 + σ.2.1) * (σ.1 ^ 6 +
      (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1) * σ.1 ^ 4 +
      (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1) ^ 2 * σ.1 ^ 2 +
      (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1) ^ 3) +
  2 * (σ.1 - 1 / 2) ^ 7 + 2 * σ.1 ^ 7 +
  7 * (σ.2.1 - σ.1) * (σ.2.2 - 1 / 2) ^ 6 + 7 * (σ.2.1 - σ.1) * σ.2.2 ^ 6 +
  η * (σ.1 + σ.2.1 + 2 * h - 1) * ((σ.1 + h - 1 / 2) ^ 6 +
      (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1 + 2 * h - 1) * (σ.1 + h - 1 / 2) ^ 4 +
      (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1 + 2 * h - 1) ^ 2 * (σ.1 + h - 1 / 2) ^ 2 +
      (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1 + 2 * h - 1) ^ 3) +
  η * (σ.1 + σ.2.1 + 2 * h) * ((σ.1 + h) ^ 6 +
      (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1 + 2 * h) * (σ.1 + h) ^ 4 +
      (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1 + 2 * h) ^ 2 * (σ.1 + h) ^ 2 +
      (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1 + 2 * h) ^ 3) +
  2 * η * (σ.1 + h - 1 / 2) ^ 7 + 2 * η * (σ.1 + h) ^ 7 +
  7 * η * (σ.2.1 - σ.1) * (σ.2.2 + h - 1 / 2) ^ 6 + 7 * η * (σ.2.1 - σ.1) * (σ.2.2 + h) ^ 6

/-- Unfolding equation for `coeffJ8Star`. -/
theorem coeffJ8Star_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    coeffJ8Star σ h η =
      (σ.1 + σ.2.1 - 1) * ((σ.1 - 1 / 2) ^ 6 +
          (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1 - 1) * (σ.1 - 1 / 2) ^ 4 +
          (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1 - 1) ^ 2 * (σ.1 - 1 / 2) ^ 2 +
          (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1 - 1) ^ 3) +
      (σ.1 + σ.2.1) * (σ.1 ^ 6 +
          (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1) * σ.1 ^ 4 +
          (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1) ^ 2 * σ.1 ^ 2 +
          (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1) ^ 3) +
      2 * (σ.1 - 1 / 2) ^ 7 + 2 * σ.1 ^ 7 +
      7 * (σ.2.1 - σ.1) * (σ.2.2 - 1 / 2) ^ 6 + 7 * (σ.2.1 - σ.1) * σ.2.2 ^ 6 +
      η * (σ.1 + σ.2.1 + 2 * h - 1) * ((σ.1 + h - 1 / 2) ^ 6 +
          (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1 + 2 * h - 1) * (σ.1 + h - 1 / 2) ^ 4 +
          (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1 + 2 * h - 1) ^ 2 * (σ.1 + h - 1 / 2) ^ 2 +
          (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1 + 2 * h - 1) ^ 3) +
      η * (σ.1 + σ.2.1 + 2 * h) * ((σ.1 + h) ^ 6 +
          (3 / 2) * (σ.2.1 - σ.1) * (σ.1 + σ.2.1 + 2 * h) * (σ.1 + h) ^ 4 +
          (σ.2.1 - σ.1) ^ 2 * (σ.1 + σ.2.1 + 2 * h) ^ 2 * (σ.1 + h) ^ 2 +
          (1 / 4) * (σ.2.1 - σ.1) ^ 3 * (σ.1 + σ.2.1 + 2 * h) ^ 3) +
      2 * η * (σ.1 + h - 1 / 2) ^ 7 + 2 * η * (σ.1 + h) ^ 7 +
      7 * η * (σ.2.1 - σ.1) * (σ.2.2 + h - 1 / 2) ^ 6 +
      7 * η * (σ.2.1 - σ.1) * (σ.2.2 + h) ^ 6 := by rfl

/-- Inverse-power expansion of the symmetrised weight
$\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$ in powers of $\gamma^{-2}$ for
$\sigma_1 > \sigma_0 > 1$, $0 \le \beta \le 1$, $h \ge 0$, $\eta \ge 0$, and $\gamma > 0$. -/
theorem omegaWeight_expansion {σ : ℝ × ℝ × ℝ} {β γ h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hγ : 0 < γ) :
    |omegaWeight σ β γ h η -
        (-(σ.2.1 - σ.1) ^ 2 * coeffJ4 σ β h η / γ ^ 4 +
          (σ.2.1 - σ.1) ^ 2 * coeffJ6 σ β h η / γ ^ 6)| ≤
      (σ.2.1 - σ.1) * coeffJ8 σ β h η / γ ^ 8 := by
  have hp1 := phiWeight_expansion h0 h1 hβ1 hh hη0 hγ
  have hp2 := phiWeight_expansion h0 h1 (by linarith : 1 - β ≤ 1) hh hη0 hγ
  set X : ℝ := phiWeight σ β γ h η -
    (-(σ.2.1 - σ.1) ^ 2 * coeffE4 σ β h η / γ ^ 4 +
      (σ.2.1 - σ.1) ^ 2 * coeffE6 σ β h η / γ ^ 6)
  set Y : ℝ := phiWeight σ (1 - β) γ h η -
    (-(σ.2.1 - σ.1) ^ 2 * coeffE4 σ (1 - β) h η / γ ^ 4 +
      (σ.2.1 - σ.1) ^ 2 * coeffE6 σ (1 - β) h η / γ ^ 6)
  have hlhs :
      omegaWeight σ β γ h η -
          (-(σ.2.1 - σ.1) ^ 2 * coeffJ4 σ β h η / γ ^ 4 +
            (σ.2.1 - σ.1) ^ 2 * coeffJ6 σ β h η / γ ^ 6) = X + Y := by
    rw [omegaWeight_def, coeffJ4_def, coeffJ6_def]; simp only [X, Y]; ring
  rw [hlhs, show (σ.2.1 - σ.1) * coeffJ8 σ β h η / γ ^ 8 =
      (σ.2.1 - σ.1) * coeffE8 σ β h η / γ ^ 8 +
        (σ.2.1 - σ.1) * coeffE8 σ (1 - β) h η / γ ^ 8 by rw [coeffJ8_def]; ring]
  exact (abs_add_le X Y).trans (add_le_add hp1 hp2)

private lemma tildeC6_antitone {σ₀ σ₁ β₁ β₂ : ℝ}
    (hσ : σ₀ ≤ σ₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ ≤ σ₀) :
    tildeC6 σ₀ σ₁ β₂ ≤ tildeC6 σ₀ σ₁ β₁ := by
  have ha : 0 ≤ σ₀ - β₂ := sub_nonneg.mpr hβ₂
  have hab : σ₀ - β₂ ≤ σ₀ - β₁ := by linarith
  have hd : 0 ≤ σ₁ - σ₀ := sub_nonneg.mpr hσ
  rw [tildeC6_def, tildeC6_def]; gcongr

private lemma tildeC8_nonneg {σ₀ σ₁ β : ℝ} (hσ : σ₀ ≤ σ₁) (hβ : β ≤ σ₀) :
    0 ≤ tildeC8 σ₀ σ₁ β := by
  have ha : 0 ≤ σ₀ - β := sub_nonneg.mpr hβ
  have hd : 0 ≤ σ₁ - σ₀ := sub_nonneg.mpr hσ
  have hs : 0 ≤ σ₀ + σ₁ - 2 * β := by linarith
  rw [tildeC8_def]; positivity

private lemma tildeC8_antitone {σ₀ σ₁ β₁ β₂ : ℝ}
    (hσ : σ₀ ≤ σ₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ ≤ σ₀) :
    tildeC8 σ₀ σ₁ β₂ ≤ tildeC8 σ₀ σ₁ β₁ := by
  have ha : 0 ≤ σ₀ - β₂ := sub_nonneg.mpr hβ₂
  have hab : σ₀ - β₂ ≤ σ₀ - β₁ := by linarith
  have hd : 0 ≤ σ₁ - σ₀ := sub_nonneg.mpr hσ
  have hs : 0 ≤ σ₀ + σ₁ - 2 * β₂ := by linarith
  have hsb : σ₀ + σ₁ - 2 * β₂ ≤ σ₀ + σ₁ - 2 * β₁ := by linarith
  have hs1 : 0 ≤ σ₀ + σ₁ - 2 * β₁ := hs.trans hsb
  rw [tildeC8_def, tildeC8_def]; gcongr

private lemma coeffE8_nonneg {σ : ℝ × ℝ × ℝ} {β h η : ℝ}
    (h0 : β ≤ σ.1) (h1 : σ.1 ≤ σ.2.1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    0 ≤ coeffE8 σ β h η := by
  have ht1 : 0 ≤ tildeC8 σ.1 σ.2.1 β := tildeC8_nonneg h1 h0
  have ht2 : 0 ≤ tildeC8 (σ.1 + h) (σ.2.1 + h) β := tildeC8_nonneg (by linarith) (by linarith)
  have hd : 0 ≤ σ.2.1 - σ.1 := sub_nonneg.mpr h1
  rw [coeffE8_def, coeffC8_def, coeffD8_def]; positivity

private lemma coeffE8_antitone {σ : ℝ × ℝ × ℝ} {β₁ β₂ h η : ℝ}
    (h1 : σ.1 ≤ σ.2.1) (hβ : β₁ ≤ β₂) (hβ0 : β₂ ≤ σ.1) (hβ2 : β₂ ≤ σ.2.2)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    coeffE8 σ β₂ h η ≤ coeffE8 σ β₁ h η := by
  have ht1 := tildeC8_antitone h1 hβ hβ0
  have ht2 := tildeC8_antitone (by linarith : σ.1 + h ≤ σ.2.1 + h) hβ (by linarith)
  have hd : 0 ≤ σ.2.1 - σ.1 := sub_nonneg.mpr h1
  have h2a : 0 ≤ σ.2.2 - β₂ := sub_nonneg.mpr hβ2
  have h2ab : σ.2.2 - β₂ ≤ σ.2.2 - β₁ := by linarith
  have h2ah : 0 ≤ σ.2.2 + h - β₂ := by linarith
  have h2abh : σ.2.2 + h - β₂ ≤ σ.2.2 + h - β₁ := by linarith
  rw [coeffE8_def, coeffE8_def, coeffC8_def, coeffC8_def, coeffD8_def, coeffD8_def]; gcongr

private lemma coeffJ8Star_eq_coeffE8_add (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    coeffJ8Star σ h η = coeffE8 σ (1 / 2) h η + coeffE8 σ 0 h η := by
  rw [coeffJ8Star_def, coeffE8_def, coeffE8_def, coeffC8_def, coeffC8_def,
    tildeC8_def, tildeC8_def, tildeC8_def, tildeC8_def, coeffD8_def, coeffD8_def]
  ring

/-- Non-negativity of the symmetrised remainder coefficient
$J_8(\boldsymbol{\sigma}; \beta; h, \eta)$ for $\beta \in [0, 1]$. -/
theorem coeffJ8_nonneg {σ : ℝ × ℝ × ℝ} {β h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    0 ≤ coeffJ8 σ β h η := by
  rw [coeffJ8_def]
  exact add_nonneg (coeffE8_nonneg (by linarith) h1.le hh hη0)
    (coeffE8_nonneg (by linarith) h1.le hh hη0)

/-- Non-negativity of the uniform remainder bound $J_8^*(\boldsymbol{\sigma}; h, \eta)$. -/
theorem coeffJ8Star_nonneg {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    0 ≤ coeffJ8Star σ h η := by
  rw [coeffJ8Star_eq_coeffE8_add]
  exact add_nonneg (coeffE8_nonneg (by linarith) h1.le hh hη0)
    (coeffE8_nonneg (by linarith) h1.le hh hη0)

/-- Uniform upper bound $J_6(\boldsymbol{\sigma}; \beta; h, \eta) \le
J_6^*(\boldsymbol{\sigma}; h, \eta)$ for $\beta \in [1/2, 1]$. -/
theorem coeffJ6_le_coeffJ6Star {σ : ℝ × ℝ × ℝ} {β h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2)
    (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    coeffJ6 σ β h η ≤ coeffJ6Star σ h η := by
  have hc1 := tildeC6_antitone h1.le hβ0 (by linarith)
  have hc2 := tildeC6_antitone h1.le (by linarith : (0 : ℝ) ≤ 1 - β) (by linarith)
  have hc3 := tildeC6_antitone (by linarith : σ.1 + h ≤ σ.2.1 + h) hβ1 (by linarith)
  have hc4 := tildeC6_antitone (by linarith : σ.1 + h ≤ σ.2.1 + h)
    (by linarith : 1 - β ≤ 1 / 2) (by linarith)
  have hd1 : (σ.2.2 - 1) ^ 4 ≤ (σ.2.2 - β) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hd2 : (σ.2.2 - 1 / 2) ^ 4 ≤ (σ.2.2 - (1 - β)) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hd3 : (σ.2.2 + h - β) ^ 4 ≤ (σ.2.2 + h - 1 / 2) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hd4 : (σ.2.2 + h - (1 - β)) ^ 4 ≤ (σ.2.2 + h) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hstar : coeffJ6Star σ h η =
      (tildeC6 σ.1 σ.2.1 (1 / 2) + tildeC6 σ.1 σ.2.1 0) -
        η * (tildeC6 (σ.1 + h) (σ.2.1 + h) 1 + tildeC6 (σ.1 + h) (σ.2.1 + h) (1 / 2)) -
        5 * (σ.2.2 - 1) ^ 4 - 5 * (σ.2.2 - 1 / 2) ^ 4 +
        5 * η * (σ.2.2 + h - 1 / 2) ^ 4 + 5 * η * (σ.2.2 + h) ^ 4 := by
    rw [coeffJ6Star_def, tildeC6_def, tildeC6_def, tildeC6_def, tildeC6_def]; ring
  have hj6 : coeffJ6 σ β h η =
      (tildeC6 σ.1 σ.2.1 β + tildeC6 σ.1 σ.2.1 (1 - β)) -
        η * (tildeC6 (σ.1 + h) (σ.2.1 + h) β + tildeC6 (σ.1 + h) (σ.2.1 + h) (1 - β)) -
        5 * (σ.2.2 - β) ^ 4 - 5 * (σ.2.2 - (1 - β)) ^ 4 +
        5 * η * (σ.2.2 + h - β) ^ 4 + 5 * η * (σ.2.2 + h - (1 - β)) ^ 4 := by
    rw [coeffJ6_def, coeffE6_def, coeffE6_def, coeffC6_def, coeffC6_def, coeffD6_def, coeffD6_def]
    ring
  rw [hj6, hstar]
  have hηc := mul_le_mul_of_nonneg_left (add_le_add hc3 hc4) hη0
  have hηd3 := mul_le_mul_of_nonneg_left hd3 (by positivity : 0 ≤ 5 * η)
  have hηd4 := mul_le_mul_of_nonneg_left hd4 (by positivity : 0 ≤ 5 * η)
  linarith

/-- Uniform upper bound $J_8(\boldsymbol{\sigma}; \beta; h, \eta) \le
J_8^*(\boldsymbol{\sigma}; h, \eta)$ for $\beta \in [1/2, 1]$. -/
theorem coeffJ8_le_coeffJ8Star {σ : ℝ × ℝ × ℝ} {β h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2)
    (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hh : 0 ≤ h) (hη0 : 0 ≤ η) :
    coeffJ8 σ β h η ≤ coeffJ8Star σ h η := by
  rw [coeffJ8_def, coeffJ8Star_eq_coeffE8_add]
  exact add_le_add
    (coeffE8_antitone h1.le hβ0 (by linarith) (by linarith) hh hη0)
    (coeffE8_antitone h1.le (by linarith : (0 : ℝ) ≤ 1 - β) (by linarith) (by linarith) hh hη0)

/-- Maximum principle for a convex quadratic $u \mapsto a u + b u^2$ with $b \ge 0$ on $[0, U]$:
$a u + b u^2 \le \max(0, a U + b U^2)$. -/
theorem convex_quad_le_max {a b U u : ℝ} (hb : 0 ≤ b) (hu0 : 0 ≤ u) (huU : u ≤ U) :
    a * u + b * u ^ 2 ≤ max 0 (a * U + b * U ^ 2) := by
  rcases eq_or_lt_of_le (hu0.trans huU) with hU0 | hU
  · simp [show u = 0 by linarith]
  · have hdiff : U * (a * u + b * u ^ 2) - u * (a * U + b * U ^ 2) = b * u * U * (u - U) := by
      ring
    have hnonpos : b * u * U * (u - U) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr huU)
    have hle : U * (a * u + b * u ^ 2) ≤ u * (a * U + b * U ^ 2) := by linarith
    have hmax : u * (a * U + b * U ^ 2) ≤ U * max 0 (a * U + b * U ^ 2) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hu0).trans
        (mul_le_mul_of_nonneg_right huU (le_max_left _ _))
    exact le_of_mul_le_mul_left (hle.trans hmax) hU

private lemma omegaWeight_le_quad_bound {σ : ℝ × ℝ × ℝ} {β γ h η : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hγ : 0 < γ) :
    omegaWeight σ β γ h η ≤
      ((σ.2.1 - σ.1) ^ 2 / γ ^ 4) *
        (-coeffJ4Closed σ h η + coeffJ6 σ β h η * (1 / γ ^ 2) +
          (coeffJ8 σ β h η / (σ.2.1 - σ.1)) * (1 / γ ^ 2) ^ 2) := by
  have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr h1
  have hexp := omegaWeight_expansion h0 h1 hβ0 hβ1 hh hη0 hγ
  have hupper : omegaWeight σ β γ h η ≤
      -(σ.2.1 - σ.1) ^ 2 * coeffJ4 σ β h η / γ ^ 4 +
        (σ.2.1 - σ.1) ^ 2 * coeffJ6 σ β h η / γ ^ 6 +
        (σ.2.1 - σ.1) * coeffJ8 σ β h η / γ ^ 8 := by
    linarith [(abs_sub_le_iff.mp hexp).1]
  refine hupper.trans_eq ?_
  rw [coeffJ4_eq_closedForm]
  field_simp [hd.ne', hγ.ne']

/-- Pointwise tail negativity criterion for $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$:
for $\sigma_1 > \sigma_0 > 1$, $\sigma_2 > 1$, $h \ge 0$, $\eta \ge 0$, and $T_0 > 0$, if
$\max(0, J_6^* / T_0^2 + J_8^* / ((\sigma_1 - \sigma_0) T_0^4)) \le J_4$, then
$\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$ for all $\beta \in [1/2, 1]$ and
$\gamma \ge T_0$. -/
theorem omegaWeight_nonpos_of_tail {σ : ℝ × ℝ × ℝ} {β γ h η T₀ : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hT₀ : 0 < T₀)
    (htail : max 0 (coeffJ6Star σ h η / T₀ ^ 2 +
        coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4)) ≤ coeffJ4Closed σ h η)
    (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hγ : T₀ ≤ γ) :
    omegaWeight σ β γ h η ≤ 0 := by
  have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr h1
  have hγpos : 0 < γ := lt_of_lt_of_le hT₀ hγ
  have hβ0' : 0 ≤ β := by linarith
  have hquad := omegaWeight_le_quad_bound h0 h1 hβ0' hβ1 hh hη0 hγpos
  set u : ℝ := 1 / γ ^ 2
  set U : ℝ := 1 / T₀ ^ 2
  have huU : u ≤ U := one_div_le_one_div_of_le (pow_pos hT₀ 2) (by gcongr)
  have hconv := convex_quad_le_max (a := coeffJ6 σ β h η)
    (div_nonneg (coeffJ8_nonneg h0 h1 hβ0' hβ1 hh hη0) hd.le) (by positivity : 0 ≤ u) huU
  have hJ6_le := coeffJ6_le_coeffJ6Star h0 h1 h2 hβ0 hβ1 hh hη0
  have hJ8_div : coeffJ8 σ β h η / (σ.2.1 - σ.1) ≤ coeffJ8Star σ h η / (σ.2.1 - σ.1) :=
    div_le_div_of_nonneg_right (coeffJ8_le_coeffJ8Star h0 h1 h2 hβ0 hβ1 hh hη0) hd.le
  have hU_bound : coeffJ6 σ β h η * U + (coeffJ8 σ β h η / (σ.2.1 - σ.1)) * U ^ 2 ≤
      coeffJ6Star σ h η / T₀ ^ 2 + coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4) := by
    rw [show coeffJ6Star σ h η / T₀ ^ 2 + coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₀ ^ 4) =
        coeffJ6Star σ h η * U + (coeffJ8Star σ h η / (σ.2.1 - σ.1)) * U ^ 2 by
      simp only [U]; field_simp [hd.ne', hT₀.ne']]
    have hU0 : 0 ≤ U := by positivity
    gcongr
  have hbracket : -coeffJ4Closed σ h η + coeffJ6 σ β h η * u +
      (coeffJ8 σ β h η / (σ.2.1 - σ.1)) * u ^ 2 ≤ 0 := by
    linarith [max_le_max_left 0 hU_bound]
  exact hquad.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbracket)

/-- Pointwise tail negativity criterion for $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta)$
when $J_6(\boldsymbol{\sigma}; \beta; h, \eta) \le 0$ on $[1/2, 1]$: for $\sigma_1 > \sigma_0 > 1$,
$\sigma_2 > 1$, $h \ge 0$, $\eta \ge 0$, and $T_1 > 0$, it suffices that
$J_8^* / ((\sigma_1 - \sigma_0) T_1^4) \le J_4$. -/
theorem omegaWeight_nonpos_of_J6_nonpos {σ : ℝ × ℝ × ℝ} {h η T₁ : ℝ}
    (h0 : 1 < σ.1) (h1 : σ.1 < σ.2.1) (h2 : 1 < σ.2.2)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hT₁ : 0 < T₁)
    (hJ6 : ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, coeffJ6 σ β h η ≤ 0)
    (htail : coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₁ ^ 4) ≤ coeffJ4Closed σ h η) :
    ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ : ℝ, T₁ ≤ γ → omegaWeight σ β γ h η ≤ 0 := by
  intro β hβ γ hγ
  have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr h1
  have hγpos : 0 < γ := lt_of_lt_of_le hT₁ hγ
  have hquad := omegaWeight_le_quad_bound h0 h1 (by linarith [hβ.1]) hβ.2 hh hη0 hγpos
  have hterm6 : coeffJ6 σ β h η * (1 / γ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hJ6 β hβ) (by positivity)
  have hJ8_le := coeffJ8_le_coeffJ8Star h0 h1 h2 hβ.1 hβ.2 hh hη0
  have hJ8Star_nn := coeffJ8Star_nonneg h0 h1 hh hη0
  have hterm8 : (coeffJ8 σ β h η / (σ.2.1 - σ.1)) * (1 / γ ^ 2) ^ 2 ≤ coeffJ4Closed σ h η := by
    rw [show (coeffJ8 σ β h η / (σ.2.1 - σ.1)) * (1 / γ ^ 2) ^ 2 =
        coeffJ8 σ β h η / ((σ.2.1 - σ.1) * γ ^ 4) by field_simp [hd.ne', hγpos.ne']]
    calc
      coeffJ8 σ β h η / ((σ.2.1 - σ.1) * γ ^ 4)
          ≤ coeffJ8Star σ h η / ((σ.2.1 - σ.1) * γ ^ 4) :=
        div_le_div_of_nonneg_right hJ8_le (by positivity)
      _ ≤ coeffJ8Star σ h η / ((σ.2.1 - σ.1) * T₁ ^ 4) :=
        div_le_div_of_nonneg_left hJ8Star_nn (by positivity) (by gcongr)
      _ ≤ coeffJ4Closed σ h η := htail
  have hbracket : -coeffJ4Closed σ h η + coeffJ6 σ β h η * (1 / γ ^ 2) +
      (coeffJ8 σ β h η / (σ.2.1 - σ.1)) * (1 / γ ^ 2) ^ 2 ≤ 0 := by linarith
  exact hquad.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbracket)

end Papers.arxiv_2610_16010

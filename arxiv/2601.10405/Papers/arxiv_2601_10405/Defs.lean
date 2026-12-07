module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Malinzi, Amina Eladdadi, Rachid
   Ouifki, Raluca Eftimie, Anotida Madzvamuse, Helen M. Byrne, "A Predictive Model for
   Synergistic Oncolytic Virotherapy: Unveiling the Ping-Pong Mechanism and Optimal Timing of
   Combined Vesicular Stomatitis and Vaccinia Viruses", arXiv:2601.10405 (v1),
   https://arxiv.org/abs/2601.10405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Models and QSSA Reduction for Synergistic VV-VSV Oncolytic Virotherapy

This module formalizes the mathematical models, parameter structures, delayed injection kernels,
non-dimensionalization scaling, and quasi-steady-state approximation (QSSA) reduction for
combined Vaccinia Virus (VV) and Vesicular Stomatitis Virus (VSV) oncolytic virotherapy under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.FullParams`: The 18-parameter structure for the 7-dimensional
  dimensional model of uninfected tumor cells, VV-infected cells, VSV-infected cells, free VV,
  free VSV, B18R protein, and type I interferon ($\mathrm{IFN}$-$\alpha$).
* `Papers.arxiv_2601_10405.FullParams.IsPositive`: Positivity predicate asserting that all 18
  biological parameters are strictly positive.
* `Papers.arxiv_2601_10405.ht29FullParams` and `Papers.arxiv_2601_10405.fourT1FullParams`:
  Experimentally calibrated dimensional parameter sets for the HT29 human colorectal
  adenocarcinoma and 4T1 murine mammary carcinoma tumor models, with positivity proofs
  `isPositive_ht29FullParams` and `isPositive_fourT1FullParams`.
* `Papers.arxiv_2601_10405.synergyBeta2`: The $\mathrm{IFN}$-$\alpha$-modulated VSV infection
  rate $\tilde{\beta}_2(C_2) = \beta_2 / (1 + C_2 / C_2^*)$, together with positivity, upper
  bound, strict antitone dependence on $C_2$, and derivative lemmas.
* `Papers.arxiv_2601_10405.mkFullState`, `Papers.arxiv_2601_10405.initialFullState`,
  `Papers.arxiv_2601_10405.totalTumorDensity`, and `Papers.arxiv_2601_10405.fullVectorField`:
  The 7-dimensional state representation and ODE vector field, together with component evaluation
  lemmas, equilibrium properties at the origin and carrying capacity, and the total tumor density
  balance identity.
* `Papers.arxiv_2601_10405.gaussianKernel` and
  `Papers.arxiv_2601_10405.delayedInjectionVectorField`: The Gaussian approximation to Dirac
  delta viral injection impulses at times $\tau_1, \tau_2$ and the resulting time-dependent
  7-dimensional vector field.
* `Papers.arxiv_2601_10405.NondimParams`, `Papers.arxiv_2601_10405.baselineNondimParams`, and
  `Papers.arxiv_2601_10405.FullParams.toNondimParams`: The dimensionless parameter structure,
  calibrated baseline dimensionless parameter set, and explicit non-dimensionalization map.
* `Papers.arxiv_2601_10405.qssaZ1`, `Papers.arxiv_2601_10405.qssaZ2`,
  `Papers.arxiv_2601_10405.qssaZ2Theta`, and `Papers.arxiv_2601_10405.qssaEffectiveBeta2`:
  The molecular quasi-steady-state formulas for B18R ($z_1$) and $\mathrm{IFN}$-$\alpha$ ($z_2$),
  their algebraic equivalence (`qssaZ2_eq_qssaZ2Theta`), and ping-pong synergy monotonicity with
  respect to VV-infected and VSV-infected tumor cell densities.
* `Papers.arxiv_2601_10405.mkQssaState`, `Papers.arxiv_2601_10405.qssaVectorField`,
  `Papers.arxiv_2601_10405.qssaVectorField_of_fullVectorField_scaling`, and the scale-choice
  discrepancy disproofs `fullVectorField_scaling_ne_qssaVectorField_of_V1Star_eq_one`,
  `toNondimParams_θ₁_ne_printed_ht29`, and `toNondimParams_θ₂_ne_printed_ht29`: The 5-dimensional
  dimensionless QSSA vector field and the exact conditions connecting `fullVectorField` to
  `qssaVectorField`.

## Source correspondence

* Section 2.2, Equations (1)–(7), Table 1, and Table 2:
  `FullParams`, `synergyBeta2`, `mkFullState`, `initialFullState`, `totalTumorDensity`,
  `fullVectorField`.
* Section 3.1, Equations (10) and (11): `gaussianKernel`, `delayedInjectionVectorField`.
* Section 5.1, Equation (12): `baselineNondimParams`, `baselineDelta3`, `baselineDelta4`.
* Appendix A, Table 8: `ht29FullParams`, `fourT1FullParams`.
* Appendix C.1–C.2, Equations (21)–(25), Table 10, and Equation (27) of `arXiv:2601.10405v1`:
  `NondimParams`, `FullParams.toNondimParams`, `qssaZ1`, `qssaZ2`, `qssaZ2Theta`,
  `qssaZ2_eq_qssaZ2Theta`, `qssaEffectiveBeta2`, `qssaVectorField`,
  `qssaVectorField_of_fullVectorField_scaling`.

## Formalization Notes

* In Section 2.2 (`Main_file.tex:349`), the prose writes $K_u + T_u + T_I$ in the Michaelis–Menten
  viral depletion denominator in place of $K_i + T_u + T_1 + T_2$ in Equations (4)–(5)
  (`Main_file.tex:254-255`); our `fullVectorField` matches Equations (4)–(5).
* In Appendix C.1 (`Main_file.tex:1155, 1175`), the text states that the viral and molecular
  reference scales $V_1^*, V_2^*, C_1^*, C_2^*$ can be chosen arbitrarily or set to $1$. Under
  Table 10 and Equation (27), rescaled viral components match Equations (24)–(25) identically when
  $V_1^* = K$ and $V_2^* = K$ (`qssaVectorField_of_fullVectorField_scaling`), whereas setting
  $V_1^* = V_2^* = 1 \neq K$ leaves a mismatch in the viral depletion term
  (`fullVectorField_scaling_ne_qssaVectorField_of_V1Star_eq_one`).
* In Appendix C.1–C.2 (`Main_file.tex:1149-1150, 1177, 1185-1189`), Equations (28)–(29) and the
  definitions of $\theta_1, \theta_2$ drop the dimensionless bars/tildes ($\bar{a}_1, \bar{a}_2,
  \tilde{\lambda}$) and the factors $C_2^*, K$; the exact scale-invariant formulas
  $\theta_1 = (\alpha_2 \mu_1) / (\alpha_1 \lambda C_2^*)$ and
  $\theta_2 = (\mu_1 \mu_2) / (\lambda \alpha_1 K)$ (`FullParams.toNondimParams_θ₁_eq`,
  `FullParams.toNondimParams_θ₂_eq`) differ from the printed expressions on `ht29FullParams`
  (`toNondimParams_θ₁_ne_printed_ht29`, `toNondimParams_θ₂_ne_printed_ht29`).
-/

public section

namespace Papers.arxiv_2601_10405

/-! ### Section 1: Full 7-Dimensional Dimensional Model -/

/-- Dimensional parameter structure for the 7-compartment coupled ODE model of Vaccinia Virus (VV),
Vesicular Stomatitis Virus (VSV), tumor cells, B18R protein, and type I interferon
($\mathrm{IFN}$-$\alpha$), comprising tumor proliferation rate $\alpha$, carrying capacity $K$,
viral infection rates $\beta_1, \beta_2$, Michaelis-Menten half-saturation constants $K_1, K_2$,
infected cell lysis rates $l_1, l_2$, viral clearance rates $\gamma_1, \gamma_2$, viral burst
sizes $b_1, b_2$, B18R production and decay rates $\alpha_1, \mu_1$, $\mathrm{IFN}$-$\alpha$
production and decay rates $\alpha_2, \mu_2$, B18R-mediated $\mathrm{IFN}$-$\alpha$ neutralization
rate $\lambda$, and $\mathrm{IFN}$-$\alpha$ half-saturation constant $C_2^*$. -/
structure FullParams where
  /-- Intrinsic tumor growth rate $\alpha$. -/
  α : ℝ
  /-- Tumor carrying capacity $K$. -/
  K : ℝ
  /-- Vaccinia Virus (VV) tumor cell infection rate $\beta_1$. -/
  β₁ : ℝ
  /-- Maximal Vesicular Stomatitis Virus (VSV) tumor cell infection rate $\beta_2$. -/
  β₂ : ℝ
  /-- VV Michaelis-Menten half-saturation constant $K_1$. -/
  K₁ : ℝ
  /-- VSV Michaelis-Menten half-saturation constant $K_2$. -/
  K₂ : ℝ
  /-- VV-infected tumor cell lysis rate $l_1$. -/
  l₁ : ℝ
  /-- VSV-infected tumor cell lysis rate $l_2$. -/
  l₂ : ℝ
  /-- Free VV clearance rate $\gamma_1$. -/
  γ₁ : ℝ
  /-- Free VSV clearance rate $\gamma_2$. -/
  γ₂ : ℝ
  /-- VV burst size $b_1$ (viruses released per lysed cell). -/
  b₁ : ℝ
  /-- VSV burst size $b_2$ (viruses released per lysed cell). -/
  b₂ : ℝ
  /-- B18R protein production rate $\alpha_1$ by VV-infected cells. -/
  α₁ : ℝ
  /-- Natural decay rate $\mu_1$ of B18R protein. -/
  μ₁ : ℝ
  /-- Production rate $\alpha_2$ of $\mathrm{IFN}$-$\alpha$ by VSV-infected cells. -/
  α₂ : ℝ
  /-- Natural decay rate $\mu_2$ of $\mathrm{IFN}$-$\alpha$. -/
  μ₂ : ℝ
  /-- Rate $\lambda$ of $\mathrm{IFN}$-$\alpha$ neutralization by B18R protein. -/
  lam : ℝ
  /-- Half-saturation constant $C_2^*$ for $\mathrm{IFN}$-$\alpha$ inhibition of VSV infectivity. -/
  C₂Star : ℝ

/-- Positivity predicate asserting that all 18 biological parameters of the dimensional model are
strictly positive. -/
@[expose]
def FullParams.IsPositive (p : FullParams) : Prop :=
  0 < p.α ∧ 0 < p.K ∧ 0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.K₁ ∧ 0 < p.K₂ ∧ 0 < p.l₁ ∧ 0 < p.l₂ ∧
    0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.b₁ ∧ 0 < p.b₂ ∧ 0 < p.α₁ ∧ 0 < p.μ₁ ∧ 0 < p.α₂ ∧ 0 < p.μ₂ ∧
    0 < p.lam ∧ 0 < p.C₂Star

/-- Definitional unfolding of `FullParams.IsPositive`. -/
theorem FullParams.isPositive_def (p : FullParams) :
    p.IsPositive =
      (0 < p.α ∧ 0 < p.K ∧ 0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.K₁ ∧ 0 < p.K₂ ∧ 0 < p.l₁ ∧ 0 < p.l₂ ∧
        0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.b₁ ∧ 0 < p.b₂ ∧ 0 < p.α₁ ∧ 0 < p.μ₁ ∧ 0 < p.α₂ ∧
        0 < p.μ₂ ∧ 0 < p.lam ∧ 0 < p.C₂Star) := rfl

/-- Characterization of `FullParams.IsPositive` in terms of componentwise strict positivity. -/
@[simp, grind =]
theorem FullParams.isPositive_iff (p : FullParams) :
    p.IsPositive ↔
      0 < p.α ∧ 0 < p.K ∧ 0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.K₁ ∧ 0 < p.K₂ ∧ 0 < p.l₁ ∧ 0 < p.l₂ ∧
        0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.b₁ ∧ 0 < p.b₂ ∧ 0 < p.α₁ ∧ 0 < p.μ₁ ∧ 0 < p.α₂ ∧
        0 < p.μ₂ ∧ 0 < p.lam ∧ 0 < p.C₂Star := by rw [p.isPositive_def]

namespace FullParams.IsPositive

variable {p : FullParams}

theorem α_pos (h : p.IsPositive) : 0 < p.α := h.1
theorem K_pos (h : p.IsPositive) : 0 < p.K := h.2.1
theorem β₁_pos (h : p.IsPositive) : 0 < p.β₁ := h.2.2.1
theorem β₂_pos (h : p.IsPositive) : 0 < p.β₂ := h.2.2.2.1
theorem K₁_pos (h : p.IsPositive) : 0 < p.K₁ := h.2.2.2.2.1
theorem K₂_pos (h : p.IsPositive) : 0 < p.K₂ := h.2.2.2.2.2.1
theorem l₁_pos (h : p.IsPositive) : 0 < p.l₁ := h.2.2.2.2.2.2.1
theorem l₂_pos (h : p.IsPositive) : 0 < p.l₂ := h.2.2.2.2.2.2.2.1
theorem γ₁_pos (h : p.IsPositive) : 0 < p.γ₁ := h.2.2.2.2.2.2.2.2.1
theorem γ₂_pos (h : p.IsPositive) : 0 < p.γ₂ := h.2.2.2.2.2.2.2.2.2.1
theorem b₁_pos (h : p.IsPositive) : 0 < p.b₁ := h.2.2.2.2.2.2.2.2.2.2.1
theorem b₂_pos (h : p.IsPositive) : 0 < p.b₂ := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem α₁_pos (h : p.IsPositive) : 0 < p.α₁ := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem μ₁_pos (h : p.IsPositive) : 0 < p.μ₁ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem α₂_pos (h : p.IsPositive) : 0 < p.α₂ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem μ₂_pos (h : p.IsPositive) : 0 < p.μ₂ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem lam_pos (h : p.IsPositive) : 0 < p.lam := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C₂Star_pos (h : p.IsPositive) : 0 < p.C₂Star := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem α_ne_zero (h : p.IsPositive) : p.α ≠ 0 := ne_of_gt h.α_pos
theorem K_ne_zero (h : p.IsPositive) : p.K ≠ 0 := ne_of_gt h.K_pos
theorem C₂Star_ne_zero (h : p.IsPositive) : p.C₂Star ≠ 0 := ne_of_gt h.C₂Star_pos

end FullParams.IsPositive

/-- Experimentally calibrated dimensional parameters for the HT29 human colorectal adenocarcinoma
model. -/
@[expose]
noncomputable def ht29FullParams : FullParams where
  α := 0.40; K := 200.00; β₁ := 0.20; β₂ := 0.10; K₁ := 500.00; K₂ := 500.00
  l₁ := 0.03; l₂ := 0.04; γ₁ := 0.01; γ₂ := 0.02; b₁ := 200.00; b₂ := 100.00
  α₁ := 1.00; μ₁ := 0.02; α₂ := 1.00; μ₂ := 0.01; lam := 0.50; C₂Star := 1000.00

/-- All 18 calibrated dimensional parameters for the HT29 model are strictly positive. -/
theorem isPositive_ht29FullParams : ht29FullParams.IsPositive := by
  rw [FullParams.isPositive_iff]; unfold ht29FullParams; norm_num

/-- Experimentally calibrated dimensional parameters for the 4T1 murine mammary carcinoma model. -/
@[expose]
noncomputable def fourT1FullParams : FullParams where
  α := 0.10; K := 600.00; β₁ := 0.20; β₂ := 0.10; K₁ := 500.00; K₂ := 500.00
  l₁ := 0.03; l₂ := 0.042; γ₁ := 0.01; γ₂ := 0.02; b₁ := 200.00; b₂ := 100.00
  α₁ := 1.00; μ₁ := 0.02; α₂ := 1.00; μ₂ := 0.01; lam := 0.50; C₂Star := 1000.00

/-- All 18 calibrated dimensional parameters for the 4T1 model are strictly positive. -/
theorem isPositive_fourT1FullParams : fourT1FullParams.IsPositive := by
  rw [FullParams.isPositive_iff]; unfold fourT1FullParams; norm_num

/-- The $\mathrm{IFN}$-$\alpha$-modulated infection rate of VSV,
$\tilde{\beta}_2(C_2) = \beta_2 / (1 + C_2 / C_2^*)$, capturing hyperbolic inhibition of VSV entry
and replication by type I interferon concentration $C_2$ with half-saturation constant $C_2^*$. -/
@[expose]
noncomputable def synergyBeta2 (β₂ C₂Star C₂ : ℝ) : ℝ := β₂ / (1 + C₂ / C₂Star)

/-- Definitional unfolding of `synergyBeta2`. -/
theorem synergyBeta2_def (β₂ C₂Star C₂ : ℝ) :
    synergyBeta2 β₂ C₂Star C₂ = β₂ / (1 + C₂ / C₂Star) := rfl

/-- In the absence of $\mathrm{IFN}$-$\alpha$ ($C_2 = 0$), the modulated VSV infection rate equals
the maximal rate $\beta_2$. -/
@[simp, grind =]
theorem synergyBeta2_zero (β₂ C₂Star : ℝ) :
    synergyBeta2 β₂ C₂Star 0 = β₂ := by simp [synergyBeta2]

/-- At the half-saturation concentration $C_2 = C_2^* \neq 0$, the VSV infection rate is reduced
to half its maximal value $\beta_2 / 2$. -/
theorem synergyBeta2_self (β₂ : ℝ) {C₂Star : ℝ} (hC : C₂Star ≠ 0) :
    synergyBeta2 β₂ C₂Star C₂Star = β₂ / 2 := by
  unfold synergyBeta2; rw [div_self hC]; ring

/-- For positive $\beta_2$ and $C_2^*$ and non-negative $\mathrm{IFN}$-$\alpha$ concentration
$C_2 \ge 0$, the modulated VSV infection rate $\tilde{\beta}_2(C_2)$ is strictly positive. -/
theorem synergyBeta2_pos {β₂ C₂Star C₂ : ℝ} (hβ : 0 < β₂) (hCstar : 0 < C₂Star) (hC : 0 ≤ C₂) :
    0 < synergyBeta2 β₂ C₂Star C₂ := by unfold synergyBeta2; positivity

/-- For non-negative $\beta_2$ and $C_2$ and positive $C_2^*$, the modulated VSV infection rate is
non-negative. -/
theorem synergyBeta2_nonneg {β₂ C₂Star C₂ : ℝ} (hβ : 0 ≤ β₂) (hCstar : 0 < C₂Star)
    (hC : 0 ≤ C₂) : 0 ≤ synergyBeta2 β₂ C₂Star C₂ := by unfold synergyBeta2; positivity

/-- For non-negative $\beta_2$ and $C_2$ and positive $C_2^*$, the modulated VSV infection rate
does not exceed the maximal rate $\beta_2$. -/
theorem synergyBeta2_le {β₂ C₂Star C₂ : ℝ} (hβ : 0 ≤ β₂) (hCstar : 0 < C₂Star) (hC : 0 ≤ C₂) :
    synergyBeta2 β₂ C₂Star C₂ ≤ β₂ := by
  unfold synergyBeta2
  have h1 : 1 ≤ 1 + C₂ / C₂Star := by
    have : 0 ≤ C₂ / C₂Star := div_nonneg hC (le_of_lt hCstar)
    linarith
  exact div_le_self hβ h1

/-- For positive $\beta_2$, $C_2^*$, and $C_2$, the modulated VSV infection rate is strictly less
than the maximal rate $\beta_2$. -/
theorem synergyBeta2_lt {β₂ C₂Star C₂ : ℝ} (hβ : 0 < β₂) (hCstar : 0 < C₂Star) (hC : 0 < C₂) :
    synergyBeta2 β₂ C₂Star C₂ < β₂ := by
  unfold synergyBeta2
  have h1 : 1 < 1 + C₂ / C₂Star := by
    have : 0 < C₂ / C₂Star := div_pos hC hCstar
    linarith
  exact div_lt_self hβ h1

/-- The $\mathrm{IFN}$-$\alpha$-modulated VSV infection rate $\tilde{\beta}_2(C_2)$ is strictly
decreasing in $C_2$ on $[0, \infty)$ when $\beta_2 > 0$ and $C_2^* > 0$. -/
theorem strictAntiOn_synergyBeta2 {β₂ C₂Star : ℝ} (hβ : 0 < β₂) (hCstar : 0 < C₂Star) :
    StrictAntiOn (synergyBeta2 β₂ C₂Star) (Set.Ici 0) := by
  intro a ha b _ hab; unfold synergyBeta2
  have ha0 : 0 ≤ a := ha
  have hden_a : 0 < 1 + a / C₂Star := by positivity
  have hlt : 1 + a / C₂Star < 1 + b / C₂Star := by
    have : a / C₂Star < b / C₂Star := div_lt_div_of_pos_right hab hCstar
    linarith
  exact div_lt_div_of_pos_left hβ hden_a hlt

/-- Exact derivative of the $\mathrm{IFN}$-$\alpha$-modulated VSV infection rate with respect to
$C_2$. -/
theorem hasDerivAt_synergyBeta2 {β₂ C₂Star C₂ : ℝ} (hCstar : 0 < C₂Star) (hC : 0 ≤ C₂) :
    HasDerivAt (synergyBeta2 β₂ C₂Star)
      (-β₂ / (C₂Star * (1 + C₂ / C₂Star) ^ 2)) C₂ := by
  unfold synergyBeta2
  have hden : 1 + C₂ / C₂Star ≠ 0 := by positivity
  have hinner : HasDerivAt (fun x : ℝ => 1 + x / C₂Star) (1 / C₂Star) C₂ := by
    simpa using (hasDerivAt_id C₂).div_const C₂Star |>.const_add 1
  have hdiv := (hinner.inv hden).const_mul β₂
  convert hdiv using 1
  · ext x; exact div_eq_mul_inv β₂ (1 + x / C₂Star)
  · field_simp

/-- Constructor for a 7-dimensional state vector
$(T_u, T_1, T_2, V_1, V_2, C_1, C_2) \in \mathbb{R}^7$. -/
@[expose]
def mkFullState (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) : Fin 7 → ℝ := ![Tu, T₁, T₂, V₁, V₂, C₁, C₂]

/-- Definitional unfolding of `mkFullState`. -/
theorem mkFullState_def (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ = ![Tu, T₁, T₂, V₁, V₂, C₁, C₂] := rfl

@[simp, grind =] theorem mkFullState_zero (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ 0 = Tu := rfl
@[simp, grind =] theorem mkFullState_one (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ 1 = T₁ := rfl
@[simp, grind =] theorem mkFullState_two (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ 2 = T₂ := rfl
@[simp, grind =] theorem mkFullState_three (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ 3 = V₁ := rfl
@[simp, grind =] theorem mkFullState_four (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ 4 = V₂ := rfl
@[simp, grind =] theorem mkFullState_five (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ 5 = C₁ := rfl
@[simp, grind =] theorem mkFullState_six (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂ 6 = C₂ := rfl

/-- Initial state vector $(T_{u_0}, 0, 0, V_{1_0}, V_{2_0}, 0, 0)$ corresponding to simultaneous
viral administration into an initially uninfected tumor population with zero pre-existing
infected cells or molecular mediators. -/
@[expose]
def initialFullState (Tu₀ V₁₀ V₂₀ : ℝ) : Fin 7 → ℝ := mkFullState Tu₀ 0 0 V₁₀ V₂₀ 0 0

/-- Definitional unfolding of `initialFullState`. -/
theorem initialFullState_def (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ = mkFullState Tu₀ 0 0 V₁₀ V₂₀ 0 0 := rfl

@[simp, grind =] theorem initialFullState_zero (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ 0 = Tu₀ := rfl
@[simp, grind =] theorem initialFullState_one (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ 1 = 0 := rfl
@[simp, grind =] theorem initialFullState_two (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ 2 = 0 := rfl
@[simp, grind =] theorem initialFullState_three (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ 3 = V₁₀ := rfl
@[simp, grind =] theorem initialFullState_four (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ 4 = V₂₀ := rfl
@[simp, grind =] theorem initialFullState_five (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ 5 = 0 := rfl
@[simp, grind =] theorem initialFullState_six (Tu₀ V₁₀ V₂₀ : ℝ) :
    initialFullState Tu₀ V₁₀ V₂₀ 6 = 0 := rfl

/-- Total tumor cell density $T_u + T_1 + T_2$ in the 7-dimensional model. -/
@[expose]
def totalTumorDensity (X : Fin 7 → ℝ) : ℝ := X 0 + X 1 + X 2

/-- Definitional unfolding of `totalTumorDensity`. -/
theorem totalTumorDensity_def (X : Fin 7 → ℝ) : totalTumorDensity X = X 0 + X 1 + X 2 := rfl

@[simp, grind =] theorem totalTumorDensity_mkFullState (Tu T₁ T₂ V₁ V₂ C₁ C₂ : ℝ) :
    totalTumorDensity (mkFullState Tu T₁ T₂ V₁ V₂ C₁ C₂) = Tu + T₁ + T₂ := rfl

@[simp, grind =] theorem totalTumorDensity_initialFullState (Tu₀ V₁₀ V₂₀ : ℝ) :
    totalTumorDensity (initialFullState Tu₀ V₁₀ V₂₀) = Tu₀ := by
  simp [totalTumorDensity, initialFullState]

/-- Right-hand side vector field of the 7-dimensional coupled ODE model governing
$(T_u, T_1, T_2, V_1, V_2, C_1, C_2)$. -/
@[expose]
noncomputable def fullVectorField (p : FullParams) (X : Fin 7 → ℝ) : Fin 7 → ℝ :=
  mkFullState
    (p.α * X 0 * (1 - (X 0 + X 1 + X 2) / p.K) -
      p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) -
      synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2))
    (p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) - p.l₁ * X 1)
    (synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2) - p.l₂ * X 2)
    (p.b₁ * p.l₁ * X 1 - p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) - p.γ₁ * X 3)
    (p.b₂ * p.l₂ * X 2 -
      synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2) - p.γ₂ * X 4)
    (p.α₁ * X 1 - p.μ₁ * X 5)
    (p.α₂ * X 2 - p.μ₂ * X 6 - p.lam * X 5 * X 6)

/-- Definitional unfolding of `fullVectorField`. -/
theorem fullVectorField_def (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X =
      mkFullState
        (p.α * X 0 * (1 - (X 0 + X 1 + X 2) / p.K) -
          p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) -
          synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2))
        (p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) - p.l₁ * X 1)
        (synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2) - p.l₂ * X 2)
        (p.b₁ * p.l₁ * X 1 - p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) - p.γ₁ * X 3)
        (p.b₂ * p.l₂ * X 2 -
          synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2) -
          p.γ₂ * X 4)
        (p.α₁ * X 1 - p.μ₁ * X 5)
        (p.α₂ * X 2 - p.μ₂ * X 6 - p.lam * X 5 * X 6) := rfl

@[simp, grind =] theorem fullVectorField_apply_zero (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 0 =
      p.α * X 0 * (1 - (X 0 + X 1 + X 2) / p.K) -
        p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) -
        synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2) := rfl
@[simp, grind =] theorem fullVectorField_apply_one (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 1 =
      p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) - p.l₁ * X 1 := rfl
@[simp, grind =] theorem fullVectorField_apply_two (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 2 =
      synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2) - p.l₂ * X 2 := rfl
@[simp, grind =] theorem fullVectorField_apply_three (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 3 =
      p.b₁ * p.l₁ * X 1 - p.β₁ * (X 0 * X 3) / (p.K₁ + X 0 + X 1 + X 2) - p.γ₁ * X 3 := rfl
@[simp, grind =] theorem fullVectorField_apply_four (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 4 =
      p.b₂ * p.l₂ * X 2 -
        synergyBeta2 p.β₂ p.C₂Star (X 6) * (X 0 * X 4) / (p.K₂ + X 0 + X 1 + X 2) -
        p.γ₂ * X 4 := rfl
@[simp, grind =] theorem fullVectorField_apply_five (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 5 = p.α₁ * X 1 - p.μ₁ * X 5 := rfl
@[simp, grind =] theorem fullVectorField_apply_six (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 6 = p.α₂ * X 2 - p.μ₂ * X 6 - p.lam * X 5 * X 6 := rfl

/-- The origin $(0, 0, 0, 0, 0, 0, 0)$ is an equilibrium state of the 7-dimensional model. -/
@[simp, grind =] theorem fullVectorField_zero (p : FullParams) :
    fullVectorField p 0 = 0 := by ext i; fin_cases i <;> simp

/-- The all-zero constructed state is an equilibrium of `fullVectorField`. -/
@[simp, grind =] theorem fullVectorField_mkFullState_zero (p : FullParams) :
    fullVectorField p (mkFullState 0 0 0 0 0 0 0) = 0 := by ext i; fin_cases i <;> simp

/-- The virus-free carrying-capacity state $(K, 0, 0, 0, 0, 0, 0)$ is an equilibrium state of
the 7-dimensional model whenever $K \neq 0$. -/
theorem fullVectorField_carryingCapacity (p : FullParams) (hK : p.K ≠ 0) :
    fullVectorField p (mkFullState p.K 0 0 0 0 0 0) = 0 := by ext i; fin_cases i <;> simp [hK]

/-- Total tumor cell balance law for the 7-dimensional model: the sum of the time derivatives of
$T_u$, $T_1$, and $T_2$ equals logistic proliferation minus infected cell lysis, as the viral
infection transfer terms cancel identically. -/
theorem fullVectorField_totalTumor_add (p : FullParams) (X : Fin 7 → ℝ) :
    fullVectorField p X 0 + fullVectorField p X 1 + fullVectorField p X 2 =
      p.α * X 0 * (1 - (X 0 + X 1 + X 2) / p.K) - p.l₁ * X 1 - p.l₂ * X 2 := by
  simp only [fullVectorField_apply_zero p, fullVectorField_apply_one p,
    fullVectorField_apply_two p]; ring

/-! ### Section 2: Delayed Virus Injection Model with Gaussian Approximation -/

/-- Gaussian kernel $\frac{1}{\sigma \sqrt{2\pi}} \exp\left(-\frac{(t - \tau)^2}{2\sigma^2}\right)$
approximating a Dirac delta viral injection impulse centered at administration time $\tau$ with
temporal width $\sigma$. -/
@[expose]
noncomputable def gaussianKernel (τ σ t : ℝ) : ℝ :=
  (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-((t - τ) ^ 2 / (2 * σ ^ 2)))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (τ σ t : ℝ) :
    gaussianKernel τ σ t =
      (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-((t - τ) ^ 2 / (2 * σ ^ 2))) := rfl

/-- For $\sigma > 0$, the Gaussian injection kernel is strictly positive at every time $t$. -/
theorem gaussianKernel_pos (τ : ℝ) {σ : ℝ} (t : ℝ) (hσ : 0 < σ) :
    0 < gaussianKernel τ σ t := by
  unfold gaussianKernel
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  positivity

/-- For $\sigma > 0$, the Gaussian injection kernel is non-negative at every time $t$. -/
theorem gaussianKernel_nonneg (τ : ℝ) {σ : ℝ} (t : ℝ) (hσ : 0 < σ) :
    0 ≤ gaussianKernel τ σ t := le_of_lt (gaussianKernel_pos τ t hσ)

/-- The Gaussian injection kernel is symmetric about the peak administration time $\tau$. -/
theorem gaussianKernel_symm (τ σ h : ℝ) :
    gaussianKernel τ σ (τ - h) = gaussianKernel τ σ (τ + h) := by
  unfold gaussianKernel; congr 2; ring

/-- At the peak injection time $t = \tau$, the Gaussian kernel attains the value
$1 / (\sigma \sqrt{2\pi})$. -/
@[simp, grind =] theorem gaussianKernel_self (τ σ : ℝ) :
    gaussianKernel τ σ τ = 1 / (σ * Real.sqrt (2 * Real.pi)) := by simp [gaussianKernel]

/-- For $\sigma > 0$, the Gaussian injection kernel attains its global maximum at $t = \tau$. -/
theorem gaussianKernel_le_self (τ : ℝ) {σ : ℝ} (t : ℝ) (hσ : 0 < σ) :
    gaussianKernel τ σ t ≤ gaussianKernel τ σ τ := by
  rw [gaussianKernel_self]; unfold gaussianKernel
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  have hcoef : 0 ≤ 1 / (σ * Real.sqrt (2 * Real.pi)) := by positivity
  have hexp : Real.exp (-((t - τ) ^ 2 / (2 * σ ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (t - τ) ^ 2 / (2 * σ ^ 2) := by positivity
    linarith
  simpa using mul_le_mul_of_nonneg_left hexp hcoef

/-- Time-dependent 7-dimensional vector field incorporating delayed viral injection impulses of
doses $V_{1_0}$ and $V_{2_0}$ centered at times $\tau_1$ and $\tau_2$ with widths $\sigma_1$ and
$\sigma_2$. -/
@[expose]
noncomputable def delayedInjectionVectorField (p : FullParams) (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ : ℝ)
    (t : ℝ) (X : Fin 7 → ℝ) : Fin 7 → ℝ :=
  mkFullState (fullVectorField p X 0) (fullVectorField p X 1) (fullVectorField p X 2)
    (fullVectorField p X 3 + V₁₀ * gaussianKernel τ₁ σ₁ t)
    (fullVectorField p X 4 + V₂₀ * gaussianKernel τ₂ σ₂ t)
    (fullVectorField p X 5) (fullVectorField p X 6)

/-- Definitional unfolding of `delayedInjectionVectorField`. -/
theorem delayedInjectionVectorField_def (p : FullParams) (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ)
    (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X =
      mkFullState (fullVectorField p X 0) (fullVectorField p X 1) (fullVectorField p X 2)
        (fullVectorField p X 3 + V₁₀ * gaussianKernel τ₁ σ₁ t)
        (fullVectorField p X 4 + V₂₀ * gaussianKernel τ₂ σ₂ t)
        (fullVectorField p X 5) (fullVectorField p X 6) := rfl

@[simp, grind =] theorem delayedInjectionVectorField_apply_zero (p : FullParams)
    (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X 0 = fullVectorField p X 0 := rfl
@[simp, grind =] theorem delayedInjectionVectorField_apply_one (p : FullParams)
    (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X 1 = fullVectorField p X 1 := rfl
@[simp, grind =] theorem delayedInjectionVectorField_apply_two (p : FullParams)
    (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X 2 = fullVectorField p X 2 := rfl
@[simp, grind =] theorem delayedInjectionVectorField_apply_three (p : FullParams)
    (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X 3 =
      fullVectorField p X 3 + V₁₀ * gaussianKernel τ₁ σ₁ t := rfl
@[simp, grind =] theorem delayedInjectionVectorField_apply_four (p : FullParams)
    (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X 4 =
      fullVectorField p X 4 + V₂₀ * gaussianKernel τ₂ σ₂ t := rfl
@[simp, grind =] theorem delayedInjectionVectorField_apply_five (p : FullParams)
    (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X 5 = fullVectorField p X 5 := rfl
@[simp, grind =] theorem delayedInjectionVectorField_apply_six (p : FullParams)
    (V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p V₁₀ V₂₀ τ₁ τ₂ σ₁ σ₂ t X 6 = fullVectorField p X 6 := rfl

/-- When both delayed injection doses $V_{1_0}$ and $V_{2_0}$ are zero, the delayed-injection
vector field reduces identically to `fullVectorField`. -/
@[simp, grind =] theorem delayedInjectionVectorField_zero_doses (p : FullParams)
    (τ₁ τ₂ σ₁ σ₂ t : ℝ) (X : Fin 7 → ℝ) :
    delayedInjectionVectorField p 0 0 τ₁ τ₂ σ₁ σ₂ t X = fullVectorField p X := by
  ext i; fin_cases i <;> simp

/-! ### Section 3: Non-Dimensionalization, QSSA Molecular Reduction, and 5D QSSA System -/

/-- Dimensionless parameter structure governing the 5-dimensional QSSA system for
$(y_u, y_1, y_2, x_1, x_2)$, with dimensionless viral infection rates $\beta_1, \beta_2$,
saturation constants $\kappa_1, \kappa_2$, infected cell lysis rates $a_1, a_2$, scaled viral
production rates $b_1, b_2$, viral clearance rates $\delta_1, \delta_2$, and molecular synergy
ratios $\theta_1, \theta_2$. -/
structure NondimParams where
  /-- Dimensionless VV infection rate $\beta_1$. -/
  β₁ : ℝ
  /-- Dimensionless VSV infection rate $\beta_2$. -/
  β₂ : ℝ
  /-- Dimensionless VV saturation ratio $\kappa_1 = K_1 / K$. -/
  κ₁ : ℝ
  /-- Dimensionless VSV saturation ratio $\kappa_2 = K_2 / K$. -/
  κ₂ : ℝ
  /-- Dimensionless VV-infected cell death rate $a_1 = l_1 t_0$. -/
  a₁ : ℝ
  /-- Dimensionless VSV-infected cell death rate $a_2 = l_2 t_0$. -/
  a₂ : ℝ
  /-- Dimensionless VV production rate $b_1$. -/
  b₁ : ℝ
  /-- Dimensionless VSV production rate $b_2$. -/
  b₂ : ℝ
  /-- Dimensionless VV clearance rate $\delta_1 = \gamma_1 t_0$. -/
  δ₁ : ℝ
  /-- Dimensionless VSV clearance rate $\delta_2 = \gamma_2 t_0$. -/
  δ₂ : ℝ
  /-- Dimensionless ratio $\theta_1$ of $\mathrm{IFN}$-$\alpha$ production to B18R inhibition. -/
  θ₁ : ℝ
  /-- Dimensionless ratio $\theta_2$ of molecular decay to B18R production and inhibition. -/
  θ₂ : ℝ

/-- Positivity predicate for dimensionless parameters: all cellular and viral kinetic parameters
and $\theta_2$ are strictly positive, and the synergy coupling parameter $\theta_1$ is
non-negative (allowing $\theta_1 = 0$ as the uncoupled limit and $\theta_1 > 0$ in the coupled
synergistic regime). -/
@[expose]
def NondimParams.IsPositive (p : NondimParams) : Prop :=
  0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.κ₁ ∧ 0 < p.κ₂ ∧ 0 < p.a₁ ∧ 0 < p.a₂ ∧ 0 < p.b₁ ∧ 0 < p.b₂ ∧
    0 < p.δ₁ ∧ 0 < p.δ₂ ∧ 0 ≤ p.θ₁ ∧ 0 < p.θ₂

/-- Definitional unfolding of `NondimParams.IsPositive`. -/
theorem NondimParams.isPositive_def (p : NondimParams) :
    p.IsPositive =
      (0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.κ₁ ∧ 0 < p.κ₂ ∧ 0 < p.a₁ ∧ 0 < p.a₂ ∧ 0 < p.b₁ ∧ 0 < p.b₂ ∧
        0 < p.δ₁ ∧ 0 < p.δ₂ ∧ 0 ≤ p.θ₁ ∧ 0 < p.θ₂) := rfl

/-- Characterization of `NondimParams.IsPositive`. -/
@[simp, grind =] theorem NondimParams.isPositive_iff (p : NondimParams) :
    p.IsPositive ↔
      0 < p.β₁ ∧ 0 < p.β₂ ∧ 0 < p.κ₁ ∧ 0 < p.κ₂ ∧ 0 < p.a₁ ∧ 0 < p.a₂ ∧ 0 < p.b₁ ∧ 0 < p.b₂ ∧
        0 < p.δ₁ ∧ 0 < p.δ₂ ∧ 0 ≤ p.θ₁ ∧ 0 < p.θ₂ := Iff.rfl

namespace NondimParams.IsPositive

variable {p : NondimParams}

theorem β₁_pos (h : p.IsPositive) : 0 < p.β₁ := h.1
theorem β₂_pos (h : p.IsPositive) : 0 < p.β₂ := h.2.1
theorem κ₁_pos (h : p.IsPositive) : 0 < p.κ₁ := h.2.2.1
theorem κ₂_pos (h : p.IsPositive) : 0 < p.κ₂ := h.2.2.2.1
theorem a₁_pos (h : p.IsPositive) : 0 < p.a₁ := h.2.2.2.2.1
theorem a₂_pos (h : p.IsPositive) : 0 < p.a₂ := h.2.2.2.2.2.1
theorem b₁_pos (h : p.IsPositive) : 0 < p.b₁ := h.2.2.2.2.2.2.1
theorem b₂_pos (h : p.IsPositive) : 0 < p.b₂ := h.2.2.2.2.2.2.2.1
theorem δ₁_pos (h : p.IsPositive) : 0 < p.δ₁ := h.2.2.2.2.2.2.2.2.1
theorem δ₂_pos (h : p.IsPositive) : 0 < p.δ₂ := h.2.2.2.2.2.2.2.2.2.1
theorem θ₁_nonneg (h : p.IsPositive) : 0 ≤ p.θ₁ := h.2.2.2.2.2.2.2.2.2.2.1
theorem θ₂_pos (h : p.IsPositive) : 0 < p.θ₂ := h.2.2.2.2.2.2.2.2.2.2.2

end NondimParams.IsPositive

/-- Strict positivity predicate for dimensionless parameters, requiring $\theta_1 > 0$ in addition
to `NondimParams.IsPositive`. -/
@[expose]
def NondimParams.IsStrictlyPositive (p : NondimParams) : Prop := p.IsPositive ∧ 0 < p.θ₁

/-- Definitional unfolding of `NondimParams.IsStrictlyPositive`. -/
theorem NondimParams.isStrictlyPositive_def (p : NondimParams) :
    p.IsStrictlyPositive = (p.IsPositive ∧ 0 < p.θ₁) := rfl

@[simp, grind =] theorem NondimParams.isStrictlyPositive_iff (p : NondimParams) :
    p.IsStrictlyPositive ↔ p.IsPositive ∧ 0 < p.θ₁ := Iff.rfl

theorem NondimParams.IsStrictlyPositive.isPositive {p : NondimParams}
    (h : p.IsStrictlyPositive) : p.IsPositive := h.1

theorem NondimParams.IsStrictlyPositive.θ₁_pos {p : NondimParams}
    (h : p.IsStrictlyPositive) : 0 < p.θ₁ := h.2

/-- Calibrated baseline dimensionless parameter values used for equilibrium and numerical
simulations of the VV-VSV QSSA system. -/
@[expose]
noncomputable def baselineNondimParams : NondimParams where
  β₁ := 0.017; β₂ := 0.035; κ₁ := 0.1389; κ₂ := 0.1389; a₁ := 0.0417; a₂ := 0.0521
  b₁ := 60; b₂ := 37.5; δ₁ := 0.0250; δ₂ := 0.0013; θ₁ := 2e-8; θ₂ := 5e-11

@[simp, grind =] theorem baselineNondimParams_β₁ : baselineNondimParams.β₁ = 0.017 := rfl
@[simp, grind =] theorem baselineNondimParams_β₂ : baselineNondimParams.β₂ = 0.035 := rfl
@[simp, grind =] theorem baselineNondimParams_κ₁ : baselineNondimParams.κ₁ = 0.1389 := rfl
@[simp, grind =] theorem baselineNondimParams_κ₂ : baselineNondimParams.κ₂ = 0.1389 := rfl
@[simp, grind =] theorem baselineNondimParams_a₁ : baselineNondimParams.a₁ = 0.0417 := rfl
@[simp, grind =] theorem baselineNondimParams_a₂ : baselineNondimParams.a₂ = 0.0521 := rfl
@[simp, grind =] theorem baselineNondimParams_b₁ : baselineNondimParams.b₁ = 60 := rfl
@[simp, grind =] theorem baselineNondimParams_b₂ : baselineNondimParams.b₂ = 37.5 := rfl
@[simp, grind =] theorem baselineNondimParams_δ₁ : baselineNondimParams.δ₁ = 0.0250 := rfl
@[simp, grind =] theorem baselineNondimParams_δ₂ : baselineNondimParams.δ₂ = 0.0013 := rfl
@[simp, grind =] theorem baselineNondimParams_θ₁ : baselineNondimParams.θ₁ = 2e-8 := rfl
@[simp, grind =] theorem baselineNondimParams_θ₂ : baselineNondimParams.θ₂ = 5e-11 := rfl

/-- Baseline dimensionless B18R degradation rate $\delta_3 = 0.1250$. -/
@[expose]
noncomputable def baselineDelta3 : ℝ := 0.1250

/-- Baseline dimensionless $\mathrm{IFN}$-$\alpha$ degradation rate $\delta_4 = 0.0013$. -/
@[expose]
noncomputable def baselineDelta4 : ℝ := 0.0013

/-- The calibrated baseline dimensionless parameters satisfy `NondimParams.IsPositive`. -/
theorem isPositive_baselineNondimParams : baselineNondimParams.IsPositive := by
  rw [NondimParams.isPositive_iff]; unfold baselineNondimParams; norm_num

/-- The calibrated baseline dimensionless parameter $\theta_1$ is strictly positive. -/
theorem theta1_pos_baselineNondimParams : 0 < baselineNondimParams.θ₁ := by
  unfold baselineNondimParams; norm_num

/-- The calibrated baseline dimensionless parameters satisfy `NondimParams.IsStrictlyPositive`. -/
theorem isStrictlyPositive_baselineNondimParams : baselineNondimParams.IsStrictlyPositive :=
  ⟨isPositive_baselineNondimParams, theta1_pos_baselineNondimParams⟩

/-- Characteristic tumor growth timescale $t_0 = 1 / \alpha$. -/
@[expose]
noncomputable def FullParams.t₀ (p : FullParams) : ℝ := 1 / p.α

/-- Dimensionless B18R production rate $\bar{a}_1 = \alpha_1 K t_0 / C_1^*$. -/
@[expose]
noncomputable def FullParams.aBar₁ (p : FullParams) (C₁Star : ℝ) : ℝ :=
  p.α₁ * p.K * p.t₀ / C₁Star

/-- Dimensionless B18R degradation rate $\delta_3 = \mu_1 t_0$. -/
@[expose]
noncomputable def FullParams.δ₃ (p : FullParams) : ℝ := p.μ₁ * p.t₀

/-- Dimensionless $\mathrm{IFN}$-$\alpha$ production rate $\bar{a}_2 = \alpha_2 K t_0 / C_2^*$. -/
@[expose]
noncomputable def FullParams.aBar₂ (p : FullParams) : ℝ := p.α₂ * p.K * p.t₀ / p.C₂Star

/-- Dimensionless $\mathrm{IFN}$-$\alpha$ degradation rate $\delta_4 = \mu_2 t_0$. -/
@[expose]
noncomputable def FullParams.δ₄ (p : FullParams) : ℝ := p.μ₂ * p.t₀

/-- Dimensionless B18R inhibition rate $\tilde{\lambda} = \lambda C_1^* t_0$. -/
@[expose]
noncomputable def FullParams.lamTilde (p : FullParams) (C₁Star : ℝ) : ℝ :=
  p.lam * C₁Star * p.t₀

/-- Non-dimensionalization map converting dimensional parameters `p : FullParams` and characteristic
concentration scales $V_1^*, V_2^*, C_1^*$ into dimensionless QSSA parameters `NondimParams`. -/
@[expose]
noncomputable def FullParams.toNondimParams (p : FullParams) (V₁Star V₂Star C₁Star : ℝ) :
    NondimParams where
  β₁ := p.β₁ * V₁Star * p.t₀ / p.K
  β₂ := p.β₂ * V₂Star * p.t₀ / p.K
  κ₁ := p.K₁ / p.K
  κ₂ := p.K₂ / p.K
  a₁ := p.l₁ * p.t₀
  a₂ := p.l₂ * p.t₀
  b₁ := p.b₁ * p.l₁ * p.K * p.t₀ / V₁Star
  b₂ := p.b₂ * p.l₂ * p.K * p.t₀ / V₂Star
  δ₁ := p.γ₁ * p.t₀
  δ₂ := p.γ₂ * p.t₀
  θ₁ := p.aBar₂ * p.δ₃ / (p.aBar₁ C₁Star * p.lamTilde C₁Star)
  θ₂ := p.δ₃ * p.δ₄ / (p.lamTilde C₁Star * p.aBar₁ C₁Star)

/-- If `p : FullParams` is positive and the characteristic viral and molecular scales
$V_1^*, V_2^*, C_1^*$ are strictly positive, then `p.toNondimParams V₁Star V₂Star C₁Star` is
strictly positive. -/
theorem FullParams.isStrictlyPositive_toNondimParams {p : FullParams} (hp : p.IsPositive)
    {V₁Star V₂Star C₁Star : ℝ} (hV₁ : 0 < V₁Star) (hV₂ : 0 < V₂Star) (hC₁ : 0 < C₁Star) :
    (p.toNondimParams V₁Star V₂Star C₁Star).IsStrictlyPositive := by
  rcases hp with ⟨hα, hK, hβ₁, hβ₂, hK₁, hK₂, hl₁, hl₂, hγ₁, hγ₂, hb₁, hb₂, hα₁, hμ₁, hα₂,
    hμ₂, hlam, hC₂⟩
  have ht₀ : 0 < p.t₀ := by unfold FullParams.t₀; positivity
  have haBar₁ : 0 < p.aBar₁ C₁Star := by unfold FullParams.aBar₁; positivity
  have hδ₃ : 0 < p.δ₃ := by unfold FullParams.δ₃; positivity
  have haBar₂ : 0 < p.aBar₂ := by unfold FullParams.aBar₂; positivity
  have hδ₄ : 0 < p.δ₄ := by unfold FullParams.δ₄; positivity
  have hlamTilde : 0 < p.lamTilde C₁Star := by unfold FullParams.lamTilde; positivity
  refine ⟨?_, ?_⟩
  · rw [NondimParams.isPositive_iff]; unfold FullParams.toNondimParams; dsimp only
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩
  · unfold FullParams.toNondimParams; dsimp only; positivity

/-- If `p : FullParams` is positive and $V_1^*, V_2^*, C_1^* > 0$, then
`p.toNondimParams V₁Star V₂Star C₁Star` satisfies `NondimParams.IsPositive`. -/
theorem FullParams.isPositive_toNondimParams {p : FullParams} (hp : p.IsPositive)
    {V₁Star V₂Star C₁Star : ℝ} (hV₁ : 0 < V₁Star) (hV₂ : 0 < V₂Star) (hC₁ : 0 < C₁Star) :
    (p.toNondimParams V₁Star V₂Star C₁Star).IsPositive :=
  (p.isStrictlyPositive_toNondimParams hp hV₁ hV₂ hC₁).isPositive

/-- Scale invariance of $\theta_1$: for $C_1^* \neq 0$ and $\alpha \neq 0$, the dimensionless
synergy parameter $\theta_1$ simplifies to $(\alpha_2 \mu_1) / (\alpha_1 \lambda C_2^*)$,
independent of $C_1^*$, $K$, and $\alpha$. -/
theorem FullParams.toNondimParams_θ₁_eq (p : FullParams) (V₁Star V₂Star : ℝ) {C₁Star : ℝ}
    (hα : p.α ≠ 0) (hK : p.K ≠ 0) (hC₁ : C₁Star ≠ 0) :
    (p.toNondimParams V₁Star V₂Star C₁Star).θ₁ =
      (p.α₂ * p.μ₁) / (p.α₁ * p.lam * p.C₂Star) := by
  unfold FullParams.toNondimParams FullParams.aBar₂ FullParams.δ₃ FullParams.aBar₁
    FullParams.lamTilde FullParams.t₀; dsimp only
  by_cases hC₂ : p.C₂Star = 0; · simp [hC₂]
  by_cases hα₁ : p.α₁ = 0; · simp [hα₁]
  by_cases hlam : p.lam = 0; · simp [hlam]
  field_simp

/-- Scale invariance of $\theta_2$: for $C_1^* \neq 0$ and $\alpha \neq 0$, the dimensionless
synergy parameter $\theta_2$ simplifies to $(\mu_1 \mu_2) / (\lambda \alpha_1 K)$, independent of
$C_1^*$ and $\alpha$. -/
theorem FullParams.toNondimParams_θ₂_eq (p : FullParams) (V₁Star V₂Star : ℝ) {C₁Star : ℝ}
    (hα : p.α ≠ 0) (hC₁ : C₁Star ≠ 0) :
    (p.toNondimParams V₁Star V₂Star C₁Star).θ₂ =
      (p.μ₁ * p.μ₂) / (p.lam * p.α₁ * p.K) := by
  unfold FullParams.toNondimParams FullParams.δ₃ FullParams.δ₄ FullParams.lamTilde
    FullParams.aBar₁ FullParams.t₀; dsimp only
  by_cases hK : p.K = 0; · simp [hK]
  by_cases hα₁ : p.α₁ = 0; · simp [hα₁]
  by_cases hlam : p.lam = 0; · simp [hlam]
  field_simp

/-- Quasi-steady-state dimensionless B18R concentration $z_1 = (\bar{a}_1 / \delta_3) y_1$. -/
@[expose]
noncomputable def qssaZ1 (aBar₁ δ₃ y₁ : ℝ) : ℝ := (aBar₁ / δ₃) * y₁

/-- Definitional unfolding of `qssaZ1`. -/
theorem qssaZ1_def (aBar₁ δ₃ y₁ : ℝ) : qssaZ1 aBar₁ δ₃ y₁ = (aBar₁ / δ₃) * y₁ := rfl

@[simp, grind =] theorem qssaZ1_zero (aBar₁ δ₃ : ℝ) : qssaZ1 aBar₁ δ₃ 0 = 0 := by simp [qssaZ1]

/-- Quasi-steady-state dimensionless $\mathrm{IFN}$-$\alpha$ concentration expressed directly in
terms of molecular production, degradation, and B18R neutralization rates:
$z_2 = \frac{\bar{a}_2}{\delta_4 + \tilde{\lambda} z_1} y_2$. -/
@[expose]
noncomputable def qssaZ2 (aBar₁ aBar₂ δ₃ δ₄ lamTilde y₁ y₂ : ℝ) : ℝ :=
  (aBar₂ / (δ₄ + lamTilde * qssaZ1 aBar₁ δ₃ y₁)) * y₂

/-- Definitional unfolding of `qssaZ2`. -/
theorem qssaZ2_def (aBar₁ aBar₂ δ₃ δ₄ lamTilde y₁ y₂ : ℝ) :
    qssaZ2 aBar₁ aBar₂ δ₃ δ₄ lamTilde y₁ y₂ =
      (aBar₂ / (δ₄ + lamTilde * qssaZ1 aBar₁ δ₃ y₁)) * y₂ := rfl

@[simp, grind =] theorem qssaZ2_zero_right (aBar₁ aBar₂ δ₃ δ₄ lamTilde y₁ : ℝ) :
    qssaZ2 aBar₁ aBar₂ δ₃ δ₄ lamTilde y₁ 0 = 0 := by simp [qssaZ2]

/-- Quasi-steady-state dimensionless $\mathrm{IFN}$-$\alpha$ concentration expressed in terms of
the consolidated synergy ratios $\theta_1$ and $\theta_2$:
$z_2 = \frac{\theta_1}{\theta_2 + y_1} y_2$. -/
@[expose]
noncomputable def qssaZ2Theta (θ₁ θ₂ y₁ y₂ : ℝ) : ℝ := (θ₁ / (θ₂ + y₁)) * y₂

/-- Definitional unfolding of `qssaZ2Theta`. -/
theorem qssaZ2Theta_def (θ₁ θ₂ y₁ y₂ : ℝ) :
    qssaZ2Theta θ₁ θ₂ y₁ y₂ = (θ₁ / (θ₂ + y₁)) * y₂ := rfl

@[simp, grind =] theorem qssaZ2Theta_zero_right (θ₁ θ₂ y₁ : ℝ) :
    qssaZ2Theta θ₁ θ₂ y₁ 0 = 0 := by simp [qssaZ2Theta]

/-- Exact algebraic equivalence of the two QSSA $\mathrm{IFN}$-$\alpha$ representations:
substituting $z_1 = (\bar{a}_1 / \delta_3) y_1$,
$\theta_1 = \bar{a}_2 \delta_3 / (\bar{a}_1 \tilde{\lambda})$, and
$\theta_2 = \delta_3 \delta_4 / (\tilde{\lambda} \bar{a}_1)$ transforms
`qssaZ2 aBar₁ aBar₂ δ₃ δ₄ lamTilde y₁ y₂` into `qssaZ2Theta θ₁ θ₂ y₁ y₂`. -/
theorem qssaZ2_eq_qssaZ2Theta {aBar₁ aBar₂ δ₃ δ₄ lamTilde θ₁ θ₂ : ℝ} (y₁ y₂ : ℝ)
    (ha₁ : aBar₁ ≠ 0) (hδ₃ : δ₃ ≠ 0) (hlam : lamTilde ≠ 0)
    (hθ₁ : θ₁ = aBar₂ * δ₃ / (aBar₁ * lamTilde))
    (hθ₂ : θ₂ = δ₃ * δ₄ / (lamTilde * aBar₁)) :
    qssaZ2 aBar₁ aBar₂ δ₃ δ₄ lamTilde y₁ y₂ = qssaZ2Theta θ₁ θ₂ y₁ y₂ := by
  unfold qssaZ2 qssaZ1 qssaZ2Theta; subst hθ₁ hθ₂
  have hfactor :
      δ₄ + lamTilde * (aBar₁ / δ₃ * y₁) =
        (lamTilde * aBar₁ / δ₃) * (δ₃ * δ₄ / (lamTilde * aBar₁) + y₁) := by field_simp
  have hnum : aBar₂ * δ₃ / (aBar₁ * lamTilde) = aBar₂ / (lamTilde * aBar₁ / δ₃) := by field_simp
  rw [hfactor, hnum, div_div]

/-- Effective dimensionless VSV infection rate under the quasi-steady-state approximation:
$\tilde{\beta}_2(y_1, y_2) = \frac{\beta_2}{1 + \left(\frac{\theta_1}{\theta_2 + y_1}\right) y_2}$.
-/
@[expose]
noncomputable def qssaEffectiveBeta2 (p : NondimParams) (y₁ y₂ : ℝ) : ℝ :=
  p.β₂ / (1 + (p.θ₁ / (p.θ₂ + y₁)) * y₂)

/-- Definitional unfolding of `qssaEffectiveBeta2`. -/
theorem qssaEffectiveBeta2_def (p : NondimParams) (y₁ y₂ : ℝ) :
    qssaEffectiveBeta2 p y₁ y₂ = p.β₂ / (1 + (p.θ₁ / (p.θ₂ + y₁)) * y₂) := rfl

/-- Connection between `qssaEffectiveBeta2` and `synergyBeta2`: the QSSA effective VSV infection
rate is `synergyBeta2` evaluated at unit dimensionless half-saturation and QSSA
$\mathrm{IFN}$-$\alpha$ concentration `qssaZ2Theta p.θ₁ p.θ₂ y₁ y₂`. -/
theorem qssaEffectiveBeta2_eq_synergyBeta2 (p : NondimParams) (y₁ y₂ : ℝ) :
    qssaEffectiveBeta2 p y₁ y₂ =
      synergyBeta2 p.β₂ 1 (qssaZ2Theta p.θ₁ p.θ₂ y₁ y₂) := by
  simp [qssaEffectiveBeta2, synergyBeta2, qssaZ2Theta]

/-- When there are no VSV-infected tumor cells ($y_2 = 0$), no $\mathrm{IFN}$-$\alpha$ is present in
quasi-steady state and the effective VSV infection rate equals $\beta_2$. -/
@[simp, grind =] theorem qssaEffectiveBeta2_zero_right (p : NondimParams) (y₁ : ℝ) :
    qssaEffectiveBeta2 p y₁ 0 = p.β₂ := by simp [qssaEffectiveBeta2]

/-- In the uncoupled limit $\theta_1 = 0$, the effective VSV infection rate is identically
$\beta_2$. -/
theorem qssaEffectiveBeta2_of_theta1_eq_zero (p : NondimParams) (y₁ y₂ : ℝ) (hθ₁ : p.θ₁ = 0) :
    qssaEffectiveBeta2 p y₁ y₂ = p.β₂ := by simp [qssaEffectiveBeta2, hθ₁]

/-- For positive dimensionless parameters and non-negative infected cell densities $y_1, y_2 \ge 0$,
the QSSA effective VSV infection rate is strictly positive. -/
theorem qssaEffectiveBeta2_pos {p : NondimParams} (hp : p.IsPositive) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    0 < qssaEffectiveBeta2 p y₁ y₂ := by
  unfold qssaEffectiveBeta2
  have := hp.β₂_pos; have := hp.θ₁_nonneg; have := hp.θ₂_pos; positivity

/-- For positive dimensionless parameters and non-negative infected cell densities $y_1, y_2 \ge 0$,
the QSSA effective VSV infection rate is bounded above by $\beta_2$. -/
theorem qssaEffectiveBeta2_le {p : NondimParams} (hp : p.IsPositive) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    qssaEffectiveBeta2 p y₁ y₂ ≤ p.β₂ := by
  unfold qssaEffectiveBeta2
  have hβ₂ : 0 ≤ p.β₂ := le_of_lt hp.β₂_pos
  have hθ₁ : 0 ≤ p.θ₁ := hp.θ₁_nonneg
  have hθ₂ : 0 < p.θ₂ := hp.θ₂_pos
  have h1 : 1 ≤ 1 + (p.θ₁ / (p.θ₂ + y₁)) * y₂ := by
    have : 0 ≤ (p.θ₁ / (p.θ₂ + y₁)) * y₂ := by positivity
    linarith
  exact div_le_self hβ₂ h1

/-- Ping-pong synergy mechanism: for strictly positive dimensionless parameters and positive
VSV-infected cell density $y_2 > 0$, the QSSA effective VSV infection rate is strictly increasing
with respect to VV-infected cell density $y_1$ on $[0, \infty)$, because VV-infected cells secrete
B18R protein that neutralizes $\mathrm{IFN}$-$\alpha$. -/
theorem strictMonoOn_qssaEffectiveBeta2_y1 {p : NondimParams} (hp : p.IsStrictlyPositive)
    {y₂ : ℝ} (hy₂ : 0 < y₂) :
    StrictMonoOn (fun y₁ => qssaEffectiveBeta2 p y₁ y₂) (Set.Ici 0) := by
  intro a ha b hb hab; unfold qssaEffectiveBeta2
  have ha0 : 0 ≤ a := ha; have hb0 : 0 ≤ b := hb
  have hβ₂ : 0 < p.β₂ := hp.isPositive.β₂_pos
  have hθ₁ : 0 < p.θ₁ := hp.θ₁_pos
  have hθ₂ : 0 < p.θ₂ := hp.isPositive.θ₂_pos
  have hθ₂a : 0 < p.θ₂ + a := by linarith
  have hdiv : p.θ₁ / (p.θ₂ + b) < p.θ₁ / (p.θ₂ + a) :=
    div_lt_div_of_pos_left hθ₁ hθ₂a (by linarith)
  have hmul : (p.θ₁ / (p.θ₂ + b)) * y₂ < (p.θ₁ / (p.θ₂ + a)) * y₂ :=
    mul_lt_mul_of_pos_right hdiv hy₂
  have hden_b : 0 < 1 + (p.θ₁ / (p.θ₂ + b)) * y₂ := by positivity
  exact div_lt_div_of_pos_left hβ₂ hden_b (by linarith)

/-- Antiviral $\mathrm{IFN}$-$\alpha$ feedback: for strictly positive dimensionless parameters and
non-negative VV-infected cell density $y_1 \ge 0$, the QSSA effective VSV infection rate is
strictly decreasing with respect to VSV-infected cell density $y_2$ on $[0, \infty)$. -/
theorem strictAntiOn_qssaEffectiveBeta2_y2 {p : NondimParams} (hp : p.IsStrictlyPositive)
    {y₁ : ℝ} (hy₁ : 0 ≤ y₁) :
    StrictAntiOn (fun y₂ => qssaEffectiveBeta2 p y₁ y₂) (Set.Ici 0) := by
  intro a ha b _ hab; unfold qssaEffectiveBeta2
  have ha0 : 0 ≤ a := ha
  have hβ₂ : 0 < p.β₂ := hp.isPositive.β₂_pos
  have hθ₁ : 0 < p.θ₁ := hp.θ₁_pos
  have hθ₂ : 0 < p.θ₂ := hp.isPositive.θ₂_pos
  have hcoef : 0 < p.θ₁ / (p.θ₂ + y₁) := by positivity
  have hmul : (p.θ₁ / (p.θ₂ + y₁)) * a < (p.θ₁ / (p.θ₂ + y₁)) * b :=
    mul_lt_mul_of_pos_left hab hcoef
  have hden_a : 0 < 1 + (p.θ₁ / (p.θ₂ + y₁)) * a := by positivity
  exact div_lt_div_of_pos_left hβ₂ hden_a (by linarith)

/-- Constructor for a 5-dimensional dimensionless state vector
$(y_u, y_1, y_2, x_1, x_2) \in \mathbb{R}^5$. -/
@[expose]
def mkQssaState (yu y₁ y₂ x₁ x₂ : ℝ) : Fin 5 → ℝ := ![yu, y₁, y₂, x₁, x₂]

/-- Definitional unfolding of `mkQssaState`. -/
theorem mkQssaState_def (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ = ![yu, y₁, y₂, x₁, x₂] := rfl

@[simp, grind =] theorem mkQssaState_zero (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ 0 = yu := rfl
@[simp, grind =] theorem mkQssaState_one (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ 1 = y₁ := rfl
@[simp, grind =] theorem mkQssaState_two (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ 2 = y₂ := rfl
@[simp, grind =] theorem mkQssaState_three (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ 3 = x₁ := rfl
@[simp, grind =] theorem mkQssaState_four (yu y₁ y₂ x₁ x₂ : ℝ) :
    mkQssaState yu y₁ y₂ x₁ x₂ 4 = x₂ := rfl

/-- Total dimensionless tumor density $y_u + y_1 + y_2$ in the 5-dimensional QSSA system. -/
@[expose]
def totalDimensionlessTumor (Y : Fin 5 → ℝ) : ℝ := Y 0 + Y 1 + Y 2

/-- Definitional unfolding of `totalDimensionlessTumor`. -/
theorem totalDimensionlessTumor_def (Y : Fin 5 → ℝ) :
    totalDimensionlessTumor Y = Y 0 + Y 1 + Y 2 := rfl

@[simp, grind =] theorem totalDimensionlessTumor_mkQssaState (yu y₁ y₂ x₁ x₂ : ℝ) :
    totalDimensionlessTumor (mkQssaState yu y₁ y₂ x₁ x₂) = yu + y₁ + y₂ := rfl

/-- Right-hand side vector field of the 5-dimensional dimensionless QSSA ODE system governing
$(y_u, y_1, y_2, x_1, x_2)$. -/
@[expose]
noncomputable def qssaVectorField (p : NondimParams) (Y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  mkQssaState
    (Y 0 * (1 - Y 0 - Y 1 - Y 2) -
      p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) -
      (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2))
    (p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) - p.a₁ * Y 1)
    ((p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) -
      p.a₂ * Y 2)
    (p.b₁ * Y 1 - p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) - p.δ₁ * Y 3)
    (p.b₂ * Y 2 -
      (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) -
      p.δ₂ * Y 4)

/-- Definitional unfolding of `qssaVectorField`. -/
theorem qssaVectorField_def (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaVectorField p Y =
      mkQssaState
        (Y 0 * (1 - Y 0 - Y 1 - Y 2) -
          p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) -
          (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2))
        (p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) - p.a₁ * Y 1)
        ((p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) -
          p.a₂ * Y 2)
        (p.b₁ * Y 1 - p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) - p.δ₁ * Y 3)
        (p.b₂ * Y 2 -
          (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) -
          p.δ₂ * Y 4) := rfl

@[simp, grind =] theorem qssaVectorField_apply_zero (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaVectorField p Y 0 =
      Y 0 * (1 - Y 0 - Y 1 - Y 2) -
        p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) -
        (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) := rfl
@[simp, grind =] theorem qssaVectorField_apply_one (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaVectorField p Y 1 =
      p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) - p.a₁ * Y 1 := rfl
@[simp, grind =] theorem qssaVectorField_apply_two (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaVectorField p Y 2 =
      (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) -
        p.a₂ * Y 2 := rfl
@[simp, grind =] theorem qssaVectorField_apply_three (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaVectorField p Y 3 =
      p.b₁ * Y 1 - p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) - p.δ₁ * Y 3 := rfl
@[simp, grind =] theorem qssaVectorField_apply_four (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaVectorField p Y 4 =
      p.b₂ * Y 2 -
        (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2) -
        p.δ₂ * Y 4 := rfl

/-- The origin $(0, 0, 0, 0, 0)$ is an equilibrium state of the 5-dimensional QSSA system. -/
@[simp, grind =] theorem qssaVectorField_zero (p : NondimParams) :
    qssaVectorField p 0 = 0 := by ext i; fin_cases i <;> simp

/-- The tumor-dominant virus-free state $(1, 0, 0, 0, 0)$ is an equilibrium state of the
5-dimensional QSSA system. -/
@[simp, grind =] theorem qssaVectorField_tumorDominant (p : NondimParams) :
    qssaVectorField p (mkQssaState 1 0 0 0 0) = 0 := by ext i; fin_cases i <;> simp

/-- Total dimensionless tumor balance identity for the 5-dimensional QSSA system: the sum of the
first three components of `qssaVectorField` equals logistic growth minus infected cell lysis. -/
theorem qssaVectorField_totalTumor_add (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaVectorField p Y 0 + qssaVectorField p Y 1 + qssaVectorField p Y 2 =
      Y 0 * (1 - Y 0 - Y 1 - Y 2) - p.a₁ * Y 1 - p.a₂ * Y 2 := by
  simp only [qssaVectorField_apply_zero, qssaVectorField_apply_one, qssaVectorField_apply_two]; ring

/-- Reconstruction of a 7-dimensional dimensional state vector from a 5-dimensional dimensionless
QSSA state $Y = (y_u, y_1, y_2, x_1, x_2)$ via the scaling $T_u = y_u K$, $T_1 = y_1 K$,
$T_2 = y_2 K$, $V_1 = x_1 V_1^*$, $V_2 = x_2 V_2^*$, $C_1 = z_1 C_1^*$, and
$C_2 = z_2 C_2^*$. -/
@[expose]
noncomputable def reconstructFullState (p : FullParams) (V₁Star V₂Star C₁Star : ℝ)
    (Y : Fin 5 → ℝ) : Fin 7 → ℝ :=
  mkFullState (Y 0 * p.K) (Y 1 * p.K) (Y 2 * p.K) (Y 3 * V₁Star) (Y 4 * V₂Star)
    (qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1) * C₁Star)
    (qssaZ2 (p.aBar₁ C₁Star) p.aBar₂ p.δ₃ p.δ₄ (p.lamTilde C₁Star) (Y 1) (Y 2) * p.C₂Star)

/-- Under the non-dimensionalization scaling and QSSA molecular closure, the dimensional
$\mathrm{IFN}$-$\alpha$-modulated VSV infection rate multiplied by $V_2^* t_0 / K$ equals the
dimensionless QSSA effective infection rate `qssaEffectiveBeta2`. -/
theorem synergyBeta2_reconstructFullState (p : FullParams) (hp : p.IsPositive)
    {V₁Star V₂Star C₁Star : ℝ} (hC₁ : 0 < C₁Star) (Y : Fin 5 → ℝ) :
    synergyBeta2 p.β₂ p.C₂Star (reconstructFullState p V₁Star V₂Star C₁Star Y 6) *
        (V₂Star * p.t₀ / p.K) =
      qssaEffectiveBeta2 (p.toNondimParams V₁Star V₂Star C₁Star) (Y 1) (Y 2) := by
  have hα : p.α ≠ 0 := hp.α_ne_zero
  have hK : p.K ≠ 0 := hp.K_ne_zero
  have hC₂ : p.C₂Star ≠ 0 := hp.C₂Star_ne_zero
  have ht₀ : p.t₀ ≠ 0 := by unfold FullParams.t₀; positivity
  have haBar₁ : p.aBar₁ C₁Star ≠ 0 := by unfold FullParams.aBar₁; have := hp.α₁_pos; positivity
  have hδ₃ : p.δ₃ ≠ 0 := by unfold FullParams.δ₃; have := hp.μ₁_pos; positivity
  have hlamTilde : p.lamTilde C₁Star ≠ 0 := by
    unfold FullParams.lamTilde; have := hp.lam_pos; positivity
  have hq :
      qssaZ2 (p.aBar₁ C₁Star) p.aBar₂ p.δ₃ p.δ₄ (p.lamTilde C₁Star) (Y 1) (Y 2) =
        qssaZ2Theta (p.toNondimParams V₁Star V₂Star C₁Star).θ₁
          (p.toNondimParams V₁Star V₂Star C₁Star).θ₂ (Y 1) (Y 2) :=
    qssaZ2_eq_qssaZ2Theta (Y 1) (Y 2) haBar₁ hδ₃ hlamTilde rfl rfl
  simp only [reconstructFullState, mkFullState_six, hq, synergyBeta2, qssaZ2Theta,
    qssaEffectiveBeta2]
  rw [mul_div_cancel_right₀ _ hC₂]; unfold FullParams.toNondimParams; dsimp only; ring

/-- Exact QSSA scaling correspondence between the 7-dimensional model `fullVectorField` and the
5-dimensional dimensionless QSSA model `qssaVectorField`:
1. The molecular B18R and $\mathrm{IFN}$-$\alpha$ components (indices 5 and 6) of `fullVectorField`
   vanish identically on the reconstructed QSSA state.
2. The rescaled tumor compartment derivatives (indices 0, 1, and 2) of `fullVectorField` agree
   with `qssaVectorField` for arbitrary positive characteristic scales $V_1^*, V_2^*, C_1^*$.
3. When the viral concentration scales match the carrying capacity scale ($V_1^* = K$ and
   $V_2^* = K$), all five rescaled cellular and viral derivatives (indices 0 through 4) of
   `fullVectorField` coincide identically with `qssaVectorField`. -/
theorem qssaVectorField_of_fullVectorField_scaling (p : FullParams) (hp : p.IsPositive)
    {V₁Star V₂Star C₁Star : ℝ} (hC₁ : 0 < C₁Star) (Y : Fin 5 → ℝ)
    (hden₂ : (p.toNondimParams V₁Star V₂Star C₁Star).θ₂ + Y 1 ≠ 0) :
    let X := reconstructFullState p V₁Star V₂Star C₁Star Y
    let q := p.toNondimParams V₁Star V₂Star C₁Star
    fullVectorField p X 5 = 0 ∧
      fullVectorField p X 6 = 0 ∧
      (1 / (p.α * p.K)) * fullVectorField p X 0 = qssaVectorField q Y 0 ∧
      (1 / (p.α * p.K)) * fullVectorField p X 1 = qssaVectorField q Y 1 ∧
      (1 / (p.α * p.K)) * fullVectorField p X 2 = qssaVectorField q Y 2 ∧
      (V₁Star = p.K → (1 / (p.α * V₁Star)) * fullVectorField p X 3 = qssaVectorField q Y 3) ∧
      (V₂Star = p.K → (1 / (p.α * V₂Star)) * fullVectorField p X 4 = qssaVectorField q Y 4) := by
  intro X q
  have hα : p.α ≠ 0 := hp.α_ne_zero
  have hK : p.K ≠ 0 := hp.K_ne_zero
  have hC₂ : p.C₂Star ≠ 0 := hp.C₂Star_ne_zero
  have hC₁_ne : C₁Star ≠ 0 := ne_of_gt hC₁
  have hμ₁ : p.μ₁ ≠ 0 := ne_of_gt hp.μ₁_pos
  have hα₁ : p.α₁ ≠ 0 := ne_of_gt hp.α₁_pos
  have hlam : p.lam ≠ 0 := ne_of_gt hp.lam_pos
  have ht₀ : p.t₀ ≠ 0 := by unfold FullParams.t₀; positivity
  have haBar₁ : p.aBar₁ C₁Star ≠ 0 := by unfold FullParams.aBar₁; have := hp.α₁_pos; positivity
  have hδ₃ : p.δ₃ ≠ 0 := by unfold FullParams.δ₃; have := hp.μ₁_pos; positivity
  have hlamTilde : p.lamTilde C₁Star ≠ 0 := by
    unfold FullParams.lamTilde; have := hp.lam_pos; positivity
  have hsyn := synergyBeta2_reconstructFullState p hp hC₁ (V₁Star := V₁Star) (V₂Star := V₂Star) Y
  have hX0 : X 0 = Y 0 * p.K := rfl
  have hX1 : X 1 = Y 1 * p.K := rfl
  have hX2 : X 2 = Y 2 * p.K := rfl
  have hX3 : X 3 = Y 3 * V₁Star := rfl
  have hX4 : X 4 = Y 4 * V₂Star := rfl
  have hqβ : q.β₂ / (1 + (q.θ₁ / (q.θ₂ + Y 1)) * Y 2) = qssaEffectiveBeta2 q (Y 1) (Y 2) := rfl
  have h5 : fullVectorField p X 5 = 0 := by
    simp only [X, reconstructFullState, fullVectorField_apply_five, mkFullState_one,
      mkFullState_five, qssaZ1, FullParams.aBar₁, FullParams.δ₃, FullParams.t₀]
    field_simp; ring
  have h6 : fullVectorField p X 6 = 0 := by
    have hden_z2 : p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1) ≠ 0 := by
      have hfactor :
          p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1) =
            (p.lamTilde C₁Star * p.aBar₁ C₁Star / p.δ₃) * (q.θ₂ + Y 1) := by
        unfold q FullParams.toNondimParams qssaZ1; dsimp only; field_simp
      rw [hfactor]; exact mul_ne_zero (div_ne_zero (mul_ne_zero hlamTilde haBar₁) hδ₃) hden₂
    simp only [X, reconstructFullState, fullVectorField_apply_six, mkFullState_two,
      mkFullState_five, mkFullState_six, qssaZ2]
    have hcoeff :
        p.μ₂ + p.lam * (qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1) * C₁Star) =
          p.α * (p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1)) := by
      unfold FullParams.δ₄ FullParams.lamTilde FullParams.t₀; field_simp
    have ha2 : p.aBar₂ * p.C₂Star = p.α₂ * p.K / p.α := by
      unfold FullParams.aBar₂ FullParams.t₀; field_simp
    calc
      p.α₂ * (Y 2 * p.K) -
          p.μ₂ * (p.aBar₂ / (p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1)) *
            Y 2 * p.C₂Star) -
          p.lam * (qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1) * C₁Star) *
            (p.aBar₂ / (p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1)) *
              Y 2 * p.C₂Star)
        = p.α₂ * (Y 2 * p.K) -
            (p.μ₂ + p.lam * (qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1) * C₁Star)) *
              ((p.aBar₂ * p.C₂Star) /
                (p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1)) * Y 2) := by ring
      _ = p.α₂ * (Y 2 * p.K) -
            p.α * (p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1)) *
              ((p.α₂ * p.K / p.α) /
                (p.δ₄ + p.lamTilde C₁Star * qssaZ1 (p.aBar₁ C₁Star) p.δ₃ (Y 1)) * Y 2) := by
          rw [hcoeff, ha2]
      _ = 0 := by field_simp [hden_z2]; ring
  have hdenom₁ : p.K₁ + (Y 0 * p.K + Y 1 * p.K + Y 2 * p.K) = p.K * (q.κ₁ + Y 0 + Y 1 + Y 2) := by
    unfold q FullParams.toNondimParams; dsimp only; field_simp; ring
  have hdenom₂ : p.K₂ + (Y 0 * p.K + Y 1 * p.K + Y 2 * p.K) = p.K * (q.κ₂ + Y 0 + Y 1 + Y 2) := by
    unfold q FullParams.toNondimParams; dsimp only; field_simp; ring
  have hvv :
      (1 / (p.α * p.K)) *
          (p.β₁ * (Y 0 * p.K * (Y 3 * V₁Star)) / (p.K₁ + Y 0 * p.K + Y 1 * p.K + Y 2 * p.K)) =
        q.β₁ * (Y 0 * Y 3) / (q.κ₁ + Y 0 + Y 1 + Y 2) := by
    have hd : p.K₁ + Y 0 * p.K + Y 1 * p.K + Y 2 * p.K = p.K * (q.κ₁ + Y 0 + Y 1 + Y 2) := by
      linarith [hdenom₁]
    rw [hd]; unfold q FullParams.toNondimParams FullParams.t₀; dsimp only; field_simp
  have hvsv :
      (1 / (p.α * p.K)) *
          (synergyBeta2 p.β₂ p.C₂Star (X 6) * (Y 0 * p.K * (Y 4 * V₂Star)) /
            (p.K₂ + Y 0 * p.K + Y 1 * p.K + Y 2 * p.K)) =
        qssaEffectiveBeta2 q (Y 1) (Y 2) * (Y 0 * Y 4) / (q.κ₂ + Y 0 + Y 1 + Y 2) := by
    have hd : p.K₂ + Y 0 * p.K + Y 1 * p.K + Y 2 * p.K = p.K * (q.κ₂ + Y 0 + Y 1 + Y 2) := by
      linarith [hdenom₂]
    change (1 / (p.α * p.K)) *
        (synergyBeta2 p.β₂ p.C₂Star (reconstructFullState p V₁Star V₂Star C₁Star Y 6) *
          (Y 0 * p.K * (Y 4 * V₂Star)) / (p.K₂ + Y 0 * p.K + Y 1 * p.K + Y 2 * p.K)) =
      qssaEffectiveBeta2 q (Y 1) (Y 2) * (Y 0 * Y 4) / (q.κ₂ + Y 0 + Y 1 + Y 2)
    rw [hd, ← hsyn]; unfold FullParams.t₀; field_simp
  have h0 : (1 / (p.α * p.K)) * fullVectorField p X 0 = qssaVectorField q Y 0 := by
    simp only [fullVectorField_apply_zero, qssaVectorField_apply_zero, hX0, hX1, hX2, hX3, hX4, hqβ]
    rw [mul_sub, mul_sub, hvv, hvsv]; congr 2; field_simp; ring
  have h1 : (1 / (p.α * p.K)) * fullVectorField p X 1 = qssaVectorField q Y 1 := by
    simp only [fullVectorField_apply_one, qssaVectorField_apply_one, hX0, hX1, hX2, hX3]
    rw [mul_sub, hvv]; congr 1; unfold q FullParams.toNondimParams FullParams.t₀; dsimp only
    field_simp
  have h2 : (1 / (p.α * p.K)) * fullVectorField p X 2 = qssaVectorField q Y 2 := by
    simp only [fullVectorField_apply_two, qssaVectorField_apply_two, hX0, hX1, hX2, hX4, hqβ]
    rw [mul_sub, hvsv]; congr 1; unfold q FullParams.toNondimParams FullParams.t₀; dsimp only
    field_simp
  have h3 : V₁Star = p.K →
      (1 / (p.α * V₁Star)) * fullVectorField p X 3 = qssaVectorField q Y 3 := by
    intro hV₁
    have hscale : 1 / (p.α * V₁Star) = 1 / (p.α * p.K) := by rw [hV₁]
    rw [hscale]
    simp only [fullVectorField_apply_three, qssaVectorField_apply_three, hX0, hX1, hX2, hX3]
    rw [mul_sub, mul_sub, hvv]; congr 1
    · congr 1; unfold q FullParams.toNondimParams FullParams.t₀; dsimp only; rw [hV₁]; field_simp
    · unfold q FullParams.toNondimParams FullParams.t₀; dsimp only; rw [hV₁]; field_simp
  have h4 : V₂Star = p.K →
      (1 / (p.α * V₂Star)) * fullVectorField p X 4 = qssaVectorField q Y 4 := by
    intro hV₂
    have hscale : 1 / (p.α * V₂Star) = 1 / (p.α * p.K) := by rw [hV₂]
    rw [hscale]
    simp only [fullVectorField_apply_four, qssaVectorField_apply_four, hX0, hX1, hX2, hX4, hqβ]
    rw [mul_sub, mul_sub, hvsv]; congr 1
    · congr 1; unfold q FullParams.toNondimParams FullParams.t₀; dsimp only; rw [hV₂]; field_simp
    · unfold q FullParams.toNondimParams FullParams.t₀; dsimp only; rw [hV₂]; field_simp
  exact ⟨h5, h6, h0, h1, h2, h3, h4⟩

/-- Concrete disproof of the Appendix C.1 claim (`Main_file.tex:1155, 1175`) that $V_1^*$ and
$V_2^*$ can be chosen arbitrarily or set to $1$: on `ht29FullParams` with $V_1^* = V_2^* = C_1^*
= 1$ and $Y = (1, 0, 0, 1, 1)$, both rescaled viral vector-field components (indices 3 and 4) of
`fullVectorField` fail to match `qssaVectorField` because $V_i^* = 1 \neq K = 200$. -/
theorem fullVectorField_scaling_ne_qssaVectorField_of_V1Star_eq_one :
    let Y := mkQssaState 1 0 0 1 1
    let X := reconstructFullState ht29FullParams 1 1 1 Y
    let q := ht29FullParams.toNondimParams 1 1 1
    (1 / (ht29FullParams.α * 1)) * fullVectorField ht29FullParams X 3 ≠ qssaVectorField q Y 3 ∧
      (1 / (ht29FullParams.α * 1)) * fullVectorField ht29FullParams X 4 ≠
        qssaVectorField q Y 4 := by
  intro Y X q
  simp only [Y, X, q, reconstructFullState, FullParams.toNondimParams, FullParams.t₀,
    FullParams.aBar₁, FullParams.aBar₂, FullParams.δ₃, FullParams.δ₄, FullParams.lamTilde,
    ht29FullParams, fullVectorField_apply_three, fullVectorField_apply_four,
    qssaVectorField_apply_three, qssaVectorField_apply_four, qssaZ1, qssaZ2,
    synergyBeta2, mkFullState_zero, mkFullState_one, mkFullState_two, mkFullState_three,
    mkFullState_four, mkFullState_six, mkQssaState_zero, mkQssaState_one, mkQssaState_two,
    mkQssaState_three, mkQssaState_four]
  norm_num

/-- Concrete disproof of the printed formula $\theta_1 = \alpha_2 \delta_3 / (\alpha_1 \lambda)$ in
Table 10 (`Main_file.tex:1149`) and Appendix C.1
(`Main_file.tex:1177`): on `ht29FullParams` with $V_1^* = V_2^* = K$ and $C_1^* = 1$, the exact
non-dimensionalization yields $\theta_1 = 4 \times 10^{-5}$ whereas the printed formula yields
$0.1$ (missing the factor $C_2^* = 1000$ and the $K t_0$ ratio). -/
theorem toNondimParams_θ₁_ne_printed_ht29 :
    (ht29FullParams.toNondimParams ht29FullParams.K ht29FullParams.K 1).θ₁ ≠
      ht29FullParams.α₂ * ht29FullParams.δ₃ / (ht29FullParams.α₁ * ht29FullParams.lam) := by
  simp only [FullParams.toNondimParams, FullParams.t₀, FullParams.aBar₁, FullParams.aBar₂,
    FullParams.δ₃, FullParams.lamTilde, ht29FullParams]
  norm_num

/-- Concrete disproof of the printed formula $\theta_2 = \delta_3 \delta_4 / (\lambda \alpha_1)$ in
Table 10 (`Main_file.tex:1150`) and Appendix C.1
(`Main_file.tex:1177`): on `ht29FullParams` with $V_1^* = V_2^* = K$ and $C_1^* = 1$, the exact
non-dimensionalization yields $\theta_2 = 2 \times 10^{-6}$ whereas the printed formula yields
$0.0025$ (missing the factor $K = 200$ and $t_0$). -/
theorem toNondimParams_θ₂_ne_printed_ht29 :
    (ht29FullParams.toNondimParams ht29FullParams.K ht29FullParams.K 1).θ₂ ≠
      ht29FullParams.δ₃ * ht29FullParams.δ₄ / (ht29FullParams.lam * ht29FullParams.α₁) := by
  simp only [FullParams.toNondimParams, FullParams.t₀, FullParams.aBar₁, FullParams.δ₃,
    FullParams.δ₄, FullParams.lamTilde, ht29FullParams]
  norm_num

end Papers.arxiv_2601_10405

end

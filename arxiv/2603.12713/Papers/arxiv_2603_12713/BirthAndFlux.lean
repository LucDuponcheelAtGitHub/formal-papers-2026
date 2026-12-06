module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12713.Feedback
public import Papers.arxiv_2603_12713.DamageSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlocal Birth Operators, Mass Identities, and Boundary Flux Cancellation

Formalization of deterministic damage-inheritance kernels, the nonlocal push-forward birth
operators $\mathcal{B}_P$ and $\mathcal{B}_W$, the kernel mass identities (`app:kernel_mass`), and
vanishing of the transport boundary flux via $C^1$ spatial cutoffs (`app:boundary_flux`) for
`arXiv:2603.12713`, inside `namespace Papers.arxiv_2603_12713`.

## Main declarations

* `InheritanceKernel`, `IsBalancedInheritance`, `symmInheritanceKernel`: deterministic daughter
  damage-inheritance fractions $(\alpha_i, \beta_i, \gamma_i) \in (0, 1)$ satisfying conservation
  at division ($\alpha_1 + \alpha_2 = \beta_1 + \beta_2 = \gamma_1 + \gamma_2 = 1$), with the
  symmetric $1/2$ witness from `tab:params`.
* `birthP`, `birthW`, `birthP_ae_eq`, `birthW_ae_eq`, `isNonnegDensity_birthP`,
  `isNonnegDensity_birthW`, `norm_birthP_le`, `norm_birthW_le`, `norm_birthP_sub_le`,
  `norm_birthW_sub_le`, `continuousOn_birthP`, `continuousOn_birthW`: nonlocal birth operators on
  $L^1([0, \infty))$, pointwise a.e. formulas, cone invariance, $L^1$ norm/Lipschitz bounds, and
  continuity on nonnegative compartment pairs.
* `cov_identity_integral`, `totalMass_birthP`, `totalMass_birthP_eq_sub`, `totalMass_birthW`,
  `totalMass_birthW_eq_sub`, `totalMass_birthP_add_birthW`: change-of-variables and birth-operator
  total-mass identities (`lem:cov_identity`, `lem:birth_mass`), together with exact evaluation on
  `refHillCoeffs`, `symmInheritanceKernel`, and `unitIntervalDensity`.
* `cutoffRamp`, `cutoffRampDeriv`, `contDiff_cutoffRamp`, `abs_deriv_cutoffRamp_le`,
  `tendsto_cutoffRamp_atTop`, `tendsto_deriv_cutoffRamp_atTop`,
  `tendsto_transport_cutoff_flux_zero`, `IsWeakTransportSol`,
  `tendsto_integrated_transport_flux_zero`, `weakTransport_mass_balance`,
  `isWeakTransportSol_charShift_unitIntervalDensity`: explicit cubic Hermite $C^1$ cutoff family,
  dominated-convergence boundary flux cancellation (`lem:boundary_flux`), mass balance for weak
  transport solutions with homogeneous inflow, and a concrete nontrivial shifted-transport witness.

## Source correspondence

* `subsec:state_processes` (`eq:inherit_cons`, `tab:params`): `InheritanceKernel`,
  `IsBalancedInheritance`, `symmInheritanceKernel`.
* `subsec:state_processes` (`eq:birth_ops`): `birthP`, `birthW`, `birthP_ae_eq`, `birthW_ae_eq`.
* `app:kernel_mass` (`lem:cov_identity`, `app:eq:cov`): `cov_identity_integral`.
* `app:kernel_mass` (`lem:birth_mass`, `app:eq:BP_mass`, `app:eq:BW_mass`, `app:eq:BPBW_sum`):
  `totalMass_birthP`, `totalMass_birthP_eq_sub`, `totalMass_birthW`, `totalMass_birthW_eq_sub`,
  `totalMass_birthP_add_birthW`.
* `app:boundary_flux` (`lem:boundary_flux`, `app:eq:flux_zero`): `cutoffRamp`,
  `tendsto_transport_cutoff_flux_zero`, `IsWeakTransportSol`,
  `tendsto_integrated_transport_flux_zero`, `weakTransport_mass_balance`.
-/

public section

namespace Papers.arxiv_2603_12713

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ### Deterministic Inheritance Fractions -/

/-- Six deterministic damage-inheritance fractions assigned to daughter cells upon division in
symmetric stem (`α₁, α₂`), symmetric TD (`β₁, β₂`), and asymmetric (`γ₁, γ₂`) channels. -/
@[ext]
structure InheritanceKernel where
  /-- Damage fraction inherited by the first stem daughter in a symmetric stem division. -/
  α₁ : ℝ
  /-- Damage fraction inherited by the second stem daughter in a symmetric stem division. -/
  α₂ : ℝ
  /-- Damage fraction inherited by the first TD daughter in a symmetric differentiation event. -/
  β₁ : ℝ
  /-- Damage fraction inherited by the second TD daughter in a symmetric differentiation event. -/
  β₂ : ℝ
  /-- Damage fraction inherited by the stem daughter in an asymmetric division. -/
  γ₁ : ℝ
  /-- Damage fraction inherited by the TD daughter in an asymmetric division. -/
  γ₂ : ℝ

/-- Conservation and positivity condition for `InheritanceKernel`: all six fractions lie in `(0, 1)`
and sum to `1` in each division channel (`eq:inherit_cons`). -/
class IsBalancedInheritance (K : InheritanceKernel) : Prop where
  /-- Positivity of `α₁`. -/
  α₁_pos : 0 < K.α₁
  /-- Positivity of `α₂`. -/
  α₂_pos : 0 < K.α₂
  /-- Conservation `α₁ + α₂ = 1` in symmetric stem division. -/
  α_sum : K.α₁ + K.α₂ = 1
  /-- Positivity of `β₁`. -/
  β₁_pos : 0 < K.β₁
  /-- Positivity of `β₂`. -/
  β₂_pos : 0 < K.β₂
  /-- Conservation `β₁ + β₂ = 1` in symmetric differentiation. -/
  β_sum : K.β₁ + K.β₂ = 1
  /-- Positivity of `γ₁`. -/
  γ₁_pos : 0 < K.γ₁
  /-- Positivity of `γ₂`. -/
  γ₂_pos : 0 < K.γ₂
  /-- Conservation `γ₁ + γ₂ = 1` in asymmetric division. -/
  γ_sum : K.γ₁ + K.γ₂ = 1

namespace IsBalancedInheritance

variable {K : InheritanceKernel} [hK : IsBalancedInheritance K]

/-- Upper bound `α₁ < 1` for a balanced inheritance kernel. -/
theorem α₁_lt_one : K.α₁ < 1 := by linarith [hK.α₂_pos, hK.α_sum]

/-- Upper bound `α₂ < 1` for a balanced inheritance kernel. -/
theorem α₂_lt_one : K.α₂ < 1 := by linarith [hK.α₁_pos, hK.α_sum]

/-- Upper bound `β₁ < 1` for a balanced inheritance kernel. -/
theorem β₁_lt_one : K.β₁ < 1 := by linarith [hK.β₂_pos, hK.β_sum]

/-- Upper bound `β₂ < 1` for a balanced inheritance kernel. -/
theorem β₂_lt_one : K.β₂ < 1 := by linarith [hK.β₁_pos, hK.β_sum]

/-- Upper bound `γ₁ < 1` for a balanced inheritance kernel. -/
theorem γ₁_lt_one : K.γ₁ < 1 := by linarith [hK.γ₂_pos, hK.γ_sum]

/-- Upper bound `γ₂ < 1` for a balanced inheritance kernel. -/
theorem γ₂_lt_one : K.γ₂ < 1 := by linarith [hK.γ₁_pos, hK.γ_sum]

end IsBalancedInheritance

/-- Symmetric damage-inheritance kernel with all six fractions equal to `1 / 2`
(`tab:params`, `arXiv:2603.12713`). -/
noncomputable def symmInheritanceKernel : InheritanceKernel where
  α₁ := 1 / 2
  α₂ := 1 / 2
  β₁ := 1 / 2
  β₂ := 1 / 2
  γ₁ := 1 / 2
  γ₂ := 1 / 2

/-- The symmetric kernel `symmInheritanceKernel` satisfies `IsBalancedInheritance`. -/
instance instIsBalancedInheritanceSymm : IsBalancedInheritance symmInheritanceKernel where
  α₁_pos := by unfold symmInheritanceKernel; norm_num
  α₂_pos := by unfold symmInheritanceKernel; norm_num
  α_sum := by unfold symmInheritanceKernel; norm_num
  β₁_pos := by unfold symmInheritanceKernel; norm_num
  β₂_pos := by unfold symmInheritanceKernel; norm_num
  β_sum := by unfold symmInheritanceKernel; norm_num
  γ₁_pos := by unfold symmInheritanceKernel; norm_num
  γ₂_pos := by unfold symmInheritanceKernel; norm_num
  γ_sum := by unfold symmInheritanceKernel; norm_num

/-! ### Nonlocal Birth Operators $\mathcal{B}_P$ and $\mathcal{B}_W$ -/

private lemma birthComb_ae_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (c₁ c₃ : ℝ) (P : DamageDensity) :
    ((c₁ • (dilationCLM ha P + dilationCLM hb P) +
        c₃ • dilationCLM hc P : DamageDensity) : ℝ → ℝ) =ᵐ[damageMeasure] fun x ↦
      c₁ / a * (P : ℝ → ℝ) (x / a) + c₁ / b * (P : ℝ → ℝ) (x / b) +
        c₃ / c * (P : ℝ → ℝ) (x / c) := by
  filter_upwards [
    Lp.coeFn_add (c₁ • (dilationCLM ha P + dilationCLM hb P)) (c₃ • dilationCLM hc P),
    Lp.coeFn_smul c₁ (dilationCLM ha P + dilationCLM hb P),
    Lp.coeFn_add (dilationCLM ha P) (dilationCLM hb P),
    Lp.coeFn_smul c₃ (dilationCLM hc P),
    dilationCLM_ae_eq ha P, dilationCLM_ae_eq hb P, dilationCLM_ae_eq hc P]
    with x h1 h2 h3 h4 hfa hfb hfc
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply,
    h4, Pi.smul_apply, smul_eq_mul, hfa, hfb, hfc]
  simp only [div_eq_mul_inv]
  ring

private lemma norm_birthComb_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {c₁ c₃ : ℝ} (P : DamageDensity) :
    ‖c₁ • (dilationCLM ha P + dilationCLM hb P) + c₃ • dilationCLM hc P‖ ≤
      (2 * |c₁| + |c₃|) * ‖P‖ := by
  calc
    ‖c₁ • (dilationCLM ha P + dilationCLM hb P) + c₃ • dilationCLM hc P‖
        ≤ ‖c₁ • (dilationCLM ha P + dilationCLM hb P)‖ + ‖c₃ • dilationCLM hc P‖ :=
      norm_add_le _ _
    _ = |c₁| * ‖dilationCLM ha P + dilationCLM hb P‖ + |c₃| * ‖dilationCLM hc P‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |c₁| * (‖dilationCLM ha P‖ + ‖dilationCLM hb P‖) + |c₃| * ‖dilationCLM hc P‖ := by
      gcongr
      exact norm_add_le _ _
    _ = (2 * |c₁| + |c₃|) * ‖P‖ := by
      rw [norm_dilationCLM, norm_dilationCLM, norm_dilationCLM]
      ring

private lemma abs_mul_sub_mul_le {f g : ℝ → ℝ} {L_f L_g : ℝ≥0} {M_g : ℝ}
    (hf_bdd : ∀ w ∈ Set.Ici (0 : ℝ), |f w| ≤ 1)
    (hg_bdd : ∀ w ∈ Set.Ici (0 : ℝ), |g w| ≤ M_g)
    (hLf : LipschitzOnWith L_f f (Set.Ici 0)) (hLg : LipschitzOnWith L_g g (Set.Ici 0))
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Ici (0 : ℝ)) (hw₂ : w₂ ∈ Set.Ici (0 : ℝ)) :
    |f w₁ * g w₁ - f w₂ * g w₂| ≤ ((L_f : ℝ) * M_g + (L_g : ℝ)) * |w₁ - w₂| := by
  have hf_lip := hLf.dist_le_mul w₁ hw₁ w₂ hw₂
  have hg_lip := hLg.dist_le_mul w₁ hw₁ w₂ hw₂
  simp only [Real.dist_eq] at hf_lip hg_lip
  have hsplit : f w₁ * g w₁ - f w₂ * g w₂ =
      (f w₁ - f w₂) * g w₁ + f w₂ * (g w₁ - g w₂) := by ring
  rw [hsplit]
  calc
    |(f w₁ - f w₂) * g w₁ + f w₂ * (g w₁ - g w₂)|
        ≤ |(f w₁ - f w₂) * g w₁| + |f w₂ * (g w₁ - g w₂)| := abs_add_le _ _
    _ = |f w₁ - f w₂| * |g w₁| + |f w₂| * |g w₁ - g w₂| := by rw [abs_mul, abs_mul]
    _ ≤ ((L_f : ℝ) * |w₁ - w₂|) * M_g + 1 * ((L_g : ℝ) * |w₁ - w₂|) := by
      gcongr
      · exact hg_bdd w₁ hw₁
      · exact hf_bdd w₂ hw₂
    _ = ((L_f : ℝ) * M_g + (L_g : ℝ)) * |w₁ - w₂| := by ring

private lemma lipschitzOnWith_p₃ {F : LineageFeedback} {L₁ L₂ : ℝ≥0}
    (hL₁ : LipschitzOnWith L₁ F.p₁ (Set.Ici 0)) (hL₂ : LipschitzOnWith L₂ F.p₂ (Set.Ici 0)) :
    LipschitzOnWith (L₁ + L₂) F.p₃ (Set.Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 := hL₁.dist_le_mul x hx y hy
  have h2 := hL₂.dist_le_mul x hx y hy
  simp only [LineageFeedback.p₃_apply, Real.dist_eq, NNReal.coe_add] at h1 h2 ⊢
  have heq : 1 - F.p₁ x - F.p₂ x - (1 - F.p₁ y - F.p₂ y) =
      -(F.p₁ x - F.p₁ y) - (F.p₂ x - F.p₂ y) := by ring
  rw [heq]
  calc
    |-(F.p₁ x - F.p₁ y) - (F.p₂ x - F.p₂ y)|
        ≤ |-(F.p₁ x - F.p₁ y)| + |F.p₂ x - F.p₂ y| := abs_sub _ _
    _ = |F.p₁ x - F.p₁ y| + |F.p₂ x - F.p₂ y| := by rw [abs_neg]
    _ ≤ (L₁ : ℝ) * |x - y| + (L₂ : ℝ) * |x - y| := add_le_add h1 h2
    _ = ((L₁ : ℝ) + (L₂ : ℝ)) * |x - y| := by ring

private lemma norm_birthComb_sub_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p q lam : ℝ → ℝ} {M_P : ℝ} {L_p L_q L_P : ℝ≥0}
    (hp0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ p w) (hp1 : ∀ w ∈ Set.Ici (0 : ℝ), p w ≤ 1)
    (hq0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ q w) (hq1 : ∀ w ∈ Set.Ici (0 : ℝ), q w ≤ 1)
    (hsum : ∀ w ∈ Set.Ici (0 : ℝ), 2 * p w + q w ≤ 2)
    (hlam0 : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ lam w) (hM : ∀ w ∈ Set.Ici (0 : ℝ), lam w ≤ M_P)
    (hLp : LipschitzOnWith L_p p (Set.Ici 0)) (hLq : LipschitzOnWith L_q q (Set.Ici 0))
    (hLP : LipschitzOnWith L_P lam (Set.Ici 0))
    (P₁ P₂ : DamageDensity) {W₁ W₂ : DamageDensity}
    (hW₁ : IsNonnegDensity W₁) (hW₂ : IsNonnegDensity W₂) :
    ‖(p (totalMass W₁) * lam (totalMass W₁)) • (dilationCLM ha P₁ + dilationCLM hb P₁) +
        (q (totalMass W₁) * lam (totalMass W₁)) • dilationCLM hc P₁ -
      ((p (totalMass W₂) * lam (totalMass W₂)) • (dilationCLM ha P₂ + dilationCLM hb P₂) +
        (q (totalMass W₂) * lam (totalMass W₂)) • dilationCLM hc P₂)‖ ≤
      2 * M_P * ‖P₁ - P₂‖ +
        ((2 * (L_p : ℝ) + (L_q : ℝ)) * M_P + 3 * (L_P : ℝ)) * ‖P₂‖ * ‖W₁ - W₂‖ := by
  have hw₁ : totalMass W₁ ∈ Set.Ici (0 : ℝ) := totalMass_nonneg_of_isNonnegDensity hW₁
  have hw₂ : totalMass W₂ ∈ Set.Ici (0 : ℝ) := totalMass_nonneg_of_isNonnegDensity hW₂
  have hM_nn : 0 ≤ M_P := (hlam0 _ hw₁).trans (hM _ hw₁)
  have hdiff_p := abs_mul_sub_mul_le (fun w hw ↦ by rw [abs_of_nonneg (hp0 w hw)]; exact hp1 w hw)
    (fun w hw ↦ by rw [abs_of_nonneg (hlam0 w hw)]; exact hM w hw) hLp hLP hw₁ hw₂
  have hdiff_q := abs_mul_sub_mul_le (fun w hw ↦ by rw [abs_of_nonneg (hq0 w hw)]; exact hq1 w hw)
    (fun w hw ↦ by rw [abs_of_nonneg (hlam0 w hw)]; exact hM w hw) hLq hLP hw₁ hw₂
  have hmass : |totalMass W₁ - totalMass W₂| ≤ ‖W₁ - W₂‖ := by
    rw [← totalMass_sub]; exact abs_totalMass_le_norm (W₁ - W₂)
  set c₁₁ := p (totalMass W₁) * lam (totalMass W₁)
  set c₁₂ := p (totalMass W₂) * lam (totalMass W₂)
  set c₃₁ := q (totalMass W₁) * lam (totalMass W₁)
  set c₃₂ := q (totalMass W₂) * lam (totalMass W₂)
  have hsplit :
      c₁₁ • (dilationCLM ha P₁ + dilationCLM hb P₁) + c₃₁ • dilationCLM hc P₁ -
        (c₁₂ • (dilationCLM ha P₂ + dilationCLM hb P₂) + c₃₂ • dilationCLM hc P₂) =
      (c₁₁ • (dilationCLM ha (P₁ - P₂) + dilationCLM hb (P₁ - P₂)) +
          c₃₁ • dilationCLM hc (P₁ - P₂)) +
        ((c₁₁ - c₁₂) • (dilationCLM ha P₂ + dilationCLM hb P₂) +
          (c₃₁ - c₃₂) • dilationCLM hc P₂) := by
    simp only [map_sub, smul_sub, sub_smul, smul_add]
    abel
  have hP_term : ‖c₁₁ • (dilationCLM ha (P₁ - P₂) + dilationCLM hb (P₁ - P₂)) +
      c₃₁ • dilationCLM hc (P₁ - P₂)‖ ≤ 2 * M_P * ‖P₁ - P₂‖ := by
    have hc₁₁ : 0 ≤ c₁₁ := mul_nonneg (hp0 _ hw₁) (hlam0 _ hw₁)
    have hc₃₁ : 0 ≤ c₃₁ := mul_nonneg (hq0 _ hw₁) (hlam0 _ hw₁)
    calc
      _ ≤ (2 * |c₁₁| + |c₃₁|) * ‖P₁ - P₂‖ := norm_birthComb_le ha hb hc (P₁ - P₂)
      _ = (2 * p (totalMass W₁) + q (totalMass W₁)) * lam (totalMass W₁) * ‖P₁ - P₂‖ := by
        rw [abs_of_nonneg hc₁₁, abs_of_nonneg hc₃₁]; ring
      _ ≤ 2 * M_P * ‖P₁ - P₂‖ := by
        have h1 : (2 * p (totalMass W₁) + q (totalMass W₁)) * lam (totalMass W₁) ≤ 2 * M_P :=
          mul_le_mul (hsum _ hw₁) (hM _ hw₁) (hlam0 _ hw₁) (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hW_term : ‖(c₁₁ - c₁₂) • (dilationCLM ha P₂ + dilationCLM hb P₂) +
      (c₃₁ - c₃₂) • dilationCLM hc P₂‖ ≤
      ((2 * (L_p : ℝ) + (L_q : ℝ)) * M_P + 3 * (L_P : ℝ)) * ‖P₂‖ * ‖W₁ - W₂‖ := by
    calc
      _ ≤ (2 * |c₁₁ - c₁₂| + |c₃₁ - c₃₂|) * ‖P₂‖ := norm_birthComb_le ha hb hc P₂
      _ ≤ (2 * (((L_p : ℝ) * M_P + (L_P : ℝ)) * |totalMass W₁ - totalMass W₂|) +
            (((L_q : ℝ) * M_P + (L_P : ℝ)) * |totalMass W₁ - totalMass W₂|)) * ‖P₂‖ := by
        gcongr
      _ = ((2 * (L_p : ℝ) + (L_q : ℝ)) * M_P + 3 * (L_P : ℝ)) * ‖P₂‖ *
            |totalMass W₁ - totalMass W₂| := by ring
      _ ≤ ((2 * (L_p : ℝ) + (L_q : ℝ)) * M_P + 3 * (L_P : ℝ)) * ‖P₂‖ * ‖W₁ - W₂‖ := by
        gcongr
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hP_term hW_term)

private lemma continuous_damagePair_fst : Continuous (fun p : DamagePair ↦ p.fst) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 1 DamageDensity DamageDensity)

private lemma continuous_damagePair_snd : Continuous (fun p : DamagePair ↦ p.snd) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 1 DamageDensity DamageDensity)

private lemma continuousOn_birthComb {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p q lam : ℝ → ℝ} (hp : ContinuousOn p (Set.Ici 0)) (hq : ContinuousOn q (Set.Ici 0))
    (hlam : ContinuousOn lam (Set.Ici 0)) :
    ContinuousOn
      (fun u : DamagePair ↦
        (p (totalMass u.snd) * lam (totalMass u.snd)) •
            (dilationCLM ha u.fst + dilationCLM hb u.fst) +
          (q (totalMass u.snd) * lam (totalMass u.snd)) • dilationCLM hc u.fst)
      {u : DamagePair | IsNonnegDensity u.fst ∧ IsNonnegDensity u.snd} := by
  have hmaps : Set.MapsTo (fun u : DamagePair ↦ totalMass u.snd)
      {u : DamagePair | IsNonnegDensity u.fst ∧ IsNonnegDensity u.snd} (Set.Ici 0) :=
    fun _ hu ↦ totalMass_nonneg_of_isNonnegDensity hu.2
  have hmass : ContinuousOn (fun u : DamagePair ↦ totalMass u.snd)
      {u : DamagePair | IsNonnegDensity u.fst ∧ IsNonnegDensity u.snd} :=
    (continuous_totalMass.comp continuous_damagePair_snd).continuousOn
  exact (((hp.comp hmass hmaps).mul (hlam.comp hmass hmaps)).smul
      (((dilationCLM ha).continuous.comp continuous_damagePair_fst).continuousOn.add
        ((dilationCLM hb).continuous.comp continuous_damagePair_fst).continuousOn)).add
    (((hq.comp hmass hmaps).mul (hlam.comp hmass hmaps)).smul
      ((dilationCLM hc).continuous.comp continuous_damagePair_fst).continuousOn)

/-- Nonlocal push-forward birth operator $\mathcal{B}_P[P]$ into the stem compartment
(`eq:birth_ops`), expressed via the isometric dilation operators `dilationCLM`. -/
noncomputable def birthP (F : LineageFeedback) (K : InheritanceKernel)
    [hK : IsBalancedInheritance K] (P W : DamageDensity) : DamageDensity :=
  (F.p₁ (totalMass W) * F.«λP» (totalMass W)) •
      (dilationCLM hK.α₁_pos P + dilationCLM hK.α₂_pos P) +
    (F.p₃ (totalMass W) * F.«λP» (totalMass W)) • dilationCLM hK.γ₁_pos P

/-- Definitional unfolding of `birthP`. -/
theorem birthP_def (F : LineageFeedback) (K : InheritanceKernel)
    [hK : IsBalancedInheritance K] (P W : DamageDensity) :
    birthP F K P W =
      (F.p₁ (totalMass W) * F.«λP» (totalMass W)) •
          (dilationCLM hK.α₁_pos P + dilationCLM hK.α₂_pos P) +
        (F.p₃ (totalMass W) * F.«λP» (totalMass W)) • dilationCLM hK.γ₁_pos P := by
  rfl

/-- Nonlocal push-forward birth operator $\mathcal{B}_W[P]$ into the terminally differentiated
compartment (`eq:birth_ops`), expressed via `dilationCLM`. -/
noncomputable def birthW (F : LineageFeedback) (K : InheritanceKernel)
    [hK : IsBalancedInheritance K] (P W : DamageDensity) : DamageDensity :=
  (F.p₂ (totalMass W) * F.«λP» (totalMass W)) •
      (dilationCLM hK.β₁_pos P + dilationCLM hK.β₂_pos P) +
    (F.p₃ (totalMass W) * F.«λP» (totalMass W)) • dilationCLM hK.γ₂_pos P

/-- Definitional unfolding of `birthW`. -/
theorem birthW_def (F : LineageFeedback) (K : InheritanceKernel)
    [hK : IsBalancedInheritance K] (P W : DamageDensity) :
    birthW F K P W =
      (F.p₂ (totalMass W) * F.«λP» (totalMass W)) •
          (dilationCLM hK.β₁_pos P + dilationCLM hK.β₂_pos P) +
        (F.p₃ (totalMass W) * F.«λP» (totalMass W)) • dilationCLM hK.γ₂_pos P := by
  rfl

/-- Pointwise almost-everywhere formula for `birthP` matching `eq:birth_ops` verbatim. -/
theorem birthP_ae_eq (F : LineageFeedback) (K : InheritanceKernel)
    [hK : IsBalancedInheritance K] (P W : DamageDensity) :
    (birthP F K P W : ℝ → ℝ) =ᵐ[damageMeasure] fun x ↦
      F.p₁ (totalMass W) * F.«λP» (totalMass W) / K.α₁ * (P : ℝ → ℝ) (x / K.α₁) +
      F.p₁ (totalMass W) * F.«λP» (totalMass W) / K.α₂ * (P : ℝ → ℝ) (x / K.α₂) +
      F.p₃ (totalMass W) * F.«λP» (totalMass W) / K.γ₁ * (P : ℝ → ℝ) (x / K.γ₁) :=
  birthComb_ae_eq hK.α₁_pos hK.α₂_pos hK.γ₁_pos _ _ P

/-- Pointwise almost-everywhere formula for `birthW` matching `eq:birth_ops` verbatim. -/
theorem birthW_ae_eq (F : LineageFeedback) (K : InheritanceKernel)
    [hK : IsBalancedInheritance K] (P W : DamageDensity) :
    (birthW F K P W : ℝ → ℝ) =ᵐ[damageMeasure] fun x ↦
      F.p₂ (totalMass W) * F.«λP» (totalMass W) / K.β₁ * (P : ℝ → ℝ) (x / K.β₁) +
      F.p₂ (totalMass W) * F.«λP» (totalMass W) / K.β₂ * (P : ℝ → ℝ) (x / K.β₂) +
      F.p₃ (totalMass W) * F.«λP» (totalMass W) / K.γ₂ * (P : ℝ → ℝ) (x / K.γ₂) :=
  birthComb_ae_eq hK.β₁_pos hK.β₂_pos hK.γ₂_pos _ _ P

/-- `birthP` maps nonnegative densities into the nonnegative cone $L^1_+([0, \infty))$. -/
theorem isNonnegDensity_birthP {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] {P W : DamageDensity}
    (hP : IsNonnegDensity P) (hW : IsNonnegDensity W) :
    IsNonnegDensity (birthP F K P W) := by
  have hw : totalMass W ∈ Set.Ici (0 : ℝ) := totalMass_nonneg_of_isNonnegDensity hW
  rw [birthP_def]
  exact (((isNonnegDensity_dilationCLM hK.α₁_pos hP).add
    (isNonnegDensity_dilationCLM hK.α₂_pos hP)).smul
      (mul_nonneg (IsStandingFeedback.p₁_nonneg _ hw) (IsStandingFeedback.«λP_nonneg» _ hw))).add
    ((isNonnegDensity_dilationCLM hK.γ₁_pos hP).smul
      (mul_nonneg (IsStandingFeedback.p₃_nonneg _ hw) (IsStandingFeedback.«λP_nonneg» _ hw)))

/-- `birthW` maps nonnegative densities into the nonnegative cone $L^1_+([0, \infty))$. -/
theorem isNonnegDensity_birthW {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] {P W : DamageDensity}
    (hP : IsNonnegDensity P) (hW : IsNonnegDensity W) :
    IsNonnegDensity (birthW F K P W) := by
  have hw : totalMass W ∈ Set.Ici (0 : ℝ) := totalMass_nonneg_of_isNonnegDensity hW
  rw [birthW_def]
  exact (((isNonnegDensity_dilationCLM hK.β₁_pos hP).add
    (isNonnegDensity_dilationCLM hK.β₂_pos hP)).smul
      (mul_nonneg (IsStandingFeedback.p₂_nonneg _ hw) (IsStandingFeedback.«λP_nonneg» _ hw))).add
    ((isNonnegDensity_dilationCLM hK.γ₂_pos hP).smul
      (mul_nonneg (IsStandingFeedback.p₃_nonneg _ hw) (IsStandingFeedback.«λP_nonneg» _ hw)))

/-- $L^1$-norm bound for `birthP` when `W` is nonnegative. -/
theorem norm_birthP_le {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] (P : DamageDensity)
    {W : DamageDensity} (hW : IsNonnegDensity W) :
    ‖birthP F K P W‖ ≤ 2 * F.«λP» (totalMass W) * ‖P‖ := by
  have hw : totalMass W ∈ Set.Ici (0 : ℝ) := totalMass_nonneg_of_isNonnegDensity hW
  have hp₁ := IsStandingFeedback.p₁_nonneg (F := F) _ hw
  have hp₂ := IsStandingFeedback.p₂_nonneg (F := F) _ hw
  have hp₃ := IsStandingFeedback.p₃_nonneg (F := F) _ hw
  have hlam := IsStandingFeedback.«λP_nonneg» (F := F) _ hw
  have hsum : 2 * F.p₁ (totalMass W) + F.p₃ (totalMass W) ≤ 2 := by
    rw [LineageFeedback.p₃_apply]
    linarith [IsStandingFeedback.p₁_add_p₂_le_one (F := F) _ hw]
  calc
    ‖birthP F K P W‖
        ≤ (2 * |F.p₁ (totalMass W) * F.«λP» (totalMass W)| +
            |F.p₃ (totalMass W) * F.«λP» (totalMass W)|) * ‖P‖ :=
      norm_birthComb_le hK.α₁_pos hK.α₂_pos hK.γ₁_pos P
    _ = (2 * F.p₁ (totalMass W) + F.p₃ (totalMass W)) * F.«λP» (totalMass W) * ‖P‖ := by
      rw [abs_of_nonneg (mul_nonneg hp₁ hlam), abs_of_nonneg (mul_nonneg hp₃ hlam)]
      ring
    _ ≤ 2 * F.«λP» (totalMass W) * ‖P‖ := by gcongr

/-- $L^1$-norm bound for `birthW` when `W` is nonnegative. -/
theorem norm_birthW_le {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] (P : DamageDensity)
    {W : DamageDensity} (hW : IsNonnegDensity W) :
    ‖birthW F K P W‖ ≤ 2 * F.«λP» (totalMass W) * ‖P‖ := by
  have hw : totalMass W ∈ Set.Ici (0 : ℝ) := totalMass_nonneg_of_isNonnegDensity hW
  have hp₁ := IsStandingFeedback.p₁_nonneg (F := F) _ hw
  have hp₂ := IsStandingFeedback.p₂_nonneg (F := F) _ hw
  have hp₃ := IsStandingFeedback.p₃_nonneg (F := F) _ hw
  have hlam := IsStandingFeedback.«λP_nonneg» (F := F) _ hw
  have hsum : 2 * F.p₂ (totalMass W) + F.p₃ (totalMass W) ≤ 2 := by
    rw [LineageFeedback.p₃_apply]
    linarith [IsStandingFeedback.p₁_add_p₂_le_one (F := F) _ hw]
  calc
    ‖birthW F K P W‖
        ≤ (2 * |F.p₂ (totalMass W) * F.«λP» (totalMass W)| +
            |F.p₃ (totalMass W) * F.«λP» (totalMass W)|) * ‖P‖ :=
      norm_birthComb_le hK.β₁_pos hK.β₂_pos hK.γ₂_pos P
    _ = (2 * F.p₂ (totalMass W) + F.p₃ (totalMass W)) * F.«λP» (totalMass W) * ‖P‖ := by
      rw [abs_of_nonneg (mul_nonneg hp₂ hlam), abs_of_nonneg (mul_nonneg hp₃ hlam)]
      ring
    _ ≤ 2 * F.«λP» (totalMass W) * ‖P‖ := by gcongr

/-- Explicit local Lipschitz estimate for `birthP` on pairs with nonnegative TD densities,
expressed directly in terms of the uniform bound `M_P` and Lipschitz constants `L₁, L₂, L_P`. -/
theorem norm_birthP_sub_le {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K]
    {M_P : ℝ} {L₁ L₂ L_P : ℝ≥0}
    (hM : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    (hL₁ : LipschitzOnWith L₁ F.p₁ (Set.Ici 0))
    (hL₂ : LipschitzOnWith L₂ F.p₂ (Set.Ici 0))
    (hLP : LipschitzOnWith L_P F.«λP» (Set.Ici 0))
    (P₁ P₂ : DamageDensity) {W₁ W₂ : DamageDensity}
    (hW₁ : IsNonnegDensity W₁) (hW₂ : IsNonnegDensity W₂) :
    ‖birthP F K P₁ W₁ - birthP F K P₂ W₂‖ ≤
      2 * M_P * ‖P₁ - P₂‖ +
        ((3 * (L₁ : ℝ) + (L₂ : ℝ)) * M_P + 3 * (L_P : ℝ)) * ‖P₂‖ * ‖W₁ - W₂‖ := by
  have h := norm_birthComb_sub_le hK.α₁_pos hK.α₂_pos hK.γ₁_pos
    (IsStandingFeedback.p₁_nonneg (F := F)) (IsStandingFeedback.p₁_le_one (F := F))
    (IsStandingFeedback.p₃_nonneg (F := F)) (IsStandingFeedback.p₃_le_one (F := F))
    (fun w hw ↦ by
      rw [LineageFeedback.p₃_apply]
      linarith [IsStandingFeedback.p₂_nonneg (F := F) w hw,
        IsStandingFeedback.p₁_add_p₂_le_one (F := F) w hw])
    (IsStandingFeedback.«λP_nonneg» (F := F)) hM hL₁ (lipschitzOnWith_p₃ hL₁ hL₂) hLP
    P₁ P₂ hW₁ hW₂
  simpa only [birthP_def, NNReal.coe_add, show (2 * (L₁ : ℝ) + ((L₁ : ℝ) + (L₂ : ℝ))) =
    3 * (L₁ : ℝ) + (L₂ : ℝ) by ring] using h

/-- Explicit local Lipschitz estimate for `birthW` on pairs with nonnegative TD densities,
expressed directly in terms of `M_P` and `L₁, L₂, L_P`. -/
theorem norm_birthW_sub_le {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K]
    {M_P : ℝ} {L₁ L₂ L_P : ℝ≥0}
    (hM : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    (hL₁ : LipschitzOnWith L₁ F.p₁ (Set.Ici 0))
    (hL₂ : LipschitzOnWith L₂ F.p₂ (Set.Ici 0))
    (hLP : LipschitzOnWith L_P F.«λP» (Set.Ici 0))
    (P₁ P₂ : DamageDensity) {W₁ W₂ : DamageDensity}
    (hW₁ : IsNonnegDensity W₁) (hW₂ : IsNonnegDensity W₂) :
    ‖birthW F K P₁ W₁ - birthW F K P₂ W₂‖ ≤
      2 * M_P * ‖P₁ - P₂‖ +
        (((L₁ : ℝ) + 3 * (L₂ : ℝ)) * M_P + 3 * (L_P : ℝ)) * ‖P₂‖ * ‖W₁ - W₂‖ := by
  have h := norm_birthComb_sub_le hK.β₁_pos hK.β₂_pos hK.γ₂_pos
    (IsStandingFeedback.p₂_nonneg (F := F)) (IsStandingFeedback.p₂_le_one (F := F))
    (IsStandingFeedback.p₃_nonneg (F := F)) (IsStandingFeedback.p₃_le_one (F := F))
    (fun w hw ↦ by
      rw [LineageFeedback.p₃_apply]
      linarith [IsStandingFeedback.p₁_nonneg (F := F) w hw,
        IsStandingFeedback.p₁_add_p₂_le_one (F := F) w hw])
    (IsStandingFeedback.«λP_nonneg» (F := F)) hM hL₂ (lipschitzOnWith_p₃ hL₁ hL₂) hLP
    P₁ P₂ hW₁ hW₂
  simpa only [birthW_def, NNReal.coe_add, show (2 * (L₂ : ℝ) + ((L₁ : ℝ) + (L₂ : ℝ))) =
    (L₁ : ℝ) + 3 * (L₂ : ℝ) by ring] using h

/-- Continuity of `birthP` on nonnegative compartment pairs in `DamagePair`. -/
theorem continuousOn_birthP (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [hK : IsBalancedInheritance K] :
    ContinuousOn (fun p : DamagePair ↦ birthP F K p.fst p.snd)
      {p : DamagePair | IsNonnegDensity p.fst ∧ IsNonnegDensity p.snd} :=
  continuousOn_birthComb hK.α₁_pos hK.α₂_pos hK.γ₁_pos
    (IsStandingFeedback.continuousOn_p₁ (F := F))
    (IsStandingFeedback.continuousOn_p₃ (F := F))
    (IsStandingFeedback.«continuousOn_λP» (F := F))

/-- Continuity of `birthW` on nonnegative compartment pairs in `DamagePair`. -/
theorem continuousOn_birthW (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [hK : IsBalancedInheritance K] :
    ContinuousOn (fun p : DamagePair ↦ birthW F K p.fst p.snd)
      {p : DamagePair | IsNonnegDensity p.fst ∧ IsNonnegDensity p.snd} :=
  continuousOn_birthComb hK.β₁_pos hK.β₂_pos hK.γ₂_pos
    (IsStandingFeedback.continuousOn_p₂ (F := F))
    (IsStandingFeedback.continuousOn_p₃ (F := F))
    (IsStandingFeedback.«continuousOn_λP» (F := F))

/-! ### Appendix A.2: Kernel Mass Identities -/

/-- Change-of-variables identity (`lem:cov_identity`, `app:eq:cov`): for any $\alpha > 0$ and
$f \in L^1([0, \infty))$, $\int_0^\infty \alpha^{-1} f(x / \alpha)\,dx = \int_0^\infty f(y)\,dy$.
-/
theorem cov_identity_integral {α : ℝ} (hα : 0 < α) (f : DamageDensity) :
    ∫ x in Set.Ici (0 : ℝ), α⁻¹ * (f : ℝ → ℝ) (x / α) =
      ∫ y in Set.Ici (0 : ℝ), (f : ℝ → ℝ) y := by
  rw [← integral_congr_ae (dilationCLM_ae_eq hα f), ← totalMass_def,
    totalMass_dilationCLM hα f, totalMass_def]

/-- Total-mass formula for the stem birth operator $\mathcal{B}_P$ (`lem:birth_mass`,
`app:eq:BP_mass`). -/
theorem totalMass_birthP (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : DamageDensity) :
    totalMass (birthP F K P W) =
      (2 * F.p₁ (totalMass W) + F.p₃ (totalMass W)) * F.«λP» (totalMass W) * totalMass P := by
  rw [birthP_def, totalMass_add, totalMass_smul, totalMass_add, totalMass_smul,
    totalMass_dilationCLM, totalMass_dilationCLM, totalMass_dilationCLM]
  ring

/-- Equivalent form of `totalMass_birthP` eliminating `p₃` via `p₁ + p₂ + p₃ = 1`. -/
theorem totalMass_birthP_eq_sub (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : DamageDensity) :
    totalMass (birthP F K P W) =
      (1 + F.p₁ (totalMass W) - F.p₂ (totalMass W)) * F.«λP» (totalMass W) * totalMass P := by
  rw [totalMass_birthP, LineageFeedback.p₃_apply]
  ring

/-- Total-mass formula for the TD birth operator $\mathcal{B}_W$ (`lem:birth_mass`,
`app:eq:BW_mass`). -/
theorem totalMass_birthW (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : DamageDensity) :
    totalMass (birthW F K P W) =
      (2 * F.p₂ (totalMass W) + F.p₃ (totalMass W)) * F.«λP» (totalMass W) * totalMass P := by
  rw [birthW_def, totalMass_add, totalMass_smul, totalMass_add, totalMass_smul,
    totalMass_dilationCLM, totalMass_dilationCLM, totalMass_dilationCLM]
  ring

/-- Equivalent form of `totalMass_birthW` eliminating `p₃` via `p₁ + p₂ + p₃ = 1`. -/
theorem totalMass_birthW_eq_sub (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : DamageDensity) :
    totalMass (birthW F K P W) =
      (1 - F.p₁ (totalMass W) + F.p₂ (totalMass W)) * F.«λP» (totalMass W) * totalMass P := by
  rw [totalMass_birthW, LineageFeedback.p₃_apply]
  ring

/-- Total newborn mass produced across both compartments (`lem:birth_mass`, `app:eq:BPBW_sum`):
each stem division creates two daughters regardless of fate probabilities. -/
theorem totalMass_birthP_add_birthW (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : DamageDensity) :
    totalMass (birthP F K P W + birthW F K P W) =
      2 * F.«λP» (totalMass W) * totalMass P := by
  rw [totalMass_add, totalMass_birthP, totalMass_birthW, LineageFeedback.p₃_apply]
  ring

/-- Combined $L^1$-norm identity for nonnegative `P, W`:
$\|\mathcal{B}_P[P]\|_1 + \|\mathcal{B}_W[P]\|_1 = 2 \lambda_P(\bar{W}) \|P\|_1$. -/
theorem norm_birthP_add_norm_birthW {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K] {P W : DamageDensity}
    (hP : IsNonnegDensity P) (hW : IsNonnegDensity W) :
    ‖birthP F K P W‖ + ‖birthW F K P W‖ = 2 * F.«λP» (totalMass W) * ‖P‖ := by
  rw [← totalMass_eq_norm_of_isNonnegDensity (isNonnegDensity_birthP hP hW),
    ← totalMass_eq_norm_of_isNonnegDensity (isNonnegDensity_birthW hP hW),
    ← totalMass_eq_norm_of_isNonnegDensity hP, ← totalMass_add,
    totalMass_birthP_add_birthW]

private lemma ref_p₁_eq : refHillCoeffs.toFeedback.p₁ = hillMap (1 / 5) (1 / 2) 2 := rfl
private lemma ref_p₂_eq : refHillCoeffs.toFeedback.p₂ = hillMap (2 / 5) (1 / 2) 2 := rfl
private lemma ref_lamP_eq : refHillCoeffs.toFeedback.«λP» = hillMap 1 (1 / 2) 2 := rfl

/-- Concrete witness evaluating `totalMass_birthP` on `refHillCoeffs`, `symmInheritanceKernel`,
and `unitIntervalDensity`. -/
theorem totalMass_birthP_ref_witness :
    totalMass (birthP refHillCoeffs.toFeedback symmInheritanceKernel
      unitIntervalDensity unitIntervalDensity) = 84 / 125 := by
  rw [totalMass_birthP_eq_sub, totalMass_unitIntervalDensity, ref_p₁_eq, ref_p₂_eq, ref_lamP_eq,
    hillMap_def, hillMap_def, hillMap_def]
  norm_num

/-- Concrete witness evaluating `totalMass_birthW` on `refHillCoeffs`, `symmInheritanceKernel`,
and `unitIntervalDensity`. -/
theorem totalMass_birthW_ref_witness :
    totalMass (birthW refHillCoeffs.toFeedback symmInheritanceKernel
      unitIntervalDensity unitIntervalDensity) = 116 / 125 := by
  rw [totalMass_birthW_eq_sub, totalMass_unitIntervalDensity, ref_p₁_eq, ref_p₂_eq, ref_lamP_eq,
    hillMap_def, hillMap_def, hillMap_def]
  norm_num

/-- Concrete witness evaluating `totalMass_birthP_add_birthW` on `refHillCoeffs`,
`symmInheritanceKernel`, and `unitIntervalDensity`. -/
theorem totalMass_birthP_add_birthW_ref_witness :
    totalMass (birthP refHillCoeffs.toFeedback symmInheritanceKernel
        unitIntervalDensity unitIntervalDensity +
      birthW refHillCoeffs.toFeedback symmInheritanceKernel
        unitIntervalDensity unitIntervalDensity) = 8 / 5 := by
  rw [totalMass_birthP_add_birthW, totalMass_unitIntervalDensity, ref_lamP_eq, hillMap_def]
  norm_num

/-! ### Appendix A.3: $C^1$ Spatial Cutoffs and Boundary Flux Cancellation -/

/-- Explicit cubic Hermite $C^1$ spatial cutoff equal to `1` on `(-∞, R]`, decreasing smoothly to
`0` on `[R, R + 1]`, and vanishing on `[R + 1, ∞)`. -/
def cutoffRamp (R x : ℝ) : ℝ :=
  let t := max 0 (min 1 (x - R))
  1 - 3 * t ^ 2 + 2 * t ^ 3

/-- Definitional unfolding of `cutoffRamp`. -/
theorem cutoffRamp_def (R x : ℝ) :
    cutoffRamp R x =
      1 - 3 * (max 0 (min 1 (x - R))) ^ 2 + 2 * (max 0 (min 1 (x - R))) ^ 3 := by
  rfl

/-- Explicit continuous derivative of `cutoffRamp R`. -/
def cutoffRampDeriv (R x : ℝ) : ℝ :=
  let t := max 0 (min 1 (x - R));
  -(6 * t * (1 - t))

/-- Definitional unfolding of `cutoffRampDeriv`. -/
theorem cutoffRampDeriv_def (R x : ℝ) :
    cutoffRampDeriv R x =
      -(6 * max 0 (min 1 (x - R)) * (1 - max 0 (min 1 (x - R)))) := by
  rfl

/-- `cutoffRamp R` equals `1` on `(-∞, R]`. -/
theorem cutoffRamp_eq_one_of_le {R x : ℝ} (hx : x ≤ R) : cutoffRamp R x = 1 := by
  have ht : max (0 : ℝ) (min 1 (x - R)) = 0 :=
    max_eq_left (min_le_of_right_le (sub_nonpos.mpr hx))
  simp [cutoffRamp_def, ht]

/-- `cutoffRamp R` vanishes on `[R + 1, ∞)`. -/
theorem cutoffRamp_eq_zero_of_ge {R x : ℝ} (hx : R + 1 ≤ x) : cutoffRamp R x = 0 := by
  have ht : max (0 : ℝ) (min 1 (x - R)) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  rw [cutoffRamp_def, ht]
  norm_num

/-- `cutoffRamp R x` lies in `[0, 1]` for all `R, x : ℝ`. -/
theorem cutoffRamp_mem_Icc (R x : ℝ) : cutoffRamp R x ∈ Set.Icc (0 : ℝ) 1 := by
  set t : ℝ := max 0 (min 1 (x - R))
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  rw [cutoffRamp_def]
  constructor
  · have hfac : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · have hfac : 1 - (1 - 3 * t ^ 2 + 2 * t ^ 3) = t ^ 2 * (3 - 2 * t) := by ring
    have hnn : 0 ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private lemma hasDerivAt_hermitePoly (R x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 - 3 * (y - R) ^ 2 + 2 * (y - R) ^ 3)
      (-(6 * (x - R) * (1 - (x - R)))) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - R) 1 x := (hasDerivAt_id x).sub_const R
  have h2 := (hasDerivAt_const x (3 : ℝ)).fun_mul (hsub.fun_pow 2)
  have h3 := (hasDerivAt_const x (2 : ℝ)).fun_mul (hsub.fun_pow 3)
  exact (((hasDerivAt_const x (1 : ℝ)).sub h2).add h3).congr_deriv (by ring)

/-- `cutoffRamp R` has derivative `cutoffRampDeriv R x` at every point `x : ℝ`. -/
theorem hasDerivAt_cutoffRamp (R x : ℝ) :
    HasDerivAt (cutoffRamp R) (cutoffRampDeriv R x) x := by
  rcases lt_trichotomy x R with hxlt | hxR | hxgt
  · have heq : cutoffRamp R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hxlt) fun _ hy ↦ cutoffRamp_eq_one_of_le (le_of_lt hy)
    have ht : max (0 : ℝ) (min 1 (x - R)) = 0 :=
      max_eq_left (min_le_of_right_le (sub_nonpos.mpr hxlt.le))
    rw [cutoffRampDeriv_def, ht, mul_zero, zero_mul, neg_zero]
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq heq
  · subst hxR
    have hd : cutoffRampDeriv x x = 0 := by simp [cutoffRampDeriv_def]
    rw [hd]
    have hpoly : HasDerivAt (fun y : ℝ ↦ 1 - 3 * (y - x) ^ 2 + 2 * (y - x) ^ 3) 0 x := by
      simpa using hasDerivAt_hermitePoly x x
    rw [hasDerivAt_iff_isLittleO] at hpoly ⊢
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hpoly
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with y hy
    rw [one_mul, cutoffRamp_eq_one_of_le le_rfl]
    simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
      sub_zero, add_zero, smul_zero]
    by_cases hyx : y ≤ x
    · rw [cutoffRamp_eq_one_of_le hyx, sub_self, norm_zero]
      exact norm_nonneg _
    · push Not at hyx
      have ht : max (0 : ℝ) (min 1 (y - x)) = y - x := by
        rw [min_eq_right (by linarith [hy.2]), max_eq_right (by linarith)]
      rw [cutoffRamp_def, ht]
  · rcases lt_trichotomy x (R + 1) with hxlt1 | hxR1 | hxgt1
    · have heq : cutoffRamp R =ᶠ[𝓝 x]
          fun y ↦ 1 - 3 * (y - R) ^ 2 + 2 * (y - R) ^ 3 := by
        refine Filter.mem_of_superset (Ioo_mem_nhds hxgt hxlt1) fun y hy ↦ ?_
        change cutoffRamp R y = 1 - 3 * (y - R) ^ 2 + 2 * (y - R) ^ 3
        have ht : max (0 : ℝ) (min 1 (y - R)) = y - R := by
          rw [min_eq_right (by linarith [hy.2]), max_eq_right (by linarith [hy.1])]
        rw [cutoffRamp_def, ht]
      have ht : max (0 : ℝ) (min 1 (x - R)) = x - R := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [cutoffRampDeriv_def, ht]
      exact (hasDerivAt_hermitePoly R x).congr_of_eventuallyEq heq
    · subst hxR1
      have hd : cutoffRampDeriv R (R + 1) = 0 := by
        have ht : max (0 : ℝ) (min 1 (R + 1 - R)) = 1 := by
          rw [show R + 1 - R = 1 by ring, min_self, max_eq_right (by norm_num)]
        rw [cutoffRampDeriv_def, ht]; ring
      rw [hd]
      have hpoly : HasDerivAt (fun y : ℝ ↦ 1 - 3 * (y - R) ^ 2 + 2 * (y - R) ^ 3) 0 (R + 1) := by
        convert hasDerivAt_hermitePoly R (R + 1) using 1; ring
      rw [hasDerivAt_iff_isLittleO] at hpoly ⊢
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hpoly
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Ioo_mem_nhds (by linarith : R < R + 1)
          (by linarith : R + 1 < R + 2)] with y hy
      rw [one_mul, cutoffRamp_eq_zero_of_ge le_rfl]
      have hval : 1 - 3 * (R + 1 - R) ^ 2 + 2 * (R + 1 - R) ^ 3 = 0 := by ring
      rw [hval]
      simp only [sub_zero, smul_zero]
      by_cases hyR1 : R + 1 ≤ y
      · rw [cutoffRamp_eq_zero_of_ge hyR1, norm_zero]; exact norm_nonneg _
      · push Not at hyR1
        have ht : max (0 : ℝ) (min 1 (y - R)) = y - R := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith [hy.1])]
        rw [cutoffRamp_def, ht]
    · have heq : cutoffRamp R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hxgt1) fun _ hy ↦
          cutoffRamp_eq_zero_of_ge (le_of_lt hy)
      have ht : max (0 : ℝ) (min 1 (x - R)) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      rw [cutoffRampDeriv_def, ht, sub_self, mul_zero, neg_zero]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

/-- Pointwise evaluation of `deriv (cutoffRamp R)`. -/
theorem deriv_cutoffRamp (R x : ℝ) : deriv (cutoffRamp R) x = cutoffRampDeriv R x :=
  (hasDerivAt_cutoffRamp R x).deriv

/-- `cutoffRamp R` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_cutoffRamp (R : ℝ) : ContDiff ℝ 1 (cutoffRamp R) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_cutoffRamp R x).differentiableAt, ?_⟩
  rw [show deriv (cutoffRamp R) = cutoffRampDeriv R from funext (deriv_cutoffRamp R)]
  unfold cutoffRampDeriv
  fun_prop

/-- Uniform gradient bound `|deriv (cutoffRamp R) x| ≤ 3 / 2` independent of `R` and `x`. -/
theorem abs_deriv_cutoffRamp_le (R x : ℝ) : |deriv (cutoffRamp R) x| ≤ 3 / 2 := by
  rw [deriv_cutoffRamp, cutoffRampDeriv_def]
  set t : ℝ := max 0 (min 1 (x - R))
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (t - 1 / 2)]

/-- Pointwise convergence `cutoffRamp R x → 1` as `R → ∞`. -/
theorem tendsto_cutoffRamp_atTop (x : ℝ) :
    Tendsto (fun R : ℝ ↦ cutoffRamp R x) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop x).mono fun _ hR ↦
    (cutoffRamp_eq_one_of_le hR).symm

/-- Pointwise convergence `deriv (cutoffRamp R) x → 0` as `R → ∞`. -/
theorem tendsto_deriv_cutoffRamp_atTop (x : ℝ) :
    Tendsto (fun R : ℝ ↦ deriv (cutoffRamp R) x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' <| (eventually_ge_atTop x).mono fun R hR ↦ ?_
  dsimp only
  rw [deriv_cutoffRamp, cutoffRampDeriv_def]
  have ht : max (0 : ℝ) (min 1 (x - R)) = 0 :=
    max_eq_left (min_le_of_right_le (sub_nonpos.mpr hR))
  simp [ht]

/-- Convergence of spatial cutoff pairings to total mass as `R → ∞`. -/
theorem tendsto_integral_mul_cutoffRamp (f : DamageDensity) :
    Tendsto (fun R : ℝ ↦ ∫ x in Set.Ici (0 : ℝ), (f : ℝ → ℝ) x * cutoffRamp R x)
      atTop (𝓝 (totalMass f)) := by
  rw [totalMass_def]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖(f : ℝ → ℝ) x‖) ?_ ?_ (L1.integrable_coeFn f).norm ?_
  · exact Eventually.of_forall fun R ↦
      (Lp.aestronglyMeasurable f).mul (contDiff_cutoffRamp R).continuous.aestronglyMeasurable
  · refine Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ ?_
    have hmem := cutoffRamp_mem_Icc R x
    rw [norm_mul, Real.norm_of_nonneg hmem.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hmem.2
  · exact Eventually.of_forall fun x ↦ by
      simpa only [mul_one] using (tendsto_cutoffRamp_atTop x).const_mul ((f : ℝ → ℝ) x)

/-- Vanishing of the spatial transport cutoff pairing as `R → ∞` for every fixed
$f \in L^1([0, \infty))$ (`lem:boundary_flux`, `app:eq:flux_zero`). -/
theorem tendsto_transport_cutoff_flux_zero (v : ℝ) (f : DamageDensity) :
    Tendsto (fun R : ℝ ↦ v * ∫ x in Set.Ici (0 : ℝ), (f : ℝ → ℝ) x * deriv (cutoffRamp R) x)
      atTop (𝓝 0) := by
  have hint : Tendsto
      (fun R : ℝ ↦ ∫ x in Set.Ici (0 : ℝ), (f : ℝ → ℝ) x * deriv (cutoffRamp R) x)
      atTop (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := damageMeasure) (l := atTop)
        (F := fun R x ↦ (f : ℝ → ℝ) x * deriv (cutoffRamp R) x) (f := fun _ ↦ (0 : ℝ))
        (fun x ↦ (3 / 2 : ℝ) * ‖(f : ℝ → ℝ) x‖)
        (Eventually.of_forall fun R ↦ (Lp.aestronglyMeasurable f).mul
          (contDiff_one_iff_deriv.mp (contDiff_cutoffRamp R)).2.aestronglyMeasurable)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs, mul_comm (3 / 2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (abs_deriv_cutoffRamp_le R x) (abs_nonneg _))
        ((L1.integrable_coeFn f).norm.const_mul (3 / 2))
        (Eventually.of_forall fun x ↦ by
          simpa only [mul_zero] using (tendsto_deriv_cutoffRamp_atTop x).const_mul ((f : ℝ → ℝ) x))
  simpa only [mul_zero] using hint.const_mul v

/-- Integrated weak formulation of $\partial_t u + v \partial_x u = g$ on
$[0, T] \times [0, \infty)$ with homogeneous inflow boundary condition $u(t, 0) = 0$
(`lem:boundary_flux`). -/
def IsWeakTransportSol (v T : ℝ) (u g : ℝ → DamageDensity) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → (∃ B : ℝ, ∀ x ≥ B, φ x = 0) →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ x in Set.Ici (0 : ℝ), (u t : ℝ → ℝ) x * φ x) -
        (∫ x in Set.Ici (0 : ℝ), (u 0 : ℝ → ℝ) x * φ x) =
      v * (∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (u s : ℝ → ℝ) x * deriv φ x) +
        ∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (g s : ℝ → ℝ) x * φ x

/-- Definitional unfolding of `IsWeakTransportSol`. -/
theorem isWeakTransportSol_def (v T : ℝ) (u g : ℝ → DamageDensity) :
    IsWeakTransportSol v T u g ↔
      ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → (∃ B : ℝ, ∀ x ≥ B, φ x = 0) →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          (∫ x in Set.Ici (0 : ℝ), (u t : ℝ → ℝ) x * φ x) -
            (∫ x in Set.Ici (0 : ℝ), (u 0 : ℝ → ℝ) x * φ x) =
          v * (∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (u s : ℝ → ℝ) x * deriv φ x) +
            ∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (g s : ℝ → ℝ) x * φ x :=
  Iff.rfl

private noncomputable def weightedIntegralCLM (w : ℝ → ℝ)
    (hw : AEStronglyMeasurable w damageMeasure) (C : ℝ)
    (hbd : ∀ᵐ x ∂damageMeasure, ‖w x‖ ≤ C) : DamageDensity →L[ℝ] ℝ :=
  totalMassCLM.comp (mulBoundedCLM w hw C hbd)

private lemma weightedIntegralCLM_apply {w : ℝ → ℝ} (hw : AEStronglyMeasurable w damageMeasure)
    {C : ℝ} (hbd : ∀ᵐ x ∂damageMeasure, ‖w x‖ ≤ C) (f : DamageDensity) :
    weightedIntegralCLM w hw C hbd f = ∫ x in Set.Ici (0 : ℝ), (f : ℝ → ℝ) x * w x := by
  simp only [weightedIntegralCLM, ContinuousLinearMap.comp_apply, totalMassCLM_apply,
    totalMass_mulBoundedCLM]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma norm_weightedIntegralCLM_le {w : ℝ → ℝ} (hw : AEStronglyMeasurable w damageMeasure)
    {C : ℝ} (hbd : ∀ᵐ x ∂damageMeasure, ‖w x‖ ≤ C) (f : DamageDensity) :
    ‖weightedIntegralCLM w hw C hbd f‖ ≤ C * ‖f‖ := by
  have h1 := abs_totalMass_le_norm (mulBoundedCLM w hw C hbd f)
  have h2 := norm_mulBoundedCLM_le hw hbd f
  simpa only [weightedIntegralCLM, ContinuousLinearMap.comp_apply, totalMassCLM_apply,
    Real.norm_eq_abs] using h1.trans h2

/-- Vanishing of the time-integrated transport boundary flux in the cutoff limit `R → ∞`
(`lem:boundary_flux`, `app:eq:flux_zero`). -/
theorem tendsto_integrated_transport_flux_zero {v T : ℝ} {u : ℝ → DamageDensity}
    (hu : ContinuousOn u (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Tendsto
      (fun R : ℝ ↦
        v * ∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (u s : ℝ → ℝ) x * deriv (cutoffRamp R) x)
      atTop (𝓝 0) := by
  have hu_t : ContinuousOn u (Set.Icc 0 t) := hu.mono (Set.Icc_subset_Icc_right ht.2)
  have hint_norm : Integrable (fun s ↦ (3 / 2 : ℝ) * ‖u s‖) (volume.restrict (Set.Ioc 0 t)) :=
    (hu_t.norm.intervalIntegrable_of_Icc ht.1).1.const_mul (3 / 2)
  let L : ℝ → DamageDensity →L[ℝ] ℝ := fun R ↦
    weightedIntegralCLM (deriv (cutoffRamp R))
      (contDiff_one_iff_deriv.mp (contDiff_cutoffRamp R)).2.aestronglyMeasurable (3 / 2)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_deriv_cutoffRamp_le R x)
  have hint : Tendsto (fun R : ℝ ↦ ∫ s in Set.Ioc (0 : ℝ) t, L R (u s)) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) (l := atTop)
        (F := fun R s ↦ L R (u s)) (f := fun _ ↦ (0 : ℝ))
        (fun s ↦ (3 / 2 : ℝ) * ‖u s‖)
        (Eventually.of_forall fun R ↦
          (((L R).continuous.comp_continuousOn hu_t).mono
            Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun s ↦
          norm_weightedIntegralCLM_le _ _ (u s))
        hint_norm
        (Eventually.of_forall fun s ↦ by
          simpa only [one_mul, L, weightedIntegralCLM_apply] using
            tendsto_transport_cutoff_flux_zero 1 (u s))
  have heq : (fun R : ℝ ↦ v * ∫ s in (0 : ℝ)..t,
      ∫ x in Set.Ici (0 : ℝ), (u s : ℝ → ℝ) x * deriv (cutoffRamp R) x) =
      fun R ↦ v * ∫ s in Set.Ioc (0 : ℝ) t, L R (u s) := by
    ext R
    rw [intervalIntegral.integral_of_le ht.1]
    simp_rw [L, weightedIntegralCLM_apply]
  rw [heq]
  simpa only [mul_zero] using hint.const_mul v

/-- Boundary flux cancellation (`lem:boundary_flux`): for any weak transport solution
$\partial_t u + v \partial_x u = g$ with homogeneous inflow $u(t, 0) = 0$, $u \in C([0, T]; L^1)$,
and $g \in L^1((0, T); L^1)$, passing `R → ∞` against the $C^1$ cutoff family `cutoffRamp R`
shows both (1) the integrated transport boundary flux vanishes and (2) the exact total-mass
balance identity $\bar{u}(t) - \bar{u}(0) = \int_0^t \bar{g}(s)\,ds$ holds for all
$t \in [0, T]$. -/
theorem weakTransport_mass_balance {v T : ℝ} {u g : ℝ → DamageDensity}
    (hsol : IsWeakTransportSol v T u g) (hu : ContinuousOn u (Set.Icc 0 T))
    (hg : IntervalIntegrable g volume 0 T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Tendsto
      (fun R : ℝ ↦
        v * ∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (u s : ℝ → ℝ) x * deriv (cutoffRamp R) x)
      atTop (𝓝 0) ∧
    totalMass (u t) - totalMass (u 0) = ∫ s in (0 : ℝ)..t, totalMass (g s) := by
  have hflux := tendsto_integrated_transport_flux_zero (v := v) hu ht
  refine ⟨hflux, ?_⟩
  have hg_t : IntervalIntegrable g volume 0 t :=
    hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1 ht.2))
  let M : ℝ → DamageDensity →L[ℝ] ℝ := fun R ↦
    weightedIntegralCLM (cutoffRamp R) (contDiff_cutoffRamp R).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        have hm := cutoffRamp_mem_Icc R x; rw [Real.norm_of_nonneg hm.1]; exact hm.2)
  have hg_src : Tendsto
      (fun R : ℝ ↦ ∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (g s : ℝ → ℝ) x * cutoffRamp R x)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, totalMass (g s))) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    have hM : (fun R : ℝ ↦ ∫ s in Set.Ioc (0 : ℝ) t,
        ∫ x in Set.Ici (0 : ℝ), (g s : ℝ → ℝ) x * cutoffRamp R x) =
        fun R ↦ ∫ s in Set.Ioc (0 : ℝ) t, M R (g s) := by
      ext R; simp_rw [M, weightedIntegralCLM_apply]
    rw [hM]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ ‖g s‖) ?_ ?_ hg_t.1.norm ?_
    · exact Eventually.of_forall fun R ↦
        (M R).continuous.comp_aestronglyMeasurable hg_t.1.aestronglyMeasurable
    · exact Eventually.of_forall fun R ↦ Eventually.of_forall fun s ↦ by
        dsimp only [M]
        have h := norm_weightedIntegralCLM_le
          (contDiff_cutoffRamp R).continuous.aestronglyMeasurable
          (C := 1) (Eventually.of_forall fun x ↦ by
            have hm := cutoffRamp_mem_Icc R x; rw [Real.norm_of_nonneg hm.1]; exact hm.2) (g s)
        simpa only [one_mul] using h
    · exact Eventually.of_forall fun s ↦ by
        simpa only [M, weightedIntegralCLM_apply] using tendsto_integral_mul_cutoffRamp (g s)
  have hlhs := (tendsto_integral_mul_cutoffRamp (u t)).sub (tendsto_integral_mul_cutoffRamp (u 0))
  have hrhs := hflux.add hg_src
  have heq : (fun R : ℝ ↦
        (∫ x in Set.Ici (0 : ℝ), (u t : ℝ → ℝ) x * cutoffRamp R x) -
          (∫ x in Set.Ici (0 : ℝ), (u 0 : ℝ → ℝ) x * cutoffRamp R x)) =
      fun R : ℝ ↦
        v * (∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (u s : ℝ → ℝ) x * deriv (cutoffRamp R) x) +
          ∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ), (g s : ℝ → ℝ) x * cutoffRamp R x := by
    ext R
    exact hsol (cutoffRamp R) (contDiff_cutoffRamp R)
      ⟨R + 1, fun _ hx ↦ cutoffRamp_eq_zero_of_ge hx⟩ t ht
  rw [heq] at hlhs
  simpa only [zero_add] using tendsto_nhds_unique hlhs hrhs

/-! ### Concrete Nontrivial Witness for `IsWeakTransportSol` -/

private lemma integral_charShift_unitInterval_mul {a : ℝ} (ha : 0 ≤ a) (ψ : ℝ → ℝ) :
    ∫ x in Set.Ici (0 : ℝ), (charShift a unitIntervalDensity : ℝ → ℝ) x * ψ x =
      ∫ x in a..(a + 1), ψ x := by
  have hunit : (unitIntervalDensity : ℝ → ℝ) =ᵐ[damageMeasure]
      (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ) :=
    indicatorConstLp_coeFn
  have hunit_vol : ∀ᵐ x ∂volume, 0 ≤ -a + x →
      (unitIntervalDensity : ℝ → ℝ) (-a + x) =
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (-a + x) :=
    (measurePreserving_add_left volume (-a)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ici).mp hunit)
  have hae : (fun x ↦ (charShift a unitIntervalDensity : ℝ → ℝ) x * ψ x) =ᵐ[damageMeasure]
      (Set.Icc a (a + 1)).indicator ψ := by
    filter_upwards [charShift_ae_eq a unitIntervalDensity,
      ae_restrict_of_ae hunit_vol] with x hx1 hx2
    rw [hx1]
    by_cases hax : a ≤ x
    · rw [ite_eq_left hax, sub_eq_neg_add, hx2 (by linarith)]
      by_cases hx1' : x ≤ a + 1
      · rw [Set.indicator_of_mem (show -a + x ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩),
          Set.indicator_of_mem (show x ∈ Set.Icc a (a + 1) from ⟨hax, hx1'⟩), one_mul]
      · rw [Set.indicator_of_notMem (show -a + x ∉ Set.Icc (0 : ℝ) 1 from
              fun h ↦ hx1' (by linarith [h.2])),
          Set.indicator_of_notMem (show x ∉ Set.Icc a (a + 1) from fun h ↦ hx1' h.2), zero_mul]
    · rw [ite_eq_right hax,
        Set.indicator_of_notMem (show x ∉ Set.Icc a (a + 1) from fun h ↦ hax h.1), zero_mul]
  have hsub : Set.Icc a (a + 1) ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ ha.trans hx.1
  calc
    ∫ x in Set.Ici (0 : ℝ), (charShift a unitIntervalDensity : ℝ → ℝ) x * ψ x
        = ∫ x in Set.Ici (0 : ℝ), (Set.Icc a (a + 1)).indicator ψ x :=
      integral_congr_ae hae
    _ = ∫ x in Set.Icc a (a + 1), ψ x := by
      rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr hsub]
    _ = ∫ x in Set.Ioc a (a + 1), ψ x := integral_Icc_eq_integral_Ioc
    _ = ∫ x in a..(a + 1), ψ x := (intervalIntegral.integral_of_le (by linarith)).symm

/-- Non-vacuous PDE witness: pure shifted transport $u(t) = S_{vt}\mathbf{1}_{[0, 1]}$ with
nonnegative speed $v \ge 0$ and zero source $g \equiv 0$ satisfies `IsWeakTransportSol`. -/
theorem isWeakTransportSol_charShift_unitIntervalDensity {v T : ℝ} (hv : 0 ≤ v) :
    IsWeakTransportSol v T (fun t ↦ charShift (v * t) unitIntervalDensity) 0 := by
  intro φ hφ _ t ht
  have hdiff : ∀ x, DifferentiableAt ℝ φ x := fun x ↦ (contDiff_one_iff_deriv.mp hφ).1 x
  have hcont_φ : Continuous φ := hφ.continuous
  have hcont_dφ : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
  have hzero : ∫ s in (0 : ℝ)..t, ∫ x in Set.Ici (0 : ℝ),
      (((0 : ℝ → DamageDensity) s : DamageDensity) : ℝ → ℝ) x * φ x = 0 := by
    have hae : ∫ x in Set.Ici (0 : ℝ), ((0 : DamageDensity) : ℝ → ℝ) x * φ x = 0 := by
      rw [integral_congr_ae ((Lp.coeFn_zero ℝ 1 damageMeasure).mono fun x hx ↦ by
        rw [hx, Pi.zero_apply, zero_mul])]
      simp
    simp only [Pi.zero_apply, hae, intervalIntegral.integral_zero]
  dsimp only
  rw [hzero, add_zero, mul_zero, integral_charShift_unitInterval_mul (mul_nonneg hv ht.1),
    integral_charShift_unitInterval_mul le_rfl, zero_add]
  have hinner : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      ∫ x in Set.Ici (0 : ℝ), (charShift (v * s) unitIntervalDensity : ℝ → ℝ) x * deriv φ x =
        φ (v * s + 1) - φ (v * s) := by
    intro s hs
    have hs0 : 0 ≤ s := by rw [Set.uIcc_of_le ht.1] at hs; exact hs.1
    rw [integral_charShift_unitInterval_mul (mul_nonneg hv hs0)]
    exact intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff x)
      (hcont_dφ.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr hinner]
  have hint1 : IntervalIntegrable (fun s ↦ φ (v * s + 1)) volume 0 t :=
    (hcont_φ.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable
      0 t
  have hint2 : IntervalIntegrable (fun s ↦ φ (v * s)) volume 0 t :=
    (hcont_φ.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_sub hint1 hint2, mul_sub]
  have hsub1 : v * ∫ s in (0 : ℝ)..t, φ (v * s + 1) = ∫ y in (1 : ℝ)..(v * t + 1), φ y := by
    simpa only [smul_eq_mul, mul_zero, zero_add] using
      intervalIntegral.smul_integral_comp_mul_add (f := φ) (a := 0) (b := t) v 1
  have hsub2 : v * ∫ s in (0 : ℝ)..t, φ (v * s) = ∫ y in (0 : ℝ)..(v * t), φ y := by
    simpa only [smul_eq_mul, mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left (f := φ) (a := 0) (b := t) v
  rw [hsub1, hsub2]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_φ.intervalIntegrable (μ := volume) 0 1)
    (hcont_φ.intervalIntegrable (μ := volume) 1 (v * t + 1))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_φ.intervalIntegrable (μ := volume) 0 (v * t))
    (hcont_φ.intervalIntegrable (μ := volume) (v * t) (v * t + 1))
  linarith

/-- End-to-end non-vacuity check: `weakTransport_mass_balance` applies jointly to the nontrivial
shifted transport witness `u t := charShift (v * t) unitIntervalDensity` (`v > 0`, `T ≥ 0`) on
the nonempty horizon `[0, T]` and yields constant unit mass. -/
theorem charShift_unitIntervalDensity_mass_balance {v T : ℝ} (hv : 0 < v) (hT : 0 ≤ T) :
    let u : ℝ → DamageDensity := fun t ↦ charShift (v * t) unitIntervalDensity
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) T ∧ u 0 ≠ 0 ∧ IsWeakTransportSol v T u 0 ∧
      ContinuousOn u (Set.Icc 0 T) ∧ IntervalIntegrable (0 : ℝ → DamageDensity) volume 0 T ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, totalMass (u t) = 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ charShift (v * t) unitIntervalDensity) (Set.Icc 0 T) :=
    (continuous_charShift.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const)).continuousOn
  refine ⟨⟨le_rfl, hT⟩, by simpa using unitIntervalDensity_ne_zero,
    isWeakTransportSol_charShift_unitIntervalDensity hv.le, hcont, intervalIntegrable_const, ?_⟩
  intro t ht
  have hbal := (weakTransport_mass_balance
    (isWeakTransportSol_charShift_unitIntervalDensity hv.le) hcont intervalIntegrable_const ht).2
  have h0 : totalMass (charShift (v * 0) unitIntervalDensity) = 1 := by
    simp [totalMass_unitIntervalDensity]
  have hg0 : ∫ s in (0 : ℝ)..t, totalMass ((0 : ℝ → DamageDensity) s) = 0 := by simp
  linarith [hbal, h0, hg0]

attribute [nolint defsWithUnderscore]
  InheritanceKernel.α₁ InheritanceKernel.α₂
  InheritanceKernel.β₁ InheritanceKernel.β₂
  InheritanceKernel.γ₁ InheritanceKernel.γ₂
  symmInheritanceKernel birthP birthW cutoffRamp cutoffRampDeriv
  IsWeakTransportSol

end Papers.arxiv_2603_12713

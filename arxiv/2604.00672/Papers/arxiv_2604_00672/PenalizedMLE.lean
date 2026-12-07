module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyad Ahmed, Paul Sheridan, Michael
   McIsaac, Aitazaz A. Farooque, "Common TF-IDF variants arise as key components in the test
   statistic of a penalized likelihood-ratio test for word burstiness", arXiv:2604.00672 (v2),
   https://arxiv.org/abs/2604.00672. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00672.PenalizedObjective
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Penalized Maximum Likelihood Estimation for the Approximate Beta-Binomial Model

This module formalizes the first-order partial derivatives, stationary-point characterization,
closed-form penalized maximum likelihood estimators (Claim 2), and global strict optimality and
uniqueness on $(0, \infty)^2$ for the approximate penalized beta-binomial language model from
Section 4.4 of Ahmed, Sheridan, McIsaac, and Farooque (`arXiv:2604.00672v2`).

## Main declarations

* `Papers.arxiv_2604_00672.hasDerivAt_approxCollLogLik_fst` and
  `hasDerivAt_approxCollLogLik_snd`: partial derivatives of `approxCollLogLik` with respect to
  $\alpha_i$ and $\alpha_{\neg i}$.
* `Papers.arxiv_2604_00672.penalizedPrecisionMLE`, `penalizedTargetMLE`, and
  `penalizedCompMLE`: closed-form penalized maximum likelihood estimates $\hat{\alpha}_{0i}$,
  $\hat{\alpha}_i$, and $\hat{\alpha}_{\neg i}$.
* `Papers.arxiv_2604_00672.penalizedMLE_eq_implicit_formula` and
  `approxCollLogLik_score_eq_zero_iff`: implicit fixed-point representation and exact equivalence
  between vanishing of the score vector on $(0, \infty)^2$ and the closed-form penalized MLEs.
* `Papers.arxiv_2604_00672.approxCollLogLik_le_penalizedMLE`,
  `approxCollLogLik_eq_penalizedMLE_iff`, `approxPenalizedLikelihood_le_penalizedMLE`, and
  `approxPenalizedLikelihood_eq_penalizedMLE_iff`: global strict optimality and uniqueness of
  $(\hat{\alpha}_i, \hat{\alpha}_{\neg i})$ on $(0, \infty)^2$ for both log-likelihood and
  likelihood.

## Source correspondence

* Section 4.4 (`\label{sec:gbb-mles}`, Claim 2 `\label{claim:cl2}`,
  Eqs. `\label{eq:bcb-penalized-mles}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00672

section PenalizedMLE

variable {m d : ℕ}

/-- Partial derivative of the approximate penalized collection log-likelihood with respect to the
target concentration parameter $\alpha_i > 0$ (holding $\alpha_{\neg i} > 0$ fixed):
$$\frac{\partial \ell(\mathcal{C}_i)}{\partial \alpha_i} =
  \frac{b_i}{\alpha_i} - \frac{n}{\alpha_i + \alpha_{\neg i}} +
  \frac{\mu^2 - \sigma^2}{\sigma^2 (\alpha_i + \alpha_{\neg i})} - \frac{\mu}{\sigma^2}.$$ -/
theorem hasDerivAt_approxCollLogLik_fst (n : Fin m → Fin d → ℕ) (i : Fin m)
    {α_i α_neg μ σsq : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) (hμ : 0 < μ) (hσ : 0 < σsq) :
    HasDerivAt (fun x ↦ approxCollLogLik n i x α_neg μ σsq)
      ((docFreq n i : ℝ) / α_i - (totalFreq n : ℝ) / (α_i + α_neg) +
        (μ ^ 2 - σsq) / (σsq * (α_i + α_neg)) - μ / σsq) α_i := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have h_eq : ∀ᶠ x : ℝ in nhds α_i,
      approxCollLogLik n i x α_neg μ σsq =
        (dataLogConst n i + (compCollFreq n i : ℝ) * Real.log α_neg +
            (μ ^ 2 / σsq) * Real.log (μ / σsq) - Real.log (Real.Gamma (μ ^ 2 / σsq))) +
          ((docFreq n i : ℝ) * Real.log x +
            ((μ ^ 2 / σsq - 1 - (totalFreq n : ℝ)) * Real.log (x + α_neg) -
              (μ / σsq) * (x + α_neg))) := by
    filter_upwards [lt_mem_nhds ha] with x hx
    have hxb : 0 < x + α_neg := add_pos hx hb
    rw [approxCollLogLik_def, unpenalizedCollLogLik_eq_collected, log_gammaPenaltyPDF_eq hμ hσ hxb]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hd_x : HasDerivAt (fun x : ℝ ↦ (docFreq n i : ℝ) * Real.log x)
      ((docFreq n i : ℝ) * α_i⁻¹) α_i :=
    (Real.hasDerivAt_log ha.ne').const_mul _
  have hd_sum : HasDerivAt (fun x : ℝ ↦ x + α_neg) 1 α_i :=
    (hasDerivAt_id α_i).add_const α_neg
  have hd_log_sum : HasDerivAt
      (fun x : ℝ ↦ (μ ^ 2 / σsq - 1 - (totalFreq n : ℝ)) * Real.log (x + α_neg))
      ((μ ^ 2 / σsq - 1 - (totalFreq n : ℝ)) * (α_i + α_neg)⁻¹) α_i := by
    simpa [mul_one] using ((Real.hasDerivAt_log hab.ne').comp α_i hd_sum).const_mul
      (μ ^ 2 / σsq - 1 - (totalFreq n : ℝ))
  have hd_lin : HasDerivAt (fun x : ℝ ↦ (μ / σsq) * (x + α_neg)) (μ / σsq) α_i := by
    simpa [mul_one] using hd_sum.const_mul (μ / σsq)
  have hd_all := (hd_x.add (hd_log_sum.sub hd_lin)).const_add
    (dataLogConst n i + (compCollFreq n i : ℝ) * Real.log α_neg +
      (μ ^ 2 / σsq) * Real.log (μ / σsq) - Real.log (Real.Gamma (μ ^ 2 / σsq)))
  refine hd_all.congr_deriv ?_
  have hσ_ne : σsq ≠ 0 := hσ.ne'
  have ha_ne : α_i ≠ 0 := ha.ne'
  have hab_ne : α_i + α_neg ≠ 0 := hab.ne'
  field_simp
  ring

/-- Partial derivative of the approximate penalized collection log-likelihood with respect to the
complement concentration parameter $\alpha_{\neg i} > 0$ (holding $\alpha_i > 0$ fixed):
$$\frac{\partial \ell(\mathcal{C}_i)}{\partial \alpha_{\neg i}} =
  \frac{n_{\neg i}}{\alpha_{\neg i}} - \frac{n}{\alpha_i + \alpha_{\neg i}} +
  \frac{\mu^2 - \sigma^2}{\sigma^2 (\alpha_i + \alpha_{\neg i})} - \frac{\mu}{\sigma^2}.$$ -/
theorem hasDerivAt_approxCollLogLik_snd (n : Fin m → Fin d → ℕ) (i : Fin m)
    {α_i α_neg μ σsq : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) (hμ : 0 < μ) (hσ : 0 < σsq) :
    HasDerivAt (fun y ↦ approxCollLogLik n i α_i y μ σsq)
      ((compCollFreq n i : ℝ) / α_neg - (totalFreq n : ℝ) / (α_i + α_neg) +
        (μ ^ 2 - σsq) / (σsq * (α_i + α_neg)) - μ / σsq) α_neg := by
  have hab : 0 < α_i + α_neg := add_pos ha hb
  have h_eq : ∀ᶠ y : ℝ in nhds α_neg,
      approxCollLogLik n i α_i y μ σsq =
        (dataLogConst n i + (docFreq n i : ℝ) * Real.log α_i +
            (μ ^ 2 / σsq) * Real.log (μ / σsq) - Real.log (Real.Gamma (μ ^ 2 / σsq))) +
          ((compCollFreq n i : ℝ) * Real.log y +
            ((μ ^ 2 / σsq - 1 - (totalFreq n : ℝ)) * Real.log (α_i + y) -
              (μ / σsq) * (α_i + y))) := by
    filter_upwards [lt_mem_nhds hb] with y hy
    have hay : 0 < α_i + y := add_pos ha hy
    rw [approxCollLogLik_def, unpenalizedCollLogLik_eq_collected, log_gammaPenaltyPDF_eq hμ hσ hay]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hd_y : HasDerivAt (fun y : ℝ ↦ (compCollFreq n i : ℝ) * Real.log y)
      ((compCollFreq n i : ℝ) * α_neg⁻¹) α_neg :=
    (Real.hasDerivAt_log hb.ne').const_mul _
  have hd_sum : HasDerivAt (fun y : ℝ ↦ α_i + y) 1 α_neg :=
    (hasDerivAt_id α_neg).const_add α_i
  have hd_log_sum : HasDerivAt
      (fun y : ℝ ↦ (μ ^ 2 / σsq - 1 - (totalFreq n : ℝ)) * Real.log (α_i + y))
      ((μ ^ 2 / σsq - 1 - (totalFreq n : ℝ)) * (α_i + α_neg)⁻¹) α_neg := by
    simpa [mul_one] using ((Real.hasDerivAt_log hab.ne').comp α_neg hd_sum).const_mul
      (μ ^ 2 / σsq - 1 - (totalFreq n : ℝ))
  have hd_lin : HasDerivAt (fun y : ℝ ↦ (μ / σsq) * (α_i + y)) (μ / σsq) α_neg := by
    simpa [mul_one] using hd_sum.const_mul (μ / σsq)
  have hd_all := (hd_y.add (hd_log_sum.sub hd_lin)).const_add
    (dataLogConst n i + (docFreq n i : ℝ) * Real.log α_i +
      (μ ^ 2 / σsq) * Real.log (μ / σsq) - Real.log (Real.Gamma (μ ^ 2 / σsq)))
  refine hd_all.congr_deriv ?_
  have hσ_ne : σsq ≠ 0 := hσ.ne'
  have hb_ne : α_neg ≠ 0 := hb.ne'
  have hab_ne : α_i + α_neg ≠ 0 := hab.ne'
  field_simp
  ring

/-- Penalized maximum likelihood estimate $\hat{\alpha}_{0i}$ of the precision parameter:
$$\hat{\alpha}_{0i} = \frac{\sigma^2}{\mu} \left(b_i - n_i - 1 + \frac{\mu^2}{\sigma^2}\right).$$ -/
noncomputable def penalizedPrecisionMLE (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σsq : ℝ) : ℝ :=
  (σsq / μ) * ((docFreq n i : ℝ) - (collFreq n i : ℝ) - 1 + μ ^ 2 / σsq)

/-- Unfolding lemma for `penalizedPrecisionMLE`. -/
theorem penalizedPrecisionMLE_def (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σsq : ℝ) :
    penalizedPrecisionMLE n i μ σsq =
      (σsq / μ) * ((docFreq n i : ℝ) - (collFreq n i : ℝ) - 1 + μ ^ 2 / σsq) := by
  rfl

/-- Penalized maximum likelihood estimate $\hat{\alpha}_i$ of the target concentration parameter:
$$\hat{\alpha}_i = \hat{\alpha}_{0i} \frac{b_i}{b_i + n_{\neg i}}.$$ -/
noncomputable def penalizedTargetMLE (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σsq : ℝ) : ℝ :=
  penalizedPrecisionMLE n i μ σsq *
    ((docFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)))

/-- Unfolding lemma for `penalizedTargetMLE`. -/
theorem penalizedTargetMLE_def (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σsq : ℝ) :
    penalizedTargetMLE n i μ σsq =
      penalizedPrecisionMLE n i μ σsq *
        ((docFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) := by
  rfl

/-- Penalized maximum likelihood estimate $\hat{\alpha}_{\neg i}$ of the complement concentration
parameter:
$$\hat{\alpha}_{\neg i} = \hat{\alpha}_{0i} \frac{n_{\neg i}}{b_i + n_{\neg i}}.$$ -/
noncomputable def penalizedCompMLE (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σsq : ℝ) : ℝ :=
  penalizedPrecisionMLE n i μ σsq *
    ((compCollFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)))

/-- Unfolding lemma for `penalizedCompMLE`. -/
theorem penalizedCompMLE_def (n : Fin m → Fin d → ℕ) (i : Fin m) (μ σsq : ℝ) :
    penalizedCompMLE n i μ σsq =
      penalizedPrecisionMLE n i μ σsq *
        ((compCollFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) := by
  rfl

/-- Positivity criterion for $\hat{\alpha}_{0i}$: for $\mu > 0$ and $\sigma^2 > 0$,
$\hat{\alpha}_{0i} > 0$ if and only if $\mu^2 / \sigma^2 > r_i = n_i - b_i + 1$. -/
theorem penalizedPrecisionMLE_pos_iff (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq) :
    0 < penalizedPrecisionMLE n i μ σsq ↔ (rIndex n i : ℝ) < μ ^ 2 / σsq := by
  rw [penalizedPrecisionMLE_def, rIndex_cast_eq, mul_pos_iff_of_pos_left (div_pos hσ hμ)]
  constructor <;> intro h <;> linarith

/-- Sum identity $\hat{\alpha}_i + \hat{\alpha}_{\neg i} = \hat{\alpha}_{0i}$ whenever
$b_i + n_{\neg i} \ne 0$. -/
theorem penalizedTargetMLE_add_penalizedCompMLE (n : Fin m → Fin d → ℕ) (i : Fin m)
    (μ σsq : ℝ) (hsum : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0) :
    penalizedTargetMLE n i μ σsq + penalizedCompMLE n i μ σsq =
      penalizedPrecisionMLE n i μ σsq := by
  rw [penalizedTargetMLE_def, penalizedCompMLE_def]
  field_simp

/-- Positivity of $\hat{\alpha}_i$ when $b_i > 0$ and $\hat{\alpha}_{0i} > 0$. -/
theorem penalizedTargetMLE_pos (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq : ℝ} (hb : 0 < docFreq n i) (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq) :
    0 < penalizedTargetMLE n i μ σsq := by
  rw [penalizedTargetMLE_def]
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hnc : (0 : ℝ) ≤ (compCollFreq n i : ℝ) := Nat.cast_nonneg _
  exact mul_pos hα₀ (div_pos hb' (by linarith))

/-- Positivity of $\hat{\alpha}_{\neg i}$ when $n_{\neg i} > 0$ and $\hat{\alpha}_{0i} > 0$. -/
theorem penalizedCompMLE_pos (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq : ℝ} (hnc : 0 < compCollFreq n i) (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq) :
    0 < penalizedCompMLE n i μ σsq := by
  rw [penalizedCompMLE_def]
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  have hb : (0 : ℝ) ≤ (docFreq n i : ℝ) := Nat.cast_nonneg _
  exact mul_pos hα₀ (div_pos hnc' (by linarith))

/-- Implicit fixed-point expressions for $\hat{\alpha}_i$ and $\hat{\alpha}_{\neg i}$ in terms of
$\hat{\alpha}_{0i}$ obtained directly from setting each first-order partial derivative to zero:
$$\hat{\alpha}_i = \frac{b_i \sigma^2 \hat{\alpha}_{0i}}
    {\mu \hat{\alpha}_{0i} + n \sigma^2 - \mu^2 + \sigma^2}, \qquad
  \hat{\alpha}_{\neg i} = \frac{n_{\neg i} \sigma^2 \hat{\alpha}_{0i}}
    {\mu \hat{\alpha}_{0i} + n \sigma^2 - \mu^2 + \sigma^2}.$$ -/
theorem penalizedMLE_eq_implicit_formula (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i) :
    let α₀_hat := penalizedPrecisionMLE n i μ σsq
    penalizedTargetMLE n i μ σsq =
        ((docFreq n i : ℝ) * σsq * α₀_hat) /
          (μ * α₀_hat + (totalFreq n : ℝ) * σsq - μ ^ 2 + σsq) ∧
      penalizedCompMLE n i μ σsq =
        ((compCollFreq n i : ℝ) * σsq * α₀_hat) /
          (μ * α₀_hat + (totalFreq n : ℝ) * σsq - μ ^ 2 + σsq) := by
  intro α₀_hat
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  have hsum_ne : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0 := (add_pos hb' hnc').ne'
  have htot : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  have hden : μ * α₀_hat + (totalFreq n : ℝ) * σsq - μ ^ 2 + σsq =
      σsq * ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) := by
    dsimp only [α₀_hat, penalizedPrecisionMLE]
    rw [htot]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hσ_ne : σsq ≠ 0 := hσ.ne'
    field_simp
    ring
  rw [hden, penalizedTargetMLE_def, penalizedCompMLE_def]
  dsimp only [α₀_hat]
  have hσ_ne : σsq ≠ 0 := hσ.ne'
  constructor <;> field_simp

/-- At $(\hat{\alpha}_i, \hat{\alpha}_{\neg i})$, both partial derivatives of the approximate
penalized collection log-likelihood vanish. -/
theorem penalizedMLE_score_eq_zero (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq) :
    let α_hat := penalizedTargetMLE n i μ σsq
    let α_neg_hat := penalizedCompMLE n i μ σsq
    let α₀_hat := penalizedPrecisionMLE n i μ σsq
    (docFreq n i : ℝ) / α_hat - (totalFreq n : ℝ) / α₀_hat +
        (μ ^ 2 - σsq) / (σsq * α₀_hat) - μ / σsq = 0 ∧
      (compCollFreq n i : ℝ) / α_neg_hat - (totalFreq n : ℝ) / α₀_hat +
        (μ ^ 2 - σsq) / (σsq * α₀_hat) - μ / σsq = 0 := by
  intro α_hat α_neg_hat α₀_hat
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  have hsum_pos : 0 < (docFreq n i : ℝ) + (compCollFreq n i : ℝ) := add_pos hb' hnc'
  have htot : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  have hα₀_ne : α₀_hat ≠ 0 := hα₀.ne'
  have h_common :
      ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / α₀_hat - (totalFreq n : ℝ) / α₀_hat +
        (μ ^ 2 - σsq) / (σsq * α₀_hat) - μ / σsq = 0 := by
    rw [htot]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hσ_ne : σsq ≠ 0 := hσ.ne'
    field_simp
    have h_rate_mul' : μ * α₀_hat =
        σsq * ((docFreq n i : ℝ) - (collFreq n i : ℝ) - 1) + μ ^ 2 := by
      dsimp only [α₀_hat, penalizedPrecisionMLE]
      field_simp
    linear_combination -h_rate_mul'
  have h1 : (docFreq n i : ℝ) / α_hat =
      ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / α₀_hat := by
    dsimp only [α_hat, α₀_hat, penalizedTargetMLE]
    field_simp
  have h2 : (compCollFreq n i : ℝ) / α_neg_hat =
      ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / α₀_hat := by
    dsimp only [α_neg_hat, α₀_hat, penalizedCompMLE]
    field_simp
  exact ⟨by rw [h1]; exact h_common, by rw [h2]; exact h_common⟩

/-- Exact stationary-point characterization on $(0, \infty)^2$: for $\mu > 0$, $\sigma^2 > 0$,
$b_i > 0$, and $n_{\neg i} > 0$, both partial derivatives of `approxCollLogLik` vanish at
$(\alpha_i, \alpha_{\neg i}) \in (0, \infty)^2$ if and only if $\hat{\alpha}_{0i} > 0$,
$\alpha_i = \hat{\alpha}_i$, and $\alpha_{\neg i} = \hat{\alpha}_{\neg i}$. -/
theorem approxCollLogLik_score_eq_zero_iff (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq α_i α_neg : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (ha : 0 < α_i) (hneg : 0 < α_neg) :
    ((docFreq n i : ℝ) / α_i - (totalFreq n : ℝ) / (α_i + α_neg) +
          (μ ^ 2 - σsq) / (σsq * (α_i + α_neg)) - μ / σsq = 0 ∧
        (compCollFreq n i : ℝ) / α_neg - (totalFreq n : ℝ) / (α_i + α_neg) +
          (μ ^ 2 - σsq) / (σsq * (α_i + α_neg)) - μ / σsq = 0) ↔
      (0 < penalizedPrecisionMLE n i μ σsq ∧
        α_i = penalizedTargetMLE n i μ σsq ∧
        α_neg = penalizedCompMLE n i μ σsq) := by
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  have hsum_pos : 0 < (docFreq n i : ℝ) + (compCollFreq n i : ℝ) := add_pos hb' hnc'
  constructor
  · rintro ⟨hs1, hs2⟩
    set s := α_i + α_neg
    have hs_pos : 0 < s := add_pos ha hneg
    have ha_ne : α_i ≠ 0 := ha.ne'
    have hneg_ne : α_neg ≠ 0 := hneg.ne'
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hσ_ne : σsq ≠ 0 := hσ.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    set K := (totalFreq n : ℝ) / s - (μ ^ 2 - σsq) / (σsq * s) + μ / σsq
    have hK_a : (docFreq n i : ℝ) = K * α_i := by
      have : (docFreq n i : ℝ) / α_i = K := by dsimp only [K, s]; linarith
      exact (div_eq_iff ha_ne).mp this
    have hK_neg : (compCollFreq n i : ℝ) = K * α_neg := by
      have : (compCollFreq n i : ℝ) / α_neg = K := by dsimp only [K, s]; linarith
      exact (div_eq_iff hneg_ne).mp this
    have hKs : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) = K * s := by
      calc
        (docFreq n i : ℝ) + (compCollFreq n i : ℝ) = K * α_i + K * α_neg := by rw [hK_a, hK_neg]
        _ = K * s := by dsimp only [s]; ring
    have hK_eq : K = ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) / s :=
      (eq_div_iff hs_ne).mpr hKs.symm
    have htot : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
      exact_mod_cast (collFreq_add_compCollFreq n i).symm
    have hs_eq : s = penalizedPrecisionMLE n i μ σsq := by
      have hKs_expand : K * s = (totalFreq n : ℝ) - (μ ^ 2 - σsq) / σsq + (μ / σsq) * s := by
        dsimp only [K]
        field_simp
      have hlin : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) =
          (collFreq n i : ℝ) + (compCollFreq n i : ℝ) - (μ ^ 2 - σsq) / σsq + (μ / σsq) * s := by
        rw [hKs, hKs_expand, htot]
      rw [penalizedPrecisionMLE_def]
      field_simp at hlin ⊢
      linarith
    have hα₀_pos : 0 < penalizedPrecisionMLE n i μ σsq := hs_eq ▸ hs_pos
    have hα_i_eq : α_i = penalizedTargetMLE n i μ σsq := by
      rw [hK_eq] at hK_a
      rw [penalizedTargetMLE_def, ← hs_eq]
      have hsum_ne : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0 := hsum_pos.ne'
      field_simp at hK_a ⊢
      linarith
    have hα_neg_eq : α_neg = penalizedCompMLE n i μ σsq := by
      rw [hK_eq] at hK_neg
      rw [penalizedCompMLE_def, ← hs_eq]
      have hsum_ne : (docFreq n i : ℝ) + (compCollFreq n i : ℝ) ≠ 0 := hsum_pos.ne'
      field_simp at hK_neg ⊢
      linarith
    exact ⟨hα₀_pos, hα_i_eq, hα_neg_eq⟩
  · rintro ⟨hα₀_pos, rfl, rfl⟩
    have hsum_hat := penalizedTargetMLE_add_penalizedCompMLE n i μ σsq hsum_pos.ne'
    rw [hsum_hat]
    exact penalizedMLE_score_eq_zero n i hμ hσ hb hnc hα₀_pos

private lemma log_eq_sub_one_imp {y : ℝ} (hy : 0 < y) (h : Real.log y = y - 1) : y = 1 := by
  by_contra hne
  have hlt := Real.log_lt_sub_one_of_pos hy hne
  linarith

private lemma mul_log_sub_mul_le {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    A * Real.log x - B * x ≤ A * Real.log (A / B) - B * (A / B) := by
  have hratio : 0 < B * x / A := by positivity
  have hlog : Real.log (B * x / A) ≤ B * x / A - 1 := Real.log_le_sub_one_of_pos hratio
  have hlog_eq : Real.log x - Real.log (A / B) = Real.log (B * x / A) := by
    rw [← Real.log_div hx.ne' (div_pos hA hB).ne']
    congr 1
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hlog hA.le
  have hA_ne : A ≠ 0 := hA.ne'
  have hB_ne : B ≠ 0 := hB.ne'
  have h_id : A * (B * x / A - 1) = B * x - B * (A / B) := by
    field_simp
  have hsub := mul_sub A (Real.log x) (Real.log (A / B))
  rw [hlog_eq] at hsub
  linarith

private lemma mul_log_sub_mul_eq_iff {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    A * Real.log x - B * x = A * Real.log (A / B) - B * (A / B) ↔ x = A / B := by
  constructor
  · intro heq
    have hratio : 0 < B * x / A := by positivity
    have hlog_eq : Real.log x - Real.log (A / B) = Real.log (B * x / A) := by
      rw [← Real.log_div hx.ne' (div_pos hA hB).ne']
      congr 1
      field_simp
    have hA_ne : A ≠ 0 := hA.ne'
    have hB_ne : B ≠ 0 := hB.ne'
    have h_id : A * (B * x / A - 1) = B * x - B * (A / B) := by
      field_simp
    have hsub := mul_sub A (Real.log x) (Real.log (A / B))
    rw [hlog_eq] at hsub
    have hlog1 : Real.log (B * x / A) = B * x / A - 1 := by
      apply mul_left_cancel₀ hA_ne
      linarith
    have h1 : B * x / A = 1 := log_eq_sub_one_imp hratio hlog1
    field_simp at h1 ⊢
    linarith
  · rintro rfl
    rfl

private theorem approxCollLogLik_simplex_decomp (n : Fin m → Fin d → ℕ) (i : Fin m)
    {α_i α_neg μ σsq : ℝ} (ha : 0 < α_i) (hb : 0 < α_neg) (hμ : 0 < μ) (hσ : 0 < σsq) :
    let s := α_i + α_neg
    let u := α_i / s
    approxCollLogLik n i α_i α_neg μ σsq =
      (dataLogConst n i + (μ ^ 2 / σsq) * Real.log (μ / σsq) -
          Real.log (Real.Gamma (μ ^ 2 / σsq))) +
        ((docFreq n i : ℝ) * Real.log u + (compCollFreq n i : ℝ) * Real.log (1 - u)) +
        (((docFreq n i : ℝ) - (collFreq n i : ℝ) - 1 + μ ^ 2 / σsq) * Real.log s -
          (μ / σsq) * s) := by
  intro s u
  have hs : 0 < s := add_pos ha hb
  have hu : 0 < u := div_pos ha hs
  have h1u_eq : 1 - u = α_neg / s := by
    dsimp only [u, s]
    field_simp
    ring
  have h1u : 0 < 1 - u := by rw [h1u_eq]; exact div_pos hb hs
  have htot : (totalFreq n : ℝ) = (collFreq n i : ℝ) + (compCollFreq n i : ℝ) := by
    exact_mod_cast (collFreq_add_compCollFreq n i).symm
  rw [approxCollLogLik_def, unpenalizedCollLogLik_eq_collected, log_gammaPenaltyPDF_eq hμ hσ hs]
  have h_ai : α_i = u * s := by dsimp only [u, s]; field_simp
  have h_aneg : α_neg = (1 - u) * s := by rw [h1u_eq]; dsimp only [s]; field_simp
  have hlog_ai : Real.log α_i = Real.log u + Real.log s := by
    rw [h_ai, Real.log_mul hu.ne' hs.ne']
  have hlog_aneg : Real.log α_neg = Real.log (1 - u) + Real.log s := by
    rw [h_aneg, Real.log_mul h1u.ne' hs.ne']
  rw [hlog_ai, hlog_aneg, htot]
  dsimp only [s]
  ring

private lemma binary_kl_nonneg {b c u : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hu0 : 0 < u) (hu1 : u < 1) :
    let u₀ := b / (b + c)
    b * Real.log u + c * Real.log (1 - u) ≤
      b * Real.log u₀ + c * Real.log (1 - u₀) := by
  intro u₀
  have hu₀ : 0 < u₀ := div_pos hb (add_pos hb hc)
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1u₀_eq : 1 - u₀ = c / (b + c) := by dsimp only [u₀]; field_simp; ring
  have h1u₀ : 0 < 1 - u₀ := by rw [h1u₀_eq]; exact div_pos hc (add_pos hb hc)
  have h1 : Real.log (u / u₀) ≤ u / u₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hu₀)
  have h2 : Real.log ((1 - u) / (1 - u₀)) ≤ (1 - u) / (1 - u₀) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1u h1u₀)
  have hlog1 : Real.log u - Real.log u₀ = Real.log (u / u₀) :=
    (Real.log_div hu0.ne' hu₀.ne').symm
  have hlog2 : Real.log (1 - u) - Real.log (1 - u₀) = Real.log ((1 - u) / (1 - u₀)) :=
    (Real.log_div h1u.ne' h1u₀.ne').symm
  have hm1 := mul_le_mul_of_nonneg_left h1 hb.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hc.le
  have h_comb : b * (u / u₀ - 1) + c * ((1 - u) / (1 - u₀) - 1) = 0 := by
    rw [h1u₀_eq]
    dsimp only [u₀]
    field_simp
    ring
  have hsub1 := mul_sub b (Real.log u) (Real.log u₀)
  have hsub2 := mul_sub c (Real.log (1 - u)) (Real.log (1 - u₀))
  rw [hlog1] at hsub1
  rw [hlog2] at hsub2
  linarith

private lemma binary_kl_eq_iff {b c u : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hu0 : 0 < u) (hu1 : u < 1) :
    let u₀ := b / (b + c)
    b * Real.log u + c * Real.log (1 - u) =
      b * Real.log u₀ + c * Real.log (1 - u₀) ↔ u = u₀ := by
  intro u₀
  constructor
  · intro heq
    have hu₀ : 0 < u₀ := div_pos hb (add_pos hb hc)
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have h1u₀_eq : 1 - u₀ = c / (b + c) := by dsimp only [u₀]; field_simp; ring
    have h1u₀ : 0 < 1 - u₀ := by rw [h1u₀_eq]; exact div_pos hc (add_pos hb hc)
    have h1 : Real.log (u / u₀) ≤ u / u₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hu₀)
    have h2 : Real.log ((1 - u) / (1 - u₀)) ≤ (1 - u) / (1 - u₀) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1u h1u₀)
    have hlog1 : Real.log u - Real.log u₀ = Real.log (u / u₀) :=
      (Real.log_div hu0.ne' hu₀.ne').symm
    have hlog2 : Real.log (1 - u) - Real.log (1 - u₀) = Real.log ((1 - u) / (1 - u₀)) :=
      (Real.log_div h1u.ne' h1u₀.ne').symm
    have hm1 := mul_le_mul_of_nonneg_left h1 hb.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hc.le
    have h_comb : b * (u / u₀ - 1) + c * ((1 - u) / (1 - u₀) - 1) = 0 := by
      rw [h1u₀_eq]
      dsimp only [u₀]
      field_simp
      ring
    have hsub1 := mul_sub b (Real.log u) (Real.log u₀)
    have hsub2 := mul_sub c (Real.log (1 - u)) (Real.log (1 - u₀))
    rw [hlog1] at hsub1
    rw [hlog2] at hsub2
    have hm1_eq : b * Real.log (u / u₀) = b * (u / u₀ - 1) := by linarith
    have h1_eq : Real.log (u / u₀) = u / u₀ - 1 := mul_left_cancel₀ hb.ne' hm1_eq
    exact (div_eq_one_iff_eq hu₀.ne').mp (log_eq_sub_one_imp (div_pos hu0 hu₀) h1_eq)
  · rintro rfl
    rfl

/-- For all $\alpha_i, \alpha_{\neg i} > 0$, the approximate penalized collection log-likelihood
$\ell(\alpha_i, \alpha_{\neg i} \mid \mathcal{C}_i)$ is bounded above by its value at the
penalized maximum likelihood estimates $(\hat{\alpha}_i, \hat{\alpha}_{\neg i})$. -/
theorem approxCollLogLik_le_penalizedMLE (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq α_i α_neg : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq)
    (ha : 0 < α_i) (hneg : 0 < α_neg) :
    approxCollLogLik n i α_i α_neg μ σsq ≤
      approxCollLogLik n i (penalizedTargetMLE n i μ σsq)
        (penalizedCompMLE n i μ σsq) μ σsq := by
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
  have hs_hat := penalizedTargetMLE_add_penalizedCompMLE n i μ σsq (add_pos hb' hnc').ne'
  have hu_hat : penalizedTargetMLE n i μ σsq / penalizedPrecisionMLE n i μ σsq =
      (docFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) := by
    rw [penalizedTargetMLE_def]; field_simp
  rw [approxCollLogLik_simplex_decomp n i ha hneg hμ hσ,
    approxCollLogLik_simplex_decomp n i (penalizedTargetMLE_pos n i hb hα₀)
      (penalizedCompMLE_pos n i hnc hα₀) hμ hσ,
    hs_hat, hu_hat]
  have hAs : 0 < (docFreq n i : ℝ) - (collFreq n i : ℝ) - 1 + μ ^ 2 / σsq := by
    have h0 := hα₀; rw [penalizedPrecisionMLE_def] at h0
    exact (mul_pos_iff_of_pos_left (div_pos hσ hμ)).mp h0
  have h_s_eq : ((docFreq n i : ℝ) - (collFreq n i : ℝ) - 1 + μ ^ 2 / σsq) / (μ / σsq) =
      penalizedPrecisionMLE n i μ σsq := by
    rw [penalizedPrecisionMLE_def]; field_simp
  have hs : 0 < α_i + α_neg := add_pos ha hneg
  have hu0 : 0 < α_i / (α_i + α_neg) := div_pos ha hs
  have hu1 : α_i / (α_i + α_neg) < 1 := (div_lt_one hs).mpr (by linarith)
  have h_rad := mul_log_sub_mul_le hAs (div_pos hμ hσ) hs
  rw [h_s_eq] at h_rad
  have h_sim := binary_kl_nonneg hb' hnc' hu0 hu1
  linarith

/-- The penalized maximum likelihood estimate $(\hat{\alpha}_i, \hat{\alpha}_{\neg i})$ is the
unique global maximizer of $\ell(\alpha_i, \alpha_{\neg i} \mid \mathcal{C}_i)$ on
$(0, \infty)^2$. -/
theorem approxCollLogLik_eq_penalizedMLE_iff (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq α_i α_neg : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq)
    (ha : 0 < α_i) (hneg : 0 < α_neg) :
    approxCollLogLik n i α_i α_neg μ σsq =
        approxCollLogLik n i (penalizedTargetMLE n i μ σsq)
          (penalizedCompMLE n i μ σsq) μ σsq ↔
      α_i = penalizedTargetMLE n i μ σsq ∧ α_neg = penalizedCompMLE n i μ σsq := by
  constructor
  · intro heq
    have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
    have hnc' : (0 : ℝ) < (compCollFreq n i : ℝ) := Nat.cast_pos.mpr hnc
    have hs_hat := penalizedTargetMLE_add_penalizedCompMLE n i μ σsq (add_pos hb' hnc').ne'
    have hu_hat : penalizedTargetMLE n i μ σsq / penalizedPrecisionMLE n i μ σsq =
        (docFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ)) := by
      rw [penalizedTargetMLE_def]; field_simp
    rw [approxCollLogLik_simplex_decomp n i ha hneg hμ hσ,
      approxCollLogLik_simplex_decomp n i (penalizedTargetMLE_pos n i hb hα₀)
        (penalizedCompMLE_pos n i hnc hα₀) hμ hσ,
      hs_hat, hu_hat] at heq
    set A_s := (docFreq n i : ℝ) - (collFreq n i : ℝ) - 1 + μ ^ 2 / σsq
    set B_s := μ / σsq
    have hAs : 0 < A_s := by
      have h0 := hα₀; rw [penalizedPrecisionMLE_def] at h0
      exact (mul_pos_iff_of_pos_left (div_pos hσ hμ)).mp h0
    have hBs : 0 < B_s := div_pos hμ hσ
    have h_s_eq : A_s / B_s = penalizedPrecisionMLE n i μ σsq := by
      dsimp only [A_s, B_s, penalizedPrecisionMLE]; field_simp
    have hs : 0 < α_i + α_neg := add_pos ha hneg
    have hu0 : 0 < α_i / (α_i + α_neg) := div_pos ha hs
    have hu1 : α_i / (α_i + α_neg) < 1 := (div_lt_one hs).mpr (by linarith)
    have h_rad_le := mul_log_sub_mul_le hAs hBs hs
    rw [h_s_eq] at h_rad_le
    have h_sim_le := binary_kl_nonneg hb' hnc' hu0 hu1
    have h_rad_eq : A_s * Real.log (α_i + α_neg) - B_s * (α_i + α_neg) =
        A_s * Real.log (A_s / B_s) - B_s * (A_s / B_s) := by
      rw [h_s_eq]; linarith
    have hs_eq : α_i + α_neg = penalizedPrecisionMLE n i μ σsq := by
      rw [← h_s_eq]; exact (mul_log_sub_mul_eq_iff hAs hBs hs).mp h_rad_eq
    have h_sim_eq :
        (docFreq n i : ℝ) * Real.log (α_i / (α_i + α_neg)) +
            (compCollFreq n i : ℝ) * Real.log (1 - α_i / (α_i + α_neg)) =
          (docFreq n i : ℝ) *
              Real.log ((docFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) +
            (compCollFreq n i : ℝ) *
              Real.log
                (1 - (docFreq n i : ℝ) / ((docFreq n i : ℝ) + (compCollFreq n i : ℝ))) := by
      linarith
    have hu_eq := (binary_kl_eq_iff hb' hnc' hu0 hu1).mp h_sim_eq
    have ha_eq : α_i = penalizedTargetMLE n i μ σsq := by
      have h_id : α_i = (α_i / (α_i + α_neg)) * (α_i + α_neg) := by field_simp
      rw [h_id, hu_eq, hs_eq, penalizedTargetMLE_def, mul_comm]
    exact ⟨ha_eq, by linarith [hs_hat, hs_eq, ha_eq]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Global optimality of $(\hat{\alpha}_i, \hat{\alpha}_{\neg i})$ for the approximate penalized
collection likelihood `approxPenalizedLikelihood` on $(0, \infty)^2$. -/
theorem approxPenalizedLikelihood_le_penalizedMLE (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq α_i α_neg : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq)
    (ha : 0 < α_i) (hneg : 0 < α_neg) :
    approxPenalizedLikelihood n i α_i α_neg μ σsq ≤
      approxPenalizedLikelihood n i (penalizedTargetMLE n i μ σsq)
        (penalizedCompMLE n i μ σsq) μ σsq := by
  rw [← exp_approxCollLogLik_eq_approxPenalizedLikelihood n i ha hneg hμ hσ,
    ← exp_approxCollLogLik_eq_approxPenalizedLikelihood n i
      (penalizedTargetMLE_pos n i hb hα₀) (penalizedCompMLE_pos n i hnc hα₀) hμ hσ]
  exact Real.exp_le_exp.mpr (approxCollLogLik_le_penalizedMLE n i hμ hσ hb hnc hα₀ ha hneg)

/-- Strict uniqueness of $(\hat{\alpha}_i, \hat{\alpha}_{\neg i})$ as the global maximizer of
`approxPenalizedLikelihood` on $(0, \infty)^2$. -/
theorem approxPenalizedLikelihood_eq_penalizedMLE_iff (n : Fin m → Fin d → ℕ) (i : Fin m)
    {μ σsq α_i α_neg : ℝ} (hμ : 0 < μ) (hσ : 0 < σsq)
    (hb : 0 < docFreq n i) (hnc : 0 < compCollFreq n i)
    (hα₀ : 0 < penalizedPrecisionMLE n i μ σsq)
    (ha : 0 < α_i) (hneg : 0 < α_neg) :
    approxPenalizedLikelihood n i α_i α_neg μ σsq =
        approxPenalizedLikelihood n i (penalizedTargetMLE n i μ σsq)
          (penalizedCompMLE n i μ σsq) μ σsq ↔
      α_i = penalizedTargetMLE n i μ σsq ∧ α_neg = penalizedCompMLE n i μ σsq := by
  rw [← exp_approxCollLogLik_eq_approxPenalizedLikelihood n i ha hneg hμ hσ,
    ← exp_approxCollLogLik_eq_approxPenalizedLikelihood n i
      (penalizedTargetMLE_pos n i hb hα₀) (penalizedCompMLE_pos n i hnc hα₀) hμ hσ,
    Real.exp_eq_exp]
  exact approxCollLogLik_eq_penalizedMLE_iff n i hμ hσ hb hnc hα₀ ha hneg

end PenalizedMLE

end Papers.arxiv_2604_00672

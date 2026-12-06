module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Clain, M. C. Lucas, M. T. Malheiro, C.
   M. Costa, "An efficient 0D-space conservative and positivity preserving battery model",
   arXiv:2609.28121, https://arxiv.org/abs/2609.28121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymmetric $b$-Hyperbolic Functions and Butler–Volmer Inversion

This module develops the real-analytic theory of the asymmetric $b$-hyperbolic sine and cosine
functions $\mathrm{bsinh}(x, \beta)$ and $\mathrm{bcosh}(x, \beta)$, their connection to the
electrochemical Butler–Volmer nonlinearity $\chi(\eta)$, the sharp parameter domain
$\beta \in (0, 1)$ for global bijectivity and smooth inversion $\mathrm{arg\,bsinh}(y, \beta)$,
and the exponential change of variables $X = \exp(x)$ with its associated Newton iteration.

## Main declarations

- **Definitions and Butler–Volmer relation**:
  - `Real.bsinh`, `Real.bcosh`, `Real.butlerVolmerChi`.
  - `Real.butlerVolmerChi_eq_two_mul_bsinh`, `Real.butlerVolmerChi_half`.
- **Algebraic, sign, and differential identities**:
  - `Real.bsinh_eq_exp_mul_sinh`, `Real.bcosh_eq_exp_mul_cosh`.
  - `Real.bsinh_one_sub`, `Real.neg_bsinh`, `Real.bcosh_one_sub`.
  - `Real.bcosh_pos`, `Real.bsinh_pos_iff`, `Real.bsinh_neg_iff`, `Real.bsinh_eq_zero_iff`,
    `Real.bsinh_nonneg_iff`, `Real.bsinh_nonpos_iff`.
  - `Real.hasDerivAt_bsinh`, `Real.deriv_bsinh`, `Real.hasDerivAt_bcosh`, `Real.deriv_bcosh`.
  - `Real.deriv_bsinh_eq_convex_exp`, `Real.deriv_bsinh_pos_of_mem_Icc`,
    `Real.strictMono_bsinh_of_mem_Icc`.
- **Boundary counterexamples, sharp bijectivity on $(0, 1)$, and inverse `Real.argBsinh`**:
  - `Real.bsinh_zero_right_lt_half`, `Real.not_surjective_bsinh_zero`,
    `Real.neg_half_lt_bsinh_one_right`, `Real.not_surjective_bsinh_one`,
    `Real.not_forall_mem_Icc_bijective_bsinh`.
  - `Real.tendsto_bsinh_atTop`, `Real.tendsto_bsinh_atBot`, `Real.bijective_bsinh_of_mem_Ioo`,
    `Real.bijective_bsinh_iff`.
  - `Real.bsinhOrderIso`, `Real.argBsinh`, `Real.bsinh_argBsinh`, `Real.argBsinh_bsinh`,
    `Real.bsinh_eq_iff_eq_argBsinh`, `Real.argBsinh_neg`, `Real.neg_argBsinh_neg`,
    `Real.argBsinh_one_sub_ne_self`.
  - `Real.bijective_argBsinh`, `Real.strictMono_argBsinh`, `Real.continuous_argBsinh`,
    `Real.argBsinh_pos_iff`, `Real.argBsinh_neg_iff`, `Real.argBsinh_eq_zero_iff`,
    `Real.argBsinh_nonneg_iff`, `Real.argBsinh_nonpos_iff`, `Real.tendsto_argBsinh_atTop`,
    `Real.tendsto_argBsinh_atBot`, `Real.hasDerivAt_argBsinh`, `Real.differentiable_argBsinh`,
    `Real.deriv_argBsinh`, `Real.deriv_argBsinh_pos`.
- **Exponential root characterization and Newton iteration**:
  - `Real.bsinhExpResidual`, `Real.bsinhNewtonStep`.
  - `Real.bsinh_eq_iff_bsinhExpResidual_exp_eq_zero`, `Real.bsinhExpResidual_exp_argBsinh`,
    `Real.bsinhExpResidual_eq_zero_iff_eq_exp_argBsinh`,
    `Real.existsUnique_pos_bsinhExpResidual_eq_zero`, `Real.bsinhExpResidual_zero_sqrt`.
  - `Real.hasDerivAt_bsinhExpResidual`, `Real.bsinhNewtonStep_denom_pos`,
    `Real.deriv_bsinhExpResidual_pos`, `Real.bsinhNewtonStep_eq_mul`,
    `Real.bsinhNewtonStep_eq_self_iff`, `Real.bsinhNewtonStep_exp_argBsinh`.

## Source correspondence

- `sec2_P2Dmodel.tex` (Section 2, equation `\eqref{defn_chi}` and
  Remark 3): `Real.butlerVolmerChi`, `Real.butlerVolmerChi_eq_two_mul_bsinh`,
  `Real.butlerVolmerChi_half`.
- `secA_annexes.tex` (Appendix A):
  - Definition A.1: `Real.bsinh`, `Real.bcosh`, `Real.differentiable_bsinh`,
    `Real.differentiable_bcosh`, `Real.butlerVolmerChi_eq_two_mul_bsinh`.
  - Proposition A.1: `Real.bsinh_eq_exp_mul_sinh`, `Real.bcosh_eq_exp_mul_cosh`,
    `Real.bsinh_one_sub`, `Real.bcosh_one_sub`, `Real.hasDerivAt_bsinh`, `Real.deriv_bsinh`,
    `Real.hasDerivAt_bcosh`, `Real.deriv_bcosh`.
  - Theorem A.2 and proof: `Real.deriv_bsinh_eq_convex_exp`, `Real.deriv_bsinh_pos_of_mem_Icc`,
    `Real.strictMono_bsinh_of_mem_Icc`, `Real.bijective_bsinh_of_mem_Ioo`,
    `Real.bijective_bsinh_iff`, `Real.bsinhOrderIso`, `Real.argBsinh`,
    `Real.hasDerivAt_argBsinh`, `Real.deriv_argBsinh_pos`.
  - Numerical computation of the inverse function (Appendix A, lines 40–56):
    `Real.bsinhExpResidual`, `Real.bsinhNewtonStep`,
    `Real.bsinh_eq_iff_bsinhExpResidual_exp_eq_zero`,
    `Real.existsUnique_pos_bsinhExpResidual_eq_zero`, `Real.bsinhExpResidual_zero_sqrt`,
    `Real.hasDerivAt_bsinhExpResidual`, `Real.bsinhNewtonStep_eq_mul`.

## Formalization Notes

- In `secA_annexes.tex` (`arXiv:2609.28121`, Appendix A,
  Theorem A.2, lines 27–37), global bijectivity of $x \mapsto \mathrm{bsinh}(x, \beta)$ from
  $\mathbb{R}$ onto $\mathbb{R}$ is stated for all $\beta \in [0, 1]$. While positivity of the
  derivative and strict monotonicity hold on the closed interval $[0, 1]$
  (`Real.deriv_bsinh_pos_of_mem_Icc`, `Real.strictMono_bsinh_of_mem_Icc`), surjectivity fails at
  both endpoints: $\mathrm{bsinh}(x, 0) = (1 - \exp(-2x))/2 < 1/2$ and
  $\mathrm{bsinh}(x, 1) = (\exp(2x) - 1)/2 > -1/2$ (`Real.bsinh_zero_right_lt_half`,
  `Real.not_surjective_bsinh_zero`, `Real.neg_half_lt_bsinh_one_right`,
  `Real.not_surjective_bsinh_one`, `Real.not_forall_mem_Icc_bijective_bsinh`). Global bijectivity
  holds if and only if $\beta \in (0, 1)$ (`Real.bijective_bsinh_iff`).
- In `secA_annexes.tex` (lines 51 and 53), the subscript $p$ is
  omitted on $X$ in the denominator of the displayed Newton step; `Real.bsinhNewtonStep` and
  `Real.bsinhNewtonStep_eq_mul` evaluate the derivative at the current iterate $X = X_p > 0$.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Real

/-! ### Definitions and Butler–Volmer kinetic relation -/

/-- The asymmetric $b$-hyperbolic sine function
$\mathrm{bsinh}(x, \beta) = (\exp(2\beta x) - \exp(2(\beta - 1)x)) / 2$. -/
@[pp_nodot]
noncomputable def bsinh (x β : ℝ) : ℝ :=
  (Real.exp (2 * β * x) - Real.exp (2 * (β - 1) * x)) / 2

/-- The asymmetric $b$-hyperbolic cosine function
$\mathrm{bcosh}(x, \beta) = (\exp(2\beta x) + \exp(2(\beta - 1)x)) / 2$. -/
@[pp_nodot]
noncomputable def bcosh (x β : ℝ) : ℝ :=
  (Real.exp (2 * β * x) + Real.exp (2 * (β - 1) * x)) / 2

/-- The dimensionless Butler–Volmer kinetic factor
$\chi(f, \eta, \beta) = \exp(\beta f \eta) - \exp((\beta - 1) f \eta)$. -/
@[pp_nodot]
noncomputable def butlerVolmerChi (f η β : ℝ) : ℝ :=
  Real.exp (β * f * η) - Real.exp ((β - 1) * f * η)

/-- Explicit exponential formula for `Real.bsinh`. -/
theorem bsinh_def (x β : ℝ) :
    bsinh x β = (Real.exp (2 * β * x) - Real.exp (2 * (β - 1) * x)) / 2 :=
  rfl

/-- Explicit exponential formula for `Real.bcosh`. -/
theorem bcosh_def (x β : ℝ) :
    bcosh x β = (Real.exp (2 * β * x) + Real.exp (2 * (β - 1) * x)) / 2 :=
  rfl

/-- Explicit exponential formula for `Real.butlerVolmerChi`. -/
theorem butlerVolmerChi_def (f η β : ℝ) :
    butlerVolmerChi f η β = Real.exp (β * f * η) - Real.exp ((β - 1) * f * η) :=
  rfl

@[simp, grind =]
theorem bsinh_zero_left (β : ℝ) : bsinh 0 β = 0 := by
  simp [bsinh]

@[simp, grind =]
theorem bcosh_zero_left (β : ℝ) : bcosh 0 β = 1 := by
  simp [bcosh]

@[simp, grind =]
theorem bsinh_inv_two (x : ℝ) : bsinh x 2⁻¹ = Real.sinh x := by
  rw [bsinh, Real.sinh_eq]
  ring_nf

/-- At the symmetric transfer parameter $\beta = 1/2$, $\mathrm{bsinh}(x, 1/2) = \sinh(x)$. -/
theorem bsinh_half (x : ℝ) : bsinh x (1 / 2) = Real.sinh x := by
  simpa only [one_div] using bsinh_inv_two x

@[simp, grind =]
theorem bcosh_inv_two (x : ℝ) : bcosh x 2⁻¹ = Real.cosh x := by
  rw [bcosh, Real.cosh_eq]
  ring_nf

/-- At the symmetric transfer parameter $\beta = 1/2$, $\mathrm{bcosh}(x, 1/2) = \cosh(x)$. -/
theorem bcosh_half (x : ℝ) : bcosh x (1 / 2) = Real.cosh x := by
  simpa only [one_div] using bcosh_inv_two x

@[simp, grind =]
theorem butlerVolmerChi_zero_eta (f β : ℝ) : butlerVolmerChi f 0 β = 0 := by
  simp [butlerVolmerChi]

@[simp, grind =]
theorem butlerVolmerChi_zero_f (η β : ℝ) : butlerVolmerChi 0 η β = 0 := by
  simp [butlerVolmerChi]

/-- The Butler–Volmer factor $\chi(f, \eta, \beta)$ equals $2\,\mathrm{bsinh}(f\eta / 2, \beta)$. -/
theorem butlerVolmerChi_eq_two_mul_bsinh (f η β : ℝ) :
    butlerVolmerChi f η β = 2 * bsinh (f * η / 2) β := by
  rw [butlerVolmerChi, bsinh]
  have h1 : 2 * β * (f * η / 2) = β * f * η := by ring
  have h2 : 2 * (β - 1) * (f * η / 2) = (β - 1) * f * η := by ring
  rw [h1, h2]
  ring

/-- At the symmetric transfer coefficient $\beta = 1/2$, the Butler–Volmer factor reduces to
$2\sinh(f\eta / 2)$. -/
theorem butlerVolmerChi_half (f η : ℝ) :
    butlerVolmerChi f η (1 / 2) = 2 * Real.sinh (f * η / 2) := by
  rw [butlerVolmerChi_eq_two_mul_bsinh, bsinh_half]

/-! ### Algebraic, sign, and differential properties -/

/-- Factorization of $\mathrm{bsinh}(x, \beta)$ as $\exp((2\beta - 1)x)\sinh(x)$. -/
theorem bsinh_eq_exp_mul_sinh (x β : ℝ) :
    bsinh x β = Real.exp ((2 * β - 1) * x) * Real.sinh x := by
  rw [bsinh, Real.sinh_eq]
  have h1 : 2 * β * x = (2 * β - 1) * x + x := by ring
  have h2 : 2 * (β - 1) * x = (2 * β - 1) * x + -x := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add]
  ring

/-- Factorization of $\mathrm{bcosh}(x, \beta)$ as $\exp((2\beta - 1)x)\cosh(x)$. -/
theorem bcosh_eq_exp_mul_cosh (x β : ℝ) :
    bcosh x β = Real.exp ((2 * β - 1) * x) * Real.cosh x := by
  rw [bcosh, Real.cosh_eq]
  have h1 : 2 * β * x = (2 * β - 1) * x + x := by ring
  have h2 : 2 * (β - 1) * x = (2 * β - 1) * x + -x := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add]
  ring

/-- Reflection identity $\mathrm{bsinh}(x, 1 - \beta) = -\mathrm{bsinh}(-x, \beta)$. -/
theorem bsinh_one_sub (x β : ℝ) : bsinh x (1 - β) = -bsinh (-x) β := by
  rw [bsinh, bsinh]
  have h1 : 2 * (1 - β) * x = -(2 * (β - 1) * x) := by ring
  have h2 : 2 * (1 - β - 1) * x = -(2 * β * x) := by ring
  have h3 : 2 * β * -x = -(2 * β * x) := by ring
  have h4 : 2 * (β - 1) * -x = -(2 * (β - 1) * x) := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Negation of $\mathrm{bsinh}(x, \beta)$ reverses both the argument sign and
$\beta \mapsto 1 - \beta$. -/
theorem neg_bsinh (x β : ℝ) : -bsinh x β = bsinh (-x) (1 - β) := by
  simpa using (bsinh_one_sub (-x) β).symm

/-- Reflection identity $\mathrm{bcosh}(x, 1 - \beta) = \mathrm{bcosh}(-x, \beta)$. -/
theorem bcosh_one_sub (x β : ℝ) : bcosh x (1 - β) = bcosh (-x) β := by
  rw [bcosh, bcosh]
  have h1 : 2 * (1 - β) * x = -(2 * (β - 1) * x) := by ring
  have h2 : 2 * (1 - β - 1) * x = -(2 * β * x) := by ring
  have h3 : 2 * β * -x = -(2 * β * x) := by ring
  have h4 : 2 * (β - 1) * -x = -(2 * (β - 1) * x) := by ring
  rw [h1, h2, h3, h4]
  ring

/-- The asymmetric $b$-hyperbolic cosine is strictly positive for all $x, \beta \in \mathbb{R}$. -/
theorem bcosh_pos (x β : ℝ) : 0 < bcosh x β := by
  rw [bcosh_eq_exp_mul_cosh]
  exact mul_pos (Real.exp_pos _) (Real.cosh_pos x)

@[simp, grind =]
theorem bsinh_pos_iff (x β : ℝ) : 0 < bsinh x β ↔ 0 < x := by
  rw [bsinh_eq_exp_mul_sinh, mul_pos_iff_of_pos_left (Real.exp_pos _), Real.sinh_pos_iff]

@[simp, grind =]
theorem bsinh_neg_iff (x β : ℝ) : bsinh x β < 0 ↔ x < 0 := by
  rw [← neg_pos, neg_bsinh, bsinh_pos_iff, neg_pos]

@[simp, grind =]
theorem bsinh_eq_zero_iff (x β : ℝ) : bsinh x β = 0 ↔ x = 0 := by
  rw [bsinh_eq_exp_mul_sinh, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', Real.sinh_eq_zero]

@[simp, grind =]
theorem bsinh_nonneg_iff (x β : ℝ) : 0 ≤ bsinh x β ↔ 0 ≤ x :=
  not_lt.symm.trans <| (not_congr (bsinh_neg_iff x β)).trans not_lt

@[simp, grind =]
theorem bsinh_nonpos_iff (x β : ℝ) : bsinh x β ≤ 0 ↔ x ≤ 0 :=
  not_lt.symm.trans <| (not_congr (bsinh_pos_iff x β)).trans not_lt

/-- Continuity of $x \mapsto \mathrm{bsinh}(x, \beta)$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_bsinh (β : ℝ) : Continuous (fun x ↦ bsinh x β) := by
  unfold bsinh
  fun_prop

/-- Differentiability of $x \mapsto \mathrm{bsinh}(x, \beta)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_bsinh (β : ℝ) : Differentiable ℝ (fun x ↦ bsinh x β) := by
  unfold bsinh
  fun_prop

/-- Continuity of $x \mapsto \mathrm{bcosh}(x, \beta)$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_bcosh (β : ℝ) : Continuous (fun x ↦ bcosh x β) := by
  unfold bcosh
  fun_prop

/-- Differentiability of $x \mapsto \mathrm{bcosh}(x, \beta)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_bcosh (β : ℝ) : Differentiable ℝ (fun x ↦ bcosh x β) := by
  unfold bcosh
  fun_prop

/-- Derivative of $t \mapsto \mathrm{bsinh}(t, \beta)$ at $x$, expressed in terms of
$\mathrm{bsinh}(x, \beta)$ and $\mathrm{bcosh}(x, \beta)$. -/
theorem hasDerivAt_bsinh (x β : ℝ) :
    HasDerivAt (fun t ↦ bsinh t β) ((2 * β - 1) * bsinh x β + bcosh x β) x := by
  have h1 := ((hasDerivAt_id x).const_mul (2 * β)).exp
  have h2 := ((hasDerivAt_id x).const_mul (2 * (β - 1))).exp
  exact ((h1.fun_sub h2).div_const 2).congr_deriv (by rw [bsinh, bcosh, id_eq]; ring)

/-- Pointwise derivative formula for $t \mapsto \mathrm{bsinh}(t, \beta)$. -/
theorem deriv_bsinh (x β : ℝ) :
    deriv (fun t ↦ bsinh t β) x = (2 * β - 1) * bsinh x β + bcosh x β :=
  (hasDerivAt_bsinh x β).deriv

/-- Derivative of $t \mapsto \mathrm{bcosh}(t, \beta)$ at $x$, expressed in terms of
$\mathrm{bcosh}(x, \beta)$ and $\mathrm{bsinh}(x, \beta)$. -/
theorem hasDerivAt_bcosh (x β : ℝ) :
    HasDerivAt (fun t ↦ bcosh t β) ((2 * β - 1) * bcosh x β + bsinh x β) x := by
  have h1 := ((hasDerivAt_id x).const_mul (2 * β)).exp
  have h2 := ((hasDerivAt_id x).const_mul (2 * (β - 1))).exp
  exact ((h1.fun_add h2).div_const 2).congr_deriv (by rw [bsinh, bcosh, id_eq]; ring)

/-- Pointwise derivative formula for $t \mapsto \mathrm{bcosh}(t, \beta)$. -/
theorem deriv_bcosh (x β : ℝ) :
    deriv (fun t ↦ bcosh t β) x = (2 * β - 1) * bcosh x β + bsinh x β :=
  (hasDerivAt_bcosh x β).deriv

/-- Decomposition of $(2\beta - 1)\mathrm{bsinh}(x, \beta) + \mathrm{bcosh}(x, \beta)$ as
$\exp((2\beta - 1)x)(\beta \exp(x) + (1 - \beta)\exp(-x))$. -/
theorem deriv_bsinh_eq_convex_exp (x β : ℝ) :
    (2 * β - 1) * bsinh x β + bcosh x β =
      Real.exp ((2 * β - 1) * x) * (β * Real.exp x + (1 - β) * Real.exp (-x)) := by
  rw [bsinh_eq_exp_mul_sinh, bcosh_eq_exp_mul_cosh, Real.sinh_eq, Real.cosh_eq]
  ring

/-- For every $\beta \in [0, 1]$ and $x \in \mathbb{R}$, the derivative of
$t \mapsto \mathrm{bsinh}(t, \beta)$ at $x$ is strictly positive. -/
theorem deriv_bsinh_pos_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (x : ℝ) :
    0 < deriv (fun t ↦ bsinh t β) x := by
  rw [deriv_bsinh, deriv_bsinh_eq_convex_exp]
  apply mul_pos (Real.exp_pos _)
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simpa using Real.exp_pos (-x)
  · exact add_pos_of_pos_of_nonneg (mul_pos hβ_pos (Real.exp_pos x))
      (mul_nonneg (sub_nonneg.mpr hβ.2) (Real.exp_pos (-x)).le)

/-- For every $\beta \in [0, 1]$, the function $x \mapsto \mathrm{bsinh}(x, \beta)$ is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_bsinh_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    StrictMono (fun x ↦ bsinh x β) :=
  strictMono_of_deriv_pos (deriv_bsinh_pos_of_mem_Icc hβ)

/-! ### Endpoint discrepancy, sharp bijectivity on $(0, 1)$, and inverse `argBsinh` -/

private lemma bsinh_lt_half_of_nonpos {β : ℝ} (hβ : β ≤ 0) (x : ℝ) : bsinh x β < 1 / 2 := by
  rcases lt_or_ge x 0 with hx | hx
  · exact ((bsinh_neg_iff x β).mpr hx).trans (by norm_num)
  · rw [bsinh]
    have h1 : Real.exp (2 * β * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
    have h2 : 0 < Real.exp (2 * (β - 1) * x) := Real.exp_pos _
    linarith

private lemma neg_half_lt_bsinh_of_one_le {β : ℝ} (hβ : 1 ≤ β) (x : ℝ) : -1 / 2 < bsinh x β := by
  have h1 : bsinh (-x) (1 - β) < 1 / 2 := bsinh_lt_half_of_nonpos (by linarith) (-x)
  have h2 : -bsinh x β = bsinh (-x) (1 - β) := neg_bsinh x β
  linarith

/-- At the left boundary $\beta = 0$, $\mathrm{bsinh}(x, 0)$ is strictly bounded above by $1/2$. -/
theorem bsinh_zero_right_lt_half (x : ℝ) : bsinh x 0 < 1 / 2 :=
  bsinh_lt_half_of_nonpos le_rfl x

/-- At the left boundary $\beta = 0$, $x \mapsto \mathrm{bsinh}(x, 0)$ is not surjective onto
$\mathbb{R}$. -/
theorem not_surjective_bsinh_zero : ¬ Function.Surjective (fun x ↦ bsinh x 0) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (1 / 2)
  exact (bsinh_zero_right_lt_half x).ne hx

/-- At the right boundary $\beta = 1$, $\mathrm{bsinh}(x, 1)$ is strictly bounded below by
$-1/2$. -/
theorem neg_half_lt_bsinh_one_right (x : ℝ) : -1 / 2 < bsinh x 1 :=
  neg_half_lt_bsinh_of_one_le le_rfl x

/-- At the right boundary $\beta = 1$, $x \mapsto \mathrm{bsinh}(x, 1)$ is not surjective onto
$\mathbb{R}$. -/
theorem not_surjective_bsinh_one : ¬ Function.Surjective (fun x ↦ bsinh x 1) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (-1 / 2)
  exact (neg_half_lt_bsinh_one_right x).ne' hx

/-- Global bijectivity of $x \mapsto \mathrm{bsinh}(x, \beta)$ does not hold across the entire
closed interval $\beta \in [0, 1]$. -/
theorem not_forall_mem_Icc_bijective_bsinh :
    ¬ ∀ β ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (fun x ↦ bsinh x β) := by
  intro h
  exact not_surjective_bsinh_zero (h 0 ⟨le_rfl, zero_le_one⟩).2

/-- For $\beta \in (0, 1)$, $\mathrm{bsinh}(x, \beta) \to +\infty$ as $x \to +\infty$. -/
theorem tendsto_bsinh_atTop {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun x ↦ bsinh x β) Filter.atTop Filter.atTop := by
  have h_pos : 0 < 2 * β := by linarith [hβ.1]
  have h_neg : 2 * (β - 1) < 0 := by linarith [hβ.2]
  have h1 : Tendsto (fun x ↦ Real.exp (2 * β * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop' h_pos)
  have h2 : Tendsto (fun x ↦ -Real.exp (2 * (β - 1) * x)) atTop (𝓝 (-0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h_neg)).neg
  have h_diff :
      Tendsto (fun x ↦ Real.exp (2 * β * x) - Real.exp (2 * (β - 1) * x)) atTop atTop := by
    simpa [sub_eq_add_neg] using h1.atTop_add h2
  exact h_diff.atTop_div_const zero_lt_two

/-- For $\beta \in (0, 1)$, $\mathrm{bsinh}(x, \beta) \to -\infty$ as $x \to -\infty$. -/
theorem tendsto_bsinh_atBot {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun x ↦ bsinh x β) Filter.atBot Filter.atBot := by
  have hβ' : 1 - β ∈ Set.Ioo 0 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have h_eq : (fun x ↦ bsinh x β) = fun x ↦ -bsinh (-x) (1 - β) := by
    ext x
    linarith [neg_bsinh x β]
  rw [h_eq]
  exact tendsto_neg_atTop_atBot.comp ((tendsto_bsinh_atTop hβ').comp tendsto_neg_atBot_atTop)

/-- For $\beta \in (0, 1)$, $x \mapsto \mathrm{bsinh}(x, \beta)$ is a bijection from $\mathbb{R}$
onto $\mathbb{R}$. -/
theorem bijective_bsinh_of_mem_Ioo {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Function.Bijective (fun x ↦ bsinh x β) :=
  ⟨(strictMono_bsinh_of_mem_Icc (Set.Ioo_subset_Icc_self hβ)).injective,
    (continuous_bsinh β).surjective (tendsto_bsinh_atTop hβ) (tendsto_bsinh_atBot hβ)⟩

/-- Sharp characterization: $x \mapsto \mathrm{bsinh}(x, \beta)$ is bijective on $\mathbb{R}$ if
and only if $\beta \in (0, 1)$. -/
theorem bijective_bsinh_iff (β : ℝ) :
    Function.Bijective (fun x ↦ bsinh x β) ↔ β ∈ Set.Ioo 0 1 := by
  refine ⟨fun hbij ↦ ⟨?_, ?_⟩, bijective_bsinh_of_mem_Ioo⟩
  · by_contra hle
    push Not at hle
    obtain ⟨x, hx⟩ := hbij.2 (1 / 2)
    exact (bsinh_lt_half_of_nonpos hle x).ne hx
  · by_contra hge
    push Not at hge
    obtain ⟨x, hx⟩ := hbij.2 (-1 / 2)
    exact (neg_half_lt_bsinh_of_one_le hge x).ne' hx

/-- For $\beta \in (0, 1)$, $x \mapsto \mathrm{bsinh}(x, \beta)$ bundled as an order isomorphism
$\mathbb{R} \simeq_o \mathbb{R}$. -/
@[pp_nodot]
noncomputable def bsinhOrderIso (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) : ℝ ≃o ℝ :=
  (strictMono_bsinh_of_mem_Icc (Set.Ioo_subset_Icc_self hβ)).orderIsoOfSurjective
    (fun x ↦ bsinh x β) (bijective_bsinh_of_mem_Ioo hβ).2

@[simp, grind =]
theorem bsinhOrderIso_apply (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) (x : ℝ) :
    bsinhOrderIso β hβ x = bsinh x β :=
  rfl

/-- The inverse $b$-hyperbolic sine $\mathrm{arg\,bsinh}(y, \beta)$, defined for $\beta \in (0, 1)$
as the inverse of `Real.bsinhOrderIso` and defaulting to `Real.arsinh` outside $(0, 1)$. -/
@[pp_nodot]
noncomputable def argBsinh (y β : ℝ) : ℝ :=
  if hβ : β ∈ Set.Ioo 0 1 then (bsinhOrderIso β hβ).symm y else Real.arsinh y

/-- Explicit definition of `Real.argBsinh`. -/
theorem argBsinh_def (y β : ℝ) :
    argBsinh y β = if hβ : β ∈ Set.Ioo 0 1 then (bsinhOrderIso β hβ).symm y else Real.arsinh y :=
  rfl

@[simp, grind =]
theorem bsinhOrderIso_symm_apply {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    (bsinhOrderIso β hβ).symm y = argBsinh y β := by
  simp [argBsinh, hβ]

/-- Right-inverse identity $\mathrm{bsinh}(\mathrm{arg\,bsinh}(y, \beta), \beta) = y$ for
$\beta \in (0, 1)$. -/
@[simp, grind =]
theorem bsinh_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    bsinh (argBsinh y β) β = y := by
  rw [← bsinhOrderIso_symm_apply hβ, ← bsinhOrderIso_apply β hβ]
  exact (bsinhOrderIso β hβ).apply_symm_apply y

/-- Left-inverse identity $\mathrm{arg\,bsinh}(\mathrm{bsinh}(x, \beta), \beta) = x$ for
$\beta \in (0, 1)$. -/
@[simp, grind =]
theorem argBsinh_bsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (x : ℝ) :
    argBsinh (bsinh x β) β = x := by
  rw [← bsinhOrderIso_symm_apply hβ, ← bsinhOrderIso_apply β hβ]
  exact (bsinhOrderIso β hβ).symm_apply_apply x

/-- Inversion equivalence $\mathrm{bsinh}(x, \beta) = y \iff x = \mathrm{arg\,bsinh}(y, \beta)$
for $\beta \in (0, 1)$. -/
theorem bsinh_eq_iff_eq_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {x y : ℝ} :
    bsinh x β = y ↔ x = argBsinh y β :=
  ⟨fun h ↦ by rw [← h, argBsinh_bsinh hβ], fun h ↦ by rw [h, bsinh_argBsinh hβ]⟩

@[simp, grind =]
theorem argBsinh_zero (β : ℝ) : argBsinh 0 β = 0 := by
  by_cases hβ : β ∈ Set.Ioo 0 1
  · simpa using argBsinh_bsinh hβ 0
  · simp [argBsinh, hβ]

@[simp, grind =]
theorem argBsinh_inv_two (y : ℝ) : argBsinh y 2⁻¹ = Real.arsinh y := by
  have hhalf : (2⁻¹ : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h := bsinh_argBsinh hhalf y
  rw [bsinh_inv_two] at h
  calc
    argBsinh y 2⁻¹ = Real.arsinh (Real.sinh (argBsinh y 2⁻¹)) :=
      (Real.arsinh_sinh _).symm
    _ = Real.arsinh y := by rw [h]

/-- At the symmetric transfer parameter $\beta = 1/2$,
$\mathrm{arg\,bsinh}(y, 1/2) = \mathrm{arsinh}(y)$. -/
theorem argBsinh_half (y : ℝ) : argBsinh y (1 / 2) = Real.arsinh y := by
  simpa only [one_div] using argBsinh_inv_two y

/-- Reflection identity $\mathrm{arg\,bsinh}(-y, \beta) = -\mathrm{arg\,bsinh}(y, 1 - \beta)$ for
$\beta \in (0, 1)$. -/
theorem argBsinh_neg {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    argBsinh (-y) β = -argBsinh y (1 - β) := by
  have hβ' : 1 - β ∈ Set.Ioo 0 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  symm
  rw [← bsinh_eq_iff_eq_argBsinh hβ]
  have hsub : bsinh (-argBsinh y (1 - β)) β = -bsinh (argBsinh y (1 - β)) (1 - β) := by
    simpa using bsinh_one_sub (-argBsinh y (1 - β)) (1 - β)
  rw [hsub, bsinh_argBsinh hβ']

/-- Equivalent negated reflection identity
$-\mathrm{arg\,bsinh}(-y, \beta) = \mathrm{arg\,bsinh}(y, 1 - \beta)$ for $\beta \in (0, 1)$. -/
theorem neg_argBsinh_neg {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    -argBsinh (-y) β = argBsinh y (1 - β) := by
  rw [argBsinh_neg hβ, neg_neg]

/-- For asymmetric transfer coefficients $\beta \in (0, 1) \setminus \{1/2\}$ and any nonzero
argument $y \neq 0$, $\mathrm{arg\,bsinh}(y, 1 - \beta) \neq \mathrm{arg\,bsinh}(y, \beta)$. -/
theorem argBsinh_one_sub_ne_self {β y : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hβ_half : β ≠ 1 / 2)
    (hy : y ≠ 0) : argBsinh y (1 - β) ≠ argBsinh y β := by
  have hβ' : 1 - β ∈ Set.Ioo 0 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  intro heq
  set x := argBsinh y β
  have hx_bsinh : bsinh x β = y := bsinh_argBsinh hβ y
  have hx_one_sub : bsinh x (1 - β) = y := by
    rw [show x = argBsinh y (1 - β) from heq.symm, bsinh_argBsinh hβ']
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hy
    rw [← hx_bsinh, hx0, bsinh_zero_left]
  have hsinh_ne : Real.sinh x ≠ 0 := Real.sinh_eq_zero.not.mpr hx_ne
  have hexp_eq : Real.exp ((2 * (1 - β) - 1) * x) = Real.exp ((2 * β - 1) * x) := by
    apply mul_right_cancel₀ hsinh_ne
    rw [← bsinh_eq_exp_mul_sinh, ← bsinh_eq_exp_mul_sinh, hx_one_sub, hx_bsinh]
  have hlin := Real.exp_injective hexp_eq
  have hprod : (4 * β - 2) * x = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hβ0 | hx0
  · exact hβ_half (by linarith)
  · exact hx_ne hx0

private lemma argBsinh_eq_orderIso_symm {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    (fun y ↦ argBsinh y β) = ⇑(bsinhOrderIso β hβ).symm := by
  ext y
  exact (bsinhOrderIso_symm_apply hβ y).symm

/-- For $\beta \in (0, 1)$, $y \mapsto \mathrm{arg\,bsinh}(y, \beta)$ is a bijection on
$\mathbb{R}$. -/
theorem bijective_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Function.Bijective (fun y ↦ argBsinh y β) := by
  rw [argBsinh_eq_orderIso_symm hβ]
  exact (bsinhOrderIso β hβ).symm.bijective

/-- For $\beta \in (0, 1)$, $y \mapsto \mathrm{arg\,bsinh}(y, \beta)$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    StrictMono (fun y ↦ argBsinh y β) := by
  rw [argBsinh_eq_orderIso_symm hβ]
  exact (bsinhOrderIso β hβ).symm.strictMono

/-- For $\beta \in (0, 1)$, $y \mapsto \mathrm{arg\,bsinh}(y, \beta)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Continuous (fun y ↦ argBsinh y β) := by
  rw [argBsinh_eq_orderIso_symm hβ]
  exact (bsinhOrderIso β hβ).symm.continuous

/-- Positivity characterization for `Real.argBsinh` when $\beta \in (0, 1)$. -/
theorem argBsinh_pos_iff {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    0 < argBsinh y β ↔ 0 < y := by
  rw [← bsinh_pos_iff (argBsinh y β) β, bsinh_argBsinh hβ]

/-- Negativity characterization for `Real.argBsinh` when $\beta \in (0, 1)$. -/
theorem argBsinh_neg_iff {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    argBsinh y β < 0 ↔ y < 0 := by
  rw [← bsinh_neg_iff (argBsinh y β) β, bsinh_argBsinh hβ]

/-- Zero characterization for `Real.argBsinh` when $\beta \in (0, 1)$. -/
theorem argBsinh_eq_zero_iff {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    argBsinh y β = 0 ↔ y = 0 := by
  rw [← bsinh_eq_zero_iff (argBsinh y β) β, bsinh_argBsinh hβ]

/-- Nonnegativity characterization for `Real.argBsinh` when $\beta \in (0, 1)$. -/
theorem argBsinh_nonneg_iff {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    0 ≤ argBsinh y β ↔ 0 ≤ y := by
  rw [← bsinh_nonneg_iff (argBsinh y β) β, bsinh_argBsinh hβ]

/-- Nonpositivity characterization for `Real.argBsinh` when $\beta \in (0, 1)$. -/
theorem argBsinh_nonpos_iff {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    argBsinh y β ≤ 0 ↔ y ≤ 0 := by
  rw [← bsinh_nonpos_iff (argBsinh y β) β, bsinh_argBsinh hβ]

/-- For $\beta \in (0, 1)$, $\mathrm{arg\,bsinh}(y, \beta) \to +\infty$ as $y \to +\infty$. -/
theorem tendsto_argBsinh_atTop {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun y ↦ argBsinh y β) Filter.atTop Filter.atTop := by
  rw [argBsinh_eq_orderIso_symm hβ]
  exact (bsinhOrderIso β hβ).symm.tendsto_atTop

/-- For $\beta \in (0, 1)$, $\mathrm{arg\,bsinh}(y, \beta) \to -\infty$ as $y \to -\infty$. -/
theorem tendsto_argBsinh_atBot {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun y ↦ argBsinh y β) Filter.atBot Filter.atBot := by
  rw [argBsinh_eq_orderIso_symm hβ]
  exact (bsinhOrderIso β hβ).symm.tendsto_atBot

/-- Derivative of $t \mapsto \mathrm{arg\,bsinh}(t, \beta)$ at $y$ for $\beta \in (0, 1)$. -/
theorem hasDerivAt_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    HasDerivAt (fun t ↦ argBsinh t β) ((2 * β - 1) * y + bcosh (argBsinh y β) β)⁻¹ y := by
  have hf : HasDerivAt (fun x ↦ bsinh x β) ((2 * β - 1) * y + bcosh (argBsinh y β) β)
      (argBsinh y β) := by
    simpa [bsinh_argBsinh hβ y] using hasDerivAt_bsinh (argBsinh y β) β
  have hf_pos : 0 < (2 * β - 1) * y + bcosh (argBsinh y β) β := by
    have hpos := deriv_bsinh_pos_of_mem_Icc (Set.Ioo_subset_Icc_self hβ) (argBsinh y β)
    rwa [deriv_bsinh, bsinh_argBsinh hβ y] at hpos
  exact HasDerivAt.of_local_left_inverse (continuous_argBsinh hβ).continuousAt hf hf_pos.ne'
    (Eventually.of_forall fun z ↦ bsinh_argBsinh hβ z)

/-- Differentiability of $y \mapsto \mathrm{arg\,bsinh}(y, \beta)$ on $\mathbb{R}$ for
$\beta \in (0, 1)$. -/
theorem differentiable_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    Differentiable ℝ (fun y ↦ argBsinh y β) :=
  fun y ↦ (hasDerivAt_argBsinh hβ y).differentiableAt

/-- Pointwise derivative formula for $t \mapsto \mathrm{arg\,bsinh}(t, \beta)$ when
$\beta \in (0, 1)$. -/
theorem deriv_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    deriv (fun t ↦ argBsinh t β) y = ((2 * β - 1) * y + bcosh (argBsinh y β) β)⁻¹ :=
  (hasDerivAt_argBsinh hβ y).deriv

/-- For $\beta \in (0, 1)$ and $y \in \mathbb{R}$, the derivative of
$t \mapsto \mathrm{arg\,bsinh}(t, \beta)$ at $y$ is strictly positive. -/
theorem deriv_argBsinh_pos {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    0 < deriv (fun t ↦ argBsinh t β) y := by
  rw [deriv_argBsinh hβ]
  apply inv_pos.mpr
  have hpos := deriv_bsinh_pos_of_mem_Icc (Set.Ioo_subset_Icc_self hβ) (argBsinh y β)
  rwa [deriv_bsinh, bsinh_argBsinh hβ y] at hpos

/-! ### Exponential root characterization and Newton iteration -/

/-- The residual function $G(X; \alpha) = X^{\alpha + 1} - 2y - X^{\alpha - 1}$ obtained from
$y = \mathrm{bsinh}(x, \beta)$ under $X = \exp(x)$ and $\alpha = 2\beta - 1$. -/
@[pp_nodot]
noncomputable def bsinhExpResidual (y α X : ℝ) : ℝ :=
  X ^ (α + 1) - 2 * y - X ^ (α - 1)

/-- The Newton iteration map
$X \mapsto X - G(X; \alpha) / ((\alpha + 1) X^\alpha - (\alpha - 1) X^{\alpha - 2})$
for solving $G(X; \alpha) = 0$. -/
@[pp_nodot]
noncomputable def bsinhNewtonStep (y α X : ℝ) : ℝ :=
  X - bsinhExpResidual y α X / ((α + 1) * X ^ α - (α - 1) * X ^ (α - 2))

/-- Explicit formula for `Real.bsinhExpResidual`. -/
theorem bsinhExpResidual_def (y α X : ℝ) :
    bsinhExpResidual y α X = X ^ (α + 1) - 2 * y - X ^ (α - 1) :=
  rfl

/-- Explicit formula for `Real.bsinhNewtonStep`. -/
theorem bsinhNewtonStep_def (y α X : ℝ) :
    bsinhNewtonStep y α X =
      X - bsinhExpResidual y α X / ((α + 1) * X ^ α - (α - 1) * X ^ (α - 2)) :=
  rfl

/-- Equivalence between $y = \mathrm{bsinh}(x, \beta)$ and vanishing of the exponential residual
$G(\exp(x); 2\beta - 1) = 0$. -/
theorem bsinh_eq_iff_bsinhExpResidual_exp_eq_zero (x y β : ℝ) :
    y = bsinh x β ↔ bsinhExpResidual y (2 * β - 1) (Real.exp x) = 0 := by
  rw [bsinhExpResidual, bsinh, ← Real.exp_mul, ← Real.exp_mul]
  have h1 : x * (2 * β - 1 + 1) = 2 * β * x := by ring
  have h2 : x * (2 * β - 1 - 1) = 2 * (β - 1) * x := by ring
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- For $\beta \in (0, 1)$, $X = \exp(\mathrm{arg\,bsinh}(y, \beta))$ is a root of
$G(X; 2\beta - 1) = 0$. -/
@[simp, grind =]
theorem bsinhExpResidual_exp_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    bsinhExpResidual y (2 * β - 1) (Real.exp (argBsinh y β)) = 0 :=
  (bsinh_eq_iff_bsinhExpResidual_exp_eq_zero (argBsinh y β) y β).mp (bsinh_argBsinh hβ y).symm

/-- For $\beta \in (0, 1)$ and $X > 0$, $G(X; 2\beta - 1) = 0$ holds if and only if
$X = \exp(\mathrm{arg\,bsinh}(y, \beta))$. -/
theorem bsinhExpResidual_eq_zero_iff_eq_exp_argBsinh {β X : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hX : 0 < X) (y : ℝ) :
    bsinhExpResidual y (2 * β - 1) X = 0 ↔ X = Real.exp (argBsinh y β) := by
  rw [← Real.exp_log hX, ← bsinh_eq_iff_bsinhExpResidual_exp_eq_zero, eq_comm,
    bsinh_eq_iff_eq_argBsinh hβ, Real.exp_eq_exp]

/-- For $\beta \in (0, 1)$ and $y \in \mathbb{R}$, $X = \exp(\mathrm{arg\,bsinh}(y, \beta))$ is the
unique strictly positive root of $G(X; 2\beta - 1) = 0$. -/
theorem existsUnique_pos_bsinhExpResidual_eq_zero {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    ∃! X : ℝ, 0 < X ∧ bsinhExpResidual y (2 * β - 1) X = 0 := by
  refine ⟨Real.exp (argBsinh y β), ⟨Real.exp_pos _, bsinhExpResidual_exp_argBsinh hβ y⟩, ?_⟩
  rintro X ⟨hX, hroot⟩
  exact (bsinhExpResidual_eq_zero_iff_eq_exp_argBsinh hβ hX y).mp hroot

/-- At the symmetric parameter $\beta = 1/2$ ($\alpha = 0$), the quadratic positive root
$y + \sqrt{1 + y^2} = \exp(\mathrm{arsinh}(y))$ satisfies $G(y + \sqrt{1 + y^2}; 0) = 0$. -/
theorem bsinhExpResidual_zero_sqrt (y : ℝ) :
    bsinhExpResidual y 0 (y + Real.sqrt (1 + y ^ 2)) = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h := bsinhExpResidual_exp_argBsinh hhalf y
  rw [argBsinh_half, Real.exp_arsinh] at h
  norm_num at h
  exact h

/-- Derivative of $t \mapsto G(t; \alpha)$ at $X > 0$. -/
theorem hasDerivAt_bsinhExpResidual (y α : ℝ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (fun t ↦ bsinhExpResidual y α t) ((α + 1) * X ^ α - (α - 1) * X ^ (α - 2)) X := by
  have h1 : HasDerivAt (fun t ↦ t ^ (α + 1)) ((α + 1) * X ^ α) X :=
    (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hX.ne')).congr_deriv
      (by rw [show α + 1 - 1 = α by ring])
  have h2 : HasDerivAt (fun t ↦ t ^ (α - 1)) ((α - 1) * X ^ (α - 2)) X :=
    (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hX.ne')).congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring])
  exact (h1.sub_const (2 * y)).fun_sub h2

/-- Pointwise derivative formula for $t \mapsto G(t; \alpha)$ at $X > 0$. -/
theorem deriv_bsinhExpResidual (y α : ℝ) {X : ℝ} (hX : 0 < X) :
    deriv (fun t ↦ bsinhExpResidual y α t) X = (α + 1) * X ^ α - (α - 1) * X ^ (α - 2) :=
  (hasDerivAt_bsinhExpResidual y α hX).deriv

/-- For $\alpha \in (-1, 1)$ and $X > 0$, the Newton denominator
$(\alpha + 1) X^\alpha - (\alpha - 1) X^{\alpha - 2}$ is strictly positive. -/
theorem bsinhNewtonStep_denom_pos {α X : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hX : 0 < X) :
    0 < (α + 1) * X ^ α - (α - 1) * X ^ (α - 2) := by
  have h1 : 0 < (α + 1) * X ^ α := mul_pos (by linarith [hα.1]) (Real.rpow_pos_of_pos hX α)
  have h2 : 0 < (1 - α) * X ^ (α - 2) :=
    mul_pos (by linarith [hα.2]) (Real.rpow_pos_of_pos hX (α - 2))
  linarith

/-- For $\alpha \in (-1, 1)$ and $X > 0$, $\partial_X G(X; \alpha) > 0$. -/
theorem deriv_bsinhExpResidual_pos (y : ℝ) {α X : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hX : 0 < X) :
    0 < deriv (fun t ↦ bsinhExpResidual y α t) X := by
  rw [deriv_bsinhExpResidual y α hX]
  exact bsinhNewtonStep_denom_pos hα hX

/-- Multiplicative factorization of the Newton step for $X > 0$. -/
theorem bsinhNewtonStep_eq_mul (y α : ℝ) {X : ℝ} (hX : 0 < X) :
    bsinhNewtonStep y α X =
      X * (1 - (X ^ (α + 1) - 2 * y - X ^ (α - 1)) /
        ((α + 1) * X ^ (α + 1) - (α - 1) * X ^ (α - 1))) := by
  have hpow1 : X ^ (α + 1) = X * X ^ α := by
    rw [Real.rpow_add hX α 1, Real.rpow_one, mul_comm]
  have hpow2 : X ^ (α - 1) = X * X ^ (α - 2) := by
    have hexp : α - 1 = α - 2 + 1 := by ring
    rw [hexp, Real.rpow_add hX (α - 2) 1, Real.rpow_one, mul_comm]
  have hden : (α + 1) * X ^ (α + 1) - (α - 1) * X ^ (α - 1) =
      X * ((α + 1) * X ^ α - (α - 1) * X ^ (α - 2)) := by
    rw [hpow1, hpow2]
    ring
  rw [bsinhNewtonStep, bsinhExpResidual, hden, mul_sub, mul_one, ← mul_div_assoc,
    mul_div_mul_left _ _ hX.ne']

/-- For $\alpha \in (-1, 1)$ and $X > 0$, $X$ is a fixed point of `Real.bsinhNewtonStep` if and
only if $G(X; \alpha) = 0$. -/
theorem bsinhNewtonStep_eq_self_iff {y α X : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hX : 0 < X) :
    bsinhNewtonStep y α X = X ↔ bsinhExpResidual y α X = 0 := by
  rw [bsinhNewtonStep, sub_eq_self, div_eq_zero_iff]
  exact or_iff_left (bsinhNewtonStep_denom_pos hα hX).ne'

/-- For $\beta \in (0, 1)$, the exact positive root $X = \exp(\mathrm{arg\,bsinh}(y, \beta))$ is a
fixed point of `Real.bsinhNewtonStep`. -/
theorem bsinhNewtonStep_exp_argBsinh {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (y : ℝ) :
    bsinhNewtonStep y (2 * β - 1) (Real.exp (argBsinh y β)) = Real.exp (argBsinh y β) := by
  have hα : 2 * β - 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  exact (bsinhNewtonStep_eq_self_iff hα (Real.exp_pos _)).mpr
    (bsinhExpResidual_exp_argBsinh hβ y)

end Real

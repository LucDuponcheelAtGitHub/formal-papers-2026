module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agathe Sadeghi, Zachary Feinstein,
   "Liquidation Dynamics in DeFi and the Role of Transaction Fees", arXiv:2602.12104 (v1),
   https://arxiv.org/abs/2602.12104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12104.LendingProtocol

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Step vs. Continuous Liquidation Profits and Algorithm 1

Formalization of single-step liquidation profit, continuous infinitesimal liquidation profit via
the Fundamental Theorem of Calculus, two-step subadditivity and Health Factor inequalities
(Appendix A.1), optimal terminal step size `x*`, and Algorithm 1 (`L(CF, κ)`) from Sadeghi and
Feinstein, *Liquidation Dynamics in DeFi and the Role of Transaction Fees* (`arXiv:2602.12104v1`),
proved under standard Lean axioms.

## Main declarations
- `singleStepProfit`: immediate profit from a single discrete liquidation step of size `x`.
- `contLiqProfit`, `contLiqProfit_eq_integral`: continuous infinitesimal liquidation profit and
  its integral representation (Eq. (8) / Eq. (11), `arxiv.tex:335,659`).
- `contLiqProfit_subadditive`, `healthFactor_twoStep_le`: Appendix A.1 two-step profit
  subadditivity and Health Factor monotonicity inequalities.
- `singleStepProfit_le_contLiqProfit`: incremental liquidation dominates a single lump-sum step.
- `optimalTerminalStep`, `singleStepProfit_le_optimalTerminalStep`: unconstrained profit-maximizing
  final liquidation step `x*`.
- `algoProfit`, `algoProfitLiteral`: repaired and literal Algorithm 1 (`L(CF, κ)`) evaluators.
- `twoThresholdProfit`, `multiThresholdProfit`: multi-threshold liquidation profit maximization.
-/

public section

namespace Papers.arxiv_2602_12104

/-- Immediate liquidator profit from a single discrete liquidation step of size `x`:
selling `x * (1 + ℓ)` collateral into the CPMM and repaying `B * x / A` debt (Eq. (2),
`arxiv.tex:273`). -/
@[expose] noncomputable def singleStepProfit (pool : CpmmPool) (ℓ x : ℝ) : ℝ :=
  pool.swapOutA (x * (1 + ℓ)) - pool.B * x / pool.A

/-- Unfolding lemma for `singleStepProfit`. -/
theorem singleStepProfit_def (pool : CpmmPool) (ℓ x : ℝ) :
    singleStepProfit pool ℓ x = pool.swapOutA (x * (1 + ℓ)) - pool.B * x / pool.A :=
  rfl

/-- Expanded formula for `singleStepProfit` matching Eq. (2) (`arxiv.tex:273`):
`B * x * (1 + ℓ) * (1 - γ) / (A + x * (1 + ℓ) * (1 - γ)) - B * x / A`. -/
theorem singleStepProfit_eq (pool : CpmmPool) (ℓ x : ℝ) :
    singleStepProfit pool ℓ x =
      pool.B * x * (1 + ℓ) * (1 - pool.γ) / (pool.A + x * (1 + ℓ) * (1 - pool.γ)) -
        pool.B * x / pool.A := by
  rw [singleStepProfit_def, CpmmPool.swapOutA_def]
  ring

@[simp]
theorem singleStepProfit_zero (pool : CpmmPool) (ℓ : ℝ) :
    singleStepProfit pool ℓ 0 = 0 := by
  simp [singleStepProfit_def pool ℓ 0]

/-- Cumulative profit from continuous infinitesimal liquidations of total size `x`
(Eq. (8) / Eq. (11), `arxiv.tex:335,659`):
`B * ((1 - γ) * (1 + ℓ) - 1) * x / (A + x * (1 - γ) * (1 + ℓ))`. -/
@[expose] noncomputable def contLiqProfit (pool : CpmmPool) (ℓ x : ℝ) : ℝ :=
  pool.B * ((1 - pool.γ) * (1 + ℓ) - 1) * x / (pool.A + x * (1 - pool.γ) * (1 + ℓ))

/-- Unfolding lemma for `contLiqProfit`. -/
theorem contLiqProfit_def (pool : CpmmPool) (ℓ x : ℝ) :
    contLiqProfit pool ℓ x =
      pool.B * ((1 - pool.γ) * (1 + ℓ) - 1) * x / (pool.A + x * (1 - pool.γ) * (1 + ℓ)) :=
  rfl

@[simp]
theorem contLiqProfit_zero (pool : CpmmPool) (ℓ : ℝ) :
    contLiqProfit pool ℓ 0 = 0 := by
  simp [contLiqProfit_def pool ℓ 0]

/-- Continuous liquidation profit is non-negative when `(1 - γ) * (1 + ℓ) ≥ 1` and `x ≥ 0`. -/
theorem contLiqProfit_nonneg {pool : CpmmPool} (hpool : pool.Valid) {ℓ x : ℝ}
    (hℓ : 0 ≤ ℓ) (hprof : 1 ≤ (1 - pool.γ) * (1 + ℓ)) (hx : 0 ≤ x) :
    0 ≤ contLiqProfit pool ℓ x := by
  rw [contLiqProfit_def]
  have hB : 0 < pool.B := hpool.B_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hfac : 0 ≤ (1 - pool.γ) * (1 + ℓ) - 1 := sub_nonneg.mpr hprof
  have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + ℓ) := by positivity
  positivity

/-- Continuous liquidation profit is non-positive when `(1 - γ) * (1 + ℓ) ≤ 1` and `x ≥ 0`. -/
theorem contLiqProfit_nonpos {pool : CpmmPool} (hpool : pool.Valid) {ℓ x : ℝ}
    (hℓ : 0 ≤ ℓ) (hunprof : (1 - pool.γ) * (1 + ℓ) ≤ 1) (hx : 0 ≤ x) :
    contLiqProfit pool ℓ x ≤ 0 := by
  rw [contLiqProfit_def]
  have hB : 0 < pool.B := hpool.B_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hfac : (1 - pool.γ) * (1 + ℓ) - 1 ≤ 0 := sub_nonpos.mpr hunprof
  have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + ℓ) := by positivity
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB.le hfac) hx) hden.le

/-- Marginal profit integrand (Appendix A.1 Eq. (10), `arxiv.tex:654`) at depth `t`:
`(B - y(t)) * ((1 - γ) * (1 + ℓ) - 1) / (A + t * (1 - γ) * (1 + ℓ))`. -/
@[expose] noncomputable def contLiqMarginalDensity (pool : CpmmPool) (ℓ t : ℝ) : ℝ :=
  (pool.B - pool.swapOutA (t * (1 + ℓ))) * ((1 - pool.γ) * (1 + ℓ) - 1) /
    (pool.A + t * (1 - pool.γ) * (1 + ℓ))

/-- Derivative of `contLiqProfit pool ℓ` at `t` equals `contLiqMarginalDensity pool ℓ t`. -/
theorem hasDerivAt_contLiqProfit (pool : CpmmPool) (ℓ t : ℝ)
    (hden : pool.A + t * (1 - pool.γ) * (1 + ℓ) ≠ 0) :
    HasDerivAt (contLiqProfit pool ℓ) (contLiqMarginalDensity pool ℓ t) t := by
  set c := pool.B * ((1 - pool.γ) * (1 + ℓ) - 1)
  have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : HasDerivAt (fun s : ℝ => pool.A + s * (1 - pool.γ) * (1 + ℓ))
      ((1 - pool.γ) * (1 + ℓ)) t := by
    have hid : HasDerivAt (fun s : ℝ => s * ((1 - pool.γ) * (1 + ℓ)))
        ((1 - pool.γ) * (1 + ℓ)) t := by
      simpa using (hasDerivAt_id t).mul_const ((1 - pool.γ) * (1 + ℓ))
    simpa [mul_assoc] using hid.const_add pool.A
  have hdiv := h1.div h2 hden
  refine hdiv.congr_deriv ?_
  have hden' : pool.A + t * (1 + ℓ) * (1 - pool.γ) ≠ 0 := by
    convert hden using 1
    ring
  rw [contLiqMarginalDensity, CpmmPool.B_sub_swapOutA pool hden']
  dsimp only [c]
  field_simp [hden, hden']
  ring

/-- Fundamental Theorem of Calculus proof of Eq. (8) and Eq. (11) (`arxiv.tex:335,659`):
`∫ t in 0..x, contLiqMarginalDensity pool ℓ t = contLiqProfit pool ℓ x`. -/
theorem contLiqProfit_eq_integral {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, contLiqMarginalDensity pool ℓ t) = contLiqProfit pool ℓ x := by
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (contLiqProfit pool ℓ) (contLiqMarginalDensity pool ℓ t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 ≤ t := ht.1
    have hden : 0 < pool.A + t * (1 - pool.γ) * (1 + ℓ) := by positivity
    exact hasDerivAt_contLiqProfit pool ℓ t hden.ne'
  have hint : IntervalIntegrable (contLiqMarginalDensity pool ℓ) MeasureTheory.volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hden : 0 < pool.A + t * (1 - pool.γ) * (1 + ℓ) := by positivity
    have hden' : 0 < pool.A + t * (1 + ℓ) * (1 - pool.γ) := by positivity
    have hcont : ContinuousAt (fun s =>
        (pool.A * pool.B / (pool.A + s * (1 + ℓ) * (1 - pool.γ))) *
          ((1 - pool.γ) * (1 + ℓ) - 1) / (pool.A + s * (1 - pool.γ) * (1 + ℓ))) t := by
      fun_prop (disch := positivity)
    refine hcont.continuousWithinAt.congr ?_ ?_
    · intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hsd : pool.A + s * (1 + ℓ) * (1 - pool.γ) ≠ 0 := by positivity
      rw [contLiqMarginalDensity, CpmmPool.B_sub_swapOutA pool hsd]
    · rw [contLiqMarginalDensity, CpmmPool.B_sub_swapOutA pool hden'.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [contLiqProfit_def]

/-- Exact additivity of two-stage continuous liquidation profit:
`contLiqProfit pool ℓ x₁ + contLiqProfit (contPostPool pool ℓ x₁) ℓ x₂ =
contLiqProfit pool ℓ (x₁ + x₂)`. -/
theorem contLiqProfit_twoStep_eq (pool : CpmmPool) (ℓ x₁ x₂ : ℝ)
    (hd₁ : pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) ≠ 0)
    (hd₁₂ : pool.A + (x₁ + x₂) * (1 - pool.γ) * (1 + ℓ) ≠ 0) :
    contLiqProfit pool ℓ x₁ + contLiqProfit (contPostPool pool ℓ x₁) ℓ x₂ =
      contLiqProfit pool ℓ (x₁ + x₂) := by
  rw [contLiqProfit_def, contLiqProfit_def, contLiqProfit_def, contPostPool_def,
    CpmmPool.swapA_A, CpmmPool.swapA_B, CpmmPool.swapA_γ]
  have heq1 : pool.A + x₁ * (1 + ℓ) * (1 - pool.γ) =
      pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) := by ring
  have heq2 : pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) + x₂ * (1 - pool.γ) * (1 + ℓ) =
      pool.A + (x₁ + x₂) * (1 - pool.γ) * (1 + ℓ) := by ring
  rw [heq1, heq2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
  have hdrel : (pool.A + (x₁ + x₂) * ((1 - pool.γ) * (1 + ℓ))) =
      (pool.A + x₁ * ((1 - pool.γ) * (1 + ℓ))) + x₂ * ((1 - pool.γ) * (1 + ℓ)) := by ring
  have hd₁' : pool.A + x₁ * ((1 - pool.γ) * (1 + ℓ)) ≠ 0 := by
    simpa [mul_assoc] using hd₁
  have hd₁₂' : pool.A + (x₁ + x₂) * ((1 - pool.γ) * (1 + ℓ)) ≠ 0 := by
    simpa [mul_assoc] using hd₁₂
  simp only [mul_assoc] at *
  generalize hd₁_def : pool.A + x₁ * ((1 - pool.γ) * (1 + ℓ)) = d₁ at hdrel hd₁' ⊢
  generalize pool.A + (x₁ + x₂) * ((1 - pool.γ) * (1 + ℓ)) = d₁₂ at hdrel hd₁₂' ⊢
  rw [← mul_div_mul_right _ d₁ hd₁₂', ← add_div, ← mul_div_mul_left _ d₁₂ hd₁']
  congr 1
  rw [hdrel, ← hd₁_def]
  ring

/-- Appendix A.1 profit subadditivity (`π_liq(x₁ + x₂) ≤ π_liq(x₁) + π_liq(x₂; x₁)`) for
continuous marginal liquidation profit. -/
theorem contLiqProfit_subadditive {pool : CpmmPool} (hpool : pool.Valid) {ℓ x₁ x₂ : ℝ}
    (hℓ : 0 ≤ ℓ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    contLiqProfit pool ℓ (x₁ + x₂) ≤
      contLiqProfit pool ℓ x₁ + contLiqProfit (contPostPool pool ℓ x₁) ℓ x₂ := by
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hd₁ : 0 < pool.A + x₁ * (1 - pool.γ) * (1 + ℓ) := by positivity
  have hd₁₂ : 0 < pool.A + (x₁ + x₂) * (1 - pool.γ) * (1 + ℓ) := by positivity
  exact (contLiqProfit_twoStep_eq pool ℓ x₁ x₂ hd₁.ne' hd₁₂.ne').ge

/-- Appendix A.1 two-step subadditivity for discrete liquidation steps: splitting `x₁ + x₂`
into `x₁` followed by `x₂` yields at least as much profit because the second step repays debt
at the depressed spot price `B₁ / A₁ ≤ B₀ / A₀`. -/
theorem singleStepProfit_subadditive {pool : CpmmPool} (hpool : pool.Valid) {ℓ x₁ x₂ : ℝ}
    (hℓ : 0 ≤ ℓ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    singleStepProfit pool ℓ (x₁ + x₂) ≤
      singleStepProfit pool ℓ x₁ + singleStepProfit (contPostPool pool ℓ x₁) ℓ x₂ := by
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hswap : pool.swapOutA ((x₁ + x₂) * (1 + ℓ)) =
      pool.swapOutA (x₁ * (1 + ℓ)) + (contPostPool pool ℓ x₁).swapOutA (x₂ * (1 + ℓ)) := by
    rw [add_mul, contPostPool_def]
    exact CpmmPool.swapOutA_add hpool (mul_nonneg hx₁ h1ℓ.le) (mul_nonneg hx₂ h1ℓ.le)
  have hp_le : (contPostPool pool ℓ x₁).spotPrice ≤ pool.spotPrice :=
    CpmmPool.swapA_spotPrice_le hpool (mul_nonneg hx₁ h1ℓ.le)
  rw [singleStepProfit_def, singleStepProfit_def, singleStepProfit_def, hswap,
    mul_div_right_comm, mul_div_right_comm, mul_div_right_comm,
    ← CpmmPool.spotPrice_def, ← CpmmPool.spotPrice_def]
  nlinarith

/-- Appendix A.1 Health Factor comparison (`HF(x₂; x₁) ≤ HF(x₁ + x₂)`): splitting a discrete
step of size `x₁ + x₂` into `x₁` followed by `x₂` leaves a lower post-step Health Factor because
the second step executes at the depressed spot price `B₁ / A₁ ≤ B₀ / A₀`. -/
theorem healthFactor_twoStep_le {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hc : (x₁ + x₂) * (1 + params.ℓ) ≤ pos.c)
    (hb : (x₁ + x₂) * pool.spotPrice < pos.b) :
    let pos₁ := discretePostPosition pos pool params x₁
    let pool₁ := discretePostPool pool params x₁
    let pos₂ := discretePostPosition pos₁ pool₁ params x₂
    let pool₂ := discretePostPool pool₁ params x₂
    let pos₁₂ := discretePostPosition pos pool params (x₁ + x₂)
    let pool₁₂ := discretePostPool pool params (x₁ + x₂)
    healthFactor pos₂ pool₂ ≤ healthFactor pos₁₂ pool₁₂ := by
  dsimp only
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hp_le : (discretePostPool pool params x₁).spotPrice ≤ pool.spotPrice :=
    CpmmPool.swapA_spotPrice_le hpool (mul_nonneg hx₁ h1ℓ.le)
  have hpool_eq : discretePostPool (discretePostPool pool params x₁) params x₂ =
      discretePostPool pool params (x₁ + x₂) := by
    rw [discretePostPool_def, discretePostPool_def, discretePostPool_def,
      discreteStepCollateral_def, discreteStepCollateral_def, discreteStepCollateral_def,
      CpmmPool.swapA_add hpool (mul_nonneg hx₁ h1ℓ.le)]
    ring_nf
  rw [hpool_eq, healthFactor_eq_at_spotPrice, healthFactor_eq_at_spotPrice,
    healthFactorAtPrice_def, healthFactorAtPrice_def]
  have hc_eq : (discretePostPosition (discretePostPosition pos pool params x₁)
      (discretePostPool pool params x₁) params x₂).c =
      (discretePostPosition pos pool params (x₁ + x₂)).c := by
    simp only [discretePostPosition_def, discreteStepCollateral_def]
    ring
  have hθ_eq : (discretePostPosition (discretePostPosition pos pool params x₁)
      (discretePostPool pool params x₁) params x₂).θ = pos.θ := rfl
  have hθ12_eq : (discretePostPosition pos pool params (x₁ + x₂)).θ = pos.θ := rfl
  have hc_nonneg : 0 ≤ (discretePostPosition pos pool params (x₁ + x₂)).c := by
    simp only [discretePostPosition_def, discreteStepCollateral_def]
    linarith
  have hp2_pos : 0 < (discretePostPool pool params (x₁ + x₂)).spotPrice :=
    CpmmPool.spotPrice_pos (CpmmPool.swapA_valid hpool (mul_nonneg (add_nonneg hx₁ hx₂) h1ℓ.le))
  have hb12_pos : 0 < (discretePostPosition pos pool params (x₁ + x₂)).b := by
    simp only [discretePostPosition_def, discreteStepDebt_def, mul_div_right_comm,
      ← CpmmPool.spotPrice_def]
    linarith
  have hb_le : (discretePostPosition pos pool params (x₁ + x₂)).b ≤
      (discretePostPosition (discretePostPosition pos pool params x₁)
        (discretePostPool pool params x₁) params x₂).b := by
    simp only [discretePostPosition_def, discreteStepDebt_def, mul_div_right_comm,
      ← CpmmPool.spotPrice_def]
    nlinarith
  rw [hc_eq, hθ_eq, hθ12_eq]
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hpos.θ_pos.le hp2_pos.le) hc_nonneg)
    hb12_pos hb_le

/-- Appendix A.1 incremental vs. lump-sum dominance (`arxiv.tex:665`):
for any `x ≥ 0`, continuous marginal liquidation profit dominates single-step lump-sum profit
`singleStepProfit pool ℓ x ≤ contLiqProfit pool ℓ x`. -/
theorem singleStepProfit_le_contLiqProfit {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hx : 0 ≤ x) :
    singleStepProfit pool ℓ x ≤ contLiqProfit pool ℓ x := by
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + ℓ) := by positivity
  rw [singleStepProfit_eq, contLiqProfit_def]
  have hrew : pool.B * ((1 - pool.γ) * (1 + ℓ) - 1) * x /
      (pool.A + x * (1 - pool.γ) * (1 + ℓ)) =
      pool.B * x * (1 + ℓ) * (1 - pool.γ) / (pool.A + x * (1 + ℓ) * (1 - pool.γ)) -
        pool.B * x / (pool.A + x * (1 - pool.γ) * (1 + ℓ)) := by
    have hden' : pool.A + x * (1 + ℓ) * (1 - pool.γ) ≠ 0 := by positivity
    field_simp [hden.ne', hden']
  rw [hrew, sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_left (mul_nonneg hB.le hx) hA
    (by linarith [show 0 ≤ x * (1 - pool.γ) * (1 + ℓ) by positivity])

/-- Remark 2 critical fee threshold `γ_crit = ℓ / (1 + ℓ)` at which `(1 - γ) * (1 + ℓ) = 1`. -/
@[expose] noncomputable def feeThreshold (ℓ : ℝ) : ℝ :=
  ℓ / (1 + ℓ)

/-- Unfolding lemma for `feeThreshold`. -/
theorem feeThreshold_def (ℓ : ℝ) : feeThreshold ℓ = ℓ / (1 + ℓ) :=
  rfl

/-- Liquidation is marginally profitable iff `γ < ℓ / (1 + ℓ)` (Remark 2, `arxiv.tex:372`). -/
theorem profitable_factor_iff (γ : ℝ) {ℓ : ℝ} (hℓ : -1 < ℓ) :
    1 < (1 - γ) * (1 + ℓ) ↔ γ < feeThreshold ℓ := by
  have h1ℓ : 0 < 1 + ℓ := by linarith
  rw [feeThreshold_def, lt_div_iff₀ h1ℓ]
  constructor <;> intro h <;> linarith

/-- Remark 2 zero-derivative condition `(1 - γ) * (1 + ℓ) - 1 = 0 ↔ γ = ℓ / (1 + ℓ)`. -/
theorem marginal_factor_eq_zero_iff (γ : ℝ) {ℓ : ℝ} (hℓ : -1 < ℓ) :
    (1 - γ) * (1 + ℓ) - 1 = 0 ↔ γ = feeThreshold ℓ := by
  have h1ℓ : 0 < 1 + ℓ := by linarith
  rw [feeThreshold_def, eq_div_iff h1ℓ.ne']
  constructor <;> intro h <;> linarith

/-- Unconstrained profit-maximizing final liquidation step size `x*` (Algorithm 1 Step 5,
`arxiv.tex:363`): `x* = A * (√((1 - γ) * (1 + ℓ)) - 1) / ((1 - γ) * (1 + ℓ))`. -/
@[expose] noncomputable def optimalTerminalStep (pool : CpmmPool) (ℓ : ℝ) : ℝ :=
  pool.A * (Real.sqrt ((1 - pool.γ) * (1 + ℓ)) - 1) / ((1 - pool.γ) * (1 + ℓ))

/-- Unfolding lemma for `optimalTerminalStep`. -/
theorem optimalTerminalStep_def (pool : CpmmPool) (ℓ : ℝ) :
    optimalTerminalStep pool ℓ =
      pool.A * (Real.sqrt ((1 - pool.γ) * (1 + ℓ)) - 1) / ((1 - pool.γ) * (1 + ℓ)) :=
  rfl

/-- `optimalTerminalStep` is non-negative whenever `(1 - γ) * (1 + ℓ) ≥ 1` and `A ≥ 0`. -/
theorem optimalTerminalStep_nonneg {pool : CpmmPool} (hpool : pool.Valid) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hprof : 1 ≤ (1 - pool.γ) * (1 + ℓ)) :
    0 ≤ optimalTerminalStep pool ℓ := by
  rw [optimalTerminalStep_def]
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hsqrt : 1 ≤ Real.sqrt ((1 - pool.γ) * (1 + ℓ)) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hprof)
  have hnum : 0 ≤ Real.sqrt ((1 - pool.γ) * (1 + ℓ)) - 1 := sub_nonneg.mpr hsqrt
  positivity

/-- Closed-form maximum single-step profit achieved at `x*`:
`singleStepProfit pool ℓ (optimalTerminalStep pool ℓ) =
B * (√((1 - γ) * (1 + ℓ)) - 1)² / ((1 - γ) * (1 + ℓ))`. -/
theorem singleStepProfit_optimalTerminalStep {pool : CpmmPool} (hpool : pool.Valid) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    singleStepProfit pool ℓ (optimalTerminalStep pool ℓ) =
      pool.B * (Real.sqrt ((1 - pool.γ) * (1 + ℓ)) - 1) ^ 2 / ((1 - pool.γ) * (1 + ℓ)) := by
  set u := (1 - pool.γ) * (1 + ℓ)
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hu : 0 < u := by positivity
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hden : pool.A + optimalTerminalStep pool ℓ * (1 + ℓ) * (1 - pool.γ) =
      pool.A * Real.sqrt u := by
    rw [optimalTerminalStep_def]
    change pool.A + pool.A * (Real.sqrt u - 1) / u * (1 + ℓ) * (1 - pool.γ) = pool.A * Real.sqrt u
    have hu' : (1 + ℓ) * (1 - pool.γ) = u := by dsimp [u]; ring
    rw [mul_assoc _ (1 + ℓ), hu', div_mul_cancel₀ _ hu.ne']
    ring
  rw [singleStepProfit_eq, hden, optimalTerminalStep_def]
  change pool.B * (pool.A * (Real.sqrt u - 1) / u) * (1 + ℓ) * (1 - pool.γ) /
      (pool.A * Real.sqrt u) - pool.B * (pool.A * (Real.sqrt u - 1) / u) / pool.A =
    pool.B * (Real.sqrt u - 1) ^ 2 / u
  have hu' : (1 + ℓ) * (1 - pool.γ) = u := by dsimp [u]; ring
  rw [mul_assoc (pool.B * _) (1 + ℓ), hu']
  have hsr : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  field_simp [hA.ne', hu.ne', hsr]
  ring_nf
  rw [show Real.sqrt u ^ 3 = Real.sqrt u ^ 2 * Real.sqrt u by ring, hsq]
  dsimp only [u]
  ring

/-- Global single-step optimality of `x*`: for every `x ≥ 0`,
`singleStepProfit pool ℓ x ≤ singleStepProfit pool ℓ (optimalTerminalStep pool ℓ)`. -/
theorem singleStepProfit_le_optimalTerminalStep {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hx : 0 ≤ x) :
    singleStepProfit pool ℓ x ≤ singleStepProfit pool ℓ (optimalTerminalStep pool ℓ) := by
  set u := (1 - pool.γ) * (1 + ℓ)
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hu : 0 < u := by positivity
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hden : 0 < pool.A + x * u := by positivity
  rw [singleStepProfit_optimalTerminalStep hpool hℓ, singleStepProfit_eq]
  have hrew : pool.B * x * (1 + ℓ) * (1 - pool.γ) / (pool.A + x * (1 + ℓ) * (1 - pool.γ)) -
      pool.B * x / pool.A = pool.B * x * u / (pool.A + x * u) - pool.B * x / pool.A := by
    have hu' : (1 + ℓ) * (1 - pool.γ) = u := by dsimp [u]; ring
    rw [mul_assoc (pool.B * x) (1 + ℓ), hu', mul_assoc x (1 + ℓ), hu']
  rw [hrew, ← sub_nonneg]
  have hdiff : pool.B * (Real.sqrt u - 1) ^ 2 / u -
      (pool.B * x * u / (pool.A + x * u) - pool.B * x / pool.A) =
      pool.B * (pool.A * (Real.sqrt u - 1) - x * u) ^ 2 /
        (pool.A * u * (pool.A + x * u)) := by
    field_simp [hA.ne', hu.ne', hden.ne']
    ring_nf
    rw [hsq]
    dsimp only [u]
    ring
  rw [hdiff]
  positivity

/-- Minimum of a finite `ℝ` bound `a` and a `WithTop ℝ` bound `b`, returning `a` when `b = ⊤`. -/
@[expose] noncomputable def minRealWithTop (a : ℝ) (b : WithTop ℝ) : ℝ :=
  match b with
  | ⊤ => a
  | (r : ℝ) => min a r

/-- Unfolding lemma for `minRealWithTop`. -/
theorem minRealWithTop_def (a : ℝ) (b : WithTop ℝ) :
    minRealWithTop a b =
      match b with
      | ⊤ => a
      | (r : ℝ) => min a r :=
  rfl

@[simp]
theorem minRealWithTop_top (a : ℝ) : minRealWithTop a ⊤ = a :=
  rfl

@[simp]
theorem minRealWithTop_coe (a r : ℝ) : minRealWithTop a (r : ℝ) = min a r :=
  rfl

/-- `minRealWithTop a b ≤ a` unconditionally. -/
theorem minRealWithTop_le_left (a : ℝ) (b : WithTop ℝ) : minRealWithTop a b ≤ a := by
  cases b with
  | top => exact le_refl a
  | coe r => exact min_le_left a r

/-- `(minRealWithTop a b : WithTop ℝ) ≤ b` unconditionally. -/
theorem coe_minRealWithTop_le_right (a : ℝ) (b : WithTop ℝ) :
    (minRealWithTop a b : WithTop ℝ) ≤ b := by
  cases b with
  | top => exact le_top
  | coe r => exact WithTop.coe_le_coe.mpr (min_le_right a r)

/-- Repaired Algorithm 1 (`L(CF, κ)`, `arxiv.tex:339-369`):
1. Returns `0` when `HF(c, b, A, B) > CF` or `γ ≥ ℓ / (1 + ℓ)`.
2. Integrates continuous infinitesimal liquidations up to `x_liq = min {x_c, x_b, x_{cf}}`
   using the corrected quadratic linear term `+CF * (2*A*b*(1-γ)*(1+ℓ) - B*A) + θ*B*A*(1+ℓ)`.
3. If `x_{cf} < min {x_c, x_b}`, executes one final optimal bounded step
   `x_last = min {x_c - x_{cf}, x_{κb}(\bar{b}, \bar{A}, \bar{B}), x^*}` from the `HF = CF`
   state `(c - x_{cf}*(1+ℓ), \bar{b}, \bar{A}, \bar{B})`. -/
@[expose] noncomputable def algoProfit (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
    0
  else
    let xc := collateralCap pos params
    let xb := fullDebtCapLiteral pos pool params
    let xcf := closingFactorCap pos pool params
    let xcfClamped : WithTop ℝ := xcf.map (max 0)
    let xliq := minRealWithTop (minRealWithTop xc xb) xcfClamped
    let piliq := contLiqProfit pool params.ℓ xliq
    let pilast :=
      match xcf with
      | ⊤ => 0
      | (r : ℝ) =>
        let r0 := max 0 r
        if r0 < minRealWithTop xc xb then
          let poolBar := contPostPool pool params.ℓ r0
          let posBar := contPostPosition pos pool params.ℓ r0
          let xkb := debtCapLiteral posBar poolBar params
          let xstar := optimalTerminalStep poolBar params.ℓ
          let xlast := max 0 (minRealWithTop (min (xc - r0) xstar) xkb)
          singleStepProfit poolBar params.ℓ xlast
        else
          0
    piliq + pilast

/-- Unfolding lemma for `algoProfit`. -/
theorem algoProfit_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    algoProfit pos pool params =
      if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
        0
      else
        let xc := collateralCap pos params
        let xb := fullDebtCapLiteral pos pool params
        let xcf := closingFactorCap pos pool params
        let xcfClamped : WithTop ℝ := xcf.map (max 0)
        let xliq := minRealWithTop (minRealWithTop xc xb) xcfClamped
        let piliq := contLiqProfit pool params.ℓ xliq
        let pilast :=
          match xcf with
          | ⊤ => 0
          | (r : ℝ) =>
            let r0 := max 0 r
            if r0 < minRealWithTop xc xb then
              let poolBar := contPostPool pool params.ℓ r0
              let posBar := contPostPosition pos pool params.ℓ r0
              let xkb := debtCapLiteral posBar poolBar params
              let xstar := optimalTerminalStep poolBar params.ℓ
              let xlast := max 0 (minRealWithTop (min (xc - r0) xstar) xkb)
              singleStepProfit poolBar params.ℓ xlast
            else
              0
        piliq + pilast :=
  rfl

/-- Total cumulative collateral base size `x_liq + x_last` liquidated by Algorithm 1 (`L(CF, κ)`),
returning `0` when `HF(c, b, A, B) > CF` or `γ ≥ ℓ / (1 + ℓ)`. -/
@[expose] noncomputable def algoTotalLiquidated (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
    0
  else
    let xc := collateralCap pos params
    let xb := fullDebtCapLiteral pos pool params
    let xcf := closingFactorCap pos pool params
    let xliq := minRealWithTop (minRealWithTop xc xb) (xcf.map (max 0))
    let xlast :=
      match xcf with
      | ⊤ => 0
      | (r : ℝ) =>
        let r0 := max 0 r
        if r0 < minRealWithTop xc xb then
          let poolBar := contPostPool pool params.ℓ r0
          let posBar := contPostPosition pos pool params.ℓ r0
          let xkb := debtCapLiteral posBar poolBar params
          let xstar := optimalTerminalStep poolBar params.ℓ
          max 0 (minRealWithTop (min (xc - r0) xstar) xkb)
        else
          0
    xliq + xlast

/-- Unfolding lemma for `algoTotalLiquidated`. -/
theorem algoTotalLiquidated_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    algoTotalLiquidated pos pool params =
      if healthFactor pos pool > params.CF ∨ pool.γ ≥ feeThreshold params.ℓ then
        0
      else
        let xc := collateralCap pos params
        let xb := fullDebtCapLiteral pos pool params
        let xcf := closingFactorCap pos pool params
        let xliq := minRealWithTop (minRealWithTop xc xb) (xcf.map (max 0))
        let xlast :=
          match xcf with
          | ⊤ => 0
          | (r : ℝ) =>
            let r0 := max 0 r
            if r0 < minRealWithTop xc xb then
              let poolBar := contPostPool pool params.ℓ r0
              let posBar := contPostPosition pos pool params.ℓ r0
              let xkb := debtCapLiteral posBar poolBar params
              let xstar := optimalTerminalStep poolBar params.ℓ
              max 0 (minRealWithTop (min (xc - r0) xstar) xkb)
            else
              0
        xliq + xlast :=
  rfl

private theorem min_collateralCap_fullDebtCap_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) := by
  have hxc : 0 ≤ collateralCap pos params :=
    div_nonneg hpos.c_nonneg hparams.one_add_ℓ_pos.le
  rw [minRealWithTop_def, fullDebtCapLiteral_def, debtCapLiteral_def]
  dsimp only
  split_ifs with hd
  · exact hxc
  · push Not at hd
    refine le_min hxc ?_
    have hB : 0 < pool.B := hpool.B_pos
    have hb : 0 < pos.b := hpos.b_pos
    have hA : 0 < pool.A := hpool.A_pos
    positivity

/-- Total liquidated base size `algoTotalLiquidated` is non-negative on valid inputs. -/
theorem algoTotalLiquidated_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ algoTotalLiquidated pos pool params := by
  have hxb :
      0 ≤ minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) :=
    min_collateralCap_fullDebtCap_nonneg hpos hpool hparams
  rw [algoTotalLiquidated_def]
  split_ifs with hcond
  · exact le_refl 0
  · dsimp only
    cases closingFactorCap pos pool params with
    | top =>
      simp only [WithTop.map_top, minRealWithTop_top]
      linarith
    | coe r =>
      simp only [WithTop.map_coe, minRealWithTop_coe]
      have hxliq :
          0 ≤ min
            (minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params))
            (max 0 r) :=
        le_min hxb (le_max_left 0 r)
      split_ifs
      · linarith [le_max_left 0 (minRealWithTop
          (min (collateralCap pos params - max 0 r)
            (optimalTerminalStep (contPostPool pool params.ℓ (max 0 r)) params.ℓ))
          (debtCapLiteral (contPostPosition pos pool params.ℓ (max 0 r))
            (contPostPool pool params.ℓ (max 0 r)) params))]
      · linarith

/-- Total liquidated base size `algoTotalLiquidated` never exceeds the borrower's collateral cap
`collateralCap pos params = c / (1 + ℓ)`. -/
theorem algoTotalLiquidated_le_collateralCap {pos : LendingPosition} (hpos : pos.Valid)
    (pool : CpmmPool) {params : LiquidationParams} (hparams : params.Valid) :
    algoTotalLiquidated pos pool params ≤ collateralCap pos params := by
  have hxc : 0 ≤ collateralCap pos params :=
    div_nonneg hpos.c_nonneg hparams.one_add_ℓ_pos.le
  have hxb_le :
      minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) ≤
        collateralCap pos params :=
    minRealWithTop_le_left _ _
  rw [algoTotalLiquidated_def]
  split_ifs with hcond
  · exact hxc
  · dsimp only
    cases closingFactorCap pos pool params with
    | top =>
      simp only [WithTop.map_top, minRealWithTop_top]
      linarith
    | coe r =>
      simp only [WithTop.map_coe, minRealWithTop_coe]
      set r0 := max 0 r
      split_ifs with hr
      · have hxliq :
            min (minRealWithTop (collateralCap pos params)
              (fullDebtCapLiteral pos pool params)) r0 =
              r0 :=
          min_eq_right hr.le
        have hr0_le : r0 ≤ collateralCap pos params := hr.le.trans hxb_le
        have hxlast :
            max 0 (minRealWithTop
              (min (collateralCap pos params - r0)
                (optimalTerminalStep (contPostPool pool params.ℓ r0) params.ℓ))
              (debtCapLiteral (contPostPosition pos pool params.ℓ r0)
                (contPostPool pool params.ℓ r0) params)) ≤
              collateralCap pos params - r0 := by
          rw [max_le_iff]
          refine ⟨sub_nonneg.mpr hr0_le, ?_⟩
          exact (minRealWithTop_le_left _ _).trans (min_le_left _ _)
        linarith
      · have hxliq :
            min (minRealWithTop (collateralCap pos params)
              (fullDebtCapLiteral pos pool params)) r0 ≤
              collateralCap pos params :=
          (min_le_left _ _).trans hxb_le
        linarith

/-- Literal Algorithm 1 (`arxiv.tex:343-368`) preserving the paper's reversed Step 0
inequality `γ ≤ ℓ / (1 + ℓ)` and negated Step 2 `Λ` coefficient `-CF * (...)` for Formalization
Notes comparison. -/
@[expose] noncomputable def algoProfitLiteral (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  if healthFactor pos pool > params.CF ∨ pool.γ ≤ feeThreshold params.ℓ then
    0
  else
    let xc := collateralCap pos params
    let xb := fullDebtCapLiteral pos pool params
    let Λlit := -params.CF * (2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) -
      pool.B * pool.A) + pos.θ * pool.B * pool.A * (1 + params.ℓ)
    let Γ := cfGamma pos pool params
    let Dlit := Λlit ^ 2 + 4 * params.CF * Γ *
      (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)
    let xcf : WithTop ℝ := if Γ = 0 ∨ Dlit < 0 then ⊤
      else ↑((Λlit + Real.sqrt Dlit) / (2 * params.CF * Γ))
    let xliq := minRealWithTop (minRealWithTop xc xb) xcf
    let piliq := contLiqProfit pool params.ℓ xliq
    let pilast :=
      match xcf with
      | ⊤ => 0
      | (r : ℝ) =>
        if r < minRealWithTop xc xb then
          let ycf := pool.swapOutA (r * (1 + params.ℓ))
          let bBar := pos.b - ycf / (1 + params.ℓ)
          let poolBar := contPostPool pool params.ℓ r
          let posBar : LendingPosition := ⟨pos.c - r * (1 + params.ℓ), bBar, pos.θ⟩
          let xkb := debtCapLiteral posBar poolBar params
          let xstar := optimalTerminalStep poolBar params.ℓ
          let xlast := minRealWithTop (min (xc - r) xstar) xkb
          singleStepProfit poolBar params.ℓ xlast
        else
          0
    piliq + pilast

/-- Unfolding lemma for `algoProfitLiteral`. -/
theorem algoProfitLiteral_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    algoProfitLiteral pos pool params =
      if healthFactor pos pool > params.CF ∨ pool.γ ≤ feeThreshold params.ℓ then
        0
      else
        let xc := collateralCap pos params
        let xb := fullDebtCapLiteral pos pool params
        let Λlit := -params.CF * (2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) -
          pool.B * pool.A) + pos.θ * pool.B * pool.A * (1 + params.ℓ)
        let Γ := cfGamma pos pool params
        let Dlit := Λlit ^ 2 + 4 * params.CF * Γ *
          (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)
        let xcf : WithTop ℝ := if Γ = 0 ∨ Dlit < 0 then ⊤
          else ↑((Λlit + Real.sqrt Dlit) / (2 * params.CF * Γ))
        let xliq := minRealWithTop (minRealWithTop xc xb) xcf
        let piliq := contLiqProfit pool params.ℓ xliq
        let pilast :=
          match xcf with
          | ⊤ => 0
          | (r : ℝ) =>
            if r < minRealWithTop xc xb then
              let ycf := pool.swapOutA (r * (1 + params.ℓ))
              let bBar := pos.b - ycf / (1 + params.ℓ)
              let poolBar := contPostPool pool params.ℓ r
              let posBar : LendingPosition := ⟨pos.c - r * (1 + params.ℓ), bBar, pos.θ⟩
              let xkb := debtCapLiteral posBar poolBar params
              let xstar := optimalTerminalStep poolBar params.ℓ
              let xlast := minRealWithTop (min (xc - r) xstar) xkb
              singleStepProfit poolBar params.ℓ xlast
            else
              0
        piliq + pilast :=
  rfl

/-- Two-threshold optimal liquidation profit `max {L(CF, 1), L(1, κ)}`
(Section 3.2, `arxiv.tex:377`). -/
@[expose] noncomputable def twoThresholdProfit (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  max (algoProfit pos pool { params with κ := 1 }) (algoProfit pos pool { params with CF := 1 })

/-- Unfolding lemma for `twoThresholdProfit`. -/
theorem twoThresholdProfit_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    twoThresholdProfit pos pool params =
      max (algoProfit pos pool { params with κ := 1 })
        (algoProfit pos pool { params with CF := 1 }) :=
  rfl

/-- General finite-set multi-threshold liquidation profit `max_{i ∈ N} {L(CF_i, κ_i)}`
(Section 3.2, `arxiv.tex:376`). -/
@[expose] noncomputable def multiThresholdProfit (pos : LendingPosition) (pool : CpmmPool)
    (ℓ : ℝ) (pairs : Finset (ℝ × ℝ)) (hne : pairs.Nonempty) : ℝ :=
  pairs.sup' hne (fun p => algoProfit pos pool ⟨ℓ, p.1, p.2⟩)

/-- Unfolding lemma for `multiThresholdProfit`. -/
theorem multiThresholdProfit_def (pos : LendingPosition) (pool : CpmmPool)
    (ℓ : ℝ) (pairs : Finset (ℝ × ℝ)) (hne : pairs.Nonempty) :
    multiThresholdProfit pos pool ℓ pairs hne =
      pairs.sup' hne (fun p => algoProfit pos pool ⟨ℓ, p.1, p.2⟩) :=
  rfl

/-- Section 3.2: the Aave-style two-threshold profit `max {L(CF, 1), L(1, κ)}` coincides with
`multiThresholdProfit` evaluated on `{(CF, 1), (1, κ)}`. -/
theorem twoThresholdProfit_eq_multiThresholdProfit (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    twoThresholdProfit pos pool params =
      multiThresholdProfit pos pool params.ℓ {(params.CF, 1), (1, params.κ)} (by simp) := by
  rw [twoThresholdProfit_def pos pool params, multiThresholdProfit_def pos pool params.ℓ,
    Finset.sup'_insert (H := Finset.singleton_nonempty _), Finset.sup'_singleton]

/-- First branch bound `L(CF, 1) ≤ max {L(CF, 1), L(1, κ)}`. -/
theorem algoProfit_le_twoThresholdProfit_left (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    algoProfit pos pool { params with κ := 1 } ≤ twoThresholdProfit pos pool params :=
  le_max_left _ _

/-- Second branch bound `L(1, κ) ≤ max {L(CF, 1), L(1, κ)}`. -/
theorem algoProfit_le_twoThresholdProfit_right (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    algoProfit pos pool { params with CF := 1 } ≤ twoThresholdProfit pos pool params :=
  le_max_right _ _

private theorem singleStepProfit_nonneg_of_le_optimal {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hprof : 1 ≤ (1 - pool.γ) * (1 + ℓ))
    (hx0 : 0 ≤ x) (hxopt : x ≤ optimalTerminalStep pool ℓ) :
    0 ≤ singleStepProfit pool ℓ x := by
  set u := (1 - pool.γ) * (1 + ℓ)
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hu : 0 < u := by positivity
  have hsqrt_ge : 1 ≤ Real.sqrt u :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hprof)
  have hsqrt_le_u : Real.sqrt u ≤ u := by
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
    nlinarith [sq_nonneg (Real.sqrt u - 1)]
  have hxu_le : x * u ≤ pool.A * (Real.sqrt u - 1) := by
    rw [optimalTerminalStep_def] at hxopt
    exact (le_div_iff₀ hu).mp hxopt
  have hden_le : pool.A + x * u ≤ pool.A * u := by
    nlinarith
  have hden : 0 < pool.A + x * (1 + ℓ) * (1 - pool.γ) := by positivity
  rw [singleStepProfit_eq, sub_nonneg, div_le_div_iff₀ hA hden]
  have hu' : (1 + ℓ) * (1 - pool.γ) = u := by dsimp [u]; ring
  rw [mul_assoc (pool.B * x) (1 + ℓ), hu', mul_assoc x (1 + ℓ), hu']
  have hmul_le : pool.B * x * (pool.A + x * u) ≤ pool.B * x * (pool.A * u) :=
    mul_le_mul_of_nonneg_left hden_le (mul_nonneg hB.le hx0)
  linarith [show pool.B * x * u * pool.A = pool.B * x * (pool.A * u) by ring]

private theorem algoProfit_nonneg_of_valid {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ algoProfit pos pool params := by
  have hxb :
      0 ≤ minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) :=
    min_collateralCap_fullDebtCap_nonneg hpos hpool hparams
  rw [algoProfit_def]
  split_ifs with hcond
  · exact le_refl 0
  · push Not at hcond
    have hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ) :=
      ((profitable_factor_iff pool.γ (by linarith [hparams.ℓ_nonneg])).mpr hcond.2).le
    dsimp only
    cases closingFactorCap pos pool params with
    | top =>
      simp only [WithTop.map_top, minRealWithTop_top]
      linarith [contLiqProfit_nonneg hpool hparams.ℓ_nonneg hprof hxb]
    | coe r =>
      simp only [WithTop.map_coe, minRealWithTop_coe]
      set r0 := max 0 r
      have hr0 : 0 ≤ r0 := le_max_left 0 r
      have hxliq0 :
          0 ≤ min
            (minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params)) r0 :=
        le_min hxb hr0
      have hp1 : 0 ≤ contLiqProfit pool params.ℓ
          (min (minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params)) r0)
            :=
        contLiqProfit_nonneg hpool hparams.ℓ_nonneg hprof hxliq0
      split_ifs with hr
      · have hpoolBar : (contPostPool pool params.ℓ r0).Valid :=
          CpmmPool.swapA_valid hpool (mul_nonneg hr0 hparams.one_add_ℓ_pos.le)
        have hopt0 : 0 ≤ optimalTerminalStep (contPostPool pool params.ℓ r0) params.ℓ :=
          optimalTerminalStep_nonneg hpoolBar hparams.ℓ_nonneg hprof
        set xlast := max 0 (minRealWithTop
          (min (collateralCap pos params - r0)
            (optimalTerminalStep (contPostPool pool params.ℓ r0) params.ℓ))
          (debtCapLiteral (contPostPosition pos pool params.ℓ r0)
            (contPostPool pool params.ℓ r0) params))
        have hxlast0 : 0 ≤ xlast := le_max_left 0 _
        have hxlast_opt : xlast ≤ optimalTerminalStep (contPostPool pool params.ℓ r0) params.ℓ := by
          rw [max_le_iff]
          exact ⟨hopt0, (minRealWithTop_le_left _ _).trans (min_le_right _ _)⟩
        have hp2 : 0 ≤ singleStepProfit (contPostPool pool params.ℓ r0) params.ℓ xlast :=
          singleStepProfit_nonneg_of_le_optimal hpoolBar hparams.ℓ_nonneg hprof hxlast0 hxlast_opt
        linarith
      · linarith

/-- Two-threshold optimal liquidation profit `twoThresholdProfit` is non-negative on valid
inputs. -/
theorem twoThresholdProfit_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ twoThresholdProfit pos pool params := by
  have hparams1 : ({ params with κ := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff] at hparams ⊢
    exact ⟨hparams.1, hparams.2.1, hparams.2.2.1, zero_lt_one, le_refl 1⟩
  exact (algoProfit_nonneg_of_valid hpos hpool hparams1).trans
    (algoProfit_le_twoThresholdProfit_left pos pool params)

/-- When `1 < healthFactor pos pool` and `params.Valid` (`CF ≤ 1`), neither `(CF, 1)` nor `(1, κ)`
triggers liquidation, so `twoThresholdProfit pos pool params = 0`. -/
theorem twoThresholdProfit_eq_zero_of_one_lt_hf (pos : LendingPosition) (pool : CpmmPool)
    {params : LiquidationParams} (hparams : params.Valid) (hhf : 1 < healthFactor pos pool) :
    twoThresholdProfit pos pool params = 0 := by
  have h1 : algoProfit pos pool { params with κ := 1 } = 0 := by
    rw [algoProfit_def]
    exact ite_eq_left_iff.mpr fun h => False.elim (h (Or.inl (hparams.CF_le_one.trans_lt hhf)))
  have h2 : algoProfit pos pool { params with CF := 1 } = 0 := by
    rw [algoProfit_def]
    exact ite_eq_left_iff.mpr fun h => False.elim (h (Or.inl hhf))
  rw [twoThresholdProfit_def, h1, h2, max_self]

/-- Every threshold pair `pair ∈ pairs` achieves Algorithm 1 profit bounded above by
`multiThresholdProfit pos pool ℓ pairs hne`. -/
theorem algoProfit_le_multiThresholdProfit (pos : LendingPosition) (pool : CpmmPool)
    (ℓ : ℝ) {pairs : Finset (ℝ × ℝ)} (hne : pairs.Nonempty)
    {pair : ℝ × ℝ} (hmem : pair ∈ pairs) :
    algoProfit pos pool ⟨ℓ, pair.1, pair.2⟩ ≤ multiThresholdProfit pos pool ℓ pairs hne := by
  rw [multiThresholdProfit_def]
  exact Finset.le_sup' (fun p => algoProfit pos pool ⟨ℓ, p.1, p.2⟩) hmem

end Papers.arxiv_2602_12104

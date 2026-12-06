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

public import Papers.arxiv_2602_12104.Cpmm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.WithBot

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DeFi Lending Protocol State, Health Factor, and Liquidation Threshold Caps

Formalization of the decentralized lending protocol model, Health Factor dynamics, continuous vs.
discrete debt settlement, and liquidation threshold caps (`x_c`, `x_{κb}`, `x_{cf}`, and sandwich
bounds) from Sadeghi and Feinstein, *Liquidation Dynamics in DeFi and the Role of Transaction
Fees* (`arXiv:2602.12104v1`), proved under standard Lean axioms.

## Main declarations
- `LendingPosition`, `LendingPosition.Valid`: borrower collateral `c`, debt `b`, and haircut `θ`.
- `LiquidationParams`, `LiquidationParams.Valid`: liquidation bonus `ℓ`, closing factor `CF`,
  and maximum liquidation fraction `κ`.
- `healthFactor`, `healthFactorAtPrice`: borrower Health Factor `θ * B * c / (A * b)`.
- `discretePostPosition`, `discretePostPool`, `healthFactor_discretePost_eq`: post-liquidation
  state and Health Factor update equation.
- `contDebtRepaid`, `contDebtRepaid_eq_integral`: continuous infinitesimal debt repayment and its
  Fundamental Theorem of Calculus representation.
- `collateralCap`, `debtCapLiteral`, `debtCapActual`, `closingFactorCap`: liquidation caps in
  `ℝ` and `WithTop ℝ`, together with quadratic root characterization.
- `sandwichTriggerLowerBound`, `sandwichLiquidityUpperBound`: Remark 4 frontrunning thresholds.
-/

public section

namespace Papers.arxiv_2602_12104

/-- Borrower position in a DeFi lending protocol holding `c` units of risky collateral with
haircut (liquidation threshold) `θ` against `b` units of numéraire/stablecoin debt. -/
@[ext]
structure LendingPosition where
  /-- Amount of collateral deposited by the borrower. -/
  c : ℝ
  /-- Outstanding debt owed by the borrower. -/
  b : ℝ
  /-- Collateral haircut / liquidation threshold weight `θ ∈ (0, 1]`. -/
  θ : ℝ

namespace LendingPosition

/-- A lending position is valid when collateral is non-negative, debt is strictly positive,
and the collateral haircut satisfies `0 < θ ≤ 1`. -/
@[expose] def Valid (pos : LendingPosition) : Prop :=
  0 ≤ pos.c ∧ 0 < pos.b ∧ 0 < pos.θ ∧ pos.θ ≤ 1

@[simp]
theorem valid_iff (pos : LendingPosition) :
    pos.Valid ↔ 0 ≤ pos.c ∧ 0 < pos.b ∧ 0 < pos.θ ∧ pos.θ ≤ 1 := by
  rfl

/-- Collateral non-negativity extracted from position validity. -/
theorem Valid.c_nonneg {pos : LendingPosition} (h : pos.Valid) : 0 ≤ pos.c :=
  h.1

/-- Strict positivity of outstanding debt extracted from position validity. -/
theorem Valid.b_pos {pos : LendingPosition} (h : pos.Valid) : 0 < pos.b :=
  h.2.1

/-- Strict positivity of the collateral haircut extracted from position validity. -/
theorem Valid.θ_pos {pos : LendingPosition} (h : pos.Valid) : 0 < pos.θ :=
  h.2.2.1

/-- Upper bound `θ ≤ 1` extracted from position validity. -/
theorem Valid.θ_le_one {pos : LendingPosition} (h : pos.Valid) : pos.θ ≤ 1 :=
  h.2.2.2

/-- Concrete valid borrower position (`c = 6`, `b = 10000`, `θ = 0.85`). -/
example : LendingPosition.Valid ⟨6, 10000, 85 / 100⟩ := by
  rw [valid_iff]
  norm_num

end LendingPosition

/-- Protocol-level liquidation parameters: liquidator bonus `ℓ`, health factor closing threshold
`CF`, and maximum per-transaction debt liquidation fraction `κ`. -/
@[ext]
structure LiquidationParams where
  /-- Liquidation bonus / discount rate `ℓ ≥ 0` (liquidator receives `x * (1 + ℓ)` collateral). -/
  ℓ : ℝ
  /-- Closing factor Health Factor threshold `CF ∈ (0, 1]`. -/
  CF : ℝ
  /-- Maximum fraction `κ ∈ (0, 1]` of outstanding debt repayable in one liquidation. -/
  κ : ℝ

namespace LiquidationParams

/-- Liquidation parameters are valid when `0 ≤ ℓ`, `0 < CF ≤ 1`, and `0 < κ ≤ 1`. -/
@[expose] def Valid (params : LiquidationParams) : Prop :=
  0 ≤ params.ℓ ∧ 0 < params.CF ∧ params.CF ≤ 1 ∧ 0 < params.κ ∧ params.κ ≤ 1

@[simp]
theorem valid_iff (params : LiquidationParams) :
    params.Valid ↔ 0 ≤ params.ℓ ∧ 0 < params.CF ∧ params.CF ≤ 1 ∧ 0 < params.κ ∧ params.κ ≤ 1 := by
  rfl

/-- Liquidation bonus non-negativity extracted from parameter validity. -/
theorem Valid.ℓ_nonneg {params : LiquidationParams} (h : params.Valid) : 0 ≤ params.ℓ :=
  h.1

/-- Strict positivity of `1 + ℓ` extracted from parameter validity. -/
theorem Valid.one_add_ℓ_pos {params : LiquidationParams} (h : params.Valid) : 0 < 1 + params.ℓ := by
  linarith [h.ℓ_nonneg]

/-- Strict positivity of the closing factor `CF` extracted from parameter validity. -/
theorem Valid.CF_pos {params : LiquidationParams} (h : params.Valid) : 0 < params.CF :=
  h.2.1

/-- Upper bound `CF ≤ 1` extracted from parameter validity. -/
theorem Valid.CF_le_one {params : LiquidationParams} (h : params.Valid) : params.CF ≤ 1 :=
  h.2.2.1

/-- Strict positivity of the maximum liquidation fraction `κ`. -/
theorem Valid.κ_pos {params : LiquidationParams} (h : params.Valid) : 0 < params.κ :=
  h.2.2.2.1

/-- Upper bound `κ ≤ 1` extracted from parameter validity. -/
theorem Valid.κ_le_one {params : LiquidationParams} (h : params.Valid) : params.κ ≤ 1 :=
  h.2.2.2.2

/-- Concrete valid Aave-style liquidation parameters (`ℓ = 5%`, `CF = 80%`, `κ = 50%`). -/
example : LiquidationParams.Valid ⟨5 / 100, 80 / 100, 50 / 100⟩ := by
  rw [valid_iff]
  norm_num

end LiquidationParams

/-- Health Factor evaluated at an explicit collateral price `p`: `θ * p * c / b`. -/
@[expose] noncomputable def healthFactorAtPrice (pos : LendingPosition) (p : ℝ) : ℝ :=
  pos.θ * p * pos.c / pos.b

/-- Unfolding lemma for `healthFactorAtPrice`. -/
theorem healthFactorAtPrice_def (pos : LendingPosition) (p : ℝ) :
    healthFactorAtPrice pos p = pos.θ * p * pos.c / pos.b :=
  rfl

/-- Health Factor using the instantaneous CPMM spot price `B / A`: `θ * B * c / (A * b)`. -/
@[expose] noncomputable def healthFactor (pos : LendingPosition) (pool : CpmmPool) : ℝ :=
  pos.θ * pool.B * pos.c / (pool.A * pos.b)

/-- Unfolding lemma for `healthFactor`. -/
theorem healthFactor_def (pos : LendingPosition) (pool : CpmmPool) :
    healthFactor pos pool = pos.θ * pool.B * pos.c / (pool.A * pos.b) :=
  rfl

/-- `healthFactor` equals `healthFactorAtPrice` evaluated at `pool.spotPrice`. -/
theorem healthFactor_eq_at_spotPrice (pos : LendingPosition) (pool : CpmmPool) :
    healthFactor pos pool = healthFactorAtPrice pos pool.spotPrice := by
  rw [healthFactor_def, healthFactorAtPrice_def, CpmmPool.spotPrice_def]
  ring

/-- Health Factor is non-negative for valid positions and valid CPMM pools. -/
theorem healthFactor_nonneg {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) :
    0 ≤ healthFactor pos pool := by
  rw [healthFactor_def]
  have hθ : 0 < pos.θ := hpos.θ_pos
  have hc : 0 ≤ pos.c := hpos.c_nonneg
  have hb : 0 < pos.b := hpos.b_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  positivity

/-- Collateral seized by the liquidator in a step of base size `x`: `x * (1 + ℓ)`. -/
@[expose] def discreteStepCollateral (params : LiquidationParams) (x : ℝ) : ℝ :=
  x * (1 + params.ℓ)

/-- Unfolding lemma for `discreteStepCollateral`. -/
theorem discreteStepCollateral_def (params : LiquidationParams) (x : ℝ) :
    discreteStepCollateral params x = x * (1 + params.ℓ) :=
  rfl

/-- Debt repaid to the lending protocol in a discrete step of size `x` at spot price `B / A`:
`β(x) = B * x / A`. -/
@[expose] noncomputable def discreteStepDebt (pool : CpmmPool) (x : ℝ) : ℝ :=
  pool.B * x / pool.A

/-- Unfolding lemma for `discreteStepDebt`. -/
theorem discreteStepDebt_def (pool : CpmmPool) (x : ℝ) :
    discreteStepDebt pool x = pool.B * x / pool.A :=
  rfl

/-- Updated borrower lending position after a discrete liquidation step of size `x`. -/
@[expose] noncomputable def discretePostPosition (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) : LendingPosition where
  c := pos.c - discreteStepCollateral params x
  b := pos.b - discreteStepDebt pool x
  θ := pos.θ

/-- Unfolding lemma for `discretePostPosition`. -/
theorem discretePostPosition_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) :
    discretePostPosition pos pool params x =
      ⟨pos.c - discreteStepCollateral params x, pos.b - discreteStepDebt pool x, pos.θ⟩ :=
  rfl

/-- Updated CPMM pool after selling seized collateral `x * (1 + ℓ)` into the DEX. -/
@[expose] noncomputable def discretePostPool (pool : CpmmPool) (params : LiquidationParams)
    (x : ℝ) : CpmmPool :=
  pool.swapA (discreteStepCollateral params x)

/-- Unfolding lemma for `discretePostPool`. -/
theorem discretePostPool_def (pool : CpmmPool) (params : LiquidationParams) (x : ℝ) :
    discretePostPool pool params x = pool.swapA (discreteStepCollateral params x) :=
  rfl

/-- Schematic Health Factor formula after a discrete liquidation step (Eq. (1), `arxiv.tex:161`):
`HF = θ * (c - x * (1 + ℓ)) * p₁ / (b - β(x))`. -/
theorem healthFactor_discretePost_eq (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) :
    healthFactor (discretePostPosition pos pool params x) (discretePostPool pool params x) =
      pos.θ * (pos.c - x * (1 + params.ℓ)) * (discretePostPool pool params x).spotPrice /
        (pos.b - discreteStepDebt pool x) := by
  rw [healthFactor_eq_at_spotPrice, healthFactorAtPrice_def]
  simp only [discretePostPosition, discreteStepCollateral]
  ring

/-- Expanded post-liquidation Health Factor after a discrete step:
`θ * (c - x*(1+ℓ)) * B * A / ((b - B*x/A) * (A + x*(1-γ)*(1+ℓ))²)`. -/
theorem healthFactor_discretePost_expanded (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) :
    healthFactor (discretePostPosition pos pool params x) (discretePostPool pool params x) =
      pos.θ * (pos.c - x * (1 + params.ℓ)) * pool.B * pool.A /
        ((pos.b - pool.B * x / pool.A) *
          (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2) := by
  rw [healthFactor_eq_at_spotPrice, healthFactorAtPrice_def]
  simp only [discretePostPosition, discreteStepCollateral, discreteStepDebt, discretePostPool,
    CpmmPool.swapA_spotPrice]
  have heq : pool.A + x * (1 + params.ℓ) * (1 - pool.γ) =
      pool.A + x * (1 - pool.γ) * (1 + params.ℓ) := by ring
  rw [heq, mul_comm pos.θ, mul_assoc, div_mul_eq_mul_div, div_div]
  ring

/-- Literal Remark 1 Health Factor expression (Remark 1 Eq. (4), `arxiv.tex:289-294`) containing
the extraneous `κ` factor multiplying `b` in the denominator. -/
@[expose] noncomputable def remark1LiteralHF (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) : ℝ :=
  pos.θ * (pos.c - x * (1 + params.ℓ)) * pool.B * pool.A /
    (params.κ * pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2 -
      pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)))

/-- Unfolding lemma for `remark1LiteralHF`. -/
theorem remark1LiteralHF_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) :
    remark1LiteralHF pos pool params x =
      pos.θ * (pos.c - x * (1 + params.ℓ)) * pool.B * pool.A /
        (params.κ * pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2 -
          pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ))) :=
  rfl

/-- Post-liquidation CPMM pool after continuous infinitesimal liquidation of cumulative base size
`x`: collateral `x * (1 + ℓ)` has been sold into the pool. -/
@[expose] noncomputable def contPostPool (pool : CpmmPool) (ℓ x : ℝ) : CpmmPool :=
  pool.swapA (x * (1 + ℓ))

/-- Unfolding lemma for `contPostPool`. -/
theorem contPostPool_def (pool : CpmmPool) (ℓ x : ℝ) :
    contPostPool pool ℓ x = pool.swapA (x * (1 + ℓ)) :=
  rfl

/-- Cumulative debt repaid during continuous infinitesimal liquidation up to size `x`:
`∫₀ˣ p(t) dt = B * x / (A + x * (1 - γ) * (1 + ℓ))`. -/
@[expose] noncomputable def contDebtRepaid (pool : CpmmPool) (ℓ x : ℝ) : ℝ :=
  pool.B * x / (pool.A + x * (1 - pool.γ) * (1 + ℓ))

/-- Unfolding lemma for `contDebtRepaid`. -/
theorem contDebtRepaid_def (pool : CpmmPool) (ℓ x : ℝ) :
    contDebtRepaid pool ℓ x = pool.B * x / (pool.A + x * (1 - pool.γ) * (1 + ℓ)) :=
  rfl

/-- Derivative of `contDebtRepaid pool ℓ` at `t` equals the instantaneous spot price
`(contPostPool pool ℓ t).spotPrice`. -/
theorem hasDerivAt_contDebtRepaid (pool : CpmmPool) (ℓ t : ℝ)
    (hden : pool.A + t * (1 - pool.γ) * (1 + ℓ) ≠ 0) :
    HasDerivAt (contDebtRepaid pool ℓ) (contPostPool pool ℓ t).spotPrice t := by
  have h1 : HasDerivAt (fun s : ℝ => pool.B * s) pool.B t := by
    simpa using (hasDerivAt_id t).const_mul pool.B
  have h2 : HasDerivAt (fun s : ℝ => pool.A + s * (1 - pool.γ) * (1 + ℓ))
      ((1 - pool.γ) * (1 + ℓ)) t := by
    have hid : HasDerivAt (fun s : ℝ => s * ((1 - pool.γ) * (1 + ℓ)))
        ((1 - pool.γ) * (1 + ℓ)) t := by
      simpa using (hasDerivAt_id t).mul_const ((1 - pool.γ) * (1 + ℓ))
    simpa [mul_assoc] using hid.const_add pool.A
  have hdiv := h1.div h2 hden
  refine hdiv.congr_deriv ?_
  rw [contPostPool_def, CpmmPool.swapA_spotPrice]
  have hden' : pool.A + t * (1 + ℓ) * (1 - pool.γ) ≠ 0 := by
    convert hden using 1
    ring
  field_simp [hden, hden']
  ring

/-- Fundamental Theorem of Calculus representation of cumulative continuous debt repayment:
`∫ t in 0..x, (contPostPool pool ℓ t).spotPrice = contDebtRepaid pool ℓ x`. -/
theorem contDebtRepaid_eq_integral {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, (contPostPool pool ℓ t).spotPrice) = contDebtRepaid pool ℓ x := by
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (contDebtRepaid pool ℓ) (contPostPool pool ℓ t).spotPrice t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 ≤ t := ht.1
    have hden : 0 < pool.A + t * (1 - pool.γ) * (1 + ℓ) := by positivity
    exact hasDerivAt_contDebtRepaid pool ℓ t hden.ne'
  have hint : IntervalIntegrable (fun t => (contPostPool pool ℓ t).spotPrice)
      MeasureTheory.volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hden : 0 < pool.A + t * (1 + ℓ) * (1 - pool.γ) := by positivity
    have hcont : ContinuousAt (fun s => pool.A * pool.B /
        (pool.A + s * (1 + ℓ) * (1 - pool.γ)) ^ 2) t := by
      fun_prop (disch := positivity)
    refine hcont.continuousWithinAt.congr ?_ ?_
    · intro s _
      exact CpmmPool.swapA_spotPrice pool (s * (1 + ℓ))
    · exact CpmmPool.swapA_spotPrice pool (t * (1 + ℓ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [contDebtRepaid_def]

/-- Borrower lending position after continuous infinitesimal liquidation of cumulative size `x`. -/
@[expose] noncomputable def contPostPosition (pos : LendingPosition) (pool : CpmmPool)
    (ℓ x : ℝ) : LendingPosition where
  c := pos.c - x * (1 + ℓ)
  b := pos.b - contDebtRepaid pool ℓ x
  θ := pos.θ

/-- Unfolding lemma for `contPostPosition`. -/
theorem contPostPosition_def (pos : LendingPosition) (pool : CpmmPool) (ℓ x : ℝ) :
    contPostPosition pos pool ℓ x =
      ⟨pos.c - x * (1 + ℓ), pos.b - contDebtRepaid pool ℓ x, pos.θ⟩ :=
  rfl

/-- Borrower Health Factor after continuous infinitesimal liquidation of cumulative size `x`. -/
@[expose] noncomputable def contPostHealthFactor (pos : LendingPosition) (pool : CpmmPool)
    (ℓ x : ℝ) : ℝ :=
  healthFactor (contPostPosition pos pool ℓ x) (contPostPool pool ℓ x)

/-- Unfolding lemma for `contPostHealthFactor`. -/
theorem contPostHealthFactor_def (pos : LendingPosition) (pool : CpmmPool) (ℓ x : ℝ) :
    contPostHealthFactor pos pool ℓ x =
      healthFactor (contPostPosition pos pool ℓ x) (contPostPool pool ℓ x) :=
  rfl

/-- Expanded continuous post-liquidation Health Factor matching the denominator of Remark 1
(`arxiv.tex:312`):
`θ * (c - x*(1+ℓ)) * B * A / (b * (A + x*(1-γ)*(1+ℓ))² - B * x * (A + x*(1-γ)*(1+ℓ)))`. -/
theorem contPostHealthFactor_expanded (pos : LendingPosition) (pool : CpmmPool)
    (ℓ x : ℝ) (hden : pool.A + x * (1 - pool.γ) * (1 + ℓ) ≠ 0) :
    contPostHealthFactor pos pool ℓ x =
      pos.θ * (pos.c - x * (1 + ℓ)) * pool.B * pool.A /
        (pos.b * (pool.A + x * (1 - pool.γ) * (1 + ℓ)) ^ 2 -
          pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + ℓ))) := by
  rw [contPostHealthFactor, healthFactor_def, contPostPosition, contPostPool, contDebtRepaid_def,
    CpmmPool.swapA_A, CpmmPool.swapA_B]
  have heq : pool.A + x * (1 + ℓ) * (1 - pool.γ) =
      pool.A + x * (1 - pool.γ) * (1 + ℓ) := by ring
  rw [heq]
  have hfac : pos.b * (pool.A + x * (1 - pool.γ) * (1 + ℓ)) ^ 2 -
      pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + ℓ)) =
      (pos.b * (pool.A + x * (1 - pool.γ) * (1 + ℓ)) - pool.B * x) *
        (pool.A + x * (1 - pool.γ) * (1 + ℓ)) := by ring
  rw [hfac]
  field_simp [hden]

/-- Collateral liquidation cap `x_c = c / (1 + ℓ)` (Remark 1 Eq. (5), `arxiv.tex:300`). -/
@[expose] noncomputable def collateralCap (pos : LendingPosition)
    (params : LiquidationParams) : ℝ :=
  pos.c / (1 + params.ℓ)

/-- Unfolding lemma for `collateralCap`. -/
theorem collateralCap_def (pos : LendingPosition) (params : LiquidationParams) :
    collateralCap pos params = pos.c / (1 + params.ℓ) :=
  rfl

/-- Remaining collateral is non-negative iff `x ≤ collateralCap pos params`. -/
theorem sub_collateral_nonneg_iff {params : LiquidationParams} (h : params.Valid)
    (pos : LendingPosition) (x : ℝ) :
    0 ≤ pos.c - x * (1 + params.ℓ) ↔ x ≤ collateralCap pos params := by
  rw [collateralCap_def, sub_nonneg, le_div_iff₀ h.one_add_ℓ_pos]

/-- Literal Remark 1 debt cap `x_{κb}` in `WithTop ℝ` (Remark 1 Eq. (6), `arxiv.tex:304`),
returning `⊤` when `B ≤ κ * b * (1 - γ) * (1 + ℓ)`. -/
@[expose] noncomputable def debtCapLiteral (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : WithTop ℝ :=
  let denom := pool.B - params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ)
  if denom ≤ 0 then ⊤ else ↑(params.κ * pos.b * pool.A / denom)

/-- Unfolding lemma for `debtCapLiteral`. -/
theorem debtCapLiteral_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    debtCapLiteral pos pool params =
      let denom := pool.B - params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ)
      if denom ≤ 0 then ⊤ else ↑(params.κ * pos.b * pool.A / denom) :=
  rfl

/-- Full-debt literal cap `x_b` obtained by setting `κ = 1` in `debtCapLiteral`. -/
@[expose] noncomputable def fullDebtCapLiteral (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : WithTop ℝ :=
  debtCapLiteral pos pool { params with κ := 1 }

/-- Unfolding lemma for `fullDebtCapLiteral`. -/
theorem fullDebtCapLiteral_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    fullDebtCapLiteral pos pool params = debtCapLiteral pos pool { params with κ := 1 } := by
  show fullDebtCapLiteral pos pool params = debtCapLiteral pos pool { params with κ := 1 }
  rfl

/-- Characterization of the literal Remark 1 debt inequality (Eq. (6), `arxiv.tex:302-304`)
via `debtCapLiteral`. -/
theorem debtCapLiteral_iff {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ params.κ * pos.b - pool.B * x / (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ↔
      (x : WithTop ℝ) ≤ debtCapLiteral pos pool params := by
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + params.ℓ) := by positivity
  rw [sub_nonneg, div_le_iff₀ hden]
  have hlin : pool.B * x ≤ params.κ * pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ↔
      (pool.B - params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ)) * x ≤
        params.κ * pos.b * pool.A := by
    constructor <;> intro h <;> linarith
  rw [hlin]
  dsimp only [debtCapLiteral]
  split_ifs with hd
  · simp only [le_top, iff_true]
    have hκ : 0 < params.κ := hparams.κ_pos
    have hb : 0 < pos.b := hpos.b_pos
    have hlhs : (pool.B - params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ)) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hd hx
    have hrhs : 0 ≤ params.κ * pos.b * pool.A := by positivity
    linarith
  · push Not at hd
    rw [WithTop.coe_le_coe, le_div_iff₀ hd, mul_comm]

/-- Continuous infinitesimal debt repayment is bounded by `b` iff `x ≤ fullDebtCapLiteral`
(Remark 1 Eq. (6) at `κ = 1`, `arxiv.tex:304-307`). -/
theorem contDebtRepaid_le_iff {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {x : ℝ} (hx : 0 ≤ x) :
    contDebtRepaid pool params.ℓ x ≤ pos.b ↔
      (x : WithTop ℝ) ≤ fullDebtCapLiteral pos pool params := by
  have hparams1 : ({ params with κ := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff] at hparams ⊢
    exact ⟨hparams.1, hparams.2.1, hparams.2.2.1, zero_lt_one, le_refl 1⟩
  have hiff := debtCapLiteral_iff hpos hpool hparams1 hx
  dsimp only at hiff
  rw [one_mul, sub_nonneg, ← contDebtRepaid_def] at hiff
  exact hiff

/-- Actual protocol debt cap `x ≤ κ * b * A / B` for discrete repayment `B * x / A ≤ κ * b`. -/
@[expose] noncomputable def debtCapActual (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  params.κ * pos.b * pool.A / pool.B

/-- Unfolding lemma for `debtCapActual`. -/
theorem debtCapActual_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    debtCapActual pos pool params = params.κ * pos.b * pool.A / pool.B :=
  rfl

/-- Under sufficient pool debt liquidity `κ * b * (1 - γ) * (1 + ℓ) < B`, the discrete protocol
debt cap is bounded above by the continuous Remark 1 debt cap `x_{κb}`. -/
theorem debtCapActual_le_debtCapLiteral {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ) < pool.B) :
    (debtCapActual pos pool params : WithTop ℝ) ≤ debtCapLiteral pos pool params := by
  have hκ : 0 < params.κ := hparams.κ_pos
  have hb : 0 < pos.b := hpos.b_pos
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hdenom : 0 < pool.B - params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ) := by linarith
  have hsub : pool.B - params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ) ≤ pool.B := by
    nlinarith [show 0 < params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ) by positivity]
  rw [debtCapActual_def, debtCapLiteral_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hdenom)), WithTop.coe_le_coe]
  exact div_le_div_of_nonneg_left (by positivity) hdenom hsub

/-- Discrete debt repayment `B * x / A` is bounded by `κ * b` iff `x ≤ debtCapActual`. -/
theorem discreteStepDebt_le_iff {pool : CpmmPool} (hpool : pool.Valid)
    (pos : LendingPosition) (params : LiquidationParams) (x : ℝ) :
    discreteStepDebt pool x ≤ params.κ * pos.b ↔ x ≤ debtCapActual pos pool params := by
  rw [discreteStepDebt, debtCapActual, div_le_iff₀ hpool.A_pos, le_div_iff₀ hpool.B_pos, mul_comm]

/-- Quadratic coefficient `Λ` in the closing-factor threshold equation (Remark 1 Eq. (7),
`arxiv.tex:315-318`). -/
@[expose] noncomputable def cfLambda (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  params.CF * (2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) - pool.B * pool.A) +
    pos.θ * pool.B * pool.A * (1 + params.ℓ)

/-- Unfolding lemma for `cfLambda`. -/
theorem cfLambda_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    cfLambda pos pool params =
      params.CF * (2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) - pool.B * pool.A) +
        pos.θ * pool.B * pool.A * (1 + params.ℓ) :=
  rfl

/-- Quadratic coefficient `Γ` in the closing-factor threshold equation (Remark 1 Eq. (7),
`arxiv.tex:315-318`). -/
@[expose] noncomputable def cfGamma (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  pool.B * (1 - pool.γ) * (1 + params.ℓ) - pos.b * (1 - pool.γ) ^ 2 * (1 + params.ℓ) ^ 2

/-- Unfolding lemma for `cfGamma`. -/
theorem cfGamma_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    cfGamma pos pool params =
      pool.B * (1 - pool.γ) * (1 + params.ℓ) - pos.b * (1 - pool.γ) ^ 2 * (1 + params.ℓ) ^ 2 :=
  rfl

/-- Remark 1 liquidity condition (`arxiv.tex:309`): `0 ≤ cfGamma pos pool params` is equivalent to
`pos.b ≤ pool.B / ((1 - pool.γ) * (1 + params.ℓ))`. -/
theorem cfGamma_nonneg_iff (pos : LendingPosition) {pool : CpmmPool} (hpool : pool.Valid)
    {params : LiquidationParams} (hparams : params.Valid) :
    0 ≤ cfGamma pos pool params ↔ pos.b ≤ pool.B / ((1 - pool.γ) * (1 + params.ℓ)) := by
  have hu : 0 < (1 - pool.γ) * (1 + params.ℓ) :=
    mul_pos hpool.one_sub_γ_pos hparams.one_add_ℓ_pos
  rw [cfGamma_def, sub_nonneg, le_div_iff₀ hu]
  have hfac : pos.b * (1 - pool.γ) ^ 2 * (1 + params.ℓ) ^ 2 =
      pos.b * ((1 - pool.γ) * (1 + params.ℓ)) * ((1 - pool.γ) * (1 + params.ℓ)) := by ring
  have hfac2 : pool.B * (1 - pool.γ) * (1 + params.ℓ) =
      pool.B * ((1 - pool.γ) * (1 + params.ℓ)) := by ring
  rw [hfac, hfac2]
  exact mul_le_mul_iff_left₀ hu

/-- Quadratic discriminant `D` in the closing-factor threshold equation (Remark 1 Eq. (7),
`arxiv.tex:315-319`). -/
@[expose] noncomputable def cfDiscriminant (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  cfLambda pos pool params ^ 2 +
    4 * params.CF * cfGamma pos pool params *
      (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)

/-- Unfolding lemma for `cfDiscriminant`. -/
theorem cfDiscriminant_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    cfDiscriminant pos pool params =
      cfLambda pos pool params ^ 2 +
        4 * params.CF * cfGamma pos pool params *
          (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) :=
  rfl

/-- Closing-factor liquidation cap `x_{cf}` in `WithTop ℝ` (Remark 1 Eq. (7),
`arxiv.tex:315`), returning `⊤` when the quadratic denominator `2 * CF * Γ` vanishes or the
discriminant `D < 0`. -/
@[expose] noncomputable def closingFactorCap (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : WithTop ℝ :=
  let Γ := cfGamma pos pool params
  let D := cfDiscriminant pos pool params
  if Γ = 0 ∨ D < 0 then ⊤
  else ↑((cfLambda pos pool params + Real.sqrt D) / (2 * params.CF * Γ))

/-- Unfolding lemma for `closingFactorCap`. -/
theorem closingFactorCap_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    closingFactorCap pos pool params =
      let Γ := cfGamma pos pool params
      let D := cfDiscriminant pos pool params
      if Γ = 0 ∨ D < 0 then ⊤
      else ↑((cfLambda pos pool params + Real.sqrt D) / (2 * params.CF * Γ)) :=
  rfl

/-- The quadratic polynomial `(CF * Γ) * x² - Λ * x - (CF * b * A² - θ * B * A * c)` is
algebraically identical to `θ * (c - x*(1+ℓ)) * B * A - CF * (b * (A + u*x)² - B * x * (A + u*x))`
where `u = (1 - γ) * (1 + ℓ)`. -/
theorem cfQuadratic_identity (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (x : ℝ) :
    params.CF * cfGamma pos pool params * x ^ 2 - cfLambda pos pool params * x -
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) =
      pos.θ * (pos.c - x * (1 + params.ℓ)) * pool.B * pool.A -
        params.CF * (pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2 -
          pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ))) := by
  rw [cfGamma_def pos pool params, cfLambda_def pos pool params]
  ring

/-- When `Γ ≠ 0`, `D ≥ 0`, and `CF > 0`, the root `x_{cf} = (Λ + √D) / (2 * CF * Γ)` satisfies
the exact closing-factor quadratic equation (Remark 1 Eq. (7), `arxiv.tex:312-315`). -/
theorem closingFactorCap_root_eq (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (hCF : params.CF ≠ 0) (hΓ : cfGamma pos pool params ≠ 0)
    (hD : 0 ≤ cfDiscriminant pos pool params) :
    let x := (cfLambda pos pool params + Real.sqrt (cfDiscriminant pos pool params)) /
      (2 * params.CF * cfGamma pos pool params)
    params.CF * cfGamma pos pool params * x ^ 2 - cfLambda pos pool params * x -
      (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) = 0 := by
  dsimp only
  set Λ := cfLambda pos pool params
  set Γ := cfGamma pos pool params
  set D := cfDiscriminant pos pool params
  have hden : 2 * params.CF * Γ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hCF) hΓ
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  have hDdef : D = Λ ^ 2 + 4 * params.CF * Γ *
      (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) := rfl
  field_simp [hden]
  ring_nf
  rw [hsq, hDdef]
  ring

/-- Under Remark 1's liquidity condition `0 ≤ Γ` (`b ≤ B / ((1 - γ)*(1 + ℓ))`), whenever
`HF ≤ CF`, the closing-factor threshold cap satisfies `0 ≤ x_{cf}` in `WithTop ℝ`. -/
theorem closingFactorCap_nonneg_of_sufficient_liquidity {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) (hhf : healthFactor pos pool ≤ params.CF) :
    (0 : WithTop ℝ) ≤ closingFactorCap pos pool params := by
  have hA : 0 < pool.A := hpool.A_pos
  have hb : 0 < pos.b := hpos.b_pos
  have hCF : 0 < params.CF := hparams.CF_pos
  have hc0 : 0 ≤ params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c := by
    rw [healthFactor_def, div_le_iff₀ (by positivity)] at hhf
    have hmul : pos.θ * pool.B * pos.c * pool.A ≤ params.CF * (pool.A * pos.b) * pool.A :=
      mul_le_mul_of_nonneg_right hhf hA.le
    linarith [show pos.θ * pool.B * pool.A * pos.c = pos.θ * pool.B * pos.c * pool.A by ring,
      show params.CF * pos.b * pool.A ^ 2 = params.CF * (pool.A * pos.b) * pool.A by ring]
  rw [closingFactorCap_def]
  dsimp only
  split_ifs with hcond
  · exact le_top
  · push Not at hcond
    obtain ⟨hΓne, hD⟩ := hcond
    have hΓpos : 0 < cfGamma pos pool params := lt_of_le_of_ne hliq (Ne.symm hΓne)
    change ((0 : ℝ) : WithTop ℝ) ≤ _
    rw [WithTop.coe_le_coe]
    have hD_ge : cfLambda pos pool params ^ 2 ≤ cfDiscriminant pos pool params := by
      rw [cfDiscriminant_def]
      nlinarith [show 0 ≤ 4 * params.CF * cfGamma pos pool params *
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) by positivity]
    have habs : |cfLambda pos pool params| ≤ Real.sqrt (cfDiscriminant pos pool params) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hD_ge
    have hnum : 0 ≤ cfLambda pos pool params + Real.sqrt (cfDiscriminant pos pool params) := by
      linarith [neg_le_abs (cfLambda pos pool params)]
    exact div_nonneg hnum (by positivity)

/-- Along the continuous liquidation path `0 ≤ x ≤ x_{cf}` with remaining debt
(`contDebtRepaid < b`) and sufficient liquidity `0 ≤ Γ`, the post-liquidation Health Factor stays at
or below `CF`. -/
theorem contPostHealthFactor_le_CF_of_le_closingFactorCap {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hliq : 0 ≤ cfGamma pos pool params) (hhf : healthFactor pos pool ≤ params.CF)
    {x : ℝ} (hx0 : 0 ≤ x) (hxcf : (x : WithTop ℝ) ≤ closingFactorCap pos pool params)
    (hxb : contDebtRepaid pool params.ℓ x < pos.b) :
    contPostHealthFactor pos pool params.ℓ x ≤ params.CF := by
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hb : 0 < pos.b := hpos.b_pos
  have hθ : 0 < pos.θ := hpos.θ_pos
  have hCF : 0 < params.CF := hparams.CF_pos
  set den := pool.A + x * (1 - pool.γ) * (1 + params.ℓ)
  have hden : 0 < den := by positivity
  rw [contDebtRepaid_def, div_lt_iff₀ hden] at hxb
  have hqden : 0 < pos.b * den ^ 2 - pool.B * x * den := by
    have hfac : pos.b * den ^ 2 - pool.B * x * den = (pos.b * den - pool.B * x) * den := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hxb) hden
  rw [contPostHealthFactor_expanded pos pool params.ℓ x hden.ne', div_le_iff₀ hqden, ← sub_nonpos,
    ← cfQuadratic_identity]
  have hc0 : 0 ≤ params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c := by
    rw [healthFactor_def, div_le_iff₀ (by positivity)] at hhf
    have hmul : pos.θ * pool.B * pos.c * pool.A ≤ params.CF * (pool.A * pos.b) * pool.A :=
      mul_le_mul_of_nonneg_right hhf hA.le
    linarith [show pos.θ * pool.B * pool.A * pos.c = pos.θ * pool.B * pos.c * pool.A by ring,
      show params.CF * pos.b * pool.A ^ 2 = params.CF * (pool.A * pos.b) * pool.A by ring]
  by_cases hΓ0 : cfGamma pos pool params = 0
  · have hbu : pos.b * (1 - pool.γ) * (1 + params.ℓ) = pool.B := by
      have hfac : cfGamma pos pool params =
          (1 - pool.γ) * (1 + params.ℓ) * (pool.B - pos.b * (1 - pool.γ) * (1 + params.ℓ)) := by
        rw [cfGamma_def]
        ring
      rw [hΓ0] at hfac
      rcases mul_eq_zero.mp hfac.symm with hu0 | hsub0
      · exfalso
        have : 0 < (1 - pool.γ) * (1 + params.ℓ) := by positivity
        linarith
      · linarith
    have hΛ_nonneg : 0 ≤ cfLambda pos pool params := by
      rw [cfLambda_def]
      have hlin : 2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) - pool.B * pool.A =
          pool.A * pool.B := by
        calc
          2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) - pool.B * pool.A
              = 2 * pool.A * (pos.b * (1 - pool.γ) * (1 + params.ℓ)) - pool.B * pool.A := by ring
          _ = 2 * pool.A * pool.B - pool.B * pool.A := by rw [hbu]
          _ = pool.A * pool.B := by ring
      rw [hlin]
      positivity
    rw [hΓ0]
    nlinarith
  · have hΓpos : 0 < cfGamma pos pool params := lt_of_le_of_ne hliq (Ne.symm hΓ0)
    have hD_ge : cfLambda pos pool params ^ 2 ≤ cfDiscriminant pos pool params := by
      rw [cfDiscriminant_def]
      nlinarith [show 0 ≤ 4 * params.CF * cfGamma pos pool params *
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) by positivity]
    have hD : 0 ≤ cfDiscriminant pos pool params := (sq_nonneg _).trans hD_ge
    rw [closingFactorCap_def] at hxcf
    dsimp only at hxcf
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_or.mpr ⟨hΓ0, not_lt.mpr hD⟩)),
      WithTop.coe_le_coe] at hxcf
    set r := (cfLambda pos pool params + Real.sqrt (cfDiscriminant pos pool params)) /
      (2 * params.CF * cfGamma pos pool params)
    have hroot : params.CF * cfGamma pos pool params * r ^ 2 - cfLambda pos pool params * r -
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) = 0 :=
      closingFactorCap_root_eq pos pool params hCF.ne' hΓ0 hD
    have hfac : params.CF * cfGamma pos pool params * x ^ 2 - cfLambda pos pool params * x -
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) =
        (x - r) * (params.CF * cfGamma pos pool params * (x + r) - cfLambda pos pool params) := by
      calc
        params.CF * cfGamma pos pool params * x ^ 2 - cfLambda pos pool params * x -
            (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)
            = (x - r) *
                (params.CF * cfGamma pos pool params * (x + r) - cfLambda pos pool params) +
              (params.CF * cfGamma pos pool params * r ^ 2 - cfLambda pos pool params * r -
                (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)) := by ring
        _ = (x - r) *
              (params.CF * cfGamma pos pool params * (x + r) - cfLambda pos pool params) := by
          rw [hroot, add_zero]
    rw [hfac]
    have hΛ_le : cfLambda pos pool params ≤ Real.sqrt (cfDiscriminant pos pool params) := by
      calc
        cfLambda pos pool params ≤ |cfLambda pos pool params| := le_abs_self _
        _ = Real.sqrt (cfLambda pos pool params ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (cfDiscriminant pos pool params) := Real.sqrt_le_sqrt hD_ge
    have hr_lin : params.CF * cfGamma pos pool params * r - cfLambda pos pool params =
        (Real.sqrt (cfDiscriminant pos pool params) - cfLambda pos pool params) / 2 := by
      dsimp only [r]
      have hden2 : 2 * params.CF * cfGamma pos pool params ≠ 0 := by positivity
      field_simp [hden2]
      ring
    have hpos_fac :
        0 ≤ params.CF * cfGamma pos pool params * (x + r) - cfLambda pos pool params := by
      have hsplit : params.CF * cfGamma pos pool params * (x + r) - cfLambda pos pool params =
          params.CF * cfGamma pos pool params * x +
            (params.CF * cfGamma pos pool params * r - cfLambda pos pool params) := by ring
      rw [hsplit, hr_lin]
      nlinarith [show 0 ≤ params.CF * cfGamma pos pool params * x by positivity]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxcf) hpos_fac

/-- When `closingFactorCap pos pool params = ↑r` with `r ≥ 0` and `contDebtRepaid < b`, continuous
liquidation up to `r` brings the borrower's Health Factor to exact equality `HF = CF`. -/
theorem contPostHealthFactor_eq_CF_at_closingFactorCap {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {r : ℝ} (hcf : closingFactorCap pos pool params = ↑r) (hr0 : 0 ≤ r)
    (hxb : contDebtRepaid pool params.ℓ r < pos.b) :
    contPostHealthFactor pos pool params.ℓ r = params.CF := by
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hCF : 0 < params.CF := hparams.CF_pos
  rw [closingFactorCap_def] at hcf
  dsimp only at hcf
  split_ifs at hcf with hcond
  · exact absurd hcf WithTop.top_ne_coe
  · push Not at hcond
    obtain ⟨hΓ0, hD⟩ := hcond
    have hr_eq : (cfLambda pos pool params + Real.sqrt (cfDiscriminant pos pool params)) /
        (2 * params.CF * cfGamma pos pool params) = r :=
      WithTop.coe_inj.mp hcf
    have hroot := closingFactorCap_root_eq pos pool params hCF.ne' hΓ0 hD
    dsimp only at hroot
    rw [hr_eq, cfQuadratic_identity] at hroot
    set den := pool.A + r * (1 - pool.γ) * (1 + params.ℓ)
    have hden : 0 < den := by positivity
    rw [contDebtRepaid_def, div_lt_iff₀ hden] at hxb
    have hqden : 0 < pos.b * den ^ 2 - pool.B * r * den := by
      have hpos_den : 0 < pos.b * den := mul_pos hpos.b_pos hden
      have hfac : pos.b * den ^ 2 - pool.B * r * den = (pos.b * den - pool.B * r) * den := by ring
      rw [hfac]
      nlinarith [mul_pos hpos_den hden]
    rw [contPostHealthFactor_expanded pos pool params.ℓ r hden.ne', div_eq_iff hqden.ne']
    linarith

/-- Remark 4 lower bound on frontrunning size `Δ` needed to depress the CPMM spot price enough
to lower the borrower's Health Factor to `≤ 1` (Remark 4, `arxiv.tex:499-506`). -/
@[expose] noncomputable def sandwichTriggerLowerBound (pos : LendingPosition)
    (pool : CpmmPool) : ℝ :=
  max 0 ((Real.sqrt (pos.θ * pos.c * pool.A * pool.B / pos.b) - pool.A) / (1 - pool.γ))

/-- Unfolding lemma for `sandwichTriggerLowerBound`. -/
theorem sandwichTriggerLowerBound_def (pos : LendingPosition) (pool : CpmmPool) :
    sandwichTriggerLowerBound pos pool =
      max 0 ((Real.sqrt (pos.θ * pos.c * pool.A * pool.B / pos.b) - pool.A) / (1 - pool.γ)) :=
  rfl

private lemma healthFactor_sandwichMid_le_threshold_iff {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {t Δ : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ) :
    healthFactor pos (pool.sandwichMid Δ) ≤ t ↔
      max 0 ((Real.sqrt (pos.θ * pos.c * pool.A * pool.B / (t * pos.b)) - pool.A) /
        (1 - pool.γ)) ≤ Δ := by
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have hb : 0 < pos.b := hpos.b_pos
  have hθ : 0 < pos.θ := hpos.θ_pos
  have hc : 0 ≤ pos.c := hpos.c_nonneg
  have hden1 : 0 < pool.A + Δ * (1 - pool.γ) := hpool.add_mul_one_sub_γ_pos hΔ
  rw [healthFactor_def, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, max_le_iff]
  have hhf : pos.θ * (pool.A * pool.B / (pool.A + Δ * (1 - pool.γ))) * pos.c /
      ((pool.A + Δ * (1 - pool.γ)) * pos.b) ≤ t ↔
      pos.θ * pos.c * pool.A * pool.B / (t * pos.b) ≤ (pool.A + Δ * (1 - pool.γ)) ^ 2 := by
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have hmul : pos.θ * (pool.A * pool.B / (pool.A + Δ * (1 - pool.γ))) * pos.c =
        (pos.θ * pos.c * pool.A * pool.B) / (pool.A + Δ * (1 - pool.γ)) := by ring
    rw [hmul, div_le_iff₀ hden1]
    constructor <;> intro h <;> nlinarith
  rw [hhf, and_iff_right hΔ, div_le_iff₀ hret, sub_le_iff_le_add',
    ← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq hden1.le]

/-- For `Δ ≥ 0` on a valid pool and valid position, frontrunning `Δ` drives the Health Factor to
`≤ 1` if and only if `Δ ≥ sandwichTriggerLowerBound pos pool`. -/
theorem healthFactor_sandwichMid_le_one_iff {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    healthFactor pos (pool.sandwichMid Δ) ≤ 1 ↔ sandwichTriggerLowerBound pos pool ≤ Δ := by
  simpa [sandwichTriggerLowerBound_def, one_mul] using
    healthFactor_sandwichMid_le_threshold_iff hpos hpool zero_lt_one hΔ

/-- Lower bound on frontrunning size `Δ` needed to depress the CPMM spot price enough to lower
the borrower's Health Factor to `≤ CF`. -/
@[expose] noncomputable def sandwichCFTriggerLowerBound (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  max 0 ((Real.sqrt (pos.θ * pos.c * pool.A * pool.B / (params.CF * pos.b)) - pool.A) /
    (1 - pool.γ))

/-- Unfolding lemma for `sandwichCFTriggerLowerBound`. -/
theorem sandwichCFTriggerLowerBound_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    sandwichCFTriggerLowerBound pos pool params =
      max 0 ((Real.sqrt (pos.θ * pos.c * pool.A * pool.B / (params.CF * pos.b)) - pool.A) /
        (1 - pool.γ)) :=
  rfl

/-- For `Δ ≥ 0` on valid inputs, frontrunning `Δ` drives the Health Factor to `≤ CF` if and only
if `Δ ≥ sandwichCFTriggerLowerBound pos pool params`. -/
theorem healthFactor_sandwichMid_le_CF_iff {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    healthFactor pos (pool.sandwichMid Δ) ≤ params.CF ↔
      sandwichCFTriggerLowerBound pos pool params ≤ Δ := by
  simpa [sandwichCFTriggerLowerBound_def] using
    healthFactor_sandwichMid_le_threshold_iff hpos hpool hparams.CF_pos hΔ

/-- Since `CF ≤ 1`, driving Health Factor to `≤ CF` requires at least as large a frontrun as
driving Health Factor to `≤ 1`. -/
theorem sandwichTriggerLowerBound_le_CF {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid) :
    sandwichTriggerLowerBound pos pool ≤ sandwichCFTriggerLowerBound pos pool params := by
  rw [sandwichTriggerLowerBound_def, sandwichCFTriggerLowerBound_def]
  have hdiv : pos.θ * pos.c * pool.A * pool.B / pos.b ≤
      pos.θ * pos.c * pool.A * pool.B / (params.CF * pos.b) := by
    have hnum : 0 ≤ pos.θ * pos.c * pool.A * pool.B :=
      mul_nonneg (mul_nonneg (mul_nonneg hpos.θ_pos.le hpos.c_nonneg) hpool.A_pos.le)
        hpool.B_pos.le
    exact div_le_div_of_nonneg_left hnum (mul_pos hparams.CF_pos hpos.b_pos)
      (mul_le_of_le_one_left hpos.b_pos.le hparams.CF_le_one)
  have hquot :
      (Real.sqrt (pos.θ * pos.c * pool.A * pool.B / pos.b) - pool.A) / (1 - pool.γ) ≤
        (Real.sqrt (pos.θ * pos.c * pool.A * pool.B / (params.CF * pos.b)) - pool.A) /
          (1 - pool.γ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right (Real.sqrt_le_sqrt hdiv) pool.A)
      hpool.one_sub_γ_pos.le
  exact max_le_max_left 0 hquot

/-- Remark 4 upper bound on frontrunning size `Δ` preserving sufficient pool debt liquidity
`B₁(Δ) ≥ b * (1 - γ) * (1 + ℓ)` to cover full debt liquidation. -/
@[expose] noncomputable def sandwichLiquidityUpperBound (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) : ℝ :=
  pool.A * pool.B / (pos.b * (1 - pool.γ) ^ 2 * (1 + params.ℓ)) - pool.A / (1 - pool.γ)

/-- Unfolding lemma for `sandwichLiquidityUpperBound`. -/
theorem sandwichLiquidityUpperBound_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) :
    sandwichLiquidityUpperBound pos pool params =
      pool.A * pool.B / (pos.b * (1 - pool.γ) ^ 2 * (1 + params.ℓ)) - pool.A / (1 - pool.γ) :=
  rfl

/-- After frontrunning `Δ ≥ 0`, the intermediate pool debt reserve satisfies
`B₁(Δ) ≥ b * (1 - γ) * (1 + ℓ)` iff `Δ ≤ sandwichLiquidityUpperBound pos pool params`. -/
theorem sandwichMid_B_ge_iff {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    pos.b * (1 - pool.γ) * (1 + params.ℓ) ≤ (pool.sandwichMid Δ).B ↔
      Δ ≤ sandwichLiquidityUpperBound pos pool params := by
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have hb : 0 < pos.b := hpos.b_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hden1 : 0 < pool.A + Δ * (1 - pool.γ) := hpool.add_mul_one_sub_γ_pos hΔ
  rw [CpmmPool.sandwichMid_B, sandwichLiquidityUpperBound, le_div_iff₀ hden1, le_sub_iff_add_le',
    le_div_iff₀ (by positivity)]
  field_simp [hret.ne']

/-- Non-vacuity witness showing that valid lending positions, valid CPMM pools, and valid
liquidation parameters jointly satisfy `HF < CF`, profitable fee regime `γ < ℓ / (1 + ℓ)`, and
sufficient debt liquidity `0 < Γ`. -/
theorem exists_valid_liquidation_instance :
    ∃ (pos : LendingPosition) (pool : CpmmPool) (params : LiquidationParams),
      pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      healthFactor pos pool < params.CF ∧
      pool.γ < params.ℓ / (1 + params.ℓ) ∧
      0 < cfGamma pos pool params := by
  refine ⟨⟨1, 1, 1⟩, ⟨10, 4, 0⟩, ⟨1, 1, 1⟩, ?_⟩
  rw [LendingPosition.valid_iff, CpmmPool.valid_iff, LiquidationParams.valid_iff,
    healthFactor_def, cfGamma_def]
  norm_num

end Papers.arxiv_2602_12104

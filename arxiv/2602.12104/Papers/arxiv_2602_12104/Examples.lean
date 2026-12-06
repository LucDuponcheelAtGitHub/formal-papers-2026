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

public import Papers.arxiv_2602_12104.SandwichAttack

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Paper Examples (Examples 1–5) and Formal Counterexamples

Formal verification of the quantitative regimes in Examples 1–5 (Sections 3.2 and 4,
`arxiv.tex:384-428,508-604`) together with compiling counterexamples documenting six
source-formula discrepancies in Sadeghi and Feinstein, *Liquidation Dynamics in DeFi and the Role
of Transaction Fees* (`arXiv:2602.12104v1`), proved under standard Lean axioms.

## Main declarations
- `ex1Pool`, `ex1Pos`, `ex1Params`, `ex1_eligible`: Example 1 (`arxiv.tex:384`) parameter setup
  and liquidation eligibility across pool depth scales `s > 0`.
- `ex2Pool`, `ex2Pos`, `ex2Params`, `ex2_healthFactor_eq`: Example 2 (`arxiv.tex:402`)
  invariant-`K` CPMM family and exact initial Health Factor parametrization.
- `ex3Pos`, `ex3_ex4_unit_price_regime`: Examples 3 and 4 (`arxiv.tex:418,508`) price-driven
  Health Factor regime and zero unmanipulated profit for `HF ≥ 1`.
- `ex5Pool`, `ex5Pos`, `ex5Params`, `ex5_30bps_unprofitable_below_trigger`,
  `ex5_30bps_unprofitable_at_2250`, `ex5_10bps_profitable_at_2500`,
  `ex5_10bps_profitable_at_2500_endogenous`: Example 5 (`arxiv.tex:584`) fee-deterrence theorem
  contrasting `γ = 30 bps` against `γ = 10 bps` (under both full-collateral and endogenous
  Algorithm 1 liquidation size).
- `erratum1_bellman_boundary_blocked`, `erratum2_remark1_hf_kappa_factor`,
  `erratum3_remark1_debt_cap_negative`, `erratum4_algo1_lambda_sign`,
  `erratum5_algo1_step0_fee_inequality`, `erratum6_algo1_step5_debt_update`: formal
  counterexamples documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2602_12104

/-! ### Example 1 (Section 3.2, `arxiv.tex:384`) -/

/-- Example 1 depth-scaled CPMM pool `(1000*s, 2000000*s, 0.3%)`. -/
@[expose] noncomputable def ex1Pool (s : ℝ) : CpmmPool := ⟨1000 * s, 2000000 * s, 3 / 1000⟩

/-- Example 1 liquidation parameters (`ℓ = 5%`, `CF = 95%`, `κ = 50%`). -/
@[expose] noncomputable def ex1Params : LiquidationParams := ⟨5 / 100, 95 / 100, 50 / 100⟩

/-- Example 1 borrower position (`b = 10000`, `θ = 85%`, `c = b*A₀/(θ*B₀) - 0.35`). -/
@[expose] noncomputable def ex1Pos : LendingPosition :=
  ⟨10000 * 1000 / ((85 / 100) * 2000000) - 35 / 100, 10000, 85 / 100⟩

/-- For every depth scale `s > 0`, Example 1 satisfies pool, position, and parameter validity,
has initial Health Factor `0.9405 < CF = 0.95`, and satisfies `γ < ℓ / (1 + ℓ)`. -/
theorem ex1_eligible {s : ℝ} (hs : 0 < s) :
    (ex1Pool s).Valid ∧ ex1Pos.Valid ∧ ex1Params.Valid ∧
      healthFactor ex1Pos (ex1Pool s) < ex1Params.CF ∧
      (ex1Pool s).γ < feeThreshold ex1Params.ℓ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [CpmmPool.valid_iff, ex1Pool]
    refine ⟨by positivity, by positivity, by norm_num, by norm_num⟩
  · rw [LendingPosition.valid_iff, ex1Pos]; norm_num
  · rw [LiquidationParams.valid_iff, ex1Params]; norm_num
  · rw [healthFactor_def, ex1Pos, ex1Pool, ex1Params]; dsimp only
    have hmul : (85 / 100) * (2000000 * s) *
        (10000 * 1000 / ((85 / 100) * 2000000) - 35 / 100) / (1000 * s * 10000) =
        1881 / 2000 := by field_simp [hs.ne']; norm_num
    rw [hmul]; norm_num
  · rw [ex1Pool, ex1Params, feeThreshold_def]; norm_num

/-! ### Example 2 (Section 3.2, `arxiv.tex:402`) -/

/-- Example 2 frictionless constant-liquidity CPMM (`K = 2 * 10^9`, `γ = 0`) at spot price `p`. -/
@[expose] noncomputable def ex2Pool (p : ℝ) : CpmmPool :=
  ⟨Real.sqrt (2e9 / p), Real.sqrt (2e9 * p), 0⟩

/-- Example 2 liquidation parameters (`ℓ = 5%`, `CF = 80%`, `κ = 50%`). -/
@[expose] noncomputable def ex2Params : LiquidationParams := ⟨5 / 100, 80 / 100, 50 / 100⟩

/-- Example 2 borrower position calibrated to initial Health Factor `hf`. -/
@[expose] noncomputable def ex2Pos (hf p : ℝ) : LendingPosition :=
  ⟨hf * 10000 * (ex2Pool p).A / ((85 / 100) * (ex2Pool p).B), 10000, 85 / 100⟩

/-- For any `p > 0` and `hf`, `ex2Pos hf p` has exact Health Factor `hf` against `ex2Pool p`. -/
theorem ex2_healthFactor_eq {p : ℝ} (hp : 0 < p) (hf : ℝ) :
    healthFactor (ex2Pos hf p) (ex2Pool p) = hf := by
  have hA : 0 < (ex2Pool p).A := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < (ex2Pool p).B := Real.sqrt_pos.mpr (by positivity)
  rw [healthFactor_def, ex2Pos]; dsimp only; field_simp [hA.ne', hB.ne']

/-! ### Example 3 (Section 3.2, `arxiv.tex:418`) and Example 4 (Section 4, `arxiv.tex:508`) -/

/-- Example 3 fixed-collateral borrower position (`c = 6`, `b = 10000`, `θ = 85%`). -/
@[expose] noncomputable def ex3Pos : LendingPosition := ⟨6, 10000, 85 / 100⟩

/-- In Example 3, at spot price `p = 2000` (`A₀ = 1000`, `B₀ = 2000000`), `HF = 1.02 > 1` so no
unmanipulated liquidation occurs (`algoProfit = 0`), while `prop3_mev_limit_fee_zero` shows that
arbitrarily large zero-fee sandwich attacks converge to `B₀ * 6 / (A₀ + 6) > 0`. -/
theorem ex3_ex4_unit_price_regime :
    let pool := ex2Pool 2000
    pool.Valid ∧ ex3Pos.Valid ∧ ex2Params.Valid ∧
      1 < healthFactor ex3Pos pool ∧
      algoProfit ex3Pos pool ex2Params = 0 := by
  have hA : Real.sqrt (2e9 / 2000) = 1000 := by
    rw [show (2e9 : ℝ) / 2000 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB : Real.sqrt (2e9 * 2000) = 2000000 := by
    rw [show (2e9 : ℝ) * 2000 = 2000000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only
  have hpool_eq : ex2Pool 2000 = ⟨1000, 2000000, 0⟩ := by rw [ex2Pool, hA, hB]
  rw [hpool_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [LendingPosition.valid_iff, ex3Pos]; norm_num
  · rw [LiquidationParams.valid_iff, ex2Params]; norm_num
  · rw [healthFactor_def, ex3Pos]; norm_num
  · rw [algoProfit_def]
    split_ifs with hcond
    · rfl
    · exfalso; apply hcond; left; rw [healthFactor_def, ex3Pos, ex2Params]; norm_num

/-! ### Example 5 (Section 4.2, `arxiv.tex:584`) -/

/-- Example 5 CPMM pool (`A₀ = 10000`, `B₀ = 28000000`) parameterized by fee rate `γ`. -/
@[expose] def ex5Pool (γ : ℝ) : CpmmPool :=
  ⟨10000, 28000000, γ⟩

/-- Example 5 borrower position (`c = 20.12`, `b = 32000`, `θ = 85%`). -/
@[expose] noncomputable def ex5Pos : LendingPosition :=
  ⟨2012 / 100, 32000, 85 / 100⟩

/-- Example 5 liquidation parameters (`ℓ = 5%`, `CF = 80%`, `κ = 50%`). -/
@[expose] noncomputable def ex5Params : LiquidationParams :=
  ⟨5 / 100, 80 / 100, 50 / 100⟩

/-- Helper upper bound on `algoProfit` proportional to the borrower's collateral cap `c / (1 + ℓ)`
and pool spot price `B / A` in the profitable regime `(1 - γ) * (1 + ℓ) ≥ 1`. -/
private lemma algoProfit_le_collateralCap_bound {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) {params : LiquidationParams} (hparams : params.Valid)
    (hprof : 1 ≤ (1 - pool.γ) * (1 + params.ℓ)) :
    algoProfit pos pool params ≤
      (pool.B / pool.A) * ((1 - pool.γ) * (1 + params.ℓ) - 1) * (pos.c / (1 + params.ℓ)) := by
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hfac : 0 ≤ (1 - pool.γ) * (1 + params.ℓ) - 1 := sub_nonneg.mpr hprof
  have hcont_bound : ∀ x : ℝ, 0 ≤ x →
      contLiqProfit pool params.ℓ x ≤
        (pool.B / pool.A) * ((1 - pool.γ) * (1 + params.ℓ) - 1) * x := by
    intro x hx
    rw [contLiqProfit_def]
    have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + params.ℓ) := by positivity
    calc
      pool.B * ((1 - pool.γ) * (1 + params.ℓ) - 1) * x /
          (pool.A + x * (1 - pool.γ) * (1 + params.ℓ))
        ≤ pool.B * ((1 - pool.γ) * (1 + params.ℓ) - 1) * x / pool.A := by
          gcongr
          nlinarith
      _ = (pool.B / pool.A) * ((1 - pool.γ) * (1 + params.ℓ) - 1) * x := by
          ring
  have hxliq0 : 0 ≤ stageOneCap pos pool params := stageOneCap_nonneg hpos hpool hparams
  have hxliq_le_c : stageOneCap pos pool params ≤ pos.c / (1 + params.ℓ) :=
    (minRealWithTop_le_left _ _).trans (minRealWithTop_le_left _ _)
  rw [algoProfit_def]
  split_ifs with hcond
  · have hc0 : 0 ≤ pos.c := hpos.1
    positivity
  · cases hcf : closingFactorCap pos pool params with
    | top =>
      have hcap_eq : minRealWithTop (minRealWithTop (collateralCap pos params)
          (fullDebtCapLiteral pos pool params)) (WithTop.map (max 0) ⊤) =
          stageOneCap pos pool params := by
        simp [stageOneCap_def, hcf]
      dsimp only
      rw [hcap_eq, add_zero]
      exact (hcont_bound _ hxliq0).trans
        (mul_le_mul_of_nonneg_left hxliq_le_c (by positivity))
    | coe r =>
      have hcap_eq : minRealWithTop (minRealWithTop (collateralCap pos params)
          (fullDebtCapLiteral pos pool params)) (WithTop.map (max 0) ↑r) =
          stageOneCap pos pool params := by
        simp [stageOneCap_def, hcf]
      dsimp only
      rw [hcap_eq]
      set r0 := max 0 r
      have hr0 : 0 ≤ r0 := le_max_left 0 r
      have hst1_eq : stageOneCap pos pool params =
          min (minRealWithTop (collateralCap pos params)
            (fullDebtCapLiteral pos pool params)) r0 := by
        simp only [stageOneCap_def, hcf, minRealWithTop_def, WithTop.map, Option.map, r0]
        rfl
      split_ifs with hr
      · have hxliq_eq : stageOneCap pos pool params = r0 := by
          rw [hst1_eq]
          exact min_eq_right hr.le
        have hr_c : r0 ≤ collateralCap pos params :=
          hr.le.trans (minRealWithTop_le_left _ _)
        set poolBar := contPostPool pool params.ℓ r0
        set posBar := contPostPosition pos pool params.ℓ r0
        set xlast := max 0 (minRealWithTop
          (min (collateralCap pos params - r0) (optimalTerminalStep poolBar params.ℓ))
          (debtCapLiteral posBar poolBar params))
        have hxl0 : 0 ≤ xlast := le_max_left 0 _
        have hpoolBar : poolBar.Valid :=
          CpmmPool.swapA_valid hpool (mul_nonneg hr0 h1ℓ.le)
        have hstep_le : singleStepProfit poolBar params.ℓ xlast ≤
            contLiqProfit poolBar params.ℓ xlast :=
          singleStepProfit_le_contLiqProfit hpoolBar hparams.ℓ_nonneg hxl0
        have hsum_eq : contLiqProfit pool params.ℓ r0 + contLiqProfit poolBar params.ℓ xlast =
            contLiqProfit pool params.ℓ (r0 + xlast) := by
          dsimp only [poolBar]
          exact contLiqProfit_twoStep_eq pool params.ℓ r0 xlast (by positivity) (by positivity)
        have hxl_le : xlast ≤ collateralCap pos params - r0 :=
          max_le_iff.mpr ⟨by linarith,
            (minRealWithTop_le_left _ _).trans (min_le_left _ _)⟩
        rw [hxliq_eq]
        have htot_le : r0 + xlast ≤ pos.c / (1 + params.ℓ) := by
          rw [collateralCap_def] at hxl_le
          linarith
        have hbound := (hcont_bound (r0 + xlast) (by linarith)).trans
          (mul_le_mul_of_nonneg_left htot_le (by positivity))
        linarith
      · rw [add_zero]
        exact (hcont_bound _ hxliq0).trans
          (mul_le_mul_of_nonneg_left hxliq_le_c (by positivity))

/-- Sufficient condition ensuring `x < closingFactorCap` when the closing-factor quadratic is
strictly negative at `x`. -/
private lemma lt_closingFactorCap_of_quad_neg {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams} {x : ℝ} (hCF : 0 < params.CF) (hΓ : 0 < cfGamma pos pool params)
    (hQ : pos.θ * (pos.c - x * (1 + params.ℓ)) * pool.B * pool.A -
      params.CF * (pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2 -
        pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ))) < 0) :
    (x : WithTop ℝ) < closingFactorCap pos pool params := by
  rw [closingFactorCap_def]; dsimp only; split_ifs with hcond
  · exact WithTop.coe_lt_top _
  · rw [WithTop.coe_lt_coe, lt_div_iff₀ (by positivity), ← cfQuadratic_identity] at *
    have hsq : (x * (2 * params.CF * cfGamma pos pool params) -
        cfLambda pos pool params) ^ 2 < cfDiscriminant pos pool params := by
      rw [cfDiscriminant_def]
      have h4 : 0 < 4 * params.CF * cfGamma pos pool params := by positivity
      have hid : (x * (2 * params.CF * cfGamma pos pool params) - cfLambda pos pool params) ^ 2 -
          (cfLambda pos pool params ^ 2 + 4 * params.CF * cfGamma pos pool params *
            (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)) =
          4 * params.CF * cfGamma pos pool params *
            (params.CF * cfGamma pos pool params * x ^ 2 - cfLambda pos pool params * x -
              (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)) := by ring
      nlinarith
    linarith [Real.lt_sqrt_of_sq_lt hsq]

/-- Sufficient condition ensuring `closingFactorCap < x` when `0 < c₀`, `0 ≤ x`, and the
closing-factor quadratic is strictly positive at `x`. -/
private lemma closingFactorCap_lt_of_quad_pos {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams} {x : ℝ} (hCF : 0 < params.CF) (hΓ : 0 < cfGamma pos pool params)
    (hc0 : 0 < params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) (hx : 0 ≤ x)
    (hQ : 0 < pos.θ * (pos.c - x * (1 + params.ℓ)) * pool.B * pool.A -
      params.CF * (pos.b * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)) ^ 2 -
        pool.B * x * (pool.A + x * (1 - pool.γ) * (1 + params.ℓ)))) :
    closingFactorCap pos pool params < (x : WithTop ℝ) := by
  have hD : cfLambda pos pool params ^ 2 < cfDiscriminant pos pool params := by
    rw [cfDiscriminant_def]
    have h4 : 0 < 4 * params.CF * cfGamma pos pool params *
        (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c) := by positivity
    linarith
  have hD_pos : 0 < cfDiscriminant pos pool params := lt_of_le_of_lt (sq_nonneg _) hD
  rw [closingFactorCap_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by rintro (h0 | hneg) <;> linarith),
    WithTop.coe_lt_coe, div_lt_iff₀ (by positivity)]
  rw [← cfQuadratic_identity] at hQ
  have hsq : cfDiscriminant pos pool params <
      (x * (2 * params.CF * cfGamma pos pool params) - cfLambda pos pool params) ^ 2 := by
    rw [cfDiscriminant_def]
    have h4 : 0 < 4 * params.CF * cfGamma pos pool params := by positivity
    have hid : (x * (2 * params.CF * cfGamma pos pool params) - cfLambda pos pool params) ^ 2 -
        (cfLambda pos pool params ^ 2 + 4 * params.CF * cfGamma pos pool params *
          (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)) =
        4 * params.CF * cfGamma pos pool params *
          (params.CF * cfGamma pos pool params * x ^ 2 - cfLambda pos pool params * x -
            (params.CF * pos.b * pool.A ^ 2 - pos.θ * pool.B * pool.A * pos.c)) := by ring
    nlinarith
  have hpos_lhs : 0 < x * (2 * params.CF * cfGamma pos pool params) - cfLambda pos pool params := by
    by_contra hle; push Not at hle
    have h2 : 0 ≤ x * (2 * params.CF * cfGamma pos pool params) := by positivity
    have h3 : (x * (2 * params.CF * cfGamma pos pool params) - cfLambda pos pool params) ^ 2 ≤
        cfLambda pos pool params ^ 2 := by nlinarith
    linarith
  linarith [(Real.sqrt_lt' hpos_lhs).mpr hsq]

/-- In Example 5 with 30 bps fee (`γ = 0.003`), initial Health Factor is `1.496425 > 1` and
every frontrunning attack `0 < Δ < sandwichTriggerLowerBound` fails to trigger liquidation and
incurs strictly negative MEV profit. -/
theorem ex5_30bps_unprofitable_below_trigger {Δ : ℝ} (hΔ : 0 < Δ)
    (htrig : Δ < sandwichTriggerLowerBound ex5Pos (ex5Pool (3 / 1000))) :
    mevSandwichProfit ex5Pos (ex5Pool (3 / 1000)) ex5Params (fun _ => 0) Δ < 0 := by
  have hpos : ex5Pos.Valid := by rw [LendingPosition.valid_iff, ex5Pos]; norm_num
  have hpool : (ex5Pool (3 / 1000)).Valid := by rw [CpmmPool.valid_iff, ex5Pool]; norm_num
  have hparams : ex5Params.Valid := by rw [LiquidationParams.valid_iff, ex5Params]; norm_num
  have htrig_lt : sandwichTriggerLowerBound ex5Pos (ex5Pool (3 / 1000)) < 10000 := by
    rw [sandwichTriggerLowerBound_def, ex5Pos, ex5Pool]; norm_num
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (149642500 : ℝ) < 13000 ^ 2)]
  have hΔ_lt : Δ < 10000 := htrig.trans htrig_lt
  have hfeas : Δ < ((ex5Pool (3 / 1000)).swapA Δ).A := by
    rw [CpmmPool.swapA_A, ex5Pool]; dsimp only; linarith
  exact mevSandwichProfit_below_trigger_lt hpos hpool (by rw [ex5Pool]; norm_num) hparams hΔ htrig
    rfl hfeas

/-- In Example 5 at `Δ = 2250` (just past the trigger `Δ_trig ≈ 2239.2`), a 30 bps fee
(`γ = 0.003`) still renders the sandwich attack strictly unprofitable (`< 0`) even under full
collateral liquidation `x = c / (1 + ℓ)` with `CF = 1`. -/
theorem ex5_30bps_unprofitable_at_2250 :
    mevSandwichProfit ex5Pos (ex5Pool (3 / 1000)) { ex5Params with CF := 1 }
      (fun _ => ex5Pos.c / (1 + ex5Params.ℓ)) 2250 < 0 := by
  have hpos : ex5Pos.Valid := by rw [LendingPosition.valid_iff, ex5Pos]; norm_num
  have hpool : (ex5Pool (3 / 1000)).Valid := by rw [CpmmPool.valid_iff, ex5Pool]; norm_num
  have hparams : ({ ex5Params with CF := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex5Params]; norm_num
  have hmid : ((ex5Pool (3 / 1000)).sandwichMid 2250).Valid :=
    CpmmPool.sandwichMid_valid hpool (by norm_num)
  have hprof : 1 ≤ (1 - ((ex5Pool (3 / 1000)).sandwichMid 2250).γ) *
      (1 + ({ ex5Params with CF := 1 } : LiquidationParams).ℓ) := by
    rw [CpmmPool.sandwichMid_γ, ex5Pool, ex5Params]; norm_num
  have halgo_le := algoProfit_le_collateralCap_bound hpos hmid hparams hprof
  rw [mevSandwichProfit_def, mevSandwichProfitWith_def]
  dsimp only at halgo_le ⊢
  rw [CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, CpmmPool.sandwichMid_γ,
    ex5Pool, ex5Pos, ex5Params] at halgo_le
  rw [CpmmPool.swapOutA_def, CpmmPool.buyInCostA_def, CpmmPool.sandwichPost_A_eq,
    CpmmPool.sandwichPost_B_eq _ _ _ _ (by rw [ex5Pool]; norm_num),
    CpmmPool.sandwichPost_γ, ex5Pool, ex5Pos, ex5Params]
  norm_num at halgo_le ⊢; linarith

/-- Conversely, lowering the fee to 10 bps (`γ = 0.001`) in Example 5 creates a strictly
profitable sandwich opportunity at `Δ = 2500` under full collateral liquidation. -/
theorem ex5_10bps_profitable_at_2500 :
    0 < mevSandwichProfit ex5Pos (ex5Pool (1 / 1000)) { ex5Params with CF := 1 }
      (fun _ => ex5Pos.c / (1 + ex5Params.ℓ)) 2500 := by
  have hpos : ex5Pos.Valid := by rw [LendingPosition.valid_iff, ex5Pos]; norm_num
  have hpool : (ex5Pool (1 / 1000)).Valid := by rw [CpmmPool.valid_iff, ex5Pool]; norm_num
  have hparams : ({ ex5Params with CF := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex5Params]; norm_num
  have hmid : ((ex5Pool (1 / 1000)).sandwichMid 2500).Valid :=
    CpmmPool.sandwichMid_valid hpool (by norm_num)
  have halgo_nonneg := algoProfit_nonneg hpos hmid hparams
  rw [mevSandwichProfit_def, mevSandwichProfitWith_def]
  dsimp only at halgo_nonneg ⊢
  rw [ex5Pool, ex5Pos, ex5Params] at halgo_nonneg
  rw [CpmmPool.swapOutA_def, CpmmPool.buyInCostA_def, CpmmPool.sandwichPost_A_eq,
    CpmmPool.sandwichPost_B_eq _ _ _ _ (by rw [ex5Pool]; norm_num),
    CpmmPool.sandwichPost_γ, ex5Pool, ex5Pos, ex5Params]
  norm_num; linarith

/-- Endogenous Algorithm 1 counterpart of `ex5_10bps_profitable_at_2500`: at `Δ = 2500` with
10 bps fee (`γ = 0.001`) and `CF = 1`, the sandwich attack remains strictly profitable when the
liquidated collateral is determined endogenously by `algoTotalLiquidated`. -/
theorem ex5_10bps_profitable_at_2500_endogenous :
    0 < mevSandwichProfit ex5Pos (ex5Pool (1 / 1000)) { ex5Params with CF := 1 }
      (fun d => algoTotalLiquidated ex5Pos ((ex5Pool (1 / 1000)).sandwichMid d)
        { ex5Params with CF := 1 }) 2500 := by
  set pool := ex5Pool (1 / 1000)
  set params : LiquidationParams := { ex5Params with CF := 1 }
  set mid := pool.sandwichMid 2500
  have hpool_eq : pool = ⟨10000, 28000000, 1 / 1000⟩ := by dsimp [pool]; rw [ex5Pool]
  have hparams_eq : params = ⟨5 / 100, 1, 50 / 100⟩ := by dsimp [params]; rw [ex5Params]
  have hpos : ex5Pos.Valid := by rw [LendingPosition.valid_iff, ex5Pos]; norm_num
  have hpool : pool.Valid := by rw [CpmmPool.valid_iff, hpool_eq]; norm_num
  have hparams : params.Valid := by rw [LiquidationParams.valid_iff, hparams_eq]; norm_num
  have hmid : mid.Valid := CpmmPool.sandwichMid_valid hpool (by norm_num)
  have halgo_nonneg : 0 ≤ algoProfit ex5Pos mid params := algoProfit_nonneg hpos hmid hparams
  have hmid_A : mid.A = 24995 / 2 := by rw [CpmmPool.sandwichMid_A, hpool_eq]; norm_num
  have hmid_B : mid.B = 112000000000 / 4999 := by
    rw [CpmmPool.sandwichMid_B, hpool_eq]; norm_num
  have hmid_γ : mid.γ = 1 / 1000 := by rw [CpmmPool.sandwichMid_γ, hpool_eq]
  have hhf : healthFactor ex5Pos mid ≤ params.CF := by
    rw [healthFactor_def, hmid_A, hmid_B, ex5Pos, hparams_eq]; norm_num
  have hfee : mid.γ < feeThreshold params.ℓ := by
    rw [hmid_γ, feeThreshold_def, hparams_eq]; norm_num
  have hxc : collateralCap ex5Pos params = 4024 / 210 := by
    rw [collateralCap_def, ex5Pos, hparams_eq]; norm_num
  have hxb : fullDebtCapLiteral ex5Pos mid params = ↑(1249500050000 / 69895125979 : ℝ) := by
    rw [fullDebtCapLiteral_def, debtCapLiteral_def, hmid_A, hmid_B, hmid_γ, ex5Pos, hparams_eq]
    dsimp only; rw [ite_eq_right_iff.mpr (by intro h; norm_num at h)]; norm_num
  have hΓ : 0 < cfGamma ex5Pos mid params := by
    rw [cfGamma_def, hmid_B, hmid_γ, ex5Pos, hparams_eq]; norm_num
  have hcf_gt : ((7 : ℝ) : WithTop ℝ) < closingFactorCap ex5Pos mid params := by
    refine lt_closingFactorCap_of_quad_neg (by rw [hparams_eq]; norm_num) hΓ ?_
    rw [hmid_A, hmid_B, hmid_γ, ex5Pos, hparams_eq]; norm_num
  have hcf_lt : closingFactorCap ex5Pos mid params < ((72 / 10 : ℝ) : WithTop ℝ) := by
    refine closingFactorCap_lt_of_quad_pos (by rw [hparams_eq]; norm_num) hΓ
      (by rw [hmid_A, hmid_B, ex5Pos, hparams_eq]; norm_num) (by norm_num) ?_
    rw [hmid_A, hmid_B, hmid_γ, ex5Pos, hparams_eq]; norm_num
  cases hcf : closingFactorCap ex5Pos mid params with
  | top => rw [hcf] at hcf_lt; exact absurd hcf_lt (not_lt_of_ge le_top)
  | coe r =>
    rw [hcf, WithTop.coe_lt_coe] at hcf_gt hcf_lt
    have hopt_gt5 : 5 < optimalTerminalStep (contPostPool mid params.ℓ r) params.ℓ := by
      rw [optimalTerminalStep_def, contPostPool_def, CpmmPool.swapA_A, CpmmPool.swapA_γ,
        hmid_A, hmid_γ, hparams_eq]
      dsimp only
      have hsq : 102 / 100 < Real.sqrt ((1 - 1 / 1000) * (1 + 5 / 100)) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      rw [lt_div_iff₀ (by norm_num)]; nlinarith
    have hxkb_ge5 : ((5 : ℝ) : WithTop ℝ) ≤ debtCapLiteral (contPostPosition ex5Pos mid params.ℓ r)
        (contPostPool mid params.ℓ r) params := by
      rw [debtCapLiteral_def]; dsimp only
      split_ifs with hd
      · exact le_top
      · push Not at hd
        rw [WithTop.coe_le_coe, le_div_iff₀ hd]
        rw [contPostPosition_def, contPostPool_def, contDebtRepaid_def,
          CpmmPool.swapA_B, CpmmPool.swapA_γ,
          hmid_A, hmid_B, hmid_γ, ex5Pos, hparams_eq] at hd ⊢
        rw [CpmmPool.swapA_A, hmid_A, hmid_γ]
        dsimp only
        set Abar : ℝ := 24995 / 2 + r * (1 + 5 / 100) * (1 - 1 / 1000)
        have hAbar : 0 < Abar := by dsimp [Abar]; linarith
        have hrew : (50 / 100 * (32000 - 112000000000 / 4999 * r /
              (24995 / 2 + r * (1 - 1 / 1000) * (1 + 5 / 100))) *
              (Abar + 5 * (1 - 1 / 1000) * (1 + 5 / 100)) -
            5 * (24995 / 2 * (112000000000 / 4999) / Abar)) * Abar =
            50 / 100 * (32000 * Abar - 112000000000 / 4999 * r) *
              (Abar + 5 * (1 - 1 / 1000) * (1 + 5 / 100)) -
            5 * (24995 / 2 * (112000000000 / 4999)) := by
          have heq1 : 24995 / 2 + r * (1 - 1 / 1000) * (1 + 5 / 100) = Abar := by
            dsimp [Abar]; ring
          rw [heq1]; field_simp [hAbar.ne']
        have hmul_pos : 0 ≤ (50 / 100 * (32000 - 112000000000 / 4999 * r /
              (24995 / 2 + r * (1 - 1 / 1000) * (1 + 5 / 100))) *
              (Abar + 5 * (1 - 1 / 1000) * (1 + 5 / 100)) -
            5 * (24995 / 2 * (112000000000 / 4999) / Abar)) * Abar := by
          rw [hrew]
          have hAbar_gt : 24995 / 2 + 7 * (20979 / 20000) < Abar := by dsimp [Abar]; linarith
          nlinarith [show 0 < 32000 * Abar - 112000000000 / 4999 * r by dsimp [Abar]; linarith]
        have hmul := mul_le_mul_of_nonneg_right hmul_pos (by positivity : 0 ≤ Abar⁻¹)
        rw [mul_inv_cancel_right₀ hAbar.ne'] at hmul; linarith
    have hxtot_ge12 : 12 ≤ algoTotalLiquidated ex5Pos mid params := by
      rw [algoTotalLiquidated_def,
        ite_eq_right_iff.mpr (fun h => absurd h (not_or.mpr ⟨not_lt.mpr hhf, not_le.mpr hfee⟩))]
      dsimp only
      rw [hcf, hxc, hxb, minRealWithTop_coe, min_eq_right (by norm_num)]
      simp only [WithTop.map_coe]
      rw [minRealWithTop_coe, max_eq_right (by linarith), min_eq_right (by linarith),
        ite_eq_left_iff.mpr (fun h => absurd (by linarith : r < 1249500050000 / 69895125979) h)]
      have hmin_ge5 : 5 ≤ minRealWithTop (min (4024 / 210 - r)
          (optimalTerminalStep (contPostPool mid params.ℓ r) params.ℓ))
          (debtCapLiteral (contPostPosition ex5Pos mid params.ℓ r)
            (contPostPool mid params.ℓ r) params) := by
        cases hd : debtCapLiteral (contPostPosition ex5Pos mid params.ℓ r)
            (contPostPool mid params.ℓ r) params with
        | top => rw [minRealWithTop_top, le_min_iff]; exact ⟨by linarith, hopt_gt5.le⟩
        | coe v =>
          rw [hd, WithTop.coe_le_coe] at hxkb_ge5
          rw [minRealWithTop_coe, le_min_iff, le_min_iff]
          exact ⟨⟨by linarith, hopt_gt5.le⟩, hxkb_ge5⟩
      linarith [le_max_of_le_right (b := 0) hmin_ge5]
    rw [mevSandwichProfit_def, mevSandwichProfitWith_def]
    set xtot := algoTotalLiquidated ex5Pos mid params
    have hbuy_le : (pool.sandwichPost 2500 xtot params.ℓ).buyInCostA 2500 ≤
        (pool.sandwichPost 2500 12 params.ℓ).buyInCostA 2500 := by
      rw [CpmmPool.buyInCostA_def, CpmmPool.buyInCostA_def,
        CpmmPool.sandwichPost_A_eq, CpmmPool.sandwichPost_A_eq,
        CpmmPool.sandwichPost_B_eq _ _ _ _ (by rw [hpool_eq]; norm_num),
        CpmmPool.sandwichPost_B_eq _ _ _ _ (by rw [hpool_eq]; norm_num),
        CpmmPool.sandwichPost_γ, CpmmPool.sandwichPost_γ, hpool_eq, hparams_eq]
      dsimp only
      have hA2_12 : 0 < 10000 + 2500 * (1 - 1 / 1000) + 12 * (1 + 5 / 100) * (1 - 1 / 1000) := by
        norm_num
      have hrem12 : 0 < 10000 + 2500 * (1 - 1 / 1000) + 12 * (1 + 5 / 100) * (1 - 1 / 1000) -
          2500 := by norm_num
      have hA2_le : 10000 + 2500 * (1 - 1 / 1000) + 12 * (1 + 5 / 100) * (1 - 1 / 1000) ≤
          10000 + 2500 * (1 - 1 / 1000) + xtot * (1 + 5 / 100) * (1 - 1 / 1000) := by linarith
      gcongr
    have hpure12 :
        0 < pool.swapOutA 2500 - (pool.sandwichPost 2500 12 params.ℓ).buyInCostA 2500 := by
      rw [CpmmPool.swapOutA_def, CpmmPool.buyInCostA_def, CpmmPool.sandwichPost_A_eq,
        CpmmPool.sandwichPost_B_eq _ _ _ _ (by rw [hpool_eq]; norm_num),
        CpmmPool.sandwichPost_γ, hpool_eq, hparams_eq]; norm_num
    have halgo_nonneg' : 0 ≤ algoProfit ex5Pos (pool.sandwichMid 2500) params := halgo_nonneg
    linarith

/-! ### Formal Compiling Counterexamples for Formalization Notes (`README.md`) -/

/-- **Formalization Note 1 Counterexample (Eq. (2), `arxiv.tex:273`)**: At `HF = CF = 1`, the
literal quadratic root `x_{cf}` is negative (`-650 / 6 < 0`), so `bellmanAdmissibleSetLiteral` is
empty (and even clamped at `0` blocks positive terminal steps), whereas `algoProfit > 0`. -/
theorem erratum1_bellman_boundary_blocked :
    let pos : LendingPosition := ⟨10, 100, 1⟩
    let pool : CpmmPool := ⟨10, 100, 0⟩
    let params : LiquidationParams := ⟨1 / 5, 1, 1⟩
    pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      healthFactor pos pool = params.CF ∧
      bellmanAdmissibleSetLiteral pos pool params = ∅ ∧
      0 < algoProfit pos pool params := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LendingPosition.valid_iff]; norm_num
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [LiquidationParams.valid_iff]; norm_num
  · rw [healthFactor_def]; norm_num
  · ext x
    simp only [bellmanAdmissibleSetLiteral_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hx0 _ _ hcf
    rw [closingFactorCap_def, cfGamma_def, cfDiscriminant_def, cfLambda_def] at hcf; norm_num at hcf
    have hD : Real.sqrt 6760000 = 2600 := by
      rw [show (6760000 : ℝ) = 2600 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hD] at hcf; norm_num at hcf; linarith
  · rw [algoProfit_def]; split_ifs with hcond
    · exfalso; rcases hcond with hhf | hγ
      · rw [healthFactor_def] at hhf; norm_num at hhf
      · rw [feeThreshold_def] at hγ; norm_num at hγ
    · dsimp only
      have hcf_val : closingFactorCap ⟨10, 100, 1⟩ ⟨10, 100, 0⟩ ⟨1 / 5, 1, 1⟩ =
          ↑((-650 : ℝ) / 6) := by
        rw [closingFactorCap_def, cfGamma_def, cfDiscriminant_def, cfLambda_def]; norm_num
        have hD : Real.sqrt 6760000 = 2600 := by
          rw [show (6760000 : ℝ) = 2600 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hD]; norm_num
      rw [hcf_val, collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def, WithTop.map_coe]
      norm_num
      rw [debtCapLiteral_def, ← WithTop.coe_zero, minRealWithTop_coe,
        min_eq_right (by norm_num : (0 : ℝ) ≤ 25 / 3), contLiqProfit_zero, zero_add,
        contPostPool_def, contPostPosition_def, contDebtRepaid_def, optimalTerminalStep_def,
        singleStepProfit_eq, CpmmPool.swapA_A, CpmmPool.swapA_B, CpmmPool.swapA_γ]
      norm_num
      set s := Real.sqrt 6 / Real.sqrt 5
      have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
      have hsr : 1 < s := by
        dsimp [s]; rw [one_lt_div hs5]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsr_lt : s < 2 := by
        dsimp [s]; rw [div_lt_iff₀ hs5]
        have h6 : Real.sqrt 6 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
        have h5 : 2 < Real.sqrt 5 := Real.lt_sqrt (by norm_num) |>.mpr (by norm_num)
        linarith
      have hopt_gt : 0 < 10 * (s - 1) / (6 / 5) := by positivity
      have hopt_lt : 10 * (s - 1) / (6 / 5) < 25 / 3 := by linarith
      rw [min_eq_right hopt_lt.le, max_eq_right hopt_gt.le]
      have hsq : s ^ 2 = 6 / 5 := by
        dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      have hpos_num : 0 < 100 * (s - 1) ^ 2 / (6 / 5) := by positivity
      have hid : 100 * (10 * (s - 1) / (6 / 5)) * (6 / 5) /
          (10 + 10 * (s - 1) / (6 / 5) * (6 / 5)) - 100 * (10 * (s - 1) / (6 / 5)) / 10 =
          100 * (s - 1) ^ 2 / (6 / 5) := by
        have hs0 : s ≠ 0 := by linarith
        field_simp [hs0]; ring_nf; rw [hsq]; ring
      linarith

/-- **Formalization Note 2 Counterexample (Remark 1 Eq. (4), `arxiv.tex:292`)**:
With `κ = 1/2`, the extraneous `κ` factor in `remark1LiteralHF` yields `275 / 161` instead of the
true post-step Health Factor `1375 / 1764`. -/
theorem erratum2_remark1_hf_kappa_factor :
    let pos : LendingPosition := ⟨10, 100, 1⟩
    let pool : CpmmPool := ⟨10, 100, 0⟩
    let params : LiquidationParams := ⟨1 / 5, 1, 1 / 2⟩
    pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      remark1LiteralHF pos pool params 1 = 275 / 161 ∧
      healthFactor (discretePostPosition pos pool params 1) (discretePostPool pool params 1) =
        1375 / 1764 ∧
      remark1LiteralHF pos pool params 1 ≠
        healthFactor (discretePostPosition pos pool params 1) (discretePostPool pool params 1) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LendingPosition.valid_iff]; norm_num
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [LiquidationParams.valid_iff]; norm_num
  · rw [remark1LiteralHF_def]; norm_num
  · rw [healthFactor_def, discretePostPosition_def, discretePostPool_def,
      discreteStepCollateral_def, discreteStepDebt_def, CpmmPool.swapA_A, CpmmPool.swapA_B]
    norm_num
  · rw [remark1LiteralHF_def, healthFactor_def, discretePostPosition_def, discretePostPool_def,
      discreteStepCollateral_def, discreteStepDebt_def, CpmmPool.swapA_A, CpmmPool.swapA_B]
    norm_num

/-- **Formalization Note 3 Counterexample (Remark 1 Eq. (6), `arxiv.tex:304`)**: When
`B < κ * b * (1 - γ) * (1 + ℓ)`, the raw quotient formula in Eq. (6) is negative
(`-100 / 7 < 0`), while `debtCapLiteral = ⊤` and the debt cap holds for `x = 1 > 0`. -/
theorem erratum3_remark1_debt_cap_negative :
    let pos : LendingPosition := ⟨10, 200, 1⟩
    let pool : CpmmPool := ⟨10, 100, 0⟩
    let params : LiquidationParams := ⟨1 / 5, 1, 1⟩
    pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      params.κ * pos.b * pool.A /
        (pool.B - params.κ * pos.b * (1 - pool.γ) * (1 + params.ℓ)) < 0 ∧
      debtCapLiteral pos pool params = ⊤ ∧
      0 ≤ params.κ * pos.b - pool.B * 1 / (pool.A + 1 * (1 - pool.γ) * (1 + params.ℓ)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LendingPosition.valid_iff]; norm_num
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [LiquidationParams.valid_iff]; norm_num
  · norm_num
  · rw [debtCapLiteral_def]; norm_num
  · norm_num

/-- **Formalization Note 4 Counterexample (Algorithm 1 Step 2 `Λ`, `arxiv.tex:349`)**: Algorithm 1
Step 2 negates the `CF * (...)` term in `Λ` (`25 / 2` instead of `cfLambda = 3545 / 2`), yielding a
wrong `x_{cf}` root. -/
theorem erratum4_algo1_lambda_sign :
    let pos : LendingPosition := ⟨8, 100, 85 / 100⟩
    let pool : CpmmPool := ⟨10, 100, 0⟩
    let params : LiquidationParams := ⟨5 / 100, 80 / 100, 50 / 100⟩
    pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      -params.CF * (2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) - pool.B * pool.A) +
        pos.θ * pool.B * pool.A * (1 + params.ℓ) = 25 / 2 ∧
      cfLambda pos pool params = 3545 / 2 ∧
      -params.CF * (2 * pool.A * pos.b * (1 - pool.γ) * (1 + params.ℓ) - pool.B * pool.A) +
        pos.θ * pool.B * pool.A * (1 + params.ℓ) ≠ cfLambda pos pool params := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LendingPosition.valid_iff]; norm_num
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [LiquidationParams.valid_iff]; norm_num
  · norm_num
  · rw [cfLambda_def]; norm_num
  · rw [cfLambda_def]; norm_num

/-- **Formalization Note 5 Counterexample (Algorithm 1 Step 0 `γ ≤ ℓ / (1 + ℓ)`, `arxiv.tex:343`)**:
Literal Algorithm 1 reverses the fee cutoff inequality, returning `0` in the profitable regime
`γ = 0.003 < 0.05 / 1.05` (where `algoProfit > 0`) and returning negative profit in the
unprofitable regime `γ = 0.1 > 0.05 / 1.05` (where `algoProfit = 0`). -/
theorem erratum5_algo1_step0_fee_inequality :
    let pos : LendingPosition := ⟨8, 100, 85 / 100⟩
    let poolLow : CpmmPool := ⟨10, 100, 3 / 1000⟩
    let poolHigh : CpmmPool := ⟨10, 100, 1 / 10⟩
    let params : LiquidationParams := ⟨5 / 100, 80 / 100, 50 / 100⟩
    pos.Valid ∧ poolLow.Valid ∧ poolHigh.Valid ∧ params.Valid ∧
      algoProfitLiteral pos poolLow params = 0 ∧
      0 < algoProfit pos poolLow params ∧
      algoProfit pos poolHigh params = 0 ∧
      algoProfitLiteral pos poolHigh params < 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LendingPosition.valid_iff]; norm_num
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [LiquidationParams.valid_iff]; norm_num
  · rw [algoProfitLiteral_def]; split_ifs with hcond
    · rfl
    · exfalso; apply hcond; right; rw [feeThreshold_def]; norm_num
  · rw [algoProfit_def]; split_ifs with hcond
    · exfalso; rcases hcond with hhf | hγ
      · rw [healthFactor_def] at hhf; norm_num at hhf
      · rw [feeThreshold_def] at hγ; norm_num at hγ
    · dsimp only
      rw [closingFactorCap_def, cfDiscriminant_def, cfGamma_def, cfLambda_def]; norm_num
      have hD_pos : 0 < Real.sqrt (3913407978481 / 400000000) := Real.sqrt_pos.mpr (by norm_num)
      have hD_lt : Real.sqrt (3913407978481 / 400000000) < 200 :=
        Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      have hsd1 : 0 < Real.sqrt 38813520017 := Real.sqrt_pos.mpr (by norm_num)
      have hsd2 : 0 < Real.sqrt 12500 := Real.sqrt_pos.mpr (by norm_num)
      set r := (88373 / 50 + Real.sqrt 38813520017 / Real.sqrt 12500) / -(19617969 / 2500000)
      have hr_neg : r < 0 := by dsimp [r]; apply div_neg_of_pos_of_neg <;> [positivity; norm_num]
      split_ifs with hbad
      · rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def, debtCapLiteral_def]
        dsimp only [WithTop.map, Option.map]; norm_num
        rw [← WithTop.coe_zero, ← WithTop.coe_max, minRealWithTop_coe,
          max_eq_left hr_neg.le, min_eq_right (by norm_num : (0 : ℝ) ≤ 160 / 21),
          contPostPool_def, contPostPosition_def, contDebtRepaid_def, optimalTerminalStep_def,
          singleStepProfit_eq, CpmmPool.swapA_A, CpmmPool.swapA_B, CpmmPool.swapA_γ]
        norm_num
        set s := Real.sqrt 20937 / Real.sqrt 20000
        have hs_pos : 0 < s := by positivity
        have hsr : 1 < s := by
          dsimp [s]; rw [one_lt_div (by positivity)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hs_gt : 102 / 100 < s := by
          dsimp [s]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          have hsq1 : (102 * Real.sqrt 20000) ^ 2 = 208080000 := by
            ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
          have hsq2 : (100 * Real.sqrt 20937) ^ 2 = 209370000 := by
            ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 20000, Real.sqrt_nonneg 20937]
        have hs_lt : s < 15 / 10 := by
          dsimp [s]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have h1 : Real.sqrt 20937 < 150 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
          have h2 : 100 < Real.sqrt 20000 := Real.lt_sqrt (by norm_num) |>.mpr (by norm_num)
          linarith
        have hopt_gt : 0 < 10 * (s - 1) / (20937 / 20000) := by positivity
        have hopt_lt1 : 10 * (s - 1) / (20937 / 20000) < 160 / 21 := by linarith
        rw [min_eq_right hopt_lt1.le, max_eq_right hopt_gt.le]
        have hpoolBar : (⟨10, 100, 3 / 1000⟩ : CpmmPool).Valid := by
          rw [CpmmPool.valid_iff]; norm_num
        have hopt_eq : optimalTerminalStep ⟨10, 100, 3 / 1000⟩ (1 / 20) =
            10 * (s - 1) / (20937 / 20000) := by rw [optimalTerminalStep_def]; norm_num; rfl
        have hmono := singleStepProfit_mono_le_optimal hpoolBar (by norm_num : (0 : ℝ) ≤ 1 / 20)
          (x₁ := 1 / 100) (x₂ := 10 * (s - 1) / (20937 / 20000)) (by norm_num) (by linarith)
          (by rw [hopt_eq])
        rw [singleStepProfit_eq, singleStepProfit_eq] at hmono; norm_num at hmono; linarith
      · exfalso; rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def] at hbad
        norm_num at hbad; linarith
  · rw [algoProfit_def]; split_ifs with hcond
    · rfl
    · exfalso; apply hcond; right; rw [feeThreshold_def]; norm_num
  · rw [algoProfitLiteral_def]; split_ifs with hcond
    · exfalso; rcases hcond with hhf | hγ
      · rw [healthFactor_def] at hhf; norm_num at hhf
      · rw [feeThreshold_def] at hγ; norm_num at hγ
    · dsimp only; rw [cfGamma_def]; norm_num
      have hD_pos : 0 < Real.sqrt (1152414321 / 400000) := Real.sqrt_pos.mpr (by norm_num)
      have hD_lt : Real.sqrt (1152414321 / 400000) < 100 :=
        Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      have hsd1 : 0 < Real.sqrt 1050773 := Real.sqrt_pos.mpr (by norm_num)
      have hsd2 : 0 < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
      have hr_gt : 10 < (361 / 2 + Real.sqrt 1050773 / Real.sqrt 20) / (2079 / 250) := by
        apply (lt_div_iff₀ (by norm_num)).mpr
        have hpos_sd : 0 < Real.sqrt 1050773 / Real.sqrt 20 := by positivity
        linarith
      split_ifs with hbad
      · exfalso; rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def] at hbad
        norm_num at hbad; linarith
      · rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def]; norm_num
        rw [min_eq_left (by linarith), contLiqProfit_def]; norm_num

/-- **Formalization Note 6 Counterexample (Algorithm 1 Step 5 `\bar{b} = b - y_{cf} / (1 + ℓ)`,
`arxiv.tex:359-360`)**: When `0 < x_{cf} = 15 < min {x_c, x_b}` and `γ = 1/10 > 0`, dividing
`y_{cf}` by `1 + ℓ` instead of `(1 - γ) * (1 + ℓ)` yields `\bar{b}_{lit} = 95 / 14`, whereas the
exact continuous post-liquidation debt `(contPostPosition pos pool params.ℓ 15).b` equals
`10 / 7`. -/
theorem erratum6_algo1_step5_debt_update :
    let pos : LendingPosition := ⟨128 / 5, 55, 1 / 5⟩
    let pool : CpmmPool := ⟨10, 100, 1 / 10⟩
    let params : LiquidationParams := ⟨1 / 3, 1, 1 / 2⟩
    pos.Valid ∧ pool.Valid ∧ params.Valid ∧
      healthFactor pos pool < params.CF ∧
      pool.γ < feeThreshold params.ℓ ∧
      closingFactorCap pos pool params = ↑(15 : ℝ) ∧
      (15 : WithTop ℝ) <
        minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) ∧
      pos.b - pool.swapOutA (15 * (1 + params.ℓ)) / (1 + params.ℓ) = 95 / 14 ∧
      (contPostPosition pos pool params.ℓ 15).b = 10 / 7 ∧
      (95 : ℝ) / 14 ≠ 10 / 7 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LendingPosition.valid_iff]; norm_num
  · rw [CpmmPool.valid_iff]; norm_num
  · rw [LiquidationParams.valid_iff]; norm_num
  · rw [healthFactor_def]; norm_num
  · rw [feeThreshold_def]; norm_num
  · rw [closingFactorCap_def, cfDiscriminant_def, cfGamma_def, cfLambda_def]; norm_num
    have hD1 : Real.sqrt 3655744 = 1912 := by
      rw [show (3655744 : ℝ) = 1912 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have hD2 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [hD1, hD2]; norm_num
  · rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def]; norm_num
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  · rw [CpmmPool.swapOutA_def]; norm_num
  · rw [contPostPosition_def, contDebtRepaid_def]; norm_num
  · norm_num

/-! ### Additional Analytical Regime Theorems for Examples 1–4 -/

/-- Upper bound on single-step profit proportional to `B / A` and step size `x`. -/
private lemma singleStepProfit_le_spotPrice_mul {pool : CpmmPool} (hpool : pool.Valid)
    {ℓ x : ℝ} (hℓ : 0 ≤ ℓ) (hprof : 1 ≤ (1 - pool.γ) * (1 + ℓ)) (hx : 0 ≤ x) :
    singleStepProfit pool ℓ x ≤ (pool.B / pool.A) * ((1 - pool.γ) * (1 + ℓ) - 1) * x := by
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hfac : 0 ≤ (1 - pool.γ) * (1 + ℓ) - 1 := sub_nonneg.mpr hprof
  have hden : 0 < pool.A + x * (1 - pool.γ) * (1 + ℓ) := by positivity
  calc
    singleStepProfit pool ℓ x ≤ contLiqProfit pool ℓ x :=
      singleStepProfit_le_contLiqProfit hpool hℓ hx
    _ = pool.B * ((1 - pool.γ) * (1 + ℓ) - 1) * x /
          (pool.A + x * (1 - pool.γ) * (1 + ℓ)) := contLiqProfit_def pool ℓ x
    _ ≤ pool.B * ((1 - pool.γ) * (1 + ℓ) - 1) * x / pool.A := by gcongr; nlinarith
    _ = (pool.B / pool.A) * ((1 - pool.γ) * (1 + ℓ) - 1) * x := by ring

/-- **Example 1 (Section 3.2, Figure 3, `arxiv.tex:384`)**: At pool depth `s = 1`
(`A₀ = 1000`, `B₀ = 2000000`, `γ = 0.3%`), strategy `(1, κ)` (`CF = 1`, `κ = 0.5`) yields
strictly lower liquidation profit than strategy `(CF, 1)` (`CF = 0.95`, `κ = 1`), i.e.,
`L(1, κ) < L(CF, 1)`. -/
theorem ex1_deep_pool_prefers_CF_one :
    algoProfit ex1Pos (ex1Pool 1) { ex1Params with CF := 1 } <
      algoProfit ex1Pos (ex1Pool 1) { ex1Params with κ := 1 } := by
  have hpool1 : (ex1Pool 1).Valid := (ex1_eligible zero_lt_one).1
  have hpos1 : ex1Pos.Valid := (ex1_eligible zero_lt_one).2.1
  have hpar_lhs : ({ ex1Params with CF := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex1Params]; norm_num
  have hpar_rhs : ({ ex1Params with κ := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex1Params]; norm_num
  have hlhs : algoProfit ex1Pos (ex1Pool 1) { ex1Params with CF := 1 } < 400 := by
    rw [algoProfit_def]; split_ifs with hcond
    · norm_num
    · dsimp only
      have hxb : fullDebtCapLiteral ex1Pos (ex1Pool 1) { ex1Params with CF := 1 } =
          ↑(20000000 / 3979063 : ℝ) := by
        rw [fullDebtCapLiteral_def, debtCapLiteral_def, ex1Pos, ex1Pool, ex1Params]; norm_num
      have hxc : collateralCap ex1Pos { ex1Params with CF := 1 } = 627 / 119 := by
        rw [collateralCap_def, ex1Pos, ex1Params]; norm_num
      set r := (cfLambda ex1Pos (ex1Pool 1) { ex1Params with CF := 1 } +
          Real.sqrt (cfDiscriminant ex1Pos (ex1Pool 1) { ex1Params with CF := 1 })) /
        (2 * ({ ex1Params with CF := 1 }).CF *
          cfGamma ex1Pos (ex1Pool 1) { ex1Params with CF := 1 })
      have hr_gt : 29 / 10 < r := by
        dsimp only [r]
        rw [cfDiscriminant_def, cfLambda_def, cfGamma_def, ex1Pos, ex1Pool, ex1Params]
        norm_num; rw [lt_div_iff₀ (by norm_num), ← sub_lt_iff_lt_add']
        exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hr_lt : r < 3 := by
        dsimp only [r]
        rw [cfDiscriminant_def, cfLambda_def, cfGamma_def, ex1Pos, ex1Pool, ex1Params]
        norm_num; rw [div_lt_iff₀ (by norm_num), ← lt_sub_iff_add_lt']
        exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hcf : closingFactorCap ex1Pos (ex1Pool 1) { ex1Params with CF := 1 } = ↑r := by
        rw [closingFactorCap_def]; dsimp only [r]
        rw [ite_eq_right_iff.mpr (by
          rw [cfDiscriminant_def, cfLambda_def, cfGamma_def, ex1Pos, ex1Pool, ex1Params]
          norm_num)]
      rw [hcf, hxc, hxb, minRealWithTop_coe, min_eq_right (by norm_num)]
      simp only [WithTop.map_coe]
      rw [minRealWithTop_coe, max_eq_right (by linarith), min_eq_right (by linarith),
        ite_eq_left_iff.mpr (by intro h; exfalso; apply h; linarith)]
      have hp1 : contLiqProfit (ex1Pool 1) ({ ex1Params with CF := 1 }).ℓ r ≤ 281 := by
        have hm := contLiqProfit_mono (ℓ := ({ ex1Params with CF := 1 }).ℓ) hpool1
          (by rw [ex1Params]; norm_num) (by rw [ex1Pool, ex1Params]; norm_num)
          (by linarith) hr_lt.le
        have h3 : contLiqProfit (ex1Pool 1) ({ ex1Params with CF := 1 }).ℓ 3 ≤ 281 := by
          rw [contLiqProfit_def, ex1Pool, ex1Params]; norm_num
        linarith
      set poolBar := contPostPool (ex1Pool 1) ({ ex1Params with CF := 1 }).ℓ r
      set posBar := contPostPosition ex1Pos (ex1Pool 1) ({ ex1Params with CF := 1 }).ℓ r
      have hpoolBar : poolBar.Valid :=
        CpmmPool.swapA_valid hpool1 (by rw [ex1Params]; dsimp; linarith)
      have hA_gt : 1000 < poolBar.A := by
        dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_A, ex1Pool, ex1Params]
        dsimp; linarith
      have hA_lt : poolBar.A < 1004 := by
        dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_A, ex1Pool, ex1Params]
        dsimp; linarith
      have hB_gt : 1990000 < poolBar.B := by
        dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_B, ex1Pool, ex1Params]
        dsimp; rw [lt_div_iff₀ (by linarith)]; linarith
      have hB_lt : poolBar.B < 2000000 := by
        dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_B, ex1Pool, ex1Params]
        dsimp; rw [div_lt_iff₀ (by linarith)]; linarith
      have hb_lt : posBar.b < 4224 := by
        dsimp only [posBar]
        rw [contPostPosition_def, contDebtRepaid_def, ex1Pos, ex1Pool, ex1Params]; dsimp
        have hq : 5776 < 2000000 * r / (1000 + r * (1 - 3 / 1000) * (1 + 5 / 100)) := by
          rw [lt_div_iff₀ (by linarith)]; linarith
        linarith
      have hb_pos : 0 < posBar.b := by
        dsimp only [posBar]
        rw [contPostPosition_def, contDebtRepaid_def, ex1Pos, ex1Pool, ex1Params]; dsimp
        have hq : 2000000 * r / (1000 + r * (1 - 3 / 1000) * (1 + 5 / 100)) < 6000 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
      set xlast := max 0 (minRealWithTop
        (min (627 / 119 - r) (optimalTerminalStep poolBar ({ ex1Params with CF := 1 }).ℓ))
        (debtCapLiteral posBar poolBar { ex1Params with CF := 1 }))
      have hxkb_lt : debtCapLiteral posBar poolBar { ex1Params with CF := 1 } < ↑(11 / 10 : ℝ) := by
        rw [debtCapLiteral_def]; dsimp only
        have hγb : poolBar.γ = 3 / 1000 := rfl
        have hℓb : ({ ex1Params with CF := 1 } : LiquidationParams).ℓ = 5 / 100 := rfl
        have hκb : ({ ex1Params with CF := 1 } : LiquidationParams).κ = 50 / 100 := rfl
        rw [hγb, hℓb, hκb, ite_eq_right_iff.mpr (by intro h; linarith),
          WithTop.coe_lt_coe, div_lt_iff₀ (by linarith)]; nlinarith
      have hxl_le : xlast ≤ 11 / 10 := by
        rw [max_le_iff]; refine ⟨by norm_num, ?_⟩
        exact WithTop.coe_le_coe.mp ((coe_minRealWithTop_le_right _ _).trans hxkb_lt.le)
      have hp2 := singleStepProfit_le_spotPrice_mul (ℓ := ({ ex1Params with CF := 1 }).ℓ)
        (x := xlast) hpoolBar (by rw [ex1Params]; norm_num)
        (by have : poolBar.γ = 3 / 1000 := rfl; rw [this, ex1Params]; norm_num) (le_max_left 0 _)
      have hγb : poolBar.γ = 3 / 1000 := rfl
      have hℓb : ({ ex1Params with CF := 1 } : LiquidationParams).ℓ = 5 / 100 := rfl
      rw [hγb, hℓb] at hp2
      have hsp : poolBar.B / poolBar.A ≤ 2000 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hp2' : singleStepProfit poolBar ({ ex1Params with CF := 1 }).ℓ xlast ≤
          2000 * ((1 - 3 / 1000) * (1 + 5 / 100) - 1) * (11 / 10) := by
        have hfac : 0 ≤ (1 - 3 / 1000 : ℝ) * (1 + 5 / 100) - 1 := by norm_num
        have hle1 : poolBar.B / poolBar.A * ((1 - 3 / 1000) * (1 + 5 / 100) - 1) * xlast ≤
            2000 * ((1 - 3 / 1000) * (1 + 5 / 100) - 1) * (11 / 10) := by
          have h0 : 0 ≤ xlast := le_max_left 0 _; nlinarith
        rw [hℓb]; exact hp2.trans hle1
      change contLiqProfit (ex1Pool 1) ({ ex1Params with CF := 1 }).ℓ r +
        singleStepProfit poolBar ({ ex1Params with CF := 1 }).ℓ xlast < 400
      linarith
  have hrhs : 420 < algoProfit ex1Pos (ex1Pool 1) { ex1Params with κ := 1 } := by
    set r := (cfLambda ex1Pos (ex1Pool 1) { ex1Params with κ := 1 } +
        Real.sqrt (cfDiscriminant ex1Pos (ex1Pool 1) { ex1Params with κ := 1 })) /
      (2 * ({ ex1Params with κ := 1 }).CF * cfGamma ex1Pos (ex1Pool 1) { ex1Params with κ := 1 })
    have hr_gt : 9 / 10 < r := by
      dsimp only [r]; rw [cfDiscriminant_def, cfLambda_def, cfGamma_def, ex1Pos, ex1Pool, ex1Params]
      norm_num; rw [lt_div_iff₀ (by norm_num), ← sub_lt_iff_lt_add']
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hr_lt : r < 1 := by
      dsimp only [r]; rw [cfDiscriminant_def, cfLambda_def, cfGamma_def, ex1Pos, ex1Pool, ex1Params]
      norm_num; rw [div_lt_iff₀ (by norm_num), ← lt_sub_iff_add_lt']
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hcf : closingFactorCap ex1Pos (ex1Pool 1) { ex1Params with κ := 1 } = ↑r := by
      rw [closingFactorCap_def]; dsimp only [r]
      rw [ite_eq_right_iff.mpr (by
        rw [cfDiscriminant_def, cfLambda_def, cfGamma_def, ex1Pos, ex1Pool, ex1Params]; norm_num)]
    have hxb : fullDebtCapLiteral ex1Pos (ex1Pool 1) { ex1Params with κ := 1 } =
        ↑(20000000 / 3979063 : ℝ) := by
      rw [fullDebtCapLiteral_def, debtCapLiteral_def, ex1Pos, ex1Pool, ex1Params]; norm_num
    have hxc : collateralCap ex1Pos { ex1Params with κ := 1 } = 627 / 119 := by
      rw [collateralCap_def, ex1Pos, ex1Params]; norm_num
    have hst1_eq : stageOneCap ex1Pos (ex1Pool 1) { ex1Params with κ := 1 } = r := by
      rw [stageOneCap_def, hcf, hxc, hxb, minRealWithTop_coe, min_eq_right (by norm_num)]
      simp only [WithTop.map_coe]
      rw [minRealWithTop_coe, max_eq_right (by linarith), min_eq_right (by linarith)]
    set poolBar := contPostPool (ex1Pool 1) ({ ex1Params with κ := 1 }).ℓ r
    set posBar := contPostPosition ex1Pos (ex1Pool 1) ({ ex1Params with κ := 1 }).ℓ r
    have hA_gt : 1000 < poolBar.A := by
      dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_A, ex1Pool, ex1Params]
      dsimp; linarith
    have hA_lt : poolBar.A < 1002 := by
      dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_A, ex1Pool, ex1Params]
      dsimp; linarith
    have hB_gt : 1996000 < poolBar.B := by
      dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_B, ex1Pool, ex1Params]
      dsimp; rw [lt_div_iff₀ (by linarith)]; linarith
    have hB_lt : poolBar.B < 2000000 := by
      dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_B, ex1Pool, ex1Params]
      dsimp; rw [div_lt_iff₀ (by linarith)]; linarith
    have hb_gt : 8000 < posBar.b := by
      dsimp only [posBar]; rw [contPostPosition_def, contDebtRepaid_def, ex1Pos, ex1Pool, ex1Params]
      dsimp; have hq : 2000000 * r / (1000 + r * (1 - 3 / 1000) * (1 + 5 / 100)) < 2000 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    have hst2_ge : 4 ≤ stageTwoCap ex1Pos (ex1Pool 1) { ex1Params with κ := 1 } := by
      rw [stageTwoCap_def, hcf]; dsimp only
      rw [hxc, hxb, minRealWithTop_coe, min_eq_right (by norm_num), max_eq_right (by linarith),
        ite_eq_left_iff.mpr (by intro h; exfalso; apply h; linarith)]
      refine le_max_of_le_right ?_
      have hxstar : 4 ≤ optimalTerminalStep poolBar ({ ex1Params with κ := 1 }).ℓ := by
        rw [optimalTerminalStep_def]; have hγb : poolBar.γ = 3 / 1000 := rfl
        have hℓb : ({ ex1Params with κ := 1 } : LiquidationParams).ℓ = 5 / 100 := rfl
        rw [hγb, hℓb, le_div_iff₀ (by norm_num)]
        have hsr : 102 / 100 < Real.sqrt ((1 - 3 / 1000) * (1 + 5 / 100)) :=
          (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        nlinarith
      cases hxkb : debtCapLiteral posBar poolBar { ex1Params with κ := 1 } with
      | top => rw [minRealWithTop_top, le_min_iff]; exact ⟨by linarith, hxstar⟩
      | coe k =>
        rw [minRealWithTop_coe, le_min_iff, le_min_iff]
        rw [debtCapLiteral_def] at hxkb; dsimp only at hxkb
        have hγb : poolBar.γ = 3 / 1000 := rfl
        have hℓb : ({ ex1Params with κ := 1 } : LiquidationParams).ℓ = 5 / 100 := rfl
        rw [hγb, hℓb] at hxkb; split_ifs at hxkb with hd
        · exact absurd hxkb WithTop.top_ne_coe
        · rw [WithTop.coe_inj] at hxkb; push Not at hd
          refine ⟨⟨by linarith, hxstar⟩, ?_⟩; rw [← hxkb, le_div_iff₀ hd]; nlinarith
    have hmem : (9 / 10, 4) ∈ admissibleStrategyPairs ex1Pos (ex1Pool 1)
        { ex1Params with κ := 1 } := ⟨by norm_num, by rw [hst1_eq]; linarith, by norm_num, hst2_ge⟩
    have hdom := twoStageObjective_le_algoProfit ex1Pos hpool1 hpar_rhs
      (by have h := (ex1_eligible zero_lt_one).2.2.2.1; dsimp [ex1Params] at h ⊢; linarith)
      (by have h := (ex1_eligible zero_lt_one).2.2.2.2; dsimp [ex1Params] at h ⊢; linarith) hmem
    rw [twoStageObjective_def, hcf] at hdom; dsimp only at hdom
    rw [max_eq_right (by linarith)] at hdom
    have hp1_gt : 84 < contLiqProfit (ex1Pool 1) ({ ex1Params with κ := 1 }).ℓ (9 / 10) := by
      rw [contLiqProfit_def, ex1Pool, ex1Params]; norm_num
    have hp4 : 337 < singleStepProfit poolBar ({ ex1Params with κ := 1 }).ℓ 4 := by
      rw [singleStepProfit_eq]; have hγb : poolBar.γ = 3 / 1000 := rfl
      have hℓb : ({ ex1Params with κ := 1 } : LiquidationParams).ℓ = 5 / 100 := rfl
      rw [hγb, hℓb]
      have hden : 0 < poolBar.A + 4 * (1 + 5 / 100) * (1 - 3 / 1000) := by linarith
      have hApos : 0 < poolBar.A := by linarith
      field_simp; nlinarith
    linarith
  linarith

/-- When `collateralCap` is bounded above by both `fullDebtCapLiteral` and `closingFactorCap`,
`stageOneCap` equals `collateralCap`. -/
private lemma stageOneCap_eq_collateralCap_of_le {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams}
    (hxb : (collateralCap pos params : WithTop ℝ) ≤ fullDebtCapLiteral pos pool params)
    (hcf : (collateralCap pos params : WithTop ℝ) < closingFactorCap pos pool params) :
    stageOneCap pos pool params = collateralCap pos params := by
  rw [stageOneCap_def]
  have hmin1 : minRealWithTop (collateralCap pos params) (fullDebtCapLiteral pos pool params) =
      collateralCap pos params := by
    cases h : fullDebtCapLiteral pos pool params with
    | top => rfl
    | coe b => rw [h, WithTop.coe_le_coe] at hxb; exact min_eq_left hxb
  rw [hmin1]
  cases hc : closingFactorCap pos pool params with
  | top => rfl
  | coe r =>
    rw [hc, WithTop.coe_lt_coe] at hcf; simp only [WithTop.map_coe]
    rw [minRealWithTop_coe, min_eq_left (le_max_of_le_right hcf.le)]

/-- When `0 < collateralCap` and `closingFactorCap < collateralCap`,
`stageOneCap < collateralCap`. -/
private lemma stageOneCap_lt_collateralCap_of_cf_lt {pos : LendingPosition} {pool : CpmmPool}
    {params : LiquidationParams} (hxc : 0 < collateralCap pos params)
    (hcf : closingFactorCap pos pool params < (collateralCap pos params : WithTop ℝ)) :
    stageOneCap pos pool params < collateralCap pos params := by
  rw [stageOneCap_def]
  cases hc : closingFactorCap pos pool params with
  | top => rw [hc] at hcf; exact absurd hcf (not_lt_of_ge le_top)
  | coe r =>
    rw [hc, WithTop.coe_lt_coe] at hcf; simp only [WithTop.map_coe]
    rw [minRealWithTop_coe]; exact min_lt_of_right_lt (max_lt hxc hcf)

/-- **Example 2 (Section 3.2, Figure 4, `arxiv.tex:402`)**: On the frictionless
constant-liquidity CPMM `ex2Pool p` (`K = 2 * 10^9`, `γ = 0`):
1. In the representative `HF = 50%` (`1 / 2`) setting under `ex2Params`, `collateralCap` strictly
   precedes `closingFactorCap` and binds `stageOneCap` (`stageOneCap = collateralCap`) both at
   low price `p = 100` (`A₀ = √(2e7)`, `B₀ = √(2e11)`) and at `p = 2000` (`A₀ = 1000`, `B₀ = 2e6`).
2. Under the `(1, κ)` strategy `{ ex2Params with CF := 1 }` at `HF = 90%` (`9 / 10`), at low price
   `p = 10` the collateral cap binds (`stageOneCap = collateralCap`), whereas at high price
   `p = 2000` `closingFactorCap` is finite and strictly less than `collateralCap`
   (`stageOneCap < collateralCap`). -/
theorem ex2_xc_vs_xcf_regimes :
    (collateralCap (ex2Pos (1 / 2) 100) ex2Params : WithTop ℝ) <
      closingFactorCap (ex2Pos (1 / 2) 100) (ex2Pool 100) ex2Params ∧
    stageOneCap (ex2Pos (1 / 2) 100) (ex2Pool 100) ex2Params =
      collateralCap (ex2Pos (1 / 2) 100) ex2Params ∧
    stageOneCap (ex2Pos (9 / 10) 10) (ex2Pool 10) { ex2Params with CF := 1 } =
      collateralCap (ex2Pos (9 / 10) 10) { ex2Params with CF := 1 } ∧
    closingFactorCap (ex2Pos (9 / 10) 2000) (ex2Pool 2000) { ex2Params with CF := 1 } <
      (collateralCap (ex2Pos (9 / 10) 2000) { ex2Params with CF := 1 } : WithTop ℝ) ∧
    stageOneCap (ex2Pos (9 / 10) 2000) (ex2Pool 2000) { ex2Params with CF := 1 } <
      collateralCap (ex2Pos (9 / 10) 2000) { ex2Params with CF := 1 } := by
  have h2000_A : Real.sqrt (2e9 / 2000) = 1000 := by
    rw [show (2e9 : ℝ) / 2000 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2000_B : Real.sqrt (2e9 * 2000) = 2000000 := by
    rw [show (2e9 : ℝ) * 2000 = 2000000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpool2000 : ex2Pool 2000 = ⟨1000, 2000000, 0⟩ := by rw [ex2Pool, h2000_A, h2000_B]
  have h100_A_gt : 4400 < (ex2Pool 100).A := by
    rw [ex2Pool]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h100_A_lt : (ex2Pool 100).A < 4500 := by
    rw [ex2Pool]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h100_B : (ex2Pool 100).B = 100 * (ex2Pool 100).A := by
    rw [ex2Pool, show (2e9 : ℝ) * 100 = 100 ^ 2 * (2e9 / 100) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h100_γ : (ex2Pool 100).γ = 0 := rfl
  have h100_xcf : (collateralCap (ex2Pos (1 / 2) 100) ex2Params : WithTop ℝ) <
      closingFactorCap (ex2Pos (1 / 2) 100) (ex2Pool 100) ex2Params := by
    refine lt_closingFactorCap_of_quad_neg (by rw [ex2Params]; norm_num) ?_ ?_
    · rw [cfGamma_def, ex2Pos, ex2Params, h100_γ, h100_B]; dsimp; linarith
    · rw [collateralCap_def, ex2Pos, ex2Params, h100_γ, h100_B]; dsimp
      have hApos : 0 < (ex2Pool 100).A := by linarith
      field_simp; nlinarith
  have h100_st1 := stageOneCap_eq_collateralCap_of_le (by
      rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def, ex2Pos, ex2Params,
        h100_γ, h100_B]
      dsimp; rw [ite_eq_right_iff.mpr (by intro h; linarith), WithTop.coe_le_coe]
      have hApos : 0 < (ex2Pool 100).A := by linarith
      field_simp; rw [one_le_div (by linarith)]; linarith) h100_xcf
  have h10_A_gt : 14000 < (ex2Pool 10).A := by
    rw [ex2Pool]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h10_A_lt : (ex2Pool 10).A < 15000 := by
    rw [ex2Pool]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h10_B : (ex2Pool 10).B = 10 * (ex2Pool 10).A := by
    rw [ex2Pool, show (2e9 : ℝ) * 10 = 10 ^ 2 * (2e9 / 10) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h10_γ : (ex2Pool 10).γ = 0 := rfl
  have h10_xcf : (collateralCap (ex2Pos (9 / 10) 10) { ex2Params with CF := 1 } : WithTop ℝ) <
      closingFactorCap (ex2Pos (9 / 10) 10) (ex2Pool 10) { ex2Params with CF := 1 } := by
    refine lt_closingFactorCap_of_quad_neg (by norm_num) ?_ ?_
    · rw [cfGamma_def, ex2Pos, ex2Params, h10_γ, h10_B]; dsimp; linarith
    · rw [collateralCap_def, ex2Pos, ex2Params, h10_γ, h10_B]; dsimp
      have hApos : 0 < (ex2Pool 10).A := by linarith
      field_simp; nlinarith
  have h10_st1 := stageOneCap_eq_collateralCap_of_le (by
      rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def, ex2Pos, ex2Params,
        h10_γ, h10_B]
      dsimp; rw [ite_eq_right_iff.mpr (by intro h; linarith), WithTop.coe_le_coe]
      have hApos : 0 < (ex2Pool 10).A := by linarith
      field_simp; rw [le_div_iff₀ (by linarith)]; linarith) h10_xcf
  have h2000_90_xcf :
      closingFactorCap (ex2Pos (9 / 10) 2000) (ex2Pool 2000) { ex2Params with CF := 1 } <
        (collateralCap (ex2Pos (9 / 10) 2000) { ex2Params with CF := 1 } : WithTop ℝ) := by
    rw [closingFactorCap_def, cfDiscriminant_def, cfGamma_def, cfLambda_def,
      collateralCap_def, ex2Pos, hpool2000, ex2Params]; norm_num
    rw [div_lt_iff₀ (by norm_num), ← lt_sub_iff_add_lt']
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2000_90_st1 := stageOneCap_lt_collateralCap_of_cf_lt
    (by rw [collateralCap_def, ex2Pos, hpool2000, ex2Params]; norm_num) h2000_90_xcf
  exact ⟨h100_xcf, h100_st1, h10_st1, h2000_90_xcf, h2000_90_st1⟩

/-- Helper for Example 3 at `p = 1600`: collateral cap binds and `454 < algoProfit < 458`. -/
private lemma ex3_at_1600 :
    let params := { ex2Params with CF := 1 }
    healthFactor ex3Pos (ex2Pool 1600) = 102 / 125 ∧
    stageOneCap ex3Pos (ex2Pool 1600) params = collateralCap ex3Pos params ∧
    454 < algoProfit ex3Pos (ex2Pool 1600) params ∧
    algoProfit ex3Pos (ex2Pool 1600) params < 458 := by
  have hpos3 : ex3Pos.Valid := by rw [LendingPosition.valid_iff, ex3Pos]; norm_num
  have hpar1 : ({ ex2Params with CF := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex2Params]; norm_num
  have h16_A0 : 1118 < (ex2Pool 1600).A := by
    rw [ex2Pool]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h16_A1 : (ex2Pool 1600).A < 1119 := by
    rw [ex2Pool]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h16_B : (ex2Pool 1600).B = 1600 * (ex2Pool 1600).A := by
    rw [ex2Pool, show (2e9 : ℝ) * 1600 = 1600 ^ 2 * (2e9 / 1600) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h16_γ : (ex2Pool 1600).γ = 0 := rfl
  have h16_pool : (ex2Pool 1600).Valid := by
    rw [CpmmPool.valid_iff, h16_γ, h16_B]
    exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  have h16_hf : healthFactor ex3Pos (ex2Pool 1600) = 102 / 125 := by
    rw [healthFactor_def, ex3Pos, h16_B]; have hA0 : (ex2Pool 1600).A ≠ 0 := by linarith
    field_simp [hA0]; norm_num
  have h16_xcf : (collateralCap ex3Pos { ex2Params with CF := 1 } : WithTop ℝ) <
      closingFactorCap ex3Pos (ex2Pool 1600) { ex2Params with CF := 1 } := by
    refine lt_closingFactorCap_of_quad_neg (by norm_num) ?_ ?_
    · rw [cfGamma_def, ex3Pos, ex2Params, h16_γ, h16_B]; dsimp; linarith
    · rw [collateralCap_def, ex3Pos, ex2Params, h16_γ, h16_B]; dsimp; nlinarith
  have h16_st1 := stageOneCap_eq_collateralCap_of_le (by
      rw [collateralCap_def, fullDebtCapLiteral_def, debtCapLiteral_def, ex3Pos, ex2Params,
        h16_γ, h16_B]
      dsimp; have hden : 0 < 1600 * (ex2Pool 1600).A - 1 * 10000 * (1 - 0) * (1 + 5 / 100) := by
        linarith
      rw [ite_eq_right_iff.mpr (by intro h; linarith), WithTop.coe_le_coe,
        div_le_div_iff₀ (by positivity) hden]; nlinarith) h16_xcf
  have h16_gt : 454 < algoProfit ex3Pos (ex2Pool 1600) { ex2Params with CF := 1 } := by
    have hmem : (40 / 7, 0) ∈ admissibleStrategyPairs ex3Pos (ex2Pool 1600)
        { ex2Params with CF := 1 } := by
      refine ⟨by norm_num, ?_, le_refl 0, stageTwoCap_nonneg _ _ _⟩
      rw [h16_st1, collateralCap_def, ex3Pos, ex2Params]; norm_num
    have hdom := twoStageObjective_le_algoProfit ex3Pos h16_pool hpar1
      (by rw [h16_hf, ex2Params]; norm_num) (by rw [h16_γ, ex2Params, feeThreshold_def]; norm_num)
      hmem
    rw [twoStageObjective_def] at hdom; dsimp only at hdom
    rw [singleStepProfit_zero, add_zero] at hdom
    have h454 : 454 < contLiqProfit (ex2Pool 1600) ({ ex2Params with CF := 1 }).ℓ (40 / 7) := by
      rw [contLiqProfit_def, h16_γ, ex2Params, h16_B]; dsimp
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have h16_lt : algoProfit ex3Pos (ex2Pool 1600) { ex2Params with CF := 1 } < 458 := by
    have hb := algoProfit_le_collateralCap_bound hpos3 h16_pool hpar1
      (by rw [h16_γ, ex2Params]; norm_num)
    rw [h16_γ, h16_B] at hb; simp only [ex3Pos, ex2Params] at hb ⊢
    have hA0 : (ex2Pool 1600).A ≠ 0 := by linarith
    field_simp [hA0] at hb; linarith
  exact ⟨h16_hf, h16_st1, h16_gt, h16_lt⟩

/-- Helper for Example 3 at `p = 1770`: `closingFactorCap` binds and `460 < algoProfit`. -/
private lemma ex3_at_1770 :
    let params := { ex2Params with CF := 1 }
    healthFactor ex3Pos (ex2Pool 1770) = 9027 / 10000 ∧
    closingFactorCap ex3Pos (ex2Pool 1770) params < (collateralCap ex3Pos params : WithTop ℝ) ∧
    stageOneCap ex3Pos (ex2Pool 1770) params < collateralCap ex3Pos params ∧
    460 < algoProfit ex3Pos (ex2Pool 1770) params := by
  have hpar1 : ({ ex2Params with CF := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex2Params]; norm_num
  have hA0 : 1062 < (ex2Pool 1770).A := by
    rw [ex2Pool]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hA1 : (ex2Pool 1770).A < 1063 := by
    rw [ex2Pool]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hB : (ex2Pool 1770).B = 1770 * (ex2Pool 1770).A := by
    rw [ex2Pool, show (2e9 : ℝ) * 1770 = 1770 ^ 2 * (2e9 / 1770) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hγ : (ex2Pool 1770).γ = 0 := rfl
  have hpool : (ex2Pool 1770).Valid := by
    rw [CpmmPool.valid_iff, hγ, hB]; exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  have hhf : healthFactor ex3Pos (ex2Pool 1770) = 9027 / 10000 := by
    rw [healthFactor_def, ex3Pos, hB]; have hne : (ex2Pool 1770).A ≠ 0 := by linarith
    field_simp [hne]; norm_num
  have hΓ : 0 < cfGamma ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 } := by
    rw [cfGamma_def, ex3Pos, ex2Params, hγ, hB]; dsimp; linarith
  have hc0 : 0 < ({ ex2Params with CF := 1 }).CF * ex3Pos.b * (ex2Pool 1770).A ^ 2 -
      ex3Pos.θ * (ex2Pool 1770).B * (ex2Pool 1770).A * ex3Pos.c := by
    rw [ex3Pos, ex2Params, hB]; dsimp; nlinarith
  have hxcf_lt : closingFactorCap ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 } <
      (collateralCap ex3Pos { ex2Params with CF := 1 } : WithTop ℝ) := by
    refine closingFactorCap_lt_of_quad_pos (by norm_num) hΓ hc0
      (by rw [collateralCap_def, ex3Pos, ex2Params]; norm_num) ?_
    rw [collateralCap_def, ex3Pos, ex2Params, hγ, hB]; dsimp; nlinarith
  have hxcf_gt : ((53 / 10 : ℝ) : WithTop ℝ) <
      closingFactorCap ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 } := by
    refine lt_closingFactorCap_of_quad_neg (by norm_num) hΓ ?_
    rw [ex3Pos, ex2Params, hγ, hB]; dsimp; nlinarith
  have hst1_lt := stageOneCap_lt_collateralCap_of_cf_lt
    (by rw [collateralCap_def, ex3Pos, ex2Params]; norm_num) hxcf_lt
  have hgt : 460 < algoProfit ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 } := by
    have hle_st1 : 53 / 10 ≤ stageOneCap ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 } := by
      rw [stageOneCap_def]
      have hmin1 : 53 / 10 ≤ minRealWithTop (collateralCap ex3Pos { ex2Params with CF := 1 })
          (fullDebtCapLiteral ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 }) := by
        cases hxb : fullDebtCapLiteral ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 } with
        | top => rw [minRealWithTop_top, collateralCap_def, ex3Pos, ex2Params]; norm_num
        | coe b =>
          rw [minRealWithTop_coe, le_min_iff, collateralCap_def, ex3Pos, ex2Params]
          refine ⟨by norm_num, ?_⟩
          rw [fullDebtCapLiteral_def, debtCapLiteral_def, ex3Pos, ex2Params, hγ, hB] at hxb
          dsimp at hxb
          have hden : 0 < 1770 * (ex2Pool 1770).A - 1 * 10000 * (1 - 0) * (1 + 5 / 100) := by
            linarith
          rw [ite_eq_right_iff.mpr (by intro h; linarith), WithTop.coe_inj] at hxb
          rw [← hxb, le_div_iff₀ hden]; nlinarith
      cases hcf : closingFactorCap ex3Pos (ex2Pool 1770) { ex2Params with CF := 1 } with
      | top => rw [WithTop.map_top, minRealWithTop_top]; exact hmin1
      | coe r =>
        rw [hcf, WithTop.coe_lt_coe] at hxcf_gt; simp only [WithTop.map_coe]
        rw [minRealWithTop_coe, le_min_iff]; exact ⟨hmin1, le_max_of_le_right hxcf_gt.le⟩
    have hmem : (53 / 10, 0) ∈ admissibleStrategyPairs ex3Pos (ex2Pool 1770)
        { ex2Params with CF := 1 } := ⟨by norm_num, hle_st1, le_refl 0, stageTwoCap_nonneg _ _ _⟩
    have hdom := twoStageObjective_le_algoProfit ex3Pos hpool hpar1
      (by rw [hhf, ex2Params]; norm_num) (by rw [hγ, ex2Params, feeThreshold_def]; norm_num) hmem
    rw [twoStageObjective_def] at hdom; dsimp only at hdom
    rw [singleStepProfit_zero, add_zero] at hdom
    have h460 : 460 < contLiqProfit (ex2Pool 1770) ({ ex2Params with CF := 1 }).ℓ (53 / 10) := by
      rw [contLiqProfit_def, hγ, ex2Params, hB]; dsimp; rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  exact ⟨hhf, hxcf_lt, hst1_lt, hgt⟩

/-- Helper for Example 3 at `p = 1955`: `closingFactorCap` binds and `algoProfit < 320`. -/
private lemma ex3_at_1955 :
    let params := { ex2Params with CF := 1 }
    healthFactor ex3Pos (ex2Pool 1955) = 19941 / 20000 ∧
    stageOneCap ex3Pos (ex2Pool 1955) params < collateralCap ex3Pos params ∧
    algoProfit ex3Pos (ex2Pool 1955) params < 320 := by
  have hpos3 : ex3Pos.Valid := by rw [LendingPosition.valid_iff, ex3Pos]; norm_num
  have hpar1 : ({ ex2Params with CF := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex2Params]; norm_num
  have h55_A0 : 1011 < (ex2Pool 1955).A := by
    rw [ex2Pool]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h55_A1 : (ex2Pool 1955).A < 1012 := by
    rw [ex2Pool]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h55_B : (ex2Pool 1955).B = 1955 * (ex2Pool 1955).A := by
    rw [ex2Pool, show (2e9 : ℝ) * 1955 = 1955 ^ 2 * (2e9 / 1955) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h55_γ : (ex2Pool 1955).γ = 0 := rfl
  have h55_pool : (ex2Pool 1955).Valid := by
    rw [CpmmPool.valid_iff, h55_γ, h55_B]
    exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  have h55_hf : healthFactor ex3Pos (ex2Pool 1955) = 19941 / 20000 := by
    rw [healthFactor_def, ex3Pos, h55_B]; have hA0 : (ex2Pool 1955).A ≠ 0 := by linarith
    field_simp [hA0]; norm_num
  have h55_Γ : 0 < cfGamma ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 } := by
    rw [cfGamma_def, ex3Pos, ex2Params, h55_γ, h55_B]; dsimp; linarith
  have h55_c0 : 0 < ({ ex2Params with CF := 1 }).CF * ex3Pos.b * (ex2Pool 1955).A ^ 2 -
      ex3Pos.θ * (ex2Pool 1955).B * (ex2Pool 1955).A * ex3Pos.c := by
    rw [ex3Pos, ex2Params, h55_B]; dsimp; nlinarith
  have h55_cf_lt : closingFactorCap ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 } <
      ((1 / 5 : ℝ) : WithTop ℝ) := by
    refine closingFactorCap_lt_of_quad_pos (by norm_num) h55_Γ h55_c0 (by norm_num) ?_
    rw [ex3Pos, ex2Params, h55_γ, h55_B]; dsimp; nlinarith
  cases h55_cf : closingFactorCap ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 } with
  | top => rw [h55_cf] at h55_cf_lt; exact absurd h55_cf_lt (not_lt_of_ge le_top)
  | coe r55 =>
    rw [h55_cf, WithTop.coe_lt_coe] at h55_cf_lt
    have h55_st1 : stageOneCap ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 } <
        collateralCap ex3Pos { ex2Params with CF := 1 } := by
      rw [stageOneCap_def, h55_cf]; simp only [WithTop.map_coe]
      rw [minRealWithTop_coe, collateralCap_def, ex3Pos, ex2Params]
      exact min_lt_of_right_lt (max_lt (by norm_num) (by linarith))
    have h55_lt_prof : algoProfit ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 } < 320 := by
      rw [algoProfit_def]
      have hcond : ¬(healthFactor ex3Pos (ex2Pool 1955) > ({ ex2Params with CF := 1 }).CF ∨
          (ex2Pool 1955).γ ≥ feeThreshold ({ ex2Params with CF := 1 }).ℓ) := by
        push Not; rw [h55_hf, h55_γ, ex2Params, feeThreshold_def]; norm_num
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond h)), h55_cf]; simp only [WithTop.map_coe]
      set r0 := max 0 r55
      have hr0_0 : 0 ≤ r0 := le_max_left 0 r55
      have hr0_lt : r0 < 1 / 5 := max_lt (by norm_num) h55_cf_lt
      have hp1_le : contLiqProfit (ex2Pool 1955) ({ ex2Params with CF := 1 }).ℓ
          (minRealWithTop (minRealWithTop (collateralCap ex3Pos { ex2Params with CF := 1 })
            (fullDebtCapLiteral ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 })) (↑r0)) ≤ 20 := by
        have hx_le : minRealWithTop (minRealWithTop
            (collateralCap ex3Pos { ex2Params with CF := 1 })
            (fullDebtCapLiteral ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 }))
            (↑r0) ≤ 1 / 5 := by
          rw [minRealWithTop_coe]; exact (min_le_right _ _).trans hr0_lt.le
        have hx_nonneg : 0 ≤ minRealWithTop (minRealWithTop
            (collateralCap ex3Pos { ex2Params with CF := 1 })
            (fullDebtCapLiteral ex3Pos (ex2Pool 1955) { ex2Params with CF := 1 })) (↑r0) := by
          have hnn := stageOneCap_nonneg hpos3 h55_pool hpar1
          rw [stageOneCap_def, h55_cf] at hnn; simp only [WithTop.map_coe] at hnn; exact hnn
        have hm := contLiqProfit_mono (ℓ := ({ ex2Params with CF := 1 }).ℓ) h55_pool
          (by rw [ex2Params]; norm_num) (by rw [h55_γ, ex2Params]; norm_num) hx_nonneg hx_le
        have h15 : contLiqProfit (ex2Pool 1955) ({ ex2Params with CF := 1 }).ℓ (1 / 5) ≤ 20 := by
          rw [contLiqProfit_def, h55_γ, ex2Params, h55_B]; dsimp
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      set poolBar := contPostPool (ex2Pool 1955) ({ ex2Params with CF := 1 }).ℓ r0
      set posBar := contPostPosition ex3Pos (ex2Pool 1955) ({ ex2Params with CF := 1 }).ℓ r0
      have hpoolBar : poolBar.Valid :=
        CpmmPool.swapA_valid h55_pool (by rw [ex2Params]; dsimp; linarith)
      have hA_gt : 1011 < poolBar.A := by
        dsimp only [poolBar]
        rw [contPostPool_def, CpmmPool.swapA_A, h55_γ, ex2Params]; dsimp; linarith
      have hA_lt : poolBar.A < 1013 := by
        dsimp only [poolBar]
        rw [contPostPool_def, CpmmPool.swapA_A, h55_γ, ex2Params]; dsimp; linarith
      have hB_gt : 1974000 < poolBar.B := by
        dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_B, h55_γ, ex2Params, h55_B]
        dsimp; rw [lt_div_iff₀ (by linarith)]; nlinarith
      have hB_lt : poolBar.B < 1979000 := by
        dsimp only [poolBar]; rw [contPostPool_def, CpmmPool.swapA_B, h55_γ, ex2Params, h55_B]
        dsimp; rw [div_lt_iff₀ (by linarith)]; nlinarith
      have hb_le : posBar.b ≤ 10000 := by
        dsimp only [posBar]; rw [contPostPosition_def, contDebtRepaid_def, ex3Pos, h55_γ, ex2Params]
        dsimp; linarith [show 0 ≤ (ex2Pool 1955).B * r0 /
          ((ex2Pool 1955).A + r0 * (1 - 0) * (1 + 5 / 100)) by rw [h55_B]; positivity]
      have hb_pos : 0 < posBar.b := by
        dsimp only [posBar]; rw [contPostPosition_def, contDebtRepaid_def, ex3Pos, h55_γ, ex2Params]
        dsimp; have hq : (ex2Pool 1955).B * r0 /
            ((ex2Pool 1955).A + r0 * (1 - 0) * (1 + 5 / 100)) < 1000 := by
          rw [div_lt_iff₀ (by linarith), h55_B]; nlinarith
        linarith
      split_ifs with hr
      · set xlast := max 0 (minRealWithTop
          (min (collateralCap ex3Pos { ex2Params with CF := 1 } - r0)
            (optimalTerminalStep poolBar ({ ex2Params with CF := 1 }).ℓ))
          (debtCapLiteral posBar poolBar { ex2Params with CF := 1 }))
        have hγb : poolBar.γ = 0 := rfl
        have hℓb : ({ ex2Params with CF := 1 } : LiquidationParams).ℓ = 5 / 100 := rfl
        have hκb : ({ ex2Params with CF := 1 } : LiquidationParams).κ = 50 / 100 := rfl
        have hxkb_lt : debtCapLiteral posBar poolBar { ex2Params with CF := 1 } < ↑(3 : ℝ) := by
          rw [debtCapLiteral_def]; dsimp only
          rw [hγb, hℓb, hκb, ite_eq_right_iff.mpr (by intro h; linarith),
            WithTop.coe_lt_coe, div_lt_iff₀ (by linarith)]; nlinarith
        have hxl_le : xlast ≤ 3 := max_le (by norm_num)
          (WithTop.coe_le_coe.mp ((coe_minRealWithTop_le_right _ _).trans hxkb_lt.le))
        have hp2 := singleStepProfit_le_spotPrice_mul (ℓ := ({ ex2Params with CF := 1 }).ℓ)
          (x := xlast) hpoolBar (by rw [ex2Params]; norm_num)
          (by rw [hγb, ex2Params]; norm_num) (le_max_left 0 _)
        rw [hγb, hℓb] at hp2
        have hsp : poolBar.B / poolBar.A ≤ 1960 := by rw [div_le_iff₀ (by linarith)]; linarith
        have hp2' : singleStepProfit poolBar ({ ex2Params with CF := 1 }).ℓ xlast ≤
            1960 * ((1 - 0) * (1 + 5 / 100) - 1) * 3 := by
          have h0 : 0 ≤ xlast := le_max_left 0 _; rw [hℓb]; exact hp2.trans (by nlinarith)
        change contLiqProfit (ex2Pool 1955) ({ ex2Params with CF := 1 }).ℓ _ +
          singleStepProfit poolBar ({ ex2Params with CF := 1 }).ℓ xlast < 320
        linarith
      · linarith
    exact ⟨h55_hf, h55_st1, h55_lt_prof⟩

/-- **Example 3 (Section 3.2, Figure 5, `arxiv.tex:418`)**: For fixed position
`ex3Pos` (`c = 6`, `b = 10000`, `θ = 0.85`) and `(1, κ)` parameters `{ ex2Params with CF := 1 }`:
1. At `p = 1600` (`HF = 0.816 < 1`), the collateral cap `x_c` binds
   (`stageOneCap = collateralCap`) and `algoProfit > 454`.
2. At `p = 1770` (`HF = 0.9027 < 1`, past the `p ≈ 1759.8` regime switch), `closingFactorCap`
   binds (`stageOneCap < collateralCap`) and `algoProfit (p = 1600) < algoProfit (p = 1770)`.
3. Near `HF = 1` at `p = 1955` (`HF = 0.99705 < 1`), `closingFactorCap` binds and profit drops
   steeply (`algoProfit (p = 1955) < algoProfit (p = 1600)`). -/
theorem ex3_sub_one_regimes :
    let params := { ex2Params with CF := 1 }
    healthFactor ex3Pos (ex2Pool 1600) = 102 / 125 ∧
    stageOneCap ex3Pos (ex2Pool 1600) params = collateralCap ex3Pos params ∧
    0 < algoProfit ex3Pos (ex2Pool 1600) params ∧
    healthFactor ex3Pos (ex2Pool 1770) = 9027 / 10000 ∧
    closingFactorCap ex3Pos (ex2Pool 1770) params <
      (collateralCap ex3Pos params : WithTop ℝ) ∧
    stageOneCap ex3Pos (ex2Pool 1770) params < collateralCap ex3Pos params ∧
    algoProfit ex3Pos (ex2Pool 1600) params < algoProfit ex3Pos (ex2Pool 1770) params ∧
    healthFactor ex3Pos (ex2Pool 1955) = 19941 / 20000 ∧
    stageOneCap ex3Pos (ex2Pool 1955) params < collateralCap ex3Pos params ∧
    algoProfit ex3Pos (ex2Pool 1955) params < algoProfit ex3Pos (ex2Pool 1600) params := by
  obtain ⟨h16_hf, h16_st1, h16_gt, h16_lt⟩ := ex3_at_1600
  obtain ⟨h70_hf, h70_xcf, h70_st1, h70_gt⟩ := ex3_at_1770
  obtain ⟨h55_hf, h55_st1, h55_lt⟩ := ex3_at_1955
  exact ⟨h16_hf, h16_st1, by linarith, h70_hf, h70_xcf, h70_st1, by linarith,
    h55_hf, h55_st1, by linarith⟩

/-- **Example 4 (Section 4, Figure 7, `arxiv.tex:508`)**: For `ex3Pos`
(`HF = 1.02 > 1`) and frictionless pool `ex2Pool 2000`:
1. At `Δ = 5 < sandwichTriggerLowerBound`, `HF > 1` so no liquidation occurs
   (`algoProfit = 0` and `mevSandwichProfit = 0`) under both `{ ex2Params with CF := 1 }` and
   `ex2Params`.
2. At `Δ = 20 > sandwichTriggerLowerBound`, `healthFactor` drops to `50 / 51 < 1` and
   liquidation profit jumps strictly positive under `{ ex2Params with CF := 1 }`.
3. At `Δ = 135 > sandwichCFTriggerLowerBound`, `healthFactor` drops below `ex2Params.CF = 0.8`
   and `algoProfit` under `ex2Params` jumps strictly positive. -/
theorem ex4_trigger_jump :
    5 < sandwichTriggerLowerBound ex3Pos (ex2Pool 2000) ∧
    algoProfit ex3Pos ((ex2Pool 2000).sandwichMid 5) { ex2Params with CF := 1 } = 0 ∧
    algoProfit ex3Pos ((ex2Pool 2000).sandwichMid 5) ex2Params = 0 ∧
    mevSandwichProfit ex3Pos (ex2Pool 2000) { ex2Params with CF := 1 } (fun _ => 0) 5 = 0 ∧
    mevSandwichProfit ex3Pos (ex2Pool 2000) ex2Params (fun _ => 0) 5 = 0 ∧
    sandwichTriggerLowerBound ex3Pos (ex2Pool 2000) < 20 ∧
    healthFactor ex3Pos ((ex2Pool 2000).sandwichMid 20) < 1 ∧
    0 < algoProfit ex3Pos ((ex2Pool 2000).sandwichMid 20) { ex2Params with CF := 1 } ∧
    sandwichCFTriggerLowerBound ex3Pos (ex2Pool 2000) ex2Params < 135 ∧
    healthFactor ex3Pos ((ex2Pool 2000).sandwichMid 135) < ex2Params.CF ∧
    0 < algoProfit ex3Pos ((ex2Pool 2000).sandwichMid 135) ex2Params := by
  have h2000_A : Real.sqrt (2e9 / 2000) = 1000 := by
    rw [show (2e9 : ℝ) / 2000 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2000_B : Real.sqrt (2e9 * 2000) = 2000000 := by
    rw [show (2e9 : ℝ) * 2000 = 2000000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set p2000 : CpmmPool := ⟨1000, 2000000, 0⟩
  have hpool2000 : ex2Pool 2000 = p2000 := by rw [ex2Pool, h2000_A, h2000_B]
  rw [hpool2000]
  have hp2000 : p2000.Valid := by rw [CpmmPool.valid_iff]; dsimp only [p2000]; norm_num
  have hpos3 : ex3Pos.Valid := by rw [LendingPosition.valid_iff, ex3Pos]; norm_num
  have hpar1 : ({ ex2Params with CF := 1 } : LiquidationParams).Valid := by
    rw [LiquidationParams.valid_iff, ex2Params]; norm_num
  have hpar2 : ex2Params.Valid := by rw [LiquidationParams.valid_iff, ex2Params]; norm_num
  have htrig_gt : 5 < sandwichTriggerLowerBound ex3Pos p2000 := by
    rw [sandwichTriggerLowerBound_def, ex3Pos]; dsimp only [p2000]; norm_num
    linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1009 : ℝ) ^ 2 < 1020000)]
  have htrig_lt : sandwichTriggerLowerBound ex3Pos p2000 < 20 := by
    rw [sandwichTriggerLowerBound_def, ex3Pos]; dsimp only [p2000]; norm_num
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (1020000 : ℝ) < 1010 ^ 2)]
  have hcftrig_lt : sandwichCFTriggerLowerBound ex3Pos p2000 ex2Params < 135 := by
    rw [sandwichCFTriggerLowerBound_def, ex3Pos, ex2Params]; dsimp only [p2000]; norm_num
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (1275000 : ℝ) < 1130 ^ 2)]
  have halgo5_1 : algoProfit ex3Pos (p2000.sandwichMid 5) { ex2Params with CF := 1 } = 0 := by
    rw [algoProfit_def]; exact ite_eq_left_iff.mpr fun h => by
      exfalso; apply h; left
      rw [healthFactor_def, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, ex3Pos]
      dsimp only [p2000]; norm_num
  have halgo5_2 : algoProfit ex3Pos (p2000.sandwichMid 5) ex2Params = 0 := by
    rw [algoProfit_def]; exact ite_eq_left_iff.mpr fun h => by
      exfalso; apply h; left
      rw [healthFactor_def, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, ex3Pos, ex2Params]
      dsimp only [p2000]; norm_num
  have hmev5_1 : mevSandwichProfit ex3Pos p2000 { ex2Params with CF := 1 } (fun _ => 0) 5 = 0 := by
    rw [mevSandwichProfit_def, mevSandwichProfitWith_def, halgo5_1, add_zero, CpmmPool.swapOutA_def,
      CpmmPool.buyInCostA_def, CpmmPool.sandwichPost_A_eq,
      CpmmPool.sandwichPost_B_eq _ _ _ _ (by dsimp only [p2000]; norm_num),
      CpmmPool.sandwichPost_γ]; dsimp only [p2000]; norm_num
  have hmev5_2 : mevSandwichProfit ex3Pos p2000 ex2Params (fun _ => 0) 5 = 0 := by
    rw [mevSandwichProfit_def, mevSandwichProfitWith_def, halgo5_2, add_zero, CpmmPool.swapOutA_def,
      CpmmPool.buyInCostA_def, CpmmPool.sandwichPost_A_eq,
      CpmmPool.sandwichPost_B_eq _ _ _ _ (by dsimp only [p2000]; norm_num),
      CpmmPool.sandwichPost_γ]; dsimp only [p2000]; norm_num
  have hhf20 : healthFactor ex3Pos (p2000.sandwichMid 20) < 1 := by
    rw [healthFactor_def, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, ex3Pos]
    dsimp only [p2000]; norm_num
  have halgo20 : 0 < algoProfit ex3Pos (p2000.sandwichMid 20) { ex2Params with CF := 1 } := by
    have hstep : 0 < singleStepProfit (p2000.sandwichMid 20) ({ ex2Params with CF := 1 }).ℓ
        (1 / 10) := by
      rw [singleStepProfit_eq, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B,
        CpmmPool.sandwichMid_γ, ex2Params]; dsimp only [p2000]; norm_num
    have hle_st1 :
        1 / 10 ≤ stageOneCap ex3Pos (p2000.sandwichMid 20) { ex2Params with CF := 1 } := by
      have hxb : fullDebtCapLiteral ex3Pos (p2000.sandwichMid 20) { ex2Params with CF := 1 } =
          ↑(1040400 / 198929 : ℝ) := by
        rw [fullDebtCapLiteral_def, debtCapLiteral_def, CpmmPool.sandwichMid_A,
          CpmmPool.sandwichMid_B, CpmmPool.sandwichMid_γ, ex3Pos, ex2Params]
        dsimp only [p2000]; norm_num
      have hcf_lt : ((1 / 10 : ℝ) : WithTop ℝ) <
          closingFactorCap ex3Pos (p2000.sandwichMid 20) { ex2Params with CF := 1 } :=
        lt_closingFactorCap_of_quad_neg (by norm_num)
          (by rw [cfGamma_def, CpmmPool.sandwichMid_B, CpmmPool.sandwichMid_γ, ex3Pos, ex2Params]
              dsimp only [p2000]; norm_num)
          (by rw [CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, CpmmPool.sandwichMid_γ, ex3Pos,
                ex2Params]; dsimp only [p2000]; norm_num)
      have hxc : collateralCap ex3Pos { ex2Params with CF := 1 } = 40 / 7 := by
        rw [collateralCap_def, ex3Pos, ex2Params]; norm_num
      rw [stageOneCap_def, hxb, minRealWithTop_coe, hxc]
      cases hcf : closingFactorCap ex3Pos (p2000.sandwichMid 20) { ex2Params with CF := 1 } with
      | top => rw [WithTop.map_top, minRealWithTop_top]; norm_num
      | coe r =>
        rw [hcf, WithTop.coe_lt_coe] at hcf_lt; simp only [WithTop.map_coe]
        rw [minRealWithTop_coe, le_min_iff, le_min_iff]
        exact ⟨⟨by norm_num, by norm_num⟩, le_max_of_le_right hcf_lt.le⟩
    exact hstep.trans_le (singleStepProfit_le_algoProfit hpos3
      (CpmmPool.sandwichMid_valid hp2000 (by norm_num)) hpar1 hhf20.le
      (by rw [CpmmPool.sandwichMid_γ, ex2Params, feeThreshold_def]; dsimp only [p2000]; norm_num)
      (by norm_num) hle_st1)
  have hhf135 : healthFactor ex3Pos (p2000.sandwichMid 135) < ex2Params.CF := by
    rw [healthFactor_def, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, ex3Pos, ex2Params]
    dsimp only [p2000]; norm_num
  have halgo135 : 0 < algoProfit ex3Pos (p2000.sandwichMid 135) ex2Params := by
    have hstep : 0 < singleStepProfit (p2000.sandwichMid 135) ex2Params.ℓ (1 / 10) := by
      rw [singleStepProfit_eq, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B,
        CpmmPool.sandwichMid_γ, ex2Params]; dsimp only [p2000]; norm_num
    have hle_st1 : 1 / 10 ≤ stageOneCap ex3Pos (p2000.sandwichMid 135) ex2Params := by
      have hxb : fullDebtCapLiteral ex3Pos (p2000.sandwichMid 135) ex2Params =
          ↑(5152900 / 795233 : ℝ) := by
        rw [fullDebtCapLiteral_def, debtCapLiteral_def, CpmmPool.sandwichMid_A,
          CpmmPool.sandwichMid_B, CpmmPool.sandwichMid_γ, ex3Pos, ex2Params]
        dsimp only [p2000]; norm_num
      have hcf_lt : ((1 / 10 : ℝ) : WithTop ℝ) <
          closingFactorCap ex3Pos (p2000.sandwichMid 135) ex2Params :=
        lt_closingFactorCap_of_quad_neg (by rw [ex2Params]; norm_num)
          (by rw [cfGamma_def, CpmmPool.sandwichMid_B, CpmmPool.sandwichMid_γ, ex3Pos, ex2Params]
              dsimp only [p2000]; norm_num)
          (by rw [CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_B, CpmmPool.sandwichMid_γ, ex3Pos,
                ex2Params]; dsimp only [p2000]; norm_num)
      have hxc : collateralCap ex3Pos ex2Params = 40 / 7 := by
        rw [collateralCap_def, ex3Pos, ex2Params]; norm_num
      rw [stageOneCap_def, hxb, minRealWithTop_coe, hxc]
      cases hcf : closingFactorCap ex3Pos (p2000.sandwichMid 135) ex2Params with
      | top => rw [WithTop.map_top, minRealWithTop_top]; norm_num
      | coe r =>
        rw [hcf, WithTop.coe_lt_coe] at hcf_lt; simp only [WithTop.map_coe]
        rw [minRealWithTop_coe, le_min_iff, le_min_iff]
        exact ⟨⟨by norm_num, by norm_num⟩, le_max_of_le_right hcf_lt.le⟩
    exact hstep.trans_le (singleStepProfit_le_algoProfit hpos3
      (CpmmPool.sandwichMid_valid hp2000 (by norm_num)) hpar2 hhf135.le
      (by rw [CpmmPool.sandwichMid_γ, ex2Params, feeThreshold_def]; dsimp only [p2000]; norm_num)
      (by norm_num) hle_st1)
  exact ⟨htrig_gt, halgo5_1, halgo5_2, hmev5_1, hmev5_2, htrig_lt, hhf20, halgo20,
    hcftrig_lt, hhf135, halgo135⟩

end Papers.arxiv_2602_12104

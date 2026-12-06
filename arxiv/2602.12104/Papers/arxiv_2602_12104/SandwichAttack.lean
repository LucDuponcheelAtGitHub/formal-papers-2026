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

public import Papers.arxiv_2602_12104.BellmanDP
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MEV Sandwich Attacks on Liquidation Events and Fee-Based Oracle Protection

Formalization of the three-stage MEV/OEV sandwich-attack objective (Eq. (9), `arxiv.tex:494`),
maximal non-reverting attack bound `Δ_max` (Proposition 2, `arxiv.tex:529`), and limiting
profit/loss behavior as `Δ ↗ Δ_max` for frictionless (`γ = 0`) vs. fee-charging (`γ > 0`) CPMMs
(Proposition 3, `arxiv.tex:549`) from Sadeghi and Feinstein, *Liquidation Dynamics in DeFi and the
Role of Transaction Fees* (`arXiv:2602.12104v1`), proved under standard Lean axioms.

## Main declarations
- `mevSandwichProfitWith`, `mevSandwichProfit`: MEV sandwich objective (Eq. (9), `arxiv.tex:494`).
- `pureSandwichProfit`, `pureSandwichProfit_zero_liq_le`, `pureSandwichProfit_zero_liq_lt`:
  pure frontrun-plus-backrun leg and strict fee-induced loss when no liquidation is triggered.
- `mevSandwichProfit_below_trigger_lt`: below `sandwichTriggerLowerBound`, any positive attack
  incurs strictly negative MEV profit whenever `γ > 0` and `HF > 1`.
- `deltaMax`, `prop2_delta_max`, `prop2_delta_max_strict`: Proposition 2 (`arxiv.tex:529`)
  characterizing non-reverting attack feasibility `Δ ≤ Δ_max` in `WithTop ℝ`.
- `prop3_limit_fee_zero`, `prop3_limit_fee_pos`, `prop3_mev_limit_fee_zero`,
  `prop3_mev_limit_fee_pos`: Proposition 3 (`arxiv.tex:549`) proving convergence to
  `B₀ * c / (A₀ + c)` when `γ = 0` and divergence to `-∞` (`Filter.atBot`) when `0 < γ < 1`.
-/

public section

namespace Papers.arxiv_2602_12104

open Filter Topology

/-- Pure frontrun-plus-backrun profit from selling `Δ` collateral into `pool` before a
liquidation of size `x` (with bonus `ℓ`) and repurchasing `Δ` afterward (Eq. (9), `arxiv.tex:494`,
first minus third term). -/
@[expose] noncomputable def pureSandwichProfit (pool : CpmmPool) (Δ x ℓ : ℝ) : ℝ :=
  pool.swapOutA Δ - (pool.sandwichPost Δ x ℓ).buyInCostA Δ

/-- Unfolding lemma for `pureSandwichProfit`. -/
theorem pureSandwichProfit_def (pool : CpmmPool) (Δ x ℓ : ℝ) :
    pureSandwichProfit pool Δ x ℓ =
      pool.swapOutA Δ - (pool.sandwichPost Δ x ℓ).buyInCostA Δ :=
  rfl

/-- General MEV sandwich objective (Eq. (9), `arxiv.tex:494`) parameterized by a
continuation value function `V : ℝ → ℝ` and induced liquidation size `xOf : ℝ → ℝ`. -/
@[expose] noncomputable def mevSandwichProfitWith (pool : CpmmPool) (ℓ : ℝ)
    (V : ℝ → ℝ) (xOf : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  pool.swapOutA Δ + V Δ - (pool.sandwichPost Δ (xOf Δ) ℓ).buyInCostA Δ

/-- Unfolding lemma for `mevSandwichProfitWith`. -/
theorem mevSandwichProfitWith_def (pool : CpmmPool) (ℓ : ℝ)
    (V : ℝ → ℝ) (xOf : ℝ → ℝ) (Δ : ℝ) :
    mevSandwichProfitWith pool ℓ V xOf Δ =
      pool.swapOutA Δ + V Δ - (pool.sandwichPost Δ (xOf Δ) ℓ).buyInCostA Δ :=
  rfl

/-- Canonical MEV sandwich objective (Eq. (9), `arxiv.tex:494`) instantiated with the repaired
Bellman / Algorithm 1 continuation value `algoProfit pos (pool.sandwichMid Δ) params`. -/
@[expose] noncomputable def mevSandwichProfit (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (xOf : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  mevSandwichProfitWith pool params.ℓ (fun d => algoProfit pos (pool.sandwichMid d) params) xOf Δ

/-- Unfolding lemma for `mevSandwichProfit`. -/
theorem mevSandwichProfit_def (pos : LendingPosition) (pool : CpmmPool)
    (params : LiquidationParams) (xOf : ℝ → ℝ) (Δ : ℝ) :
    mevSandwichProfit pos pool params xOf Δ =
      mevSandwichProfitWith pool params.ℓ
        (fun d => algoProfit pos (pool.sandwichMid d) params) xOf Δ :=
  rfl

/-- When zero liquidation occurs (`x = 0`), `pureSandwichProfit` reduces to the exact CPMM
sell-then-buy roundtrip profit. -/
theorem pureSandwichProfit_zero_liq_eq {pool : CpmmPool} (hpool : pool.Valid)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (ℓ : ℝ) :
    pureSandwichProfit pool Δ 0 ℓ = pool.swapOutA Δ - (pool.swapA Δ).buyInCostA Δ := by
  have hmidA : (pool.swapA Δ).A ≠ 0 := (CpmmPool.swapA_valid hpool hΔ).A_pos.ne'
  rw [pureSandwichProfit_def, CpmmPool.sandwichPost_def, zero_mul,
    CpmmPool.swapA_zero (pool.swapA Δ) hmidA]

/-- With zero liquidation (`x = 0`), any feasible roundtrip `0 ≤ Δ < (pool.swapA Δ).A` yields
non-positive pure sandwich profit. -/
theorem pureSandwichProfit_zero_liq_le {pool : CpmmPool} (hpool : pool.Valid)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hfeas : Δ < (pool.swapA Δ).A) (ℓ : ℝ) :
    pureSandwichProfit pool Δ 0 ℓ ≤ 0 := by
  rw [pureSandwichProfit_zero_liq_eq hpool hΔ ℓ]
  exact CpmmPool.roundtrip_loss_le hpool hΔ hfeas

/-- With positive DEX fee `γ > 0` and zero liquidation (`x = 0`), any positive roundtrip
`0 < Δ < (pool.swapA Δ).A` incurs strictly negative pure sandwich profit. -/
theorem pureSandwichProfit_zero_liq_lt {pool : CpmmPool} (hpool : pool.Valid)
    (hγ : 0 < pool.γ) {Δ : ℝ} (hΔ : 0 < Δ) (hfeas : Δ < (pool.swapA Δ).A) (ℓ : ℝ) :
    pureSandwichProfit pool Δ 0 ℓ < 0 := by
  rw [pureSandwichProfit_zero_liq_eq hpool hΔ.le ℓ]
  exact CpmmPool.roundtrip_loss_lt hpool hγ hΔ hfeas

/-- Below `sandwichTriggerLowerBound`, frontrunning `0 < Δ < sandwichTriggerLowerBound` leaves
`HF > 1 ≥ CF` so no liquidation is triggered (`algoProfit = 0` and `xOf Δ = 0`) and any positive
attack on a fee-charging pool (`γ > 0`) yields strictly negative MEV profit. -/
theorem mevSandwichProfit_below_trigger_lt {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) (hγ : 0 < pool.γ)
    {params : LiquidationParams} (hparams : params.Valid)
    {xOf : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (htrig : Δ < sandwichTriggerLowerBound pos pool)
    (hx0 : xOf Δ = 0) (hfeas : Δ < (pool.swapA Δ).A) :
    mevSandwichProfit pos pool params xOf Δ < 0 := by
  have hnot_le : ¬(healthFactor pos (pool.sandwichMid Δ) ≤ 1) := by
    rw [healthFactor_sandwichMid_le_one_iff hpos hpool hΔ.le]
    exact not_le.mpr htrig
  have hhf_gt : params.CF < healthFactor pos (pool.sandwichMid Δ) :=
    hparams.CF_le_one.trans_lt (lt_of_not_ge hnot_le)
  have halgo : algoProfit pos (pool.sandwichMid Δ) params = 0 := by
    rw [algoProfit_def]
    split_ifs with hcond
    · rfl
    · exfalso
      exact hcond (Or.inl hhf_gt)
  rw [mevSandwichProfit_def, mevSandwichProfitWith_def, halgo, add_zero, hx0]
  exact pureSandwichProfit_zero_liq_lt hpool hγ hΔ hfeas params.ℓ

/-- Maximal non-reverting sandwich attack size `Δ_max` in `WithTop ℝ` (Proposition 2,
`arxiv.tex:531`): `⊤` (`+∞`) when `γ = 0`, and `↑((A₀ + (1 - γ) * c) / γ)` when `γ > 0`. -/
@[expose] noncomputable def deltaMax (pool : CpmmPool) (c : ℝ) : WithTop ℝ :=
  if pool.γ = 0 then ⊤ else ↑((pool.A + (1 - pool.γ) * c) / pool.γ)

/-- Unfolding lemma for `deltaMax`. -/
theorem deltaMax_def (pool : CpmmPool) (c : ℝ) :
    deltaMax pool c = if pool.γ = 0 then ⊤ else ↑((pool.A + (1 - pool.γ) * c) / pool.γ) :=
  rfl

/-- Post-liquidation collateral reserve `A₂(Δ, c / (1 + ℓ))` after frontrunning `Δ` and full
collateral liquidation `x_c = c / (1 + ℓ)` (`arxiv.tex:535`). -/
theorem sandwichPost_collateralCap_A (pool : CpmmPool) (Δ c ℓ : ℝ) (h1ℓ : 1 + ℓ ≠ 0) :
    (pool.sandwichPost Δ (c / (1 + ℓ)) ℓ).A =
      pool.A + (1 - pool.γ) * Δ + (1 - pool.γ) * c := by
  rw [CpmmPool.sandwichPost_A_eq, div_mul_cancel₀ _ h1ℓ]
  ring

/-- **Proposition 2 (`arxiv.tex:529`)**: When all borrower collateral `x_c = c / (1 + ℓ)`
is liquidated, an attack `Δ` is feasible without reversion (`Δ ≤ A₂(Δ, x_c)`) if and only
if `(Δ : WithTop ℝ) ≤ deltaMax pool c`. -/
theorem prop2_delta_max {pool : CpmmPool} (hpool : pool.Valid) {c ℓ : ℝ} (Δ : ℝ)
    (hc : 0 ≤ c) (hℓ : -1 < ℓ) :
    Δ ≤ (pool.sandwichPost Δ (c / (1 + ℓ)) ℓ).A ↔ (Δ : WithTop ℝ) ≤ deltaMax pool c := by
  have h1ℓ : 1 + ℓ ≠ 0 := by linarith
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  rw [sandwichPost_collateralCap_A pool Δ c ℓ h1ℓ, deltaMax_def]
  split_ifs with hγ0
  · simp only [le_top, iff_true]
    rw [hγ0]
    nlinarith
  · have hγpos : 0 < pool.γ := lt_of_le_of_ne hpool.γ_nonneg (Ne.symm hγ0)
    rw [WithTop.coe_le_coe, le_div_iff₀ hγpos]
    constructor <;> intro h <;> linarith

/-- Strict backrun solvency equivalence (`Δ < A₂(Δ, x_c) ↔ (Δ : WithTop ℝ) < deltaMax pool c`),
characterizing when the backrun denominator `A₂(Δ, x_c) - Δ` is strictly positive. -/
theorem prop2_delta_max_strict {pool : CpmmPool} (hpool : pool.Valid) {c ℓ : ℝ} (Δ : ℝ)
    (hc : 0 ≤ c) (hℓ : -1 < ℓ) :
    Δ < (pool.sandwichPost Δ (c / (1 + ℓ)) ℓ).A ↔ (Δ : WithTop ℝ) < deltaMax pool c := by
  have h1ℓ : 1 + ℓ ≠ 0 := by linarith
  have hA : 0 < pool.A := hpool.A_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  rw [sandwichPost_collateralCap_A pool Δ c ℓ h1ℓ, deltaMax_def]
  split_ifs with hγ0
  · simp only [WithTop.coe_lt_top, iff_true]
    rw [hγ0]
    nlinarith
  · have hγpos : 0 < pool.γ := lt_of_le_of_ne hpool.γ_nonneg (Ne.symm hγ0)
    rw [WithTop.coe_lt_coe, lt_div_iff₀ hγpos]
    constructor <;> intro h <;> linarith

/-- Helper limit for Proposition 3 (`γ = 0`): frontrun revenue `pool.swapOutA Δ` converges to
`pool.B` as `Δ → +∞`. -/
theorem tendsto_swapOutA_atTop_of_fee_zero {pool : CpmmPool} (hpool : pool.Valid)
    (hγ : pool.γ = 0) :
    Tendsto pool.swapOutA atTop (nhds pool.B) := by
  have hA : 0 < pool.A := hpool.A_pos
  have hterm : Tendsto (fun Δ : ℝ => pool.B - pool.A * pool.B / (pool.A + Δ)) atTop
      (nhds (pool.B - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop pool.A tendsto_id))
  rw [sub_zero] at hterm
  refine hterm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ hΔ
  have hden : pool.A + Δ ≠ 0 := by linarith
  rw [CpmmPool.swapOutA_def, hγ]
  simp only [sub_zero, mul_one]
  field_simp [hden]
  ring

/-- Helper limit for Proposition 3 (`γ = 0`): backrun repurchase cost after full collateral
liquidation `x_c = c / (1 + ℓ)` converges to `pool.A * pool.B / (pool.A + c)` as `Δ → +∞`. -/
theorem tendsto_backrunCost_atTop_of_fee_zero {pool : CpmmPool} (hpool : pool.Valid)
    (hγ : pool.γ = 0) {c ℓ : ℝ} (hc : 0 ≤ c) (hℓ : -1 < ℓ) :
    Tendsto (fun Δ : ℝ => (pool.sandwichPost Δ (c / (1 + ℓ)) ℓ).buyInCostA Δ) atTop
      (nhds (pool.A * pool.B / (pool.A + c))) := by
  have hA : 0 < pool.A := hpool.A_pos
  have h1ℓ : 1 + ℓ ≠ 0 := by linarith
  have hAc : 0 < pool.A + c := by linarith
  have hlim : Tendsto
      (fun Δ : ℝ => (pool.A * pool.B / (pool.A + c)) * (1 - (pool.A + c) / (pool.A + c + Δ)))
      atTop (nhds ((pool.A * pool.B / (pool.A + c)) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop (pool.A + c) tendsto_id)))
  rw [sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ hΔ
  have hd1 : pool.A + Δ * (1 - pool.γ) ≠ 0 := by rw [hγ]; linarith
  have hd2 : pool.A + c + Δ ≠ 0 := by linarith
  rw [CpmmPool.buyInCostA_def, sandwichPost_collateralCap_A pool Δ c ℓ h1ℓ,
    CpmmPool.sandwichPost_B_eq pool Δ (c / (1 + ℓ)) ℓ hd1, CpmmPool.sandwichPost_γ,
    div_mul_cancel₀ _ h1ℓ, hγ]
  simp only [sub_zero, mul_one, one_mul]
  have hrem : pool.A + Δ + c - Δ = pool.A + c := by ring
  have hden2 : pool.A + Δ + c = pool.A + c + Δ := by ring
  rw [hrem, hden2]
  field_simp [hAc.ne', hd2]
  ring

/-- **Proposition 3 (Case `γ = 0`, `arxiv.tex:552`)**: On a frictionless CPMM (`γ = 0`),
for any non-negative continuation value `V(Δ)` bounded by `C * B₁(Δ)`, the limiting MEV sandwich
profit as `Δ → +∞` equals the collateral liquidation value `B₀ * c / (A₀ + c)`. -/
theorem prop3_limit_fee_zero {pool : CpmmPool} (hpool : pool.Valid) (hγ : pool.γ = 0)
    {c ℓ C : ℝ} (hc : 0 ≤ c) (hℓ : -1 < ℓ)
    {V : ℝ → ℝ} (hV : ∀ᶠ Δ in atTop, 0 ≤ V Δ ∧ V Δ ≤ C * (pool.sandwichMid Δ).B) :
    Tendsto (fun Δ => mevSandwichProfitWith pool ℓ V (fun _ => c / (1 + ℓ)) Δ) atTop
      (nhds (pool.B * c / (pool.A + c))) := by
  have hA : 0 < pool.A := hpool.A_pos
  have hAc : 0 < pool.A + c := by linarith
  have hB1 : Tendsto (fun Δ => C * (pool.sandwichMid Δ).B) atTop (nhds (C * 0)) := by
    refine tendsto_const_nhds.mul ?_
    have hlim : Tendsto (fun Δ : ℝ => pool.A * pool.B / (pool.A + Δ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop pool.A tendsto_id)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ _
    rw [CpmmPool.sandwichMid_B, hγ]
    simp only [sub_zero, mul_one]
  rw [mul_zero] at hB1
  have hVlim : Tendsto V atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB1
      (hV.mono fun _ h => h.1) (hV.mono fun _ h => h.2)
  have htot := ((tendsto_swapOutA_atTop_of_fee_zero hpool hγ).add hVlim).sub
    (tendsto_backrunCost_atTop_of_fee_zero hpool hγ hc hℓ)
  have hval : pool.B + 0 - pool.A * pool.B / (pool.A + c) = pool.B * c / (pool.A + c) := by
    field_simp [hAc.ne']
    ring
  rw [hval] at htot
  exact htot

/-- Unconditional specialization of Proposition 3 (`γ = 0`) to the canonical MEV objective
`mevSandwichProfit` with Bellman / Algorithm 1 continuation value `algoProfit`. -/
theorem prop3_mev_limit_fee_zero {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) (hγ : pool.γ = 0)
    {params : LiquidationParams} (hparams : params.Valid) :
    Tendsto (mevSandwichProfit pos pool params (fun _ => pos.c / (1 + params.ℓ))) atTop
      (nhds (pool.B * pos.c / (pool.A + pos.c))) := by
  refine prop3_limit_fee_zero hpool hγ hpos.c_nonneg (by linarith [hparams.ℓ_nonneg])
    (C := 2 * max 0 ((1 - pool.γ) * (1 + params.ℓ) - 1)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Δ hΔ
  have hmid : (pool.sandwichMid Δ).Valid := CpmmPool.sandwichMid_valid hpool hΔ
  refine ⟨algoProfit_nonneg hpos hmid hparams, ?_⟩
  have hb := algoProfit_le_two_mul_B hpos hmid hparams
  have hγ' : (pool.sandwichMid Δ).γ = pool.γ := rfl
  rw [hγ'] at hb
  linarith

/-- **Proposition 3 (Case `0 < γ < 1`, `arxiv.tex:553`)**: On a fee-charging CPMM
(`0 < γ < 1`), as `Δ ↗ Δ_max = (A₀ + (1 - γ) * c) / γ`, the backrun repurchase cost diverges to
`+∞` while frontrun revenue and bounded continuation value remain bounded above, so total MEV
profit diverges to `-∞` (`Filter.atBot`). -/
theorem prop3_limit_fee_pos {pool : CpmmPool} (hpool : pool.Valid) (hγ : 0 < pool.γ)
    {c ℓ M : ℝ} (hc : 0 ≤ c) (hℓ : -1 < ℓ)
    {V : ℝ → ℝ} (hV : ∀ᶠ Δ in nhdsWithin ((pool.A + (1 - pool.γ) * c) / pool.γ)
      (Set.Iio ((pool.A + (1 - pool.γ) * c) / pool.γ)), V Δ ≤ M) :
    Tendsto (fun Δ => mevSandwichProfitWith pool ℓ V (fun _ => c / (1 + ℓ)) Δ)
      (nhdsWithin ((pool.A + (1 - pool.γ) * c) / pool.γ)
        (Set.Iio ((pool.A + (1 - pool.γ) * c) / pool.γ)))
      atBot := by
  set dmax := (pool.A + (1 - pool.γ) * c) / pool.γ
  set nhd := nhdsWithin dmax (Set.Iio dmax)
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have h1ℓ : 1 + ℓ ≠ 0 := by linarith
  have hdmax_pos : 0 < dmax := by
    dsimp [dmax]
    positivity
  have h_ev_pos : ∀ᶠ Δ in nhd, 0 < Δ :=
    nhdsWithin_le_nhds (eventually_gt_nhds hdmax_pos)
  have h_ev_lt : ∀ᶠ Δ in nhd, Δ < dmax := eventually_mem_nhdsWithin
  set k := (1 - pool.γ) * pool.γ
  have hk : 0 < k := by positivity
  have hsub0 : Tendsto (fun Δ => dmax - Δ) nhd (nhds 0) := by
    have hcont : ContinuousAt (fun Δ => dmax - Δ) dmax :=
      (continuous_const.sub continuous_id).continuousAt
    simpa [sub_self] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hprod0 : Tendsto (fun Δ => k * (dmax - Δ)) nhd (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using tendsto_const_nhds.mul hsub0
    · filter_upwards [h_ev_lt] with Δ hΔ
      exact mul_pos hk (sub_pos.mpr hΔ)
  have hinv_top : Tendsto (fun Δ => (k * (dmax - Δ))⁻¹) nhd atTop :=
    tendsto_inv_nhdsGT_zero.comp hprod0
  set fnum : ℝ → ℝ := fun Δ =>
    (pool.A * pool.B / (pool.A + (1 - pool.γ) * Δ + (1 - pool.γ) * c)) * Δ
  set L : ℝ :=
    (pool.A * pool.B / (pool.A + (1 - pool.γ) * dmax + (1 - pool.γ) * c)) * dmax
  have hden_dmax : 0 < pool.A + (1 - pool.γ) * dmax + (1 - pool.γ) * c := by positivity
  have hL_pos : 0 < L := by
    dsimp [L]
    positivity
  have hfnum_lim : Tendsto fnum nhd (nhds L) := by
    have hcont : ContinuousAt fnum dmax := by
      dsimp [fnum]
      fun_prop (disch := positivity)
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hcost_top : Tendsto (fun Δ => (pool.sandwichPost Δ (c / (1 + ℓ)) ℓ).buyInCostA Δ)
      nhd atTop := by
    have hmul_top : Tendsto (fun Δ => fnum Δ * (k * (dmax - Δ))⁻¹) nhd atTop :=
      Filter.Tendsto.pos_mul_atTop hL_pos hfnum_lim hinv_top
    refine hmul_top.congr' ?_
    filter_upwards [h_ev_pos, h_ev_lt] with Δ hΔ0 hΔlt
    have hd1 : pool.A + Δ * (1 - pool.γ) ≠ 0 := (hpool.add_mul_one_sub_γ_pos hΔ0.le).ne'
    have hrem_eq : (pool.sandwichPost Δ (c / (1 + ℓ)) ℓ).A - Δ = pool.γ * (dmax - Δ) := by
      rw [sandwichPost_collateralCap_A pool Δ c ℓ h1ℓ]
      dsimp [dmax]
      field_simp [hγ.ne']
      ring
    rw [CpmmPool.buyInCostA_def, CpmmPool.sandwichPost_B_eq pool Δ (c / (1 + ℓ)) ℓ hd1,
      CpmmPool.sandwichPost_γ, div_mul_cancel₀ _ h1ℓ, hrem_eq]
    dsimp [fnum, k]
    have heq_den : pool.A + Δ * (1 - pool.γ) + c * (1 - pool.γ) =
        pool.A + (1 - pool.γ) * Δ + (1 - pool.γ) * c := by ring
    rw [heq_den, div_eq_mul_inv]
    ring
  have hneg_bot : Tendsto (fun Δ => -(pool.sandwichPost Δ (c / (1 + ℓ)) ℓ).buyInCostA Δ)
      nhd atBot :=
    tendsto_neg_atTop_atBot.comp hcost_top
  rw [tendsto_atBot]
  intro B_bound
  rw [tendsto_atBot] at hneg_bot
  filter_upwards [h_ev_pos, hV, hneg_bot (B_bound - pool.B - M)] with Δ hΔ0 hVΔ hcostΔ
  have hswap_le : pool.swapOutA Δ ≤ pool.B := (CpmmPool.swapOutA_lt_B hpool hΔ0.le).le
  rw [mevSandwichProfitWith_def]
  linarith

/-- Unconditional specialization of Proposition 3 (`0 < γ < 1`) to the canonical MEV objective
`mevSandwichProfit` with Bellman / Algorithm 1 continuation value `algoProfit`. -/
theorem prop3_mev_limit_fee_pos {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) (hγ : 0 < pool.γ)
    {params : LiquidationParams} (hparams : params.Valid) :
    Tendsto (mevSandwichProfit pos pool params (fun _ => pos.c / (1 + params.ℓ)))
      (nhdsWithin ((pool.A + (1 - pool.γ) * pos.c) / pool.γ)
        (Set.Iio ((pool.A + (1 - pool.γ) * pos.c) / pool.γ)))
      atBot := by
  set dmax := (pool.A + (1 - pool.γ) * pos.c) / pool.γ
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hret : 0 < 1 - pool.γ := hpool.one_sub_γ_pos
  have hc : 0 ≤ pos.c := hpos.c_nonneg
  have hdmax_pos : 0 < dmax := by dsimp [dmax]; positivity
  refine prop3_limit_fee_pos hpool hγ hpos.c_nonneg (by linarith [hparams.ℓ_nonneg])
    (M := 2 * pool.B * max 0 ((1 - pool.γ) * (1 + params.ℓ) - 1)) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hdmax_pos)] with Δ hΔ
  have hmid : (pool.sandwichMid Δ).Valid := CpmmPool.sandwichMid_valid hpool hΔ.le
  have hb := algoProfit_le_two_mul_B hpos hmid hparams
  have hγ' : (pool.sandwichMid Δ).γ = pool.γ := rfl
  have hB_le : (pool.sandwichMid Δ).B ≤ pool.B := CpmmPool.swapA_B_le hpool hΔ.le
  have hm_nonneg : 0 ≤ max 0 ((1 - pool.γ) * (1 + params.ℓ) - 1) := le_max_left 0 _
  rw [hγ'] at hb
  nlinarith

/-- With zero frontrunning (`Δ = 0`), the canonical MEV sandwich objective `mevSandwichProfit`
reduces identically to the unmanipulated Algorithm 1 liquidation profit `algoProfit`. -/
theorem mevSandwichProfit_zero_eq_algoProfit (pos : LendingPosition)
    {pool : CpmmPool} (hpool : pool.Valid) (params : LiquidationParams) :
    mevSandwichProfit pos pool params (fun _ => 0) 0 = algoProfit pos pool params := by
  rw [mevSandwichProfit_def, mevSandwichProfitWith_def, CpmmPool.swapOutA_zero,
    CpmmPool.buyInCostA_zero, CpmmPool.sandwichMid_zero pool hpool.A_pos.ne']
  ring

/-- Below `sandwichCFTriggerLowerBound`, frontrunning `0 < Δ < sandwichCFTriggerLowerBound` leaves
`HF > CF` so no liquidation is triggered (`algoProfit = 0` and `xOf Δ = 0`) and any positive
attack on a fee-charging pool (`γ > 0`) yields strictly negative MEV profit. -/
theorem mevSandwichProfit_below_CF_trigger_lt {pos : LendingPosition} (hpos : pos.Valid)
    {pool : CpmmPool} (hpool : pool.Valid) (hγ : 0 < pool.γ)
    {params : LiquidationParams} (hparams : params.Valid)
    {xOf : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (htrig : Δ < sandwichCFTriggerLowerBound pos pool params)
    (hx0 : xOf Δ = 0) (hfeas : Δ < (pool.swapA Δ).A) :
    mevSandwichProfit pos pool params xOf Δ < 0 := by
  have hnot_le : ¬(healthFactor pos (pool.sandwichMid Δ) ≤ params.CF) := by
    rw [healthFactor_sandwichMid_le_CF_iff hpos hpool hparams hΔ.le]
    exact not_le.mpr htrig
  have hhf_gt : params.CF < healthFactor pos (pool.sandwichMid Δ) := lt_of_not_ge hnot_le
  have halgo : algoProfit pos (pool.sandwichMid Δ) params = 0 := by
    rw [algoProfit_def]
    split_ifs with hcond
    · rfl
    · exfalso
      exact hcond (Or.inl hhf_gt)
  rw [mevSandwichProfit_def, mevSandwichProfitWith_def, halgo, add_zero, hx0]
  exact pureSandwichProfit_zero_liq_lt hpool hγ hΔ hfeas params.ℓ

/-- **Remark 5 (`arxiv.tex:544`)**: On a frictionless CPMM (`γ = 0`) with strictly positive
collateral `c > 0` and bonus `ℓ > 0`, for all sufficiently large sandwich attacks `Δ`, the
post-frontrun Health Factor drops below `CF`, the full-debt cap `x_b` diverges to `⊤`, and the
endogenous Algorithm 1 liquidated size equals the full collateral cap `x_c = c / (1 + ℓ)`. -/
theorem eventually_sandwichMid_full_collateral_regime {pos : LendingPosition} (hpos : pos.Valid)
    (hc : 0 < pos.c) {pool : CpmmPool} (hpool : pool.Valid) (hγ : pool.γ = 0)
    {params : LiquidationParams} (hparams : params.Valid) (hℓ : 0 < params.ℓ) :
    ∀ᶠ Δ in atTop,
      healthFactor pos (pool.sandwichMid Δ) ≤ params.CF ∧
      fullDebtCapLiteral pos (pool.sandwichMid Δ) params = ⊤ ∧
      algoTotalLiquidated pos (pool.sandwichMid Δ) params = collateralCap pos params := by
  have hA : 0 < pool.A := hpool.A_pos
  have hB : 0 < pool.B := hpool.B_pos
  have hb : 0 < pos.b := hpos.b_pos
  have hCF : 0 < params.CF := hparams.CF_pos
  have hκ : 0 < params.κ := hparams.κ_pos
  have h1ℓ : 0 < 1 + params.ℓ := hparams.one_add_ℓ_pos
  have hB_tendsto : Tendsto (fun Δ : ℝ => (pool.sandwichMid Δ).B) atTop (nhds 0) := by
    have hlim : Tendsto (fun Δ : ℝ => pool.A * pool.B / (pool.A + Δ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop pool.A tendsto_id)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δ _
    rw [CpmmPool.sandwichMid_B, hγ]
    simp only [sub_zero, mul_one]
  have hΔ0 : ∀ᶠ Δ in atTop, (0 : ℝ) < Δ := eventually_gt_atTop 0
  have hΔcf : ∀ᶠ Δ in atTop, sandwichCFTriggerLowerBound pos pool params ≤ Δ :=
    eventually_ge_atTop _
  have hB_le_b : ∀ᶠ Δ in atTop, (pool.sandwichMid Δ).B ≤ pos.b * (1 + params.ℓ) :=
    (hB_tendsto.eventually_lt_const (by positivity)).mono fun _ h => h.le
  have hB_le_κb : ∀ᶠ Δ in atTop,
      (pool.sandwichMid Δ).B ≤ params.κ * pos.b * (1 + params.ℓ) :=
    (hB_tendsto.eventually_lt_const (by positivity)).mono fun _ h => h.le
  have hΓ_neg : ∀ᶠ Δ in atTop, cfGamma pos (pool.sandwichMid Δ) params < 0 := by
    have hlim : Tendsto (fun Δ : ℝ => cfGamma pos (pool.sandwichMid Δ) params) atTop
        (nhds (0 * (1 + params.ℓ) - pos.b * (1 + params.ℓ) ^ 2)) := by
      have hsub := (hB_tendsto.mul_const (1 + params.ℓ)).sub
        (tendsto_const_nhds (x := pos.b * (1 + params.ℓ) ^ 2))
      refine hsub.congr' ?_
      filter_upwards [hΔ0] with Δ _
      rw [cfGamma_def, CpmmPool.sandwichMid_γ, hγ]
      simp only [sub_zero, mul_one, one_pow]
    exact hlim.eventually_lt_const (by nlinarith [sq_pos_of_pos h1ℓ])
  have hΛ_pos : ∀ᶠ Δ in atTop, 0 < cfLambda pos (pool.sandwichMid Δ) params := by
    set c1 := params.CF * 2 * pos.b * (1 + params.ℓ)
    set c2 := (pos.θ * (1 + params.ℓ) - params.CF) * (pool.A * pool.B)
    have hc1 : 0 < c1 := by positivity
    have hlim : Tendsto (fun Δ : ℝ => c1 * (pool.A + Δ) + c2) atTop atTop :=
      (Tendsto.const_mul_atTop hc1
        (tendsto_atTop_add_const_left atTop pool.A tendsto_id)).atTop_add tendsto_const_nhds
    filter_upwards [hΔ0, tendsto_atTop.mp hlim 1] with Δ hΔ _
    have hden : pool.A + Δ * (1 - pool.γ) ≠ 0 := by rw [hγ]; linarith
    have hinv : (pool.sandwichMid Δ).B * (pool.sandwichMid Δ).A = pool.A * pool.B := by
      have h := CpmmPool.sandwichMid_invariant pool hden
      rw [CpmmPool.invariant_def, CpmmPool.invariant_def, mul_comm] at h
      exact h
    have hΛeq : cfLambda pos (pool.sandwichMid Δ) params = c1 * (pool.A + Δ) + c2 := by
      rw [cfLambda_def, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_γ, hγ]
      simp only [sub_zero, mul_one]
      have hmul : params.CF * (2 * (pool.A + Δ) * pos.b * (1 + params.ℓ) -
            (pool.sandwichMid Δ).B * (pool.A + Δ)) +
          pos.θ * (pool.sandwichMid Δ).B * (pool.A + Δ) * (1 + params.ℓ) =
          c1 * (pool.A + Δ) + (pos.θ * (1 + params.ℓ) - params.CF) *
            ((pool.sandwichMid Δ).B * (pool.A + Δ)) := by
        dsimp only [c1]
        ring
      have hBA : (pool.sandwichMid Δ).B * (pool.A + Δ) = pool.A * pool.B := by
        simpa [CpmmPool.sandwichMid_A, hγ] using hinv
      rw [hmul, hBA]
    linarith
  have hxc_le_xstar : ∀ᶠ Δ in atTop,
      collateralCap pos params ≤ optimalTerminalStep (pool.sandwichMid Δ) params.ℓ := by
    set s := (Real.sqrt (1 + params.ℓ) - 1) / (1 + params.ℓ)
    have hsqrt : 1 < Real.sqrt (1 + params.ℓ) :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by linarith))
    have hs : 0 < s := div_pos (sub_pos.mpr hsqrt) h1ℓ
    have hlim : Tendsto (fun Δ : ℝ => s * (pool.A + Δ)) atTop atTop :=
      Tendsto.const_mul_atTop hs (tendsto_atTop_add_const_left atTop pool.A tendsto_id)
    filter_upwards [tendsto_atTop.mp hlim (collateralCap pos params)] with Δ hle
    have hxeq : optimalTerminalStep (pool.sandwichMid Δ) params.ℓ = s * (pool.A + Δ) := by
      rw [optimalTerminalStep_def, CpmmPool.sandwichMid_A, CpmmPool.sandwichMid_γ, hγ]
      simp only [sub_zero, mul_one, one_mul]
      dsimp only [s]
      ring
    linarith
  filter_upwards [hΔ0, hΔcf, hB_le_b, hB_le_κb, hΓ_neg, hΛ_pos, hxc_le_xstar] with
    Δ hΔ hcf hBb hBκb hΓ hΛ hxstar
  have hhf : healthFactor pos (pool.sandwichMid Δ) ≤ params.CF :=
    (healthFactor_sandwichMid_le_CF_iff hpos hpool hparams hΔ.le).mpr hcf
  have hxb_top : fullDebtCapLiteral pos (pool.sandwichMid Δ) params = ⊤ := by
    rw [fullDebtCapLiteral_def, debtCapLiteral_def]
    dsimp only
    rw [CpmmPool.sandwichMid_γ, hγ]
    simp only [sub_zero, mul_one]
    rw [ite_eq_left_iff]
    intro hnot
    exfalso
    linarith
  refine ⟨hhf, hxb_top, ?_⟩
  rw [algoTotalLiquidated_def]
  have hcond : ¬(healthFactor pos (pool.sandwichMid Δ) > params.CF ∨
      (pool.sandwichMid Δ).γ ≥ feeThreshold params.ℓ) := by
    push Not
    refine ⟨hhf, ?_⟩
    rw [CpmmPool.sandwichMid_γ, hγ, feeThreshold_def]
    positivity
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond h))]
  have hxc_pos : 0 < collateralCap pos params := by
    rw [collateralCap_def]
    positivity
  have hmid_valid : (pool.sandwichMid Δ).Valid := CpmmPool.sandwichMid_valid hpool hΔ.le
  dsimp only
  rw [hxb_top, minRealWithTop_top]
  cases hcf_cap : closingFactorCap pos (pool.sandwichMid Δ) params with
  | top =>
    simp only [WithTop.map_top, minRealWithTop_top, add_zero]
  | coe r =>
    simp only [WithTop.map_coe]
    have hr_neg : r < 0 := by
      rw [closingFactorCap_def] at hcf_cap
      dsimp only at hcf_cap
      split_ifs at hcf_cap with hbad
      · exact absurd hcf_cap WithTop.top_ne_coe
      · have hr_eq : (cfLambda pos (pool.sandwichMid Δ) params +
              Real.sqrt (cfDiscriminant pos (pool.sandwichMid Δ) params)) /
            (2 * params.CF * cfGamma pos (pool.sandwichMid Δ) params) = r :=
          WithTop.coe_eq_coe.mp hcf_cap
        have hnum_pos : 0 < cfLambda pos (pool.sandwichMid Δ) params +
            Real.sqrt (cfDiscriminant pos (pool.sandwichMid Δ) params) := by
          linarith [Real.sqrt_nonneg (cfDiscriminant pos (pool.sandwichMid Δ) params)]
        have hden_neg : 2 * params.CF * cfGamma pos (pool.sandwichMid Δ) params < 0 := by
          nlinarith
        rw [← hr_eq]
        exact div_neg_of_pos_of_neg hnum_pos hden_neg
    have hr0 : max 0 r = 0 := max_eq_left hr_neg.le
    rw [hr0, minRealWithTop_coe, min_eq_right hxc_pos.le, zero_add]
    rw [ite_eq_left_iff.mpr fun h => False.elim (h hxc_pos)]
    have hpool0 : contPostPool (pool.sandwichMid Δ) params.ℓ 0 = pool.sandwichMid Δ := by
      rw [contPostPool_def, zero_mul, CpmmPool.swapA_zero _ hmid_valid.A_pos.ne']
    have hpos0 : contPostPosition pos (pool.sandwichMid Δ) params.ℓ 0 = pos := by
      ext <;> simp [contPostPosition_def, contDebtRepaid_def]
    have hxkb_top : debtCapLiteral pos (pool.sandwichMid Δ) params = ⊤ := by
      rw [debtCapLiteral_def]
      dsimp only
      rw [CpmmPool.sandwichMid_γ, hγ]
      simp only [sub_zero, mul_one]
      rw [ite_eq_left_iff]
      intro hnot
      exfalso
      linarith
    rw [hpool0, hpos0, hxkb_top, sub_zero, minRealWithTop_top, min_eq_left hxstar,
      max_eq_right hxc_pos.le]

/-- **Proposition 3 (Case `γ = 0` with endogenous liquidation size, `arxiv.tex:552`)**: On a
frictionless CPMM (`γ = 0`), when the attacker's intermediate liquidation size is determined
endogenously by Algorithm 1 (`algoTotalLiquidated pos (pool.sandwichMid Δ) params`), the limiting
MEV sandwich profit as `Δ → +∞` equals `B₀ * c / (A₀ + c)`. -/
theorem prop3_mev_limit_fee_zero_endogenous {pos : LendingPosition} (hpos : pos.Valid)
    (hc : 0 < pos.c) {pool : CpmmPool} (hpool : pool.Valid) (hγ : pool.γ = 0)
    {params : LiquidationParams} (hparams : params.Valid) (hℓ : 0 < params.ℓ) :
    Tendsto (mevSandwichProfit pos pool params
        (fun Δ => algoTotalLiquidated pos (pool.sandwichMid Δ) params))
      atTop (nhds (pool.B * pos.c / (pool.A + pos.c))) := by
  refine (prop3_mev_limit_fee_zero hpos hpool hγ hparams).congr' ?_
  filter_upwards [eventually_sandwichMid_full_collateral_regime hpos hc hpool hγ hparams hℓ] with
    Δ ⟨_, _, hliq⟩
  rw [mevSandwichProfit_def, mevSandwichProfitWith_def, mevSandwichProfit_def,
    mevSandwichProfitWith_def, hliq, collateralCap_def]

end Papers.arxiv_2602_12104

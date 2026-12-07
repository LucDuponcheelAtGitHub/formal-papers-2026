module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao, "Design of Transit Networks:
Global Optimization of Continuous Approximation Models via Geometric Programming",
arXiv:2603.16710 (v1), https://arxiv.org/abs/2603.16710v1. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuum Approximation Transit Network Design: Core Definitions

Foundational Lean 4 formalization of the continuum approximation (CA) grid-based transit network
design model from Section 2.1–2.3 and Appendix A of Mao, Gu, Fan, Jin, and Zhao
(`arXiv:2603.16710v1`).

## Main declarations

- **Operational directions**: `TransitNetwork.Direction`, `TransitNetwork.Direction.perp`,
  `TransitNetwork.Direction.isEW`, `TransitNetwork.Direction.isNS`,
  `TransitNetwork.sum_direction_eq`.
- **Model parameters & numerical benchmark**: `TransitNetwork.TransitParams`,
  `TransitNetwork.TransitParams.IsPos`, `TransitNetwork.paperBenchmarkParams`,
  `TransitNetwork.paperBenchmarkParams_isPos`, `TransitNetwork.paperBenchmarkParams_25_isPos`,
  `TransitNetwork.paperBenchmarkParams_20_isPos`, `TransitNetwork.paperBenchmarkParams_5_isPos`.
- **Exogenous passenger demand**: `TransitNetwork.DemandField`,
  `TransitNetwork.DemandField.IsNonnegOn`.
- **Transit network policy & constraints**: `TransitNetwork.TransitPolicy`,
  `TransitNetwork.TransitPolicy.vehicleFlow`, `TransitNetwork.TransitPolicy.IsPositiveOn`,
  `TransitNetwork.TransitPolicy.IsBidirectionalSymmetric`,
  `TransitNetwork.TransitPolicy.SatisfiesCapacity`.
- **Spatial integration**: `TransitNetwork.rectIntegral` and linearity, separability,
  congruence, monotonicity, nonnegativity, and positivity lemmas.
- **Section 2.2 cost metrics**: `TransitNetwork.lineLength`, `TransitNetwork.numStops`,
  `TransitNetwork.vehDist`, `TransitNetwork.vehTime`, `TransitNetwork.agencyCost`,
  `TransitNetwork.accessTime`, `TransitNetwork.waitTime`, `TransitNetwork.rideTime`,
  `TransitNetwork.transferCost`, `TransitNetwork.passengerCost`, `TransitNetwork.totalCost`,
  together with `_def` equations and nonnegativity theorems.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 2: `Direction`, `Direction.perp`, `Direction.isEW`,
    `Direction.isNS`, `TransitParams`.
  - Section 2.1: `DemandField`, `TransitPolicy`,
    `TransitPolicy.IsBidirectionalSymmetric`, `TransitPolicy.vehicleFlow`.
  - Section 2.2:
    `rectIntegral`, `lineLength`, `numStops`, `vehDist`, `vehTime`, `agencyCost`, `accessTime`,
    `waitTime`, `rideTime`, `transferCost`, `passengerCost`, `totalCost`.
  - Section 2.3: `TransitPolicy.SatisfiesCapacity`,
    `TransitPolicy.IsPositiveOn`.
  - Appendix A:
    `paperBenchmarkParams`, `paperBenchmarkParams_25_isPos`, `paperBenchmarkParams_20_isPos`,
    `paperBenchmarkParams_5_isPos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_16710

namespace TransitNetwork

/-! ### 1. Operational Directions -/

section Directions

/-- The four operational transit line directions $I = \{E, W, N, S\}$. -/
inductive Direction : Type
  | east
  | west
  | north
  | south
  deriving DecidableEq, Repr

namespace Direction

/-- Finite enumeration of the four operational directions. -/
instance instFintype : Fintype Direction :=
  ⟨{.east, .west, .north, .south}, fun d ↦ by cases d <;> simp⟩

/-- Perpendicular operational direction $\bar{i}$, pairing east/west with north/south. -/
@[expose] def perp : Direction → Direction
  | .east => .north
  | .west => .south
  | .north => .east
  | .south => .west

/-- Indicator for eastbound or westbound operational directions. -/
@[expose] def isEW : Direction → Bool
  | .east => true
  | .west => true
  | .north => false
  | .south => false

/-- Indicator for northbound or southbound operational directions. -/
@[expose] def isNS : Direction → Bool
  | .east => false
  | .west => false
  | .north => true
  | .south => true

@[simp] theorem perp_east : Direction.east.perp = .north := rfl
@[simp] theorem perp_west : Direction.west.perp = .south := rfl
@[simp] theorem perp_north : Direction.north.perp = .east := rfl
@[simp] theorem perp_south : Direction.south.perp = .west := rfl
@[simp] theorem perp_perp (d : Direction) : d.perp.perp = d := by cases d <;> rfl
@[simp] theorem isEW_east : Direction.east.isEW = true := rfl
@[simp] theorem isEW_west : Direction.west.isEW = true := rfl
@[simp] theorem isEW_north : Direction.north.isEW = false := rfl
@[simp] theorem isEW_south : Direction.south.isEW = false := rfl
@[simp] theorem isNS_east : Direction.east.isNS = false := rfl
@[simp] theorem isNS_west : Direction.west.isNS = false := rfl
@[simp] theorem isNS_north : Direction.north.isNS = true := rfl
@[simp] theorem isNS_south : Direction.south.isNS = true := rfl
@[simp] theorem isEW_perp (d : Direction) : d.perp.isEW = d.isNS := by cases d <;> rfl
@[simp] theorem isNS_perp (d : Direction) : d.perp.isNS = d.isEW := by cases d <;> rfl

/-- `isNS` is the Boolean negation of `isEW`. -/
theorem isNS_eq_not_isEW (d : Direction) : d.isNS = !d.isEW := by cases d <;> rfl

theorem isEW_iff (d : Direction) : d.isEW = true ↔ d = .east ∨ d = .west := by cases d <;> simp
theorem isNS_iff (d : Direction) : d.isNS = true ↔ d = .north ∨ d = .south := by cases d <;> simp

/-- `Direction.perp` is injective. -/
theorem perp_injective : Function.Injective Direction.perp := fun _ _ h ↦ by
  simpa using congrArg Direction.perp h

@[simp] theorem perp_inj {d₁ d₂ : Direction} : d₁.perp = d₂.perp ↔ d₁ = d₂ :=
  perp_injective.eq_iff

end Direction

@[simp] theorem sum_direction_eq {M : Type*} [AddCommMonoid M] (f : Direction → M) :
    (∑ i : Direction, f i) = f .east + f .west + f .north + f .south := by
  have h_univ : (Finset.univ : Finset Direction) = {.east, .west, .north, .south} := by
    ext d; cases d <;> simp
  rw [h_univ]; simp [add_assoc]

end Directions

/-! ### 2. Model Parameters and Benchmark Values -/

section Parameters

/-- Spatially invariant physical and economic parameters of the CA transit network model. -/
@[ext]
structure TransitParams where
  /-- Side length $|R|$ of the square city (`km`). -/
  sideLen : ℝ
  /-- Unit agency cost of line infrastructure length $\pi_l$ (`$/km`). -/
  unitLineCost : ℝ
  /-- Unit agency cost of a transit stop $\pi_s$ (`$`). -/
  unitStopCost : ℝ
  /-- Unit agency cost per vehicle-kilometer $\pi_k$ (`$/(veh * km)`). -/
  unitVehDistCost : ℝ
  /-- Unit agency cost per vehicle-hour $\pi_h$ (`$/(veh * hr)`). -/
  unitVehTimeCost : ℝ
  /-- Transit vehicle cruising speed $v$ (`km/hr`). -/
  cruiseSpeed : ℝ
  /-- Passenger walking speed $v_w$ (`km/hr`). -/
  walkSpeed : ℝ
  /-- Passenger capacity $C$ of a transit vehicle (`pas/veh`). -/
  vehCapacity : ℝ
  /-- Passengers' average value of time $\mu$ (`$/hr`). -/
  vot : ℝ
  /-- Perceived walking time multiplier $\beta_w$. -/
  walkFactor : ℝ
  /-- Fixed dwell delay per stop $\tau$ (`hr`). -/
  stopDelay : ℝ
  /-- Transfer penalty time per transfer $\sigma$ (`hr`). -/
  transferPenalty : ℝ

namespace TransitParams

/-- Sign conditions ensuring physical interpretability and nonvanishing denominators. -/
@[expose] def IsPos (p : TransitParams) : Prop :=
  0 < p.sideLen ∧ 0 ≤ p.unitLineCost ∧ 0 ≤ p.unitStopCost ∧ 0 ≤ p.unitVehDistCost ∧
    0 ≤ p.unitVehTimeCost ∧ 0 < p.cruiseSpeed ∧ 0 < p.walkSpeed ∧ 0 < p.vehCapacity ∧
    0 < p.vot ∧ 0 < p.walkFactor ∧ 0 ≤ p.stopDelay ∧ 0 ≤ p.transferPenalty

/-- Definitional unfolding of `TransitParams.IsPos`. -/
theorem isPos_def (p : TransitParams) :
    p.IsPos ↔
      0 < p.sideLen ∧ 0 ≤ p.unitLineCost ∧ 0 ≤ p.unitStopCost ∧ 0 ≤ p.unitVehDistCost ∧
        0 ≤ p.unitVehTimeCost ∧ 0 < p.cruiseSpeed ∧ 0 < p.walkSpeed ∧ 0 < p.vehCapacity ∧
        0 < p.vot ∧ 0 < p.walkFactor ∧ 0 ≤ p.stopDelay ∧ 0 ≤ p.transferPenalty := by rfl

@[simp, grind =] theorem isPos_iff (p : TransitParams) :
    p.IsPos ↔
      0 < p.sideLen ∧ 0 ≤ p.unitLineCost ∧ 0 ≤ p.unitStopCost ∧ 0 ≤ p.unitVehDistCost ∧
        0 ≤ p.unitVehTimeCost ∧ 0 < p.cruiseSpeed ∧ 0 < p.walkSpeed ∧ 0 < p.vehCapacity ∧
        0 < p.vot ∧ 0 < p.walkFactor ∧ 0 ≤ p.stopDelay ∧ 0 ≤ p.transferPenalty := Iff.rfl

namespace IsPos

theorem sideLen_pos {p : TransitParams} (hp : p.IsPos) : 0 < p.sideLen := hp.1
theorem sideLen_nonneg {p : TransitParams} (hp : p.IsPos) : 0 ≤ p.sideLen := hp.1.le
theorem unitLineCost_nonneg {p : TransitParams} (hp : p.IsPos) : 0 ≤ p.unitLineCost := hp.2.1
theorem unitStopCost_nonneg {p : TransitParams} (hp : p.IsPos) : 0 ≤ p.unitStopCost := hp.2.2.1
theorem unitVehDistCost_nonneg {p : TransitParams} (hp : p.IsPos) : 0 ≤ p.unitVehDistCost :=
  hp.2.2.2.1
theorem unitVehTimeCost_nonneg {p : TransitParams} (hp : p.IsPos) : 0 ≤ p.unitVehTimeCost :=
  hp.2.2.2.2.1
theorem cruiseSpeed_pos {p : TransitParams} (hp : p.IsPos) : 0 < p.cruiseSpeed := hp.2.2.2.2.2.1
theorem walkSpeed_pos {p : TransitParams} (hp : p.IsPos) : 0 < p.walkSpeed := hp.2.2.2.2.2.2.1
theorem vehCapacity_pos {p : TransitParams} (hp : p.IsPos) : 0 < p.vehCapacity :=
  hp.2.2.2.2.2.2.2.1
theorem vot_pos {p : TransitParams} (hp : p.IsPos) : 0 < p.vot := hp.2.2.2.2.2.2.2.2.1
theorem walkFactor_pos {p : TransitParams} (hp : p.IsPos) : 0 < p.walkFactor :=
  hp.2.2.2.2.2.2.2.2.2.1
theorem stopDelay_nonneg {p : TransitParams} (hp : p.IsPos) : 0 ≤ p.stopDelay :=
  hp.2.2.2.2.2.2.2.2.2.2.1
theorem transferPenalty_nonneg {p : TransitParams} (hp : p.IsPos) : 0 ≤ p.transferPenalty :=
  hp.2.2.2.2.2.2.2.2.2.2.2

end IsPos

end TransitParams

/-- Benchmark parameter values from Appendix A (`Tab_Model_Variables_Parameters`) parameterized by
passengers' average value of time `μ`. -/
@[expose] noncomputable def paperBenchmarkParams (μ : ℝ) : TransitParams where
  sideLen := 10
  unitLineCost := 0
  unitStopCost := 0
  unitVehDistCost := 2
  unitVehTimeCost := 40
  cruiseSpeed := 25
  walkSpeed := 2
  vehCapacity := 80
  vot := μ
  walkFactor := 2
  stopDelay := 30 / 3600
  transferPenalty := 60 / 3600

/-- Definitional unfolding of `paperBenchmarkParams`. -/
theorem paperBenchmarkParams_def (μ : ℝ) :
    paperBenchmarkParams μ =
      { sideLen := 10, unitLineCost := 0, unitStopCost := 0, unitVehDistCost := 2,
        unitVehTimeCost := 40, cruiseSpeed := 25, walkSpeed := 2, vehCapacity := 80,
        vot := μ, walkFactor := 2, stopDelay := 30 / 3600, transferPenalty := 60 / 3600 } := rfl

@[simp] theorem paperBenchmarkParams_sideLen (μ : ℝ) : (paperBenchmarkParams μ).sideLen = 10 := rfl
@[simp] theorem paperBenchmarkParams_unitLineCost (μ : ℝ) :
    (paperBenchmarkParams μ).unitLineCost = 0 := rfl
@[simp] theorem paperBenchmarkParams_unitStopCost (μ : ℝ) :
    (paperBenchmarkParams μ).unitStopCost = 0 := rfl
@[simp] theorem paperBenchmarkParams_unitVehDistCost (μ : ℝ) :
    (paperBenchmarkParams μ).unitVehDistCost = 2 := rfl
@[simp] theorem paperBenchmarkParams_unitVehTimeCost (μ : ℝ) :
    (paperBenchmarkParams μ).unitVehTimeCost = 40 := rfl
@[simp] theorem paperBenchmarkParams_cruiseSpeed (μ : ℝ) :
    (paperBenchmarkParams μ).cruiseSpeed = 25 := rfl
@[simp] theorem paperBenchmarkParams_walkSpeed (μ : ℝ) :
    (paperBenchmarkParams μ).walkSpeed = 2 := rfl
@[simp] theorem paperBenchmarkParams_vehCapacity (μ : ℝ) :
    (paperBenchmarkParams μ).vehCapacity = 80 := rfl
@[simp] theorem paperBenchmarkParams_vot (μ : ℝ) : (paperBenchmarkParams μ).vot = μ := rfl
@[simp] theorem paperBenchmarkParams_walkFactor (μ : ℝ) :
    (paperBenchmarkParams μ).walkFactor = 2 := rfl
@[simp] theorem paperBenchmarkParams_stopDelay (μ : ℝ) :
    (paperBenchmarkParams μ).stopDelay = 30 / 3600 := rfl
@[simp] theorem paperBenchmarkParams_transferPenalty (μ : ℝ) :
    (paperBenchmarkParams μ).transferPenalty = 60 / 3600 := rfl

/-- The benchmark parameter choice satisfies `TransitParams.IsPos` whenever `0 < μ`. -/
theorem paperBenchmarkParams_isPos {μ : ℝ} (hμ : 0 < μ) : (paperBenchmarkParams μ).IsPos := by
  rw [TransitParams.isPos_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hμ, by norm_num, by norm_num, by norm_num⟩

/-- Benchmark parameter positivity for developed-region VOT `μ = 25`. -/
theorem paperBenchmarkParams_25_isPos : (paperBenchmarkParams 25).IsPos :=
  paperBenchmarkParams_isPos (by norm_num)

/-- Benchmark parameter positivity for moderately-developed-region VOT `μ = 20`. -/
theorem paperBenchmarkParams_20_isPos : (paperBenchmarkParams 20).IsPos :=
  paperBenchmarkParams_isPos (by norm_num)

/-- Benchmark parameter positivity for developing-region VOT `μ = 5`. -/
theorem paperBenchmarkParams_5_isPos : (paperBenchmarkParams 5).IsPos :=
  paperBenchmarkParams_isPos (by norm_num)

end Parameters

/-! ### 3. Exogenous Demand Field -/

section Demand

/-- Aggregated directional passenger demand densities at spatial location `(x, y)`. -/
@[ext]
structure DemandField where
  /-- Boarding passenger density $\lambda_{bo}^i(x, y)$. -/
  bo : Direction → ℝ × ℝ → ℝ
  /-- Alighting passenger density $\lambda_{al}^i(x, y)$. -/
  al : Direction → ℝ × ℝ → ℝ
  /-- On-board passenger flux density $\lambda_{fl}^i(x, y)$. -/
  fl : Direction → ℝ × ℝ → ℝ
  /-- Transferring passenger density $\lambda_{tr}^i(x, y)$. -/
  tr : Direction → ℝ × ℝ → ℝ

namespace DemandField

/-- Nonnegativity of all four demand density components on $[0, R]^2$ in every direction. -/
@[expose] def IsNonnegOn (lam : DemandField) (R : ℝ) : Prop :=
  ∀ i x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R →
    0 ≤ lam.bo i (x, y) ∧ 0 ≤ lam.al i (x, y) ∧ 0 ≤ lam.fl i (x, y) ∧ 0 ≤ lam.tr i (x, y)

/-- Definitional unfolding of `DemandField.IsNonnegOn`. -/
theorem isNonnegOn_def (lam : DemandField) (R : ℝ) :
    lam.IsNonnegOn R ↔
      ∀ i x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R →
        0 ≤ lam.bo i (x, y) ∧ 0 ≤ lam.al i (x, y) ∧ 0 ≤ lam.fl i (x, y) ∧ 0 ≤ lam.tr i (x, y) :=
  Iff.rfl

@[simp, grind =] theorem isNonnegOn_iff (lam : DemandField) (R : ℝ) :
    lam.IsNonnegOn R ↔
      ∀ i x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R →
        0 ≤ lam.bo i (x, y) ∧ 0 ≤ lam.al i (x, y) ∧ 0 ≤ lam.fl i (x, y) ∧ 0 ≤ lam.tr i (x, y) :=
  Iff.rfl

namespace IsNonnegOn

theorem bo_nonneg {lam : DemandField} {R : ℝ} (hlam : lam.IsNonnegOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 ≤ lam.bo i (x, y) := (hlam i x y hx hy).1
theorem al_nonneg {lam : DemandField} {R : ℝ} (hlam : lam.IsNonnegOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 ≤ lam.al i (x, y) := (hlam i x y hx hy).2.1
theorem fl_nonneg {lam : DemandField} {R : ℝ} (hlam : lam.IsNonnegOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 ≤ lam.fl i (x, y) := (hlam i x y hx hy).2.2.1
theorem tr_nonneg {lam : DemandField} {R : ℝ} (hlam : lam.IsNonnegOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 ≤ lam.tr i (x, y) := (hlam i x y hx hy).2.2.2

end IsNonnegOn

end DemandField

end Demand

/-! ### 4. Decision Variables, Vehicle Flow, and Model Constraints -/

section Policy

/-- Spatial transit network design policy: line density $\delta_i(x, y)$ and headway $h_i(x, y)$. -/
@[ext]
structure TransitPolicy where
  /-- Line density $\delta_i(x, y)$ in direction $i$ at $(x, y)$ (`1/km`). -/
  density : Direction → ℝ × ℝ → ℝ
  /-- Service headway $h_i(x, y)$ in direction $i$ at $(x, y)$ (`hr/veh`). -/
  headway : Direction → ℝ × ℝ → ℝ

namespace TransitPolicy

/-- Vehicle flow $q_i(x, y) = \delta_i(x, y) / h_i(x, y)$ (`Eq_Vehicle_Flow`). -/
@[expose] noncomputable def vehicleFlow (pol : TransitPolicy) (i : Direction) (xy : ℝ × ℝ) : ℝ :=
  pol.density i xy / pol.headway i xy

/-- Definitional unfolding of `TransitPolicy.vehicleFlow` (`Eq_Vehicle_Flow`). -/
theorem vehicleFlow_def (pol : TransitPolicy) (i : Direction) (xy : ℝ × ℝ) :
    pol.vehicleFlow i xy = pol.density i xy / pol.headway i xy := rfl

/-- Strict positivity constraint $\delta_i(x, y), h_i(x, y) > 0$ on $[0, R]^2$
(`Eq_constrant_non_negative`). -/
@[expose] def IsPositiveOn (pol : TransitPolicy) (R : ℝ) : Prop :=
  ∀ i x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R →
    0 < pol.density i (x, y) ∧ 0 < pol.headway i (x, y)

/-- Definitional unfolding of `TransitPolicy.IsPositiveOn`. -/
theorem isPositiveOn_def (pol : TransitPolicy) (R : ℝ) :
    pol.IsPositiveOn R ↔
      ∀ i x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R →
        0 < pol.density i (x, y) ∧ 0 < pol.headway i (x, y) := by rfl

@[simp, grind =] theorem isPositiveOn_iff (pol : TransitPolicy) (R : ℝ) :
    pol.IsPositiveOn R ↔
      ∀ i x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R →
        0 < pol.density i (x, y) ∧ 0 < pol.headway i (x, y) := Iff.rfl

namespace IsPositiveOn

theorem density_pos {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 < pol.density i (x, y) := (hpol i x y hx hy).1
theorem headway_pos {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 < pol.headway i (x, y) := (hpol i x y hx hy).2
theorem density_nonneg {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 ≤ pol.density i (x, y) := (hpol.density_pos i hx hy).le
theorem headway_nonneg {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 ≤ pol.headway i (x, y) := (hpol.headway_pos i hx hy).le
theorem density_ne_zero {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    pol.density i (x, y) ≠ 0 := (hpol.density_pos i hx hy).ne'
theorem headway_ne_zero {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    pol.headway i (x, y) ≠ 0 := (hpol.headway_pos i hx hy).ne'

end IsPositiveOn

/-- Vehicle flow is strictly positive on $[0, R]^2$ whenever line density and headway are
strictly positive on $[0, R]^2$. -/
theorem vehicleFlow_pos {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 < pol.vehicleFlow i (x, y) := by
  rw [vehicleFlow_def]
  exact div_pos (hpol.density_pos i hx hy) (hpol.headway_pos i hx hy)

/-- Vehicle flow is nonnegative on $[0, R]^2$ for positive policies. -/
theorem vehicleFlow_nonneg {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    0 ≤ pol.vehicleFlow i (x, y) := (vehicleFlow_pos hpol i hx hy).le

/-- Vehicle flow is nonzero on $[0, R]^2$ for positive policies. -/
theorem vehicleFlow_ne_zero {pol : TransitPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    (i : Direction) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    pol.vehicleFlow i (x, y) ≠ 0 := (vehicleFlow_pos hpol i hx hy).ne'

/-- Bidirectional symmetry of transit lines: $\delta_E = \delta_W$, $\delta_N = \delta_S$,
$h_E = h_W$, and $h_N = h_S$. -/
@[expose]
def IsBidirectionalSymmetric (pol : TransitPolicy) : Prop :=
  (∀ xy, pol.density .east xy = pol.density .west xy) ∧
    (∀ xy, pol.density .north xy = pol.density .south xy) ∧
    (∀ xy, pol.headway .east xy = pol.headway .west xy) ∧
    (∀ xy, pol.headway .north xy = pol.headway .south xy)

/-- Definitional unfolding of `TransitPolicy.IsBidirectionalSymmetric`. -/
theorem isBidirectionalSymmetric_def (pol : TransitPolicy) :
    pol.IsBidirectionalSymmetric ↔
      (∀ xy, pol.density .east xy = pol.density .west xy) ∧
        (∀ xy, pol.density .north xy = pol.density .south xy) ∧
        (∀ xy, pol.headway .east xy = pol.headway .west xy) ∧
        (∀ xy, pol.headway .north xy = pol.headway .south xy) := by rfl

@[simp, grind =] theorem isBidirectionalSymmetric_iff (pol : TransitPolicy) :
    pol.IsBidirectionalSymmetric ↔
      (∀ xy, pol.density .east xy = pol.density .west xy) ∧
        (∀ xy, pol.density .north xy = pol.density .south xy) ∧
        (∀ xy, pol.headway .east xy = pol.headway .west xy) ∧
        (∀ xy, pol.headway .north xy = pol.headway .south xy) := by rfl

namespace IsBidirectionalSymmetric

theorem density_east_eq_west {pol : TransitPolicy} (h : pol.IsBidirectionalSymmetric)
    (xy : ℝ × ℝ) : pol.density .east xy = pol.density .west xy := h.1 xy
theorem density_north_eq_south {pol : TransitPolicy} (h : pol.IsBidirectionalSymmetric)
    (xy : ℝ × ℝ) : pol.density .north xy = pol.density .south xy := h.2.1 xy
theorem headway_east_eq_west {pol : TransitPolicy} (h : pol.IsBidirectionalSymmetric)
    (xy : ℝ × ℝ) : pol.headway .east xy = pol.headway .west xy := h.2.2.1 xy
theorem headway_north_eq_south {pol : TransitPolicy} (h : pol.IsBidirectionalSymmetric)
    (xy : ℝ × ℝ) : pol.headway .north xy = pol.headway .south xy := h.2.2.2 xy

theorem vehicleFlow_east_eq_west {pol : TransitPolicy} (h : pol.IsBidirectionalSymmetric)
    (xy : ℝ × ℝ) : pol.vehicleFlow .east xy = pol.vehicleFlow .west xy := by
  rw [vehicleFlow_def, vehicleFlow_def, h.density_east_eq_west, h.headway_east_eq_west]

theorem vehicleFlow_north_eq_south {pol : TransitPolicy} (h : pol.IsBidirectionalSymmetric)
    (xy : ℝ × ℝ) : pol.vehicleFlow .north xy = pol.vehicleFlow .south xy := by
  rw [vehicleFlow_def, vehicleFlow_def, h.density_north_eq_south, h.headway_north_eq_south]

end IsBidirectionalSymmetric

/-- Vehicle capacity constraint $\lambda_{fl}^i(x, y) / q_i(x, y) \le C$ on $[0, |R|]^2$
(`Eq_constrant_capacity`). -/
@[expose]
def SatisfiesCapacity (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) : Prop :=
  ∀ i x y, x ∈ Set.Icc 0 p.sideLen → y ∈ Set.Icc 0 p.sideLen →
    lam.fl i (x, y) / pol.vehicleFlow i (x, y) ≤ p.vehCapacity

/-- Definitional unfolding of `TransitPolicy.SatisfiesCapacity`. -/
theorem satisfiesCapacity_def (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    pol.SatisfiesCapacity p lam ↔
      ∀ i x y, x ∈ Set.Icc 0 p.sideLen → y ∈ Set.Icc 0 p.sideLen →
        lam.fl i (x, y) / pol.vehicleFlow i (x, y) ≤ p.vehCapacity := by rfl

@[simp, grind =] theorem satisfiesCapacity_iff (p : TransitParams) (lam : DemandField)
    (pol : TransitPolicy) :
    pol.SatisfiesCapacity p lam ↔
      ∀ i x y, x ∈ Set.Icc 0 p.sideLen → y ∈ Set.Icc 0 p.sideLen →
        lam.fl i (x, y) / pol.vehicleFlow i (x, y) ≤ p.vehCapacity := by rfl

/-- Multiplication form of the capacity constraint for positive policies. -/
theorem satisfiesCapacity_iff_le_mul {p : TransitParams} {lam : DemandField}
    {pol : TransitPolicy} (hpol : pol.IsPositiveOn p.sideLen) :
    pol.SatisfiesCapacity p lam ↔
      ∀ i x y, x ∈ Set.Icc 0 p.sideLen → y ∈ Set.Icc 0 p.sideLen →
        lam.fl i (x, y) ≤ p.vehCapacity * pol.vehicleFlow i (x, y) := by
  rw [satisfiesCapacity_iff]
  exact ⟨fun h i x y hx hy ↦ (div_le_iff₀ (vehicleFlow_pos hpol i hx hy)).mp (h i x y hx hy),
    fun h i x y hx hy ↦ (div_le_iff₀ (vehicleFlow_pos hpol i hx hy)).mpr (h i x y hx hy)⟩

/-- Line-density and headway multiplication form of the capacity constraint for positive
policies. -/
theorem satisfiesCapacity_iff_mul_le_mul {p : TransitParams} {lam : DemandField}
    {pol : TransitPolicy} (hpol : pol.IsPositiveOn p.sideLen) :
    pol.SatisfiesCapacity p lam ↔
      ∀ i x y, x ∈ Set.Icc 0 p.sideLen → y ∈ Set.Icc 0 p.sideLen →
        lam.fl i (x, y) * pol.headway i (x, y) ≤ p.vehCapacity * pol.density i (x, y) := by
  rw [satisfiesCapacity_iff_le_mul hpol]
  refine ⟨fun h i x y hx hy ↦ ?_, fun h i x y hx hy ↦ ?_⟩
  · have hq := h i x y hx hy
    rw [vehicleFlow_def, mul_div_assoc'] at hq
    exact (le_div_iff₀ (hpol.headway_pos i hx hy)).mp hq
  · rw [vehicleFlow_def, mul_div_assoc']
    exact (le_div_iff₀ (hpol.headway_pos i hx hy)).mpr (h i x y hx hy)

/-- Normalized geometric-programming capacity inequality
$\lambda_{fl}^i(x, y) / (C \cdot q_i(x, y)) \le 1$. -/
theorem satisfiesCapacity_iff_div_le_one {p : TransitParams} {lam : DemandField}
    {pol : TransitPolicy} (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen) :
    pol.SatisfiesCapacity p lam ↔
      ∀ i x y, x ∈ Set.Icc 0 p.sideLen → y ∈ Set.Icc 0 p.sideLen →
        lam.fl i (x, y) / (p.vehCapacity * pol.vehicleFlow i (x, y)) ≤ 1 := by
  rw [satisfiesCapacity_iff_le_mul hpol]
  refine ⟨fun h i x y hx hy ↦ ?_, fun h i x y hx hy ↦ ?_⟩
  · have hpos := mul_pos hp.vehCapacity_pos (vehicleFlow_pos hpol i hx hy)
    simpa [one_mul] using (div_le_iff₀ hpos).mpr (by simpa [one_mul] using h i x y hx hy)
  · have hpos := mul_pos hp.vehCapacity_pos (vehicleFlow_pos hpol i hx hy)
    simpa [one_mul] using (div_le_iff₀ hpos).mp (h i x y hx hy)

/-- Monomial geometric-programming capacity inequality
$\lambda_{fl}^i(x, y) h_i(x, y) / (C \delta_i(x, y)) \le 1$. -/
theorem satisfiesCapacity_iff_monomial_le_one {p : TransitParams} {lam : DemandField}
    {pol : TransitPolicy} (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen) :
    pol.SatisfiesCapacity p lam ↔
      ∀ i x y, x ∈ Set.Icc 0 p.sideLen → y ∈ Set.Icc 0 p.sideLen →
        (lam.fl i (x, y) * pol.headway i (x, y)) / (p.vehCapacity * pol.density i (x, y)) ≤ 1 := by
  rw [satisfiesCapacity_iff_mul_le_mul hpol]
  refine ⟨fun h i x y hx hy ↦ ?_, fun h i x y hx hy ↦ ?_⟩
  · have hpos := mul_pos hp.vehCapacity_pos (hpol.density_pos i hx hy)
    simpa [one_mul] using (div_le_iff₀ hpos).mpr (by simpa [one_mul] using h i x y hx hy)
  · have hpos := mul_pos hp.vehCapacity_pos (hpol.density_pos i hx hy)
    simpa [one_mul] using (div_le_iff₀ hpos).mp (h i x y hx hy)

end TransitPolicy

end Policy

/-! ### 5. Rectangular Spatial Integral -/

section SpatialIntegral

/-- Iterated integral $\int_{y=0}^{R} \int_{x=0}^{R} f(x, y) \, dx \, dy$ over the square
$[0, R]^2$. -/
@[expose]
noncomputable def rectIntegral (R : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..R, ∫ x in (0 : ℝ)..R, f (x, y)

/-- Definitional unfolding of `rectIntegral`. -/
theorem rectIntegral_def (R : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral R f = ∫ y in (0 : ℝ)..R, ∫ x in (0 : ℝ)..R, f (x, y) := rfl

@[simp] theorem rectIntegral_zero (R : ℝ) : rectIntegral R (fun _ ↦ 0) = 0 := by
  simp [rectIntegral_def]

/-- Rectangular integral of a constant function equals $R^2 c$. -/
theorem rectIntegral_const (R c : ℝ) : rectIntegral R (fun _ ↦ c) = R ^ 2 * c := by
  rw [rectIntegral_def]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

@[simp] theorem rectIntegral_const_mul (R c : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral R (fun xy ↦ c * f xy) = c * rectIntegral R f := by simp [rectIntegral_def]

@[simp] theorem rectIntegral_mul_const (R c : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral R (fun xy ↦ f xy * c) = rectIntegral R f * c := by simp [rectIntegral_def]

@[simp] theorem rectIntegral_div (R c : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral R (fun xy ↦ f xy / c) = rectIntegral R f / c := by simp [rectIntegral_def]

@[simp] theorem rectIntegral_neg (R : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral R (fun xy ↦ -f xy) = -rectIntegral R f := by simp [rectIntegral_def]

/-- Rectangular integral of a function depending only on the first coordinate `x`. -/
theorem rectIntegral_fst (R : ℝ) (f : ℝ → ℝ) :
    rectIntegral R (fun xy ↦ f xy.1) = R * ∫ x in (0 : ℝ)..R, f x := by
  rw [rectIntegral_def]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Rectangular integral of a function depending only on the second coordinate `y`. -/
theorem rectIntegral_snd (R : ℝ) (g : ℝ → ℝ) :
    rectIntegral R (fun xy ↦ g xy.2) = R * ∫ y in (0 : ℝ)..R, g y := by
  rw [rectIntegral_def]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_mul_const, mul_comm R]

/-- Rectangular integral of a separated product $f(x) g(y)$. -/
theorem rectIntegral_sep_mul (R : ℝ) (f g : ℝ → ℝ) :
    rectIntegral R (fun xy ↦ f xy.1 * g xy.2) =
      (∫ x in (0 : ℝ)..R, f x) * (∫ y in (0 : ℝ)..R, g y) := by
  rw [rectIntegral_def]
  simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Factoring a `y`-only multiplier out of the inner `x`-integral in `rectIntegral`. -/
theorem rectIntegral_mul_snd (R : ℝ) (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ) :
    rectIntegral R (fun xy ↦ f xy * g xy.2) =
      ∫ y in (0 : ℝ)..R, (∫ x in (0 : ℝ)..R, f (x, y)) * g y := by
  rw [rectIntegral_def]; simp only [intervalIntegral.integral_mul_const]

/-- Factoring a left `y`-only multiplier out of the inner `x`-integral in `rectIntegral`. -/
theorem rectIntegral_snd_mul (R : ℝ) (g : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral R (fun xy ↦ g xy.2 * f xy) =
      ∫ y in (0 : ℝ)..R, g y * ∫ x in (0 : ℝ)..R, f (x, y) := by
  rw [rectIntegral_def]; simp only [intervalIntegral.integral_const_mul]

/-- Congruence for `rectIntegral` on `Set.uIcc 0 R ×ˢ Set.uIcc 0 R`. -/
theorem rectIntegral_congr {R : ℝ} {f g : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ Set.uIcc 0 R, ∀ y ∈ Set.uIcc 0 R, f (x, y) = g (x, y)) :
    rectIntegral R f = rectIntegral R g := by
  rw [rectIntegral_def, rectIntegral_def]
  exact intervalIntegral.integral_congr fun y hy ↦
    intervalIntegral.integral_congr fun x hx ↦ h x hx y hy

/-- Congruence for `rectIntegral` on `Set.Icc 0 R ×ˢ Set.Icc 0 R` when `0 ≤ R`. -/
theorem rectIntegral_congr_Icc {R : ℝ} (hR : 0 ≤ R) {f g : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, f (x, y) = g (x, y)) :
    rectIntegral R f = rectIntegral R g :=
  rectIntegral_congr fun x hx y hy ↦ by
    rw [Set.uIcc_of_le hR] at hx hy; exact h x hx y hy

/-- Additivity of `rectIntegral` under inner and outer interval integrability. -/
theorem rectIntegral_add {R : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf_x : ∀ y ∈ Set.uIcc 0 R, IntervalIntegrable (fun x ↦ f (x, y)) MeasureTheory.volume 0 R)
    (hg_x : ∀ y ∈ Set.uIcc 0 R, IntervalIntegrable (fun x ↦ g (x, y)) MeasureTheory.volume 0 R)
    (hf_y : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, f (x, y)) MeasureTheory.volume 0 R)
    (hg_y : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, g (x, y)) MeasureTheory.volume 0 R) :
    rectIntegral R (fun xy ↦ f xy + g xy) = rectIntegral R f + rectIntegral R g := by
  rw [rectIntegral_def, rectIntegral_def, rectIntegral_def]
  have hinner :
      (∫ y in (0 : ℝ)..R, ∫ x in (0 : ℝ)..R, f (x, y) + g (x, y)) =
        ∫ y in (0 : ℝ)..R, (∫ x in (0 : ℝ)..R, f (x, y)) + ∫ x in (0 : ℝ)..R, g (x, y) :=
    intervalIntegral.integral_congr fun y hy ↦ intervalIntegral.integral_add (hf_x y hy) (hg_x y hy)
  rw [hinner, intervalIntegral.integral_add hf_y hg_y]

/-- Linearity with subtraction for `rectIntegral` under inner and outer interval integrability. -/
theorem rectIntegral_sub {R : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf_x : ∀ y ∈ Set.uIcc 0 R, IntervalIntegrable (fun x ↦ f (x, y)) MeasureTheory.volume 0 R)
    (hg_x : ∀ y ∈ Set.uIcc 0 R, IntervalIntegrable (fun x ↦ g (x, y)) MeasureTheory.volume 0 R)
    (hf_y : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, f (x, y)) MeasureTheory.volume 0 R)
    (hg_y : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, g (x, y)) MeasureTheory.volume 0 R) :
    rectIntegral R (fun xy ↦ f xy - g xy) = rectIntegral R f - rectIntegral R g := by
  rw [rectIntegral_def, rectIntegral_def, rectIntegral_def]
  have hinner :
      (∫ y in (0 : ℝ)..R, ∫ x in (0 : ℝ)..R, f (x, y) - g (x, y)) =
        ∫ y in (0 : ℝ)..R, (∫ x in (0 : ℝ)..R, f (x, y)) - ∫ x in (0 : ℝ)..R, g (x, y) :=
    intervalIntegral.integral_congr fun y hy ↦ intervalIntegral.integral_sub (hf_x y hy) (hg_x y hy)
  rw [hinner, intervalIntegral.integral_sub hf_y hg_y]

/-- Finite-sum linearity of `rectIntegral` under inner and outer interval integrability. -/
theorem rectIntegral_finsetSum {ι : Type*} (s : Finset ι) {R : ℝ} {f : ι → ℝ × ℝ → ℝ}
    (hf_x : ∀ i ∈ s, ∀ y ∈ Set.uIcc 0 R,
      IntervalIntegrable (fun x ↦ f i (x, y)) MeasureTheory.volume 0 R)
    (hf_y : ∀ i ∈ s,
      IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, f i (x, y)) MeasureTheory.volume 0 R) :
    rectIntegral R (fun xy ↦ ∑ i ∈ s, f i xy) = ∑ i ∈ s, rectIntegral R (f i) := by
  rw [rectIntegral_def]
  have hinner :
      (∫ y in (0 : ℝ)..R, ∫ x in (0 : ℝ)..R, ∑ i ∈ s, f i (x, y)) =
        ∫ y in (0 : ℝ)..R, ∑ i ∈ s, ∫ x in (0 : ℝ)..R, f i (x, y) :=
    intervalIntegral.integral_congr fun y hy ↦
      intervalIntegral.integral_finsetSum fun i hi ↦ hf_x i hi y hy
  rw [hinner, intervalIntegral.integral_finsetSum hf_y]
  rfl

/-- Parameter-dependent continuity of the inner interval integral for functions continuous on
`Set.uIcc 0 R ×ˢ Set.uIcc 0 R`. -/
theorem continuousOn_intervalIntegral_of_continuousOn {R : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 R ×ˢ Set.uIcc 0 R)) :
    ContinuousOn (fun y ↦ ∫ x in (0 : ℝ)..R, f (x, y)) (Set.uIcc 0 R) := by
  have huc : UniformContinuousOn f (Set.uIcc 0 R ×ˢ Set.uIcc 0 R) :=
    (isCompact_uIcc.prod isCompact_uIcc).uniformContinuousOn_of_continuous hf
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  have hε' : 0 < ε / (|R| + 1) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (|R| + 1)) hε'
  refine ⟨δ, hδ, fun y hy hy_dist ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub]
  · have hbound : ‖∫ x in (0 : ℝ)..R, f (x, y) - f (x, y₀)‖ ≤ (ε / (|R| + 1)) * |R - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      have hx' : x ∈ Set.uIcc 0 R := Set.uIoc_subset_uIcc hx
      have hd : dist (x, y) (x, y₀) < δ := by simpa [Prod.dist_eq, dist_self] using hy_dist
      simpa [Real.dist_eq, Real.norm_eq_abs] using
        (hdist (x, y) ⟨hx', hy⟩ (x, y₀) ⟨hx', hy₀⟩ hd).le
    rw [Real.norm_eq_abs, sub_zero] at hbound
    have hpos : 0 < |R| + 1 := by positivity
    exact hbound.trans_lt
      ((mul_lt_mul_of_pos_left (lt_add_one _) hε').trans_eq (div_mul_cancel₀ ε hpos.ne'))
  · exact (hf.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun x hx ↦ ⟨hx, hy⟩).intervalIntegrable
  · exact (hf.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun x hx ↦ ⟨hx, hy₀⟩).intervalIntegrable

private theorem intervalIntegrable_rect_inner_of_continuousOn {R : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 R ×ˢ Set.uIcc 0 R)) (y : ℝ) (hy : y ∈ Set.uIcc 0 R) :
    IntervalIntegrable (fun x ↦ f (x, y)) MeasureTheory.volume 0 R :=
  (hf.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
    fun _ hx ↦ ⟨hx, hy⟩).intervalIntegrable

private theorem intervalIntegrable_rect_outer_of_continuousOn {R : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 R ×ˢ Set.uIcc 0 R)) :
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, f (x, y)) MeasureTheory.volume 0 R :=
  (continuousOn_intervalIntegral_of_continuousOn hf).intervalIntegrable

/-- Additivity of `rectIntegral` for functions continuous on $[0, R]^2$ when $0 \le R$. -/
theorem rectIntegral_add_of_continuousOn {R : ℝ} (hR : 0 ≤ R) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 R ×ˢ Set.Icc 0 R))
    (hg : ContinuousOn g (Set.Icc 0 R ×ˢ Set.Icc 0 R)) :
    rectIntegral R (fun xy ↦ f xy + g xy) = rectIntegral R f + rectIntegral R g := by
  rw [← Set.uIcc_of_le hR] at hf hg
  exact rectIntegral_add
    (intervalIntegrable_rect_inner_of_continuousOn hf)
    (intervalIntegrable_rect_inner_of_continuousOn hg)
    (intervalIntegrable_rect_outer_of_continuousOn hf)
    (intervalIntegrable_rect_outer_of_continuousOn hg)

/-- Additivity of `rectIntegral` for globally continuous functions. -/
theorem rectIntegral_add_of_continuous (R : ℝ) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    rectIntegral R (fun xy ↦ f xy + g xy) = rectIntegral R f + rectIntegral R g :=
  rectIntegral_add
    (intervalIntegrable_rect_inner_of_continuousOn hf.continuousOn)
    (intervalIntegrable_rect_inner_of_continuousOn hg.continuousOn)
    (intervalIntegrable_rect_outer_of_continuousOn hf.continuousOn)
    (intervalIntegrable_rect_outer_of_continuousOn hg.continuousOn)

/-- Finite-sum linearity of `rectIntegral` for functions continuous on $[0, R]^2$. -/
theorem rectIntegral_finsetSum_of_continuousOn {ι : Type*} (s : Finset ι) {R : ℝ} (hR : 0 ≤ R)
    {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc 0 R ×ˢ Set.Icc 0 R)) :
    rectIntegral R (fun xy ↦ ∑ i ∈ s, f i xy) = ∑ i ∈ s, rectIntegral R (f i) := by
  have hf' : ∀ i ∈ s, ContinuousOn (f i) (Set.uIcc 0 R ×ˢ Set.uIcc 0 R) := fun i hi ↦ by
    simpa [Set.uIcc_of_le hR] using hf i hi
  exact rectIntegral_finsetSum s
    (fun i hi ↦ intervalIntegrable_rect_inner_of_continuousOn (hf' i hi))
    (fun i hi ↦ intervalIntegrable_rect_outer_of_continuousOn (hf' i hi))

/-- Nonnegativity of `rectIntegral` for nonnegative integrands on $[0, R]^2$ when $0 \le R$. -/
theorem rectIntegral_nonneg {R : ℝ} {f : ℝ × ℝ → ℝ} (hR : 0 ≤ R)
    (hf : ∀ x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R → 0 ≤ f (x, y)) :
    0 ≤ rectIntegral R f := by
  rw [rectIntegral_def]
  exact intervalIntegral.integral_nonneg hR fun y hy ↦
    intervalIntegral.integral_nonneg hR fun x hx ↦ hf x y hx hy

/-- Monotonicity of `rectIntegral` on $[0, R]^2$ under $0 \le R$ and integrability. -/
theorem rectIntegral_mono_on {R : ℝ} (hR : 0 ≤ R) {f g : ℝ × ℝ → ℝ}
    (hf_x : ∀ y ∈ Set.Icc 0 R, IntervalIntegrable (fun x ↦ f (x, y)) MeasureTheory.volume 0 R)
    (hg_x : ∀ y ∈ Set.Icc 0 R, IntervalIntegrable (fun x ↦ g (x, y)) MeasureTheory.volume 0 R)
    (hf_y : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, f (x, y)) MeasureTheory.volume 0 R)
    (hg_y : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..R, g (x, y)) MeasureTheory.volume 0 R)
    (hle : ∀ x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R → f (x, y) ≤ g (x, y)) :
    rectIntegral R f ≤ rectIntegral R g := by
  rw [rectIntegral_def, rectIntegral_def]
  refine intervalIntegral.integral_mono_on hR hf_y hg_y fun y hy ↦ ?_
  exact intervalIntegral.integral_mono_on hR (hf_x y hy) (hg_x y hy) fun x hx ↦ hle x y hx hy

/-- Strict positivity of `rectIntegral` for a continuous nonnegative integrand on $[0, R]^2$
($0 < R$) that is strictly positive at some point of $[0, R]^2$. -/
theorem rectIntegral_pos_of_continuousOn {R : ℝ} (hR : 0 < R) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 R ×ˢ Set.Icc 0 R))
    (hnonneg : ∀ x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R → 0 ≤ f (x, y))
    (hpos : ∃ x₀ ∈ Set.Icc 0 R, ∃ y₀ ∈ Set.Icc 0 R, 0 < f (x₀, y₀)) :
    0 < rectIntegral R f := by
  rw [rectIntegral_def]
  have hf' : ContinuousOn f (Set.uIcc 0 R ×ˢ Set.uIcc 0 R) := by
    simpa [Set.uIcc_of_le hR.le] using hf
  have hcont_outer : ContinuousOn (fun y ↦ ∫ x in (0 : ℝ)..R, f (x, y)) (Set.Icc 0 R) := by
    simpa [Set.uIcc_of_le hR.le] using continuousOn_intervalIntegral_of_continuousOn hf'
  have hnonneg_outer : ∀ y ∈ Set.Ioc 0 R, 0 ≤ ∫ x in (0 : ℝ)..R, f (x, y) := fun y hy ↦
    intervalIntegral.integral_nonneg hR.le fun x hx ↦ hnonneg x y hx (Set.Ioc_subset_Icc_self hy)
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hpos
  have hinner_pos : 0 < ∫ x in (0 : ℝ)..R, f (x, y₀) := by
    refine intervalIntegral.integral_pos hR ?_ ?_ ⟨x₀, hx₀, hxy₀⟩
    · exact hf.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun _ hx ↦ ⟨hx, hy₀⟩
    · exact fun x hx ↦ hnonneg x y₀ (Set.Ioc_subset_Icc_self hx) hy₀
  exact intervalIntegral.integral_pos hR hcont_outer hnonneg_outer ⟨y₀, hy₀, hinner_pos⟩

end SpatialIntegral

/-! ### 6. Section 2.2 Agency, Passenger, and Total Cost Metrics -/

section CostMetrics

/-- Total line infrastructure length $N_l$ (`Eq_Z_A_N_l`). -/
@[expose]
noncomputable def lineLength (p : TransitParams) (pol : TransitPolicy) : ℝ :=
  ∑ i : Direction, rectIntegral p.sideLen (pol.density i)

/-- Definitional unfolding of `lineLength` (`Eq_Z_A_N_l`). -/
theorem lineLength_def (p : TransitParams) (pol : TransitPolicy) :
    lineLength p pol = ∑ i : Direction, rectIntegral p.sideLen (pol.density i) := rfl

/-- Total number of transit stops $N_s$ (`Eq_Z_A_N_s`). -/
@[expose]
noncomputable def numStops (p : TransitParams) (pol : TransitPolicy) : ℝ :=
  ∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ pol.density i xy * pol.density i.perp xy)

/-- Definitional unfolding of `numStops` (`Eq_Z_A_N_s`). -/
theorem numStops_def (p : TransitParams) (pol : TransitPolicy) :
    numStops p pol =
      ∑ i : Direction,
        rectIntegral p.sideLen (fun xy ↦ pol.density i xy * pol.density i.perp xy) := rfl

/-- Total vehicle distance traveled $N_k$ (`Eq_Z_A_N_k`). -/
@[expose]
noncomputable def vehDist (p : TransitParams) (pol : TransitPolicy) : ℝ :=
  ∑ i : Direction, rectIntegral p.sideLen (pol.vehicleFlow i)

/-- Definitional unfolding of `vehDist` (`Eq_Z_A_N_k`). -/
theorem vehDist_def (p : TransitParams) (pol : TransitPolicy) :
    vehDist p pol = ∑ i : Direction, rectIntegral p.sideLen (pol.vehicleFlow i) := rfl

/-- Total vehicle time traveled $N_h$ (`Eq_Z_A_N_h`). -/
@[expose]
noncomputable def vehTime (p : TransitParams) (pol : TransitPolicy) : ℝ :=
  ∑ i : Direction, rectIntegral p.sideLen
    (fun xy ↦ pol.vehicleFlow i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.density i.perp xy))

/-- Definitional unfolding of `vehTime` (`Eq_Z_A_N_h`). -/
theorem vehTime_def (p : TransitParams) (pol : TransitPolicy) :
    vehTime p pol =
      ∑ i : Direction, rectIntegral p.sideLen
        (fun xy ↦
          pol.vehicleFlow i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.density i.perp xy)) :=
  rfl

/-- Agency cost $Z_A = \pi_l N_l + \pi_s N_s + \pi_k N_k + \pi_h N_h$ (`Eq_Z_A_total`). -/
@[expose]
noncomputable def agencyCost (p : TransitParams) (pol : TransitPolicy) : ℝ :=
  p.unitLineCost * lineLength p pol + p.unitStopCost * numStops p pol +
    p.unitVehDistCost * vehDist p pol + p.unitVehTimeCost * vehTime p pol

/-- Definitional unfolding of `agencyCost` (`Eq_Z_A_total`). -/
theorem agencyCost_def (p : TransitParams) (pol : TransitPolicy) :
    agencyCost p pol =
      p.unitLineCost * lineLength p pol + p.unitStopCost * numStops p pol +
        p.unitVehDistCost * vehDist p pol + p.unitVehTimeCost * vehTime p pol := rfl

/-- Passenger access and egress time $T_a$ (`Eq_Z_P_T_a`). -/
@[expose]
noncomputable def accessTime (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) : ℝ :=
  p.walkFactor * ∑ i : Direction, rectIntegral p.sideLen
    (fun xy ↦ (lam.bo i xy + lam.al i xy) *
      (1 / (4 * p.walkSpeed * pol.density i xy) +
        1 / (4 * p.walkSpeed * pol.density i.perp xy)))

/-- Definitional unfolding of `accessTime` (`Eq_Z_P_T_a`). -/
theorem accessTime_def (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    accessTime p lam pol =
      p.walkFactor * ∑ i : Direction, rectIntegral p.sideLen
        (fun xy ↦ (lam.bo i xy + lam.al i xy) *
          (1 / (4 * p.walkSpeed * pol.density i xy) +
            1 / (4 * p.walkSpeed * pol.density i.perp xy))) := rfl

/-- Passenger out-of-vehicle wait time $T_w$ (`Eq_Z_P_T_w`). -/
@[expose]
noncomputable def waitTime (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) : ℝ :=
  ∑ i : Direction, rectIntegral p.sideLen
    (fun xy ↦ (lam.bo i xy + lam.tr i xy) * (pol.headway i xy / 2))

/-- Definitional unfolding of `waitTime` (`Eq_Z_P_T_w`). -/
theorem waitTime_def (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    waitTime p lam pol =
      ∑ i : Direction, rectIntegral p.sideLen
        (fun xy ↦ (lam.bo i xy + lam.tr i xy) * (pol.headway i xy / 2)) := rfl

/-- Passenger in-vehicle ride time $T_r$ (`Eq_Z_P_T_r`). -/
@[expose]
noncomputable def rideTime (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) : ℝ :=
  ∑ i : Direction, rectIntegral p.sideLen
    (fun xy ↦ lam.fl i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.density i.perp xy))

/-- Definitional unfolding of `rideTime` (`Eq_Z_P_T_r`). -/
theorem rideTime_def (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    rideTime p lam pol =
      ∑ i : Direction, rectIntegral p.sideLen
        (fun xy ↦ lam.fl i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.density i.perp xy)) := rfl

/-- Passenger transfer penalty cost $T_t$ (`Eq_Z_P_T_t`). -/
@[expose]
noncomputable def transferCost (p : TransitParams) (lam : DemandField) : ℝ :=
  p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i)

/-- Definitional unfolding of `transferCost` (`Eq_Z_P_T_t`). -/
theorem transferCost_def (p : TransitParams) (lam : DemandField) :
    transferCost p lam = p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i) :=
  rfl

/-- Total passenger cost $Z_P = T_a + T_w + T_r + T_t$ (`Eq_Z_P_total`). -/
@[expose]
noncomputable def passengerCost (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    ℝ :=
  accessTime p lam pol + waitTime p lam pol + rideTime p lam pol + transferCost p lam

/-- Definitional unfolding of `passengerCost` (`Eq_Z_P_total`). -/
theorem passengerCost_def (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    passengerCost p lam pol =
      accessTime p lam pol + waitTime p lam pol + rideTime p lam pol + transferCost p lam := rfl

/-- Total system cost $Z = \frac{1}{\mu} Z_A + Z_P$ (`Eq_Z`). -/
@[expose]
noncomputable def totalCost (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) : ℝ :=
  1 / p.vot * agencyCost p pol + passengerCost p lam pol

/-- Definitional unfolding of `totalCost` (`Eq_Z`). -/
theorem totalCost_def (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    totalCost p lam pol = 1 / p.vot * agencyCost p pol + passengerCost p lam pol := rfl

/-- Division form $Z = Z_A / \mu + Z_P$ of `totalCost`. -/
theorem totalCost_eq_div (p : TransitParams) (lam : DemandField) (pol : TransitPolicy) :
    totalCost p lam pol = agencyCost p pol / p.vot + passengerCost p lam pol := by
  rw [totalCost_def p lam pol, one_div_mul_eq_div]

/-- Nonnegativity of `lineLength` for positive parameters and positive policies. -/
theorem lineLength_nonneg {p : TransitParams} {pol : TransitPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen) : 0 ≤ lineLength p pol := by
  rw [lineLength_def]
  exact Finset.sum_nonneg fun i _ ↦ rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦
    hpol.density_nonneg i hx hy

/-- Nonnegativity of `numStops` for positive parameters and positive policies. -/
theorem numStops_nonneg {p : TransitParams} {pol : TransitPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen) : 0 ≤ numStops p pol := by
  rw [numStops_def]
  exact Finset.sum_nonneg fun i _ ↦ rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦
    mul_nonneg (hpol.density_nonneg i hx hy) (hpol.density_nonneg i.perp hx hy)

/-- Nonnegativity of `vehDist` for positive parameters and positive policies. -/
theorem vehDist_nonneg {p : TransitParams} {pol : TransitPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen) : 0 ≤ vehDist p pol := by
  rw [vehDist_def]
  exact Finset.sum_nonneg fun i _ ↦ rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦
    TransitPolicy.vehicleFlow_nonneg hpol i hx hy

/-- Nonnegativity of `vehTime` for positive parameters and positive policies. -/
theorem vehTime_nonneg {p : TransitParams} {pol : TransitPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen) : 0 ≤ vehTime p pol := by
  rw [vehTime_def]
  refine Finset.sum_nonneg fun i _ ↦ rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦ ?_
  exact mul_nonneg (TransitPolicy.vehicleFlow_nonneg hpol i hx hy)
    (add_nonneg (one_div_nonneg.mpr hp.cruiseSpeed_pos.le)
      (mul_nonneg hp.stopDelay_nonneg (hpol.density_nonneg i.perp hx hy)))

/-- Nonnegativity of `agencyCost` for positive parameters and positive policies. -/
theorem agencyCost_nonneg {p : TransitParams} {pol : TransitPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen) : 0 ≤ agencyCost p pol := by
  rw [agencyCost_def]
  exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hp.unitLineCost_nonneg (lineLength_nonneg hp hpol))
      (mul_nonneg hp.unitStopCost_nonneg (numStops_nonneg hp hpol)))
    (mul_nonneg hp.unitVehDistCost_nonneg (vehDist_nonneg hp hpol)))
    (mul_nonneg hp.unitVehTimeCost_nonneg (vehTime_nonneg hp hpol))

/-- Nonnegativity of `accessTime` for positive parameters, nonnegative demand, and positive
policies. -/
theorem accessTime_nonneg {p : TransitParams} {lam : DemandField} {pol : TransitPolicy}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) (hpol : pol.IsPositiveOn p.sideLen) :
    0 ≤ accessTime p lam pol := by
  rw [accessTime_def]
  refine mul_nonneg hp.walkFactor_pos.le (Finset.sum_nonneg fun i _ ↦
    rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦ ?_)
  refine mul_nonneg (add_nonneg (hlam.bo_nonneg i hx hy) (hlam.al_nonneg i hx hy)) ?_
  refine add_nonneg ?_ ?_
  · exact one_div_nonneg.mpr
      (mul_nonneg (mul_nonneg (by norm_num) hp.walkSpeed_pos.le) (hpol.density_nonneg i hx hy))
  · exact one_div_nonneg.mpr
      (mul_nonneg (mul_nonneg (by norm_num) hp.walkSpeed_pos.le) (hpol.density_nonneg i.perp hx hy))

/-- Nonnegativity of `waitTime` for positive parameters, nonnegative demand, and positive
policies. -/
theorem waitTime_nonneg {p : TransitParams} {lam : DemandField} {pol : TransitPolicy}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) (hpol : pol.IsPositiveOn p.sideLen) :
    0 ≤ waitTime p lam pol := by
  rw [waitTime_def]
  refine Finset.sum_nonneg fun i _ ↦ rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦ ?_
  exact mul_nonneg (add_nonneg (hlam.bo_nonneg i hx hy) (hlam.tr_nonneg i hx hy))
    (div_nonneg (hpol.headway_nonneg i hx hy) (by norm_num))

/-- Nonnegativity of `rideTime` for positive parameters, nonnegative demand, and positive
policies. -/
theorem rideTime_nonneg {p : TransitParams} {lam : DemandField} {pol : TransitPolicy}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) (hpol : pol.IsPositiveOn p.sideLen) :
    0 ≤ rideTime p lam pol := by
  rw [rideTime_def]
  refine Finset.sum_nonneg fun i _ ↦ rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦ ?_
  exact mul_nonneg (hlam.fl_nonneg i hx hy) (add_nonneg (one_div_nonneg.mpr hp.cruiseSpeed_pos.le)
    (mul_nonneg hp.stopDelay_nonneg (hpol.density_nonneg i.perp hx hy)))

/-- Nonnegativity of `transferCost` for positive parameters and nonnegative demand. -/
theorem transferCost_nonneg {p : TransitParams} {lam : DemandField}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) : 0 ≤ transferCost p lam := by
  rw [transferCost_def]
  exact mul_nonneg hp.transferPenalty_nonneg (Finset.sum_nonneg fun i _ ↦
    rectIntegral_nonneg hp.sideLen_nonneg fun _ _ hx hy ↦ hlam.tr_nonneg i hx hy)

/-- Nonnegativity of `passengerCost` for positive parameters, nonnegative demand, and positive
policies. -/
theorem passengerCost_nonneg {p : TransitParams} {lam : DemandField} {pol : TransitPolicy}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) (hpol : pol.IsPositiveOn p.sideLen) :
    0 ≤ passengerCost p lam pol := by
  rw [passengerCost_def]
  exact add_nonneg (add_nonneg (add_nonneg
      (accessTime_nonneg hp hlam hpol) (waitTime_nonneg hp hlam hpol))
    (rideTime_nonneg hp hlam hpol)) (transferCost_nonneg hp hlam)

/-- Nonnegativity of `totalCost` for positive parameters, nonnegative demand, and positive
policies. -/
theorem totalCost_nonneg {p : TransitParams} {lam : DemandField} {pol : TransitPolicy}
    (hp : p.IsPos) (hlam : lam.IsNonnegOn p.sideLen) (hpol : pol.IsPositiveOn p.sideLen) :
    0 ≤ totalCost p lam pol := by
  rw [totalCost_def]
  exact add_nonneg
    (mul_nonneg (one_div_nonneg.mpr hp.vot_pos.le) (agencyCost_nonneg hp hpol))
    (passengerCost_nonneg hp hlam hpol)

end CostMetrics

end TransitNetwork

end Papers.arxiv_2603_16710

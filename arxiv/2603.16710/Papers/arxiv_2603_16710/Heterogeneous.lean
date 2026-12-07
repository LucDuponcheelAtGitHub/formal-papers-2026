module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao, "Design of Transit Networks:
Global Optimization of Continuous Approximation Models via Geometric Programming",
arXiv:2603.16710 (v1), https://arxiv.org/abs/2603.16710v1. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Papers.arxiv_2603_16710.Defs
public import Papers.arxiv_2603_16710.Homogeneous

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Heterogeneous Grid Transit Network Specialization (Section 2.4 & Section 4.1)

Formalization of the heterogeneous grid-based transit network specialization (Section 2.4) and
uniform `N × N` cell discretization (Section 4.1) from Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng
Jin, and Xiaokuan Zhao, *Design of Transit Networks: Global Optimization of Continuous
Approximation Models via Geometric Programming* (`arXiv:2603.16710v1`).

## Main declarations

- **Continuous heterogeneous policy specialization (Section 2.4)**: `TransitNetwork.HetPolicy`,
  `TransitNetwork.HetPolicy.IsPositiveOn`, `TransitNetwork.HetPolicy.qEW`,
  `TransitNetwork.HetPolicy.qNS`, `TransitNetwork.HetPolicy.toTransitPolicy`,
  `TransitNetwork.HetPolicy.toTransitPolicy_isBidirectionalSymmetric`,
  `TransitNetwork.HetPolicy.toTransitPolicy_isPositiveOn_iff`,
  `TransitNetwork.lineLength_hetPolicy`, `TransitNetwork.numStops_hetPolicy`,
  `TransitNetwork.vehDist_hetPolicy`, `TransitNetwork.vehTime_hetPolicy`,
  `TransitNetwork.agencyCost_hetPolicy`, `TransitNetwork.accessTime_hetPolicy`,
  `TransitNetwork.waitTime_hetPolicy`, `TransitNetwork.rideTime_hetPolicy`,
  `TransitNetwork.passengerCost_hetPolicy`, `TransitNetwork.totalCost_hetPolicy`,
  `TransitNetwork.maxFluxHetEW`, `TransitNetwork.maxFluxHetNS`,
  `TransitNetwork.hetPolicy_satisfiesCapacity_iff`,
  `TransitNetwork.hetPolicy_satisfiesCapacity_iff_of_continuousOn`.
- **Uniform `N × N` cell discretization (Section 4.1)**: `TransitNetwork.cellCenter`,
  `TransitNetwork.DiscreteHetGrid`, `TransitNetwork.DiscreteHetGrid.IsNonneg`,
  `TransitNetwork.DiscreteHetGrid.ofDemandField`, `TransitNetwork.DiscreteHetPolicy`,
  `TransitNetwork.DiscreteHetPolicy.IsPos`, `TransitNetwork.DiscreteHetPolicy.qEW`,
  `TransitNetwork.DiscreteHetPolicy.qNS`, `TransitNetwork.DiscreteHetPolicy.toVec`,
  `TransitNetwork.DiscreteHetPolicy.ofVec`, `TransitNetwork.DiscreteHetPolicy.toVecHomeomorph`,
  `TransitNetwork.discreteHetAgencyCost`, `TransitNetwork.discreteHetPassengerCost`,
  `TransitNetwork.discreteHetTotalCost`, `TransitNetwork.discreteHetSatisfiesCapacity`.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 2.4.
  - Section 4.1.

## Formalization Notes

None (see `Papers/arxiv_2603_16710/Homogeneous.lean` and `Papers/arxiv_2603_16710/Demand.lean` for
errata in Section 2.4 homogeneous vehicle time and Appendix B demand formulas).
-/

public section

open scoped Topology

namespace Papers.arxiv_2603_16710

namespace TransitNetwork

open Optimization

/-! ### 1. Continuous Heterogeneous Decision Variables and Policy Specialization -/

/-- Heterogeneous transit network decision variables:
bidirectional-symmetric line densities `\delta_{EW}(y), \delta_{NS}(x)` (`1/km`) and headways
`h_{EW}(y), h_{NS}(x)` (`hr/veh`) varying perpendicular to the line orientation. -/
@[ext]
structure HetPolicy where
  /-- East/west line density `\delta_{EW}(y)` (`1/km`). -/
  deltaEW : ℝ → ℝ
  /-- North/south line density `\delta_{NS}(x)` (`1/km`). -/
  deltaNS : ℝ → ℝ
  /-- East/west service headway `h_{EW}(y)` (`hr/veh`). -/
  hEW : ℝ → ℝ
  /-- North/south service headway `h_{NS}(x)` (`hr/veh`). -/
  hNS : ℝ → ℝ

namespace HetPolicy

/-- Strict positivity constraint `\delta_{EW}(y), h_{EW}(y) > 0` for `y ∈ [0, R]` and
`\delta_{NS}(x), h_{NS}(x) > 0` for `x ∈ [0, R]`. -/
@[expose] def IsPositiveOn (pol : HetPolicy) (R : ℝ) : Prop :=
  (∀ y ∈ Set.Icc 0 R, 0 < pol.deltaEW y ∧ 0 < pol.hEW y) ∧
    (∀ x ∈ Set.Icc 0 R, 0 < pol.deltaNS x ∧ 0 < pol.hNS x)

theorem isPositiveOn_def (pol : HetPolicy) (R : ℝ) :
    pol.IsPositiveOn R ↔
      (∀ y ∈ Set.Icc 0 R, 0 < pol.deltaEW y ∧ 0 < pol.hEW y) ∧
        (∀ x ∈ Set.Icc 0 R, 0 < pol.deltaNS x ∧ 0 < pol.hNS x) := by rfl

@[simp, grind =] theorem isPositiveOn_iff (pol : HetPolicy) (R : ℝ) :
    pol.IsPositiveOn R ↔
      (∀ y ∈ Set.Icc 0 R, 0 < pol.deltaEW y ∧ 0 < pol.hEW y) ∧
        (∀ x ∈ Set.Icc 0 R, 0 < pol.deltaNS x ∧ 0 < pol.hNS x) := Iff.rfl

namespace IsPositiveOn
theorem deltaEW_pos {pol : HetPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    {y : ℝ} (hy : y ∈ Set.Icc 0 R) : 0 < pol.deltaEW y := (hpol.1 y hy).1
theorem hEW_pos {pol : HetPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    {y : ℝ} (hy : y ∈ Set.Icc 0 R) : 0 < pol.hEW y := (hpol.1 y hy).2
theorem deltaNS_pos {pol : HetPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) : 0 < pol.deltaNS x := (hpol.2 x hx).1
theorem hNS_pos {pol : HetPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) : 0 < pol.hNS x := (hpol.2 x hx).2
end IsPositiveOn

/-- East/west vehicle flow `q_{EW}(y) = \delta_{EW}(y) / h_{EW}(y)`. -/
@[expose] noncomputable def qEW (pol : HetPolicy) (y : ℝ) : ℝ := pol.deltaEW y / pol.hEW y

/-- North/south vehicle flow `q_{NS}(x) = \delta_{NS}(x) / h_{NS}(x)`. -/
@[expose] noncomputable def qNS (pol : HetPolicy) (x : ℝ) : ℝ := pol.deltaNS x / pol.hNS x

theorem qEW_def (pol : HetPolicy) (y : ℝ) : pol.qEW y = pol.deltaEW y / pol.hEW y := rfl
theorem qNS_def (pol : HetPolicy) (x : ℝ) : pol.qNS x = pol.deltaNS x / pol.hNS x := rfl

theorem qEW_pos {pol : HetPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    {y : ℝ} (hy : y ∈ Set.Icc 0 R) : 0 < pol.qEW y :=
  div_pos (hpol.deltaEW_pos hy) (hpol.hEW_pos hy)

theorem qNS_pos {pol : HetPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) : 0 < pol.qNS x :=
  div_pos (hpol.deltaNS_pos hx) (hpol.hNS_pos hx)

/-- Embed a heterogeneous policy `pol` as a bidirectional-symmetric `TransitPolicy`. -/
@[expose] def toTransitPolicy (pol : HetPolicy) : TransitPolicy where
  density i xy := if i.isEW then pol.deltaEW xy.2 else pol.deltaNS xy.1
  headway i xy := if i.isEW then pol.hEW xy.2 else pol.hNS xy.1

theorem toTransitPolicy_def (pol : HetPolicy) :
    pol.toTransitPolicy =
      { density := fun i xy ↦ if i.isEW then pol.deltaEW xy.2 else pol.deltaNS xy.1
        headway := fun i xy ↦ if i.isEW then pol.hEW xy.2 else pol.hNS xy.1 } := rfl

@[simp] theorem toTransitPolicy_density (pol : HetPolicy) (i : Direction) (xy : ℝ × ℝ) :
    pol.toTransitPolicy.density i xy =
      if i.isEW then pol.deltaEW xy.2 else pol.deltaNS xy.1 := rfl

theorem toTransitPolicy_density_fun (pol : HetPolicy) (i : Direction) :
    pol.toTransitPolicy.density i =
      fun xy ↦ if i.isEW then pol.deltaEW xy.2 else pol.deltaNS xy.1 := rfl

@[simp] theorem toTransitPolicy_headway (pol : HetPolicy) (i : Direction) (xy : ℝ × ℝ) :
    pol.toTransitPolicy.headway i xy =
      if i.isEW then pol.hEW xy.2 else pol.hNS xy.1 := rfl

@[simp] theorem toTransitPolicy_vehicleFlow (pol : HetPolicy) (i : Direction) (xy : ℝ × ℝ) :
    pol.toTransitPolicy.vehicleFlow i xy =
      if i.isEW then pol.qEW xy.2 else pol.qNS xy.1 := by
  rw [TransitPolicy.vehicleFlow_def, qEW_def pol, qNS_def pol]; cases i <;> simp

theorem toTransitPolicy_vehicleFlow_fun (pol : HetPolicy) (i : Direction) :
    pol.toTransitPolicy.vehicleFlow i =
      fun xy ↦ if i.isEW then pol.qEW xy.2 else pol.qNS xy.1 := by
  ext xy; exact toTransitPolicy_vehicleFlow pol i xy

/-- Every heterogeneous policy induces a bidirectional-symmetric `TransitPolicy`. -/
theorem toTransitPolicy_isBidirectionalSymmetric (pol : HetPolicy) :
    pol.toTransitPolicy.IsBidirectionalSymmetric := by
  rw [TransitPolicy.isBidirectionalSymmetric_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A positive heterogeneous policy induces a `TransitPolicy` strictly positive on `[0, R]^2`. -/
theorem toTransitPolicy_isPositiveOn {pol : HetPolicy} {R : ℝ} (hpol : pol.IsPositiveOn R) :
    pol.toTransitPolicy.IsPositiveOn R := by
  rw [TransitPolicy.isPositiveOn_iff]
  intro i x y hx hy
  cases i <;> simp [hpol.deltaEW_pos hy, hpol.hEW_pos hy, hpol.deltaNS_pos hx, hpol.hNS_pos hx]

/-- When `0 ≤ R`, strict positivity of `pol.toTransitPolicy` on `[0, R]^2` is equivalent to
`pol.IsPositiveOn R`. -/
theorem toTransitPolicy_isPositiveOn_iff {pol : HetPolicy} {R : ℝ} (hR : 0 ≤ R) :
    pol.toTransitPolicy.IsPositiveOn R ↔ pol.IsPositiveOn R := by
  refine ⟨fun h ↦ ?_, fun h ↦ toTransitPolicy_isPositiveOn h⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 R := Set.left_mem_Icc.mpr hR
  rw [isPositiveOn_iff]
  exact ⟨fun y hy ↦ ⟨by simpa using h.density_pos .east h0 hy,
      by simpa using h.headway_pos .east h0 hy⟩,
    fun x hx ↦ ⟨by simpa using h.density_pos .north hx h0,
      by simpa using h.headway_pos .north hx h0⟩⟩

end HetPolicy

/-! ### 2. Closed-Form Integrated Heterogeneous Objective Metrics -/

section HetObjective

private theorem rectIntegral_swap_of_continuousOn {R : ℝ} (hR : 0 ≤ R) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 R ×ˢ Set.Icc 0 R)) :
    rectIntegral R f = ∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..R, f (x, y) := by
  have hint_Icc := hf.integrableOn_compact (μ := MeasureTheory.volume)
    (isCompact_Icc.prod isCompact_Icc)
  have hint_uIoc : MeasureTheory.Integrable f
      ((MeasureTheory.volume.restrict (Set.uIoc 0 R)).prod
        (MeasureTheory.volume.restrict (Set.uIoc 0 R))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.IntegrableOn, Set.uIoc_of_le hR]
    exact hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [rectIntegral_def]
  have hswap := MeasureTheory.intervalIntegral_integral_swap (f := fun x y ↦ f (x, y)) hint_uIoc
  simpa only [intervalIntegral.integral_of_le hR, Set.uIoc_of_le hR] using hswap.symm

private theorem intervalIntegrable_inner_y_mul {R : ℝ} (hR : 0 ≤ R)
    {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 R ×ˢ Set.Icc 0 R)) (hg : ContinuousOn g (Set.Icc 0 R)) :
    IntervalIntegrable (fun y ↦ (∫ x in (0 : ℝ)..R, f (x, y)) * g y)
      MeasureTheory.volume 0 R := by
  rw [← Set.uIcc_of_le hR] at hf hg
  exact ((continuousOn_intervalIntegral_of_continuousOn hf).mul hg).intervalIntegrable

private theorem intervalIntegrable_inner_x_mul {R : ℝ} (hR : 0 ≤ R)
    {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 R ×ˢ Set.Icc 0 R)) (hg : ContinuousOn g (Set.Icc 0 R)) :
    IntervalIntegrable (fun x ↦ (∫ y in (0 : ℝ)..R, f (x, y)) * g x)
      MeasureTheory.volume 0 R := by
  have hflip : ContinuousOn (fun yx : ℝ × ℝ ↦ f (yx.2, yx.1))
      (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
    hf.comp continuous_swap.continuousOn fun _ hxy ↦ ⟨hxy.2, hxy.1⟩
  rw [← Set.uIcc_of_le hR] at hflip hg
  exact ((continuousOn_intervalIntegral_of_continuousOn hflip).mul hg).intervalIntegrable

/-- Integrated line infrastructure length `N_l` for a heterogeneous policy. -/
theorem lineLength_hetPolicy (p : TransitParams) (pol : HetPolicy) :
    lineLength p pol.toTransitPolicy =
      2 * p.sideLen * (∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y) +
      2 * p.sideLen * (∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x) := by
  rw [lineLength_def p pol.toTransitPolicy, sum_direction_eq]
  simp only [HetPolicy.toTransitPolicy_density_fun, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_snd, rectIntegral_fst]
  ring

/-- Integrated number of stops `N_s` for a heterogeneous policy. -/
theorem numStops_hetPolicy (p : TransitParams) (pol : HetPolicy) :
    numStops p pol.toTransitPolicy =
      4 * (∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y) *
        (∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x) := by
  rw [numStops_def, sum_direction_eq]
  have hEW : rectIntegral p.sideLen (fun xy ↦ pol.deltaEW xy.2 * pol.deltaNS xy.1) =
      (∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x) * (∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y) := by
    rw [show (fun xy : ℝ × ℝ ↦ pol.deltaEW xy.2 * pol.deltaNS xy.1) =
      (fun xy ↦ pol.deltaNS xy.1 * pol.deltaEW xy.2) from funext fun _ ↦ mul_comm _ _,
      rectIntegral_sep_mul]
  simp only [HetPolicy.toTransitPolicy_density, Direction.perp_east, Direction.perp_west,
    Direction.perp_north, Direction.perp_south, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_sep_mul, hEW]
  ring

/-- Integrated vehicle distance traveled `N_k` for a heterogeneous policy. -/
theorem vehDist_hetPolicy (p : TransitParams) (pol : HetPolicy) :
    vehDist p pol.toTransitPolicy =
      2 * p.sideLen * (∫ y in (0 : ℝ)..p.sideLen, pol.qEW y) +
      2 * p.sideLen * (∫ x in (0 : ℝ)..p.sideLen, pol.qNS x) := by
  rw [vehDist_def p pol.toTransitPolicy, sum_direction_eq]
  simp only [HetPolicy.toTransitPolicy_vehicleFlow_fun, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_snd, rectIntegral_fst]
  ring

/-- Integrated vehicle time traveled `N_h` for a heterogeneous policy. -/
theorem vehTime_hetPolicy {p : TransitParams} {pol : HetPolicy}
    (hEW_int : IntervalIntegrable pol.deltaEW MeasureTheory.volume 0 p.sideLen)
    (hNS_int : IntervalIntegrable pol.deltaNS MeasureTheory.volume 0 p.sideLen) :
    vehTime p pol.toTransitPolicy =
      2 * (∫ y in (0 : ℝ)..p.sideLen, pol.qEW y *
        (p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x)) +
      2 * (∫ x in (0 : ℝ)..p.sideLen, pol.qNS x *
        (p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y)) := by
  have hinner_NS :
      (∫ x in (0 : ℝ)..p.sideLen, 1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS x) =
        p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hNS_int.const_mul p.stopDelay),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul, mul_one_div]
  have hinner_EW :
      (∫ y in (0 : ℝ)..p.sideLen, 1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW y) =
        p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hEW_int.const_mul p.stopDelay),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul, mul_one_div]
  have hrect_EW :
      rectIntegral p.sideLen
        (fun xy ↦ pol.qEW xy.2 * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS xy.1)) =
      ∫ y in (0 : ℝ)..p.sideLen, pol.qEW y *
        (p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x) := by
    rw [rectIntegral_snd_mul]; simp only [hinner_NS]
  have hrect_NS :
      rectIntegral p.sideLen
        (fun xy ↦ pol.qNS xy.1 * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW xy.2)) =
      ∫ x in (0 : ℝ)..p.sideLen, pol.qNS x *
        (p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y) := by
    rw [rectIntegral_def]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hinner_EW]
  rw [vehTime_def, sum_direction_eq]
  simp only [HetPolicy.toTransitPolicy_vehicleFlow, HetPolicy.toTransitPolicy_density,
    Direction.perp_east, Direction.perp_west, Direction.perp_north, Direction.perp_south,
    Direction.isEW_east, Direction.isEW_west, Direction.isEW_north, Direction.isEW_south,
    ↓reduceIte, Bool.false_eq_true, hrect_EW, hrect_NS]
  ring

/-- Integrated agency cost `Z_A` for a heterogeneous policy. -/
theorem agencyCost_hetPolicy {p : TransitParams} {pol : HetPolicy}
    (hEW_int : IntervalIntegrable pol.deltaEW MeasureTheory.volume 0 p.sideLen)
    (hNS_int : IntervalIntegrable pol.deltaNS MeasureTheory.volume 0 p.sideLen) :
    agencyCost p pol.toTransitPolicy =
      p.unitLineCost * (2 * p.sideLen * (∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y) +
        2 * p.sideLen * (∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x)) +
      p.unitStopCost * (4 * (∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y) *
        (∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x)) +
      p.unitVehDistCost * (2 * p.sideLen * (∫ y in (0 : ℝ)..p.sideLen, pol.qEW y) +
        2 * p.sideLen * (∫ x in (0 : ℝ)..p.sideLen, pol.qNS x)) +
      p.unitVehTimeCost * (2 * (∫ y in (0 : ℝ)..p.sideLen, pol.qEW y *
        (p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ x in (0 : ℝ)..p.sideLen, pol.deltaNS x)) +
        2 * (∫ x in (0 : ℝ)..p.sideLen, pol.qNS x *
        (p.sideLen / p.cruiseSpeed + p.stopDelay * ∫ y in (0 : ℝ)..p.sideLen, pol.deltaEW y))) := by
  rw [agencyCost_def, lineLength_hetPolicy, numStops_hetPolicy, vehDist_hetPolicy,
    vehTime_hetPolicy hEW_int hNS_int]

/-- Integrated passenger access and egress time `T_a` for a heterogeneous policy. -/
theorem accessTime_hetPolicy {p : TransitParams} {lam : DemandField} {pol : HetPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen)
    (hbo : ∀ i : Direction, ContinuousOn (lam.bo i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hal : ∀ i : Direction, ContinuousOn (lam.al i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hdeltaEW : ContinuousOn pol.deltaEW (Set.Icc 0 p.sideLen))
    (hdeltaNS : ContinuousOn pol.deltaNS (Set.Icc 0 p.sideLen)) :
    accessTime p lam pol.toTransitPolicy =
      p.walkFactor *
        ((∫ y in (0 : ℝ)..p.sideLen,
          (∑ i : Direction, ∫ x in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
            (4 * p.walkSpeed * pol.deltaEW y)) +
         (∫ x in (0 : ℝ)..p.sideLen,
          (∑ i : Direction, ∫ y in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
            (4 * p.walkSpeed * pol.deltaNS x))) := by
  have hR : 0 ≤ p.sideLen := hp.sideLen_nonneg
  have hinvEW : ContinuousOn (fun y ↦ (4 * p.walkSpeed * pol.deltaEW y)⁻¹) (Set.Icc 0 p.sideLen) :=
    (continuousOn_const.mul hdeltaEW).inv₀ fun y hy ↦
      mul_ne_zero (mul_ne_zero (by norm_num) hp.walkSpeed_pos.ne') (hpol.deltaEW_pos hy).ne'
  have hinvNS : ContinuousOn (fun x ↦ (4 * p.walkSpeed * pol.deltaNS x)⁻¹) (Set.Icc 0 p.sideLen) :=
    (continuousOn_const.mul hdeltaNS).inv₀ fun x hx ↦
      mul_ne_zero (mul_ne_zero (by norm_num) hp.walkSpeed_pos.ne') (hpol.deltaNS_pos hx).ne'
  have hrect_i (i : Direction) :
      rectIntegral p.sideLen (fun xy ↦ (lam.bo i xy + lam.al i xy) *
        (1 / (4 * p.walkSpeed * pol.toTransitPolicy.density i xy) +
          1 / (4 * p.walkSpeed * pol.toTransitPolicy.density i.perp xy))) =
      (∫ y in (0 : ℝ)..p.sideLen,
        (∫ x in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) *
          (4 * p.walkSpeed * pol.deltaEW y)⁻¹) +
      (∫ x in (0 : ℝ)..p.sideLen,
        (∫ y in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) *
          (4 * p.walkSpeed * pol.deltaNS x)⁻¹) := by
    let fEW : ℝ × ℝ → ℝ := fun xy ↦
      (lam.bo i xy + lam.al i xy) * (4 * p.walkSpeed * pol.deltaEW xy.2)⁻¹
    let fNS : ℝ × ℝ → ℝ := fun xy ↦
      (lam.bo i xy + lam.al i xy) * (4 * p.walkSpeed * pol.deltaNS xy.1)⁻¹
    have hcont_boal : ContinuousOn (fun xy : ℝ × ℝ ↦ lam.bo i xy + lam.al i xy)
        (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) := (hbo i).add (hal i)
    have hcont_EW : ContinuousOn fEW (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      hcont_boal.mul (hinvEW.comp continuous_snd.continuousOn fun _ hxy ↦ hxy.2)
    have hcont_NS : ContinuousOn fNS (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      hcont_boal.mul (hinvNS.comp continuous_fst.continuousOn fun _ hxy ↦ hxy.1)
    have hsplit : (fun xy ↦ (lam.bo i xy + lam.al i xy) *
        (1 / (4 * p.walkSpeed * pol.toTransitPolicy.density i xy) +
          1 / (4 * p.walkSpeed * pol.toTransitPolicy.density i.perp xy))) =
        fun xy ↦ fEW xy + fNS xy := by
      ext xy; dsimp only [fEW, fNS]; cases i <;> simp [one_div] <;> ring
    rw [hsplit, rectIntegral_add_of_continuousOn hR hcont_EW hcont_NS]
    dsimp only [fEW, fNS]
    rw [rectIntegral_mul_snd p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)
      (fun y ↦ (4 * p.walkSpeed * pol.deltaEW y)⁻¹),
      rectIntegral_swap_of_continuousOn hR hcont_NS]
    congr 1; dsimp only [fNS]
    exact intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_mul_const _ _
  have hboal (i : Direction) : ContinuousOn (fun xy : ℝ × ℝ ↦ lam.bo i xy + lam.al i xy)
      (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) := (hbo i).add (hal i)
  have hsum_EW :
      (∑ i : Direction, ∫ y in (0 : ℝ)..p.sideLen,
        (∫ x in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) *
          (4 * p.walkSpeed * pol.deltaEW y)⁻¹) =
      ∫ y in (0 : ℝ)..p.sideLen,
        (∑ i : Direction, ∫ x in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
          (4 * p.walkSpeed * pol.deltaEW y) := by
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_inner_y_mul hR (hboal i) hinvEW]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [← Finset.sum_mul, div_eq_mul_inv]
  have hsum_NS :
      (∑ i : Direction, ∫ x in (0 : ℝ)..p.sideLen,
        (∫ y in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) *
          (4 * p.walkSpeed * pol.deltaNS x)⁻¹) =
      ∫ x in (0 : ℝ)..p.sideLen,
        (∑ i : Direction, ∫ y in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
          (4 * p.walkSpeed * pol.deltaNS x) := by
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_inner_x_mul hR (hboal i) hinvNS]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [← Finset.sum_mul, div_eq_mul_inv]
  rw [accessTime_def]; congr 1
  simp only [hrect_i, Finset.sum_add_distrib, hsum_EW, hsum_NS]

/-- Integrated passenger out-of-vehicle wait time `T_w` for a heterogeneous policy. -/
theorem waitTime_hetPolicy {p : TransitParams} {lam : DemandField} {pol : HetPolicy}
    (hp : p.IsPos)
    (hbo : ∀ i : Direction, ContinuousOn (lam.bo i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (htr : ∀ i : Direction, ContinuousOn (lam.tr i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hhEW : ContinuousOn pol.hEW (Set.Icc 0 p.sideLen))
    (hhNS : ContinuousOn pol.hNS (Set.Icc 0 p.sideLen)) :
    waitTime p lam pol.toTransitPolicy =
      (∫ y in (0 : ℝ)..p.sideLen,
        ((∫ x in (0 : ℝ)..p.sideLen, lam.bo .east (x, y) + lam.tr .east (x, y)) +
         (∫ x in (0 : ℝ)..p.sideLen, lam.bo .west (x, y) + lam.tr .west (x, y))) *
          (pol.hEW y / 2)) +
      (∫ x in (0 : ℝ)..p.sideLen,
        ((∫ y in (0 : ℝ)..p.sideLen, lam.bo .north (x, y) + lam.tr .north (x, y)) +
         (∫ y in (0 : ℝ)..p.sideLen, lam.bo .south (x, y) + lam.tr .south (x, y))) *
          (pol.hNS x / 2)) := by
  have hR : 0 ≤ p.sideLen := hp.sideLen_nonneg
  have hbotr (i : Direction) : ContinuousOn (fun xy : ℝ × ℝ ↦ lam.bo i xy + lam.tr i xy)
      (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) := (hbo i).add (htr i)
  have hEW_dir (i : Direction) :=
    rectIntegral_mul_snd p.sideLen (fun xy ↦ lam.bo i xy + lam.tr i xy) (fun y ↦ pol.hEW y / 2)
  have hNS_dir (i : Direction) :
      rectIntegral p.sideLen (fun xy ↦ (lam.bo i xy + lam.tr i xy) * (pol.hNS xy.1 / 2)) =
        ∫ x in (0 : ℝ)..p.sideLen,
          (∫ y in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.tr i (x, y)) * (pol.hNS x / 2) := by
    have hNS_cont : ContinuousOn (fun xy : ℝ × ℝ ↦ pol.hNS xy.1 / 2)
        (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      (hhNS.comp (s := Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)
        (f := fun xy : ℝ × ℝ ↦ xy.1) continuous_fst.continuousOn fun _ hxy ↦ hxy.1).div_const 2
    have hprod_cont : ContinuousOn
        (fun xy : ℝ × ℝ ↦ (lam.bo i xy + lam.tr i xy) * (pol.hNS xy.1 / 2))
        (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      (hbotr i).mul hNS_cont
    rw [rectIntegral_swap_of_continuousOn hR hprod_cont]
    exact intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_mul_const (pol.hNS x / 2)
        (fun y ↦ lam.bo i (x, y) + lam.tr i (x, y))
  have hintEW (i : Direction) :=
    intervalIntegrable_inner_y_mul hR (hbotr i) (hhEW.div_const 2)
  have hintNS (i : Direction) :=
    intervalIntegrable_inner_x_mul hR (hbotr i) (hhNS.div_const 2)
  have hEW_sum :
      (∫ y in (0 : ℝ)..p.sideLen,
        (∫ x in (0 : ℝ)..p.sideLen, lam.bo .east (x, y) + lam.tr .east (x, y)) * (pol.hEW y / 2)) +
      (∫ y in (0 : ℝ)..p.sideLen,
        (∫ x in (0 : ℝ)..p.sideLen, lam.bo .west (x, y) + lam.tr .west (x, y)) * (pol.hEW y / 2)) =
      ∫ y in (0 : ℝ)..p.sideLen,
        ((∫ x in (0 : ℝ)..p.sideLen, lam.bo .east (x, y) + lam.tr .east (x, y)) +
         (∫ x in (0 : ℝ)..p.sideLen, lam.bo .west (x, y) + lam.tr .west (x, y))) *
          (pol.hEW y / 2) := by
    rw [← intervalIntegral.integral_add (hintEW .east) (hintEW .west)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hNS_sum :
      (∫ x in (0 : ℝ)..p.sideLen,
        (∫ y in (0 : ℝ)..p.sideLen,
          lam.bo .north (x, y) + lam.tr .north (x, y)) * (pol.hNS x / 2)) +
      (∫ x in (0 : ℝ)..p.sideLen,
        (∫ y in (0 : ℝ)..p.sideLen,
          lam.bo .south (x, y) + lam.tr .south (x, y)) * (pol.hNS x / 2)) =
      ∫ x in (0 : ℝ)..p.sideLen,
        ((∫ y in (0 : ℝ)..p.sideLen, lam.bo .north (x, y) + lam.tr .north (x, y)) +
         (∫ y in (0 : ℝ)..p.sideLen, lam.bo .south (x, y) + lam.tr .south (x, y))) *
          (pol.hNS x / 2) := by
    rw [← intervalIntegral.integral_add (hintNS .north) (hintNS .south)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [waitTime_def, sum_direction_eq]
  simp only [HetPolicy.toTransitPolicy_headway, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true, hEW_dir, hNS_dir]
  rw [← hEW_sum, ← hNS_sum]; ring

/-- Integrated passenger in-vehicle ride time `T_r` for a heterogeneous policy. -/
theorem rideTime_hetPolicy {p : TransitParams} {lam : DemandField} {pol : HetPolicy}
    (hp : p.IsPos)
    (hfl : ∀ i : Direction, ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hdeltaEW : ContinuousOn pol.deltaEW (Set.Icc 0 p.sideLen))
    (hdeltaNS : ContinuousOn pol.deltaNS (Set.Icc 0 p.sideLen)) :
    rideTime p lam pol.toTransitPolicy =
      (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed +
      p.stopDelay * (∫ x in (0 : ℝ)..p.sideLen,
        ((∫ y in (0 : ℝ)..p.sideLen, lam.fl .east (x, y)) +
         (∫ y in (0 : ℝ)..p.sideLen, lam.fl .west (x, y))) * pol.deltaNS x) +
      p.stopDelay * (∫ y in (0 : ℝ)..p.sideLen,
        ((∫ x in (0 : ℝ)..p.sideLen, lam.fl .north (x, y)) +
         (∫ x in (0 : ℝ)..p.sideLen, lam.fl .south (x, y))) * pol.deltaEW y) := by
  have hR : 0 ≤ p.sideLen := hp.sideLen_nonneg
  have hEW_dir (i : Direction) :
      rectIntegral p.sideLen
        (fun xy ↦ lam.fl i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS xy.1)) =
      rectIntegral p.sideLen (lam.fl i) / p.cruiseSpeed +
        p.stopDelay * ∫ x in (0 : ℝ)..p.sideLen,
          (∫ y in (0 : ℝ)..p.sideLen, lam.fl i (x, y)) * pol.deltaNS x := by
    let g1 : ℝ × ℝ → ℝ := fun xy ↦ lam.fl i xy * (1 / p.cruiseSpeed)
    let g2 : ℝ × ℝ → ℝ := fun xy ↦ lam.fl i xy * (p.stopDelay * pol.deltaNS xy.1)
    have hcont1 : ContinuousOn g1 (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      (hfl i).mul (continuousOn_const (c := 1 / p.cruiseSpeed))
    have hcont2 : ContinuousOn g2 (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      (hfl i).mul ((continuousOn_const (c := p.stopDelay)).mul
        (hdeltaNS.comp continuous_fst.continuousOn fun _ hxy ↦ hxy.1))
    have hfun :
        (fun xy : ℝ × ℝ ↦ lam.fl i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS xy.1)) =
        fun xy ↦ g1 xy + g2 xy := funext fun _ ↦ by dsimp only [g1, g2]; ring
    rw [hfun, rectIntegral_add_of_continuousOn hR hcont1 hcont2]
    dsimp only [g1, g2]
    rw [rectIntegral_mul_const, mul_one_div, rectIntegral_swap_of_continuousOn hR hcont2,
      ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [g2]; rw [intervalIntegral.integral_mul_const]; ring
  have hNS_dir (i : Direction) :
      rectIntegral p.sideLen
        (fun xy ↦ lam.fl i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW xy.2)) =
      rectIntegral p.sideLen (lam.fl i) / p.cruiseSpeed +
        p.stopDelay * ∫ y in (0 : ℝ)..p.sideLen,
          (∫ x in (0 : ℝ)..p.sideLen, lam.fl i (x, y)) * pol.deltaEW y := by
    let g1 : ℝ × ℝ → ℝ := fun xy ↦ lam.fl i xy * (1 / p.cruiseSpeed)
    let g2 : ℝ × ℝ → ℝ := fun xy ↦ lam.fl i xy * (p.stopDelay * pol.deltaEW xy.2)
    have hcont1 : ContinuousOn g1 (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      (hfl i).mul (continuousOn_const (c := 1 / p.cruiseSpeed))
    have hcont2 : ContinuousOn g2 (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen) :=
      (hfl i).mul ((continuousOn_const (c := p.stopDelay)).mul
        (hdeltaEW.comp continuous_snd.continuousOn fun _ hxy ↦ hxy.2))
    have hfun :
        (fun xy : ℝ × ℝ ↦ lam.fl i xy * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW xy.2)) =
        fun xy ↦ g1 xy + g2 xy := funext fun _ ↦ by dsimp only [g1, g2]; ring
    rw [hfun, rectIntegral_add_of_continuousOn hR hcont1 hcont2]
    dsimp only [g1, g2]
    rw [rectIntegral_mul_const, mul_one_div,
      rectIntegral_mul_snd p.sideLen (lam.fl i) (fun y ↦ p.stopDelay * pol.deltaEW y),
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hsum_NS :
      (∫ x in (0 : ℝ)..p.sideLen,
        (∫ y in (0 : ℝ)..p.sideLen, lam.fl .east (x, y)) * pol.deltaNS x) +
      (∫ x in (0 : ℝ)..p.sideLen,
        (∫ y in (0 : ℝ)..p.sideLen, lam.fl .west (x, y)) * pol.deltaNS x) =
      ∫ x in (0 : ℝ)..p.sideLen,
        ((∫ y in (0 : ℝ)..p.sideLen, lam.fl .east (x, y)) +
         (∫ y in (0 : ℝ)..p.sideLen, lam.fl .west (x, y))) * pol.deltaNS x := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_inner_x_mul hR (hfl .east) hdeltaNS)
      (intervalIntegrable_inner_x_mul hR (hfl .west) hdeltaNS)]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsum_EW :
      (∫ y in (0 : ℝ)..p.sideLen,
        (∫ x in (0 : ℝ)..p.sideLen, lam.fl .north (x, y)) * pol.deltaEW y) +
      (∫ y in (0 : ℝ)..p.sideLen,
        (∫ x in (0 : ℝ)..p.sideLen, lam.fl .south (x, y)) * pol.deltaEW y) =
      ∫ y in (0 : ℝ)..p.sideLen,
        ((∫ x in (0 : ℝ)..p.sideLen, lam.fl .north (x, y)) +
         (∫ x in (0 : ℝ)..p.sideLen, lam.fl .south (x, y))) * pol.deltaEW y := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_inner_y_mul hR (hfl .north) hdeltaEW)
      (intervalIntegrable_inner_y_mul hR (hfl .south) hdeltaEW)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [rideTime_def, sum_direction_eq, sum_direction_eq]
  simp only [HetPolicy.toTransitPolicy_density, Direction.perp_east, Direction.perp_west,
    Direction.perp_north, Direction.perp_south, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true]
  rw [hEW_dir .east, hEW_dir .west, hNS_dir .north, hNS_dir .south, ← hsum_NS, ← hsum_EW]; ring

/-- Integrated passenger cost `Z_P` for a heterogeneous policy. -/
theorem passengerCost_hetPolicy {p : TransitParams} {lam : DemandField} {pol : HetPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen)
    (hbo : ∀ i : Direction, ContinuousOn (lam.bo i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hal : ∀ i : Direction, ContinuousOn (lam.al i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hfl : ∀ i : Direction, ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (htr : ∀ i : Direction, ContinuousOn (lam.tr i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hdeltaEW : ContinuousOn pol.deltaEW (Set.Icc 0 p.sideLen))
    (hdeltaNS : ContinuousOn pol.deltaNS (Set.Icc 0 p.sideLen))
    (hhEW : ContinuousOn pol.hEW (Set.Icc 0 p.sideLen))
    (hhNS : ContinuousOn pol.hNS (Set.Icc 0 p.sideLen)) :
    passengerCost p lam pol.toTransitPolicy =
      p.walkFactor *
        ((∫ y in (0 : ℝ)..p.sideLen,
          (∑ i : Direction, ∫ x in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
            (4 * p.walkSpeed * pol.deltaEW y)) +
         (∫ x in (0 : ℝ)..p.sideLen,
          (∑ i : Direction, ∫ y in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
            (4 * p.walkSpeed * pol.deltaNS x))) +
      (∫ y in (0 : ℝ)..p.sideLen,
        ((∫ x in (0 : ℝ)..p.sideLen, lam.bo .east (x, y) + lam.tr .east (x, y)) +
         (∫ x in (0 : ℝ)..p.sideLen, lam.bo .west (x, y) + lam.tr .west (x, y))) *
          (pol.hEW y / 2)) +
      (∫ x in (0 : ℝ)..p.sideLen,
        ((∫ y in (0 : ℝ)..p.sideLen, lam.bo .north (x, y) + lam.tr .north (x, y)) +
         (∫ y in (0 : ℝ)..p.sideLen, lam.bo .south (x, y) + lam.tr .south (x, y))) *
          (pol.hNS x / 2)) +
      (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed +
      p.stopDelay * (∫ x in (0 : ℝ)..p.sideLen,
        ((∫ y in (0 : ℝ)..p.sideLen, lam.fl .east (x, y)) +
         (∫ y in (0 : ℝ)..p.sideLen, lam.fl .west (x, y))) * pol.deltaNS x) +
      p.stopDelay * (∫ y in (0 : ℝ)..p.sideLen,
        ((∫ x in (0 : ℝ)..p.sideLen, lam.fl .north (x, y)) +
         (∫ x in (0 : ℝ)..p.sideLen, lam.fl .south (x, y))) * pol.deltaEW y) +
      p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i) := by
  rw [passengerCost_def, accessTime_hetPolicy hp hpol hbo hal hdeltaEW hdeltaNS,
    waitTime_hetPolicy hp hbo htr hhEW hhNS, rideTime_hetPolicy hp hfl hdeltaEW hdeltaNS,
    transferCost_def]; ring

/-- Integrated total system cost `Z = Z_A / \mu + Z_P` for a heterogeneous policy. -/
theorem totalCost_hetPolicy {p : TransitParams} {lam : DemandField} {pol : HetPolicy}
    (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen)
    (hbo : ∀ i : Direction, ContinuousOn (lam.bo i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hal : ∀ i : Direction, ContinuousOn (lam.al i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hfl : ∀ i : Direction, ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (htr : ∀ i : Direction, ContinuousOn (lam.tr i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))
    (hdeltaEW : ContinuousOn pol.deltaEW (Set.Icc 0 p.sideLen))
    (hdeltaNS : ContinuousOn pol.deltaNS (Set.Icc 0 p.sideLen))
    (hhEW : ContinuousOn pol.hEW (Set.Icc 0 p.sideLen))
    (hhNS : ContinuousOn pol.hNS (Set.Icc 0 p.sideLen)) :
    totalCost p lam pol.toTransitPolicy =
      agencyCost p pol.toTransitPolicy / p.vot +
        (p.walkFactor *
          ((∫ y in (0 : ℝ)..p.sideLen,
            (∑ i : Direction, ∫ x in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
              (4 * p.walkSpeed * pol.deltaEW y)) +
           (∫ x in (0 : ℝ)..p.sideLen,
            (∑ i : Direction, ∫ y in (0 : ℝ)..p.sideLen, lam.bo i (x, y) + lam.al i (x, y)) /
              (4 * p.walkSpeed * pol.deltaNS x))) +
        (∫ y in (0 : ℝ)..p.sideLen,
          ((∫ x in (0 : ℝ)..p.sideLen, lam.bo .east (x, y) + lam.tr .east (x, y)) +
           (∫ x in (0 : ℝ)..p.sideLen, lam.bo .west (x, y) + lam.tr .west (x, y))) *
            (pol.hEW y / 2)) +
        (∫ x in (0 : ℝ)..p.sideLen,
          ((∫ y in (0 : ℝ)..p.sideLen, lam.bo .north (x, y) + lam.tr .north (x, y)) +
           (∫ y in (0 : ℝ)..p.sideLen, lam.bo .south (x, y) + lam.tr .south (x, y))) *
            (pol.hNS x / 2)) +
        (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed +
        p.stopDelay * (∫ x in (0 : ℝ)..p.sideLen,
          ((∫ y in (0 : ℝ)..p.sideLen, lam.fl .east (x, y)) +
           (∫ y in (0 : ℝ)..p.sideLen, lam.fl .west (x, y))) * pol.deltaNS x) +
        p.stopDelay * (∫ y in (0 : ℝ)..p.sideLen,
          ((∫ x in (0 : ℝ)..p.sideLen, lam.fl .north (x, y)) +
           (∫ x in (0 : ℝ)..p.sideLen, lam.fl .south (x, y))) * pol.deltaEW y) +
        p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i)) := by
  rw [totalCost_eq_div, passengerCost_hetPolicy hp hpol hbo hal hfl htr hdeltaEW hdeltaNS hhEW hhNS]

end HetObjective

/-! ### 3. Heterogeneous Directional Slice Capacity Constraint -/

section HetCapacity

/-- Slice peak east/west on-board passenger flux `\lambda_{fl}^{EW}(y)` at latitude `y`. -/
@[expose] noncomputable def maxFluxHetEW (R : ℝ) (lam : DemandField) (y : ℝ) : ℝ :=
  max (sSup ((fun x ↦ lam.fl .east (x, y)) '' Set.Icc 0 R))
    (sSup ((fun x ↦ lam.fl .west (x, y)) '' Set.Icc 0 R))

/-- Slice peak north/south on-board passenger flux `\lambda_{fl}^{NS}(x)` at longitude `x`. -/
@[expose] noncomputable def maxFluxHetNS (R : ℝ) (lam : DemandField) (x : ℝ) : ℝ :=
  max (sSup ((fun y ↦ lam.fl .north (x, y)) '' Set.Icc 0 R))
    (sSup ((fun y ↦ lam.fl .south (x, y)) '' Set.Icc 0 R))

theorem maxFluxHetEW_def (R : ℝ) (lam : DemandField) (y : ℝ) :
    maxFluxHetEW R lam y =
      max (sSup ((fun x ↦ lam.fl .east (x, y)) '' Set.Icc 0 R))
        (sSup ((fun x ↦ lam.fl .west (x, y)) '' Set.Icc 0 R)) := rfl

theorem maxFluxHetNS_def (R : ℝ) (lam : DemandField) (x : ℝ) :
    maxFluxHetNS R lam x =
      max (sSup ((fun y ↦ lam.fl .north (x, y)) '' Set.Icc 0 R))
        (sSup ((fun y ↦ lam.fl .south (x, y)) '' Set.Icc 0 R)) := rfl

theorem bddAbove_sliceEW_flux_of_continuousOn {R : ℝ} {lam : DemandField} (i : Direction)
    (hcont : ContinuousOn (lam.fl i) (Set.Icc 0 R ×ˢ Set.Icc 0 R))
    {y : ℝ} (hy : y ∈ Set.Icc 0 R) :
    BddAbove ((fun x ↦ lam.fl i (x, y)) '' Set.Icc 0 R) :=
  (isCompact_Icc.image_of_continuousOn
    (hcont.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun _ hx ↦ ⟨hx, hy⟩)).bddAbove

theorem bddAbove_sliceNS_flux_of_continuousOn {R : ℝ} {lam : DemandField} (i : Direction)
    (hcont : ContinuousOn (lam.fl i) (Set.Icc 0 R ×ˢ Set.Icc 0 R))
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) :
    BddAbove ((fun y ↦ lam.fl i (x, y)) '' Set.Icc 0 R) :=
  (isCompact_Icc.image_of_continuousOn
    (hcont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      fun _ hy ↦ ⟨hx, hy⟩)).bddAbove

/-- Heterogeneous slice capacity equivalence:
for positive parameters and positive heterogeneous policies with bounded directional slice flux
images, the pointwise capacity constraint holds iff `\lambda_{fl}^{EW}(y) / q_{EW}(y) ≤ C` for
all `y ∈ [0, |R|]` and `\lambda_{fl}^{NS}(x) / q_{NS}(x) ≤ C` for all `x ∈ [0, |R|]`. -/
theorem hetPolicy_satisfiesCapacity_iff {p : TransitParams} {lam : DemandField}
    {pol : HetPolicy} (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen)
    (hbddEW : ∀ y ∈ Set.Icc 0 p.sideLen,
      BddAbove ((fun x ↦ lam.fl .east (x, y)) '' Set.Icc 0 p.sideLen) ∧
      BddAbove ((fun x ↦ lam.fl .west (x, y)) '' Set.Icc 0 p.sideLen))
    (hbddNS : ∀ x ∈ Set.Icc 0 p.sideLen,
      BddAbove ((fun y ↦ lam.fl .north (x, y)) '' Set.Icc 0 p.sideLen) ∧
      BddAbove ((fun y ↦ lam.fl .south (x, y)) '' Set.Icc 0 p.sideLen)) :
    pol.toTransitPolicy.SatisfiesCapacity p lam ↔
      (∀ y ∈ Set.Icc 0 p.sideLen, maxFluxHetEW p.sideLen lam y / pol.qEW y ≤ p.vehCapacity) ∧
      (∀ x ∈ Set.Icc 0 p.sideLen, maxFluxHetNS p.sideLen lam x / pol.qNS x ≤ p.vehCapacity) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 p.sideLen := Set.left_mem_Icc.mpr hp.sideLen_nonneg
  rw [TransitPolicy.satisfiesCapacity_iff]
  refine ⟨fun h ↦ ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨hEW, hNS⟩ i x y hx hy ↦ ?_⟩
  · have hq := HetPolicy.qEW_pos hpol hy
    rw [div_le_iff₀ hq, maxFluxHetEW_def, max_le_iff]
    refine ⟨csSup_le ⟨lam.fl .east (0, y), ⟨0, h0, rfl⟩⟩ ?_,
        csSup_le ⟨lam.fl .west (0, y), ⟨0, h0, rfl⟩⟩ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; have hi := h .east x y hx hy
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_east, ↓reduceIte] at hi
      exact (div_le_iff₀ hq).mp hi
    · rintro _ ⟨x, hx, rfl⟩; have hi := h .west x y hx hy
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_west, ↓reduceIte] at hi
      exact (div_le_iff₀ hq).mp hi
  · have hq := HetPolicy.qNS_pos hpol hx
    rw [div_le_iff₀ hq, maxFluxHetNS_def, max_le_iff]
    refine ⟨csSup_le ⟨lam.fl .north (x, 0), ⟨0, h0, rfl⟩⟩ ?_,
        csSup_le ⟨lam.fl .south (x, 0), ⟨0, h0, rfl⟩⟩ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; have hi := h .north x y hx hy
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_north,
        Bool.false_eq_true, ↓reduceIte] at hi
      exact (div_le_iff₀ hq).mp hi
    · rintro _ ⟨y, hy, rfl⟩; have hi := h .south x y hx hy
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_south,
        Bool.false_eq_true, ↓reduceIte] at hi
      exact (div_le_iff₀ hq).mp hi
  · cases i
    · have hle : lam.fl .east (x, y) ≤ maxFluxHetEW p.sideLen lam y :=
        le_max_of_le_left (le_csSup (hbddEW y hy).1 ⟨x, hx, rfl⟩)
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_east, ↓reduceIte]
      exact (div_le_div_of_nonneg_right hle (HetPolicy.qEW_pos hpol hy).le).trans (hEW y hy)
    · have hle : lam.fl .west (x, y) ≤ maxFluxHetEW p.sideLen lam y :=
        le_max_of_le_right (le_csSup (hbddEW y hy).2 ⟨x, hx, rfl⟩)
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_west, ↓reduceIte]
      exact (div_le_div_of_nonneg_right hle (HetPolicy.qEW_pos hpol hy).le).trans (hEW y hy)
    · have hle : lam.fl .north (x, y) ≤ maxFluxHetNS p.sideLen lam x :=
        le_max_of_le_left (le_csSup (hbddNS x hx).1 ⟨y, hy, rfl⟩)
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_north,
        Bool.false_eq_true, ↓reduceIte]
      exact (div_le_div_of_nonneg_right hle (HetPolicy.qNS_pos hpol hx).le).trans (hNS x hx)
    · have hle : lam.fl .south (x, y) ≤ maxFluxHetNS p.sideLen lam x :=
        le_max_of_le_right (le_csSup (hbddNS x hx).2 ⟨y, hy, rfl⟩)
      simp only [HetPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_south,
        Bool.false_eq_true, ↓reduceIte]
      exact (div_le_div_of_nonneg_right hle (HetPolicy.qNS_pos hpol hx).le).trans (hNS x hx)

/-- Continuous-flux corollary of `hetPolicy_satisfiesCapacity_iff`. -/
theorem hetPolicy_satisfiesCapacity_iff_of_continuousOn {p : TransitParams} {lam : DemandField}
    {pol : HetPolicy} (hp : p.IsPos) (hpol : pol.IsPositiveOn p.sideLen)
    (hcont : ∀ i : Direction,
      ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)) :
    pol.toTransitPolicy.SatisfiesCapacity p lam ↔
      (∀ y ∈ Set.Icc 0 p.sideLen, maxFluxHetEW p.sideLen lam y / pol.qEW y ≤ p.vehCapacity) ∧
      (∀ x ∈ Set.Icc 0 p.sideLen, maxFluxHetNS p.sideLen lam x / pol.qNS x ≤ p.vehCapacity) :=
  hetPolicy_satisfiesCapacity_iff hp hpol
    (fun _ hy ↦ ⟨bddAbove_sliceEW_flux_of_continuousOn .east (hcont .east) hy,
      bddAbove_sliceEW_flux_of_continuousOn .west (hcont .west) hy⟩)
    (fun _ hx ↦ ⟨bddAbove_sliceNS_flux_of_continuousOn .north (hcont .north) hx,
      bddAbove_sliceNS_flux_of_continuousOn .south (hcont .south) hx⟩)

end HetCapacity

/-! ### 4. Uniform `N × N` Cell Discretization and Discrete Objective (Section 4.1) -/

section DiscreteHet

/-- Cell center coordinate `(n + 1/2) * Δ` for cell index `n : Fin N` and cell width `Δ`. -/
@[expose] noncomputable def cellCenter (N : ℕ) (Δ : ℝ) (n : Fin N) : ℝ := ((n : ℝ) + 1 / 2) * Δ

theorem cellCenter_def (N : ℕ) (Δ : ℝ) (n : Fin N) :
    cellCenter N Δ n = ((n : ℝ) + 1 / 2) * Δ := rfl

theorem cellCenter_mem_Icc {N : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : Fin N) :
    cellCenter N Δ n ∈ Set.Icc 0 ((N : ℝ) * Δ) := by
  rw [cellCenter_def, Set.mem_Icc]
  refine ⟨mul_nonneg (by positivity) hΔ, mul_le_mul_of_nonneg_right ?_ hΔ⟩
  have hlt : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.isLt
  linarith

/-- Aggregated cell-discretized heterogeneous network demand data on an `N × N` grid of square
cells of side `Δ`. -/
@[ext]
structure DiscreteHetGrid (N : ℕ) where
  /-- Cell side length `Δ` (`km`), with `|R| = N * Δ`. -/
  cellWidth : ℝ
  /-- Row-summed boarding + alighting demand at row `n'`. -/
  boAlEW : Fin N → ℝ
  /-- Column-summed boarding + alighting demand at column `n`. -/
  boAlNS : Fin N → ℝ
  /-- Row-summed east/west boarding + transfer demand at row `n'`. -/
  boTrEW : Fin N → ℝ
  /-- Column-summed north/south boarding + transfer demand at column `n`. -/
  boTrNS : Fin N → ℝ
  /-- Row-summed north/south on-board flux `\Delta^2 \sum_n (\lambda_{fl}^N + \lambda_{fl}^S)`. -/
  flEW : Fin N → ℝ
  /-- Column-summed east/west on-board flux at column `n`. -/
  flNS : Fin N → ℝ
  /-- Total cell-integrated on-board flux `\Delta^2 \sum_{i, n, n'} \lambda_{fl}^i`. -/
  totalFl : ℝ
  /-- Total cell-integrated transferring demand `\Delta^2 \sum_{i, n, n'} \lambda_{tr}^i`. -/
  totalTr : ℝ
  /-- Peak east/west on-board flux `\lambda_{fl}^{EW}(y_{n'})` along row `n'`. -/
  peakFlEW : Fin N → ℝ
  /-- Peak north/south on-board flux `\lambda_{fl}^{NS}(x_n)` along column `n`. -/
  peakFlNS : Fin N → ℝ

namespace DiscreteHetGrid

/-- Positivity of cell width and nonnegativity of all aggregated discrete demand quantities. -/
@[expose] def IsNonneg {N : ℕ} (g : DiscreteHetGrid N) : Prop :=
  0 < g.cellWidth ∧ (∀ n', 0 ≤ g.boAlEW n') ∧ (∀ n, 0 ≤ g.boAlNS n) ∧
    (∀ n', 0 ≤ g.boTrEW n') ∧ (∀ n, 0 ≤ g.boTrNS n) ∧
    (∀ n', 0 ≤ g.flEW n') ∧ (∀ n, 0 ≤ g.flNS n) ∧ 0 ≤ g.totalFl ∧ 0 ≤ g.totalTr ∧
    (∀ n', 0 ≤ g.peakFlEW n') ∧ (∀ n, 0 ≤ g.peakFlNS n)

theorem isNonneg_def {N : ℕ} (g : DiscreteHetGrid N) :
    g.IsNonneg ↔ 0 < g.cellWidth ∧ (∀ n', 0 ≤ g.boAlEW n') ∧ (∀ n, 0 ≤ g.boAlNS n) ∧
      (∀ n', 0 ≤ g.boTrEW n') ∧ (∀ n, 0 ≤ g.boTrNS n) ∧
      (∀ n', 0 ≤ g.flEW n') ∧ (∀ n, 0 ≤ g.flNS n) ∧ 0 ≤ g.totalFl ∧ 0 ≤ g.totalTr ∧
      (∀ n', 0 ≤ g.peakFlEW n') ∧ (∀ n, 0 ≤ g.peakFlNS n) := by rfl

@[simp, grind =] theorem isNonneg_iff {N : ℕ} (g : DiscreteHetGrid N) :
    g.IsNonneg ↔ 0 < g.cellWidth ∧ (∀ n', 0 ≤ g.boAlEW n') ∧ (∀ n, 0 ≤ g.boAlNS n) ∧
      (∀ n', 0 ≤ g.boTrEW n') ∧ (∀ n, 0 ≤ g.boTrNS n) ∧
      (∀ n', 0 ≤ g.flEW n') ∧ (∀ n, 0 ≤ g.flNS n) ∧ 0 ≤ g.totalFl ∧ 0 ≤ g.totalTr ∧
      (∀ n', 0 ≤ g.peakFlEW n') ∧ (∀ n, 0 ≤ g.peakFlNS n) := Iff.rfl

/-- Construct a `DiscreteHetGrid N` from a continuous `DemandField` by evaluating at cell centers
`(x_n, y_{n'})` with cell area `Δ^2`. -/
@[expose]
noncomputable def ofDemandField (N : ℕ) (Δ : ℝ) (lam : DemandField) : DiscreteHetGrid N where
  cellWidth := Δ
  boAlEW n' := Δ ^ 2 * ∑ n : Fin N, ∑ i : Direction,
    (lam.bo i (cellCenter N Δ n, cellCenter N Δ n') +
      lam.al i (cellCenter N Δ n, cellCenter N Δ n'))
  boAlNS n := Δ ^ 2 * ∑ n' : Fin N, ∑ i : Direction,
    (lam.bo i (cellCenter N Δ n, cellCenter N Δ n') +
      lam.al i (cellCenter N Δ n, cellCenter N Δ n'))
  boTrEW n' := Δ ^ 2 * ∑ n : Fin N,
    ((lam.bo .east (cellCenter N Δ n, cellCenter N Δ n') +
      lam.tr .east (cellCenter N Δ n, cellCenter N Δ n')) +
     (lam.bo .west (cellCenter N Δ n, cellCenter N Δ n') +
      lam.tr .west (cellCenter N Δ n, cellCenter N Δ n')))
  boTrNS n := Δ ^ 2 * ∑ n' : Fin N,
    ((lam.bo .north (cellCenter N Δ n, cellCenter N Δ n') +
      lam.tr .north (cellCenter N Δ n, cellCenter N Δ n')) +
     (lam.bo .south (cellCenter N Δ n, cellCenter N Δ n') +
      lam.tr .south (cellCenter N Δ n, cellCenter N Δ n')))
  flEW n' := Δ ^ 2 * ∑ n : Fin N,
    (lam.fl .north (cellCenter N Δ n, cellCenter N Δ n') +
      lam.fl .south (cellCenter N Δ n, cellCenter N Δ n'))
  flNS n := Δ ^ 2 * ∑ n' : Fin N,
    (lam.fl .east (cellCenter N Δ n, cellCenter N Δ n') +
      lam.fl .west (cellCenter N Δ n, cellCenter N Δ n'))
  totalFl := Δ ^ 2 * ∑ i : Direction, ∑ n : Fin N, ∑ n' : Fin N,
    lam.fl i (cellCenter N Δ n, cellCenter N Δ n')
  totalTr := Δ ^ 2 * ∑ i : Direction, ∑ n : Fin N, ∑ n' : Fin N,
    lam.tr i (cellCenter N Δ n, cellCenter N Δ n')
  peakFlEW n' := (Finset.univ : Finset (Fin N)).sup' ⟨n', Finset.mem_univ n'⟩ fun n ↦
    max (lam.fl .east (cellCenter N Δ n, cellCenter N Δ n'))
      (lam.fl .west (cellCenter N Δ n, cellCenter N Δ n'))
  peakFlNS n := (Finset.univ : Finset (Fin N)).sup' ⟨n, Finset.mem_univ n⟩ fun n' ↦
    max (lam.fl .north (cellCenter N Δ n, cellCenter N Δ n'))
      (lam.fl .south (cellCenter N Δ n, cellCenter N Δ n'))

@[simp] theorem ofDemandField_cellWidth (N : ℕ) (Δ : ℝ) (lam : DemandField) :
    (ofDemandField N Δ lam).cellWidth = Δ := rfl

@[simp] theorem ofDemandField_boAlEW (N : ℕ) (Δ : ℝ) (lam : DemandField) (n' : Fin N) :
    (ofDemandField N Δ lam).boAlEW n' = Δ ^ 2 * ∑ n : Fin N, ∑ i : Direction,
      (lam.bo i (cellCenter N Δ n, cellCenter N Δ n') +
        lam.al i (cellCenter N Δ n, cellCenter N Δ n')) := rfl

@[simp] theorem ofDemandField_boAlNS (N : ℕ) (Δ : ℝ) (lam : DemandField) (n : Fin N) :
    (ofDemandField N Δ lam).boAlNS n = Δ ^ 2 * ∑ n' : Fin N, ∑ i : Direction,
      (lam.bo i (cellCenter N Δ n, cellCenter N Δ n') +
        lam.al i (cellCenter N Δ n, cellCenter N Δ n')) := rfl

@[simp] theorem ofDemandField_boTrEW (N : ℕ) (Δ : ℝ) (lam : DemandField) (n' : Fin N) :
    (ofDemandField N Δ lam).boTrEW n' = Δ ^ 2 * ∑ n : Fin N,
      ((lam.bo .east (cellCenter N Δ n, cellCenter N Δ n') +
        lam.tr .east (cellCenter N Δ n, cellCenter N Δ n')) +
       (lam.bo .west (cellCenter N Δ n, cellCenter N Δ n') +
        lam.tr .west (cellCenter N Δ n, cellCenter N Δ n'))) := rfl

@[simp] theorem ofDemandField_boTrNS (N : ℕ) (Δ : ℝ) (lam : DemandField) (n : Fin N) :
    (ofDemandField N Δ lam).boTrNS n = Δ ^ 2 * ∑ n' : Fin N,
      ((lam.bo .north (cellCenter N Δ n, cellCenter N Δ n') +
        lam.tr .north (cellCenter N Δ n, cellCenter N Δ n')) +
       (lam.bo .south (cellCenter N Δ n, cellCenter N Δ n') +
        lam.tr .south (cellCenter N Δ n, cellCenter N Δ n'))) := rfl

@[simp] theorem ofDemandField_flEW (N : ℕ) (Δ : ℝ) (lam : DemandField) (n' : Fin N) :
    (ofDemandField N Δ lam).flEW n' = Δ ^ 2 * ∑ n : Fin N,
      (lam.fl .north (cellCenter N Δ n, cellCenter N Δ n') +
        lam.fl .south (cellCenter N Δ n, cellCenter N Δ n')) := rfl

@[simp] theorem ofDemandField_flNS (N : ℕ) (Δ : ℝ) (lam : DemandField) (n : Fin N) :
    (ofDemandField N Δ lam).flNS n = Δ ^ 2 * ∑ n' : Fin N,
      (lam.fl .east (cellCenter N Δ n, cellCenter N Δ n') +
        lam.fl .west (cellCenter N Δ n, cellCenter N Δ n')) := rfl

@[simp] theorem ofDemandField_totalFl (N : ℕ) (Δ : ℝ) (lam : DemandField) :
    (ofDemandField N Δ lam).totalFl = Δ ^ 2 * ∑ i : Direction, ∑ n : Fin N, ∑ n' : Fin N,
      lam.fl i (cellCenter N Δ n, cellCenter N Δ n') := rfl

@[simp] theorem ofDemandField_totalTr (N : ℕ) (Δ : ℝ) (lam : DemandField) :
    (ofDemandField N Δ lam).totalTr = Δ ^ 2 * ∑ i : Direction, ∑ n : Fin N, ∑ n' : Fin N,
      lam.tr i (cellCenter N Δ n, cellCenter N Δ n') := rfl

@[simp] theorem ofDemandField_peakFlEW (N : ℕ) (Δ : ℝ) (lam : DemandField) (n' : Fin N) :
    (ofDemandField N Δ lam).peakFlEW n' =
      (Finset.univ : Finset (Fin N)).sup' ⟨n', Finset.mem_univ n'⟩ fun n ↦
        max (lam.fl .east (cellCenter N Δ n, cellCenter N Δ n'))
          (lam.fl .west (cellCenter N Δ n, cellCenter N Δ n')) := rfl

@[simp] theorem ofDemandField_peakFlNS (N : ℕ) (Δ : ℝ) (lam : DemandField) (n : Fin N) :
    (ofDemandField N Δ lam).peakFlNS n =
      (Finset.univ : Finset (Fin N)).sup' ⟨n, Finset.mem_univ n⟩ fun n' ↦
        max (lam.fl .north (cellCenter N Δ n, cellCenter N Δ n'))
          (lam.fl .south (cellCenter N Δ n, cellCenter N Δ n')) := rfl

/-- `DiscreteHetGrid.ofDemandField N Δ lam` satisfies `IsNonneg` whenever `0 < Δ` and `lam` is
nonnegative on `[0, N * Δ]^2`. -/
theorem ofDemandField_isNonneg {N : ℕ} {Δ : ℝ} {lam : DemandField}
    (hΔ : 0 < Δ) (hlam : lam.IsNonnegOn ((N : ℝ) * Δ)) :
    (ofDemandField N Δ lam).IsNonneg := by
  have hc (k : Fin N) : cellCenter N Δ k ∈ Set.Icc 0 ((N : ℝ) * Δ) := cellCenter_mem_Icc hΔ.le k
  rw [isNonneg_iff]
  refine ⟨hΔ,
    fun n' ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦
      add_nonneg (hlam.bo_nonneg i (hc n) (hc n')) (hlam.al_nonneg i (hc n) (hc n'))),
    fun n ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun n' _ ↦ Finset.sum_nonneg fun i _ ↦
      add_nonneg (hlam.bo_nonneg i (hc n) (hc n')) (hlam.al_nonneg i (hc n) (hc n'))),
    fun n' ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun n _ ↦ add_nonneg
      (add_nonneg (hlam.bo_nonneg .east (hc n) (hc n')) (hlam.tr_nonneg .east (hc n) (hc n')))
      (add_nonneg (hlam.bo_nonneg .west (hc n) (hc n')) (hlam.tr_nonneg .west (hc n) (hc n')))),
    fun n ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun n' _ ↦ add_nonneg
      (add_nonneg (hlam.bo_nonneg .north (hc n) (hc n')) (hlam.tr_nonneg .north (hc n) (hc n')))
      (add_nonneg (hlam.bo_nonneg .south (hc n) (hc n')) (hlam.tr_nonneg .south (hc n) (hc n')))),
    fun n' ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun n _ ↦
      add_nonneg (hlam.fl_nonneg .north (hc n) (hc n')) (hlam.fl_nonneg .south (hc n) (hc n'))),
    fun n ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun n' _ ↦
      add_nonneg (hlam.fl_nonneg .east (hc n) (hc n')) (hlam.fl_nonneg .west (hc n) (hc n'))),
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun n' _ ↦ hlam.fl_nonneg i (hc n) (hc n')),
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun n' _ ↦ hlam.tr_nonneg i (hc n) (hc n')),
    fun n' ↦ le_trans (le_max_of_le_left (hlam.fl_nonneg .east (hc n') (hc n')))
      (Finset.le_sup' (f := fun n ↦ max (lam.fl .east (cellCenter N Δ n, cellCenter N Δ n'))
        (lam.fl .west (cellCenter N Δ n, cellCenter N Δ n'))) (Finset.mem_univ n')),
    fun n ↦ le_trans (le_max_of_le_left (hlam.fl_nonneg .north (hc n) (hc n)))
      (Finset.le_sup' (f := fun n' ↦ max (lam.fl .north (cellCenter N Δ n, cellCenter N Δ n'))
        (lam.fl .south (cellCenter N Δ n, cellCenter N Δ n'))) (Finset.mem_univ n))⟩

end DiscreteHetGrid

/-- Cell-discretized heterogeneous transit network decision variables on `N` rows and `N`
columns. -/
@[ext]
structure DiscreteHetPolicy (N : ℕ) where
  /-- East/west line density `\delta_{EW}(y_{n'})` (`1/km`). -/
  deltaEW : Fin N → ℝ
  /-- North/south line density `\delta_{NS}(x_n)` (`1/km`). -/
  deltaNS : Fin N → ℝ
  /-- East/west service headway `h_{EW}(y_{n'})` (`hr/veh`). -/
  hEW : Fin N → ℝ
  /-- North/south service headway `h_{NS}(x_n)` (`hr/veh`). -/
  hNS : Fin N → ℝ

namespace DiscreteHetPolicy

/-- Strict positivity of all `4 N` cell-discretized decision variables. -/
@[expose]
def IsPos {N : ℕ} (pol : DiscreteHetPolicy N) : Prop :=
  (∀ n', 0 < pol.deltaEW n') ∧ (∀ n, 0 < pol.deltaNS n) ∧
    (∀ n', 0 < pol.hEW n') ∧ (∀ n, 0 < pol.hNS n)

theorem isPos_def {N : ℕ} (pol : DiscreteHetPolicy N) :
    pol.IsPos ↔ (∀ n', 0 < pol.deltaEW n') ∧ (∀ n, 0 < pol.deltaNS n) ∧
      (∀ n', 0 < pol.hEW n') ∧ (∀ n, 0 < pol.hNS n) := by rfl

@[simp, grind =] theorem isPos_iff {N : ℕ} (pol : DiscreteHetPolicy N) :
    pol.IsPos ↔ (∀ n', 0 < pol.deltaEW n') ∧ (∀ n, 0 < pol.deltaNS n) ∧
      (∀ n', 0 < pol.hEW n') ∧ (∀ n, 0 < pol.hNS n) := by rfl

/-- Discrete east/west vehicle flow `q_{EW}(n') = \delta_{EW}(n') / h_{EW}(n')`. -/
@[expose]
noncomputable def qEW {N : ℕ} (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  pol.deltaEW n' / pol.hEW n'

/-- Discrete north/south vehicle flow `q_{NS}(n) = \delta_{NS}(n) / h_{NS}(n)`. -/
@[expose]
noncomputable def qNS {N : ℕ} (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  pol.deltaNS n / pol.hNS n

theorem qEW_def {N : ℕ} (pol : DiscreteHetPolicy N) (n' : Fin N) :
    pol.qEW n' = pol.deltaEW n' / pol.hEW n' := rfl
theorem qNS_def {N : ℕ} (pol : DiscreteHetPolicy N) (n : Fin N) :
    pol.qNS n = pol.deltaNS n / pol.hNS n := rfl
theorem qEW_pos {N : ℕ} {pol : DiscreteHetPolicy N} (hpol : pol.IsPos) (n' : Fin N) :
    0 < pol.qEW n' := div_pos (hpol.1 n') (hpol.2.2.1 n')
theorem qNS_pos {N : ℕ} {pol : DiscreteHetPolicy N} (hpol : pol.IsPos) (n : Fin N) :
    0 < pol.qNS n := div_pos (hpol.2.1 n) (hpol.2.2.2 n)

/-- Embed `DiscreteHetPolicy N` into `Fin 4 × Fin N → ℝ`. -/
@[expose]
def toVec {N : ℕ} (pol : DiscreteHetPolicy N) : Fin 4 × Fin N → ℝ
  | (0, k) => pol.deltaEW k
  | (1, k) => pol.deltaNS k
  | (2, k) => pol.hEW k
  | (3, k) => pol.hNS k

/-- Reconstruct a `DiscreteHetPolicy N` from a coordinate vector in `Fin 4 × Fin N → ℝ`. -/
@[expose]
def ofVec {N : ℕ} (r : Fin 4 × Fin N → ℝ) : DiscreteHetPolicy N where
  deltaEW k := r (0, k)
  deltaNS k := r (1, k)
  hEW k := r (2, k)
  hNS k := r (3, k)

@[simp] theorem toVec_zero {N : ℕ} (pol : DiscreteHetPolicy N) (k : Fin N) :
    pol.toVec (0, k) = pol.deltaEW k := rfl
@[simp] theorem toVec_one {N : ℕ} (pol : DiscreteHetPolicy N) (k : Fin N) :
    pol.toVec (1, k) = pol.deltaNS k := rfl
@[simp] theorem toVec_two {N : ℕ} (pol : DiscreteHetPolicy N) (k : Fin N) :
    pol.toVec (2, k) = pol.hEW k := rfl
@[simp] theorem toVec_three {N : ℕ} (pol : DiscreteHetPolicy N) (k : Fin N) :
    pol.toVec (3, k) = pol.hNS k := rfl
@[simp] theorem ofVec_toVec {N : ℕ} (pol : DiscreteHetPolicy N) : ofVec pol.toVec = pol := by
  cases pol; rfl
@[simp] theorem toVec_ofVec {N : ℕ} (r : Fin 4 × Fin N → ℝ) : (ofVec r).toVec = r := by
  ext ⟨i, k⟩; fin_cases i <;> rfl

/-- Membership of `pol.toVec` in `positiveOrthant (Fin 4 × Fin N)` characterizes `pol.IsPos`. -/
theorem toVec_mem_posOrthant_iff {N : ℕ} (pol : DiscreteHetPolicy N) :
    pol.toVec ∈ positiveOrthant (Fin 4 × Fin N) ↔ pol.IsPos := by
  rw [mem_positiveOrthant_iff, isPos_iff]
  refine ⟨fun h ↦ ⟨fun k ↦ h (0, k), fun k ↦ h (1, k), fun k ↦ h (2, k), fun k ↦ h (3, k)⟩,
    fun h ⟨i, k⟩ ↦ ?_⟩
  fin_cases i
  · exact h.1 k
  · exact h.2.1 k
  · exact h.2.2.1 k
  · exact h.2.2.2 k

/-- Product topology on `DiscreteHetPolicy N` induced from `Fin 4 × Fin N → ℝ`. -/
instance instTopologicalSpace {N : ℕ} : TopologicalSpace (DiscreteHetPolicy N) :=
  TopologicalSpace.induced DiscreteHetPolicy.toVec inferInstance

theorem continuous_toVec {N : ℕ} : Continuous (DiscreteHetPolicy.toVec (N := N)) :=
  continuous_induced_dom

theorem continuous_ofVec {N : ℕ} : Continuous (DiscreteHetPolicy.ofVec (N := N)) := by
  refine continuous_induced_rng.mpr ?_
  rw [show DiscreteHetPolicy.toVec ∘ DiscreteHetPolicy.ofVec (N := N) = id from funext toVec_ofVec]
  exact continuous_id

/-- Homeomorphism between `DiscreteHetPolicy N` and `Fin 4 × Fin N → ℝ`. -/
@[expose]
def toVecHomeomorph (N : ℕ) : DiscreteHetPolicy N ≃ₜ (Fin 4 × Fin N → ℝ) where
  toFun := toVec; invFun := ofVec; left_inv := ofVec_toVec; right_inv := toVec_ofVec
  continuous_toFun := continuous_toVec; continuous_invFun := continuous_ofVec

@[simp] theorem toVecHomeomorph_apply {N : ℕ} (pol : DiscreteHetPolicy N) :
    toVecHomeomorph N pol = pol.toVec := rfl
@[simp] theorem toVecHomeomorph_symm_apply {N : ℕ} (r : Fin 4 × Fin N → ℝ) :
    (toVecHomeomorph N).symm r = ofVec r := rfl

end DiscreteHetPolicy

/-- Cell-discretized agency cost `Z_A` on an `N × N` grid. -/
@[expose]
noncomputable def discreteHetAgencyCost {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : ℝ :=
  p.unitLineCost *
    (2 * (N : ℝ) * g.cellWidth ^ 2 * ((∑ n', pol.deltaEW n') + (∑ n, pol.deltaNS n))) +
  p.unitStopCost * (4 * g.cellWidth ^ 2 * (∑ n', ∑ n, pol.deltaEW n' * pol.deltaNS n)) +
  p.unitVehDistCost *
    (2 * (N : ℝ) * g.cellWidth ^ 2 * ((∑ n', pol.qEW n') + (∑ n, pol.qNS n))) +
  p.unitVehTimeCost * (2 * g.cellWidth ^ 2 *
    ((∑ n', pol.qEW n' * ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n, pol.deltaNS n)) +
     (∑ n, pol.qNS n * ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n', pol.deltaEW n'))))

theorem discreteHetAgencyCost_def {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) :
    discreteHetAgencyCost p g pol =
      p.unitLineCost *
        (2 * (N : ℝ) * g.cellWidth ^ 2 * ((∑ n', pol.deltaEW n') + (∑ n, pol.deltaNS n))) +
      p.unitStopCost * (4 * g.cellWidth ^ 2 * (∑ n', ∑ n, pol.deltaEW n' * pol.deltaNS n)) +
      p.unitVehDistCost *
        (2 * (N : ℝ) * g.cellWidth ^ 2 * ((∑ n', pol.qEW n') + (∑ n, pol.qNS n))) +
      p.unitVehTimeCost * (2 * g.cellWidth ^ 2 *
        ((∑ n', pol.qEW n' * ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n, pol.deltaNS n)) +
         (∑ n, pol.qNS n * ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n', pol.deltaEW n')))) :=
  rfl

/-- Cell-discretized passenger cost `Z_P` on an `N × N` grid. -/
@[expose]
noncomputable def discreteHetPassengerCost {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : ℝ :=
  p.walkFactor *
    ((∑ n', g.boAlEW n' / (4 * p.walkSpeed * pol.deltaEW n')) +
     (∑ n, g.boAlNS n / (4 * p.walkSpeed * pol.deltaNS n))) +
  ((∑ n', g.boTrEW n' * (pol.hEW n' / 2)) + (∑ n, g.boTrNS n * (pol.hNS n / 2))) +
  (g.totalFl / p.cruiseSpeed + p.stopDelay * (∑ n, g.flNS n * pol.deltaNS n) +
   p.stopDelay * (∑ n', g.flEW n' * pol.deltaEW n')) +
  p.transferPenalty * g.totalTr

theorem discreteHetPassengerCost_def {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) :
    discreteHetPassengerCost p g pol =
      p.walkFactor *
        ((∑ n', g.boAlEW n' / (4 * p.walkSpeed * pol.deltaEW n')) +
         (∑ n, g.boAlNS n / (4 * p.walkSpeed * pol.deltaNS n))) +
      ((∑ n', g.boTrEW n' * (pol.hEW n' / 2)) + (∑ n, g.boTrNS n * (pol.hNS n / 2))) +
      (g.totalFl / p.cruiseSpeed + p.stopDelay * (∑ n, g.flNS n * pol.deltaNS n) +
       p.stopDelay * (∑ n', g.flEW n' * pol.deltaEW n')) +
      p.transferPenalty * g.totalTr := rfl

/-- Cell-discretized total system cost `Z = Z_A / \mu + Z_P` on an `N × N` grid. -/
@[expose]
noncomputable def discreteHetTotalCost {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : ℝ :=
  discreteHetAgencyCost p g pol / p.vot + discreteHetPassengerCost p g pol

theorem discreteHetTotalCost_def {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) :
    discreteHetTotalCost p g pol =
      discreteHetAgencyCost p g pol / p.vot + discreteHetPassengerCost p g pol := rfl

/-- Nonnegativity of `discreteHetPassengerCost` for positive parameters, nonnegative grid data,
and positive discrete policies. -/
theorem discreteHetPassengerCost_nonneg {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos) :
    0 ≤ discreteHetPassengerCost p g pol := by
  rw [discreteHetPassengerCost_def]
  have ha : 0 ≤ p.walkFactor *
      ((∑ n' : Fin N, g.boAlEW n' / (4 * p.walkSpeed * pol.deltaEW n')) +
       (∑ n : Fin N, g.boAlNS n / (4 * p.walkSpeed * pol.deltaNS n))) :=
    mul_nonneg hp.walkFactor_pos.le (add_nonneg
      (Finset.sum_nonneg fun n' _ ↦ div_nonneg (hg.2.1 n')
        (mul_nonneg (mul_nonneg (by norm_num) hp.walkSpeed_pos.le) (hpol.1 n').le))
      (Finset.sum_nonneg fun n _ ↦ div_nonneg (hg.2.2.1 n)
        (mul_nonneg (mul_nonneg (by norm_num) hp.walkSpeed_pos.le) (hpol.2.1 n).le)))
  have hw : 0 ≤ (∑ n' : Fin N, g.boTrEW n' * (pol.hEW n' / 2)) +
      (∑ n : Fin N, g.boTrNS n * (pol.hNS n / 2)) := add_nonneg
    (Finset.sum_nonneg fun n' _ ↦
      mul_nonneg (hg.2.2.2.1 n') (div_nonneg (hpol.2.2.1 n').le (by norm_num)))
    (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hg.2.2.2.2.1 n) (div_nonneg (hpol.2.2.2 n).le (by norm_num)))
  have hr : 0 ≤ g.totalFl / p.cruiseSpeed + p.stopDelay * (∑ n : Fin N, g.flNS n * pol.deltaNS n) +
      p.stopDelay * (∑ n' : Fin N, g.flEW n' * pol.deltaEW n') :=
    add_nonneg (add_nonneg (div_nonneg hg.2.2.2.2.2.2.2.1 hp.cruiseSpeed_pos.le)
      (mul_nonneg hp.stopDelay_nonneg
        (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hg.2.2.2.2.2.2.1 n) (hpol.2.1 n).le)))
      (mul_nonneg hp.stopDelay_nonneg
        (Finset.sum_nonneg fun n' _ ↦ mul_nonneg (hg.2.2.2.2.2.1 n') (hpol.1 n').le))
  linarith [mul_nonneg hp.transferPenalty_nonneg hg.2.2.2.2.2.2.2.2.1]

/-- Discrete slice capacity constraint `\lambda_{fl}^{EW}(y_{n'}) / q_{EW}(n') ≤ C` and
`\lambda_{fl}^{NS}(x_n) / q_{NS}(n) ≤ C`. -/
@[expose]
def discreteHetSatisfiesCapacity {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : Prop :=
  (∀ n' : Fin N, g.peakFlEW n' / pol.qEW n' ≤ p.vehCapacity) ∧
    (∀ n : Fin N, g.peakFlNS n / pol.qNS n ≤ p.vehCapacity)

theorem discreteHetSatisfiesCapacity_def {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) :
    discreteHetSatisfiesCapacity p g pol ↔
      (∀ n' : Fin N, g.peakFlEW n' / pol.qEW n' ≤ p.vehCapacity) ∧
        (∀ n : Fin N, g.peakFlNS n / pol.qNS n ≤ p.vehCapacity) := by rfl

@[simp, grind =] theorem discreteHetSatisfiesCapacity_iff {N : ℕ} (p : TransitParams)
    (g : DiscreteHetGrid N) (pol : DiscreteHetPolicy N) :
    discreteHetSatisfiesCapacity p g pol ↔
      (∀ n' : Fin N, g.peakFlEW n' / pol.qEW n' ≤ p.vehCapacity) ∧
        (∀ n : Fin N, g.peakFlNS n / pol.qNS n ≤ p.vehCapacity) := by rfl

/-- Equivalence between `discreteHetSatisfiesCapacity` on `DiscreteHetGrid.ofDemandField` and
cell-center capacity satisfaction across all four directions. -/
theorem discreteHetSatisfiesCapacity_ofDemandField_iff {N : ℕ} {p : TransitParams}
    {pol : DiscreteHetPolicy N} (Δ : ℝ) (lam : DemandField) (hpol : pol.IsPos) :
    discreteHetSatisfiesCapacity p (DiscreteHetGrid.ofDemandField N Δ lam) pol ↔
      (∀ n n' : Fin N,
        lam.fl .east (cellCenter N Δ n, cellCenter N Δ n') / pol.qEW n' ≤ p.vehCapacity ∧
        lam.fl .west (cellCenter N Δ n, cellCenter N Δ n') / pol.qEW n' ≤ p.vehCapacity) ∧
      (∀ n n' : Fin N,
        lam.fl .north (cellCenter N Δ n, cellCenter N Δ n') / pol.qNS n ≤ p.vehCapacity ∧
        lam.fl .south (cellCenter N Δ n, cellCenter N Δ n') / pol.qNS n ≤ p.vehCapacity) := by
  rw [discreteHetSatisfiesCapacity_iff]
  refine ⟨fun ⟨hEW, hNS⟩ ↦ ⟨fun n n' ↦ ?_, fun n n' ↦ ?_⟩,
    fun ⟨hEW, hNS⟩ ↦ ⟨fun n' ↦ ?_, fun n ↦ ?_⟩⟩
  · have hq := DiscreteHetPolicy.qEW_pos hpol n'
    have hsup := Finset.le_sup' (f := fun k ↦
      max (lam.fl .east (cellCenter N Δ k, cellCenter N Δ n'))
        (lam.fl .west (cellCenter N Δ k, cellCenter N Δ n'))) (Finset.mem_univ n)
    exact ⟨(div_le_div_of_nonneg_right ((le_max_left _ _).trans hsup) hq.le).trans (hEW n'),
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans hsup) hq.le).trans (hEW n')⟩
  · have hq := DiscreteHetPolicy.qNS_pos hpol n
    have hsup := Finset.le_sup' (f := fun k' ↦
      max (lam.fl .north (cellCenter N Δ n, cellCenter N Δ k'))
        (lam.fl .south (cellCenter N Δ n, cellCenter N Δ k'))) (Finset.mem_univ n')
    exact ⟨(div_le_div_of_nonneg_right ((le_max_left _ _).trans hsup) hq.le).trans (hNS n),
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans hsup) hq.le).trans (hNS n)⟩
  · have hq := DiscreteHetPolicy.qEW_pos hpol n'; rw [div_le_iff₀ hq]
    exact Finset.sup'_le ⟨n', Finset.mem_univ n'⟩ _ fun n _ ↦
      max_le ((div_le_iff₀ hq).mp (hEW n n').1) ((div_le_iff₀ hq).mp (hEW n n').2)
  · have hq := DiscreteHetPolicy.qNS_pos hpol n; rw [div_le_iff₀ hq]
    exact Finset.sup'_le ⟨n, Finset.mem_univ n⟩ _ fun n' _ ↦
      max_le ((div_le_iff₀ hq).mp (hNS n n').1) ((div_le_iff₀ hq).mp (hNS n n').2)

end DiscreteHet

end TransitNetwork

end Papers.arxiv_2603_16710

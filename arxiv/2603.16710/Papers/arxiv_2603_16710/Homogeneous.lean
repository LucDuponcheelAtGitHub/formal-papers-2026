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

/-!
# Homogeneous Grid Transit Network Specialization (Section 2.4)

Formalization of the homogeneous grid-based transit network specialization (Section 2.4),
closed-form agency and passenger cost identities, Section 2.4 vehicle-time erratum witness, and
directional capacity constraint equivalence from Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin,
and Xiaokuan Zhao, *Design of Transit Networks: Global Optimization of Continuous Approximation
Models via Geometric Programming* (`arXiv:2603.16710v1`).

## Main declarations

- **Homogeneous network specialization (Section 2.4)**:
  - `TransitNetwork.HomPolicy`, `TransitNetwork.HomPolicy.IsPos`, `TransitNetwork.HomPolicy.qEW`,
    `TransitNetwork.HomPolicy.qNS`, `TransitNetwork.HomPolicy.toTransitPolicy`,
    `TransitNetwork.HomPolicy.toTransitPolicy_isBidirectionalSymmetric`,
    `TransitNetwork.HomPolicy.toTransitPolicy_isPositiveOn_iff`.
  - `TransitNetwork.HomPolicy.toVec`, `TransitNetwork.HomPolicy.ofVec`,
    `TransitNetwork.HomPolicy.toVecEquiv`, `TransitNetwork.HomPolicy.toVec_mem_posOrthant_iff`,
    `TransitNetwork.HomPolicy.continuous_toVec`, `TransitNetwork.HomPolicy.continuous_ofVec`,
    `TransitNetwork.HomPolicy.toVecHomeomorph`.
- **Closed-form homogeneous metrics and erratum witness**:
  - `TransitNetwork.lineLength_homPolicy`, `TransitNetwork.numStops_homPolicy`,
    `TransitNetwork.vehDist_homPolicy`, `TransitNetwork.vehTime_homPolicy`,
    `TransitNetwork.agencyCost_homPolicy`, `TransitNetwork.accessTime_homPolicy`,
    `TransitNetwork.waitTime_homPolicy`, `TransitNetwork.rideTime_homPolicy`,
    `TransitNetwork.passengerCost_homPolicy`, `TransitNetwork.totalCost_homPolicy`.
  - `TransitNetwork.printedHomVehTime`, `TransitNetwork.vehTime_homPolicy_eq_two_mul_printed`,
    `TransitNetwork.printedHomVehTime_lt_vehTime`,
    `TransitNetwork.paperBenchmarkParams_printedHomVehTime_ne`.
- **Homogeneous capacity constraint**:
  - `TransitNetwork.maxFluxHomEW`, `TransitNetwork.maxFluxHomNS`,
    `TransitNetwork.bddAbove_flux_image_of_continuousOn`,
    `TransitNetwork.maxFluxHomEW_nonneg`, `TransitNetwork.maxFluxHomNS_nonneg`,
    `TransitNetwork.homPolicy_satisfiesCapacity_iff`,
    `TransitNetwork.homPolicy_satisfiesCapacity_iff_of_continuousOn`.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 2.4: `HomPolicy`, `HomPolicy.toTransitPolicy`,
    closed-form cost identities, `maxFluxHomEW`, `maxFluxHomNS`,
    `homPolicy_satisfiesCapacity_iff`.

## Formalization Notes

One statement discrepancy occurs in Section 2.4 of `arXiv:2603.16710v1`:
1. In Eq. (11), the homogeneous vehicle-time formula is
   printed without the overall factor of `2` coming from the two opposite directions in each pair
   `{E, W}` and `{N, S}` (`printedHomVehTime`). Integrating Eq. (3e) over `[0, |R|]^2`
   (or specializing Eq. (8) to constant policies) yields
   `vehTime p pol.toTransitPolicy = 2 * printedHomVehTime p pol`
   (`vehTime_homPolicy_eq_two_mul_printed`), so `printedHomVehTime p pol < vehTime p
   pol.toTransitPolicy` whenever `p.IsPos` and `pol.IsPos` (`printedHomVehTime_lt_vehTime`), with
   explicit benchmark discrepancy `29 / 3 ≠ 58 / 3` at `paperBenchmarkParams 25` and
   `⟨1, 1, 1, 1⟩` (`paperBenchmarkParams_printedHomVehTime_ne`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2603_16710

namespace TransitNetwork

open Optimization

/-! ### 1. Homogeneous Decision Variables and Policy Specialization -/

section HomPolicy

/-- Homogeneous transit network decision variables: spatially constant bidirectional-symmetric
line densities `\delta_{EW}, \delta_{NS}` (`1/km`) and headways `h_{EW}, h_{NS}` (`hr/veh`). -/
@[ext]
structure HomPolicy where
  /-- Constant east/west line density `\delta_{EW}` (`1/km`). -/
  deltaEW : ℝ
  /-- Constant north/south line density `\delta_{NS}` (`1/km`). -/
  deltaNS : ℝ
  /-- Constant east/west service headway `h_{EW}` (`hr/veh`). -/
  hEW : ℝ
  /-- Constant north/south service headway `h_{NS}` (`hr/veh`). -/
  hNS : ℝ

namespace HomPolicy

/-- Strict positivity constraint `\delta_{EW}, \delta_{NS}, h_{EW}, h_{NS} > 0` for a
homogeneous transit policy. -/
@[expose] def IsPos (pol : HomPolicy) : Prop :=
  0 < pol.deltaEW ∧ 0 < pol.deltaNS ∧ 0 < pol.hEW ∧ 0 < pol.hNS

/-- Definitional unfolding of `HomPolicy.IsPos`. -/
theorem isPos_def (pol : HomPolicy) :
    pol.IsPos ↔ 0 < pol.deltaEW ∧ 0 < pol.deltaNS ∧ 0 < pol.hEW ∧ 0 < pol.hNS := by rfl

@[simp, grind =] theorem isPos_iff (pol : HomPolicy) :
    pol.IsPos ↔ 0 < pol.deltaEW ∧ 0 < pol.deltaNS ∧ 0 < pol.hEW ∧ 0 < pol.hNS := Iff.rfl

namespace IsPos

theorem deltaEW_pos {pol : HomPolicy} (hpol : pol.IsPos) : 0 < pol.deltaEW := hpol.1
theorem deltaNS_pos {pol : HomPolicy} (hpol : pol.IsPos) : 0 < pol.deltaNS := hpol.2.1
theorem hEW_pos {pol : HomPolicy} (hpol : pol.IsPos) : 0 < pol.hEW := hpol.2.2.1
theorem hNS_pos {pol : HomPolicy} (hpol : pol.IsPos) : 0 < pol.hNS := hpol.2.2.2
theorem deltaEW_nonneg {pol : HomPolicy} (hpol : pol.IsPos) : 0 ≤ pol.deltaEW := hpol.1.le
theorem deltaNS_nonneg {pol : HomPolicy} (hpol : pol.IsPos) : 0 ≤ pol.deltaNS := hpol.2.1.le
theorem hEW_nonneg {pol : HomPolicy} (hpol : pol.IsPos) : 0 ≤ pol.hEW := hpol.2.2.1.le
theorem hNS_nonneg {pol : HomPolicy} (hpol : pol.IsPos) : 0 ≤ pol.hNS := hpol.2.2.2.le
theorem deltaEW_ne_zero {pol : HomPolicy} (hpol : pol.IsPos) : pol.deltaEW ≠ 0 := hpol.1.ne'
theorem deltaNS_ne_zero {pol : HomPolicy} (hpol : pol.IsPos) : pol.deltaNS ≠ 0 := hpol.2.1.ne'
theorem hEW_ne_zero {pol : HomPolicy} (hpol : pol.IsPos) : pol.hEW ≠ 0 := hpol.2.2.1.ne'
theorem hNS_ne_zero {pol : HomPolicy} (hpol : pol.IsPos) : pol.hNS ≠ 0 := hpol.2.2.2.ne'

end IsPos

/-- East/west vehicle flow `q_{EW} = \delta_{EW} / h_{EW}`. -/
@[expose] noncomputable def qEW (pol : HomPolicy) : ℝ := pol.deltaEW / pol.hEW

/-- North/south vehicle flow `q_{NS} = \delta_{NS} / h_{NS}`. -/
@[expose] noncomputable def qNS (pol : HomPolicy) : ℝ := pol.deltaNS / pol.hNS

/-- Definitional unfolding of `HomPolicy.qEW`. -/
theorem qEW_def (pol : HomPolicy) : pol.qEW = pol.deltaEW / pol.hEW := rfl

/-- Definitional unfolding of `HomPolicy.qNS`. -/
theorem qNS_def (pol : HomPolicy) : pol.qNS = pol.deltaNS / pol.hNS := rfl

/-- East/west vehicle flow is strictly positive for positive homogeneous policies. -/
theorem qEW_pos {pol : HomPolicy} (hpol : pol.IsPos) : 0 < pol.qEW := by
  rw [qEW_def]
  exact div_pos hpol.deltaEW_pos hpol.hEW_pos

/-- North/south vehicle flow is strictly positive for positive homogeneous policies. -/
theorem qNS_pos {pol : HomPolicy} (hpol : pol.IsPos) : 0 < pol.qNS := by
  rw [qNS_def]
  exact div_pos hpol.deltaNS_pos hpol.hNS_pos

/-- East/west vehicle flow is nonnegative for positive homogeneous policies. -/
theorem qEW_nonneg {pol : HomPolicy} (hpol : pol.IsPos) : 0 ≤ pol.qEW := (qEW_pos hpol).le

/-- North/south vehicle flow is nonnegative for positive homogeneous policies. -/
theorem qNS_nonneg {pol : HomPolicy} (hpol : pol.IsPos) : 0 ≤ pol.qNS := (qNS_pos hpol).le

/-- East/west vehicle flow is nonzero for positive homogeneous policies. -/
theorem qEW_ne_zero {pol : HomPolicy} (hpol : pol.IsPos) : pol.qEW ≠ 0 := (qEW_pos hpol).ne'

/-- North/south vehicle flow is nonzero for positive homogeneous policies. -/
theorem qNS_ne_zero {pol : HomPolicy} (hpol : pol.IsPos) : pol.qNS ≠ 0 := (qNS_pos hpol).ne'

/-- Embed a homogeneous policy `pol` as a spatially constant, bidirectional-symmetric
`TransitPolicy`. -/
@[expose] def toTransitPolicy (pol : HomPolicy) : TransitPolicy where
  density i _ := if i.isEW then pol.deltaEW else pol.deltaNS
  headway i _ := if i.isEW then pol.hEW else pol.hNS

/-- Definitional unfolding of `HomPolicy.toTransitPolicy`. -/
theorem toTransitPolicy_def (pol : HomPolicy) :
    pol.toTransitPolicy =
      { density := fun i _ ↦ if i.isEW then pol.deltaEW else pol.deltaNS
        headway := fun i _ ↦ if i.isEW then pol.hEW else pol.hNS } := rfl

@[simp] theorem toTransitPolicy_density (pol : HomPolicy) (i : Direction) (xy : ℝ × ℝ) :
    pol.toTransitPolicy.density i xy = if i.isEW then pol.deltaEW else pol.deltaNS := rfl

/-- Function-level form of `toTransitPolicy_density`. -/
theorem toTransitPolicy_density_fun (pol : HomPolicy) (i : Direction) :
    pol.toTransitPolicy.density i = fun _ ↦ if i.isEW then pol.deltaEW else pol.deltaNS := rfl

@[simp] theorem toTransitPolicy_headway (pol : HomPolicy) (i : Direction) (xy : ℝ × ℝ) :
    pol.toTransitPolicy.headway i xy = if i.isEW then pol.hEW else pol.hNS := rfl

/-- Evaluation of `TransitPolicy.vehicleFlow` on `pol.toTransitPolicy`. -/
@[simp] theorem toTransitPolicy_vehicleFlow (pol : HomPolicy) (i : Direction) (xy : ℝ × ℝ) :
    pol.toTransitPolicy.vehicleFlow i xy = if i.isEW then pol.qEW else pol.qNS := by
  rw [TransitPolicy.vehicleFlow_def pol.toTransitPolicy, qEW_def pol, qNS_def pol]
  cases i <;> simp

/-- Function-level form of `toTransitPolicy_vehicleFlow`. -/
theorem toTransitPolicy_vehicleFlow_fun (pol : HomPolicy) (i : Direction) :
    pol.toTransitPolicy.vehicleFlow i = fun _ ↦ if i.isEW then pol.qEW else pol.qNS := by
  ext xy
  exact toTransitPolicy_vehicleFlow pol i xy

/-- Every homogeneous policy induces a bidirectional-symmetric `TransitPolicy`. -/
theorem toTransitPolicy_isBidirectionalSymmetric (pol : HomPolicy) :
    pol.toTransitPolicy.IsBidirectionalSymmetric := by
  rw [TransitPolicy.isBidirectionalSymmetric_iff]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A positive homogeneous policy induces a `TransitPolicy` strictly positive on `[0, R]^2` for
every `R`. -/
theorem toTransitPolicy_isPositiveOn {pol : HomPolicy} (hpol : pol.IsPos) (R : ℝ) :
    pol.toTransitPolicy.IsPositiveOn R := by
  rw [TransitPolicy.isPositiveOn_iff]
  intro i _ _ _ _
  cases i <;> simp [hpol.deltaEW_pos, hpol.deltaNS_pos, hpol.hEW_pos, hpol.hNS_pos]

/-- When `0 ≤ R`, strict positivity of `pol.toTransitPolicy` on `[0, R]^2` is equivalent to
`pol.IsPos`. -/
theorem toTransitPolicy_isPositiveOn_iff {pol : HomPolicy} {R : ℝ} (hR : 0 ≤ R) :
    pol.toTransitPolicy.IsPositiveOn R ↔ pol.IsPos := by
  refine ⟨fun h ↦ ?_, fun h ↦ toTransitPolicy_isPositiveOn h R⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 R := Set.left_mem_Icc.mpr hR
  rw [isPos_iff]
  exact ⟨h.density_pos .east h0 h0, h.density_pos .north h0 h0,
    h.headway_pos .east h0 h0, h.headway_pos .north h0 h0⟩

/-- Embedding `HomPolicy` into `TransitPolicy` is injective. -/
theorem toTransitPolicy_injective : Function.Injective HomPolicy.toTransitPolicy := by
  intro pol₁ pol₂ h
  have hdE := congrArg (fun tp : TransitPolicy ↦ tp.density .east (0, 0)) h
  have hdN := congrArg (fun tp : TransitPolicy ↦ tp.density .north (0, 0)) h
  have hhE := congrArg (fun tp : TransitPolicy ↦ tp.headway .east (0, 0)) h
  have hhN := congrArg (fun tp : TransitPolicy ↦ tp.headway .north (0, 0)) h
  simp only [toTransitPolicy_density, toTransitPolicy_headway, Direction.isEW_east,
    Direction.isEW_north, ↓reduceIte, Bool.false_eq_true] at hdE hdN hhE hhN
  exact HomPolicy.ext hdE hdN hhE hhN

/-- Convert a homogeneous policy to its coordinate vector `![deltaEW, deltaNS, hEW, hNS]` in
`Fin 4 → ℝ`. -/
@[expose] def toVec (pol : HomPolicy) : Fin 4 → ℝ := ![pol.deltaEW, pol.deltaNS, pol.hEW, pol.hNS]

/-- Construct a homogeneous policy from a coordinate vector `r : Fin 4 → ℝ`. -/
@[expose] def ofVec (r : Fin 4 → ℝ) : HomPolicy := ⟨r 0, r 1, r 2, r 3⟩

/-- Definitional unfolding of `HomPolicy.toVec`. -/
theorem toVec_def (pol : HomPolicy) :
    pol.toVec = ![pol.deltaEW, pol.deltaNS, pol.hEW, pol.hNS] := rfl

/-- Definitional unfolding of `HomPolicy.ofVec`. -/
theorem ofVec_def (r : Fin 4 → ℝ) : ofVec r = ⟨r 0, r 1, r 2, r 3⟩ := rfl

@[simp] theorem toVec_zero (pol : HomPolicy) : pol.toVec 0 = pol.deltaEW := rfl
@[simp] theorem toVec_one (pol : HomPolicy) : pol.toVec 1 = pol.deltaNS := rfl
@[simp] theorem toVec_two (pol : HomPolicy) : pol.toVec 2 = pol.hEW := rfl
@[simp] theorem toVec_three (pol : HomPolicy) : pol.toVec 3 = pol.hNS := rfl

@[simp] theorem ofVec_deltaEW (r : Fin 4 → ℝ) : (ofVec r).deltaEW = r 0 := rfl
@[simp] theorem ofVec_deltaNS (r : Fin 4 → ℝ) : (ofVec r).deltaNS = r 1 := rfl
@[simp] theorem ofVec_hEW (r : Fin 4 → ℝ) : (ofVec r).hEW = r 2 := rfl
@[simp] theorem ofVec_hNS (r : Fin 4 → ℝ) : (ofVec r).hNS = r 3 := rfl

@[simp] theorem ofVec_toVec (pol : HomPolicy) : ofVec pol.toVec = pol := by
  cases pol; rfl

@[simp] theorem toVec_ofVec (r : Fin 4 → ℝ) : (ofVec r).toVec = r := by
  ext i
  fin_cases i <;> rfl

/-- `HomPolicy.toVec` is injective. -/
theorem toVec_injective : Function.Injective HomPolicy.toVec :=
  Function.LeftInverse.injective ofVec_toVec

/-- `HomPolicy.ofVec` is injective. -/
theorem ofVec_injective : Function.Injective HomPolicy.ofVec :=
  Function.LeftInverse.injective toVec_ofVec

/-- Bundled equivalence between `HomPolicy` and `Fin 4 → ℝ`. -/
@[expose] def toVecEquiv : HomPolicy ≃ (Fin 4 → ℝ) where
  toFun := toVec
  invFun := ofVec
  left_inv := ofVec_toVec
  right_inv := toVec_ofVec

@[simp] theorem toVecEquiv_apply (pol : HomPolicy) : toVecEquiv pol = pol.toVec := rfl
@[simp] theorem toVecEquiv_symm_apply (r : Fin 4 → ℝ) : toVecEquiv.symm r = ofVec r := rfl

/-- Membership of `pol.toVec` in `positiveOrthant (Fin 4)` characterizes `pol.IsPos`. -/
theorem toVec_mem_posOrthant_iff (pol : HomPolicy) :
    pol.toVec ∈ positiveOrthant (Fin 4) ↔ pol.IsPos := by
  rw [mem_positiveOrthant_iff, isPos_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun h i ↦ ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Strict positivity of `ofVec r` characterizes `r ∈ positiveOrthant (Fin 4)`. -/
theorem ofVec_isPos_iff (r : Fin 4 → ℝ) : (ofVec r).IsPos ↔ r ∈ positiveOrthant (Fin 4) := by
  rw [← toVec_mem_posOrthant_iff, toVec_ofVec]

/-- Product topology on `HomPolicy` induced from `Fin 4 → ℝ` via `HomPolicy.toVec`. -/
instance instTopologicalSpace : TopologicalSpace HomPolicy :=
  TopologicalSpace.induced HomPolicy.toVec inferInstance

/-- The coordinate map `HomPolicy.toVec` is continuous. -/
theorem continuous_toVec : Continuous HomPolicy.toVec :=
  continuous_induced_dom

/-- The inverse coordinate map `HomPolicy.ofVec` is continuous. -/
theorem continuous_ofVec : Continuous HomPolicy.ofVec := by
  refine continuous_induced_rng.mpr ?_
  have hcomp : HomPolicy.toVec ∘ HomPolicy.ofVec = id := funext toVec_ofVec
  rw [hcomp]
  exact continuous_id

/-- Homeomorphism between `HomPolicy` and `Fin 4 → ℝ`. -/
@[expose] def toVecHomeomorph : HomPolicy ≃ₜ (Fin 4 → ℝ) where
  toFun := toVec
  invFun := ofVec
  left_inv := ofVec_toVec
  right_inv := toVec_ofVec
  continuous_toFun := continuous_toVec
  continuous_invFun := continuous_ofVec

@[simp] theorem toVecHomeomorph_apply (pol : HomPolicy) : toVecHomeomorph pol = pol.toVec := rfl
@[simp] theorem toVecHomeomorph_symm_apply (r : Fin 4 → ℝ) :
    toVecHomeomorph.symm r = ofVec r := rfl

end HomPolicy

end HomPolicy

/-! ### 2. Closed-Form Homogeneous Objective and Erratum 1 -/

section HomObjective

/-- Closed-form line infrastructure length `N_l = 2 |R|^2 (\delta_{EW} + \delta_{NS})` for a
homogeneous policy. -/
theorem lineLength_homPolicy (p : TransitParams) (pol : HomPolicy) :
    lineLength p pol.toTransitPolicy = 2 * p.sideLen ^ 2 * (pol.deltaEW + pol.deltaNS) := by
  rw [lineLength_def p pol.toTransitPolicy, sum_direction_eq]
  simp only [HomPolicy.toTransitPolicy_density_fun, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_const]
  ring

/-- Closed-form number of stops `N_s = 4 |R|^2 \delta_{EW} \delta_{NS}` for a homogeneous
policy. -/
theorem numStops_homPolicy (p : TransitParams) (pol : HomPolicy) :
    numStops p pol.toTransitPolicy = 4 * p.sideLen ^ 2 * pol.deltaEW * pol.deltaNS := by
  rw [numStops_def p pol.toTransitPolicy, sum_direction_eq]
  simp only [HomPolicy.toTransitPolicy_density, Direction.perp_east, Direction.perp_west,
    Direction.perp_north, Direction.perp_south, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_const]
  ring

/-- Closed-form vehicle distance traveled `N_k = 2 |R|^2 (q_{EW} + q_{NS})` for a homogeneous
policy. -/
theorem vehDist_homPolicy (p : TransitParams) (pol : HomPolicy) :
    vehDist p pol.toTransitPolicy = 2 * p.sideLen ^ 2 * (pol.qEW + pol.qNS) := by
  rw [vehDist_def p pol.toTransitPolicy, sum_direction_eq]
  simp only [HomPolicy.toTransitPolicy_vehicleFlow_fun, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_const]
  ring

/-- Closed-form vehicle time traveled
`N_h = 2 |R|^2 (q_{EW} (1/v + \tau \delta_{NS}) + q_{NS} (1/v + \tau \delta_{EW}))` for a
homogeneous policy (Eq. (11) repaired with factor `2`). -/
theorem vehTime_homPolicy (p : TransitParams) (pol : HomPolicy) :
    vehTime p pol.toTransitPolicy =
      2 * p.sideLen ^ 2 *
        (pol.qEW * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS) +
          pol.qNS * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW)) := by
  rw [vehTime_def p pol.toTransitPolicy, sum_direction_eq]
  simp only [HomPolicy.toTransitPolicy_vehicleFlow, HomPolicy.toTransitPolicy_density,
    Direction.perp_east, Direction.perp_west, Direction.perp_north, Direction.perp_south,
    Direction.isEW_east, Direction.isEW_west, Direction.isEW_north, Direction.isEW_south,
    ↓reduceIte, Bool.false_eq_true, rectIntegral_const]
  ring

/-- Closed-form agency cost `Z_A` for a homogeneous policy. -/
theorem agencyCost_homPolicy (p : TransitParams) (pol : HomPolicy) :
    agencyCost p pol.toTransitPolicy =
      p.unitLineCost * (2 * p.sideLen ^ 2 * (pol.deltaEW + pol.deltaNS)) +
      p.unitStopCost * (4 * p.sideLen ^ 2 * pol.deltaEW * pol.deltaNS) +
      p.unitVehDistCost * (2 * p.sideLen ^ 2 * (pol.qEW + pol.qNS)) +
      p.unitVehTimeCost * (2 * p.sideLen ^ 2 *
        (pol.qEW * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS) +
          pol.qNS * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW))) := by
  rw [agencyCost_def p pol.toTransitPolicy, lineLength_homPolicy, numStops_homPolicy,
    vehDist_homPolicy, vehTime_homPolicy]

/-- Closed-form passenger access and egress time `T_a` for a homogeneous policy, obtained by
factoring the spatially constant access term out of `rectIntegral` without integrability
hypotheses on `lam`. -/
theorem accessTime_homPolicy (p : TransitParams) (lam : DemandField) (pol : HomPolicy) :
    accessTime p lam pol.toTransitPolicy =
      p.walkFactor *
        (∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)) *
        (1 / (4 * p.walkSpeed * pol.deltaEW) + 1 / (4 * p.walkSpeed * pol.deltaNS)) := by
  rw [accessTime_def, mul_assoc]
  congr 1
  have hterm :
      (∑ i : Direction, rectIntegral p.sideLen
        (fun xy ↦ (lam.bo i xy + lam.al i xy) *
          (1 / (4 * p.walkSpeed * pol.toTransitPolicy.density i xy) +
            1 / (4 * p.walkSpeed * pol.toTransitPolicy.density i.perp xy)))) =
      ∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy) *
        (1 / (4 * p.walkSpeed * pol.deltaEW) + 1 / (4 * p.walkSpeed * pol.deltaNS)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases i <;>
      simp only [HomPolicy.toTransitPolicy_density, Direction.perp_east, Direction.perp_west,
        Direction.perp_north, Direction.perp_south, Direction.isEW_east, Direction.isEW_west,
        Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
        rectIntegral_mul_const]
    · ring
    · ring
  rw [hterm, ← Finset.sum_mul]

/-- Closed-form passenger out-of-vehicle wait time `T_w` for a homogeneous policy. -/
theorem waitTime_homPolicy (p : TransitParams) (lam : DemandField) (pol : HomPolicy) :
    waitTime p lam pol.toTransitPolicy =
      (rectIntegral p.sideLen (fun xy ↦ lam.bo .east xy + lam.tr .east xy) +
        rectIntegral p.sideLen (fun xy ↦ lam.bo .west xy + lam.tr .west xy)) * (pol.hEW / 2) +
      (rectIntegral p.sideLen (fun xy ↦ lam.bo .north xy + lam.tr .north xy) +
        rectIntegral p.sideLen (fun xy ↦ lam.bo .south xy + lam.tr .south xy)) * (pol.hNS / 2) := by
  rw [waitTime_def p lam pol.toTransitPolicy, sum_direction_eq]
  simp only [HomPolicy.toTransitPolicy_headway, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_mul_const]
  ring

/-- Closed-form passenger in-vehicle ride time `T_r` for a homogeneous policy. -/
theorem rideTime_homPolicy (p : TransitParams) (lam : DemandField) (pol : HomPolicy) :
    rideTime p lam pol.toTransitPolicy =
      (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed +
      p.stopDelay *
        (rectIntegral p.sideLen (lam.fl .east) + rectIntegral p.sideLen (lam.fl .west)) *
        pol.deltaNS +
      p.stopDelay *
        (rectIntegral p.sideLen (lam.fl .north) + rectIntegral p.sideLen (lam.fl .south)) *
        pol.deltaEW := by
  rw [rideTime_def p lam pol.toTransitPolicy, sum_direction_eq, sum_direction_eq]
  simp only [HomPolicy.toTransitPolicy_density, Direction.perp_east, Direction.perp_west,
    Direction.perp_north, Direction.perp_south, Direction.isEW_east, Direction.isEW_west,
    Direction.isEW_north, Direction.isEW_south, ↓reduceIte, Bool.false_eq_true,
    rectIntegral_mul_const]
  ring

/-- Closed-form passenger cost `Z_P` for a homogeneous policy. -/
theorem passengerCost_homPolicy (p : TransitParams) (lam : DemandField) (pol : HomPolicy) :
    passengerCost p lam pol.toTransitPolicy =
      p.walkFactor *
        (∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)) *
        (1 / (4 * p.walkSpeed * pol.deltaEW) + 1 / (4 * p.walkSpeed * pol.deltaNS)) +
      (rectIntegral p.sideLen (fun xy ↦ lam.bo .east xy + lam.tr .east xy) +
        rectIntegral p.sideLen (fun xy ↦ lam.bo .west xy + lam.tr .west xy)) * (pol.hEW / 2) +
      (rectIntegral p.sideLen (fun xy ↦ lam.bo .north xy + lam.tr .north xy) +
        rectIntegral p.sideLen (fun xy ↦ lam.bo .south xy + lam.tr .south xy)) * (pol.hNS / 2) +
      (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed +
      p.stopDelay *
        (rectIntegral p.sideLen (lam.fl .east) + rectIntegral p.sideLen (lam.fl .west)) *
        pol.deltaNS +
      p.stopDelay *
        (rectIntegral p.sideLen (lam.fl .north) + rectIntegral p.sideLen (lam.fl .south)) *
        pol.deltaEW +
      p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i) := by
  rw [passengerCost_def p lam pol.toTransitPolicy, accessTime_homPolicy, waitTime_homPolicy,
    rideTime_homPolicy, transferCost_def]
  ring

/-- Closed-form total system cost `Z = Z_A / \mu + Z_P` for a homogeneous policy. -/
theorem totalCost_homPolicy (p : TransitParams) (lam : DemandField) (pol : HomPolicy) :
    totalCost p lam pol.toTransitPolicy =
      (p.unitLineCost * (2 * p.sideLen ^ 2 * (pol.deltaEW + pol.deltaNS)) +
        p.unitStopCost * (4 * p.sideLen ^ 2 * pol.deltaEW * pol.deltaNS) +
        p.unitVehDistCost * (2 * p.sideLen ^ 2 * (pol.qEW + pol.qNS)) +
        p.unitVehTimeCost * (2 * p.sideLen ^ 2 *
          (pol.qEW * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS) +
            pol.qNS * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW)))) / p.vot +
      p.walkFactor *
        (∑ i : Direction, rectIntegral p.sideLen (fun xy ↦ lam.bo i xy + lam.al i xy)) *
        (1 / (4 * p.walkSpeed * pol.deltaEW) + 1 / (4 * p.walkSpeed * pol.deltaNS)) +
      (rectIntegral p.sideLen (fun xy ↦ lam.bo .east xy + lam.tr .east xy) +
        rectIntegral p.sideLen (fun xy ↦ lam.bo .west xy + lam.tr .west xy)) * (pol.hEW / 2) +
      (rectIntegral p.sideLen (fun xy ↦ lam.bo .north xy + lam.tr .north xy) +
        rectIntegral p.sideLen (fun xy ↦ lam.bo .south xy + lam.tr .south xy)) * (pol.hNS / 2) +
      (∑ i : Direction, rectIntegral p.sideLen (lam.fl i)) / p.cruiseSpeed +
      p.stopDelay *
        (rectIntegral p.sideLen (lam.fl .east) + rectIntegral p.sideLen (lam.fl .west)) *
        pol.deltaNS +
      p.stopDelay *
        (rectIntegral p.sideLen (lam.fl .north) + rectIntegral p.sideLen (lam.fl .south)) *
        pol.deltaEW +
      p.transferPenalty * ∑ i : Direction, rectIntegral p.sideLen (lam.tr i) := by
  rw [totalCost_eq_div p lam pol.toTransitPolicy, agencyCost_homPolicy, passengerCost_homPolicy]
  ring

/-- Verbatim printed homogeneous vehicle-time expression from Eq. (11), which omits the factor
`2` from summing opposite directions `{E, W}` and `{N, S}`. -/
@[expose] noncomputable def printedHomVehTime (p : TransitParams) (pol : HomPolicy) : ℝ :=
  p.sideLen ^ 2 *
    (pol.qEW * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS) +
      pol.qNS * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW))

/-- Definitional unfolding of `printedHomVehTime`. -/
theorem printedHomVehTime_def (p : TransitParams) (pol : HomPolicy) :
    printedHomVehTime p pol =
      p.sideLen ^ 2 *
        (pol.qEW * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS) +
          pol.qNS * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW)) := rfl

/-- Exact discrepancy factor: `vehTime p pol.toTransitPolicy = 2 * printedHomVehTime p pol`. -/
theorem vehTime_homPolicy_eq_two_mul_printed (p : TransitParams) (pol : HomPolicy) :
    vehTime p pol.toTransitPolicy = 2 * printedHomVehTime p pol := by
  rw [vehTime_homPolicy p pol, printedHomVehTime_def p pol]
  ring

/-- Positivity of `printedHomVehTime` for positive parameters and positive homogeneous policies. -/
theorem printedHomVehTime_pos {p : TransitParams} {pol : HomPolicy}
    (hp : p.IsPos) (hpol : pol.IsPos) : 0 < printedHomVehTime p pol := by
  rw [printedHomVehTime_def]
  have hEW : 0 < pol.qEW * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaNS) :=
    mul_pos (HomPolicy.qEW_pos hpol)
      (add_pos_of_pos_of_nonneg (one_div_pos.mpr hp.cruiseSpeed_pos)
        (mul_nonneg hp.stopDelay_nonneg hpol.deltaNS_nonneg))
  have hNS : 0 < pol.qNS * (1 / p.cruiseSpeed + p.stopDelay * pol.deltaEW) :=
    mul_pos (HomPolicy.qNS_pos hpol)
      (add_pos_of_pos_of_nonneg (one_div_pos.mpr hp.cruiseSpeed_pos)
        (mul_nonneg hp.stopDelay_nonneg hpol.deltaEW_nonneg))
  exact mul_pos (sq_pos_of_pos hp.sideLen_pos) (add_pos hEW hNS)

/-- For all positive parameters and positive homogeneous policies, the printed vehicle-time
formula is strictly smaller than the true integrated vehicle time `vehTime`. -/
theorem printedHomVehTime_lt_vehTime {p : TransitParams} {pol : HomPolicy}
    (hp : p.IsPos) (hpol : pol.IsPos) :
    printedHomVehTime p pol < vehTime p pol.toTransitPolicy := by
  rw [vehTime_homPolicy_eq_two_mul_printed]
  linarith [printedHomVehTime_pos hp hpol]

/-- Concrete Erratum 1 counterexample on the paper benchmark `paperBenchmarkParams 25` and unit
homogeneous policy `⟨1, 1, 1, 1⟩`: `printedHomVehTime` equals `29 / 3`, while the integrated
`vehTime` equals `58 / 3`. -/
theorem paperBenchmarkParams_printedHomVehTime_ne :
    let p := paperBenchmarkParams 25
    let pol : HomPolicy := ⟨1, 1, 1, 1⟩
    p.IsPos ∧ pol.IsPos ∧
      printedHomVehTime p pol = 29 / 3 ∧
      vehTime p pol.toTransitPolicy = 58 / 3 ∧
      printedHomVehTime p pol ≠ vehTime p pol.toTransitPolicy := by
  intro p pol
  have hp : p.IsPos := paperBenchmarkParams_25_isPos
  have hpol : pol.IsPos := by simp [pol]
  have hpr : printedHomVehTime p pol = 29 / 3 := by
    rw [printedHomVehTime_def, HomPolicy.qEW_def, HomPolicy.qNS_def]
    simp only [p, pol, paperBenchmarkParams_sideLen, paperBenchmarkParams_cruiseSpeed,
      paperBenchmarkParams_stopDelay]
    norm_num
  have htrue : vehTime p pol.toTransitPolicy = 58 / 3 := by
    rw [vehTime_homPolicy_eq_two_mul_printed, hpr]
    norm_num
  refine ⟨hp, hpol, hpr, htrue, ?_⟩
  rw [hpr, htrue]
  norm_num

end HomObjective

/-! ### 3. Homogeneous Capacity Constraint -/

section HomCapacity

/-- Maximum east/west on-board passenger flux `\lambda_{fl}^{EW}` over `[0, R]^2`. -/
@[expose]
noncomputable def maxFluxHomEW (R : ℝ) (lam : DemandField) : ℝ :=
  max
    (sSup (lam.fl .east '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
    (sSup (lam.fl .west '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))

/-- Maximum north/south on-board passenger flux `\lambda_{fl}^{NS}` over `[0, R]^2`. -/
@[expose]
noncomputable def maxFluxHomNS (R : ℝ) (lam : DemandField) : ℝ :=
  max
    (sSup (lam.fl .north '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
    (sSup (lam.fl .south '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))

/-- Definitional unfolding of `maxFluxHomEW`. -/
theorem maxFluxHomEW_def (R : ℝ) (lam : DemandField) :
    maxFluxHomEW R lam =
      max
        (sSup (lam.fl .east '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
        (sSup (lam.fl .west '' (Set.Icc 0 R ×ˢ Set.Icc 0 R))) := rfl

/-- Definitional unfolding of `maxFluxHomNS`. -/
theorem maxFluxHomNS_def (R : ℝ) (lam : DemandField) :
    maxFluxHomNS R lam =
      max
        (sSup (lam.fl .north '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
        (sSup (lam.fl .south '' (Set.Icc 0 R ×ˢ Set.Icc 0 R))) := rfl

/-- Boundedness above of the directional flux image over `[0, R]^2` for continuous flux
densities. -/
theorem bddAbove_flux_image_of_continuousOn {R : ℝ} {lam : DemandField} (i : Direction)
    (hcont : ContinuousOn (lam.fl i) (Set.Icc 0 R ×ˢ Set.Icc 0 R)) :
    BddAbove (lam.fl i '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)) :=
  ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont).bddAbove

/-- Nonnegativity of `maxFluxHomEW` for nonnegative demand on `[0, R]^2` (`0 ≤ R`) with
bounded flux images. -/
theorem maxFluxHomEW_nonneg {R : ℝ} {lam : DemandField} (hR : 0 ≤ R)
    (hlam : lam.IsNonnegOn R)
    (hbddE : BddAbove (lam.fl .east '' (Set.Icc 0 R ×ˢ Set.Icc 0 R))) :
    0 ≤ maxFluxHomEW R lam := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 R := Set.left_mem_Icc.mpr hR
  have hmem : lam.fl .east (0, 0) ∈ lam.fl .east '' (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
    ⟨(0, 0), ⟨h0, h0⟩, rfl⟩
  rw [maxFluxHomEW_def]
  exact le_trans (hlam.fl_nonneg .east h0 h0) (le_max_of_le_left (le_csSup hbddE hmem))

/-- Nonnegativity of `maxFluxHomNS` for nonnegative demand on `[0, R]^2` (`0 ≤ R`) with
bounded flux images. -/
theorem maxFluxHomNS_nonneg {R : ℝ} {lam : DemandField} (hR : 0 ≤ R)
    (hlam : lam.IsNonnegOn R)
    (hbddN : BddAbove (lam.fl .north '' (Set.Icc 0 R ×ˢ Set.Icc 0 R))) :
    0 ≤ maxFluxHomNS R lam := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 R := Set.left_mem_Icc.mpr hR
  have hmem : lam.fl .north (0, 0) ∈ lam.fl .north '' (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
    ⟨(0, 0), ⟨h0, h0⟩, rfl⟩
  rw [maxFluxHomNS_def]
  exact le_trans (hlam.fl_nonneg .north h0 h0) (le_max_of_le_left (le_csSup hbddN hmem))

private theorem flux_east_le_maxFluxHomEW {R : ℝ} {lam : DemandField}
    (hbdd : BddAbove (lam.fl .east '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
    {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    lam.fl .east (x, y) ≤ maxFluxHomEW R lam := by
  rw [maxFluxHomEW_def]
  exact le_max_of_le_left (le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

private theorem flux_west_le_maxFluxHomEW {R : ℝ} {lam : DemandField}
    (hbdd : BddAbove (lam.fl .west '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
    {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    lam.fl .west (x, y) ≤ maxFluxHomEW R lam := by
  rw [maxFluxHomEW_def]
  exact le_max_of_le_right (le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

private theorem flux_north_le_maxFluxHomNS {R : ℝ} {lam : DemandField}
    (hbdd : BddAbove (lam.fl .north '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
    {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    lam.fl .north (x, y) ≤ maxFluxHomNS R lam := by
  rw [maxFluxHomNS_def]
  exact le_max_of_le_left (le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

private theorem flux_south_le_maxFluxHomNS {R : ℝ} {lam : DemandField}
    (hbdd : BddAbove (lam.fl .south '' (Set.Icc 0 R ×ˢ Set.Icc 0 R)))
    {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) :
    lam.fl .south (x, y) ≤ maxFluxHomNS R lam := by
  rw [maxFluxHomNS_def]
  exact le_max_of_le_right (le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

/-- Homogeneous capacity equivalence: for positive
parameters and positive homogeneous policies with bounded directional flux images on
`[0, |R|]^2`, the pointwise capacity constraint holds iff `\lambda_{fl}^{EW} / q_{EW} ≤ C` and
`\lambda_{fl}^{NS} / q_{NS} ≤ C`. -/
theorem homPolicy_satisfiesCapacity_iff {p : TransitParams} {lam : DemandField}
    {pol : HomPolicy} (hp : p.IsPos) (hpol : pol.IsPos)
    (hbdd : ∀ i : Direction, BddAbove (lam.fl i '' (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen))) :
    pol.toTransitPolicy.SatisfiesCapacity p lam ↔
      maxFluxHomEW p.sideLen lam / pol.qEW ≤ p.vehCapacity ∧
      maxFluxHomNS p.sideLen lam / pol.qNS ≤ p.vehCapacity := by
  have hqEW : 0 < pol.qEW := HomPolicy.qEW_pos hpol
  have hqNS : 0 < pol.qNS := HomPolicy.qNS_pos hpol
  have h0 : (0 : ℝ) ∈ Set.Icc 0 p.sideLen := Set.left_mem_Icc.mpr hp.sideLen_nonneg
  rw [TransitPolicy.satisfiesCapacity_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hEW, hNS⟩ i x y hx hy ↦ ?_⟩
  · rw [div_le_iff₀ hqEW, maxFluxHomEW_def, max_le_iff]
    refine ⟨csSup_le ⟨lam.fl .east (0, 0), ⟨(0, 0), ⟨h0, h0⟩, rfl⟩⟩ ?_,
        csSup_le ⟨lam.fl .west (0, 0), ⟨(0, 0), ⟨h0, h0⟩, rfl⟩⟩ ?_⟩
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hi := h .east x y hx hy
      simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_east, ↓reduceIte] at hi
      exact (div_le_iff₀ hqEW).mp hi
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hi := h .west x y hx hy
      simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_west, ↓reduceIte] at hi
      exact (div_le_iff₀ hqEW).mp hi
  · rw [div_le_iff₀ hqNS, maxFluxHomNS_def, max_le_iff]
    refine ⟨csSup_le ⟨lam.fl .north (0, 0), ⟨(0, 0), ⟨h0, h0⟩, rfl⟩⟩ ?_,
        csSup_le ⟨lam.fl .south (0, 0), ⟨(0, 0), ⟨h0, h0⟩, rfl⟩⟩ ?_⟩
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hi := h .north x y hx hy
      simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_north,
        Bool.false_eq_true, ↓reduceIte] at hi
      exact (div_le_iff₀ hqNS).mp hi
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hi := h .south x y hx hy
      simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_south,
        Bool.false_eq_true, ↓reduceIte] at hi
      exact (div_le_iff₀ hqNS).mp hi
  · cases i
    · simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_east, ↓reduceIte]
      exact (div_le_div_of_nonneg_right (flux_east_le_maxFluxHomEW (hbdd .east) hx hy)
        hqEW.le).trans hEW
    · simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_west, ↓reduceIte]
      exact (div_le_div_of_nonneg_right (flux_west_le_maxFluxHomEW (hbdd .west) hx hy)
        hqEW.le).trans hEW
    · simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_north,
        Bool.false_eq_true, ↓reduceIte]
      exact (div_le_div_of_nonneg_right (flux_north_le_maxFluxHomNS (hbdd .north) hx hy)
        hqNS.le).trans hNS
    · simp only [HomPolicy.toTransitPolicy_vehicleFlow, Direction.isEW_south,
        Bool.false_eq_true, ↓reduceIte]
      exact (div_le_div_of_nonneg_right (flux_south_le_maxFluxHomNS (hbdd .south) hx hy)
        hqNS.le).trans hNS

/-- Corollary of `homPolicy_satisfiesCapacity_iff` when all four flux densities are continuous on
`[0, |R|]^2`. -/
theorem homPolicy_satisfiesCapacity_iff_of_continuousOn {p : TransitParams} {lam : DemandField}
    {pol : HomPolicy} (hp : p.IsPos) (hpol : pol.IsPos)
    (hcont : ∀ i : Direction,
      ContinuousOn (lam.fl i) (Set.Icc 0 p.sideLen ×ˢ Set.Icc 0 p.sideLen)) :
    pol.toTransitPolicy.SatisfiesCapacity p lam ↔
      maxFluxHomEW p.sideLen lam / pol.qEW ≤ p.vehCapacity ∧
      maxFluxHomNS p.sideLen lam / pol.qNS ≤ p.vehCapacity :=
  homPolicy_satisfiesCapacity_iff hp hpol fun i ↦
    bddAbove_flux_image_of_continuousOn i (hcont i)

end HomCapacity

end TransitNetwork

end Papers.arxiv_2603_16710

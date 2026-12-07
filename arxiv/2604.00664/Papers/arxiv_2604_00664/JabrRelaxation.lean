module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Riccardi, Ambrogio Maria Bernardelli,
   Stefano Gualandi, "Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal
   Power Flow", arXiv:2604.00664 (v2), https://arxiv.org/abs/2604.00664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Section 2.1: Polar ACOPF Formulation and Jabr Equality Relaxation

Formalization of the network carrier, polar ACOPF formulation, and Jabr equality relaxation
(Section 2 and Section 2.1) of Gabor Riccardi, Ambrogio Maria Bernardelli, and Stefano Gualandi,
*Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal Power Flow*,
`arXiv:2604.00664v2`, proved under standard Lean axioms:

1. **Network carrier and admittance diagonals**: `nodalConductance`, `nodalSusceptance`,
   `ACOPFNetwork`, shunt-matrix constructor `ACOPFNetwork.ofShunt`, generator partition
   `ACOPFNetwork.gensAt`, and branch/generator flow aggregators `busBranchSum`, `busGenSum`.
2. **Polar ACOPF formulation**: `PolarState`, `polarObjective`, `IsPolarBaseFeasible`,
   `IsPolarACOPFFeasible` (using general asymmetric line phase-angle difference bounds
   `[thetaMin, thetaMax]`, Eq. `(1h)`), and `2π`-periodic `IsPolarACOPFFeasibleModTwoPi`.
3. **Jabr equality relaxation**: `JabrState` (with its real `Module` structure),
   `ACOPFNetwork.projectJabr`, `jabrObjective`, lifting map `PolarState.toJabrState`,
   `IsJabrBaseFeasible`, `IsJabrEqFeasible`, and the Jabr equality relaxation theorems
   `IsPolarACOPFFeasibleModTwoPi.isJabrEqFeasible` and `IsPolarACOPFFeasible.isJabrEqFeasible`
   (under tangent-wedge compatibility `0 ≤ η < π / 2` and `[-η, η] ⊇ [thetaMin, thetaMax]`).

## Source correspondence

- Section 2, `\label{eq:ACOPF-polar}` (`main.tex` lines 220–249, including `(1h)`):
  `nodalConductance`, `nodalSusceptance`, `ACOPFNetwork`, `ACOPFNetwork.ofShunt`,
  `ACOPFNetwork.gensAt`, `ACOPFNetwork.iUnion_gensAt`, `PolarState`, `polarObjective`,
  `IsPolarBaseFeasible`, `IsPolarACOPFFeasible`, `IsPolarACOPFFeasibleModTwoPi`.
- Section 2.1, `\label{eq:jabr-equality}` (`main.tex` lines 251–337): `JabrState`,
  `ACOPFNetwork.projectJabr`, `jabrObjective`, `PolarState.toJabrState`, `IsJabrBaseFeasible`,
  `IsJabrEqFeasible`, `IsPolarACOPFFeasibleModTwoPi.isJabrEqFeasible`,
  `IsPolarACOPFFeasible.isJabrEqFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00664

/-! ### Network Carrier and Polar ACOPF Formulation -/

/-- Diagonal nodal conductance `gShunt k - ∑ᶠ m : G.neighborSet k, gLine k m`. -/
noncomputable def nodalConductance {B : Type*} (G : SimpleGraph B) (gShunt : B → ℝ)
    (gLine : B → B → ℝ) (k : B) : ℝ :=
  gShunt k - ∑ᶠ m : G.neighborSet k, gLine k m

theorem nodalConductance_def {B : Type*} (G : SimpleGraph B) (gShunt : B → ℝ)
    (gLine : B → B → ℝ) :
    nodalConductance G gShunt gLine =
      fun k ↦ gShunt k - ∑ᶠ m : G.neighborSet k, gLine k m := by rfl

@[simp, grind =] theorem nodalConductance_apply {B : Type*} (G : SimpleGraph B) (gShunt : B → ℝ)
    (gLine : B → B → ℝ) (k : B) :
    nodalConductance G gShunt gLine k = gShunt k - ∑ᶠ m : G.neighborSet k, gLine k m := by rfl

/-- Diagonal nodal susceptance `bShunt k - ∑ᶠ m : G.neighborSet k, bLine k m`. -/
noncomputable def nodalSusceptance {B : Type*} (G : SimpleGraph B) (bShunt : B → ℝ)
    (bLine : B → B → ℝ) (k : B) : ℝ :=
  bShunt k - ∑ᶠ m : G.neighborSet k, bLine k m

theorem nodalSusceptance_def {B : Type*} (G : SimpleGraph B) (bShunt : B → ℝ)
    (bLine : B → B → ℝ) :
    nodalSusceptance G bShunt bLine =
      fun k ↦ bShunt k - ∑ᶠ m : G.neighborSet k, bLine k m := by rfl

@[simp, grind =] theorem nodalSusceptance_apply {B : Type*} (G : SimpleGraph B) (bShunt : B → ℝ)
    (bLine : B → B → ℝ) (k : B) :
    nodalSusceptance G bShunt bLine k = bShunt k - ∑ᶠ m : G.neighborSet k, bLine k m := by rfl

/-- Finite-sum form of `nodalConductance` over `G.neighborFinset k`. -/
theorem nodalConductance_eq_sum_neighborFinset {B : Type*} [Fintype B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (gShunt : B → ℝ) (gLine : B → B → ℝ) (k : B) :
    nodalConductance G gShunt gLine k = gShunt k - ∑ m ∈ G.neighborFinset k, gLine k m := by
  rw [nodalConductance_apply, finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort (G.neighborFinset k)]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun m ↦ (G.mem_neighborFinset k m).symm) _ _
    fun _ ↦ rfl

/-- Finite-sum form of `nodalSusceptance` over `G.neighborFinset k`. -/
theorem nodalSusceptance_eq_sum_neighborFinset {B : Type*} [Fintype B]
    (G : SimpleGraph B) [DecidableRel G.Adj] (bShunt : B → ℝ) (bLine : B → B → ℝ) (k : B) :
    nodalSusceptance G bShunt bLine k = bShunt k - ∑ m ∈ G.neighborFinset k, bLine k m := by
  rw [nodalSusceptance_apply, finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort (G.neighborFinset k)]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun m ↦ (G.mem_neighborFinset k m).symm) _ _
    fun _ ↦ rfl

/-- When off-line conductances vanish (`¬ G.Adj k m → gLine k m = 0`), `nodalConductance` coincides
with `gShunt k - ∑ m ∈ Finset.univ.erase k, gLine k m`. -/
theorem nodalConductance_eq_sum_univ_erase {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) (gShunt : B → ℝ) (gLine : B → B → ℝ)
    (hzero : ∀ k m : B, ¬ G.Adj k m → gLine k m = 0) (k : B) :
    nodalConductance G gShunt gLine k = gShunt k - ∑ m ∈ Finset.univ.erase k, gLine k m := by
  classical
  rw [nodalConductance_eq_sum_neighborFinset]
  congr 1
  refine Finset.sum_subset (fun m hm ↦ Finset.mem_erase.mpr ?_) fun m hm hnm ↦ ?_
  · exact ⟨((G.mem_neighborFinset k m).mp hm).ne.symm, Finset.mem_univ m⟩
  · exact hzero k m (fun hadj ↦ hnm ((G.mem_neighborFinset k m).mpr hadj))

/-- When off-line susceptances vanish (`¬ G.Adj k m → bLine k m = 0`), `nodalSusceptance` coincides
with `bShunt k - ∑ m ∈ Finset.univ.erase k, bLine k m`. -/
theorem nodalSusceptance_eq_sum_univ_erase {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph B) (bShunt : B → ℝ) (bLine : B → B → ℝ)
    (hzero : ∀ k m : B, ¬ G.Adj k m → bLine k m = 0) (k : B) :
    nodalSusceptance G bShunt bLine k = bShunt k - ∑ m ∈ Finset.univ.erase k, bLine k m := by
  classical
  rw [nodalSusceptance_eq_sum_neighborFinset]
  congr 1
  refine Finset.sum_subset (fun m hm ↦ Finset.mem_erase.mpr ?_) fun m hm hnm ↦ ?_
  · exact ⟨((G.mem_neighborFinset k m).mp hm).ne.symm, Finset.mem_univ m⟩
  · exact hzero k m (fun hadj ↦ hnm ((G.mem_neighborFinset k m).mpr hadj))

/-- Data of an alternating-current optimal power flow (ACOPF) network over bus type `B` and
generator type `G`. -/
@[ext]
structure ACOPFNetwork (B G : Type*) where
  /-- Symmetric irreflexive transmission graph whose directed arcs `graph.Adj k m` index lines. -/
  graph : SimpleGraph B
  /-- Host bus `genBus g` of each generator `g`. -/
  genBus : G → B
  /-- Diagonal nodal conductance `G_{kk}`. -/
  gBus : B → ℝ
  /-- Diagonal nodal susceptance `B_{kk}`. -/
  bBus : B → ℝ
  /-- Off-diagonal line conductance `G_{km}`. -/
  gLine : B → B → ℝ
  /-- Off-diagonal line susceptance `B_{km}`. -/
  bLine : B → B → ℝ
  /-- Active nodal load `P^L_k`. -/
  pLoad : B → ℝ
  /-- Reactive nodal load `Q^L_k`. -/
  qLoad : B → ℝ
  /-- Generator active power lower bound `P^{min}_g`. -/
  pMin : G → ℝ
  /-- Generator active power upper bound `P^{max}_g`. -/
  pMax : G → ℝ
  /-- Generator reactive power lower bound `Q^{min}_g`. -/
  qMin : G → ℝ
  /-- Generator reactive power upper bound `Q^{max}_g`. -/
  qMax : G → ℝ
  /-- Bus voltage magnitude lower bound `V^{min}_k`. -/
  vMin : B → ℝ
  /-- Bus voltage magnitude upper bound `V^{max}_k`. -/
  vMax : B → ℝ
  /-- Line phase-angle difference lower bound `θ^{min}_{km}`. -/
  thetaMin : B → B → ℝ
  /-- Line phase-angle difference upper bound `θ^{max}_{km}`. -/
  thetaMax : B → B → ℝ
  /-- Line tangent-wedge angle bound `η_{km}`. -/
  eta : B → B → ℝ
  /-- Line squared apparent-power thermal limit `U_{km}`. -/
  uMax : B → B → ℝ
  /-- Generation cost function `F_g(P^G_g)`. -/
  cost : G → ℝ → ℝ

/-- Construct an `ACOPFNetwork` from per-bus shunt conductance `gShunt` and susceptance `bShunt`,
computing diagonal admittance entries `gBus := nodalConductance graph gShunt gLine` and
`bBus := nodalSusceptance graph bShunt bLine`. -/
noncomputable def ACOPFNetwork.ofShunt {B G : Type*} (graph : SimpleGraph B) (genBus : G → B)
    (gShunt bShunt : B → ℝ) (gLine bLine : B → B → ℝ) (pLoad qLoad : B → ℝ)
    (pMin pMax qMin qMax : G → ℝ) (vMin vMax : B → ℝ) (thetaMin thetaMax eta uMax : B → B → ℝ)
    (cost : G → ℝ → ℝ) : ACOPFNetwork B G where
  graph := graph
  genBus := genBus
  gBus := nodalConductance graph gShunt gLine
  bBus := nodalSusceptance graph bShunt bLine
  gLine := gLine
  bLine := bLine
  pLoad := pLoad
  qLoad := qLoad
  pMin := pMin
  pMax := pMax
  qMin := qMin
  qMax := qMax
  vMin := vMin
  vMax := vMax
  thetaMin := thetaMin
  thetaMax := thetaMax
  eta := eta
  uMax := uMax
  cost := cost

/-- Generators attached to bus `k`. -/
def ACOPFNetwork.gensAt {B G : Type*} (net : ACOPFNetwork B G) (k : B) : Set G :=
  {g : G | net.genBus g = k}

theorem ACOPFNetwork.gensAt_def {B G : Type*} (net : ACOPFNetwork B G) :
    net.gensAt = fun k ↦ {g : G | net.genBus g = k} := by rfl

@[simp, grind =] theorem ACOPFNetwork.mem_gensAt_iff {B G : Type*} (net : ACOPFNetwork B G)
    {k : B} {g : G} : g ∈ net.gensAt k ↔ net.genBus g = k := by rfl

@[simp] theorem ACOPFNetwork.iUnion_gensAt {B G : Type*} (net : ACOPFNetwork B G) :
    (⋃ k : B, net.gensAt k) = Set.univ := by ext g; simp

/-- Sum of directed branch flows `flow k m` leaving bus `k`. -/
noncomputable def busBranchSum {B G : Type*} (net : ACOPFNetwork B G) (flow : B → B → ℝ)
    (k : B) : ℝ :=
  ∑ᶠ m : net.graph.neighborSet k, flow k m

theorem busBranchSum_def {B G : Type*} (net : ACOPFNetwork B G) (flow : B → B → ℝ) :
    busBranchSum net flow = fun k ↦ ∑ᶠ m : net.graph.neighborSet k, flow k m := by rfl

@[simp, grind =] theorem busBranchSum_apply {B G : Type*} (net : ACOPFNetwork B G)
    (flow : B → B → ℝ) (k : B) :
    busBranchSum net flow k = ∑ᶠ m : net.graph.neighborSet k, flow k m := by rfl

/-- Finite-sum form of `busBranchSum` over `net.graph.neighborFinset k`. -/
theorem busBranchSum_eq_sum_neighborFinset {B G : Type*} [Fintype B]
    (net : ACOPFNetwork B G) [DecidableRel net.graph.Adj] (flow : B → B → ℝ) (k : B) :
    busBranchSum net flow k = ∑ m ∈ net.graph.neighborFinset k, flow k m := by
  rw [busBranchSum_apply, finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort (net.graph.neighborFinset k)]
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun m ↦ (net.graph.mem_neighborFinset k m).symm) _ _ fun _ ↦ rfl

/-- Sum of generator outputs `genOut g` over generators attached to bus `k`. -/
noncomputable def busGenSum {B G : Type*} (net : ACOPFNetwork B G) (genOut : G → ℝ) (k : B) : ℝ :=
  ∑ᶠ g : net.gensAt k, genOut g

theorem busGenSum_def {B G : Type*} (net : ACOPFNetwork B G) (genOut : G → ℝ) :
    busGenSum net genOut = fun k ↦ ∑ᶠ g : net.gensAt k, genOut g := by rfl

@[simp, grind =] theorem busGenSum_apply {B G : Type*} (net : ACOPFNetwork B G) (genOut : G → ℝ)
    (k : B) : busGenSum net genOut k = ∑ᶠ g : net.gensAt k, genOut g := by rfl

/-- Finite-sum form of `busGenSum` filtered by `net.genBus g = k`. -/
theorem busGenSum_eq_sum_filter {B G : Type*} [Fintype G] [DecidableEq B]
    (net : ACOPFNetwork B G) (genOut : G → ℝ) (k : B) :
    busGenSum net genOut k = ∑ g : G with net.genBus g = k, genOut g := by
  classical
  rw [busGenSum_apply, finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort (Finset.univ.filter fun g : G ↦ net.genBus g = k)]
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun g ↦ by simp [net.mem_gensAt_iff]) _ _ fun _ ↦ rfl

/-- Decision variables of the polar ACOPF formulation. -/
@[ext]
structure PolarState (B G : Type*) where
  /-- Bus voltage magnitude `|V_k|`. -/
  vMag : B → ℝ
  /-- Bus voltage phase angle `δ_k`. -/
  delta : B → ℝ
  /-- Generator active power output `P^G_g`. -/
  pGen : G → ℝ
  /-- Generator reactive power output `Q^G_g`. -/
  qGen : G → ℝ
  /-- Directed branch active power injection `P_{km}`. -/
  pFlow : B → B → ℝ
  /-- Directed branch reactive power injection `Q_{km}`. -/
  qFlow : B → B → ℝ

/-- Total generation cost objective of the polar ACOPF problem. -/
noncomputable def polarObjective {B G : Type*} (net : ACOPFNetwork B G) (s : PolarState B G) : ℝ :=
  ∑ᶠ g : G, net.cost g (s.pGen g)

theorem polarObjective_def {B G : Type*} (net : ACOPFNetwork B G) :
    polarObjective net = fun s ↦ ∑ᶠ g : G, net.cost g (s.pGen g) := by rfl

@[simp, grind =] theorem polarObjective_apply {B G : Type*} (net : ACOPFNetwork B G)
    (s : PolarState B G) : polarObjective net s = ∑ᶠ g : G, net.cost g (s.pGen g) := by rfl

/-- Finite-sum form of `polarObjective` when `[Fintype G]`. -/
theorem polarObjective_eq_sum {B G : Type*} [Fintype G] (net : ACOPFNetwork B G)
    (s : PolarState B G) : polarObjective net s = ∑ g : G, net.cost g (s.pGen g) := by
  rw [polarObjective_apply, finsum_eq_sum_of_fintype]

/-- Core physical and operational constraints of polar ACOPF (power balances, AC Ohm–Kirchhoff
branch equations, generator/voltage bounds, and line thermal limits), shared by strict and
`2π`-periodic angle formulations. -/
@[mk_iff]
structure IsPolarBaseFeasible {B G : Type*} (net : ACOPFNetwork B G) (s : PolarState B G) :
    Prop where
  vMag_nonneg : ∀ k : B, 0 ≤ s.vMag k
  active_balance : ∀ k : B, busBranchSum net s.pFlow k + net.pLoad k - busGenSum net s.pGen k = 0
  reactive_balance : ∀ k : B, busBranchSum net s.qFlow k + net.qLoad k - busGenSum net s.qGen k = 0
  active_flow : ∀ k m : B, net.graph.Adj k m →
    s.pFlow k m = net.gBus k * (s.vMag k) ^ 2 + s.vMag k * s.vMag m *
      (net.gLine k m * Real.cos (s.delta k - s.delta m) -
        net.bLine k m * Real.sin (s.delta k - s.delta m))
  reactive_flow : ∀ k m : B, net.graph.Adj k m →
    s.qFlow k m = -net.bBus k * (s.vMag k) ^ 2 + s.vMag k * s.vMag m *
      (-net.bLine k m * Real.cos (s.delta k - s.delta m) +
        net.gLine k m * Real.sin (s.delta k - s.delta m))
  pGen_bounds : ∀ g : G, net.pMin g ≤ s.pGen g ∧ s.pGen g ≤ net.pMax g
  qGen_bounds : ∀ g : G, net.qMin g ≤ s.qGen g ∧ s.qGen g ≤ net.qMax g
  vMag_bounds : ∀ k : B, (net.vMin k) ^ 2 ≤ (s.vMag k) ^ 2 ∧ (s.vMag k) ^ 2 ≤ (net.vMax k) ^ 2
  thermal_limit : ∀ k m : B, net.graph.Adj k m →
    (s.pFlow k m) ^ 2 + (s.qFlow k m) ^ 2 ≤ net.uMax k m

/-- Feasibility predicate for the polar ACOPF formulation with real angle-difference bounds
`(1h)` (`thetaMin k m ≤ δ_k - δ_m ≤ thetaMax k m`). -/
def IsPolarACOPFFeasible {B G : Type*} (net : ACOPFNetwork B G) (s : PolarState B G) : Prop :=
  IsPolarBaseFeasible net s ∧
    ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ s.delta k - s.delta m ∧ s.delta k - s.delta m ≤ net.thetaMax k m

theorem isPolarACOPFFeasible_def {B G : Type*} (net : ACOPFNetwork B G) (s : PolarState B G) :
    IsPolarACOPFFeasible net s = (IsPolarBaseFeasible net s ∧
      ∀ k m : B, net.graph.Adj k m →
        net.thetaMin k m ≤ s.delta k - s.delta m ∧ s.delta k - s.delta m ≤ net.thetaMax k m) := by
  rfl

@[simp, grind =] theorem isPolarACOPFFeasible_iff {B G : Type*} (net : ACOPFNetwork B G)
    (s : PolarState B G) :
    IsPolarACOPFFeasible net s ↔ IsPolarBaseFeasible net s ∧
      ∀ k m : B, net.graph.Adj k m →
        net.thetaMin k m ≤ s.delta k - s.delta m ∧ s.delta k - s.delta m ≤ net.thetaMax k m := by
  rfl

/-- Polar ACOPF feasibility with phase-angle differences bounded in `[thetaMin, thetaMax]` modulo
`2π`. -/
def IsPolarACOPFFeasibleModTwoPi {B G : Type*} (net : ACOPFNetwork B G)
    (s : PolarState B G) : Prop :=
  IsPolarBaseFeasible net s ∧
    ∀ k m : B, net.graph.Adj k m →
      ∃ θ : ℝ, (net.thetaMin k m ≤ θ ∧ θ ≤ net.thetaMax k m) ∧
        ((s.delta k - s.delta m : ℝ) : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi))

@[simp, grind =] theorem isPolarACOPFFeasibleModTwoPi_iff {B G : Type*} (net : ACOPFNetwork B G)
    (s : PolarState B G) :
    IsPolarACOPFFeasibleModTwoPi net s ↔ IsPolarBaseFeasible net s ∧
      ∀ k m : B, net.graph.Adj k m →
        ∃ θ : ℝ, (net.thetaMin k m ≤ θ ∧ θ ≤ net.thetaMax k m) ∧
          ((s.delta k - s.delta m : ℝ) : AddCircle (2 * Real.pi)) =
            (θ : AddCircle (2 * Real.pi)) := by rfl

/-- Every strict polar-feasible state is also polar-feasible modulo `2π`. -/
theorem IsPolarACOPFFeasible.isPolarACOPFFeasibleModTwoPi {B G : Type*} {net : ACOPFNetwork B G}
    {s : PolarState B G} (hs : IsPolarACOPFFeasible net s) :
    IsPolarACOPFFeasibleModTwoPi net s :=
  ⟨hs.1, fun k m hadj ↦ ⟨s.delta k - s.delta m, hs.2 k m hadj, rfl⟩⟩

/-! ### Jabr Lifted Carrier and Jabr Equality Relaxation -/

/-- Lifted decision variables of Jabr-type ACOPF relaxations. -/
@[ext]
structure JabrState (B G : Type*) where
  /-- Squared bus voltage magnitude `c_{kk} = |V_k|^2`. -/
  cDiag : B → ℝ
  /-- Cosine-like line variable `c_{km}`. -/
  cLine : B → B → ℝ
  /-- Sine-like line variable `s_{km}`. -/
  sLine : B → B → ℝ
  /-- Generator active power output `P^G_g`. -/
  pGen : G → ℝ
  /-- Generator reactive power output `Q^G_g`. -/
  qGen : G → ℝ
  /-- Directed branch active power injection `P_{km}`. -/
  pFlow : B → B → ℝ
  /-- Directed branch reactive power injection `Q_{km}`. -/
  qFlow : B → B → ℝ

instance instZeroJabrState (B G : Type*) : Zero (JabrState B G) where
  zero := ⟨0, 0, 0, 0, 0, 0, 0⟩

instance instAddJabrState (B G : Type*) : Add (JabrState B G) where
  add x y := ⟨x.cDiag + y.cDiag, x.cLine + y.cLine, x.sLine + y.sLine,
    x.pGen + y.pGen, x.qGen + y.qGen, x.pFlow + y.pFlow, x.qFlow + y.qFlow⟩

instance instNegJabrState (B G : Type*) : Neg (JabrState B G) where
  neg x := ⟨-x.cDiag, -x.cLine, -x.sLine, -x.pGen, -x.qGen, -x.pFlow, -x.qFlow⟩

instance instSubJabrState (B G : Type*) : Sub (JabrState B G) where
  sub x y := ⟨x.cDiag - y.cDiag, x.cLine - y.cLine, x.sLine - y.sLine,
    x.pGen - y.pGen, x.qGen - y.qGen, x.pFlow - y.pFlow, x.qFlow - y.qFlow⟩

instance instSMulRealJabrState (B G : Type*) : SMul ℝ (JabrState B G) where
  smul c x := ⟨c • x.cDiag, c • x.cLine, c • x.sLine,
    c • x.pGen, c • x.qGen, c • x.pFlow, c • x.qFlow⟩

instance instAddCommGroupJabrState (B G : Type*) : AddCommGroup (JabrState B G) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

instance instModuleRealJabrState (B G : Type*) : Module ℝ (JabrState B G) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul a b _ := by ext <;> exact mul_assoc a b _
  smul_zero a := by ext <;> exact mul_zero a
  smul_add a _ _ := by ext <;> exact mul_add a _ _
  add_smul a b _ := by ext <;> exact add_mul a b _
  zero_smul _ := by ext <;> exact zero_mul _

section JabrStateProjections
variable {B G : Type*} (c : ℝ) (x y : JabrState B G) (k m : B) (g : G)
@[simp, grind =] theorem JabrState.add_cDiag : (x + y).cDiag k = x.cDiag k + y.cDiag k := by rfl
@[simp, grind =] theorem JabrState.add_cLine : (x + y).cLine k m = x.cLine k m + y.cLine k m := by
  rfl
@[simp, grind =] theorem JabrState.add_sLine : (x + y).sLine k m = x.sLine k m + y.sLine k m := by
  rfl
@[simp, grind =] theorem JabrState.add_pGen : (x + y).pGen g = x.pGen g + y.pGen g := by rfl
@[simp, grind =] theorem JabrState.add_qGen : (x + y).qGen g = x.qGen g + y.qGen g := by rfl
@[simp, grind =] theorem JabrState.add_pFlow : (x + y).pFlow k m = x.pFlow k m + y.pFlow k m := by
  rfl
@[simp, grind =] theorem JabrState.add_qFlow : (x + y).qFlow k m = x.qFlow k m + y.qFlow k m := by
  rfl
@[simp, grind =] theorem JabrState.smul_cDiag : (c • x).cDiag k = c * x.cDiag k := by rfl
@[simp, grind =] theorem JabrState.smul_cLine : (c • x).cLine k m = c * x.cLine k m := by rfl
@[simp, grind =] theorem JabrState.smul_sLine : (c • x).sLine k m = c * x.sLine k m := by rfl
@[simp, grind =] theorem JabrState.smul_pGen : (c • x).pGen g = c * x.pGen g := by rfl
@[simp, grind =] theorem JabrState.smul_qGen : (c • x).qGen g = c * x.qGen g := by rfl
@[simp, grind =] theorem JabrState.smul_pFlow : (c • x).pFlow k m = c * x.pFlow k m := by rfl
@[simp, grind =] theorem JabrState.smul_qFlow : (c • x).qFlow k m = c * x.qFlow k m := by rfl
end JabrStateProjections

/-- Restriction of a `JabrState` to the physical decision variables indexed by buses, directed
transmission arcs (`net.graph.Dart`), and generators of `net`. -/
def ACOPFNetwork.projectJabr {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    (B → ℝ) × (net.graph.Dart → ℝ × ℝ × ℝ × ℝ) × (G → ℝ × ℝ) :=
  (j.cDiag, fun d ↦ (j.cLine d.fst d.snd, j.sLine d.fst d.snd,
    j.pFlow d.fst d.snd, j.qFlow d.fst d.snd), fun g ↦ (j.pGen g, j.qGen g))

@[simp, grind =] theorem ACOPFNetwork.projectJabr_eq_iff {B G : Type*} (net : ACOPFNetwork B G)
    (j₁ j₂ : JabrState B G) :
    net.projectJabr j₁ = net.projectJabr j₂ ↔
      (∀ k : B, j₁.cDiag k = j₂.cDiag k) ∧ (∀ g : G, j₁.pGen g = j₂.pGen g) ∧
      (∀ g : G, j₁.qGen g = j₂.qGen g) ∧
      (∀ k m : B, net.graph.Adj k m →
        j₁.cLine k m = j₂.cLine k m ∧ j₁.sLine k m = j₂.sLine k m ∧
        j₁.pFlow k m = j₂.pFlow k m ∧ j₁.qFlow k m = j₂.qFlow k m) := by
  simp only [ACOPFNetwork.projectJabr, Prod.mk.injEq, funext_iff]
  refine ⟨fun ⟨hd, hl, hg⟩ ↦ ⟨hd, fun g ↦ (hg g).1, fun g ↦ (hg g).2, fun k m hadj ↦ ?_⟩,
    fun ⟨hd, hp, hq, hl⟩ ↦ ⟨hd, fun d ↦ ?_, fun g ↦ ⟨hp g, hq g⟩⟩⟩
  · have h := hl ⟨(k, m), hadj⟩; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · obtain ⟨hc, hs, hpf, hqf⟩ := hl d.fst d.snd d.adj; exact ⟨hc, hs, hpf, hqf⟩

/-- Total generation cost objective of Jabr-type relaxations. -/
noncomputable def jabrObjective {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) : ℝ :=
  ∑ᶠ g : G, net.cost g (j.pGen g)

theorem jabrObjective_def {B G : Type*} (net : ACOPFNetwork B G) :
    jabrObjective net = fun j ↦ ∑ᶠ g : G, net.cost g (j.pGen g) := by rfl

@[simp, grind =] theorem jabrObjective_apply {B G : Type*} (net : ACOPFNetwork B G)
    (j : JabrState B G) : jabrObjective net j = ∑ᶠ g : G, net.cost g (j.pGen g) := by rfl

/-- Finite-sum form of `jabrObjective` when `[Fintype G]`. -/
theorem jabrObjective_eq_sum {B G : Type*} [Fintype G] (net : ACOPFNetwork B G)
    (j : JabrState B G) : jabrObjective net j = ∑ g : G, net.cost g (j.pGen g) := by
  rw [jabrObjective_apply, finsum_eq_sum_of_fintype]

/-- Bilinear lifting map from polar ACOPF states to Jabr states. -/
noncomputable def PolarState.toJabrState {B G : Type*} (s : PolarState B G) : JabrState B G :=
  ⟨fun k ↦ (s.vMag k) ^ 2, fun k m ↦ s.vMag k * s.vMag m * Real.cos (s.delta k - s.delta m),
    fun k m ↦ s.vMag k * s.vMag m * Real.sin (s.delta k - s.delta m),
    s.pGen, s.qGen, s.pFlow, s.qFlow⟩

@[simp, grind =] theorem PolarState.toJabrState_cDiag {B G : Type*} (s : PolarState B G) (k : B) :
    s.toJabrState.cDiag k = (s.vMag k) ^ 2 := by rfl
@[simp, grind =] theorem PolarState.toJabrState_cLine {B G : Type*} (s : PolarState B G) (k m : B) :
    s.toJabrState.cLine k m = s.vMag k * s.vMag m * Real.cos (s.delta k - s.delta m) := by rfl
@[simp, grind =] theorem PolarState.toJabrState_sLine {B G : Type*} (s : PolarState B G) (k m : B) :
    s.toJabrState.sLine k m = s.vMag k * s.vMag m * Real.sin (s.delta k - s.delta m) := by rfl
@[simp, grind =] theorem PolarState.toJabrState_pGen {B G : Type*} (s : PolarState B G) :
    s.toJabrState.pGen = s.pGen := by rfl
@[simp, grind =] theorem PolarState.toJabrState_qGen {B G : Type*} (s : PolarState B G) :
    s.toJabrState.qGen = s.qGen := by rfl
@[simp, grind =] theorem PolarState.toJabrState_pFlow {B G : Type*} (s : PolarState B G) :
    s.toJabrState.pFlow = s.pFlow := by rfl
@[simp, grind =] theorem PolarState.toJabrState_qFlow {B G : Type*} (s : PolarState B G) :
    s.toJabrState.qFlow = s.qFlow := by rfl

/-- Lifting `s : PolarState B G` to `s.toJabrState` preserves the generation cost objective. -/
theorem jabrObjective_toJabrState {B G : Type*} (net : ACOPFNetwork B G)
    (s : PolarState B G) : jabrObjective net s.toJabrState = polarObjective net s := by
  rw [jabrObjective_apply, polarObjective_apply, PolarState.toJabrState_pGen]

/-- Linear, box, thermal, tangent-wedge, nonnegativity, and symmetry constraints common to the Jabr
equality and Jabr–SOCP relaxations. -/
@[mk_iff]
structure IsJabrBaseFeasible {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    Prop where
  active_balance : ∀ k : B, busBranchSum net j.pFlow k + net.pLoad k - busGenSum net j.pGen k = 0
  reactive_balance : ∀ k : B, busBranchSum net j.qFlow k + net.qLoad k - busGenSum net j.qGen k = 0
  active_flow : ∀ k m : B, net.graph.Adj k m →
    j.pFlow k m = net.gBus k * j.cDiag k + net.gLine k m * j.cLine k m -
      net.bLine k m * j.sLine k m
  reactive_flow : ∀ k m : B, net.graph.Adj k m →
    j.qFlow k m = -net.bBus k * j.cDiag k - net.bLine k m * j.cLine k m +
      net.gLine k m * j.sLine k m
  pGen_bounds : ∀ g : G, net.pMin g ≤ j.pGen g ∧ j.pGen g ≤ net.pMax g
  qGen_bounds : ∀ g : G, net.qMin g ≤ j.qGen g ∧ j.qGen g ≤ net.qMax g
  cDiag_bounds : ∀ k : B, (net.vMin k) ^ 2 ≤ j.cDiag k ∧ j.cDiag k ≤ (net.vMax k) ^ 2
  thermal_limit : ∀ k m : B, net.graph.Adj k m →
    (j.pFlow k m) ^ 2 + (j.qFlow k m) ^ 2 ≤ net.uMax k m
  tan_wedge : ∀ k m : B, net.graph.Adj k m →
    -Real.tan (net.eta k m) * j.cLine k m ≤ j.sLine k m ∧
      j.sLine k m ≤ Real.tan (net.eta k m) * j.cLine k m
  cLine_nonneg : ∀ k m : B, net.graph.Adj k m → 0 ≤ j.cLine k m
  cDiag_nonneg : ∀ k : B, 0 ≤ j.cDiag k
  line_symm : ∀ k m : B, net.graph.Adj k m → j.cLine k m = j.cLine m k ∧ j.sLine k m = -j.sLine m k

/-- Feasibility predicate for the Jabr equality ACOPF relaxation (`c_{km}^2 + s_{km}^2 = c_k c_m`).
-/
def IsJabrEqFeasible {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) : Prop :=
  IsJabrBaseFeasible net j ∧
    ∀ k m : B, net.graph.Adj k m → (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 = j.cDiag k * j.cDiag m

theorem isJabrEqFeasible_def {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    IsJabrEqFeasible net j = (IsJabrBaseFeasible net j ∧ ∀ k m : B, net.graph.Adj k m →
      (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 = j.cDiag k * j.cDiag m) := by rfl

@[simp, grind =] theorem isJabrEqFeasible_iff {B G : Type*} (net : ACOPFNetwork B G)
    (j : JabrState B G) :
    IsJabrEqFeasible net j ↔ IsJabrBaseFeasible net j ∧ ∀ k m : B, net.graph.Adj k m →
      (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 = j.cDiag k * j.cDiag m := by rfl

private lemma cos_eq_of_coe_addCircle_eq {x y : ℝ}
    (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) :
    Real.cos x = Real.cos y := by
  simpa only [Real.cos_periodic.lift_coe] using congrArg Real.cos_periodic.lift h

private lemma sin_eq_of_coe_addCircle_eq {x y : ℝ}
    (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) :
    Real.sin x = Real.sin y := by
  simpa only [Real.sin_periodic.lift_coe] using congrArg Real.sin_periodic.lift h

/-- **Jabr equality relaxation theorem (modulo `2π`)**: when `0 ≤ η < π / 2` and the symmetric
tangent-wedge interval `[-η, η]` contains `[thetaMin, thetaMax]`, every `2π`-periodic
polar-feasible state maps via `PolarState.toJabrState` into the Jabr equality feasible set. -/
theorem IsPolarACOPFFeasibleModTwoPi.isJabrEqFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {s : PolarState B G} (hs : IsPolarACOPFFeasibleModTwoPi net s)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hrelax : ∀ k m : B, net.graph.Adj k m →
      -net.eta k m ≤ net.thetaMin k m ∧ net.thetaMax k m ≤ net.eta k m) :
    IsJabrEqFeasible net s.toJabrState := by
  rcases hs with ⟨⟨hv, hpB, hqB, hpF, hqF, hpG, hqG, hvLim, hTherm⟩, hAng⟩
  refine ⟨⟨?_, ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, ?_, ?_, ?_, ?_,
    fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun k ↦ ?_, fun k m _ ↦ ?_⟩,
    fun k m _ ↦ ?_⟩
  · simpa only [PolarState.toJabrState_pFlow, PolarState.toJabrState_pGen] using hpB
  · simpa only [PolarState.toJabrState_qFlow, PolarState.toJabrState_qGen] using hqB
  · simp only [PolarState.toJabrState_pFlow, PolarState.toJabrState_cDiag,
      PolarState.toJabrState_cLine, PolarState.toJabrState_sLine, hpF k m hadj]; ring
  · simp only [PolarState.toJabrState_qFlow, PolarState.toJabrState_cDiag,
      PolarState.toJabrState_cLine, PolarState.toJabrState_sLine, hqF k m hadj]; ring
  · simpa only [PolarState.toJabrState_pGen] using hpG
  · simpa only [PolarState.toJabrState_qGen] using hqG
  · simpa only [PolarState.toJabrState_cDiag] using hvLim
  · simpa only [PolarState.toJabrState_pFlow, PolarState.toJabrState_qFlow] using hTherm
  · obtain ⟨θ, ⟨hθ1_min, hθ2_max⟩, hmod⟩ := hAng k m hadj
    obtain ⟨hrel1, hrel2⟩ := hrelax k m hadj
    have hθ1 : -net.eta k m ≤ θ := hrel1.trans hθ1_min
    have hθ2 : θ ≤ net.eta k m := hθ2_max.trans hrel2
    obtain ⟨hη0, hηpi⟩ := heta k m hadj
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have htan_mono := Real.strictMonoOn_tan.monotoneOn
    have hIoo_θ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have htan1 : -Real.tan (net.eta k m) ≤ Real.tan θ := by
      rw [← Real.tan_neg]; exact htan_mono ⟨by linarith, by linarith⟩ hIoo_θ hθ1
    have htan2 : Real.tan θ ≤ Real.tan (net.eta k m) :=
      htan_mono hIoo_θ ⟨by linarith, by linarith⟩ hθ2
    have hprod : 0 ≤ s.vMag k * s.vMag m * Real.cos θ :=
      mul_nonneg (mul_nonneg (hv k) (hv m)) hcos_pos.le
    simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine,
      cos_eq_of_coe_addCircle_eq hmod, sin_eq_of_coe_addCircle_eq hmod]
    have hsin_tan : s.vMag k * s.vMag m * Real.sin θ =
        Real.tan θ * (s.vMag k * s.vMag m * Real.cos θ) := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
    rw [hsin_tan]
    exact ⟨mul_le_mul_of_nonneg_right htan1 hprod, mul_le_mul_of_nonneg_right htan2 hprod⟩
  · obtain ⟨θ, ⟨hθ1_min, hθ2_max⟩, hmod⟩ := hAng k m hadj
    obtain ⟨hrel1, hrel2⟩ := hrelax k m hadj
    have hθ1 : -net.eta k m ≤ θ := hrel1.trans hθ1_min
    have hθ2 : θ ≤ net.eta k m := hθ2_max.trans hrel2
    obtain ⟨_, hηpi⟩ := heta k m hadj
    simp only [PolarState.toJabrState_cLine, cos_eq_of_coe_addCircle_eq hmod]
    exact mul_nonneg (mul_nonneg (hv k) (hv m))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  · simp only [PolarState.toJabrState_cDiag]; exact sq_nonneg (s.vMag k)
  · simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine]
    rw [show s.delta m - s.delta k = -(s.delta k - s.delta m) by ring, Real.cos_neg, Real.sin_neg]
    exact ⟨by ring, by ring⟩
  · simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine,
      PolarState.toJabrState_cDiag]
    calc (s.vMag k * s.vMag m * Real.cos (s.delta k - s.delta m)) ^ 2 +
          (s.vMag k * s.vMag m * Real.sin (s.delta k - s.delta m)) ^ 2
        = (s.vMag k) ^ 2 * (s.vMag m) ^ 2 *
            (Real.cos (s.delta k - s.delta m) ^ 2 + Real.sin (s.delta k - s.delta m) ^ 2) := by ring
      _ = (s.vMag k) ^ 2 * (s.vMag m) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- **Jabr equality relaxation theorem**: every polar ACOPF feasible state maps into the Jabr
equality feasible set when `0 ≤ η < π / 2` and `[-η, η]` contains `[thetaMin, thetaMax]`. -/
theorem IsPolarACOPFFeasible.isJabrEqFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {s : PolarState B G} (hs : IsPolarACOPFFeasible net s)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hrelax : ∀ k m : B, net.graph.Adj k m →
      -net.eta k m ≤ net.thetaMin k m ∧ net.thetaMax k m ≤ net.eta k m) :
    IsJabrEqFeasible net s.toJabrState :=
  hs.isPolarACOPFFeasibleModTwoPi.isJabrEqFeasible heta hrelax

end Papers.arxiv_2604_00664

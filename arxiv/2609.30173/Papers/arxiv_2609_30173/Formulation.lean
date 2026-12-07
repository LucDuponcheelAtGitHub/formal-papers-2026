module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_30173.Defs

/-!
# Unlifted AC-OPF, Lifted AC-OPF, Elastic Relaxation, Projection, and Assumption 1

Optimization programs and LICQ setup for `arXiv:2609.30173v2`:

1. **Unlifted and lifted AC-OPF**: `unliftedProgram`, `tildeG`, `tildeH`, `liftedProgram`,
   `feasibleSet`, and exact feasibility/cost equivalence via `liftState` and `dropFlows`.
2. **Elastic relaxation**: lifted feasible set `Ω` (`elasticFeasibleSet`), equivalence between
   compact modulus/positive-part inequalities and two-sided slack constraints, zero-slack recovery,
   `elasticObjective`, `reducedElasticObjective`, and `totalViolation`.
3. **Feasibility projection and LICQ setup**: `projectionProgram`, `IsProjStationaryPoint`,
   `activeJacobian`, `minSingularValue`, `curvatureBound`, `reachScale`, and `MainAssumption`.

## Main declarations

- `Papers.arxiv_2609_30173.ACOPFGrid.unliftedProgram`, `tildeG`, `tildeH`, `liftedProgram`,
  `feasibleSet`, `liftState`, `dropFlows`, `liftState_mem_feasibleSet_iff`
- `Papers.arxiv_2609_30173.ACOPFGrid.elasticFeasibleSet`, `mem_elasticFeasibleSet_iff_twoSided`,
  `zero_slack_mem_elasticFeasibleSet_iff`, `elasticObjective`, `reducedElasticObjective`,
  `totalViolation`
- `Papers.arxiv_2609_30173.ACOPFGrid.projectionProgram`, `IsProjStationaryPoint`
- `Papers.arxiv_2609_30173.minSingularValue`, `ACOPFGrid.activeJacobian`, `curvatureBound`,
  `sharpCurvatureBound`, `reachScale`, `sharpReachScale`, `MainAssumption`,
  `GeneralLICQAssumption`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- `\label{eq:AC-OPF}`, `\label{eq:AC-OPF-lifted}`:
  `unliftedProgram`, `tildeG`, `tildeH`, `liftedProgram`, `feasibleSet`,
  `liftState_mem_feasibleSet_iff`.
- `\label{eq:AC-OPF-elastic}`, `\label{eq:Omega}`:
  `unliftedElasticFeasibleSet`, `unliftedElasticObjective`, `elasticFeasibleSet`,
  `mem_elasticFeasibleSet_iff_twoSided`, `zero_slack_mem_elasticFeasibleSet_iff`,
  `elasticObjective`, `reducedElasticObjective`.
- `\label{eq:AC-OPF-projection}`, `\label{eq:Mdelta}`: `projectionProgram`, `IsProjStationaryPoint`,
  `activeJacobian`, `minSingularValue`, `curvatureBound`, `reachScale`, `MainAssumption`.

## Formalization Notes

See `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`) regarding the per-unit
voltage bound `vUpperMax ≤ 2` and diagonal self-admittance terms in the curvature constant `M`.
-/

public section

namespace Papers.arxiv_2609_30173

open Optimization
open scoped BigOperators Gradient InnerProductSpace

namespace ACOPFGrid

section Programs
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-! ### 1. Unlifted AC-OPF, Lifted AC-OPF, and Equivalence -/

/-- Unlifted equality constraints `g(v, θ, p^g, q^g) = 0`. -/
noncomputable def unliftedG (j : UnliftedEqIdx n_b) (u : UnliftedState n_b n_g) : ℝ :=
  match j with
  | .pBalance i =>
      grid.busGenSum (fun g ↦ u (.pGen g)) i - grid.pDemand i -
        grid.nodalActiveInjection (fun m ↦ u (.v m)) (unliftedBusAngle u) i
  | .qBalance i =>
      grid.busGenSum (fun g ↦ u (.qGen g)) i - grid.qDemand i -
        grid.nodalReactiveInjection (fun m ↦ u (.v m)) (unliftedBusAngle u) i

@[simp]
theorem unliftedG_pBalance (i : Fin (n_b + 1)) (u : UnliftedState n_b n_g) :
    grid.unliftedG (.pBalance i) u =
      grid.busGenSum (fun g ↦ u (.pGen g)) i - grid.pDemand i -
        grid.nodalActiveInjection (fun m ↦ u (.v m)) (unliftedBusAngle u) i := by rfl

@[simp]
theorem unliftedG_qBalance (i : Fin (n_b + 1)) (u : UnliftedState n_b n_g) :
    grid.unliftedG (.qBalance i) u =
      grid.busGenSum (fun g ↦ u (.qGen g)) i - grid.qDemand i -
        grid.nodalReactiveInjection (fun m ↦ u (.v m)) (unliftedBusAngle u) i := by rfl

/-- Unlifted inequality constraints `h(v, θ, p^g, q^g) ≤ 0`. -/
noncomputable def unliftedH (k : IneqConIdx n_b n_g n_ℓ) (u : UnliftedState n_b n_g) : ℝ :=
  match k with
  | .pGenLower g => grid.pGenMin g - u (.pGen g)
  | .pGenUpper g => u (.pGen g) - grid.pGenMax g
  | .qGenLower g => grid.qGenMin g - u (.qGen g)
  | .qGenUpper g => u (.qGen g) - grid.qGenMax g
  | .vLower i => grid.vMin i - u (.v i)
  | .vUpper i => u (.v i) - grid.vMax i
  | .branchApparent ℓ =>
      grid.branchActiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ ^ 2 +
        grid.branchReactiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ ^ 2 -
        grid.sMax ℓ ^ 2

@[simp]
theorem unliftedH_pGenLower (g : Fin n_g) (u : UnliftedState n_b n_g) :
    grid.unliftedH (.pGenLower g) u = grid.pGenMin g - u (.pGen g) := by rfl

@[simp]
theorem unliftedH_pGenUpper (g : Fin n_g) (u : UnliftedState n_b n_g) :
    grid.unliftedH (.pGenUpper g) u = u (.pGen g) - grid.pGenMax g := by rfl

@[simp]
theorem unliftedH_qGenLower (g : Fin n_g) (u : UnliftedState n_b n_g) :
    grid.unliftedH (.qGenLower g) u = grid.qGenMin g - u (.qGen g) := by rfl

@[simp]
theorem unliftedH_qGenUpper (g : Fin n_g) (u : UnliftedState n_b n_g) :
    grid.unliftedH (.qGenUpper g) u = u (.qGen g) - grid.qGenMax g := by rfl

@[simp]
theorem unliftedH_vLower (i : Fin (n_b + 1)) (u : UnliftedState n_b n_g) :
    grid.unliftedH (.vLower i) u = grid.vMin i - u (.v i) := by rfl

@[simp]
theorem unliftedH_vUpper (i : Fin (n_b + 1)) (u : UnliftedState n_b n_g) :
    grid.unliftedH (.vUpper i) u = u (.v i) - grid.vMax i := by rfl

@[simp]
theorem unliftedH_branchApparent (ℓ : Fin n_ℓ) (u : UnliftedState n_b n_g) :
    grid.unliftedH (.branchApparent ℓ) u =
      grid.branchActiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ ^ 2 +
        grid.branchReactiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ ^ 2 -
        grid.sMax ℓ ^ 2 := by rfl

/-- Unlifted generation cost `∑_{g ∈ G} c_g(p_g^g)`. -/
def unliftedCost (u : UnliftedState n_b n_g) : ℝ :=
  ∑ g : Fin n_g, grid.genCost g (u (.pGen g))

/-- Definitional unfolding of `ACOPFGrid.unliftedCost`. -/
theorem unliftedCost_def (u : UnliftedState n_b n_g) :
    grid.unliftedCost u = ∑ g : Fin n_g, grid.genCost g (u (.pGen g)) := by rfl

/-- Unlifted AC-OPF formulated as an `Optimization.NonlinearProgram`. -/
noncomputable def unliftedProgram :
    NonlinearProgram (UnliftedState n_b n_g) (UnliftedEqIdx n_b) (IneqConIdx n_b n_g n_ℓ) where
  obj := grid.unliftedCost
  eqCon := grid.unliftedG
  ineqCon k u := -grid.unliftedH k u

@[simp]
theorem unliftedProgram_obj : grid.unliftedProgram.obj = grid.unliftedCost := by rfl

@[simp]
theorem unliftedProgram_eqCon (j : UnliftedEqIdx n_b) :
    grid.unliftedProgram.eqCon j = grid.unliftedG j := by rfl

@[simp]
theorem unliftedProgram_ineqCon (k : IneqConIdx n_b n_g n_ℓ) (u : UnliftedState n_b n_g) :
    grid.unliftedProgram.ineqCon k u = -grid.unliftedH k u := by rfl

/-- Lifted equality constraint vector `g̃(x)` combining branch flow definitions and nodal
balances. -/
noncomputable def tildeG (j : EqConIdx n_b n_ℓ) (x : LiftedState n_b n_g n_ℓ) : ℝ :=
  match j with
  | .pFlowDef ℓ =>
      x (.pFlow ℓ) - grid.branchActiveFlow (fun m ↦ x (.v m)) (busAngle x) ℓ
  | .qFlowDef ℓ =>
      x (.qFlow ℓ) - grid.branchReactiveFlow (fun m ↦ x (.v m)) (busAngle x) ℓ
  | .pBalance i =>
      grid.busGenSum (fun g ↦ x (.pGen g)) i - grid.pDemand i -
        grid.nodalActiveInjection (fun m ↦ x (.v m)) (busAngle x) i
  | .qBalance i =>
      grid.busGenSum (fun g ↦ x (.qGen g)) i - grid.qDemand i -
        grid.nodalReactiveInjection (fun m ↦ x (.v m)) (busAngle x) i

@[simp]
theorem tildeG_pFlowDef (ℓ : Fin n_ℓ) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeG (.pFlowDef ℓ) x =
      x (.pFlow ℓ) - grid.branchActiveFlow (fun m ↦ x (.v m)) (busAngle x) ℓ := by rfl

@[simp]
theorem tildeG_qFlowDef (ℓ : Fin n_ℓ) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeG (.qFlowDef ℓ) x =
      x (.qFlow ℓ) - grid.branchReactiveFlow (fun m ↦ x (.v m)) (busAngle x) ℓ := by rfl

@[simp]
theorem tildeG_pBalance (i : Fin (n_b + 1)) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeG (.pBalance i) x =
      grid.busGenSum (fun g ↦ x (.pGen g)) i - grid.pDemand i -
        grid.nodalActiveInjection (fun m ↦ x (.v m)) (busAngle x) i := by rfl

@[simp]
theorem tildeG_qBalance (i : Fin (n_b + 1)) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeG (.qBalance i) x =
      grid.busGenSum (fun g ↦ x (.qGen g)) i - grid.qDemand i -
        grid.nodalReactiveInjection (fun m ↦ x (.v m)) (busAngle x) i := by rfl

/-- Lifted convex inequality constraint vector `h̃(x)` collecting box limits and quadratic apparent
branch flow bounds. -/
def tildeH (k : IneqConIdx n_b n_g n_ℓ) (x : LiftedState n_b n_g n_ℓ) : ℝ :=
  match k with
  | .pGenLower g => grid.pGenMin g - x (.pGen g)
  | .pGenUpper g => x (.pGen g) - grid.pGenMax g
  | .qGenLower g => grid.qGenMin g - x (.qGen g)
  | .qGenUpper g => x (.qGen g) - grid.qGenMax g
  | .vLower i => grid.vMin i - x (.v i)
  | .vUpper i => x (.v i) - grid.vMax i
  | .branchApparent ℓ => x (.pFlow ℓ) ^ 2 + x (.qFlow ℓ) ^ 2 - grid.sMax ℓ ^ 2

@[simp]
theorem tildeH_pGenLower (g : Fin n_g) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeH (.pGenLower g) x = grid.pGenMin g - x (.pGen g) := by rfl

@[simp]
theorem tildeH_pGenUpper (g : Fin n_g) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeH (.pGenUpper g) x = x (.pGen g) - grid.pGenMax g := by rfl

@[simp]
theorem tildeH_qGenLower (g : Fin n_g) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeH (.qGenLower g) x = grid.qGenMin g - x (.qGen g) := by rfl

@[simp]
theorem tildeH_qGenUpper (g : Fin n_g) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeH (.qGenUpper g) x = x (.qGen g) - grid.qGenMax g := by rfl

@[simp]
theorem tildeH_vLower (i : Fin (n_b + 1)) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeH (.vLower i) x = grid.vMin i - x (.v i) := by rfl

@[simp]
theorem tildeH_vUpper (i : Fin (n_b + 1)) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeH (.vUpper i) x = x (.v i) - grid.vMax i := by rfl

@[simp]
theorem tildeH_branchApparent (ℓ : Fin n_ℓ) (x : LiftedState n_b n_g n_ℓ) :
    grid.tildeH (.branchApparent ℓ) x =
      x (.pFlow ℓ) ^ 2 + x (.qFlow ℓ) ^ 2 - grid.sMax ℓ ^ 2 := by rfl

/-- Generation cost `c(x) = ∑_{g ∈ G} c_g(p_g^g)` on the lifted decision space. -/
def liftedCost (x : LiftedState n_b n_g n_ℓ) : ℝ :=
  ∑ g : Fin n_g, grid.genCost g (x (.pGen g))

/-- Definitional unfolding of `ACOPFGrid.liftedCost`. -/
theorem liftedCost_def (x : LiftedState n_b n_g n_ℓ) :
    grid.liftedCost x = ∑ g : Fin n_g, grid.genCost g (x (.pGen g)) := by rfl

@[simp]
theorem liftedCost_apply (x : LiftedState n_b n_g n_ℓ) :
    grid.liftedCost x = ∑ g : Fin n_g, grid.genCost g (x (.pGen g)) := by rfl

/-- Exact lifted AC-OPF formulated as an `Optimization.NonlinearProgram`. -/
noncomputable def liftedProgram :
    NonlinearProgram (LiftedState n_b n_g n_ℓ) (EqConIdx n_b n_ℓ) (IneqConIdx n_b n_g n_ℓ) where
  obj := grid.liftedCost
  eqCon := grid.tildeG
  ineqCon k x := -grid.tildeH k x

@[simp]
theorem liftedProgram_obj : grid.liftedProgram.obj = grid.liftedCost := by rfl

@[simp]
theorem liftedProgram_eqCon (j : EqConIdx n_b n_ℓ) :
    grid.liftedProgram.eqCon j = grid.tildeG j := by rfl

@[simp]
theorem liftedProgram_ineqCon (k : IneqConIdx n_b n_g n_ℓ) (x : LiftedState n_b n_g n_ℓ) :
    grid.liftedProgram.ineqCon k x = -grid.tildeH k x := by rfl

/-- Feasible set `F := {x ∈ ℝ^N : g̃(x) = 0, h̃(x) ≤ 0}` of the lifted AC-OPF problem. -/
noncomputable def feasibleSet : Set (LiftedState n_b n_g n_ℓ) :=
  grid.liftedProgram.feasibleSet

/-- Definitional unfolding of `ACOPFGrid.feasibleSet`. -/
theorem feasibleSet_def : grid.feasibleSet = grid.liftedProgram.feasibleSet := by rfl

@[simp]
theorem mem_feasibleSet_iff {x : LiftedState n_b n_g n_ℓ} :
    x ∈ grid.feasibleSet ↔
      (∀ j : EqConIdx n_b n_ℓ, grid.tildeG j x = 0) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, grid.tildeH k x ≤ 0) := by
  simp [feasibleSet, NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff]

/-- Lifting map embedding an unlifted state `u` into `LiftedState` by evaluating branch flows. -/
noncomputable def liftState (u : UnliftedState n_b n_g) : LiftedState n_b n_g n_ℓ :=
  WithLp.toLp 2 fun
    | .v i => u (.v i)
    | .theta i => u (.theta i)
    | .pGen g => u (.pGen g)
    | .qGen g => u (.qGen g)
    | .pFlow ℓ => grid.branchActiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ
    | .qFlow ℓ => grid.branchReactiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ

@[simp]
theorem liftState_v (u : UnliftedState n_b n_g) (i : Fin (n_b + 1)) :
    grid.liftState u (.v i) = u (.v i) := by rfl

@[simp]
theorem liftState_theta (u : UnliftedState n_b n_g) (i : Fin n_b) :
    grid.liftState u (.theta i) = u (.theta i) := by rfl

@[simp]
theorem liftState_pGen (u : UnliftedState n_b n_g) (g : Fin n_g) :
    grid.liftState u (.pGen g) = u (.pGen g) := by rfl

@[simp]
theorem liftState_qGen (u : UnliftedState n_b n_g) (g : Fin n_g) :
    grid.liftState u (.qGen g) = u (.qGen g) := by rfl

@[simp]
theorem liftState_pFlow (u : UnliftedState n_b n_g) (ℓ : Fin n_ℓ) :
    grid.liftState u (.pFlow ℓ) =
      grid.branchActiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ := by rfl

@[simp]
theorem liftState_qFlow (u : UnliftedState n_b n_g) (ℓ : Fin n_ℓ) :
    grid.liftState u (.qFlow ℓ) =
      grid.branchReactiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ := by rfl

/-- Projection dropping the auxiliary branch flow variables `(p̃_L, q̃_L)` from a lifted state. -/
def dropFlows (x : LiftedState n_b n_g n_ℓ) : UnliftedState n_b n_g :=
  WithLp.toLp 2 fun
    | .v i => x (.v i)
    | .theta i => x (.theta i)
    | .pGen g => x (.pGen g)
    | .qGen g => x (.qGen g)

@[simp]
theorem dropFlows_v (x : LiftedState n_b n_g n_ℓ) (i : Fin (n_b + 1)) :
    dropFlows x (.v i) = x (.v i) := by rfl

@[simp]
theorem dropFlows_theta (x : LiftedState n_b n_g n_ℓ) (i : Fin n_b) :
    dropFlows x (.theta i) = x (.theta i) := by rfl

@[simp]
theorem dropFlows_pGen (x : LiftedState n_b n_g n_ℓ) (g : Fin n_g) :
    dropFlows x (.pGen g) = x (.pGen g) := by rfl

@[simp]
theorem dropFlows_qGen (x : LiftedState n_b n_g n_ℓ) (g : Fin n_g) :
    dropFlows x (.qGen g) = x (.qGen g) := by rfl

@[simp]
theorem unliftedBusAngle_dropFlows (x : LiftedState n_b n_g n_ℓ) :
    unliftedBusAngle (dropFlows x) = busAngle x := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

@[simp]
theorem dropFlows_liftState (u : UnliftedState n_b n_g) :
    dropFlows (grid.liftState u) = u := by
  ext v
  cases v <;> rfl

/-- Lifting preserves the AC-OPF generation cost. -/
theorem liftedCost_liftState (u : UnliftedState n_b n_g) :
    grid.liftedCost (grid.liftState u) = grid.unliftedCost u := by
  simp [unliftedCost_def]

@[simp]
theorem busAngle_liftState (u : UnliftedState n_b n_g) :
    busAngle (grid.liftState u) = unliftedBusAngle u := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp

@[simp]
theorem tildeH_liftState (k : IneqConIdx n_b n_g n_ℓ) (u : UnliftedState n_b n_g) :
    grid.tildeH k (grid.liftState u) = grid.unliftedH k u := by
  cases k <;> simp

/-- Exact feasibility equivalence between unlifted AC-OPF and lifted AC-OPF. -/
theorem liftState_mem_feasibleSet_iff (u : UnliftedState n_b n_g) :
    grid.liftState u ∈ grid.feasibleSet ↔ u ∈ grid.unliftedProgram.feasibleSet := by
  rw [mem_feasibleSet_iff, NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨hEq, hIneq⟩
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · cases j with
      | pBalance i => simpa using hEq (.pBalance i)
      | qBalance i => simpa using hEq (.qBalance i)
    · have hk := hIneq k
      rw [grid.tildeH_liftState] at hk
      rw [unliftedProgram_ineqCon]
      linarith
  · rintro ⟨hEq, hIneq⟩
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · cases j with
      | pFlowDef ℓ => simp
      | qFlowDef ℓ => simp
      | pBalance i => simpa using hEq (.pBalance i)
      | qBalance i => simpa using hEq (.qBalance i)
    · rw [grid.tildeH_liftState]
      have hk := hIneq k
      rw [unliftedProgram_ineqCon] at hk
      linarith

/-- On `feasibleSet`, `liftState ∘ dropFlows` acts as the identity, yielding a bijection between
lifted and unlifted feasible sets. -/
theorem liftState_dropFlows_of_mem_feasibleSet {x : LiftedState n_b n_g n_ℓ}
    (hx : x ∈ grid.feasibleSet) : grid.liftState (dropFlows x) = x := by
  have hEq := (grid.mem_feasibleSet_iff.mp hx).1
  ext v
  cases v with
  | v i => rfl
  | theta i => rfl
  | pGen g => rfl
  | qGen g => rfl
  | pFlow ℓ =>
      have hp := hEq (.pFlowDef ℓ)
      rw [tildeG_pFlowDef, sub_eq_zero] at hp
      simpa using hp.symm
  | qFlow ℓ =>
      have hq := hEq (.qFlowDef ℓ)
      rw [tildeG_qFlowDef, sub_eq_zero] at hq
      simpa using hq.symm

/-- Dropping auxiliary flow variables maps every lifted feasible point into the unlifted feasible
set while preserving the generation cost. -/
theorem dropFlows_mem_unliftedFeasibleSet {x : LiftedState n_b n_g n_ℓ}
    (hx : x ∈ grid.feasibleSet) :
    dropFlows x ∈ grid.unliftedProgram.feasibleSet ∧
      grid.unliftedCost (dropFlows x) = grid.liftedCost x := by
  have hlift : grid.liftState (dropFlows x) ∈ grid.feasibleSet := by
    rwa [grid.liftState_dropFlows_of_mem_feasibleSet hx]
  refine ⟨(grid.liftState_mem_feasibleSet_iff _).mp hlift, ?_⟩
  rw [← grid.liftedCost_liftState (dropFlows x), grid.liftState_dropFlows_of_mem_feasibleSet hx]

/-! ### 2. Elastic Relaxation and Projection Problem -/

/-- Feasible set `Ω` of the lifted elastic AC-OPF problem:
`|g̃_j(x)| ≤ s_j^{g̃}` and `[h̃_k(x)]_+ ≤ s_k^{h̃}`. -/
def elasticFeasibleSet : Set (ElasticState n_b n_g n_ℓ) :=
  {z | (∀ j : EqConIdx n_b n_ℓ, |grid.tildeG j z.1| ≤ z.2.1 j) ∧
       (∀ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.tildeH k z.1) ≤ z.2.2 k)}

/-- Definitional unfolding of `ACOPFGrid.elasticFeasibleSet`. -/
theorem elasticFeasibleSet_def :
    grid.elasticFeasibleSet =
      {z | (∀ j : EqConIdx n_b n_ℓ, |grid.tildeG j z.1| ≤ z.2.1 j) ∧
           (∀ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.tildeH k z.1) ≤ z.2.2 k)} := by rfl

@[simp]
theorem mem_elasticFeasibleSet_iff {z : ElasticState n_b n_g n_ℓ} :
    z ∈ grid.elasticFeasibleSet ↔
      (∀ j : EqConIdx n_b n_ℓ, |grid.tildeG j z.1| ≤ z.2.1 j) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.tildeH k z.1) ≤ z.2.2 k) := by rfl

/-- Equivalence between the compact modulus/positive-part formulation of `Ω` and the two-sided
slack constraints `-s^{g̃} ≤ g̃(x) ≤ s^{g̃}`, `h̃(x) ≤ s^{h̃}`, `s^{g̃} ≥ 0`, `s^{h̃} ≥ 0`. -/
theorem mem_elasticFeasibleSet_iff_twoSided {z : ElasticState n_b n_g n_ℓ} :
    z ∈ grid.elasticFeasibleSet ↔
      (∀ j : EqConIdx n_b n_ℓ, -z.2.1 j ≤ grid.tildeG j z.1 ∧ grid.tildeG j z.1 ≤ z.2.1 j) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, grid.tildeH k z.1 ≤ z.2.2 k) ∧
      (∀ j : EqConIdx n_b n_ℓ, 0 ≤ z.2.1 j) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ z.2.2 k) := by
  rw [mem_elasticFeasibleSet_iff]
  constructor
  · rintro ⟨hG, hH⟩
    refine ⟨fun j ↦ abs_le.1 (hG j), fun k ↦ (posPart_le_iff _ _).1 (hH k) |>.1,
      fun j ↦ (abs_nonneg _).trans (hG j), fun k ↦ (posPart_le_iff _ _).1 (hH k) |>.2⟩
  · rintro ⟨hG, hH, _, hH0⟩
    exact ⟨fun j ↦ abs_le.2 (hG j), fun k ↦ (posPart_le_iff _ _).2 ⟨hH k, hH0 k⟩⟩

/-- Zero-slack slice of `Ω` recovers the exact lifted AC-OPF feasible set `F`. -/
theorem zero_slack_mem_elasticFeasibleSet_iff (x : LiftedState n_b n_g n_ℓ) :
    (x, (0 : EqSlack n_b n_ℓ), (0 : IneqSlack n_b n_g n_ℓ)) ∈ grid.elasticFeasibleSet ↔
      x ∈ grid.feasibleSet := by
  rw [mem_elasticFeasibleSet_iff, mem_feasibleSet_iff]
  constructor
  · rintro ⟨hG, hH⟩
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · exact abs_nonpos_iff.1 (by simpa using hG j)
    · have hk : posPart (grid.tildeH k x) ≤ 0 := by simpa using hH k
      exact (posPart_le_iff _ _).1 hk |>.1
  · rintro ⟨hG, hH⟩
    refine ⟨fun j ↦ by simp [hG j], fun k ↦ ?_⟩
    have hk : posPart (grid.tildeH k x) = 0 := (posPart_eq_zero_iff _).2 (hH k)
    simp [hk]

/-- Feasible set of the unlifted elastic AC-OPF relaxation. -/
def unliftedElasticFeasibleSet : Set (UnliftedElasticState n_b n_g n_ℓ) :=
  {z | (∀ j : UnliftedEqIdx n_b, |grid.unliftedG j z.1| ≤ z.2.1 j) ∧
       (∀ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.unliftedH k z.1) ≤ z.2.2 k)}

/-- Definitional unfolding of `ACOPFGrid.unliftedElasticFeasibleSet`. -/
theorem unliftedElasticFeasibleSet_def :
    grid.unliftedElasticFeasibleSet =
      {z | (∀ j : UnliftedEqIdx n_b, |grid.unliftedG j z.1| ≤ z.2.1 j) ∧
           (∀ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.unliftedH k z.1) ≤ z.2.2 k)} := by rfl

/-- Unlifted elastic objective with elementwise `log(1 + s)` penalties. -/
noncomputable def unliftedElasticObjective (ρG ρH : ℝ) (z : UnliftedElasticState n_b n_g n_ℓ) : ℝ :=
  grid.unliftedCost z.1 +
    ρG * ∑ j : UnliftedEqIdx n_b, Real.log (1 + z.2.1 j) +
    ρH * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + z.2.2 k)

/-- Definitional unfolding of `ACOPFGrid.unliftedElasticObjective`. -/
theorem unliftedElasticObjective_def (ρG ρH : ℝ) (z : UnliftedElasticState n_b n_g n_ℓ) :
    grid.unliftedElasticObjective ρG ρH z =
      grid.unliftedCost z.1 +
        ρG * ∑ j : UnliftedEqIdx n_b, Real.log (1 + z.2.1 j) +
        ρH * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + z.2.2 k) := by rfl

/-- Lifted elastic AC-OPF objective
`c(x) + ρ_{g̃} ∑_j log(1 + s_j^{g̃}) + ρ_{h̃} ∑_k log(1 + s_k^{h̃})`. -/
noncomputable def elasticObjective (ρG ρH : ℝ) (z : ElasticState n_b n_g n_ℓ) : ℝ :=
  grid.liftedCost z.1 +
    ρG * ∑ j : EqConIdx n_b n_ℓ, Real.log (1 + z.2.1 j) +
    ρH * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + z.2.2 k)

/-- Definitional unfolding of `ACOPFGrid.elasticObjective`. -/
theorem elasticObjective_def (ρG ρH : ℝ) (z : ElasticState n_b n_g n_ℓ) :
    grid.elasticObjective ρG ρH z =
      grid.liftedCost z.1 +
        ρG * ∑ j : EqConIdx n_b n_ℓ, Real.log (1 + z.2.1 j) +
        ρH * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + z.2.2 k) := by rfl

@[simp]
theorem elasticObjective_zero_slack (ρG ρH : ℝ) (x : LiftedState n_b n_g n_ℓ) :
    grid.elasticObjective ρG ρH (x, 0, 0) = grid.liftedCost x := by
  simp [elasticObjective_def]

/-- Reduced lifted elastic objective `f_ρ(x)` obtained by setting `s^{g̃} = |g̃(x)|` and
`s^{h̃} = [h̃(x)]_+`. -/
noncomputable def reducedElasticObjective (ρG ρH : ℝ) (x : LiftedState n_b n_g n_ℓ) : ℝ :=
  grid.liftedCost x +
    ρG * ∑ j : EqConIdx n_b n_ℓ, Real.log (1 + |grid.tildeG j x|) +
    ρH * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + posPart (grid.tildeH k x))

/-- Definitional unfolding of `ACOPFGrid.reducedElasticObjective`. -/
theorem reducedElasticObjective_def (ρG ρH : ℝ) (x : LiftedState n_b n_g n_ℓ) :
    grid.reducedElasticObjective ρG ρH x =
      grid.liftedCost x +
        ρG * ∑ j : EqConIdx n_b n_ℓ, Real.log (1 + |grid.tildeG j x|) +
        ρH * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + posPart (grid.tildeH k x)) := by rfl

/-- Total constraint violation `ε(x) = ∑_j |g̃_j(x)| + ∑_k [h̃_k(x)]_+`. -/
noncomputable def totalViolation (x : LiftedState n_b n_g n_ℓ) : ℝ :=
  (∑ j : EqConIdx n_b n_ℓ, |grid.tildeG j x|) +
    (∑ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.tildeH k x))

/-- Definitional unfolding of `ACOPFGrid.totalViolation`. -/
theorem totalViolation_def (x : LiftedState n_b n_g n_ℓ) :
    grid.totalViolation x =
      (∑ j : EqConIdx n_b n_ℓ, |grid.tildeG j x|) +
        (∑ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.tildeH k x)) := by rfl

/-- Euclidean feasibility projection nonlinear program
`min_{y ∈ F} (1 / 2) ‖y - xHat‖^2` onto the lifted AC-OPF feasible set. -/
noncomputable def projectionProgram (xHat : LiftedState n_b n_g n_ℓ) :
    NonlinearProgram (LiftedState n_b n_g n_ℓ) (EqConIdx n_b n_ℓ) (IneqConIdx n_b n_g n_ℓ) where
  obj y := (1 / 2 : ℝ) * ‖y - xHat‖ ^ 2
  eqCon := grid.tildeG
  ineqCon k y := -grid.tildeH k y

@[simp]
theorem projectionProgram_obj (xHat y : LiftedState n_b n_g n_ℓ) :
    (grid.projectionProgram xHat).obj y = (1 / 2 : ℝ) * ‖y - xHat‖ ^ 2 := by rfl

@[simp]
theorem projectionProgram_eqCon (xHat : LiftedState n_b n_g n_ℓ) (j : EqConIdx n_b n_ℓ) :
    (grid.projectionProgram xHat).eqCon j = grid.tildeG j := by rfl

@[simp]
theorem projectionProgram_ineqCon (xHat y : LiftedState n_b n_g n_ℓ)
    (k : IneqConIdx n_b n_g n_ℓ) :
    (grid.projectionProgram xHat).ineqCon k y = -grid.tildeH k y := by rfl

@[simp]
theorem projectionProgram_feasibleSet (xHat : LiftedState n_b n_g n_ℓ) :
    (grid.projectionProgram xHat).feasibleSet = grid.feasibleSet := by rfl

/-- First-order KKT stationary point of the Euclidean projection of `xHat` onto `F`:
`ξ ∈ F` and there exist multipliers `λ` and `μ ≥ 0` with `μ_k h̃_k(ξ) = 0` and
`xHat - ξ = ∑_j λ_j ∇g̃_j(ξ) + ∑_k μ_k ∇h̃_k(ξ)`. -/
def IsProjStationaryPoint (xHat ξ : LiftedState n_b n_g n_ℓ) : Prop :=
  ξ ∈ grid.feasibleSet ∧
    ∃ (lam : EqConIdx n_b n_ℓ → ℝ) (mu : IneqConIdx n_b n_g n_ℓ → ℝ),
      (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ mu k) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, mu k * grid.tildeH k ξ = 0) ∧
      xHat - ξ =
        (∑ j : EqConIdx n_b n_ℓ, lam j • ∇ (grid.tildeG j) ξ) +
        (∑ k : IneqConIdx n_b n_g n_ℓ, mu k • ∇ (grid.tildeH k) ξ)

/-- Definitional unfolding of `ACOPFGrid.IsProjStationaryPoint`. -/
theorem isProjStationaryPoint_def (xHat ξ : LiftedState n_b n_g n_ℓ) :
    grid.IsProjStationaryPoint xHat ξ =
      (ξ ∈ grid.feasibleSet ∧
        ∃ (lam : EqConIdx n_b n_ℓ → ℝ) (mu : IneqConIdx n_b n_g n_ℓ → ℝ),
          (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ mu k) ∧
          (∀ k : IneqConIdx n_b n_g n_ℓ, mu k * grid.tildeH k ξ = 0) ∧
          xHat - ξ =
            (∑ j : EqConIdx n_b n_ℓ, lam j • ∇ (grid.tildeG j) ξ) +
            (∑ k : IneqConIdx n_b n_g n_ℓ, mu k • ∇ (grid.tildeH k) ξ)) := by rfl

@[simp]
theorem isProjStationaryPoint_iff (xHat ξ : LiftedState n_b n_g n_ℓ) :
    grid.IsProjStationaryPoint xHat ξ ↔
      ξ ∈ grid.feasibleSet ∧
        ∃ (lam : EqConIdx n_b n_ℓ → ℝ) (mu : IneqConIdx n_b n_g n_ℓ → ℝ),
          (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ mu k) ∧
          (∀ k : IneqConIdx n_b n_g n_ℓ, mu k * grid.tildeH k ξ = 0) ∧
          xHat - ξ =
            (∑ j : EqConIdx n_b n_ℓ, lam j • ∇ (grid.tildeG j) ξ) +
            (∑ k : IneqConIdx n_b n_g n_ℓ, mu k • ∇ (grid.tildeH k) ξ) := by rfl

end Programs

end ACOPFGrid

/-! ### 3. Active-Constraint Jacobian, Smallest Row Singular Value, and Assumption 1 -/

/-- Smallest row singular value `σ_{min}(J) = σ_m(J)` of an `m × n` real matrix `J`
(`m = Nat.card rowIdx`). -/
noncomputable def minSingularValue {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) : ℝ :=
  let _ : Fintype m := Fintype.ofFinite m
  J.singularValue (Fintype.card m - 1)

/-- Definitional unfolding of `minSingularValue` when a `Fintype` instance on rows is given. -/
theorem minSingularValue_eq_singularValue {m n : Type*} [hm : Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) :
    minSingularValue J = J.singularValue (Fintype.card m - 1) := by
  unfold minSingularValue
  convert rfl

@[simp]
theorem minSingularValue_nonneg {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) : 0 ≤ minSingularValue J := by
  cases nonempty_fintype m
  rw [minSingularValue_eq_singularValue]
  exact J.singularValue_nonneg _

namespace ACOPFGrid

section AssumptionSetup
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Row index type `E ⊕ A(x)` of the active-constraint Jacobian at `x`, combining all equality
constraints with the active inequality constraints `{k : h̃_k(x) = 0}`. -/
abbrev ActiveConIdx (x : LiftedState n_b n_g n_ℓ) : Type :=
  EqConIdx n_b n_ℓ ⊕ {k : IneqConIdx n_b n_g n_ℓ // grid.tildeH k x = 0}

/-- Active-constraint Jacobian `J(x)` stacking `∇g̃_j(x)ᵀ` and active `∇h̃_k(x)ᵀ` rows. -/
noncomputable def activeJacobian (x : LiftedState n_b n_g n_ℓ) :
    Matrix (grid.ActiveConIdx x) (LiftedVar n_b n_g n_ℓ) ℝ :=
  Matrix.of (Sum.elim
    (fun j v ↦ ∇ (grid.tildeG j) x v)
    (fun k v ↦ ∇ (grid.tildeH k.1) x v))

@[simp]
theorem activeJacobian_inl (x : LiftedState n_b n_g n_ℓ) (j : EqConIdx n_b n_ℓ)
    (v : LiftedVar n_b n_g n_ℓ) :
    grid.activeJacobian x (.inl j) v = ∇ (grid.tildeG j) x v := by rfl

@[simp]
theorem activeJacobian_inr (x : LiftedState n_b n_g n_ℓ)
    (k : {k : IneqConIdx n_b n_g n_ℓ // grid.tildeH k x = 0}) (v : LiftedVar n_b n_g n_ℓ) :
    grid.activeJacobian x (.inr k) v = ∇ (grid.tildeH k.1) x v := by rfl

/-- Largest upper voltage magnitude limit `v̄ := max_{i ∈ N_0} v̄_i`. -/
def vUpperMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty grid.vMax

/-- Definitional unfolding of `ACOPFGrid.vUpperMax`. -/
theorem vUpperMax_def :
    grid.vUpperMax = Finset.univ.sup' Finset.univ_nonempty grid.vMax := by rfl

theorem le_vUpperMax (i : Fin (n_b + 1)) : grid.vMax i ≤ grid.vUpperMax := by
  exact Finset.le_sup' grid.vMax (Finset.mem_univ i)

theorem vUpperMax_nonneg : 0 ≤ grid.vUpperMax :=
  (grid.vMin_nonneg 0).trans ((grid.vMin_le 0).trans (grid.le_vUpperMax 0))

/-- Linear voltage scaling factor `κ := 10 (1 + v̄)` appearing in Assumption 1. -/
def kappaFactor : ℝ :=
  10 * (1 + grid.vUpperMax)

/-- Definitional unfolding of `ACOPFGrid.kappaFactor`. -/
theorem kappaFactor_def : grid.kappaFactor = 10 * (1 + grid.vUpperMax) := by rfl

theorem kappaFactor_pos : 0 < grid.kappaFactor := by
  have hv : 0 ≤ grid.vUpperMax := grid.vUpperMax_nonneg
  rw [kappaFactor_def]
  linarith

/-- Sharp quadratic voltage scaling factor `2 √6 (1 + v̄^2)` valid for arbitrary `v̄ ≥ 0`. -/
noncomputable def quadKappaFactor : ℝ :=
  2 * Real.sqrt 6 * (1 + grid.vUpperMax ^ 2)

/-- Definitional unfolding of `ACOPFGrid.quadKappaFactor`. -/
theorem quadKappaFactor_def :
    grid.quadKappaFactor = 2 * Real.sqrt 6 * (1 + grid.vUpperMax ^ 2) := by rfl

theorem quadKappaFactor_pos : 0 < grid.quadKappaFactor := by
  rw [quadKappaFactor_def]
  positivity

/-- Maximum off-diagonal admittance sum `max_{i ∈ N_0} ∑_{k ≠ i} |Y_{ik}|`. -/
noncomputable def maxOffDiagAdmittanceSum : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (n_b + 1) ↦ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)

/-- Definitional unfolding of `ACOPFGrid.maxOffDiagAdmittanceSum`. -/
theorem maxOffDiagAdmittanceSum_def :
    grid.maxOffDiagAdmittanceSum =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (n_b + 1) ↦ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) := by rfl

/-- Maximum full row admittance sum `max_{i ∈ N_0} ∑_{k ∈ N_0} |Y_{ik}|` (including diagonal
shunt/self-admittance `|Y_{ii}|`). -/
noncomputable def maxFullAdmittanceSum : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (n_b + 1) ↦ ∑ k : Fin (n_b + 1), grid.admittanceMag i k)

/-- Definitional unfolding of `ACOPFGrid.maxFullAdmittanceSum`. -/
theorem maxFullAdmittanceSum_def :
    grid.maxFullAdmittanceSum =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (n_b + 1) ↦ ∑ k : Fin (n_b + 1), grid.admittanceMag i k) := by rfl

/-- Curvature bound `M := κ (max_{i ∈ N_0} ∑_{k ≠ i} |Y_{ik}|)` from Assumption 1 (`eq:Mdelta`). -/
noncomputable def curvatureBound : ℝ :=
  grid.kappaFactor * grid.maxOffDiagAdmittanceSum

/-- Definitional unfolding of `ACOPFGrid.curvatureBound`. -/
theorem curvatureBound_def :
    grid.curvatureBound = grid.kappaFactor * grid.maxOffDiagAdmittanceSum := by rfl

/-- Sharp general curvature bound `M_quad := 2 √6 (1 + v̄^2) (max_{i ∈ N_0} ∑_{k ∈ N_0} |Y_{ik}|)`
valid for arbitrary voltage limits `v̄ ≥ 0` and arbitrary diagonal self-admittances `Y_{ii}`. -/
noncomputable def sharpCurvatureBound : ℝ :=
  grid.quadKappaFactor * grid.maxFullAdmittanceSum

/-- Definitional unfolding of `ACOPFGrid.sharpCurvatureBound`. -/
theorem sharpCurvatureBound_def :
    grid.sharpCurvatureBound = grid.quadKappaFactor * grid.maxFullAdmittanceSum := by rfl

/-- Reach radius scale `δ := σ_min / M` from Assumption 1 (`eq:Mdelta`). -/
noncomputable def reachScale (σMin : ℝ) : ℝ :=
  σMin / grid.curvatureBound

/-- Definitional unfolding of `ACOPFGrid.reachScale`. -/
theorem reachScale_def (σMin : ℝ) :
    grid.reachScale σMin = σMin / grid.curvatureBound := by rfl

/-- Sharp reach radius scale `δ_quad := σ_min / M_quad` valid for arbitrary `v̄ ≥ 0` and
`Y_{ii}`. -/
noncomputable def sharpReachScale (σMin : ℝ) : ℝ :=
  σMin / grid.sharpCurvatureBound

/-- Definitional unfolding of `ACOPFGrid.sharpReachScale`. -/
theorem sharpReachScale_def (σMin : ℝ) :
    grid.sharpReachScale σMin = σMin / grid.sharpCurvatureBound := by rfl

/-- Standing Linear Inequality Constraint Qualification (LICQ) and reach-radius assumption at a
target local minimizer `xStar ∈ F` (`Assumption 1`). -/
structure MainAssumption (xStar : LiftedState n_b n_g n_ℓ) (R₀ σMin : ℝ) : Prop where
  /-- Target point `xStar` is feasible for the lifted AC-OPF problem. -/
  xStar_feasible : xStar ∈ grid.feasibleSet
  /-- Target point `xStar` is a local minimizer of `liftedCost` over `F`. -/
  xStar_localMin : IsLocalMinOn grid.liftedCost grid.feasibleSet xStar
  /-- Neighborhood radius `R₀` is strictly positive. -/
  R₀_pos : 0 < R₀
  /-- Uniform singular-value lower bound `σMin` is strictly positive. -/
  σMin_pos : 0 < σMin
  /-- Network curvature constant `M` is strictly positive (at least one nonzero branch admittance),
  guarding division in `δ = σMin / M`. -/
  curvatureBound_pos : 0 < grid.curvatureBound
  /-- Uniform active-constraint Jacobian singular-value bound on `F ∩ B̄(xStar, R₀)`. -/
  licq_bound :
    ∀ x ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀,
      σMin ≤ minSingularValue (grid.activeJacobian x)
  /-- Radius `R₀` dominates the reach scale `δ = σMin / M`. -/
  reachScale_le_R₀ : grid.reachScale σMin ≤ R₀

theorem MainAssumption.reachScale_pos {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (h : grid.MainAssumption xStar R₀ σMin) : 0 < grid.reachScale σMin := by
  rw [reachScale_def]
  exact div_pos h.σMin_pos h.curvatureBound_pos

/-- General LICQ assumption parameterized by an arbitrary positive curvature bound `M_curv > 0`
and `δ = σMin / M_curv ≤ R₀`, unifying the arbitrary-`v̄` quadratic bound and the per-unit
`v̄ ≤ 2` bound. -/
structure GeneralLICQAssumption (xStar : LiftedState n_b n_g n_ℓ) (R₀ σMin M_curv : ℝ) :
    Prop where
  /-- Target point `xStar` is feasible for the lifted AC-OPF problem. -/
  xStar_feasible : xStar ∈ grid.feasibleSet
  /-- Target point `xStar` is a local minimizer of `liftedCost` over `F`. -/
  xStar_localMin : IsLocalMinOn grid.liftedCost grid.feasibleSet xStar
  /-- Neighborhood radius `R₀` is strictly positive. -/
  R₀_pos : 0 < R₀
  /-- Uniform singular-value lower bound `σMin` is strictly positive. -/
  σMin_pos : 0 < σMin
  /-- Curvature constant `M_curv` is strictly positive. -/
  M_pos : 0 < M_curv
  /-- Uniform active-constraint Jacobian singular-value bound on `F ∩ B̄(xStar, R₀)`. -/
  licq_bound :
    ∀ x ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀,
      σMin ≤ minSingularValue (grid.activeJacobian x)
  /-- Radius `R₀` dominates `σMin / M_curv`. -/
  delta_le_R₀ : σMin / M_curv ≤ R₀

theorem MainAssumption.toGeneralLICQAssumption {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (h : grid.MainAssumption xStar R₀ σMin) :
    grid.GeneralLICQAssumption xStar R₀ σMin grid.curvatureBound where
  xStar_feasible := h.xStar_feasible
  xStar_localMin := h.xStar_localMin
  R₀_pos := h.R₀_pos
  σMin_pos := h.σMin_pos
  M_pos := h.curvatureBound_pos
  licq_bound := h.licq_bound
  delta_le_R₀ := by simpa [reachScale_def] using h.reachScale_le_R₀

end AssumptionSetup

end ACOPFGrid

end Papers.arxiv_2609_30173

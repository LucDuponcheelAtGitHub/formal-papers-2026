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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Papers.arxiv_2609_30173.Formulation

/-!
# Topological Obstruction on Disconnected Feasible Sets and Elastic Contractibility

Topological properties of the exact AC-OPF feasible set and its elastic relaxation for
`arXiv:2609.30173v2`, proved under standard Lean axioms:

1. **Continuity and closedness of AC-OPF constraints**: continuity of bus-angle extraction,
   pairwise and branch active/reactive power flows, nodal active/reactive injections, lifted and
   unlifted equality/inequality constraint functions, and closedness of the exact and elastic
   feasible sets (`feasibleSet`, `unliftedProgram.feasibleSet`, `elasticFeasibleSet`, and
   `unliftedElasticFeasibleSet`).
2. **Topological obstruction for continuous surrogates**: any continuous surrogate on a connected
   parameter space taking values in the feasible set maps all inputs into a single connected
   component, precluding continuous feasible surrogates across distinct connected components.
3. **Contractibility of the elastic feasible set**: explicit ambient slack-shift homeomorphism
   mapping the elastic feasible set onto the convex nonnegative slack cone, establishing that
   both the lifted and unlifted elastic feasible sets are contractible, path-connected, and
   simply connected.

## Main declarations

- `Papers.arxiv_2609_30173.continuous_posPart`, `continuous_busAngle`,
  `continuous_unliftedBusAngle`
- `Papers.arxiv_2609_30173.ACOPFGrid.continuous_pairActiveFlow`, `continuous_pairReactiveFlow`,
  `continuous_branchActiveFlow`, `continuous_branchReactiveFlow`,
  `continuous_nodalActiveInjection`, `continuous_nodalReactiveInjection`,
  `continuous_tildeG`, `continuous_tildeH`, `continuous_unliftedG`, `continuous_unliftedH`,
  `continuous_liftState`, `continuous_totalViolation`
- `Papers.arxiv_2609_30173.ACOPFGrid.isClosed_feasibleSet`, `isClosed_unliftedFeasibleSet`,
  `isClosed_elasticFeasibleSet`, `isClosed_unliftedElasticFeasibleSet`
- `Papers.arxiv_2609_30173.ACOPFGrid.continuous_surrogate_same_connectedComponent`,
  `no_continuous_feasible_surrogate_across_components`,
  `continuousOn_surrogate_same_connectedComponent`,
  `no_continuousOn_feasible_surrogate_across_components`,
  `continuous_unlifted_surrogate_same_connectedComponent`,
  `no_continuous_unlifted_feasible_surrogate_across_components`
- `Papers.arxiv_2609_30173.nonnegSlackCone`, `convex_nonnegSlackCone`,
  `contractibleSpace_nonnegSlackCone`, `ACOPFGrid.slackShiftHomeomorph`,
  `ACOPFGrid.elasticFeasibleHomeomorphCone`
- `Papers.arxiv_2609_30173.ACOPFGrid.contractibleSpace_elasticFeasibleSet`,
  `pathConnectedSpace_elasticFeasibleSet`, `simplyConnectedSpace_elasticFeasibleSet`,
  `isPathConnected_elasticFeasibleSet`, `isSimplyConnected_elasticFeasibleSet`
- `Papers.arxiv_2609_30173.unliftedNonnegSlackCone`,
  `ACOPFGrid.unliftedSlackShiftHomeomorph`, `ACOPFGrid.unliftedElasticFeasibleHomeomorphCone`,
  `ACOPFGrid.contractibleSpace_unliftedElasticFeasibleSet`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- `\label{sec:formulation}`,
  `\label{sec:theoretical}`: continuity and closedness of AC-OPF and elastic feasible sets, and
  connected-component obstruction for continuous surrogates
  (`continuous_surrogate_same_connectedComponent`,
  `no_continuous_feasible_surrogate_across_components`).
- `\label{lem:elastic-connected}`, `\label{eq:Phi-inv}`:
  `nonnegSlackCone`, `slackShiftHomeomorph`, `mem_elasticFeasibleSet_iff_slackShift_mem_cone`,
  `elasticFeasibleHomeomorphCone`, `contractibleSpace_elasticFeasibleSet`,
  `pathConnectedSpace_elasticFeasibleSet`, `simplyConnectedSpace_elasticFeasibleSet`,
  `isPathConnected_elasticFeasibleSet`, `isSimplyConnected_elasticFeasibleSet`, and unlifted
  counterparts for `\label{eq:AC-OPF-elastic}`.

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open Optimization
open scoped BigOperators

/-! ### 1. Continuity and Closedness of AC-OPF Constraints -/

/-- Continuity of the scalar positive-part function `posPart t = max(t, 0)`. -/
theorem continuous_posPart : Continuous posPart := by
  have h : posPart = fun t : ℝ ↦ max t 0 := funext posPart_def
  rw [h]
  exact continuous_id.max continuous_const

private lemma continuous_liftedCoord {n_b n_g n_ℓ : ℕ} (v : LiftedVar n_b n_g n_ℓ) :
    Continuous (fun x : LiftedState n_b n_g n_ℓ ↦ x v) :=
  PiLp.continuous_apply 2 _ v

private lemma continuous_unliftedCoord {n_b n_g : ℕ} (v : UnliftedVar n_b n_g) :
    Continuous (fun u : UnliftedState n_b n_g ↦ u v) :=
  PiLp.continuous_apply 2 _ v

/-- Continuity of the `i`-th bus voltage angle extracted from a lifted state vector. -/
theorem continuous_busAngle {n_b n_g n_ℓ : ℕ} (i : Fin (n_b + 1)) :
    Continuous (fun x : LiftedState n_b n_g n_ℓ ↦ busAngle x i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [busAngle_zero]
    exact continuous_const
  · simp only [busAngle_succ]
    exact continuous_liftedCoord (.theta j)

/-- Continuity of the `i`-th bus voltage angle extracted from an unlifted state vector. -/
theorem continuous_unliftedBusAngle {n_b n_g : ℕ} (i : Fin (n_b + 1)) :
    Continuous (fun u : UnliftedState n_b n_g ↦ unliftedBusAngle u i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [unliftedBusAngle_zero]
    exact continuous_const
  · simp only [unliftedBusAngle_succ]
    exact continuous_unliftedCoord (.theta j)

namespace ACOPFGrid

section ContinuityAndClosedness
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Continuity of the pairwise active power flow term `pairActiveFlow v θ i k` in `(v, θ)`. -/
theorem continuous_pairActiveFlow (i k : Fin (n_b + 1)) :
    Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.pairActiveFlow p.1 p.2 i k) := by
  have h : (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.pairActiveFlow p.1 p.2 i k) =
      fun p ↦ p.1 i * p.1 k *
        (grid.G i k * Real.cos (p.2 i - p.2 k) + grid.B i k * Real.sin (p.2 i - p.2 k)) := by
    ext p
    exact grid.pairActiveFlow_def p.1 p.2 i k
  rw [h]
  have hvi : Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hvk : Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦ p.1 k) :=
    (continuous_apply k).comp continuous_fst
  have hθ : Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦ p.2 i - p.2 k) :=
    ((continuous_apply i).comp continuous_snd).sub ((continuous_apply k).comp continuous_snd)
  exact (hvi.mul hvk).mul
    ((continuous_const.mul (Real.continuous_cos.comp hθ)).add
      (continuous_const.mul (Real.continuous_sin.comp hθ)))

/-- Continuity of the pairwise reactive power flow term `pairReactiveFlow v θ i k` in `(v, θ)`. -/
theorem continuous_pairReactiveFlow (i k : Fin (n_b + 1)) :
    Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.pairReactiveFlow p.1 p.2 i k) := by
  have h : (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.pairReactiveFlow p.1 p.2 i k) =
      fun p ↦ p.1 i * p.1 k *
        (grid.G i k * Real.sin (p.2 i - p.2 k) - grid.B i k * Real.cos (p.2 i - p.2 k)) := by
    ext p
    exact grid.pairReactiveFlow_def p.1 p.2 i k
  rw [h]
  have hvi : Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hvk : Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦ p.1 k) :=
    (continuous_apply k).comp continuous_fst
  have hθ : Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦ p.2 i - p.2 k) :=
    ((continuous_apply i).comp continuous_snd).sub ((continuous_apply k).comp continuous_snd)
  exact (hvi.mul hvk).mul
    ((continuous_const.mul (Real.continuous_sin.comp hθ)).sub
      (continuous_const.mul (Real.continuous_cos.comp hθ)))

/-- Continuity of the active power flow `branchActiveFlow v θ ℓ` on branch `ℓ` in `(v, θ)`. -/
theorem continuous_branchActiveFlow (ℓ : Fin n_ℓ) :
    Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.branchActiveFlow p.1 p.2 ℓ) := by
  have h : (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.branchActiveFlow p.1 p.2 ℓ) =
      fun p ↦ grid.pairActiveFlow p.1 p.2 (grid.branchSrc ℓ) (grid.branchDst ℓ) := by
    ext p
    exact grid.branchActiveFlow_def p.1 p.2 ℓ
  rw [h]
  exact grid.continuous_pairActiveFlow (grid.branchSrc ℓ) (grid.branchDst ℓ)

/-- Continuity of the reactive power flow `branchReactiveFlow v θ ℓ` on branch `ℓ` in `(v, θ)`. -/
theorem continuous_branchReactiveFlow (ℓ : Fin n_ℓ) :
    Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.branchReactiveFlow p.1 p.2 ℓ) := by
  have h : (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.branchReactiveFlow p.1 p.2 ℓ) =
      fun p ↦ grid.pairReactiveFlow p.1 p.2 (grid.branchSrc ℓ) (grid.branchDst ℓ) := by
    ext p
    exact grid.branchReactiveFlow_def p.1 p.2 ℓ
  rw [h]
  exact grid.continuous_pairReactiveFlow (grid.branchSrc ℓ) (grid.branchDst ℓ)

/-- Continuity of the nodal active power injection `nodalActiveInjection v θ i` in `(v, θ)`. -/
theorem continuous_nodalActiveInjection (i : Fin (n_b + 1)) :
    Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.nodalActiveInjection p.1 p.2 i) := by
  have h : (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.nodalActiveInjection p.1 p.2 i) =
      fun p ↦ ∑ k : Fin (n_b + 1), grid.pairActiveFlow p.1 p.2 i k := by
    ext p
    exact grid.nodalActiveInjection_def p.1 p.2 i
  rw [h]
  exact continuous_finsetSum _ fun k _ ↦ grid.continuous_pairActiveFlow i k

/-- Continuity of the nodal reactive power injection `nodalReactiveInjection v θ i` in `(v, θ)`. -/
theorem continuous_nodalReactiveInjection (i : Fin (n_b + 1)) :
    Continuous (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.nodalReactiveInjection p.1 p.2 i) := by
  have h : (fun p : (Fin (n_b + 1) → ℝ) × (Fin (n_b + 1) → ℝ) ↦
      grid.nodalReactiveInjection p.1 p.2 i) =
      fun p ↦ ∑ k : Fin (n_b + 1), grid.pairReactiveFlow p.1 p.2 i k := by
    ext p
    exact grid.nodalReactiveInjection_def p.1 p.2 i
  rw [h]
  exact continuous_finsetSum _ fun k _ ↦ grid.continuous_pairReactiveFlow i k

/-- Continuity of total generation dispatch `busGenSum` injected at bus `i`. -/
theorem continuous_busGenSum (i : Fin (n_b + 1)) :
    Continuous (fun genVal : Fin n_g → ℝ ↦ grid.busGenSum genVal i) := by
  have h : (fun genVal : Fin n_g → ℝ ↦ grid.busGenSum genVal i) =
      fun genVal ↦ ∑ g : Fin n_g, if grid.genBus g = i then genVal g else 0 := by
    ext genVal
    exact grid.busGenSum_def genVal i
  rw [h]
  refine continuous_finsetSum _ fun g _ ↦ ?_
  by_cases hg : grid.genBus g = i
  · simp only [hg, ↓reduceIte]
    exact continuous_apply g
  · simp only [hg, ↓reduceIte]
    exact continuous_const

private lemma continuous_liftedVoltAngles :
    Continuous (fun x : LiftedState n_b n_g n_ℓ ↦ ((fun m ↦ x (.v m)), busAngle x)) :=
  (continuous_pi fun m ↦ continuous_liftedCoord (.v m)).prodMk
    (continuous_pi continuous_busAngle)

private lemma continuous_unliftedVoltAngles :
    Continuous (fun u : UnliftedState n_b n_g ↦ ((fun m ↦ u (.v m)), unliftedBusAngle u)) :=
  (continuous_pi fun m ↦ continuous_unliftedCoord (.v m)).prodMk
    (continuous_pi continuous_unliftedBusAngle)

/-- Continuity of each lifted equality constraint function `tildeG j`. -/
theorem continuous_tildeG (j : EqConIdx n_b n_ℓ) : Continuous (grid.tildeG j) := by
  cases j with
  | pFlowDef ℓ =>
      rw [funext (grid.tildeG_pFlowDef ℓ)]
      exact (continuous_liftedCoord (.pFlow ℓ)).sub
        ((grid.continuous_branchActiveFlow ℓ).comp continuous_liftedVoltAngles)
  | qFlowDef ℓ =>
      rw [funext (grid.tildeG_qFlowDef ℓ)]
      exact (continuous_liftedCoord (.qFlow ℓ)).sub
        ((grid.continuous_branchReactiveFlow ℓ).comp continuous_liftedVoltAngles)
  | pBalance i =>
      rw [funext (grid.tildeG_pBalance i)]
      have hgen : Continuous (fun x : LiftedState n_b n_g n_ℓ ↦
          grid.busGenSum (fun g ↦ x (.pGen g)) i) :=
        (grid.continuous_busGenSum i).comp
          (continuous_pi fun g ↦ continuous_liftedCoord (.pGen g))
      exact (hgen.sub continuous_const).sub
        ((grid.continuous_nodalActiveInjection i).comp continuous_liftedVoltAngles)
  | qBalance i =>
      rw [funext (grid.tildeG_qBalance i)]
      have hgen : Continuous (fun x : LiftedState n_b n_g n_ℓ ↦
          grid.busGenSum (fun g ↦ x (.qGen g)) i) :=
        (grid.continuous_busGenSum i).comp
          (continuous_pi fun g ↦ continuous_liftedCoord (.qGen g))
      exact (hgen.sub continuous_const).sub
        ((grid.continuous_nodalReactiveInjection i).comp continuous_liftedVoltAngles)

/-- Continuity of each lifted inequality constraint function `tildeH k`. -/
theorem continuous_tildeH (k : IneqConIdx n_b n_g n_ℓ) : Continuous (grid.tildeH k) := by
  cases k with
  | pGenLower g =>
      rw [funext (grid.tildeH_pGenLower g)]
      exact continuous_const.sub (continuous_liftedCoord (.pGen g))
  | pGenUpper g =>
      rw [funext (grid.tildeH_pGenUpper g)]
      exact (continuous_liftedCoord (.pGen g)).sub continuous_const
  | qGenLower g =>
      rw [funext (grid.tildeH_qGenLower g)]
      exact continuous_const.sub (continuous_liftedCoord (.qGen g))
  | qGenUpper g =>
      rw [funext (grid.tildeH_qGenUpper g)]
      exact (continuous_liftedCoord (.qGen g)).sub continuous_const
  | vLower i =>
      rw [funext (grid.tildeH_vLower i)]
      exact continuous_const.sub (continuous_liftedCoord (.v i))
  | vUpper i =>
      rw [funext (grid.tildeH_vUpper i)]
      exact (continuous_liftedCoord (.v i)).sub continuous_const
  | branchApparent ℓ =>
      rw [funext (grid.tildeH_branchApparent ℓ)]
      exact (((continuous_liftedCoord (.pFlow ℓ)).pow 2).add
        ((continuous_liftedCoord (.qFlow ℓ)).pow 2)).sub continuous_const

/-- Continuity of each unlifted equality constraint function `unliftedG j`. -/
theorem continuous_unliftedG (j : UnliftedEqIdx n_b) : Continuous (grid.unliftedG j) := by
  cases j with
  | pBalance i =>
      rw [funext (grid.unliftedG_pBalance i)]
      have hgen : Continuous (fun u : UnliftedState n_b n_g ↦
          grid.busGenSum (fun g ↦ u (.pGen g)) i) :=
        (grid.continuous_busGenSum i).comp
          (continuous_pi fun g ↦ continuous_unliftedCoord (.pGen g))
      exact (hgen.sub continuous_const).sub
        ((grid.continuous_nodalActiveInjection i).comp continuous_unliftedVoltAngles)
  | qBalance i =>
      rw [funext (grid.unliftedG_qBalance i)]
      have hgen : Continuous (fun u : UnliftedState n_b n_g ↦
          grid.busGenSum (fun g ↦ u (.qGen g)) i) :=
        (grid.continuous_busGenSum i).comp
          (continuous_pi fun g ↦ continuous_unliftedCoord (.qGen g))
      exact (hgen.sub continuous_const).sub
        ((grid.continuous_nodalReactiveInjection i).comp continuous_unliftedVoltAngles)

/-- Continuity of each unlifted inequality constraint function `unliftedH k`. -/
theorem continuous_unliftedH (k : IneqConIdx n_b n_g n_ℓ) : Continuous (grid.unliftedH k) := by
  cases k with
  | pGenLower g =>
      rw [funext (grid.unliftedH_pGenLower g)]
      exact continuous_const.sub (continuous_unliftedCoord (.pGen g))
  | pGenUpper g =>
      rw [funext (grid.unliftedH_pGenUpper g)]
      exact (continuous_unliftedCoord (.pGen g)).sub continuous_const
  | qGenLower g =>
      rw [funext (grid.unliftedH_qGenLower g)]
      exact continuous_const.sub (continuous_unliftedCoord (.qGen g))
  | qGenUpper g =>
      rw [funext (grid.unliftedH_qGenUpper g)]
      exact (continuous_unliftedCoord (.qGen g)).sub continuous_const
  | vLower i =>
      rw [funext (grid.unliftedH_vLower i)]
      exact continuous_const.sub (continuous_unliftedCoord (.v i))
  | vUpper i =>
      rw [funext (grid.unliftedH_vUpper i)]
      exact (continuous_unliftedCoord (.v i)).sub continuous_const
  | branchApparent ℓ =>
      rw [funext (grid.unliftedH_branchApparent ℓ)]
      have hp : Continuous (fun u : UnliftedState n_b n_g ↦
          grid.branchActiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ) :=
        (grid.continuous_branchActiveFlow ℓ).comp continuous_unliftedVoltAngles
      have hq : Continuous (fun u : UnliftedState n_b n_g ↦
          grid.branchReactiveFlow (fun m ↦ u (.v m)) (unliftedBusAngle u) ℓ) :=
        (grid.continuous_branchReactiveFlow ℓ).comp continuous_unliftedVoltAngles
      exact ((hp.pow 2).add (hq.pow 2)).sub continuous_const

/-- Continuity of the state-lifting map `liftState` from unlifted to lifted states. -/
theorem continuous_liftState :
    Continuous (grid.liftState : UnliftedState n_b n_g → LiftedState n_b n_g n_ℓ) := by
  have h : (grid.liftState : UnliftedState n_b n_g → LiftedState n_b n_g n_ℓ) =
      fun u ↦ WithLp.toLp 2 (fun v ↦ grid.liftState u v) := by
    ext u v
    rfl
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun v ↦ ?_)
  cases v with
  | v i =>
      simp only [liftState_v]
      exact continuous_unliftedCoord (.v i)
  | theta i =>
      simp only [liftState_theta]
      exact continuous_unliftedCoord (.theta i)
  | pGen g =>
      simp only [liftState_pGen]
      exact continuous_unliftedCoord (.pGen g)
  | qGen g =>
      simp only [liftState_qGen]
      exact continuous_unliftedCoord (.qGen g)
  | pFlow ℓ =>
      simp only [liftState_pFlow]
      exact (grid.continuous_branchActiveFlow ℓ).comp continuous_unliftedVoltAngles
  | qFlow ℓ =>
      simp only [liftState_qFlow]
      exact (grid.continuous_branchReactiveFlow ℓ).comp continuous_unliftedVoltAngles

/-- Continuity of the total constraint violation `totalViolation` on lifted states. -/
theorem continuous_totalViolation : Continuous grid.totalViolation := by
  rw [funext grid.totalViolation_def]
  exact (continuous_finsetSum _ fun j _ ↦ (grid.continuous_tildeG j).abs).add
    (continuous_finsetSum _ fun k _ ↦ continuous_posPart.comp (grid.continuous_tildeH k))

@[simp]
theorem mem_unliftedElasticFeasibleSet_iff {z : UnliftedElasticState n_b n_g n_ℓ} :
    z ∈ grid.unliftedElasticFeasibleSet ↔
      (∀ j : UnliftedEqIdx n_b, |grid.unliftedG j z.1| ≤ z.2.1 j) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, posPart (grid.unliftedH k z.1) ≤ z.2.2 k) := by
  rw [grid.unliftedElasticFeasibleSet_def]
  rfl

/-- The exact lifted AC-OPF feasible set `feasibleSet` is closed. -/
theorem isClosed_feasibleSet : IsClosed grid.feasibleSet := by
  have h : grid.feasibleSet =
      (⋂ j : EqConIdx n_b n_ℓ, {x | grid.tildeG j x = 0}) ∩
      (⋂ k : IneqConIdx n_b n_g n_ℓ, {x | grid.tildeH k x ≤ 0}) := by
    ext x
    simp
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_eq (grid.continuous_tildeG j) continuous_const
  · exact isClosed_le (grid.continuous_tildeH k) continuous_const

/-- The exact unlifted AC-OPF feasible set `unliftedProgram.feasibleSet` is closed. -/
theorem isClosed_unliftedFeasibleSet : IsClosed grid.unliftedProgram.feasibleSet := by
  have h : grid.unliftedProgram.feasibleSet =
      (⋂ j : UnliftedEqIdx n_b, {u | grid.unliftedG j u = 0}) ∩
      (⋂ k : IneqConIdx n_b n_g n_ℓ, {u | 0 ≤ -grid.unliftedH k u}) := by
    ext u
    simp [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff]
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_eq (grid.continuous_unliftedG j) continuous_const
  · exact isClosed_le continuous_const (grid.continuous_unliftedH k).neg

/-- The lifted elastic AC-OPF feasible set `elasticFeasibleSet` is closed. -/
theorem isClosed_elasticFeasibleSet : IsClosed grid.elasticFeasibleSet := by
  have h : grid.elasticFeasibleSet =
      (⋂ j : EqConIdx n_b n_ℓ, {z : ElasticState n_b n_g n_ℓ | |grid.tildeG j z.1| ≤ z.2.1 j}) ∩
      (⋂ k : IneqConIdx n_b n_g n_ℓ,
        {z : ElasticState n_b n_g n_ℓ | posPart (grid.tildeH k z.1) ≤ z.2.2 k}) := by
    ext z
    simp
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_le (((grid.continuous_tildeG j).comp continuous_fst).abs)
      ((PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd))
  · exact isClosed_le (continuous_posPart.comp ((grid.continuous_tildeH k).comp continuous_fst))
      ((PiLp.continuous_apply 2 _ k).comp (continuous_snd.comp continuous_snd))

/-- The unlifted elastic AC-OPF feasible set `unliftedElasticFeasibleSet` is closed. -/
theorem isClosed_unliftedElasticFeasibleSet : IsClosed grid.unliftedElasticFeasibleSet := by
  have h : grid.unliftedElasticFeasibleSet =
      (⋂ j : UnliftedEqIdx n_b,
        {z : UnliftedElasticState n_b n_g n_ℓ | |grid.unliftedG j z.1| ≤ z.2.1 j}) ∩
      (⋂ k : IneqConIdx n_b n_g n_ℓ,
        {z : UnliftedElasticState n_b n_g n_ℓ | posPart (grid.unliftedH k z.1) ≤ z.2.2 k}) := by
    ext z
    simp
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_le (((grid.continuous_unliftedG j).comp continuous_fst).abs)
      ((PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd))
  · exact isClosed_le
      (continuous_posPart.comp ((grid.continuous_unliftedH k).comp continuous_fst))
      ((PiLp.continuous_apply 2 _ k).comp (continuous_snd.comp continuous_snd))

end ContinuityAndClosedness

/-! ### 2. Topological Obstruction for Continuous Surrogates on Disconnected Feasible Sets -/

section SurrogateObstruction
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Any continuous feasible surrogate on a connected space `P` maps all parameter points into the
same connected component of the lifted AC-OPF feasible set. -/
theorem continuous_surrogate_same_connectedComponent {P : Type*} [TopologicalSpace P]
    [ConnectedSpace P] {f : P → LiftedState n_b n_g n_ℓ} (hf : Continuous f)
    (hfeas : ∀ p : P, f p ∈ grid.feasibleSet) (p₁ p₂ : P) :
    f p₂ ∈ connectedComponentIn grid.feasibleSet (f p₁) := by
  exact ((isConnected_range hf).isPreconnected.subset_connectedComponentIn
    (Set.mem_range_self p₁) (Set.range_subset_iff.2 hfeas)) (Set.mem_range_self p₂)

/-- If two lifted states `x₁` and `x₂` do not lie in the same connected component of
`grid.feasibleSet`, then no continuous feasible surrogate defined on a connected space `P` can
attain both `x₁` and `x₂`. -/
theorem no_continuous_feasible_surrogate_across_components (P : Type*) [TopologicalSpace P]
    [ConnectedSpace P] {x₁ x₂ : LiftedState n_b n_g n_ℓ}
    (hsep : x₂ ∉ connectedComponentIn grid.feasibleSet x₁) :
    ¬ ∃ f : P → LiftedState n_b n_g n_ℓ,
        Continuous f ∧ (∀ p : P, f p ∈ grid.feasibleSet) ∧
        (∃ p₁ : P, f p₁ = x₁) ∧ (∃ p₂ : P, f p₂ = x₂) := by
  rintro ⟨f, hf, hfeas, ⟨p₁, rfl⟩, ⟨p₂, rfl⟩⟩
  exact hsep (grid.continuous_surrogate_same_connectedComponent hf hfeas p₁ p₂)

/-- Any continuous feasible surrogate on a connected subset `S` of parameter space `P` maps all
operating conditions in `S` into a single connected component of `grid.feasibleSet`. -/
theorem continuousOn_surrogate_same_connectedComponent {P : Type*} [TopologicalSpace P]
    {S : Set P} (hS : IsConnected S) {f : P → LiftedState n_b n_g n_ℓ} (hf : ContinuousOn f S)
    (hfeas : ∀ p ∈ S, f p ∈ grid.feasibleSet) {p₁ p₂ : P} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
    f p₂ ∈ connectedComponentIn grid.feasibleSet (f p₁) := by
  exact ((hS.image f hf).isPreconnected.subset_connectedComponentIn
    (Set.mem_image_of_mem f hp₁) (Set.image_subset_iff.2 hfeas)) (Set.mem_image_of_mem f hp₂)

/-- If two lifted states `x₁` and `x₂` do not lie in the same connected component of
`grid.feasibleSet`, then no map continuous on a connected operating-condition set `S` can stay
feasible on `S` while attaining both `x₁` and `x₂` on `S`. -/
theorem no_continuousOn_feasible_surrogate_across_components {P : Type*} [TopologicalSpace P]
    {S : Set P} (hS : IsConnected S) {x₁ x₂ : LiftedState n_b n_g n_ℓ}
    (hsep : x₂ ∉ connectedComponentIn grid.feasibleSet x₁) :
    ¬ ∃ f : P → LiftedState n_b n_g n_ℓ,
        ContinuousOn f S ∧ (∀ p ∈ S, f p ∈ grid.feasibleSet) ∧
        (∃ p₁ ∈ S, f p₁ = x₁) ∧ (∃ p₂ ∈ S, f p₂ = x₂) := by
  rintro ⟨f, hf, hfeas, ⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩⟩
  exact hsep (grid.continuousOn_surrogate_same_connectedComponent hS hf hfeas hp₁ hp₂)

/-- Any continuous feasible surrogate on a connected space `P` maps all parameter points into the
same connected component of the unlifted AC-OPF feasible set. -/
theorem continuous_unlifted_surrogate_same_connectedComponent {P : Type*} [TopologicalSpace P]
    [ConnectedSpace P] {f : P → UnliftedState n_b n_g} (hf : Continuous f)
    (hfeas : ∀ p : P, f p ∈ grid.unliftedProgram.feasibleSet) (p₁ p₂ : P) :
    f p₂ ∈ connectedComponentIn grid.unliftedProgram.feasibleSet (f p₁) := by
  exact ((isConnected_range hf).isPreconnected.subset_connectedComponentIn
    (Set.mem_range_self p₁) (Set.range_subset_iff.2 hfeas)) (Set.mem_range_self p₂)

/-- If two unlifted states `x₁` and `x₂` do not lie in the same connected component of
`grid.unliftedProgram.feasibleSet`, then no continuous feasible surrogate defined on a connected
space `P` can attain both `x₁` and `x₂`. -/
theorem no_continuous_unlifted_feasible_surrogate_across_components (P : Type*)
    [TopologicalSpace P] [ConnectedSpace P] {x₁ x₂ : UnliftedState n_b n_g}
    (hsep : x₂ ∉ connectedComponentIn grid.unliftedProgram.feasibleSet x₁) :
    ¬ ∃ f : P → UnliftedState n_b n_g,
        Continuous f ∧ (∀ p : P, f p ∈ grid.unliftedProgram.feasibleSet) ∧
        (∃ p₁ : P, f p₁ = x₁) ∧ (∃ p₂ : P, f p₂ = x₂) := by
  rintro ⟨f, hf, hfeas, ⟨p₁, rfl⟩, ⟨p₂, rfl⟩⟩
  exact hsep (grid.continuous_unlifted_surrogate_same_connectedComponent hf hfeas p₁ p₂)

end SurrogateObstruction

end ACOPFGrid

/-! ### 3. Contractibility of the Lifted and Unlifted Elastic Feasible Sets -/

private lemma convex_slackOrthant {X ιEq ιIneq : Type*} [AddCommMonoid X] [Module ℝ X] :
    Convex ℝ {w : X × EuclideanSpace ℝ ιEq × EuclideanSpace ℝ ιIneq |
      (∀ j : ιEq, 0 ≤ w.2.1 j) ∧ (∀ k : ιIneq, 0 ≤ w.2.2 k)} := by
  rintro w₁ ⟨hG₁, hH₁⟩ w₂ ⟨hG₂, hH₂⟩ a b ha hb _
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hG₁ j)) (mul_nonneg hb (hG₂ j))
  · simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hH₁ k)) (mul_nonneg hb (hH₂ k))

private noncomputable def epigraphShiftHomeomorph {X ιEq ιIneq : Type*} [TopologicalSpace X]
    (gRes : ιEq → X → ℝ) (hg : ∀ j : ιEq, Continuous (gRes j))
    (hRes : ιIneq → X → ℝ) (hh : ∀ k : ιIneq, Continuous (hRes k)) :
    (X × EuclideanSpace ℝ ιEq × EuclideanSpace ℝ ιIneq) ≃ₜ
      (X × EuclideanSpace ℝ ιEq × EuclideanSpace ℝ ιIneq) where
  toFun z := (z.1, WithLp.toLp 2 (fun j ↦ z.2.1 j - gRes j z.1),
    WithLp.toLp 2 (fun k ↦ z.2.2 k - hRes k z.1))
  invFun w := (w.1, WithLp.toLp 2 (fun j ↦ w.2.1 j + gRes j w.1),
    WithLp.toLp 2 (fun k ↦ w.2.2 k + hRes k w.1))
  left_inv := by
    rintro ⟨x, sG, sH⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext j
      simp
    · ext k
      simp
  right_inv := by
    rintro ⟨x, uG, uH⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext j
      simp
    · ext k
      simp
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ ?_)
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      exact ((PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)).sub
        ((hg j).comp continuous_fst)
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
      exact ((PiLp.continuous_apply 2 _ k).comp (continuous_snd.comp continuous_snd)).sub
        ((hh k).comp continuous_fst)
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ ?_)
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      exact ((PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)).add
        ((hg j).comp continuous_fst)
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
      exact ((PiLp.continuous_apply 2 _ k).comp (continuous_snd.comp continuous_snd)).add
        ((hh k).comp continuous_fst)

/-- Convex nonnegative slack cone `ℝ^N × ℝ_{≥ 0}^{n_e} × ℝ_{≥ 0}^{n_i}` inside the lifted elastic
state space. -/
def nonnegSlackCone (n_b n_g n_ℓ : ℕ) : Set (ElasticState n_b n_g n_ℓ) :=
  {w | (∀ j : EqConIdx n_b n_ℓ, 0 ≤ w.2.1 j) ∧
       (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ w.2.2 k)}

/-- Definitional unfolding of `nonnegSlackCone`. -/
theorem nonnegSlackCone_def (n_b n_g n_ℓ : ℕ) :
    nonnegSlackCone n_b n_g n_ℓ =
      {w | (∀ j : EqConIdx n_b n_ℓ, 0 ≤ w.2.1 j) ∧
           (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ w.2.2 k)} := by rfl

@[simp]
theorem mem_nonnegSlackCone_iff {n_b n_g n_ℓ : ℕ} {w : ElasticState n_b n_g n_ℓ} :
    w ∈ nonnegSlackCone n_b n_g n_ℓ ↔
      (∀ j : EqConIdx n_b n_ℓ, 0 ≤ w.2.1 j) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ w.2.2 k) := by rfl

/-- The lifted nonnegative slack cone is convex over `ℝ`. -/
theorem convex_nonnegSlackCone (n_b n_g n_ℓ : ℕ) : Convex ℝ (nonnegSlackCone n_b n_g n_ℓ) := by
  exact convex_slackOrthant

/-- The lifted nonnegative slack cone is nonempty (containing the origin). -/
theorem nonempty_nonnegSlackCone (n_b n_g n_ℓ : ℕ) :
    (nonnegSlackCone n_b n_g n_ℓ).Nonempty := by
  exact ⟨0, by simp⟩

/-- The lifted nonnegative slack cone is a contractible space. -/
theorem contractibleSpace_nonnegSlackCone (n_b n_g n_ℓ : ℕ) :
    ContractibleSpace (nonnegSlackCone n_b n_g n_ℓ) := by
  exact (convex_nonnegSlackCone n_b n_g n_ℓ).contractibleSpace
    (nonempty_nonnegSlackCone n_b n_g n_ℓ)

/-- Contractibility typeclass instance for the lifted nonnegative slack cone. -/
instance instContractibleSpaceNonnegSlackCone (n_b n_g n_ℓ : ℕ) :
    ContractibleSpace (nonnegSlackCone n_b n_g n_ℓ) :=
  contractibleSpace_nonnegSlackCone n_b n_g n_ℓ

/-- Convex nonnegative slack cone inside the unlifted elastic state space. -/
def unliftedNonnegSlackCone (n_b n_g n_ℓ : ℕ) : Set (UnliftedElasticState n_b n_g n_ℓ) :=
  {w | (∀ j : UnliftedEqIdx n_b, 0 ≤ w.2.1 j) ∧
       (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ w.2.2 k)}

/-- Definitional unfolding of `unliftedNonnegSlackCone`. -/
theorem unliftedNonnegSlackCone_def (n_b n_g n_ℓ : ℕ) :
    unliftedNonnegSlackCone n_b n_g n_ℓ =
      {w | (∀ j : UnliftedEqIdx n_b, 0 ≤ w.2.1 j) ∧
           (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ w.2.2 k)} := by rfl

@[simp]
theorem mem_unliftedNonnegSlackCone_iff {n_b n_g n_ℓ : ℕ}
    {w : UnliftedElasticState n_b n_g n_ℓ} :
    w ∈ unliftedNonnegSlackCone n_b n_g n_ℓ ↔
      (∀ j : UnliftedEqIdx n_b, 0 ≤ w.2.1 j) ∧
      (∀ k : IneqConIdx n_b n_g n_ℓ, 0 ≤ w.2.2 k) := by rfl

/-- The unlifted nonnegative slack cone is convex over `ℝ`. -/
theorem convex_unliftedNonnegSlackCone (n_b n_g n_ℓ : ℕ) :
    Convex ℝ (unliftedNonnegSlackCone n_b n_g n_ℓ) := by
  exact convex_slackOrthant

/-- The unlifted nonnegative slack cone is nonempty (containing the origin). -/
theorem nonempty_unliftedNonnegSlackCone (n_b n_g n_ℓ : ℕ) :
    (unliftedNonnegSlackCone n_b n_g n_ℓ).Nonempty := by
  exact ⟨0, by simp⟩

/-- The unlifted nonnegative slack cone is a contractible space. -/
theorem contractibleSpace_unliftedNonnegSlackCone (n_b n_g n_ℓ : ℕ) :
    ContractibleSpace (unliftedNonnegSlackCone n_b n_g n_ℓ) := by
  exact (convex_unliftedNonnegSlackCone n_b n_g n_ℓ).contractibleSpace
    (nonempty_unliftedNonnegSlackCone n_b n_g n_ℓ)

/-- Contractibility typeclass instance for the unlifted nonnegative slack cone. -/
instance instContractibleSpaceUnliftedNonnegSlackCone (n_b n_g n_ℓ : ℕ) :
    ContractibleSpace (unliftedNonnegSlackCone n_b n_g n_ℓ) :=
  contractibleSpace_unliftedNonnegSlackCone n_b n_g n_ℓ

namespace ACOPFGrid

section ElasticContractibility
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Ambient homeomorphism `Φ` of `ElasticState` subtracting `|g̃(x)|` and `[h̃(x)]_+` from the
equality and inequality slack vectors. -/
noncomputable def slackShiftHomeomorph :
    ElasticState n_b n_g n_ℓ ≃ₜ ElasticState n_b n_g n_ℓ :=
  epigraphShiftHomeomorph
    (fun j x ↦ |grid.tildeG j x|) (fun j ↦ (grid.continuous_tildeG j).abs)
    (fun k x ↦ posPart (grid.tildeH k x))
    (fun k ↦ continuous_posPart.comp (grid.continuous_tildeH k))

@[simp]
theorem slackShiftHomeomorph_apply (z : ElasticState n_b n_g n_ℓ) :
    grid.slackShiftHomeomorph z =
      (z.1, WithLp.toLp 2 (fun j ↦ z.2.1 j - |grid.tildeG j z.1|),
        WithLp.toLp 2 (fun k ↦ z.2.2 k - posPart (grid.tildeH k z.1))) := by rfl

@[simp]
theorem slackShiftHomeomorph_symm_apply (w : ElasticState n_b n_g n_ℓ) :
    grid.slackShiftHomeomorph.symm w =
      (w.1, WithLp.toLp 2 (fun j ↦ w.2.1 j + |grid.tildeG j w.1|),
        WithLp.toLp 2 (fun k ↦ w.2.2 k + posPart (grid.tildeH k w.1))) := by rfl

/-- A lifted elastic state belongs to `elasticFeasibleSet` if and only if its image under
`slackShiftHomeomorph` belongs to `nonnegSlackCone`. -/
theorem mem_elasticFeasibleSet_iff_slackShift_mem_cone {z : ElasticState n_b n_g n_ℓ} :
    z ∈ grid.elasticFeasibleSet ↔
      grid.slackShiftHomeomorph z ∈ nonnegSlackCone n_b n_g n_ℓ := by
  rw [grid.mem_elasticFeasibleSet_iff, mem_nonnegSlackCone_iff]
  simp only [slackShiftHomeomorph_apply, PiLp.toLp_apply, sub_nonneg]

/-- The ambient homeomorphism `slackShiftHomeomorph` maps `elasticFeasibleSet` onto
`nonnegSlackCone`. -/
theorem image_slackShiftHomeomorph_elasticFeasibleSet :
    grid.slackShiftHomeomorph '' grid.elasticFeasibleSet = nonnegSlackCone n_b n_g n_ℓ := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact grid.mem_elasticFeasibleSet_iff_slackShift_mem_cone.1 hz
  · intro hw
    refine ⟨grid.slackShiftHomeomorph.symm w, ?_, grid.slackShiftHomeomorph.apply_symm_apply w⟩
    rw [grid.mem_elasticFeasibleSet_iff_slackShift_mem_cone,
      grid.slackShiftHomeomorph.apply_symm_apply]
    exact hw

/-- Restricted homeomorphism identifying the lifted elastic feasible set `Ω` with the convex
nonnegative slack cone `nonnegSlackCone`. -/
noncomputable def elasticFeasibleHomeomorphCone :
    grid.elasticFeasibleSet ≃ₜ nonnegSlackCone n_b n_g n_ℓ where
  toFun z := ⟨grid.slackShiftHomeomorph z.1,
    grid.mem_elasticFeasibleSet_iff_slackShift_mem_cone.1 z.2⟩
  invFun w := ⟨grid.slackShiftHomeomorph.symm w.1, by
    rw [grid.mem_elasticFeasibleSet_iff_slackShift_mem_cone,
      grid.slackShiftHomeomorph.apply_symm_apply]
    exact w.2⟩
  left_inv z := Subtype.ext (grid.slackShiftHomeomorph.symm_apply_apply z.1)
  right_inv w := Subtype.ext (grid.slackShiftHomeomorph.apply_symm_apply w.1)
  continuous_toFun :=
    (grid.slackShiftHomeomorph.continuous.comp continuous_subtype_val).subtype_mk fun z ↦
      grid.mem_elasticFeasibleSet_iff_slackShift_mem_cone.1 z.2
  continuous_invFun :=
    (grid.slackShiftHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ by
      dsimp only [Function.comp_apply]
      rw [grid.mem_elasticFeasibleSet_iff_slackShift_mem_cone,
        grid.slackShiftHomeomorph.apply_symm_apply]
      exact w.2

@[simp]
theorem elasticFeasibleHomeomorphCone_coe (z : grid.elasticFeasibleSet) :
    (grid.elasticFeasibleHomeomorphCone z : ElasticState n_b n_g n_ℓ) =
      grid.slackShiftHomeomorph z.1 := by rfl

@[simp]
theorem elasticFeasibleHomeomorphCone_symm_coe (w : nonnegSlackCone n_b n_g n_ℓ) :
    (grid.elasticFeasibleHomeomorphCone.symm w : ElasticState n_b n_g n_ℓ) =
      grid.slackShiftHomeomorph.symm w.1 := by rfl

/-- The lifted elastic feasible set `Ω` is a contractible topological space. -/
theorem contractibleSpace_elasticFeasibleSet :
    ContractibleSpace grid.elasticFeasibleSet := by
  exact grid.elasticFeasibleHomeomorphCone.contractibleSpace

/-- Contractibility typeclass instance on the lifted elastic feasible set `Ω`. -/
instance instContractibleSpaceElasticFeasibleSet :
    ContractibleSpace grid.elasticFeasibleSet :=
  grid.contractibleSpace_elasticFeasibleSet

/-- The lifted elastic feasible set `Ω` is path-connected as a subspace. -/
theorem pathConnectedSpace_elasticFeasibleSet :
    PathConnectedSpace grid.elasticFeasibleSet := by
  infer_instance

/-- The lifted elastic feasible set `Ω` is simply connected as a subspace. -/
theorem simplyConnectedSpace_elasticFeasibleSet :
    SimplyConnectedSpace grid.elasticFeasibleSet := by
  infer_instance

/-- The lifted elastic feasible set `Ω` is a simply connected subset of `ElasticState`. -/
theorem isSimplyConnected_elasticFeasibleSet :
    IsSimplyConnected grid.elasticFeasibleSet := by
  exact grid.simplyConnectedSpace_elasticFeasibleSet

/-- The lifted elastic feasible set `Ω` is a path-connected subset of `ElasticState`. -/
theorem isPathConnected_elasticFeasibleSet :
    IsPathConnected grid.elasticFeasibleSet := by
  exact grid.isSimplyConnected_elasticFeasibleSet.isPathConnected

/-- Every point of the lifted elastic feasible set `Ω` has `Ω` itself as its connected component
in `Ω`, removing the disconnected-component surrogate obstruction. -/
theorem connectedComponentIn_elasticFeasibleSet_eq {z : ElasticState n_b n_g n_ℓ}
    (hz : z ∈ grid.elasticFeasibleSet) :
    connectedComponentIn grid.elasticFeasibleSet z = grid.elasticFeasibleSet := by
  exact grid.isPathConnected_elasticFeasibleSet.isConnected.isPreconnected.connectedComponentIn hz

/-- Ambient homeomorphism of `UnliftedElasticState` subtracting `|g(u)|` and `[h(u)]_+` from the
unlifted equality and inequality slack vectors. -/
noncomputable def unliftedSlackShiftHomeomorph :
    UnliftedElasticState n_b n_g n_ℓ ≃ₜ UnliftedElasticState n_b n_g n_ℓ :=
  epigraphShiftHomeomorph
    (fun j u ↦ |grid.unliftedG j u|) (fun j ↦ (grid.continuous_unliftedG j).abs)
    (fun k u ↦ posPart (grid.unliftedH k u))
    (fun k ↦ continuous_posPart.comp (grid.continuous_unliftedH k))

@[simp]
theorem unliftedSlackShiftHomeomorph_apply (z : UnliftedElasticState n_b n_g n_ℓ) :
    grid.unliftedSlackShiftHomeomorph z =
      (z.1, WithLp.toLp 2 (fun j ↦ z.2.1 j - |grid.unliftedG j z.1|),
        WithLp.toLp 2 (fun k ↦ z.2.2 k - posPart (grid.unliftedH k z.1))) := by rfl

@[simp]
theorem unliftedSlackShiftHomeomorph_symm_apply (w : UnliftedElasticState n_b n_g n_ℓ) :
    grid.unliftedSlackShiftHomeomorph.symm w =
      (w.1, WithLp.toLp 2 (fun j ↦ w.2.1 j + |grid.unliftedG j w.1|),
        WithLp.toLp 2 (fun k ↦ w.2.2 k + posPart (grid.unliftedH k w.1))) := by rfl

/-- An unlifted elastic state belongs to `unliftedElasticFeasibleSet` if and only if its image
under `unliftedSlackShiftHomeomorph` belongs to `unliftedNonnegSlackCone`. -/
theorem mem_unliftedElasticFeasibleSet_iff_slackShift_mem_cone
    {z : UnliftedElasticState n_b n_g n_ℓ} :
    z ∈ grid.unliftedElasticFeasibleSet ↔
      grid.unliftedSlackShiftHomeomorph z ∈ unliftedNonnegSlackCone n_b n_g n_ℓ := by
  rw [grid.mem_unliftedElasticFeasibleSet_iff, mem_unliftedNonnegSlackCone_iff]
  simp only [unliftedSlackShiftHomeomorph_apply, PiLp.toLp_apply, sub_nonneg]

/-- The ambient homeomorphism `unliftedSlackShiftHomeomorph` maps `unliftedElasticFeasibleSet` onto
`unliftedNonnegSlackCone`. -/
theorem image_unliftedSlackShiftHomeomorph_unliftedElasticFeasibleSet :
    grid.unliftedSlackShiftHomeomorph '' grid.unliftedElasticFeasibleSet =
      unliftedNonnegSlackCone n_b n_g n_ℓ := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact grid.mem_unliftedElasticFeasibleSet_iff_slackShift_mem_cone.1 hz
  · intro hw
    refine ⟨grid.unliftedSlackShiftHomeomorph.symm w, ?_,
      grid.unliftedSlackShiftHomeomorph.apply_symm_apply w⟩
    rw [grid.mem_unliftedElasticFeasibleSet_iff_slackShift_mem_cone,
      grid.unliftedSlackShiftHomeomorph.apply_symm_apply]
    exact hw

/-- Restricted homeomorphism identifying the unlifted elastic feasible set with the convex
nonnegative slack cone `unliftedNonnegSlackCone`. -/
noncomputable def unliftedElasticFeasibleHomeomorphCone :
    grid.unliftedElasticFeasibleSet ≃ₜ unliftedNonnegSlackCone n_b n_g n_ℓ where
  toFun z := ⟨grid.unliftedSlackShiftHomeomorph z.1,
    grid.mem_unliftedElasticFeasibleSet_iff_slackShift_mem_cone.1 z.2⟩
  invFun w := ⟨grid.unliftedSlackShiftHomeomorph.symm w.1, by
    rw [grid.mem_unliftedElasticFeasibleSet_iff_slackShift_mem_cone,
      grid.unliftedSlackShiftHomeomorph.apply_symm_apply]
    exact w.2⟩
  left_inv z := Subtype.ext (grid.unliftedSlackShiftHomeomorph.symm_apply_apply z.1)
  right_inv w := Subtype.ext (grid.unliftedSlackShiftHomeomorph.apply_symm_apply w.1)
  continuous_toFun :=
    (grid.unliftedSlackShiftHomeomorph.continuous.comp continuous_subtype_val).subtype_mk fun z ↦
      grid.mem_unliftedElasticFeasibleSet_iff_slackShift_mem_cone.1 z.2
  continuous_invFun :=
    (grid.unliftedSlackShiftHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk
      fun w ↦ by
        dsimp only [Function.comp_apply]
        rw [grid.mem_unliftedElasticFeasibleSet_iff_slackShift_mem_cone,
          grid.unliftedSlackShiftHomeomorph.apply_symm_apply]
        exact w.2

@[simp]
theorem unliftedElasticFeasibleHomeomorphCone_coe (z : grid.unliftedElasticFeasibleSet) :
    (grid.unliftedElasticFeasibleHomeomorphCone z : UnliftedElasticState n_b n_g n_ℓ) =
      grid.unliftedSlackShiftHomeomorph z.1 := by rfl

@[simp]
theorem unliftedElasticFeasibleHomeomorphCone_symm_coe
    (w : unliftedNonnegSlackCone n_b n_g n_ℓ) :
    (grid.unliftedElasticFeasibleHomeomorphCone.symm w : UnliftedElasticState n_b n_g n_ℓ) =
      grid.unliftedSlackShiftHomeomorph.symm w.1 := by rfl

/-- The unlifted elastic feasible set is a contractible topological space. -/
theorem contractibleSpace_unliftedElasticFeasibleSet :
    ContractibleSpace grid.unliftedElasticFeasibleSet := by
  exact grid.unliftedElasticFeasibleHomeomorphCone.contractibleSpace

/-- Contractibility typeclass instance on the unlifted elastic feasible set. -/
instance instContractibleSpaceUnliftedElasticFeasibleSet :
    ContractibleSpace grid.unliftedElasticFeasibleSet :=
  grid.contractibleSpace_unliftedElasticFeasibleSet

/-- The unlifted elastic feasible set is path-connected as a subspace. -/
theorem pathConnectedSpace_unliftedElasticFeasibleSet :
    PathConnectedSpace grid.unliftedElasticFeasibleSet := by
  infer_instance

/-- The unlifted elastic feasible set is simply connected as a subspace. -/
theorem simplyConnectedSpace_unliftedElasticFeasibleSet :
    SimplyConnectedSpace grid.unliftedElasticFeasibleSet := by
  infer_instance

/-- The unlifted elastic feasible set is a simply connected subset of `UnliftedElasticState`. -/
theorem isSimplyConnected_unliftedElasticFeasibleSet :
    IsSimplyConnected grid.unliftedElasticFeasibleSet := by
  exact grid.simplyConnectedSpace_unliftedElasticFeasibleSet

/-- The unlifted elastic feasible set is a path-connected subset of `UnliftedElasticState`. -/
theorem isPathConnected_unliftedElasticFeasibleSet :
    IsPathConnected grid.unliftedElasticFeasibleSet := by
  exact grid.isSimplyConnected_unliftedElasticFeasibleSet.isPathConnected

/-- Every point of the unlifted elastic feasible set has the full unlifted elastic feasible set
as its connected component. -/
theorem connectedComponentIn_unliftedElasticFeasibleSet_eq
    {z : UnliftedElasticState n_b n_g n_ℓ} (hz : z ∈ grid.unliftedElasticFeasibleSet) :
    connectedComponentIn grid.unliftedElasticFeasibleSet z =
      grid.unliftedElasticFeasibleSet := by
  exact
    grid.isPathConnected_unliftedElasticFeasibleSet.isConnected.isPreconnected.connectedComponentIn
      hz

end ElasticContractibility

end ACOPFGrid

end Papers.arxiv_2609_30173

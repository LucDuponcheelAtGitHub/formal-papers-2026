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

public import Papers.arxiv_2609_30173.Witness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Errata Counterexamples: High-Voltage Refutation and Minor Discrepancies

Compiling counterexamples on genuine `ACOPFGrid 1 2 1` and Euclidean spaces documenting five
statement discrepancies in `arXiv:2609.30173v2`:

1. **Erratum 1 (omitted `vUpperMax ≤ 2` cap)**: `erratumHighVoltageGrid` is a passive zero-shunt
   `ACOPFGrid 1 2 1` with `vMax = 2000 > 2`, `B₀₁ = B₁₀ = 10⁻⁶`, `R₀ = 100`, `σMin = 1`
   satisfying all stated hypotheses of `Assumption 1` (`MainAssumption`), yet refuting Lemma 3
   (`eq:reach-growth` with `reachScale 1`) and Theorem 1(i) (`∃! ξ ...` / unique projection).
2. **Erratum 3 (Theorem 1(iii) strict `< 2 ‖x̂₁ - x̂₂‖`)**: strict inequality fails whenever
   `x̂₁ = x̂₂` (e.g. `x̂₁ = x̂₂ = witnessXStar`), whereas `(1 - s₀ / δ)⁻¹ < 2` and the non-strict
   Lipschitz inequality hold unconditionally.
3. **Erratum 4 (`eq:merit-grad` missing factor `2`)**: `∇ ‖r‖₂²` carries factor `2`, whereas the
   printed RHS equals `∇ ((1 / 2) ‖r‖₂²)`.
4. **Erratum 5 (`eq:AC-OPF-projection` `(6)` missing `^2`)**: `(1 / 2) ‖x - x̂‖₂` differs from the
   squared projection objective `(1 / 2) ‖x - x̂‖₂²` used in the proofs.
5. **Erratum 6 (`eq:nodal-injections` `(3)` vs Appendix A.3 `(A28a)`–`(A28b)`)**: Section II `(3)`
   writes `p_i = ∑_{ℓ ∈ L_i} p_ℓ, q_i = ∑_{ℓ ∈ L_i} q_ℓ`, omitting the bus self-admittance terms
   `G_{ii} v_i^2` and `-B_{ii} v_i^2` present in Appendix A.3 `(A28)` (and opposing orientation on
   in-going branches); on `witnessGrid` at `v = (1, 1), θ = (0, 0)`, literal `(3)` gives `-1` for
   `q_0`, whereas `(A28b)` (`witnessGrid.nodalReactiveInjection v θ 0`) equals `0`.

## Main declarations

- `Papers.arxiv_2609_30173.erratumHighVoltageGrid`, `erratumHighVoltageXStar`,
  `erratumHighVoltageZeta`, `erratumHighVoltage_mainAssumption`,
  `erratumHighVoltage_refutes_lemma3_and_thm1`
- `Papers.arxiv_2609_30173.erratumThm1_iii_strict_fails_at_eq`,
  `erratumMeritGrad_missing_two`, `erratumProjectionObj_missing_sq`,
  `erratumNodalInjection_literal_eq3_ne_A28`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):
`\label{eq:nodal-injections}` (`219-221`), `\label{eq:AC-OPF-projection}` (`264-268`),
`\label{eq:merit-grad}` (`1237-1245`), `\label{assumption:main}` / `\label{eq:Mdelta}`
(`1447-1478`), `\label{thm:proj}` (`1520-1532`), `\label{lem:reach}` (`1543-1552`), and
Appendix A.3 (`2010-2017`, `2081-2082`).

## Formalization Notes

Documents Formalization Notes items 1, 3, 4, 5, and 6; see `Papers/arxiv_2609_30173/README.md`.
-/

public section

namespace Papers.arxiv_2609_30173

open Optimization VariationalAnalysis
open scoped BigOperators Gradient InnerProductSpace Matrix

private theorem fin2_cases_zero (a b : ℝ) : Fin.cases a (fun _ ↦ b) (0 : Fin 2) = a := by rfl

private theorem fin2_cases_one (a b : ℝ) : Fin.cases a (fun _ ↦ b) (1 : Fin 2) = b := by
  rw [← Fin.succ_zero_eq_one, Fin.cases_succ]

attribute [local simp] fin2_cases_zero fin2_cases_one

/-! ### 1. Erratum 1: High-Voltage Zero-Shunt Grid (`vUpperMax = 2000 > 2`) -/

section ErratumHighVoltage

/-- Zero-shunt 2-bus network with `vUpperMax = 2000 > 2` and `B₀₁ = B₁₀ = 10⁻⁶`, `B₀₀ = B₁₁ = -10⁻⁶`
satisfying `MainAssumption` (`R₀ = 100`, `σMin = 1`, `δ = 100000 / 2001 < 50 ≤ 100`) and
zero-shunt cancellation, refuting Lemma 3 and Theorem 1 when `vUpperMax ≤ 2` is omitted. -/
noncomputable def erratumHighVoltageGrid : ACOPFGrid 1 2 1 :=
  mkTwoBusGrid 0 0 (-(1 / 1000000 : ℝ)) (1 / 1000000 : ℝ) (-200) 200 (-200) 200 0 2000 200
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ p ↦ p ^ 2)

/-- Definitional unfolding of `erratumHighVoltageGrid`. -/
theorem erratumHighVoltageGrid_def :
    erratumHighVoltageGrid =
      mkTwoBusGrid 0 0 (-(1 / 1000000 : ℝ)) (1 / 1000000 : ℝ) (-200) 200 (-200) 200 0 2000 200
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ p ↦ p ^ 2) := by
  rfl

/-- Target state `xStar` on `erratumHighVoltageGrid` (`v₀ = v₁ = 1000`, `θ₁ = 0`, `q̃₀ = -1`). -/
noncomputable def erratumHighVoltageXStar : LiftedState 1 2 1 :=
  WithLp.toLp 2 fun
    | .v _ => 1000
    | .theta _ => 0
    | .pGen _ => 0
    | .qGen _ => 0
    | .pFlow _ => 0
    | .qFlow _ => -1

@[simp]
theorem erratumHighVoltageXStar_v (i : Fin 2) : erratumHighVoltageXStar (.v i) = 1000 := by rfl

@[simp]
theorem erratumHighVoltageXStar_theta (i : Fin 1) : erratumHighVoltageXStar (.theta i) = 0 := by rfl

@[simp]
theorem erratumHighVoltageXStar_pGen (g : Fin 2) : erratumHighVoltageXStar (.pGen g) = 0 := by rfl

@[simp]
theorem erratumHighVoltageXStar_qGen (g : Fin 2) : erratumHighVoltageXStar (.qGen g) = 0 := by rfl

@[simp]
theorem erratumHighVoltageXStar_pFlow (ℓ : Fin 1) : erratumHighVoltageXStar (.pFlow ℓ) = 0 := by rfl

@[simp]
theorem erratumHighVoltageXStar_qFlow (ℓ : Fin 1) : erratumHighVoltageXStar (.qFlow ℓ) = -1 := by
  rfl

/-- Competitor feasible state `ζ` on `erratumHighVoltageGrid` closer to `xHat` than `xStar`. -/
noncomputable def erratumHighVoltageZeta : LiftedState 1 2 1 :=
  WithLp.toLp 2 fun
    | .v _ => 1000
    | .theta _ => Real.pi / 2
    | .pGen g => Fin.cases (-1) (fun _ ↦ 1) g
    | .qGen _ => 1
    | .pFlow _ => -1
    | .qFlow _ => 0

@[simp]
theorem erratumHighVoltageZeta_v (i : Fin 2) : erratumHighVoltageZeta (.v i) = 1000 := by rfl

@[simp]
theorem erratumHighVoltageZeta_theta (i : Fin 1) :
    erratumHighVoltageZeta (.theta i) = Real.pi / 2 := by rfl

@[simp]
theorem erratumHighVoltageZeta_pGen (g : Fin 2) :
    erratumHighVoltageZeta (.pGen g) = Fin.cases (-1) (fun _ ↦ 1) g := by rfl

@[simp]
theorem erratumHighVoltageZeta_qGen (g : Fin 2) : erratumHighVoltageZeta (.qGen g) = 1 := by rfl

@[simp]
theorem erratumHighVoltageZeta_pFlow (ℓ : Fin 1) : erratumHighVoltageZeta (.pFlow ℓ) = -1 := by rfl

@[simp]
theorem erratumHighVoltageZeta_qFlow (ℓ : Fin 1) : erratumHighVoltageZeta (.qFlow ℓ) = 0 := by rfl

private theorem erratumHighVoltage_vUpperMax : erratumHighVoltageGrid.vUpperMax = 2000 := by
  rw [ACOPFGrid.vUpperMax_def, erratumHighVoltageGrid_def]
  simp

private theorem erratumHighVoltage_maxOffDiagAdmittanceSum :
    erratumHighVoltageGrid.maxOffDiagAdmittanceSum = 1 / 1000000 := by
  rw [ACOPFGrid.maxOffDiagAdmittanceSum_def, erratumHighVoltageGrid_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [ACOPFGrid.admittanceMag_def]
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    simp [ACOPFGrid.admittanceMag_def]

private theorem erratumHighVoltage_curvatureBound :
    erratumHighVoltageGrid.curvatureBound = 2001 / 100000 := by
  rw [ACOPFGrid.curvatureBound_def, ACOPFGrid.kappaFactor_def, erratumHighVoltage_vUpperMax,
    erratumHighVoltage_maxOffDiagAdmittanceSum]
  norm_num

private theorem erratumHighVoltage_reachScale :
    erratumHighVoltageGrid.reachScale 1 = 100000 / 2001 := by
  rw [ACOPFGrid.reachScale_def, erratumHighVoltage_curvatureBound]
  norm_num

private theorem erratumHighVoltageXStar_feasible :
    erratumHighVoltageXStar ∈ erratumHighVoltageGrid.feasibleSet := by
  rw [ACOPFGrid.mem_feasibleSet_iff, erratumHighVoltageGrid_def]
  constructor
  · intro j
    rcases j with ℓ | ℓ | i | i
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_pFlowDef, ACOPFGrid.branchActiveFlow_def,
        ACOPFGrid.pairActiveFlow_def]
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_qFlowDef, ACOPFGrid.branchReactiveFlow_def,
        ACOPFGrid.pairReactiveFlow_def]
      norm_num
    · fin_cases i <;>
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def, Fin.sum_univ_two]
    · fin_cases i <;>
        simp [ACOPFGrid.tildeG_qBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def, Fin.sum_univ_two]
  · intro k
    cases k with
    | pGenLower _ | pGenUpper _ | qGenLower _ | qGenUpper _ | vLower _ | branchApparent _ => simp
    | vUpper _ => simp; norm_num

private theorem erratumHighVoltageZeta_feasible :
    erratumHighVoltageZeta ∈ erratumHighVoltageGrid.feasibleSet := by
  rw [ACOPFGrid.mem_feasibleSet_iff, erratumHighVoltageGrid_def]
  constructor
  · intro j
    rcases j with ℓ | ℓ | i | i
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_pFlowDef, ACOPFGrid.branchActiveFlow_def,
        ACOPFGrid.pairActiveFlow_def]
      norm_num
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_qFlowDef, ACOPFGrid.branchReactiveFlow_def,
        ACOPFGrid.pairReactiveFlow_def]
    · fin_cases i <;>
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
          Fin.sum_univ_two] <;> norm_num
    · fin_cases i <;>
        simp [ACOPFGrid.tildeG_qBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
          Fin.sum_univ_two] <;> norm_num
  · intro k
    cases k with
    | pGenLower g =>
        fin_cases g
        · simp
        · simp; norm_num
    | pGenUpper g =>
        fin_cases g
        · simp; norm_num
        · simp
    | qGenLower _ => simp; norm_num
    | qGenUpper _ | vLower _ | branchApparent _ => simp
    | vUpper _ => simp; norm_num

private theorem erratumHighVoltage_ineq_inactive {x : LiftedState 1 2 1}
    (hx : x ∈ Metric.closedBall erratumHighVoltageXStar (100 : ℝ)) (k : IneqConIdx 1 2 1) :
    erratumHighVoltageGrid.tildeH k x < 0 := by
  have hdist : ‖x - erratumHighVoltageXStar‖ ≤ 100 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  cases k with
  | pGenLower g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.pGen g)).trans hdist)).1
      rw [ACOPFGrid.tildeH_pGenLower, erratumHighVoltageGrid_def, mkTwoBusGrid_pGenMin]
      rw [erratumHighVoltageXStar_pGen] at h; linarith
  | pGenUpper g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.pGen g)).trans hdist)).2
      rw [ACOPFGrid.tildeH_pGenUpper, erratumHighVoltageGrid_def, mkTwoBusGrid_pGenMax]
      rw [erratumHighVoltageXStar_pGen] at h; linarith
  | qGenLower g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.qGen g)).trans hdist)).1
      rw [ACOPFGrid.tildeH_qGenLower, erratumHighVoltageGrid_def, mkTwoBusGrid_qGenMin]
      rw [erratumHighVoltageXStar_qGen] at h; linarith
  | qGenUpper g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.qGen g)).trans hdist)).2
      rw [ACOPFGrid.tildeH_qGenUpper, erratumHighVoltageGrid_def, mkTwoBusGrid_qGenMax]
      rw [erratumHighVoltageXStar_qGen] at h; linarith
  | vLower i =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.v i)).trans hdist)).1
      rw [ACOPFGrid.tildeH_vLower, erratumHighVoltageGrid_def, mkTwoBusGrid_vMin]
      rw [erratumHighVoltageXStar_v] at h; linarith
  | vUpper i =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.v i)).trans hdist)).2
      rw [ACOPFGrid.tildeH_vUpper, erratumHighVoltageGrid_def, mkTwoBusGrid_vMax]
      rw [erratumHighVoltageXStar_v] at h; linarith
  | branchApparent ℓ =>
      have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      have hp := abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.pFlow 0)).trans hdist)
      have hq := abs_le.mp ((coord_sub_abs_le_norm x erratumHighVoltageXStar
        (.qFlow 0)).trans hdist)
      rw [ACOPFGrid.tildeH_branchApparent, erratumHighVoltageGrid_def, mkTwoBusGrid_sMax]
      rw [erratumHighVoltageXStar_pFlow] at hp
      rw [erratumHighVoltageXStar_qFlow] at hq
      nlinarith

/-- `erratumHighVoltageGrid` satisfies every condition of `MainAssumption` (`R₀ = 100`,
`σMin = 1`, `δ = 100000 / 2001 ≤ 100`) and zero-shunt cancellation (violating only `vUpperMax ≤ 2`).
-/
theorem erratumHighVoltage_mainAssumption :
    erratumHighVoltageGrid.MainAssumption erratumHighVoltageXStar 100 1 := by
  refine
    { xStar_feasible := erratumHighVoltageXStar_feasible
      xStar_localMin := IsMinOn.isLocalMinOn fun x _ ↦ ?_
      R₀_pos := by norm_num
      σMin_pos := by norm_num
      curvatureBound_pos := by rw [erratumHighVoltage_curvatureBound]; norm_num
      licq_bound := fun x ⟨_, hxB⟩ ↦
        twoBus_one_le_minSingularValue_of_inactive erratumHighVoltageGrid
          (by rw [erratumHighVoltageGrid_def, mkTwoBusGrid_genBus])
          (fun k ↦ (erratumHighVoltage_ineq_inactive hxB k).ne)
      reachScale_le_R₀ := by rw [erratumHighVoltage_reachScale]; norm_num }
  change erratumHighVoltageGrid.liftedCost erratumHighVoltageXStar ≤
    erratumHighVoltageGrid.liftedCost x
  rw [ACOPFGrid.liftedCost_def, ACOPFGrid.liftedCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [erratumHighVoltageGrid_def, mkTwoBusGrid_genCost, erratumHighVoltageXStar_pGen]
  nlinarith [sq_nonneg (x (.pGen 0)), sq_nonneg (x (.pGen 1))]

/-- Explicit counterexample to Lemma 3 (`eq:reach-growth`) and Theorem 1(i) (`∃! ξ ...` /
`nearestPts = {ξ}`) on `erratumHighVoltageGrid` when `vUpperMax > 2`. -/
theorem erratumHighVoltage_refutes_lemma3_and_thm1 :
    let δ := erratumHighVoltageGrid.reachScale 1
    let xHat := erratumHighVoltageXStar +
      (10 : ℝ) • ∇ (erratumHighVoltageGrid.tildeG (.qFlowDef 0)) erratumHighVoltageXStar
    erratumHighVoltageGrid.MainAssumption erratumHighVoltageXStar 100 1 ∧
      (∀ i : Fin 2,
        erratumHighVoltageGrid.G i i =
          -∑ k ∈ Finset.univ.erase i, erratumHighVoltageGrid.G i k ∧
        erratumHighVoltageGrid.B i i =
          -∑ k ∈ Finset.univ.erase i, erratumHighVoltageGrid.B i k) ∧
      xHat ∈ Metric.ball erratumHighVoltageXStar (δ / 2) ∧
      erratumHighVoltageZeta ∈
        erratumHighVoltageGrid.feasibleSet ∩ Metric.closedBall erratumHighVoltageXStar 100 ∧
      erratumHighVoltageGrid.IsProjStationaryPoint xHat erratumHighVoltageXStar ∧
      ¬ (‖xHat - erratumHighVoltageXStar‖ ^ 2 +
          (1 - ‖xHat - erratumHighVoltageXStar‖ / δ) *
            ‖erratumHighVoltageZeta - erratumHighVoltageXStar‖ ^ 2 ≤
          ‖xHat - erratumHighVoltageZeta‖ ^ 2) ∧
      ¬ (∃! ξ : LiftedState 1 2 1,
          ξ ∈ erratumHighVoltageGrid.feasibleSet ∩ Metric.closedBall erratumHighVoltageXStar 100 ∧
            ‖xHat - ξ‖ < δ ∧ erratumHighVoltageGrid.IsProjStationaryPoint xHat ξ) := by
  let δ := erratumHighVoltageGrid.reachScale 1
  let gGrad := ∇ (erratumHighVoltageGrid.tildeG (.qFlowDef 0)) erratumHighVoltageXStar
  let xHat := erratumHighVoltageXStar + (10 : ℝ) • gGrad
  have hGradCoord : ∀ v : LiftedVar 1 2 1,
      gGrad v =
        if v = .qFlow 0 then 1
        else if v = .v 0 then (1 / 1000 : ℝ)
        else if v = .v 1 then (1 / 1000 : ℝ)
        else 0 := by
    intro v
    dsimp only [gGrad]
    refine grad_coord_eq_of_line ((erratumHighVoltageGrid.differentiable_tildeG (.qFlowDef 0)) _) ?_
    have hfun : (fun s : ℝ ↦
        erratumHighVoltageGrid.tildeG (.qFlowDef 0)
          (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ))) =
        fun s : ℝ ↦
          (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) (.qFlow 0) +
            (1 / 1000000 : ℝ) *
              (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) (.v 0) *
              (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) (.v 1) *
              Real.cos
                (busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 0 -
                  busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 1) := by
      ext s
      simp [ACOPFGrid.tildeG_qFlowDef, ACOPFGrid.branchReactiveFlow_def,
        ACOPFGrid.pairReactiveFlow_def, erratumHighVoltageGrid_def]
      ring
    rw [hfun]
    have dq := hasDerivAt_line_single erratumHighVoltageXStar v (.qFlow 0) 0
    have dv0 := hasDerivAt_line_single erratumHighVoltageXStar v (.v 0) 0
    have dv1 := hasDerivAt_line_single erratumHighVoltageXStar v (.v 1) 0
    have hθ0 : HasDerivAt (fun s : ℝ ↦
        Real.cos (busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 0 -
          busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 1)) 0 0 := by
      have dth : HasDerivAt (fun s : ℝ ↦
          busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 0 -
            busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 1)
          (-(if v = .theta 0 then 1 else 0)) 0 := by
        have hfunθ : (fun s : ℝ ↦
            busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 0 -
              busAngle (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) 1) =
            fun s : ℝ ↦ 0 -
              (erratumHighVoltageXStar + s • EuclideanSpace.single v (1 : ℝ)) (.theta 0) := by
          ext s; simp
        rw [hfunθ]
        have hdl := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).sub
          (hasDerivAt_line_single erratumHighVoltageXStar v (.theta 0) 0)
        refine hdl.congr_deriv ?_
        by_cases h : v = .theta 0 <;> simp [h, Ne.symm]
      refine dth.cos.congr_deriv ?_
      simp
    have hprod := dq.add (((dv0.const_mul (1 / 1000000 : ℝ)).mul dv1).mul hθ0)
    refine hprod.congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, add_zero, erratumHighVoltageXStar_v,
      erratumHighVoltageXStar_theta, twoBus_busAngle_one, busAngle_zero, sub_self, Real.cos_zero,
      mul_one, mul_zero, add_zero]
    cases v with
    | qFlow ℓ =>
        have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
        subst h0
        simp
    | v i => fin_cases i <;> (simp; norm_num)
    | theta _ | pGen _ | qGen _ | pFlow _ => simp
  have hgNormSq : ‖gGrad‖ ^ 2 = 1 + 2 / 1000000 := by
    rw [EuclideanSpace.norm_sq_eq, sum_liftedVar, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [hGradCoord, Real.norm_eq_abs, sq_abs]
    norm_num
  have hxHatNormSq : ‖xHat - erratumHighVoltageXStar‖ ^ 2 = 100 * (1 + 2 / 1000000) := by
    rw [show xHat - erratumHighVoltageXStar = (10 : ℝ) • gGrad from add_sub_cancel_left _ _,
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hgNormSq]
    ring
  have hxHatBall : xHat ∈ Metric.ball erratumHighVoltageXStar (δ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt11 : ‖xHat - erratumHighVoltageXStar‖ < 11 := by
      refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hxHatNormSq]; norm_num
    have hδ : δ = 100000 / 2001 := erratumHighVoltage_reachScale
    linarith
  have hzetaNormSq :
      ‖erratumHighVoltageZeta - erratumHighVoltageXStar‖ ^ 2 = (Real.pi / 2) ^ 2 + 6 := by
    rw [EuclideanSpace.norm_sq_eq, sum_liftedVar, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
    ring
  have hzetaBall :
      erratumHighVoltageZeta ∈ Metric.closedBall erratumHighVoltageXStar (100 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hzetaNormSq]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hstatStar : erratumHighVoltageGrid.IsProjStationaryPoint xHat erratumHighVoltageXStar := by
    rw [ACOPFGrid.isProjStationaryPoint_iff]
    refine ⟨erratumHighVoltageXStar_feasible,
      fun j ↦ if j = .qFlowDef 0 then 10 else 0, 0, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩
    simp [xHat, gGrad]
  have hinner : ⟪xHat - erratumHighVoltageXStar,
      erratumHighVoltageZeta - erratumHighVoltageXStar⟫_ℝ = 10 := by
    rw [show xHat - erratumHighVoltageXStar = (10 : ℝ) • gGrad from add_sub_cancel_left _ _,
      inner_smul_left, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [sum_liftedVar, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hGradCoord]
  have hxHatZeta_lt :
      ‖xHat - erratumHighVoltageZeta‖ ^ 2 < ‖xHat - erratumHighVoltageXStar‖ ^ 2 := by
    have hexp : ‖xHat - erratumHighVoltageZeta‖ ^ 2 =
        ‖xHat - erratumHighVoltageXStar‖ ^ 2 -
          2 * ⟪xHat - erratumHighVoltageXStar,
            erratumHighVoltageZeta - erratumHighVoltageXStar⟫_ℝ +
          ‖erratumHighVoltageZeta - erratumHighVoltageXStar‖ ^ 2 := by
      have hsub : xHat - erratumHighVoltageZeta =
          (xHat - erratumHighVoltageXStar) -
            (erratumHighVoltageZeta - erratumHighVoltageXStar) := by abel
      rw [hsub, norm_sub_sq_real]
    rw [hexp, hinner, hzetaNormSq]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hnot_lem3 :
      ¬ (‖xHat - erratumHighVoltageXStar‖ ^ 2 +
          (1 - ‖xHat - erratumHighVoltageXStar‖ / δ) *
            ‖erratumHighVoltageZeta - erratumHighVoltageXStar‖ ^ 2 ≤
          ‖xHat - erratumHighVoltageZeta‖ ^ 2) := by
    intro hle
    have hδ_pos : 0 < δ := erratumHighVoltage_mainAssumption.reachScale_pos
    have hx_lt_δ : ‖xHat - erratumHighVoltageXStar‖ < δ := by
      have hx_half : ‖xHat - erratumHighVoltageXStar‖ < δ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxHatBall
      linarith
    have hcoef_pos : 0 < 1 - ‖xHat - erratumHighVoltageXStar‖ / δ := by
      rwa [sub_pos, div_lt_one hδ_pos]
    have hzeta_pos : 0 < ‖erratumHighVoltageZeta - erratumHighVoltageXStar‖ ^ 2 := by
      rw [hzetaNormSq]; positivity
    have hprod_pos : 0 < (1 - ‖xHat - erratumHighVoltageXStar‖ / δ) *
        ‖erratumHighVoltageZeta - erratumHighVoltageXStar‖ ^ 2 := mul_pos hcoef_pos hzeta_pos
    linarith
  have hnot_uniq :
      ¬ (∃! ξ : LiftedState 1 2 1,
          ξ ∈ erratumHighVoltageGrid.feasibleSet ∩ Metric.closedBall erratumHighVoltageXStar 100 ∧
            ‖xHat - ξ‖ < δ ∧ erratumHighVoltageGrid.IsProjStationaryPoint xHat ξ) := by
    rintro ⟨ξ₀, _, huniq⟩
    obtain ⟨y, hy⟩ := nonempty_nearestPts_of_isClosed
      ⟨erratumHighVoltageXStar, erratumHighVoltageXStar_feasible⟩
      erratumHighVoltageGrid.isClosed_feasibleSet xHat
    rcases mem_nearestPts_iff.mp hy with ⟨hyF, hyDist⟩
    have hy_le_zeta : ‖xHat - y‖ ≤ ‖xHat - erratumHighVoltageZeta‖ := by
      simpa only [dist_eq_norm] using hyDist erratumHighVoltageZeta erratumHighVoltageZeta_feasible
    have hy_ne : y ≠ erratumHighVoltageXStar := by
      intro heq
      rw [heq] at hy_le_zeta
      have hsq : ‖xHat - erratumHighVoltageXStar‖ ^ 2 ≤
          ‖xHat - erratumHighVoltageZeta‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_le_zeta 2
      linarith
    have hy_lt_half : ‖xHat - y‖ < δ / 2 := by
      have hxHat_lt : dist xHat erratumHighVoltageXStar < δ / 2 := Metric.mem_ball.mp hxHatBall
      have hxy : dist xHat y ≤ dist xHat erratumHighVoltageXStar :=
        hyDist erratumHighVoltageXStar erratumHighVoltageXStar_feasible
      simpa only [dist_eq_norm] using hxy.trans_lt hxHat_lt
    have hy_in_R₀ : y ∈ erratumHighVoltageGrid.feasibleSet ∩
        Metric.closedBall erratumHighVoltageXStar 100 := by
      refine ⟨hyF, Metric.mem_closedBall.mpr ?_⟩
      have htri := dist_triangle y xHat erratumHighVoltageXStar
      rw [dist_comm y xHat] at htri
      have hxHat_lt : dist xHat erratumHighVoltageXStar < δ / 2 := Metric.mem_ball.mp hxHatBall
      have hxy_lt : dist xHat y < δ / 2 := by rwa [dist_eq_norm]
      have hδR : δ ≤ 100 := erratumHighVoltage_mainAssumption.reachScale_le_R₀
      linarith
    have hy_stat : erratumHighVoltageGrid.IsProjStationaryPoint xHat y :=
      erratumHighVoltageGrid.isProjStationaryPoint_of_mem_nearestPts hy
        (by linarith [erratumHighVoltage_mainAssumption.licq_bound y hy_in_R₀])
    have hy_lt_δ : ‖xHat - y‖ < δ := by
      linarith [erratumHighVoltage_mainAssumption.reachScale_pos]
    have hx_lt_δ : ‖xHat - erratumHighVoltageXStar‖ < δ := by
      have hxHat_lt : ‖xHat - erratumHighVoltageXStar‖ < δ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxHatBall
      linarith [erratumHighVoltage_mainAssumption.reachScale_pos]
    have h1 := huniq y ⟨hy_in_R₀, hy_lt_δ, hy_stat⟩
    have h2 := huniq erratumHighVoltageXStar
      ⟨⟨erratumHighVoltageXStar_feasible, Metric.mem_closedBall_self (by positivity)⟩,
        hx_lt_δ, hstatStar⟩
    exact hy_ne (h1.trans h2.symm)
  exact ⟨erratumHighVoltage_mainAssumption,
    fun i ↦ by rw [erratumHighVoltageGrid_def]; fin_cases i <;> simp [Fin.sum_univ_two],
    hxHatBall, ⟨erratumHighVoltageZeta_feasible, hzetaBall⟩, hstatStar, hnot_lem3, hnot_uniq⟩

end ErratumHighVoltage

/-! ### 2. Errata 3–5: Theorem 1(iii) Strict Inequality, Merit Gradient Factor `2`, and `(6)` -/

section MinorErrata

/-- **Erratum 3**: Theorem 1(iii)'s strict inequality `< 2 ‖x̂₁ - x̂₂‖` fails whenever
`x̂₁ = x̂₂` (e.g. `x̂₁ = x̂₂ = witnessXStar`), even though the Lipschitz bound `(1 - s₀ / δ)⁻¹ < 2`
holds unconditionally on `Metric.ball xStar (δ / 2)`. -/
theorem erratumThm1_iii_strict_fails_at_eq :
    let δ := witnessGrid.reachScale 1
    let ξ := witnessGrid.localProj witnessXStar (1 / 4) δ witnessXStar
    let s₀ := max (Metric.infDist witnessXStar witnessGrid.feasibleSet)
      (Metric.infDist witnessXStar witnessGrid.feasibleSet)
    (1 - s₀ / δ)⁻¹ < 2 ∧
      ‖ξ - ξ‖ ≤ (1 - s₀ / δ)⁻¹ * ‖witnessXStar - witnessXStar‖ ∧
      ¬ (‖ξ - ξ‖ < 2 * ‖witnessXStar - witnessXStar‖) := by
  have hT := witnessGrid.thm1_projection witnessMainAssumption
    (by rw [witness_vUpperMax]; norm_num)
    (fun i ↦ witnessGrid.admittanceMag_self_le_of_zero_shunt
      (witness_zeroShunt i).1 (witness_zeroShunt i).2)
  have hxMem : witnessXStar ∈ Metric.ball witnessXStar (witnessGrid.reachScale 1 / 2) :=
    Metric.mem_ball_self (half_pos witnessMainAssumption.reachScale_pos)
  obtain ⟨_, hlt, hlip, _⟩ := hT.2.2.2 witnessXStar hxMem witnessXStar hxMem
  refine ⟨hlt, hlip, ?_⟩
  simp

/-- **Erratum 4**: `(eq:merit-grad)` (`main.tex:1238-1245`) drops the factor `2` in `∇ ‖r‖₂²`:
for the residual map `r(y, u) = u` on `EuclideanSpace ℝ (Fin 1)` at `u₀ = 1`, `∇ ‖r‖² = 2 ≠ 1`
while `∇ ((1 / 2) ‖r‖²) = (∂r/∂u)ᵀ r = 1`. -/
theorem erratumMeritGrad_missing_two :
    let r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ u ↦ u
    let y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let kept := (fderiv ℝ (fun u ↦ r (y u₀) u) u₀).adjoint (r (y u₀) u₀) +
      (fderiv ℝ y u₀).adjoint ((fderiv ℝ (fun y' ↦ r y' u₀) (y u₀)).adjoint (r (y u₀) u₀))
    ∇ (fun u ↦ (1 / 2 : ℝ) * ‖r (y u) u‖ ^ 2) u₀ = kept ∧
      ∇ (fun u ↦ ‖r (y u) u‖ ^ 2) u₀ = (2 : ℝ) • kept ∧
      ∇ (fun u ↦ ‖r (y u) u‖ ^ 2) u₀ ≠ kept := by
  let r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ u ↦ u
  let y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ r p.1 p.2) (y u₀, u₀) :=
    differentiableAt_snd
  have hy_diff : DifferentiableAt ℝ y u₀ := differentiableAt_const _
  have h1 := gradient_half_norm_sq_merit r y u₀ hr_diff hy_diff
  have h2 := gradient_norm_sq_merit r y u₀ hr_diff hy_diff
  have hkept_val :
      ((fderiv ℝ (fun u ↦ r (y u₀) u) u₀).adjoint (r (y u₀) u₀) +
        (fderiv ℝ y u₀).adjoint ((fderiv ℝ (fun y' ↦ r y' u₀) (y u₀)).adjoint (r (y u₀) u₀))) =
        u₀ := by
    have hr_id : (fun u : EuclideanSpace ℝ (Fin 1) ↦ r (y u₀) u) = fun u ↦ u := rfl
    have hy_const : y = fun _ ↦ 0 := rfl
    rw [hr_id, hy_const, fderiv_fun_id, fderiv_fun_const, Pi.zero_apply, map_zero,
      zero_apply, add_zero, ContinuousLinearMap.adjoint_id]
    simp [r]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, ← smul_add]
  · intro heq
    rw [h2, ← smul_add, hkept_val] at heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [u₀] at hcoord

/-- **Erratum 5**: equation `(6)` (`eq:AC-OPF-projection`, `main.tex:266`) prints
`(1 / 2) ‖x - x̂‖₂` missing the exponent `2` used in the projection Lagrangian `(A12)`/`(A21)`
(`(1 / 2) ‖x - x̂‖₂²`): the two objectives differ at `‖y - x̂‖ = 2`, and `(1 / 2) ‖y - x̂‖` has
gradient norm `1 / 2` rather than `‖y - x̂‖ = 1` at `y = 0, x̂ = e₁`. -/
theorem erratumProjectionObj_missing_sq :
    let xHat : LiftedState 1 2 1 :=
      WithLp.toLp 2 fun v ↦ witnessXStar v + if v = .pFlow 0 then 2 else 0
    (1 / 2 : ℝ) * ‖witnessXStar - xHat‖ ≠ (witnessGrid.projectionProgram xHat).obj witnessXStar ∧
      (let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
       ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - e1‖) 0‖ = 1 / 2 ∧
         ‖(0 : EuclideanSpace ℝ (Fin 1)) - e1‖ = 1) := by
  let xHat : LiftedState 1 2 1 :=
    WithLp.toLp 2 fun v ↦ witnessXStar v + if v = .pFlow 0 then 2 else 0
  have hnorm : ‖witnessXStar - xHat‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, sum_liftedVar, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [xHat, Real.norm_eq_abs, sq_abs]
  have hne : (1 / 2 : ℝ) * ‖witnessXStar - xHat‖ ≠
      (witnessGrid.projectionProgram xHat).obj witnessXStar := by
    rw [ACOPFGrid.projectionProgram_obj, hnorm]
    norm_num
  refine ⟨hne, ?_⟩
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have he1 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - e1‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [e1]
  have heq_nhds :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - e1‖) =ᶠ[nhds 0]
        fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * y 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) one_pos) ?_
    intro y hy
    have hy0 : |y 0| < 1 := by
      have h := PiLp.norm_apply_le y (0 : Fin 1)
      have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using h) hy'
    have hy_sub : y 0 - 1 < 0 := (abs_lt.mp hy0).2 |> fun h ↦ by linarith
    have hny : ‖y - e1‖ = 1 - y 0 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp [e1, Real.norm_eq_abs, sq_abs]
      ring
    dsimp only
    rw [hny]
    ring
  have hlin_fderiv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * y 0)
        ((-(1 / 2 : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) 0 := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
    have hsm := (hasFDerivAt_const (1 / 2 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))).sub
      (hp.const_mul (1 / 2 : ℝ))
    refine hsm.congr_fderiv ?_
    ext dy
    simp [neg_smul]
  have hfderiv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - e1‖)
        ((-(1 / 2 : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) 0 :=
    hlin_fderiv.congr_of_eventuallyEq heq_nhds
  have hgrad : ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - e1‖) 0 =
      (-(1 / 2 : ℝ)) • e1 := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfderiv.congr_fderiv ?_
    ext dy
    simp [e1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine ⟨?_, he1⟩
  rw [hgrad, norm_smul, Real.norm_eq_abs]
  have he1_norm : ‖e1‖ = 1 := by simpa [zero_sub, norm_neg] using he1
  rw [he1_norm]
  norm_num

/-- **Erratum 6**: Section II `(3)` (`eq:nodal-injections`, `main.tex:219-221`) prints
`p_i = ∑_{ℓ ∈ L_i} p_ℓ, q_i = ∑_{ℓ ∈ L_i} q_ℓ`, omitting the self-admittance terms `G_{ii} v_i^2`
and `-B_{ii} v_i^2` and branch direction reversal present in Appendix A.3 `(A28a)`–`(A28b)`
(`2010-2017`). On `witnessGrid` (`B₀₁ = B₁₀ = 1`, `B₀₀ = B₁₁ = -1`) at unit flat voltage
`v = (1, 1), θ = (0, 0)`, literal `(3)` evaluates to `-1` at bus `0` (and ignores the reversal at
bus `1`), whereas `(A28b)` (`witnessGrid.nodalReactiveInjection v θ 0`) equals `0`. -/
theorem erratumNodalInjection_literal_eq3_ne_A28 :
    let v : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    (∑ ℓ ∈ witnessGrid.incidentBranches 0, witnessGrid.branchReactiveFlow v θ ℓ) = -1 ∧
      witnessGrid.nodalReactiveInjection v θ 0 = 0 ∧
      (∑ ℓ ∈ witnessGrid.incidentBranches 0, witnessGrid.branchReactiveFlow v θ ℓ) ≠
        witnessGrid.nodalReactiveInjection v θ 0 := by
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  have hL0 : witnessGrid.incidentBranches 0 = {0} := by
    ext ℓ
    fin_cases ℓ
    simp [ACOPFGrid.mem_incidentBranches_iff, witnessGrid_def]
  have hqFlow : witnessGrid.branchReactiveFlow v θ 0 = -1 := by
    simp [ACOPFGrid.branchReactiveFlow_def, ACOPFGrid.pairReactiveFlow_def, witnessGrid_def, v, θ]
  have hqInj : witnessGrid.nodalReactiveInjection v θ 0 = 0 := by
    simp [ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def, witnessGrid_def,
      Fin.sum_univ_two, v, θ]
  have hsum :
      (∑ ℓ ∈ witnessGrid.incidentBranches 0, witnessGrid.branchReactiveFlow v θ ℓ) = -1 := by
    rw [hL0, Finset.sum_singleton, hqFlow]
  refine ⟨hsum, hqInj, ?_⟩
  rw [hsum, hqInj]
  norm_num

end MinorErrata

end Papers.arxiv_2609_30173

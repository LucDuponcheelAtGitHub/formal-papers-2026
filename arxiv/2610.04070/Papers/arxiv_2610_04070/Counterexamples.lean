module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duleabom An, Chungmok Lee, Sophie N.
   Parragh, "Accelerated Benders decomposition for bi-objective mixed integer programming",
   arXiv:2610.04070, https://arxiv.org/abs/2610.04070. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04070.Defs
public import Papers.arxiv_2610_04070.SupplyChainDefs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Bi-Objective Benders Decomposition and SCND Dual Formulations

Concrete, self-contained counterexamples on genuine `BiobjectiveMILP`, `SimplexBasis`,
`SupplyChainInstance`, `SupplyChainSchedule`, and `LiteralScndDualVar` carriers satisfying all
standing nonnegativity and domain assumptions:

1. **Inequality-orientation and dual-sign mismatch**:
   - `erratum1_optimality_cut_invalid_for_le_primal`: pairing `≤` linking constraints
     `D *ᵥ y + E *ᵥ x ≤ d` with the `≥`-dual subproblem `max_{π ≥ 0} (d - D *ᵥ y) ⬝ᵥ π` subject to
     `Eᵀ *ᵥ π ≤ c^w` produces a dual optimal multiplier whose optimality cut exceeds and invalidates
     the true second-stage recourse cost.
   - `erratum1_feasibility_cut_falsifies_feasible_le_primal`: pairing `≤` linking constraints with
     the same dual subproblem produces a dual recession ray along which the dual subproblem is
     unbounded above while the resulting feasibility cut excludes every integer master solution
     even though the primal problem is feasible.
2. **Basis extreme-point non-persistence across weights**:
   - `erratum2_basis_not_extreme_point_at_new_weight`: an augmented dual simplex basis `B` that
     yields an optimal extreme point of the dual subproblem polyhedron at weight `w₁ = 9 / 10`
     produces an infeasible vector outside the dual extreme points at weight `w₂ = 1 / 10`.
3. **Insufficiency of dual multiplier nonnegativity alone**:
   - `erratum3_nonneg_pi_alone_invalid_cut`: taking the convex combination
     `π' = w₂ • π₁ + (1 - w₂) • π₂` of basis dual vectors yields strictly positive multipliers
     `π' > 0` with negative dual slack and an invalid optimality cut exceeding the true recourse
     value.
4. **Unboundedness, weight typo, and coupled-dual gap in the literal Appendix A SCND dual**:
   - `erratum4_literal_scnd_dual_unbounded_with_primal_feasible`: on a primal-feasible nonnegative
     SCND instance, the literal Appendix A dual subproblem is unbounded above because the lower
     arc-threshold dual multiplier enters the third dual constraint with a minus sign and does not
     appear in the dual objective.
   - `erratum4_dc_capacity_symbol_split_unbounded`: even when lower-threshold multipliers vanish,
     the split between the arc-capacity dual symbol in the objective and the DC-capacity dual
     symbol in the processing constraint leaves the DC capacity dual multiplier unconstrained.
   - `erratum4_weight_typo_strict_gap`: on `cex4GapSCND` at `w = 1 / 4`, once `alpha9 = 0`,
     `alpha10 = 0`, `alpha11 = 0`, and `alpha8DC = alpha7 (Sum.inr _)`, the printed weight typo
     `v_{kl}^m + w * r_{kl}^m` (instead of `w * v_{kl}^m + (1 - w) * r_{kl}^m`) in the third
     dual constraint causes a strict gap `11 / 2 < 13 / 2`, whereas the exact dual achieves `13 / 2`
     with zero arc-bound multipliers.
   - `erratum4_coupled_arc_dual_strict_gap`: on the two-supplier instance `cex4ArcGapSCND` (where
     DC-to-customer transport cost and emission are zero, eliminating any weight-typo effect),
     coupling the arc upper and lower dual variables into a single nonnegative multiplier
     `alpha8Arc` causes a strict duality gap `4 < 6` even in the exact `ScndDualVar` formulation,
     while the uncoupled exact dual closes the gap to `6` with `0 < arcUpperDual`.

## Main declarations

- `Papers.arxiv_2610_04070.cex1OptMILP`,
  `Papers.arxiv_2610_04070.erratum1_optimality_cut_invalid_for_le_primal`
- `Papers.arxiv_2610_04070.cex1FeasMILP`,
  `Papers.arxiv_2610_04070.erratum1_feasibility_cut_falsifies_feasible_le_primal`
- `Papers.arxiv_2610_04070.cex2MILP`, `Papers.arxiv_2610_04070.cex2Basis`,
  `Papers.arxiv_2610_04070.erratum2_basis_not_extreme_point_at_new_weight`
- `Papers.arxiv_2610_04070.erratum3_nonneg_pi_alone_invalid_cut`
- `Papers.arxiv_2610_04070.cex4UnboundedSCND`,
  `Papers.arxiv_2610_04070.cex4UnboundedSchedule`,
  `Papers.arxiv_2610_04070.erratum4_literal_scnd_dual_unbounded_with_primal_feasible`
- `Papers.arxiv_2610_04070.cex4GapSCND`, `Papers.arxiv_2610_04070.cex4GapSchedule`,
  `Papers.arxiv_2610_04070.cex4GapSCND_secondStage_opt`,
  `Papers.arxiv_2610_04070.erratum4_dc_capacity_symbol_split_unbounded`,
  `Papers.arxiv_2610_04070.erratum4_weight_typo_strict_gap`
- `Papers.arxiv_2610_04070.cex4ArcGapSCND`, `Papers.arxiv_2610_04070.cex4ArcGapSchedule`,
  `Papers.arxiv_2610_04070.cex4ArcGapSCND_secondStage_opt`,
  `Papers.arxiv_2610_04070.cex4ArcGapSCND_exactDual_attains_opt`,
  `Papers.arxiv_2610_04070.erratum4_coupled_arc_dual_strict_gap`

## Source correspondence

Counterexample witnesses formalizing the mathematical discrepancies documented for Sections 2 and
3.1 and Appendix A of `arXiv:2610.04070v1`.

## Formalization Notes

See `README.md#formalization-notes` for detailed discussion of each discrepancy.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_04070

/-! ### 1. Inequality-orientation and dual-sign mismatch -/

section InequalityOrientationMismatch

/-- Concrete `1 × 1 × 1` bi-objective MILP instance with strictly positive parameters witnessing
invalidity of `(DSP^λ)` optimality cuts when primal linking constraints have `≤` orientation. -/
def cex1OptMILP : BiobjectiveMILP (Fin 1) (Fin 1) (Fin 1) where
  f₁ := ![1]
  f₂ := ![1]
  c₁ := ![1]
  c₂ := ![3]
  D := Matrix.of ![![1]]
  E := Matrix.of ![![1]]
  d := ![1]

/-- Definitional unfolding of `cex1OptMILP`. -/
lemma cex1OptMILP_def :
    cex1OptMILP = ⟨![1], ![1], ![1], ![3], Matrix.of ![![1]], Matrix.of ![![1]], ![1]⟩ := by rfl

/-- `cex1OptMILP` satisfies `BiobjectiveMILP.IsStandardNonneg`. -/
theorem cex1OptMILP_isStandardNonneg : cex1OptMILP.IsStandardNonneg := by
  rw [BiobjectiveMILP.isStandardNonneg_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    norm_num [cex1OptMILP_def]

/-- Pairing `≤` primal linking constraints `D *ᵥ y + E *ᵥ x ≤ d` with the `≥`-dual subproblem
`max_{π ≥ 0} (d - D *ᵥ y) ⬝ᵥ π` subject to `Eᵀ *ᵥ π ≤ c^w` produces a dual optimal multiplier
`π = ![2]` whose optimality cut invalidates the true second-stage recourse cost `0` at
`(y, x) = (![0], ![0])`. -/
theorem erratum1_optimality_cut_invalid_for_le_primal :
    ∃ P : BiobjectiveMILP (Fin 1) (Fin 1) (Fin 1),
      P.IsStandardNonneg ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      P.IsLiteralLePrimalFeasible ![0] ![0] ∧
      P.IsDualSubOptimal (1 / 2) ![0] ![2] ∧
      P.weightedSecondCost (1 / 2) ⬝ᵥ ![0] = 0 ∧
      P.dualSubObj ![0] ![2] = 2 ∧
      P.weightedSecondCost (1 / 2) ⬝ᵥ ![0] < P.dualSubObj ![0] ![2] ∧
      ¬ P.IsMasterFeasible (fun _ : Unit ↦ ![2]) (fun _ : Empty ↦ 0)
        ![0] (P.weightedSecondCost (1 / 2) ⬝ᵥ ![0]) := by
  refine ⟨cex1OptMILP, cex1OptMILP_isStandardNonneg, ⟨by norm_num, by norm_num⟩, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [BiobjectiveMILP.isLiteralLePrimalFeasible_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      norm_num [cex1OptMILP_def, Matrix.mulVec, dotProduct, natToReal_apply]
  · rw [BiobjectiveMILP.isDualSubOptimal_iff, BiobjectiveMILP.isDualSubFeasible_iff]
    refine ⟨⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun π' hπ' ↦ ?_⟩
    · norm_num
    · norm_num [cex1OptMILP_def, Matrix.mulVec, dotProduct,
        BiobjectiveMILP.weightedSecondCost_apply]
    · rw [BiobjectiveMILP.isDualSubFeasible_iff] at hπ'
      have hk := hπ'.2 0
      simp only [cex1OptMILP_def, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        BiobjectiveMILP.weightedSecondCost_apply] at hk
      rw [BiobjectiveMILP.dualSubObj_apply, BiobjectiveMILP.dualSubObj_apply]
      simp only [cex1OptMILP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.cons_val_zero, natToReal_apply, CharP.cast_eq_zero, mul_zero,
        Pi.sub_apply, sub_zero, one_mul]
      linarith
  · norm_num [cex1OptMILP_def, dotProduct, BiobjectiveMILP.weightedSecondCost_apply]
  · norm_num [cex1OptMILP_def, BiobjectiveMILP.dualSubObj_apply, Matrix.mulVec, dotProduct,
      natToReal_apply]
  · norm_num [cex1OptMILP_def, BiobjectiveMILP.dualSubObj_apply, Matrix.mulVec, dotProduct,
      BiobjectiveMILP.weightedSecondCost_apply, natToReal_apply]
  · rw [BiobjectiveMILP.isMasterFeasible_iff]
    intro hMaster
    have hp := hMaster.1 ()
    norm_num [cex1OptMILP_def, Matrix.mulVec, dotProduct,
      BiobjectiveMILP.weightedSecondCost_apply, natToReal_apply] at hp

/-- Concrete `1 × 1 × 1` bi-objective MILP instance with nonnegative costs and right-hand side
witnessing spurious dual unboundedness and master infeasibility under `≤` primal linking
constraints. -/
def cex1FeasMILP : BiobjectiveMILP (Fin 1) (Fin 1) (Fin 1) where
  f₁ := ![1]
  f₂ := ![1]
  c₁ := ![1]
  c₂ := ![1]
  D := 0
  E := Matrix.of ![![-1]]
  d := ![1]

/-- Definitional unfolding of `cex1FeasMILP`. -/
lemma cex1FeasMILP_def :
    cex1FeasMILP = ⟨![1], ![1], ![1], ![1], 0, Matrix.of ![![-1]], ![1]⟩ := by rfl

/-- `cex1FeasMILP` satisfies `BiobjectiveMILP.IsStandardNonneg`. -/
theorem cex1FeasMILP_isStandardNonneg : cex1FeasMILP.IsStandardNonneg := by
  rw [BiobjectiveMILP.isStandardNonneg_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    norm_num [cex1FeasMILP_def]

/-- Under `≤` primal linking constraints, the feasible instance `cex1FeasMILP` admits a dual
recession ray `r = ![1]` along which `(DSP^λ)` is unbounded above, while the resulting feasibility
cut `(d - D *ᵥ y) ⬝ᵥ r ≤ 0` renders the master problem infeasible for every `y`. -/
theorem erratum1_feasibility_cut_falsifies_feasible_le_primal :
    ∃ P : BiobjectiveMILP (Fin 1) (Fin 1) (Fin 1),
      P.IsStandardNonneg ∧
      P.IsLiteralLePrimalFeasible ![0] ![0] ∧
      P.IsDualRecessionRay ![1] ∧
      (∀ t : ℝ, 0 ≤ t →
        P.IsDualSubFeasible (1 / 2) ![t] ∧ P.dualSubObj ![0] ![t] = t) ∧
      (P.d - P.D *ᵥ natToReal ![0]) ⬝ᵥ ![1] = 1 ∧
      0 < (P.d - P.D *ᵥ natToReal ![0]) ⬝ᵥ ![1] ∧
      ∀ (y' : Fin 1 → ℕ) (η : ℝ),
        ¬ P.IsMasterFeasible (fun _ : Empty ↦ 0) (fun _ : Unit ↦ ![1]) y' η := by
  refine ⟨cex1FeasMILP, cex1FeasMILP_isStandardNonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BiobjectiveMILP.isLiteralLePrimalFeasible_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      norm_num [cex1FeasMILP_def, Matrix.mulVec, dotProduct, natToReal_apply]
  · rw [BiobjectiveMILP.isDualRecessionRay_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      norm_num [cex1FeasMILP_def, Matrix.mulVec, dotProduct]
  · intro t ht
    rw [BiobjectiveMILP.isDualSubFeasible_iff, BiobjectiveMILP.dualSubObj_apply]
    refine ⟨⟨fun i ↦ by fin_cases i; exact ht, fun k ↦ ?_⟩, ?_⟩
    · fin_cases k
      norm_num [cex1FeasMILP_def, Matrix.mulVec, dotProduct,
        BiobjectiveMILP.weightedSecondCost_apply]
      linarith
    · norm_num [cex1FeasMILP_def, Matrix.mulVec, dotProduct, natToReal_apply]
  · norm_num [cex1FeasMILP_def, Matrix.mulVec, dotProduct, natToReal_apply]
  · norm_num [cex1FeasMILP_def, Matrix.mulVec, dotProduct, natToReal_apply]
  · intro y' η hMaster
    rw [BiobjectiveMILP.isMasterFeasible_iff] at hMaster
    have hCut := hMaster.2 ()
    simp only [cex1FeasMILP_def, Matrix.zero_mulVec, sub_zero, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, mul_one] at hCut
    linarith

end InequalityOrientationMismatch

/-! ### 2. Basis extreme-point non-persistence across weights -/

section BasisExtremePointNonPersistence

/-- Concrete `1 × 1 × 2` bi-objective MILP instance with `E = [[1, 1]]`, `c₁ = ![1, 10]`,
`c₂ = ![10, 1]`, `D = 0`, `d = ![1]`, and `f₁ = f₂ = ![1]`. -/
def cex2MILP : BiobjectiveMILP (Fin 1) (Fin 1) (Fin 2) where
  f₁ := ![1]
  f₂ := ![1]
  c₁ := ![1, 10]
  c₂ := ![10, 1]
  D := 0
  E := Matrix.of ![![1, 1]]
  d := ![1]

/-- Definitional unfolding of `cex2MILP`. -/
lemma cex2MILP_def :
    cex2MILP = ⟨![1], ![1], ![1, 10], ![10, 1], 0, Matrix.of ![![1, 1]], ![1]⟩ := by rfl

/-- `cex2MILP` satisfies `BiobjectiveMILP.IsStandardNonneg`. -/
theorem cex2MILP_isStandardNonneg : cex2MILP.IsStandardNonneg := by
  rw [BiobjectiveMILP.isStandardNonneg_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j; norm_num [cex2MILP_def]
  · fin_cases j; norm_num [cex2MILP_def]
  · fin_cases k <;> norm_num [cex2MILP_def]
  · fin_cases k <;> norm_num [cex2MILP_def]
  · fin_cases i; norm_num [cex2MILP_def]

/-- Augmented dual simplex basis `B` for `cex2MILP.E` selecting dual multiplier column `Sum.inl 0`
and second dual slack column `Sum.inr 1`. -/
def cex2Basis : SimplexBasis cex2MILP.E where
  cols := ![Sum.inl 0, Sum.inr 1]
  isUnit_det := by
    have hdet : (basisMatrix cex2MILP.E ![Sum.inl 0, Sum.inr 1]).det = 1 := by
      rw [Matrix.det_fin_two]
      norm_num [cex2MILP_def, basisMatrix_apply]
    rw [hdet]
    exact isUnit_one

/-- Definitional unfolding of `cex2Basis.cols`. -/
lemma cex2Basis_cols : cex2Basis.cols = ![Sum.inl 0, Sum.inr 1] := by rfl

private lemma cex2Basis_basicValues (rhs : Fin 2 → ℝ) :
    cex2Basis.basicValues rhs = ![rhs 0, rhs 1 - rhs 0] := by
  have hmul : basisMatrix cex2MILP.E cex2Basis.cols *ᵥ ![rhs 0, rhs 1 - rhs 0] = rhs := by
    ext r
    fin_cases r <;>
      simp [cex2MILP_def, cex2Basis_cols, basisMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  calc
    cex2Basis.basicValues rhs =
        (basisMatrix cex2MILP.E cex2Basis.cols)⁻¹ *ᵥ
          (basisMatrix cex2MILP.E cex2Basis.cols *ᵥ ![rhs 0, rhs 1 - rhs 0]) := by
      rw [SimplexBasis.basicValues_def, hmul]
    _ = ![rhs 0, rhs 1 - rhs 0] := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ cex2Basis.isUnit_det, Matrix.one_mulVec]

/-- Closed-form evaluation of `cex2Basis.dualVec rhs` as `![rhs 0]`. -/
theorem cex2Basis_dualVec (rhs : Fin 2 → ℝ) : cex2Basis.dualVec rhs = ![rhs 0] := by
  ext i
  fin_cases i
  rw [SimplexBasis.dualVec_apply, cex2Basis_basicValues]
  simp [cex2Basis_cols, Fin.sum_univ_two]

/-- Closed-form evaluation of `cex2Basis.slackVec rhs` as `![0, rhs 1 - rhs 0]`. -/
theorem cex2Basis_slackVec (rhs : Fin 2 → ℝ) :
    cex2Basis.slackVec rhs = ![0, rhs 1 - rhs 0] := by
  ext k
  rw [SimplexBasis.slackVec_apply, cex2Basis_basicValues]
  fin_cases k <;> simp [cex2Basis_cols, Fin.sum_univ_two]

private noncomputable def cex2DualPolyF : Fin 1 ⊕ Fin 2 → Module.Dual ℝ (Fin 1 → ℝ)
  | Sum.inl i => LinearMap.proj i
  | Sum.inr k => - ∑ i : Fin 1, cex2MILP.E i k • LinearMap.proj i

private noncomputable def cex2DualPolyC (w : ℝ) : Fin 1 ⊕ Fin 2 → ℝ
  | Sum.inl _ => 0
  | Sum.inr k => - cex2MILP.weightedSecondCost w k

private lemma cex2_dualFeasibleSet_eq_polyhedron (w : ℝ) :
    {π : Fin 1 → ℝ | cex2MILP.IsDualSubFeasible w π} =
      TauCeti.polyhedron cex2DualPolyF (cex2DualPolyC w) := by
  ext π
  rw [Set.mem_ofPred_eq, BiobjectiveMILP.isDualSubFeasible_iff, TauCeti.mem_polyhedron,
    Sum.forall]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun k ↦ ?_)
  · simp [cex2DualPolyF, cex2DualPolyC]
  · simp only [cex2DualPolyF, cex2DualPolyC, LinearMap.neg_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, neg_le_neg_iff,
      Matrix.mulVec, Matrix.transpose_apply, dotProduct]

/-- At `w₁ = 9 / 10`, `cex2Basis.dualVec (cex2MILP.weightedSecondCost w₁)` is optimal in the dual
subproblem and is an extreme point of the dual subproblem feasible polyhedron, whereas at
`w₂ = 1 / 10`, `cex2Basis.dualVec (cex2MILP.weightedSecondCost w₂)` is dual infeasible and hence
not an extreme point of the dual subproblem feasible polyhedron. -/
theorem erratum2_basis_not_extreme_point_at_new_weight :
    let w₁ : ℝ := 9 / 10
    let w₂ : ℝ := 1 / 10
    let π₁Star := cex2Basis.dualVec (cex2MILP.weightedSecondCost w₁)
    let π₂Star := cex2Basis.dualVec (cex2MILP.weightedSecondCost w₂)
    cex2MILP.IsStandardNonneg ∧
    w₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
    w₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
    π₁Star = ![19 / 10] ∧
    cex2MILP.IsDualSubOptimal w₁ ![0] π₁Star ∧
    π₁Star ∈ Set.extremePoints ℝ {π | cex2MILP.IsDualSubFeasible w₁ π} ∧
    π₂Star = ![91 / 10] ∧
    ¬ cex2MILP.IsDualSubFeasible w₂ π₂Star ∧
    π₂Star ∉ Set.extremePoints ℝ {π | cex2MILP.IsDualSubFeasible w₂ π} := by
  intro w₁ w₂ π₁Star π₂Star
  have hπ₁ : π₁Star = ![19 / 10] := by
    ext i; fin_cases i
    norm_num [π₁Star, cex2Basis_dualVec, cex2MILP_def, BiobjectiveMILP.weightedSecondCost_apply]
  have hπ₂ : π₂Star = ![91 / 10] := by
    ext i; fin_cases i
    norm_num [π₂Star, cex2Basis_dualVec, cex2MILP_def, BiobjectiveMILP.weightedSecondCost_apply]
  have hFeas₁ : cex2MILP.IsDualSubFeasible w₁ π₁Star := by
    rw [BiobjectiveMILP.isDualSubFeasible_iff, hπ₁]
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i; norm_num
    · fin_cases k <;>
        norm_num [w₁, cex2MILP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          BiobjectiveMILP.weightedSecondCost_apply]
  have hOpt₁ : cex2MILP.IsDualSubOptimal w₁ ![0] π₁Star := by
    rw [BiobjectiveMILP.isDualSubOptimal_iff]
    refine ⟨hFeas₁, fun π' hπ' ↦ ?_⟩
    rw [BiobjectiveMILP.isDualSubFeasible_iff] at hπ'
    have hk := hπ'.2 0
    simp only [w₁, cex2MILP_def, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      BiobjectiveMILP.weightedSecondCost_apply] at hk
    rw [BiobjectiveMILP.dualSubObj_apply, BiobjectiveMILP.dualSubObj_apply, hπ₁]
    simp only [cex2MILP_def, Matrix.zero_mulVec, sub_zero, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, one_mul]
    linarith
  have hExt₁ : π₁Star ∈ Set.extremePoints ℝ {π | cex2MILP.IsDualSubFeasible w₁ π} := by
    rw [cex2_dualFeasibleSet_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff]
    refine ⟨(cex2_dualFeasibleSet_eq_polyhedron w₁).subset hFeas₁, fun u hu ↦ ?_⟩
    have hAct : (Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2) ∈
        TauCeti.activeSet cex2DualPolyF (cex2DualPolyC w₁) π₁Star := by
      rw [TauCeti.mem_activeSet, hπ₁]
      norm_num [w₁, cex2DualPolyF, cex2DualPolyC, cex2MILP_def,
        BiobjectiveMILP.weightedSecondCost_apply]
    have hu0 := hu (Sum.inr 0) hAct
    simp only [cex2DualPolyF, cex2MILP_def, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul, neg_eq_zero] at hu0
    ext i
    fin_cases i
    exact hu0
  have hNotFeas₂ : ¬ cex2MILP.IsDualSubFeasible w₂ π₂Star := by
    rw [BiobjectiveMILP.isDualSubFeasible_iff, hπ₂]
    intro hFeas₂
    have hk := hFeas₂.2 1
    norm_num [w₂, cex2MILP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      BiobjectiveMILP.weightedSecondCost_apply] at hk
  have hNotExt₂ : π₂Star ∉ Set.extremePoints ℝ {π | cex2MILP.IsDualSubFeasible w₂ π} :=
    fun hMem ↦ hNotFeas₂ (extremePoints_subset hMem)
  exact ⟨cex2MILP_isStandardNonneg, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hπ₁, hOpt₁, hExt₁, hπ₂, hNotFeas₂, hNotExt₂⟩

end BasisExtremePointNonPersistence

/-! ### 3. Insufficiency of dual multiplier nonnegativity alone -/

section NonnegDualInsufficient

/-- Combining `π₁ = cex2Basis.dualVec cex2MILP.c₁` and `π₂ = cex2Basis.dualVec cex2MILP.c₂` at
`w₂ = 1 / 10` yields `π' = ![91 / 10] > 0`, which satisfies componentwise nonnegativity yet
has negative dual slack `-72 / 10 < 0` on the second variable and produces an invalid optimality cut
exceeding the true second-stage recourse cost `19 / 10 < 91 / 10`. -/
theorem erratum3_nonneg_pi_alone_invalid_cut :
    let π₁ := cex2Basis.dualVec cex2MILP.c₁
    let π₂ := cex2Basis.dualVec cex2MILP.c₂
    let w₂ : ℝ := 1 / 10
    let π' := w₂ • π₁ + (1 - w₂) • π₂
    w₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
    π' = ![91 / 10] ∧
    (∀ i, 0 < π' i) ∧
    (∀ i, 0 ≤ π' i) ∧
    cex2Basis.slackVec (cex2MILP.weightedSecondCost w₂) 1 = -72 / 10 ∧
    cex2Basis.slackVec (cex2MILP.weightedSecondCost w₂) 1 < 0 ∧
    ¬ cex2MILP.IsDualSubFeasible w₂ π' ∧
    cex2MILP.IsGePrimalFeasible ![0] ![0, 1] ∧
    cex2MILP.weightedSecondCost w₂ ⬝ᵥ ![0, 1] = 19 / 10 ∧
    cex2MILP.dualSubObj ![0] π' = 91 / 10 ∧
    cex2MILP.weightedSecondCost w₂ ⬝ᵥ ![0, 1] < cex2MILP.dualSubObj ![0] π' ∧
    ¬ cex2MILP.IsMasterFeasible (fun _ : Unit ↦ π') (fun _ : Empty ↦ 0)
      ![0] (cex2MILP.weightedSecondCost w₂ ⬝ᵥ ![0, 1]) := by
  intro π₁ π₂ w₂ π'
  have hπ' : π' = ![91 / 10] := by
    ext i; fin_cases i
    norm_num [π', π₁, π₂, cex2Basis_dualVec, cex2MILP_def]
  have hSlack : cex2Basis.slackVec (cex2MILP.weightedSecondCost w₂) 1 = -72 / 10 := by
    rw [cex2Basis_slackVec]
    norm_num [w₂, cex2MILP_def, BiobjectiveMILP.weightedSecondCost_apply]
  have hNotFeas : ¬ cex2MILP.IsDualSubFeasible w₂ π' := by
    rw [BiobjectiveMILP.isDualSubFeasible_iff, hπ']
    intro hFeas
    have hk := hFeas.2 1
    norm_num [w₂, cex2MILP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      BiobjectiveMILP.weightedSecondCost_apply] at hk
  have hPrimal : cex2MILP.IsGePrimalFeasible ![0] ![0, 1] := by
    rw [BiobjectiveMILP.isGePrimalFeasible_iff]
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i
      norm_num [cex2MILP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, natToReal_apply]
    · fin_cases k <;> norm_num
  have hCost : cex2MILP.weightedSecondCost w₂ ⬝ᵥ ![0, 1] = 19 / 10 := by
    norm_num [w₂, cex2MILP_def, dotProduct, Fin.sum_univ_two,
      BiobjectiveMILP.weightedSecondCost_apply]
  have hDualObj : cex2MILP.dualSubObj ![0] π' = 91 / 10 := by
    rw [BiobjectiveMILP.dualSubObj_apply, hπ']
    norm_num [cex2MILP_def, Matrix.mulVec, dotProduct, natToReal_apply]
  have hNotMaster :
      ¬ cex2MILP.IsMasterFeasible (fun _ : Unit ↦ π') (fun _ : Empty ↦ 0)
        ![0] (cex2MILP.weightedSecondCost w₂ ⬝ᵥ ![0, 1]) := by
    rw [BiobjectiveMILP.isMasterFeasible_iff]
    intro hMaster
    have hp := hMaster.1 ()
    rw [← BiobjectiveMILP.dualSubObj_apply, hDualObj, hCost] at hp
    norm_num at hp
  refine ⟨⟨by norm_num, by norm_num⟩, hπ', fun i ↦ ?_, fun i ↦ ?_, hSlack, ?_, hNotFeas,
    hPrimal, hCost, hDualObj, ?_, hNotMaster⟩
  · fin_cases i; rw [hπ']; norm_num
  · fin_cases i; rw [hπ']; norm_num
  · linarith
  · linarith

end NonnegDualInsufficient

/-! ### 4. Unboundedness and coupled-dual gap in the literal Appendix A SCND dual -/

section LiteralScndDualCounterexamples

/-- Concrete single-facility-per-echelon SCND instance with strictly positive parameters except
`minVolume = 0`, `maxCapacity = 2`, `maxPlants = 1`, and `maxDCs = 1`. -/
def cex4UnboundedSCND : SupplyChainInstance Unit Unit Unit Unit Unit Unit where
  fixedOpenCost := fun _ _ ↦ 1
  supplierProcCost := fun _ ↦ 1
  facilityProcCost := fun _ _ ↦ 1
  supplierCap := fun _ ↦ 1
  facilityCap := fun _ ↦ 1
  fixedTransportCost := fun _ _ ↦ 1
  varTransportCost := fun _ _ ↦ 1
  minVolume := fun _ _ ↦ 0
  maxCapacity := fun _ _ ↦ 2
  supplierEmission := fun _ ↦ 1
  facilityEmission := fun _ _ ↦ 1
  transportEmission := fun _ _ ↦ 1
  demand := fun _ ↦ 1
  maxPlants := 1
  maxDCs := 1

/-- Definitional unfolding of `cex4UnboundedSCND`. -/
lemma cex4UnboundedSCND_def :
    cex4UnboundedSCND =
      ⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1,
        fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 2, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
        fun _ ↦ 1, 1, 1⟩ := by rfl

/-- `cex4UnboundedSCND` satisfies `SupplyChainInstance.IsNonneg`. -/
theorem cex4UnboundedSCND_isNonneg : cex4UnboundedSCND.IsNonneg := by
  rw [SupplyChainInstance.isNonneg_iff]
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;> norm_num [cex4UnboundedSCND_def]

/-- Primal-feasible unit-flow schedule on `cex4UnboundedSCND`. -/
def cex4UnboundedSchedule : SupplyChainSchedule Unit Unit Unit Unit Unit Unit where
  openFacility := fun _ _ ↦ true
  selectMode := fun _ _ ↦ true
  flow := fun _ _ ↦ 1
  processed := fun _ _ ↦ 1

/-- Definitional unfolding of `cex4UnboundedSchedule`. -/
lemma cex4UnboundedSchedule_def :
    cex4UnboundedSchedule =
      ⟨fun _ _ ↦ true, fun _ _ ↦ true, fun _ _ ↦ 1, fun _ _ ↦ 1⟩ := by rfl

/-- `cex4UnboundedSchedule` is primal feasible for `cex4UnboundedSCND`. -/
theorem cex4UnboundedSchedule_isFeasible :
    IsScndFeasible cex4UnboundedSCND cex4UnboundedSchedule := by
  rw [isScndFeasible_iff, isScndFirstStageFeasible_iff, isScndSecondStageFeasible_iff]
  refine ⟨⟨fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩,
    ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩⟩ <;>
    norm_num [cex4UnboundedSCND_def, cex4UnboundedSchedule_def]

/-- On the primal-feasible nonnegative instance `cex4UnboundedSCND` at weight `w = 1 / 2`, the
literal Appendix A dual subproblem is unbounded above because `alpha11` enters the third dual
constraint with a minus sign and does not appear in `literalScndDualObj`. -/
theorem erratum4_literal_scnd_dual_unbounded_with_primal_feasible :
    cex4UnboundedSCND.IsNonneg ∧
    IsScndFeasible cex4UnboundedSCND cex4UnboundedSchedule ∧
    ∀ M : ℝ, ∃ dual : LiteralScndDualVar Unit Unit Unit Unit Unit Unit,
      IsLiteralScndDualFeasible cex4UnboundedSCND (1 / 2) dual ∧
      M ≤ literalScndDualObj cex4UnboundedSCND
        cex4UnboundedSchedule.openFacility cex4UnboundedSchedule.selectMode dual := by
  refine ⟨cex4UnboundedSCND_isNonneg, cex4UnboundedSchedule_isFeasible, fun M ↦ ?_⟩
  let t : ℝ := max M 0
  have ht0 : 0 ≤ t := le_max_right M 0
  have htM : M ≤ t := le_max_left M 0
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ t, fun _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0,
    fun _ _ _ ↦ t⟩, ?_, ?_⟩
  · rw [isLiteralScndDualFeasible_iff]
    refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ ↦ ht0, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ ht0⟩ <;>
      norm_num [cex4UnboundedSCND_def]
  · rw [literalScndDualObj_def]
    simpa [cex4UnboundedSCND_def, cex4UnboundedSchedule_def] using htM

/-- Concrete single-facility-per-echelon SCND instance with `minVolume = 0 < maxCapacity = 1` and
`demand = 1` where every arc upper capacity constraint is tight on the unit-flow schedule. -/
def cex4GapSCND : SupplyChainInstance Unit Unit Unit Unit Unit Unit where
  fixedOpenCost := fun _ _ ↦ 1
  supplierProcCost := fun _ ↦ 1
  facilityProcCost := fun _ _ ↦ 1
  supplierCap := fun _ ↦ 1
  facilityCap := fun _ ↦ 1
  fixedTransportCost := fun _ _ ↦ 1
  varTransportCost := fun a _ ↦
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) a
  minVolume := fun _ _ ↦ 0
  maxCapacity := fun _ _ ↦ 1
  supplierEmission := fun _ ↦ 1
  facilityEmission := fun _ _ ↦ 1
  transportEmission := fun a _ ↦
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)) a
  demand := fun _ ↦ 1
  maxPlants := 1
  maxDCs := 1

/-- Definitional unfolding of `cex4GapSCND`. -/
lemma cex4GapSCND_def :
    cex4GapSCND =
      ⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1,
        fun a _ ↦ Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) a,
        fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1,
        fun a _ ↦ Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)) a,
        fun _ ↦ 1, 1, 1⟩ := by rfl

/-- `cex4GapSCND` satisfies `SupplyChainInstance.IsNonneg`. -/
theorem cex4GapSCND_isNonneg : cex4GapSCND.IsNonneg := by
  rw [SupplyChainInstance.isNonneg_iff]
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ ?_, fun a _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ ?_, fun a _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    (try rcases a with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
    norm_num [cex4GapSCND_def]

/-- Primal-feasible unit-flow schedule on `cex4GapSCND` attaining tight arc upper capacities
`flow a () = maxCapacity a () = 1`. -/
def cex4GapSchedule : SupplyChainSchedule Unit Unit Unit Unit Unit Unit where
  openFacility := fun _ _ ↦ true
  selectMode := fun _ _ ↦ true
  flow := fun _ _ ↦ 1
  processed := fun _ _ ↦ 1

/-- Definitional unfolding of `cex4GapSchedule`. -/
lemma cex4GapSchedule_def :
    cex4GapSchedule =
      ⟨fun _ _ ↦ true, fun _ _ ↦ true, fun _ _ ↦ 1, fun _ _ ↦ 1⟩ := by rfl

/-- `cex4GapSchedule` is primal feasible for `cex4GapSCND`. -/
theorem cex4GapSchedule_isFeasible : IsScndFeasible cex4GapSCND cex4GapSchedule := by
  rw [isScndFeasible_iff, isScndFirstStageFeasible_iff, isScndSecondStageFeasible_iff]
  refine ⟨⟨fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩,
    ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩⟩ <;>
    norm_num [cex4GapSCND_def, cex4GapSchedule_def]

/-- Weighted second-stage objective of `cex4GapSchedule` on `cex4GapSCND` at `w = 1 / 4` equals
`13 / 2`. -/
theorem cex4GapSchedule_weightedSecondStageCost :
    (1 / 4 : ℝ) * scndSecondStageCost cex4GapSCND cex4GapSchedule +
      (1 - 1 / 4 : ℝ) * scndEmissionObj cex4GapSCND cex4GapSchedule = 13 / 2 := by
  rw [scndSecondStageCost_def, scndEmissionObj_def]
  simp only [Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
  norm_num [cex4GapSCND_def, cex4GapSchedule_def]

/-- Exact LP dual witness for `cex4GapSCND` at `w = 1 / 4` with strictly positive arc upper
capacity shadow price `arcUpperDual (Sum.inl ((), ())) () = 1 > 0` attaining the true weighted
second-stage value `13 / 2`. -/
theorem cex4GapSCND_exactDual_attains_opt :
    ∃ exactDual : ScndDualVar Unit Unit Unit Unit Unit Unit,
      IsScndDualFeasible cex4GapSCND (1 / 4) exactDual ∧
      0 < exactDual.arcUpperDual (Sum.inl ((), ())) () ∧
      scndDualObj cex4GapSCND cex4GapSchedule.openFacility cex4GapSchedule.selectMode
        exactDual = 13 / 2 := by
  refine ⟨⟨fun _ ↦ 4, fun _ ↦ 6, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 15 / 2, fun _ ↦ 0,
    fun _ _ ↦ 0, fun a _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) a, fun _ _ ↦ 0⟩,
    ?_, ?_, ?_⟩
  · rw [isScndDualFeasible_iff]
    refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ ↦ ?_, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun a _ ↦ ?_, fun _ _ ↦ le_rfl⟩ <;>
      (try rcases a with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      norm_num [cex4GapSCND_def]
  · norm_num
  · rw [scndDualObj_def]
    simp only [Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
    norm_num [cex4GapSCND_def, cex4GapSchedule_def]

/-- Every second-stage feasible schedule on `cex4GapSCND` has weighted second-stage objective at
least `13 / 2` at weight `w = 1 / 4`, certifying that `cex4GapSchedule` attains the exact
second-stage optimal value `13 / 2`. -/
theorem cex4GapSCND_secondStage_opt :
    ∀ sol' : SupplyChainSchedule Unit Unit Unit Unit Unit Unit,
      IsScndSecondStageFeasible cex4GapSCND sol' →
      13 / 2 ≤ (1 / 4 : ℝ) * scndSecondStageCost cex4GapSCND sol' +
        (1 - 1 / 4 : ℝ) * scndEmissionObj cex4GapSCND sol' := by
  intro sol' hPrimal
  let exactDual0 : ScndDualVar Unit Unit Unit Unit Unit Unit :=
    ⟨fun _ ↦ 3, fun _ ↦ 5, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 13 / 2, fun _ ↦ 0,
      fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  have hDual0 : IsScndDualFeasible cex4GapSCND (1 / 4) exactDual0 := by
    rw [isScndDualFeasible_iff]
    refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ ↦ ?_, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩ <;>
      norm_num [exactDual0, cex4GapSCND_def]
  have hWeak := scndDualObj_le_weighted_secondStageCost hPrimal hDual0
  have hVal :
      scndDualObj cex4GapSCND sol'.openFacility sol'.selectMode exactDual0 = 13 / 2 := by
    rw [scndDualObj_def]
    simp only [exactDual0, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
    norm_num [cex4GapSCND_def]
  linarith

/-- Even when `alpha9 = 0`, `alpha10 = 0`, `alpha11 = 0`, and `alpha8Arc = 0`, the literal
Appendix A dual remains unbounded above on `cex4GapSCND` because `alpha8DC` appears in the DC
processing constraint without appearing in `literalScndDualObj`. -/
theorem erratum4_dc_capacity_symbol_split_unbounded :
    ∀ M : ℝ, ∃ dual : LiteralScndDualVar Unit Unit Unit Unit Unit Unit,
      IsLiteralScndDualFeasible cex4GapSCND (1 / 4) dual ∧
      dual.alpha9 = 0 ∧
      dual.alpha10 = 0 ∧
      dual.alpha11 = 0 ∧
      (∀ a m, dual.alpha8Arc a m = 0) ∧
      (∀ j t, 0 ≤ dual.alpha7 j t) ∧
      M ≤ literalScndDualObj cex4GapSCND
        cex4GapSchedule.openFacility cex4GapSchedule.selectMode dual := by
  intro M
  let t : ℝ := max M 0
  have ht0 : 0 ≤ t := le_max_right M 0
  have htM : M ≤ t := le_max_left M 0
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ t, fun _ ↦ 0, fun _ ↦ t, fun _ ↦ t, fun _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ t, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0,
    fun _ _ _ ↦ 0⟩, ?_, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, ?_⟩
  · rw [isLiteralScndDualFeasible_iff]
    refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ ↦ ht0, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ ht0,
      fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩ <;>
      norm_num [cex4GapSCND_def]
  · rw [literalScndDualObj_def]
    simpa [cex4GapSCND_def, cex4GapSchedule_def] using htM

/-- Once the DC capacity dual symbol `alpha8DC` in the literal Appendix A constraints is aligned
with `alpha7 (Sum.inr _)` (and `0 ≤ alpha7`), any `LiteralScndDualVar` on `cex4GapSCND` at
`w = 1 / 4` with `alpha9 = 0`, `alpha10 = 0`, `alpha11 = 0`, and `0 ≤ alpha8Arc` has objective
at most `11 / 2`, leaving a strict gap below the true second-stage optimal value `13 / 2` due to
the printed weight typo `v_{kl}^m + w * r_{kl}^m` (instead of `w * v_{kl}^m + (1 - w) * r_{kl}^m`)
in the third dual constraint. -/
theorem erratum4_weight_typo_strict_gap :
    cex4GapSCND.IsNonneg ∧
    IsScndFeasible cex4GapSCND cex4GapSchedule ∧
    (∀ sol' : SupplyChainSchedule Unit Unit Unit Unit Unit Unit,
      IsScndSecondStageFeasible cex4GapSCND sol' →
      13 / 2 ≤ (1 / 4 : ℝ) * scndSecondStageCost cex4GapSCND sol' +
        (1 - 1 / 4 : ℝ) * scndEmissionObj cex4GapSCND sol') ∧
    ∀ dual : LiteralScndDualVar Unit Unit Unit Unit Unit Unit,
      IsLiteralScndDualFeasible cex4GapSCND (1 / 4) dual →
      dual.alpha9 = 0 →
      dual.alpha10 = 0 →
      dual.alpha11 = 0 →
      (∀ a m, 0 ≤ dual.alpha8Arc a m) →
      (∀ j t, 0 ≤ dual.alpha7 j t) →
      (∀ k t, dual.alpha8DC k t = dual.alpha7 (Sum.inr k) t) →
      literalScndDualObj cex4GapSCND
        cex4GapSchedule.openFacility cex4GapSchedule.selectMode dual ≤ 11 / 2 ∧
      (11 / 2 : ℝ) <
        (1 / 4 : ℝ) * scndSecondStageCost cex4GapSCND cex4GapSchedule +
          (1 - 1 / 4 : ℝ) * scndEmissionObj cex4GapSCND cex4GapSchedule := by
  refine ⟨cex4GapSCND_isNonneg, cex4GapSchedule_isFeasible, cex4GapSCND_secondStage_opt,
    fun dual hFeas h9 h10 h11 h8Arc _ h8DC ↦ ?_⟩
  rw [isLiteralScndDualFeasible_iff] at hFeas
  have hc1 := hFeas.1 () () ()
  have hc2 := hFeas.2.1 () () ()
  have hc3 := hFeas.2.2.1 () () ()
  have hc4 := hFeas.2.2.2.1 () ()
  have hc5 := hFeas.2.2.2.2.1 () ()
  rw [h9] at hc1
  rw [h10] at hc2
  rw [h11] at hc3
  rw [h8DC] at hc5
  norm_num [cex4GapSCND_def] at hc1 hc2 hc3 hc4 hc5
  have hBound :
      dual.alpha5 () - dual.alpha6 () -
        dual.alpha7 (Sum.inl ()) () - dual.alpha7 (Sum.inr ()) () ≤ 11 / 2 := by
    linarith
  have ha1 : 0 ≤ dual.alpha8Arc (Sum.inl ((), ())) () := h8Arc _ _
  have ha2 : 0 ≤ dual.alpha8Arc (Sum.inr (Sum.inl ((), ()))) () := h8Arc _ _
  have ha3 : 0 ≤ dual.alpha8Arc (Sum.inr (Sum.inr ((), ()))) () := h8Arc _ _
  have hObjLe :
      literalScndDualObj cex4GapSCND
        cex4GapSchedule.openFacility cex4GapSchedule.selectMode dual ≤ 11 / 2 := by
    rw [literalScndDualObj_def]
    simp only [Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
    norm_num [cex4GapSCND_def, cex4GapSchedule_def]
    linarith
  refine ⟨hObjLe, ?_⟩
  rw [cex4GapSchedule_weightedSecondStageCost]
  norm_num

/-- Two-supplier SCND instance (`I = Bool`) with `demand = 2`, a cheap arc from supplier `false`
capped at `maxCapacity = 1`, an expensive arc from supplier `true` with `maxCapacity = 2`, and zero
variable transport cost/emission (`varTransportCost = 0`, `transportEmission = 0`), isolating the
coupled arc dual defect from the third-constraint weight typo. -/
def cex4ArcGapSCND : SupplyChainInstance Bool Unit Unit Unit Unit Unit where
  fixedOpenCost := fun _ _ ↦ 1
  supplierProcCost := fun i ↦ if i then 2 else 0
  facilityProcCost := fun _ _ ↦ 1
  supplierCap := fun _ ↦ 4
  facilityCap := fun _ ↦ 4
  fixedTransportCost := fun _ _ ↦ 1
  varTransportCost := fun _ _ ↦ 0
  minVolume := fun _ _ ↦ 0
  maxCapacity := fun a _ ↦ match a with | Sum.inl (false, _) => 1 | _ => 2
  supplierEmission := fun i ↦ if i then 2 else 0
  facilityEmission := fun _ _ ↦ 1
  transportEmission := fun _ _ ↦ 0
  demand := fun _ ↦ 2
  maxPlants := 1
  maxDCs := 1

/-- Definitional unfolding of `cex4ArcGapSCND`. -/
lemma cex4ArcGapSCND_def :
    cex4ArcGapSCND =
      ⟨fun _ _ ↦ 1, fun i ↦ if i then 2 else 0, fun _ _ ↦ 1, fun _ ↦ 4, fun _ ↦ 4,
        fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 0,
        fun a _ ↦ match a with | Sum.inl (false, _) => 1 | _ => 2,
        fun i ↦ if i then 2 else 0, fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ 2, 1, 1⟩ := by rfl

/-- `cex4ArcGapSCND` satisfies `SupplyChainInstance.IsNonneg`. -/
theorem cex4ArcGapSCND_isNonneg : cex4ArcGapSCND.IsNonneg := by
  rw [SupplyChainInstance.isNonneg_iff]
  refine ⟨fun _ _ ↦ ?_, fun i ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun a _ ↦ ?_, fun i ↦ ?_,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    (try cases i) <;>
    (try rcases a with ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
    norm_num [cex4ArcGapSCND_def]

/-- Primal-feasible schedule on `cex4ArcGapSCND` routing `1` unit from each supplier (`flow = 1` on
both supplier arcs, `2` downstream) with the cheap supplier arc upper capacity binding at `1`. -/
def cex4ArcGapSchedule : SupplyChainSchedule Bool Unit Unit Unit Unit Unit where
  openFacility := fun _ _ ↦ true
  selectMode := fun _ _ ↦ true
  flow := fun a _ ↦ match a with | Sum.inl _ => 1 | Sum.inr _ => 2
  processed := fun _ _ ↦ 2

/-- Definitional unfolding of `cex4ArcGapSchedule`. -/
lemma cex4ArcGapSchedule_def :
    cex4ArcGapSchedule =
      ⟨fun _ _ ↦ true, fun _ _ ↦ true,
        fun a _ ↦ match a with | Sum.inl _ => 1 | Sum.inr _ => 2, fun _ _ ↦ 2⟩ := by rfl

/-- `cex4ArcGapSchedule` is primal feasible for `cex4ArcGapSCND`. -/
theorem cex4ArcGapSchedule_isFeasible : IsScndFeasible cex4ArcGapSCND cex4ArcGapSchedule := by
  rw [isScndFeasible_iff, isScndFirstStageFeasible_iff, isScndSecondStageFeasible_iff]
  refine ⟨⟨fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩,
    ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
      fun i ↦ ?_, fun _ _ ↦ ?_, fun a _ ↦ ?_, fun a _ ↦ ?_, fun a _ ↦ ?_, fun _ _ ↦ ?_⟩⟩ <;>
    (try cases i) <;>
    (try rcases a with ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
    norm_num [cex4ArcGapSCND_def, cex4ArcGapSchedule_def]

/-- Weighted second-stage objective of `cex4ArcGapSchedule` on `cex4ArcGapSCND` at `w = 1 / 2`
equals `6`. -/
theorem cex4ArcGapSchedule_weightedSecondStageCost :
    (1 / 2 : ℝ) * scndSecondStageCost cex4ArcGapSCND cex4ArcGapSchedule +
      (1 - 1 / 2 : ℝ) * scndEmissionObj cex4ArcGapSCND cex4ArcGapSchedule = 6 := by
  rw [scndSecondStageCost_def, scndEmissionObj_def]
  simp only [Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
  norm_num [cex4ArcGapSCND_def, cex4ArcGapSchedule_def]

/-- Exact LP dual witness for `cex4ArcGapSCND` at `w = 1 / 2` with strictly positive arc upper
capacity shadow price `arcUpperDual (Sum.inl (false, ())) () = 2 > 0` attaining the true
weighted second-stage value `6`. -/
theorem cex4ArcGapSCND_exactDual_attains_opt :
    ∃ exactDual : ScndDualVar Bool Unit Unit Unit Unit Unit,
      IsScndDualFeasible cex4ArcGapSCND (1 / 2) exactDual ∧
      0 < exactDual.arcUpperDual (Sum.inl (false, ())) () ∧
      scndDualObj cex4ArcGapSCND cex4ArcGapSchedule.openFacility cex4ArcGapSchedule.selectMode
        exactDual = 6 := by
  refine ⟨⟨fun _ ↦ 3, fun _ ↦ 4, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 0,
    fun _ _ ↦ 0, fun a _ ↦ match a with | Sum.inl (false, _) => 2 | _ => 0, fun _ _ ↦ 0⟩,
    ?_, ?_, ?_⟩
  · rw [isScndDualFeasible_iff]
    refine ⟨fun i _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ ↦ ?_, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun a _ ↦ ?_, fun _ _ ↦ le_rfl⟩ <;>
      (try cases i) <;>
      (try rcases a with ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      norm_num [cex4ArcGapSCND_def]
  · norm_num
  · rw [scndDualObj_def]
    simp only [Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
    norm_num [cex4ArcGapSCND_def, cex4ArcGapSchedule_def]

/-- Every second-stage feasible schedule on `cex4ArcGapSCND` has weighted second-stage objective at
least `6` at weight `w = 1 / 2`, certifying that `cex4ArcGapSchedule` attains the exact
second-stage optimal value `6`. -/
theorem cex4ArcGapSCND_secondStage_opt :
    ∀ sol' : SupplyChainSchedule Bool Unit Unit Unit Unit Unit,
      IsScndSecondStageFeasible cex4ArcGapSCND sol' →
      6 ≤ (1 / 2 : ℝ) * scndSecondStageCost cex4ArcGapSCND sol' +
        (1 - 1 / 2 : ℝ) * scndEmissionObj cex4ArcGapSCND sol' := by
  intro sol' hPrimal
  let exactDual : ScndDualVar Bool Unit Unit Unit Unit Unit :=
    ⟨fun _ ↦ 3, fun _ ↦ 4, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 0,
      fun _ _ ↦ 0, fun a _ ↦ match a with | Sum.inl (false, _) => 2 | _ => 0, fun _ _ ↦ 0⟩
  have hDual : IsScndDualFeasible cex4ArcGapSCND (1 / 2) exactDual := by
    rw [isScndDualFeasible_iff]
    refine ⟨fun i _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ ↦ ?_, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun a _ ↦ ?_, fun _ _ ↦ le_rfl⟩ <;>
      (try cases i) <;>
      (try rcases a with ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      norm_num [exactDual, cex4ArcGapSCND_def]
  have hWeak := scndDualObj_le_weighted_secondStageCost hPrimal hDual
  have hVal :
      6 ≤ scndDualObj cex4ArcGapSCND sol'.openFacility sol'.selectMode exactDual := by
    rw [scndDualObj_def]
    simp only [exactDual, Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    cases hMode : sol'.selectMode (Sum.inl (false, ())) () <;>
      norm_num [cex4ArcGapSCND_def, hMode]
  linarith

/-- On the two-supplier instance `cex4ArcGapSCND` at `w = 1 / 2` (where `varTransportCost = 0` and
`transportEmission = 0`, so the literal third-constraint weight typo does not arise), coupling the
arc upper and lower dual multipliers—either as `arcUpperDual = arcLowerDual` in `ScndDualVar` or
via `alpha8Arc ≥ 0` in `LiteralScndDualVar` with `alpha9 = alpha10 = alpha11 = 0` and `alpha8DC =
alpha7 (Sum.inr _)`—caps the dual objective at `4`, leaving a strict duality gap below the exact
second-stage optimal value `6` attained with `0 < arcUpperDual (Sum.inl (false, ())) ()`. -/
theorem erratum4_coupled_arc_dual_strict_gap :
    cex4ArcGapSCND.IsNonneg ∧
    IsScndFeasible cex4ArcGapSCND cex4ArcGapSchedule ∧
    (∀ sol' : SupplyChainSchedule Bool Unit Unit Unit Unit Unit,
      IsScndSecondStageFeasible cex4ArcGapSCND sol' →
      6 ≤ (1 / 2 : ℝ) * scndSecondStageCost cex4ArcGapSCND sol' +
        (1 - 1 / 2 : ℝ) * scndEmissionObj cex4ArcGapSCND sol') ∧
    (∀ dual : ScndDualVar Bool Unit Unit Unit Unit Unit,
      IsScndDualFeasible cex4ArcGapSCND (1 / 2) dual →
      (∀ a m, dual.arcUpperDual a m = dual.arcLowerDual a m) →
      scndDualObj cex4ArcGapSCND
        cex4ArcGapSchedule.openFacility cex4ArcGapSchedule.selectMode dual ≤ 4) ∧
    ∀ dual : LiteralScndDualVar Bool Unit Unit Unit Unit Unit,
      IsLiteralScndDualFeasible cex4ArcGapSCND (1 / 2) dual →
      dual.alpha9 = 0 →
      dual.alpha10 = 0 →
      dual.alpha11 = 0 →
      (∀ a m, 0 ≤ dual.alpha8Arc a m) →
      (∀ j t, 0 ≤ dual.alpha7 j t) →
      (∀ k t, dual.alpha8DC k t = dual.alpha7 (Sum.inr k) t) →
      literalScndDualObj cex4ArcGapSCND
        cex4ArcGapSchedule.openFacility cex4ArcGapSchedule.selectMode dual ≤ 4 ∧
      (4 : ℝ) <
        (1 / 2 : ℝ) * scndSecondStageCost cex4ArcGapSCND cex4ArcGapSchedule +
          (1 - 1 / 2 : ℝ) * scndEmissionObj cex4ArcGapSCND cex4ArcGapSchedule := by
  refine ⟨cex4ArcGapSCND_isNonneg, cex4ArcGapSchedule_isFeasible, cex4ArcGapSCND_secondStage_opt,
    ?_, fun dual hFeas h9 h10 h11 h8Arc h7 h8DC ↦ ?_⟩
  · intro dual hFeas hCoupled
    have hc1 := hFeas.arcIJ_le false () ()
    have hc2 := hFeas.arcJK_le () () ()
    have hc3 := hFeas.arcKL_le () () ()
    have hc4 := hFeas.plantProc_le () ()
    have hc5 := hFeas.dcProc_le () ()
    rw [hCoupled] at hc1 hc2 hc3
    norm_num [cex4ArcGapSCND_def] at hc1 hc2 hc3 hc4 hc5
    have hsFalse := hFeas.supplierCapDual_nonneg false
    have hsTrue := hFeas.supplierCapDual_nonneg true
    have hfJ := hFeas.facilityCapDual_nonneg (Sum.inl ()) ()
    have hfK := hFeas.facilityCapDual_nonneg (Sum.inr ()) ()
    have haFalse := hFeas.arcLowerDual_nonneg (Sum.inl (false, ())) ()
    have haTrue := hFeas.arcLowerDual_nonneg (Sum.inl (true, ())) ()
    have haJK := hFeas.arcLowerDual_nonneg (Sum.inr (Sum.inl ((), ()))) ()
    have haKL := hFeas.arcLowerDual_nonneg (Sum.inr (Sum.inr ((), ()))) ()
    rw [scndDualObj_def]
    simp only [Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hCoupled]
    norm_num [cex4ArcGapSCND_def, cex4ArcGapSchedule_def]
    linarith
  · rw [isLiteralScndDualFeasible_iff] at hFeas
    have hc1 := hFeas.1 false () ()
    have hc2 := hFeas.2.1 () () ()
    have hc3 := hFeas.2.2.1 () () ()
    have hc4 := hFeas.2.2.2.1 () ()
    have hc5 := hFeas.2.2.2.2.1 () ()
    rw [h9] at hc1
    rw [h10] at hc2
    rw [h11] at hc3
    rw [h8DC] at hc5
    norm_num [cex4ArcGapSCND_def] at hc1 hc2 hc3 hc4 hc5
    have hsFalse : 0 ≤ dual.alpha6 false := hFeas.2.2.2.2.2.2.1 false
    have hsTrue : 0 ≤ dual.alpha6 true := hFeas.2.2.2.2.2.2.1 true
    have hfJ : 0 ≤ dual.alpha7 (Sum.inl ()) () := h7 (Sum.inl ()) ()
    have hfK : 0 ≤ dual.alpha7 (Sum.inr ()) () := h7 (Sum.inr ()) ()
    have haFalse : 0 ≤ dual.alpha8Arc (Sum.inl (false, ())) () := h8Arc _ _
    have haTrue : 0 ≤ dual.alpha8Arc (Sum.inl (true, ())) () := h8Arc _ _
    have haJK : 0 ≤ dual.alpha8Arc (Sum.inr (Sum.inl ((), ()))) () := h8Arc _ _
    have haKL : 0 ≤ dual.alpha8Arc (Sum.inr (Sum.inr ((), ()))) () := h8Arc _ _
    have hObjLe :
        literalScndDualObj cex4ArcGapSCND
          cex4ArcGapSchedule.openFacility cex4ArcGapSchedule.selectMode dual ≤ 4 := by
      rw [literalScndDualObj_def]
      simp only [Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
      norm_num [cex4ArcGapSCND_def, cex4ArcGapSchedule_def]
      linarith
    refine ⟨hObjLe, ?_⟩
    rw [cex4ArcGapSchedule_weightedSecondStageCost]
    norm_num

end LiteralScndDualCounterexamples

end Papers.arxiv_2610_04070

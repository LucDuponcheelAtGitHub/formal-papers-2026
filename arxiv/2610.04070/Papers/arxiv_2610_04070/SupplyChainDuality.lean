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

public import Papers.arxiv_2610_04070.SupplyChainDefs
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.Multiobjective.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pareto Efficiency, Second-Stage Strong LP Duality, and Benchmark Witness for SCND

Formalizes Pareto efficiency of weighted-sum optima, the matrix inequality representation and
unconditional strong LP duality of the second-stage Benders subproblem, Benders cut validity
across first-stage decisions, and a concrete `(2, 2, 4, 10)` sustainable supply chain network
design (SCND) witness for Duleabom An, Chungmok Lee, and Sophie N. Parragh, "Accelerated Benders
decomposition for bi-objective mixed integer programming" (`arXiv:2610.04070`):

1. **Pareto efficiency of weighted-sum optima**: `scndWeightedObj_eq_weightedObj`,
   `scndParetoEfficient_of_weightedObj_min` for weights in `Set.Ioo (0 : ℝ) 1`, and
   `scndWeaklyParetoEfficient_of_weightedObj_min` for weights in `Set.Icc (0 : ℝ) 1`.
2. **Inequality LP representation and strong duality of the SCND subproblem**:
   `ScndPrimalVar`, `ScndDualRow`, `scndSubMatrix`, `scndSubRhs`, `scndSubCost`,
   `scnd_isIneqPrimalFeasible_iff`, `scndSubCost_dotProduct_eq`, `scndDualVarOfIneqDual`,
   `isScndDualFeasible_scndDualVarOfIneqDual`, `scndDualObj_scndDualVarOfIneqDual`,
   `ineqDualOfScndDualVar`, `isIneqDualFeasible_ineqDualOfScndDualVar`,
   `scndDualObj_ineqDualOfScndDualVar`, `scnd_subproblem_strong_duality_of_optimal`,
   `scnd_subproblem_strong_duality_of_dualFeasible`,
   `scnd_subproblem_strong_duality_of_feasible`, and `scnd_benders_cut_valid_across_firstStage`.
3. **Concrete `(2, 2, 4, 10)` SCND instance and witness**:
   `scndInstance22410`, `scndInstance22410_isNonneg`, `scndSchedule22410`,
   `isScndFeasible_scndSchedule22410`, `scndDual22410`, `isScndDualFeasible_scndDual22410`, and
   `scndDualObj_scndDual22410_pos`.

## Main declarations

- `Papers.arxiv_2610_04070.scndParetoEfficient_of_weightedObj_min`,
  `Papers.arxiv_2610_04070.scndWeaklyParetoEfficient_of_weightedObj_min`
- `Papers.arxiv_2610_04070.ScndPrimalVar`, `Papers.arxiv_2610_04070.ScndDualRow`,
  `Papers.arxiv_2610_04070.scndSubMatrix`, `Papers.arxiv_2610_04070.scndSubRhs`,
  `Papers.arxiv_2610_04070.scndSubCost`
- `Papers.arxiv_2610_04070.scnd_isIneqPrimalFeasible_iff`,
  `Papers.arxiv_2610_04070.scndSubCost_dotProduct_eq`
- `Papers.arxiv_2610_04070.scndDualVarOfIneqDual`,
  `Papers.arxiv_2610_04070.isScndDualFeasible_scndDualVarOfIneqDual`,
  `Papers.arxiv_2610_04070.scndDualObj_scndDualVarOfIneqDual`
- `Papers.arxiv_2610_04070.ineqDualOfScndDualVar`,
  `Papers.arxiv_2610_04070.isIneqDualFeasible_ineqDualOfScndDualVar`,
  `Papers.arxiv_2610_04070.scndDualObj_ineqDualOfScndDualVar`
- `Papers.arxiv_2610_04070.scnd_subproblem_strong_duality_of_optimal`,
  `Papers.arxiv_2610_04070.scnd_subproblem_strong_duality_of_feasible`,
  `Papers.arxiv_2610_04070.scnd_benders_cut_valid_across_firstStage`
- `Papers.arxiv_2610_04070.scndInstance22410`,
  `Papers.arxiv_2610_04070.scndInstance22410_isNonneg`,
  `Papers.arxiv_2610_04070.scndSchedule22410`,
  `Papers.arxiv_2610_04070.scndDual22410`

## Source correspondence

- Weighted-sum Pareto efficiency and Benders subproblem duality for SCND:
  `arXiv:2610.04070`, Section 2.1, Section 3.1, and Appendix A.
- `(2, 2, 4, 10)` sustainable supply chain network design test class:
  `arXiv:2610.04070`, Section 3.1.

## Formalization Notes

None in this module; see `Papers/arxiv_2610_04070/SupplyChainDefs.lean` and
`README.md#formalization-notes` for Appendix A dual subproblem notation discrepancies.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_04070

/-! ### 1. Pareto efficiency of weighted-sum optima for the SCND problem -/

section ScndParetoEfficiency

variable {I J K L M T : Type*}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype T]

/-- Bridges `scndWeightedObj S w sol` to `Multiobjective.weightedObj` on the bi-objective
cost-and-emission map `fun sol ↦ ![scndCostObj S sol, scndEmissionObj S sol]`. -/
theorem scndWeightedObj_eq_weightedObj
    (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (sol : SupplyChainSchedule I J K L M T) :
    scndWeightedObj S w sol =
      Multiobjective.weightedObj ![w, 1 - w]
        (fun s ↦ ![scndCostObj S s, scndEmissionObj S s]) sol := by
  rw [scndWeightedObj_def S w sol, Multiobjective.weightedObj_fin_two]
  rfl

/-- Any feasible minimizer of the weighted-sum SCND objective `scndWeightedObj S w` for an
interior weight `w ∈ Set.Ioo (0 : ℝ) 1` is Pareto efficient for `(scndCostObj, scndEmissionObj)`. -/
theorem scndParetoEfficient_of_weightedObj_min
    {S : SupplyChainInstance I J K L M T} {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    {solStar : SupplyChainSchedule I J K L M T} (hFeas : IsScndFeasible S solStar)
    (hMin : IsMinOn (scndWeightedObj S w) {sol | IsScndFeasible S sol} solStar) :
    Multiobjective.IsEfficient {sol | IsScndFeasible S sol}
      (fun sol ↦ ![scndCostObj S sol, scndEmissionObj S sol]) solStar := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj
    (w := ![w, 1 - w]) hFeas (fun i ↦ ?_) fun sol hsol ↦ ?_
  · fin_cases i
    · exact hw.1
    · exact sub_pos.mpr hw.2
  · rw [Set.mem_ofPred_eq, ← scndWeightedObj_eq_weightedObj, ← scndWeightedObj_eq_weightedObj]
    exact hMin hsol

/-- Any feasible minimizer of the weighted-sum SCND objective `scndWeightedObj S w` for a
closed-interval weight `w ∈ Set.Icc (0 : ℝ) 1` is weakly Pareto efficient for
`(scndCostObj, scndEmissionObj)`. -/
theorem scndWeaklyParetoEfficient_of_weightedObj_min
    {S : SupplyChainInstance I J K L M T} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {solStar : SupplyChainSchedule I J K L M T} (hFeas : IsScndFeasible S solStar)
    (hMin : IsMinOn (scndWeightedObj S w) {sol | IsScndFeasible S sol} solStar) :
    Multiobjective.IsWeaklyEfficient {sol | IsScndFeasible S sol}
      (fun sol ↦ ![scndCostObj S sol, scndEmissionObj S sol]) solStar := by
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj
    (w := ![w, 1 - w]) hFeas (fun i ↦ ?_) ?_ fun sol hsol ↦ ?_
  · fin_cases i
    · exact hw.1
    · exact sub_nonneg.mpr hw.2
  · rcases lt_or_ge 0 w with hwPos | hwNonpos
    · exact ⟨0, hwPos⟩
    · exact ⟨1, by dsimp; linarith⟩
  · rw [Set.mem_ofPred_eq, ← scndWeightedObj_eq_weightedObj, ← scndWeightedObj_eq_weightedObj]
    exact hMin hsol

end ScndParetoEfficiency

/-! ### 2. Inequality LP representation and strong duality of the SCND subproblem -/

section SubproblemMatrixRepresentation

/-- Finite primal variable index type for the SCND second-stage linear program, indexing
continuous arc-mode flows `(a, m)` and facility-technology processing quantities `(j, t)`. -/
abbrev ScndPrimalVar (I J K L M T : Type*) :=
  (SupplyChainArc I J K L × M) ⊕ ((J ⊕ K) × T)

/-- Finite inequality row index type for the SCND second-stage linear program, indexing
split plant/DC flow and processing equality rows together with customer demand, supplier
capacity, facility capacity, arc upper capacity, and arc lower threshold rows. -/
abbrev ScndDualRow (I J K L M T : Type*) :=
  J ⊕ J ⊕ K ⊕ K ⊕ J ⊕ J ⊕ K ⊕ K ⊕ L ⊕ I ⊕ ((J ⊕ K) × T) ⊕
    (SupplyChainArc I J K L × M) ⊕ (SupplyChainArc I J K L × M)

namespace ScndDualRow

variable {I J K L M T : Type*}

/-- Row index for the positive plant flow conservation inequality at plant `j`. -/
abbrev plantFlowPos (j : J) : ScndDualRow I J K L M T := Sum.inl j

/-- Row index for the negative plant flow conservation inequality at plant `j`. -/
abbrev plantFlowNeg (j : J) : ScndDualRow I J K L M T := Sum.inr (Sum.inl j)

/-- Row index for the positive DC flow conservation inequality at DC `k`. -/
abbrev dcFlowPos (k : K) : ScndDualRow I J K L M T := Sum.inr (Sum.inr (Sum.inl k))

/-- Row index for the negative DC flow conservation inequality at DC `k`. -/
abbrev dcFlowNeg (k : K) : ScndDualRow I J K L M T := Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))

/-- Row index for the positive plant processing balance inequality at plant `j`. -/
abbrev plantProcPos (j : J) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))

/-- Row index for the negative plant processing balance inequality at plant `j`. -/
abbrev plantProcNeg (j : J) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))

/-- Row index for the positive DC processing balance inequality at DC `k`. -/
abbrev dcProcPos (k : K) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))

/-- Row index for the negative DC processing balance inequality at DC `k`. -/
abbrev dcProcNeg (k : K) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))

/-- Row index for the customer demand inequality at customer `l`. -/
abbrev demand (l : L) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))))))

/-- Row index for the supplier capacity inequality at supplier `i`. -/
abbrev supplierCap (i : I) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inl i)))))))))

/-- Row index for the facility capacity inequality at `(j, t)`. -/
abbrev facilityCap (jt : (J ⊕ K) × T) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (Sum.inl jt))))))))))

/-- Row index for the arc upper capacity inequality at `(a, m)`. -/
abbrev arcUpper (am : SupplyChainArc I J K L × M) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (Sum.inr (Sum.inl am)))))))))))

/-- Row index for the arc lower threshold inequality at `(a, m)`. -/
abbrev arcLower (am : SupplyChainArc I J K L × M) : ScndDualRow I J K L M T :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (Sum.inr (Sum.inr am)))))))))))

/-- Eliminator dispatching across all thirteen constraint blocks of `ScndDualRow I J K L M T`. -/
def cases {α : Type*}
    (f1 f2 : J → α) (f3 f4 : K → α) (f5 f6 : J → α) (f7 f8 : K → α)
    (f9 : L → α) (f10 : I → α) (f11 : (J ⊕ K) × T → α)
    (f12 f13 : SupplyChainArc I J K L × M → α) :
    ScndDualRow I J K L M T → α
  | Sum.inl j => f1 j
  | Sum.inr (Sum.inl j) => f2 j
  | Sum.inr (Sum.inr (Sum.inl k)) => f3 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => f4 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => f5 j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => f6 j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) => f7 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))) => f8 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))))))) =>
      f9 l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl i))))))))) => f10 i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inl jt)))))))))) => f11 jt
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl am))))))))))) => f12 am
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr am))))))))))) => f13 am

end ScndDualRow

variable {I J K L M T : Type*}

/-- Constraint matrix of the inequality-form second-stage SCND linear program mapping primal
variables `ScndPrimalVar I J K L M T` to inequality constraint rows `ScndDualRow I J K L M T`. -/
noncomputable def scndSubMatrix (_S : SupplyChainInstance I J K L M T) :
    Matrix (ScndDualRow I J K L M T) (ScndPrimalVar I J K L M T) ℝ := by
  classical
  exact Matrix.of fun r c ↦
    ScndDualRow.cases
      (fun j₀ ↦ match c with
        | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then 1 else 0
        | Sum.inl (Sum.inr (Sum.inl (j, _)), _) => if j = j₀ then -1 else 0
        | _ => 0)
      (fun j₀ ↦ match c with
        | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then -1 else 0
        | Sum.inl (Sum.inr (Sum.inl (j, _)), _) => if j = j₀ then 1 else 0
        | _ => 0)
      (fun k₀ ↦ match c with
        | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then 1 else 0
        | Sum.inl (Sum.inr (Sum.inr (k, _)), _) => if k = k₀ then -1 else 0
        | _ => 0)
      (fun k₀ ↦ match c with
        | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then -1 else 0
        | Sum.inl (Sum.inr (Sum.inr (k, _)), _) => if k = k₀ then 1 else 0
        | _ => 0)
      (fun j₀ ↦ match c with
        | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then -1 else 0
        | Sum.inr (Sum.inl j, _) => if j = j₀ then 1 else 0
        | _ => 0)
      (fun j₀ ↦ match c with
        | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then 1 else 0
        | Sum.inr (Sum.inl j, _) => if j = j₀ then -1 else 0
        | _ => 0)
      (fun k₀ ↦ match c with
        | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then -1 else 0
        | Sum.inr (Sum.inr k, _) => if k = k₀ then 1 else 0
        | _ => 0)
      (fun k₀ ↦ match c with
        | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then 1 else 0
        | Sum.inr (Sum.inr k, _) => if k = k₀ then -1 else 0
        | _ => 0)
      (fun l₀ ↦ match c with
        | Sum.inl (Sum.inr (Sum.inr (_, l)), _) => if l = l₀ then 1 else 0
        | _ => 0)
      (fun i₀ ↦ match c with
        | Sum.inl (Sum.inl (i, _), _) => if i = i₀ then -1 else 0
        | _ => 0)
      (fun (j₀, t₀) ↦ match c with
        | Sum.inr (j, t) => if j = j₀ ∧ t = t₀ then -1 else 0
        | _ => 0)
      (fun (a₀, m₀) ↦ match c with
        | Sum.inl (a, m) => if a = a₀ ∧ m = m₀ then -1 else 0
        | _ => 0)
      (fun (a₀, m₀) ↦ match c with
        | Sum.inl (a, m) => if a = a₀ ∧ m = m₀ then 1 else 0
        | _ => 0)
      r

/-- Definitional unfolding of `scndSubMatrix`. -/
theorem scndSubMatrix_def (S : SupplyChainInstance I J K L M T) :
    scndSubMatrix S = (by classical
      exact Matrix.of fun r c ↦
        ScndDualRow.cases
          (fun j₀ ↦ match c with
            | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then 1 else 0
            | Sum.inl (Sum.inr (Sum.inl (j, _)), _) => if j = j₀ then -1 else 0
            | _ => 0)
          (fun j₀ ↦ match c with
            | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then -1 else 0
            | Sum.inl (Sum.inr (Sum.inl (j, _)), _) => if j = j₀ then 1 else 0
            | _ => 0)
          (fun k₀ ↦ match c with
            | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then 1 else 0
            | Sum.inl (Sum.inr (Sum.inr (k, _)), _) => if k = k₀ then -1 else 0
            | _ => 0)
          (fun k₀ ↦ match c with
            | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then -1 else 0
            | Sum.inl (Sum.inr (Sum.inr (k, _)), _) => if k = k₀ then 1 else 0
            | _ => 0)
          (fun j₀ ↦ match c with
            | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then -1 else 0
            | Sum.inr (Sum.inl j, _) => if j = j₀ then 1 else 0
            | _ => 0)
          (fun j₀ ↦ match c with
            | Sum.inl (Sum.inl (_, j), _) => if j = j₀ then 1 else 0
            | Sum.inr (Sum.inl j, _) => if j = j₀ then -1 else 0
            | _ => 0)
          (fun k₀ ↦ match c with
            | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then -1 else 0
            | Sum.inr (Sum.inr k, _) => if k = k₀ then 1 else 0
            | _ => 0)
          (fun k₀ ↦ match c with
            | Sum.inl (Sum.inr (Sum.inl (_, k)), _) => if k = k₀ then 1 else 0
            | Sum.inr (Sum.inr k, _) => if k = k₀ then -1 else 0
            | _ => 0)
          (fun l₀ ↦ match c with
            | Sum.inl (Sum.inr (Sum.inr (_, l)), _) => if l = l₀ then 1 else 0
            | _ => 0)
          (fun i₀ ↦ match c with
            | Sum.inl (Sum.inl (i, _), _) => if i = i₀ then -1 else 0
            | _ => 0)
          (fun (j₀, t₀) ↦ match c with
            | Sum.inr (j, t) => if j = j₀ ∧ t = t₀ then -1 else 0
            | _ => 0)
          (fun (a₀, m₀) ↦ match c with
            | Sum.inl (a, m) => if a = a₀ ∧ m = m₀ then -1 else 0
            | _ => 0)
          (fun (a₀, m₀) ↦ match c with
            | Sum.inl (a, m) => if a = a₀ ∧ m = m₀ then 1 else 0
            | _ => 0)
          r) := by rfl

/-- Right-hand side vector of the inequality-form second-stage SCND linear program for fixed
first-stage decisions `openFacility` and `selectMode`. -/
def scndSubRhs (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool) :
    ScndDualRow I J K L M T → ℝ :=
  ScndDualRow.cases
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun l ↦ S.demand l)
    (fun i ↦ -S.supplierCap i)
    (fun (j, t) ↦ -(S.facilityCap j * boolInd (openFacility j t)))
    (fun (a, m) ↦ -(S.maxCapacity a m * boolInd (selectMode a m)))
    (fun (a, m) ↦ S.minVolume a m * boolInd (selectMode a m))

/-- Definitional unfolding of `scndSubRhs`. -/
theorem scndSubRhs_def (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool) :
    scndSubRhs S openFacility selectMode =
      ScndDualRow.cases
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun l ↦ S.demand l)
        (fun i ↦ -S.supplierCap i)
        (fun (j, t) ↦ -(S.facilityCap j * boolInd (openFacility j t)))
        (fun (a, m) ↦ -(S.maxCapacity a m * boolInd (selectMode a m)))
        (fun (a, m) ↦ S.minVolume a m * boolInd (selectMode a m)) := by rfl

/-- Scalarized objective cost vector on `ScndPrimalVar I J K L M T` for the weighted second-stage
SCND linear program at weight `w`. -/
def scndSubCost (S : SupplyChainInstance I J K L M T) (w : ℝ) :
    ScndPrimalVar I J K L M T → ℝ :=
  fun c ↦ match c with
  | Sum.inl (Sum.inl (i, j), m) =>
      w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
        (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)
  | Sum.inl (Sum.inr (Sum.inl (j, k)), m) =>
      w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m
  | Sum.inl (Sum.inr (Sum.inr (k, l)), m) =>
      w * S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inr (k, l))) m
  | Sum.inr (j, t) =>
      w * S.facilityProcCost j t + (1 - w) * S.facilityEmission j t

/-- Definitional unfolding of `scndSubCost`. -/
theorem scndSubCost_def (S : SupplyChainInstance I J K L M T) (w : ℝ) :
    scndSubCost S w = (fun c ↦ match c with
      | Sum.inl (Sum.inl (i, j), m) =>
          w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
            (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m)
      | Sum.inl (Sum.inr (Sum.inl (j, k)), m) =>
          w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m
      | Sum.inl (Sum.inr (Sum.inr (k, l)), m) =>
          w * S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
            (1 - w) * S.transportEmission (Sum.inr (Sum.inr (k, l))) m
      | Sum.inr (j, t) =>
          w * S.facilityProcCost j t + (1 - w) * S.facilityEmission j t) := by rfl

/-- Evaluation of `scndSubCost` on supplier-to-plant arc flows `(Sum.inl (i, j), m)`. -/
@[simp, grind =]
theorem scndSubCost_arcIJ (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (i : I) (j : J) (m : M) :
    scndSubCost S w (Sum.inl (Sum.inl (i, j), m)) =
      w * (S.supplierProcCost i + S.varTransportCost (Sum.inl (i, j)) m) +
        (1 - w) * (S.supplierEmission i + S.transportEmission (Sum.inl (i, j)) m) := by rfl

/-- Evaluation of `scndSubCost` on plant-to-DC arc flows `(Sum.inr (Sum.inl (j, k)), m)`. -/
@[simp, grind =]
theorem scndSubCost_arcJK (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (j : J) (k : K) (m : M) :
    scndSubCost S w (Sum.inl (Sum.inr (Sum.inl (j, k)), m)) =
      w * S.varTransportCost (Sum.inr (Sum.inl (j, k))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inl (j, k))) m := by rfl

/-- Evaluation of `scndSubCost` on DC-to-customer arc flows `(Sum.inr (Sum.inr (k, l)), m)`. -/
@[simp, grind =]
theorem scndSubCost_arcKL (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (k : K) (l : L) (m : M) :
    scndSubCost S w (Sum.inl (Sum.inr (Sum.inr (k, l)), m)) =
      w * S.varTransportCost (Sum.inr (Sum.inr (k, l))) m +
        (1 - w) * S.transportEmission (Sum.inr (Sum.inr (k, l))) m := by rfl

/-- Evaluation of `scndSubCost` on facility-technology processing variables `(j, t)`. -/
@[simp, grind =]
theorem scndSubCost_facility (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (j : J ⊕ K) (t : T) :
    scndSubCost S w (Sum.inr (j, t)) =
      w * S.facilityProcCost j t + (1 - w) * S.facilityEmission j t := by rfl

private lemma forall_scndDualRow {P : ScndDualRow I J K L M T → Prop} :
    (∀ r : ScndDualRow I J K L M T, P r) ↔
      (∀ j : J, P (ScndDualRow.plantFlowPos j)) ∧
      (∀ j : J, P (ScndDualRow.plantFlowNeg j)) ∧
      (∀ k : K, P (ScndDualRow.dcFlowPos k)) ∧
      (∀ k : K, P (ScndDualRow.dcFlowNeg k)) ∧
      (∀ j : J, P (ScndDualRow.plantProcPos j)) ∧
      (∀ j : J, P (ScndDualRow.plantProcNeg j)) ∧
      (∀ k : K, P (ScndDualRow.dcProcPos k)) ∧
      (∀ k : K, P (ScndDualRow.dcProcNeg k)) ∧
      (∀ l : L, P (ScndDualRow.demand l)) ∧
      (∀ i : I, P (ScndDualRow.supplierCap i)) ∧
      (∀ jt : (J ⊕ K) × T, P (ScndDualRow.facilityCap jt)) ∧
      (∀ am : SupplyChainArc I J K L × M, P (ScndDualRow.arcUpper am)) ∧
      (∀ am : SupplyChainArc I J K L × M, P (ScndDualRow.arcLower am)) := by
  simp only [Sum.forall]

private lemma forall_scndPrimalVar {P : ScndPrimalVar I J K L M T → Prop} :
    (∀ c : ScndPrimalVar I J K L M T, P c) ↔
      (∀ i : I, ∀ j : J, ∀ m : M, P (Sum.inl (Sum.inl (i, j), m))) ∧
      (∀ j : J, ∀ k : K, ∀ m : M, P (Sum.inl (Sum.inr (Sum.inl (j, k)), m))) ∧
      (∀ k : K, ∀ l : L, ∀ m : M, P (Sum.inl (Sum.inr (Sum.inr (k, l)), m))) ∧
      (∀ j : J, ∀ t : T, P (Sum.inr (Sum.inl j, t))) ∧
      (∀ k : K, ∀ t : T, P (Sum.inr (Sum.inr k, t))) := by
  simp only [Sum.forall, Prod.forall, and_assoc]

/-- Maps an inequality-form dual vector `u : ScndDualRow I J K L M T → ℝ` to the exact SCND dual
variables `ScndDualVar I J K L M T` by taking differences of split equality multipliers. -/
def scndDualVarOfIneqDual (u : ScndDualRow I J K L M T → ℝ) : ScndDualVar I J K L M T where
  plantFlowDual j := u (ScndDualRow.plantFlowPos j) - u (ScndDualRow.plantFlowNeg j)
  dcFlowDual k := u (ScndDualRow.dcFlowPos k) - u (ScndDualRow.dcFlowNeg k)
  plantProcDual j := u (ScndDualRow.plantProcPos j) - u (ScndDualRow.plantProcNeg j)
  dcProcDual k := u (ScndDualRow.dcProcPos k) - u (ScndDualRow.dcProcNeg k)
  demandDual l := u (ScndDualRow.demand l)
  supplierCapDual i := u (ScndDualRow.supplierCap i)
  facilityCapDual j t := u (ScndDualRow.facilityCap (j, t))
  arcUpperDual a m := u (ScndDualRow.arcUpper (a, m))
  arcLowerDual a m := u (ScndDualRow.arcLower (a, m))

/-- Definitional unfolding of `scndDualVarOfIneqDual`. -/
theorem scndDualVarOfIneqDual_def (u : ScndDualRow I J K L M T → ℝ) :
    scndDualVarOfIneqDual u =
      { plantFlowDual := fun j ↦ u (ScndDualRow.plantFlowPos j) - u (ScndDualRow.plantFlowNeg j)
        dcFlowDual := fun k ↦ u (ScndDualRow.dcFlowPos k) - u (ScndDualRow.dcFlowNeg k)
        plantProcDual := fun j ↦ u (ScndDualRow.plantProcPos j) - u (ScndDualRow.plantProcNeg j)
        dcProcDual := fun k ↦ u (ScndDualRow.dcProcPos k) - u (ScndDualRow.dcProcNeg k)
        demandDual := fun l ↦ u (ScndDualRow.demand l)
        supplierCapDual := fun i ↦ u (ScndDualRow.supplierCap i)
        facilityCapDual := fun j t ↦ u (ScndDualRow.facilityCap (j, t))
        arcUpperDual := fun a m ↦ u (ScndDualRow.arcUpper (a, m))
        arcLowerDual := fun a m ↦ u (ScndDualRow.arcLower (a, m)) } := by rfl

/-- Plant flow dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_plantFlowDual (u : ScndDualRow I J K L M T → ℝ) (j : J) :
    (scndDualVarOfIneqDual u).plantFlowDual j =
      u (ScndDualRow.plantFlowPos j) - u (ScndDualRow.plantFlowNeg j) := by rfl

/-- DC flow dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_dcFlowDual (u : ScndDualRow I J K L M T → ℝ) (k : K) :
    (scndDualVarOfIneqDual u).dcFlowDual k =
      u (ScndDualRow.dcFlowPos k) - u (ScndDualRow.dcFlowNeg k) := by rfl

/-- Plant processing dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_plantProcDual (u : ScndDualRow I J K L M T → ℝ) (j : J) :
    (scndDualVarOfIneqDual u).plantProcDual j =
      u (ScndDualRow.plantProcPos j) - u (ScndDualRow.plantProcNeg j) := by rfl

/-- DC processing dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_dcProcDual (u : ScndDualRow I J K L M T → ℝ) (k : K) :
    (scndDualVarOfIneqDual u).dcProcDual k =
      u (ScndDualRow.dcProcPos k) - u (ScndDualRow.dcProcNeg k) := by rfl

/-- Demand dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_demandDual (u : ScndDualRow I J K L M T → ℝ) (l : L) :
    (scndDualVarOfIneqDual u).demandDual l = u (ScndDualRow.demand l) := by rfl

/-- Supplier capacity dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_supplierCapDual (u : ScndDualRow I J K L M T → ℝ) (i : I) :
    (scndDualVarOfIneqDual u).supplierCapDual i = u (ScndDualRow.supplierCap i) := by rfl

/-- Facility capacity dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_facilityCapDual (u : ScndDualRow I J K L M T → ℝ)
    (j : J ⊕ K) (t : T) :
    (scndDualVarOfIneqDual u).facilityCapDual j t = u (ScndDualRow.facilityCap (j, t)) := by rfl

/-- Arc upper capacity dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_arcUpperDual (u : ScndDualRow I J K L M T → ℝ)
    (a : SupplyChainArc I J K L) (m : M) :
    (scndDualVarOfIneqDual u).arcUpperDual a m = u (ScndDualRow.arcUpper (a, m)) := by rfl

/-- Arc lower threshold dual field of `scndDualVarOfIneqDual`. -/
@[simp, grind =]
theorem scndDualVarOfIneqDual_arcLowerDual (u : ScndDualRow I J K L M T → ℝ)
    (a : SupplyChainArc I J K L) (m : M) :
    (scndDualVarOfIneqDual u).arcLowerDual a m = u (ScndDualRow.arcLower (a, m)) := by rfl

/-- Maps any exact SCND dual assignment `dual : ScndDualVar I J K L M T` to a nonnegative
inequality-form LP dual vector on `ScndDualRow I J K L M T` by splitting free multipliers into
positive and negative parts `max α 0` and `max (-α) 0`. -/
noncomputable def ineqDualOfScndDualVar (dual : ScndDualVar I J K L M T) :
    ScndDualRow I J K L M T → ℝ :=
  ScndDualRow.cases
    (fun j ↦ max (dual.plantFlowDual j) 0)
    (fun j ↦ max (-dual.plantFlowDual j) 0)
    (fun k ↦ max (dual.dcFlowDual k) 0)
    (fun k ↦ max (-dual.dcFlowDual k) 0)
    (fun j ↦ max (dual.plantProcDual j) 0)
    (fun j ↦ max (-dual.plantProcDual j) 0)
    (fun k ↦ max (dual.dcProcDual k) 0)
    (fun k ↦ max (-dual.dcProcDual k) 0)
    dual.demandDual
    dual.supplierCapDual
    (fun (j, t) ↦ dual.facilityCapDual j t)
    (fun (a, m) ↦ dual.arcUpperDual a m)
    (fun (a, m) ↦ dual.arcLowerDual a m)

/-- Definitional unfolding of `ineqDualOfScndDualVar`. -/
theorem ineqDualOfScndDualVar_def (dual : ScndDualVar I J K L M T) :
    ineqDualOfScndDualVar dual =
      ScndDualRow.cases
        (fun j ↦ max (dual.plantFlowDual j) 0)
        (fun j ↦ max (-dual.plantFlowDual j) 0)
        (fun k ↦ max (dual.dcFlowDual k) 0)
        (fun k ↦ max (-dual.dcFlowDual k) 0)
        (fun j ↦ max (dual.plantProcDual j) 0)
        (fun j ↦ max (-dual.plantProcDual j) 0)
        (fun k ↦ max (dual.dcProcDual k) 0)
        (fun k ↦ max (-dual.dcProcDual k) 0)
        dual.demandDual
        dual.supplierCapDual
        (fun (j, t) ↦ dual.facilityCapDual j t)
        (fun (a, m) ↦ dual.arcUpperDual a m)
        (fun (a, m) ↦ dual.arcLowerDual a m) := by rfl

private lemma max_zero_sub_max_neg_zero (α : ℝ) : max α 0 - max (-α) 0 = α := by
  rcases le_total 0 α with h | h <;> simp [h]

/-- Left-inverse property `scndDualVarOfIneqDual (ineqDualOfScndDualVar dual) = dual`. -/
@[simp]
theorem scndDualVarOfIneqDual_ineqDualOfScndDualVar (dual : ScndDualVar I J K L M T) :
    scndDualVarOfIneqDual (ineqDualOfScndDualVar dual) = dual := by
  ext <;> simp only [scndDualVarOfIneqDual_def, ineqDualOfScndDualVar_def dual,
    ScndDualRow.cases, max_zero_sub_max_neg_zero]

private lemma schedule_eta_eq {openFacility : J ⊕ K → T → Bool}
    {selectMode : SupplyChainArc I J K L → M → Bool}
    {sol : SupplyChainSchedule I J K L M T}
    (hOpen : sol.openFacility = openFacility) (hMode : sol.selectMode = selectMode) :
    { openFacility := openFacility
      selectMode := selectMode
      flow := fun a m ↦ (Sum.elim (fun p : SupplyChainArc I J K L × M ↦ sol.flow p.1 p.2)
        (fun p : (J ⊕ K) × T ↦ sol.processed p.1 p.2) : ScndPrimalVar I J K L M T → ℝ)
        (Sum.inl (a, m))
      processed := fun j t ↦ (Sum.elim (fun p : SupplyChainArc I J K L × M ↦ sol.flow p.1 p.2)
        (fun p : (J ⊕ K) × T ↦ sol.processed p.1 p.2) : ScndPrimalVar I J K L M T → ℝ)
        (Sum.inr (j, t)) } = sol := by
  ext <;> simp only [hOpen, hMode, Sum.elim_inl, Sum.elim_inr]

section SubproblemEquivalences

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype T]

private lemma sum_scndPrimalVar (f : ScndPrimalVar I J K L M T → ℝ) :
    (∑ c : ScndPrimalVar I J K L M T, f c) =
      (∑ i : I, ∑ j : J, ∑ m : M, f (Sum.inl (Sum.inl (i, j), m))) +
      (∑ j : J, ∑ k : K, ∑ m : M, f (Sum.inl (Sum.inr (Sum.inl (j, k)), m))) +
      (∑ k : K, ∑ l : L, ∑ m : M, f (Sum.inl (Sum.inr (Sum.inr (k, l)), m))) +
      (∑ j : J, ∑ t : T, f (Sum.inr (Sum.inl j, t))) +
      (∑ k : K, ∑ t : T, f (Sum.inr (Sum.inr k, t))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  ring

private lemma sum_scndDualRow (g : ScndDualRow I J K L M T → ℝ) :
    (∑ r : ScndDualRow I J K L M T, g r) =
      (∑ j : J, g (ScndDualRow.plantFlowPos j)) +
      (∑ j : J, g (ScndDualRow.plantFlowNeg j)) +
      (∑ k : K, g (ScndDualRow.dcFlowPos k)) +
      (∑ k : K, g (ScndDualRow.dcFlowNeg k)) +
      (∑ j : J, g (ScndDualRow.plantProcPos j)) +
      (∑ j : J, g (ScndDualRow.plantProcNeg j)) +
      (∑ k : K, g (ScndDualRow.dcProcPos k)) +
      (∑ k : K, g (ScndDualRow.dcProcNeg k)) +
      (∑ l : L, g (ScndDualRow.demand l)) +
      (∑ i : I, g (ScndDualRow.supplierCap i)) +
      (∑ jt : (J ⊕ K) × T, g (ScndDualRow.facilityCap jt)) +
      (∑ am : SupplyChainArc I J K L × M, g (ScndDualRow.arcUpper am)) +
      (∑ am : SupplyChainArc I J K L × M, g (ScndDualRow.arcLower am)) := by
  simp only [Fintype.sum_sum_type]
  ring

private lemma sum_ite_eq_mul {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (v : ℝ) (f : α → ℝ) :
    (∑ a : α, (if a = a₀ then v else 0) * f a) = v * f a₀ := by
  simp [ite_mul, Finset.sum_ite_eq']

private lemma sum_ite_eq_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (v : ℝ) (f : α → ℝ) :
    (∑ a : α, (if a₀ = a then v else 0) * f a) = v * f a₀ := by
  simp [ite_mul, Finset.sum_ite_eq]

private lemma sum_prod_ite_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) (v : ℝ) (f : α × β → ℝ) :
    (∑ p : α × β, (if p.1 = a₀ ∧ p.2 = b₀ then v else 0) * f p) = v * f (a₀, b₀) := by
  rw [Fintype.sum_prod_type]
  have hSplit : ∀ a b, (if a = a₀ ∧ b = b₀ then v else 0) * f (a, b) =
      (if a = a₀ then (1 : ℝ) else 0) * ((if b = b₀ then v else 0) * f (a, b)) := by
    intro a b
    split_ifs <;> simp_all
  simp_rw [hSplit, ← Finset.mul_sum, sum_ite_eq_mul, one_mul]

private lemma sum_prod_ite_eq_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (v : ℝ) (f : α × β → ℝ) :
    (∑ p : α × β, (if a₀ = p.1 ∧ b₀ = p.2 then v else 0) * f p) = v * f (a₀, b₀) := by
  rw [Fintype.sum_prod_type]
  have hSplit : ∀ a b, (if a₀ = a ∧ b₀ = b then v else 0) * f (a, b) =
      (if a₀ = a then (1 : ℝ) else 0) * ((if b₀ = b then v else 0) * f (a, b)) := by
    intro a b
    split_ifs <;> simp_all
  simp_rw [hSplit, ← Finset.mul_sum, sum_ite_eq_mul_left, one_mul]

private lemma sum_ite_fst_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] (a₀ : α) (v : ℝ) (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, (if a = a₀ then v else 0) * f a b c) =
      v * ∑ b : β, ∑ c : γ, f a₀ b c := by
  simp_rw [← Finset.mul_sum, sum_ite_eq_mul]

private lemma sum_ite_snd_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (b₀ : β) (v : ℝ) (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, (if b = b₀ then v else 0) * f a b c) =
      v * ∑ a : α, ∑ c : γ, f a b₀ c := by
  rw [Finset.sum_comm]
  exact sum_ite_fst_mul b₀ v (fun b a c ↦ f a b c)

private lemma scndSubMatrix_mulVec_plantFlowPos
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (j₀ : J) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.plantFlowPos j₀) =
      (∑ i : I, ∑ m : M, z (Sum.inl (Sum.inl (i, j₀), m))) -
        ∑ k : K, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j₀, k)), m)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, add_zero, sum_ite_snd_mul, sum_ite_fst_mul]
  ring

private lemma scndSubMatrix_mulVec_plantFlowNeg
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (j₀ : J) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.plantFlowNeg j₀) =
      -(∑ i : I, ∑ m : M, z (Sum.inl (Sum.inl (i, j₀), m))) +
        ∑ k : K, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j₀, k)), m)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, add_zero, sum_ite_snd_mul, sum_ite_fst_mul]
  ring

private lemma scndSubMatrix_mulVec_dcFlowPos
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (k₀ : K) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.dcFlowPos k₀) =
      (∑ j : J, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j, k₀)), m))) -
        ∑ l : L, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inr (k₀, l)), m)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, sum_ite_snd_mul, sum_ite_fst_mul]
  ring

private lemma scndSubMatrix_mulVec_dcFlowNeg
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (k₀ : K) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.dcFlowNeg k₀) =
      -(∑ j : J, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j, k₀)), m))) +
        ∑ l : L, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inr (k₀, l)), m)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, sum_ite_snd_mul, sum_ite_fst_mul]
  ring

private lemma scndSubMatrix_mulVec_plantProcPos
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (j₀ : J) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.plantProcPos j₀) =
      -(∑ i : I, ∑ m : M, z (Sum.inl (Sum.inl (i, j₀), m))) +
        ∑ t : T, z (Sum.inr (Sum.inl j₀, t)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, add_zero, sum_ite_snd_mul]
  simp_rw [← Finset.mul_sum, sum_ite_eq_mul]
  ring

private lemma scndSubMatrix_mulVec_plantProcNeg
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (j₀ : J) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.plantProcNeg j₀) =
      (∑ i : I, ∑ m : M, z (Sum.inl (Sum.inl (i, j₀), m))) -
        ∑ t : T, z (Sum.inr (Sum.inl j₀, t)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, add_zero, sum_ite_snd_mul]
  simp_rw [← Finset.mul_sum, sum_ite_eq_mul]
  ring

private lemma scndSubMatrix_mulVec_dcProcPos
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (k₀ : K) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.dcProcPos k₀) =
      -(∑ j : J, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j, k₀)), m))) +
        ∑ t : T, z (Sum.inr (Sum.inr k₀, t)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, sum_ite_snd_mul]
  simp_rw [← Finset.mul_sum, sum_ite_eq_mul]
  ring

private lemma scndSubMatrix_mulVec_dcProcNeg
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (k₀ : K) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.dcProcNeg k₀) =
      (∑ j : J, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j, k₀)), m))) -
        ∑ t : T, z (Sum.inr (Sum.inr k₀, t)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, sum_ite_snd_mul]
  simp_rw [← Finset.mul_sum, sum_ite_eq_mul]
  ring

private lemma scndSubMatrix_mulVec_demand
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (l₀ : L) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.demand l₀) =
      ∑ k : K, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inr (k, l₀)), m)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, sum_ite_snd_mul, one_mul]

private lemma scndSubMatrix_mulVec_supplierCap
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ) (i₀ : I) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.supplierCap i₀) =
      -∑ j : J, ∑ m : M, z (Sum.inl (Sum.inl (i₀, j), m)) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndPrimalVar]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, add_zero, sum_ite_fst_mul, neg_one_mul]

private lemma scndSubMatrix_mulVec_facilityCap
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ)
    (j₀ : J ⊕ K) (t₀ : T) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.facilityCap (j₀, t₀)) =
      -z (Sum.inr (j₀, t₀)) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [sum_prod_ite_eq j₀ t₀ (-1) (fun jt ↦ z (Sum.inr jt)), neg_one_mul]

private lemma scndSubMatrix_mulVec_arcUpper
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ)
    (a₀ : SupplyChainArc I J K L) (m₀ : M) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.arcUpper (a₀, m₀)) =
      -z (Sum.inl (a₀, m₀)) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [sum_prod_ite_eq a₀ m₀ (-1) (fun am ↦ z (Sum.inl am)), neg_one_mul]

private lemma scndSubMatrix_mulVec_arcLower
    (S : SupplyChainInstance I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ)
    (a₀ : SupplyChainArc I J K L) (m₀ : M) :
    (scndSubMatrix S *ᵥ z) (ScndDualRow.arcLower (a₀, m₀)) =
      z (Sum.inl (a₀, m₀)) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [sum_prod_ite_eq a₀ m₀ 1 (fun am ↦ z (Sum.inl am)), one_mul]

private lemma sub_eq_zero_iff_nonneg {α : Type*} (A B : α → ℝ) :
    (∀ x, A x - B x = 0) ↔ (∀ x, 0 ≤ A x - B x) ∧ (∀ x, 0 ≤ -A x + B x) :=
  ⟨fun h ↦ ⟨fun x ↦ by linarith [h x], fun x ↦ by linarith [h x]⟩,
   fun ⟨h1, h2⟩ x ↦ by linarith [h1 x, h2 x]⟩

private lemma neg_add_eq_zero_iff_nonneg {α : Type*} (A B : α → ℝ) :
    (∀ x, -A x + B x = 0) ↔ (∀ x, 0 ≤ -A x + B x) ∧ (∀ x, 0 ≤ A x - B x) :=
  ⟨fun h ↦ ⟨fun x ↦ by linarith [h x], fun x ↦ by linarith [h x]⟩,
   fun ⟨h1, h2⟩ x ↦ by linarith [h1 x, h2 x]⟩

/-- Equivalence between inequality-form LP primal feasibility for `(scndSubMatrix S, scndSubRhs)`
and second-stage SCND primal feasibility `IsScndSecondStageFeasible`. -/
theorem scnd_isIneqPrimalFeasible_iff
    (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (z : ScndPrimalVar I J K L M T → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible
        (scndSubMatrix S) (scndSubRhs S openFacility selectMode) z ↔
      IsScndSecondStageFeasible S
        { openFacility := openFacility
          selectMode := selectMode
          flow := fun a m ↦ z (Sum.inl (a, m))
          processed := fun j t ↦ z (Sum.inr (j, t)) } := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isScndSecondStageFeasible_iff,
    forall_scndDualRow, Prod.forall, Prod.forall, Prod.forall]
  simp only [scndSubRhs_def, ScndDualRow.cases, scndSubMatrix_mulVec_plantFlowPos,
    scndSubMatrix_mulVec_plantFlowNeg, scndSubMatrix_mulVec_dcFlowPos,
    scndSubMatrix_mulVec_dcFlowNeg, scndSubMatrix_mulVec_plantProcPos,
    scndSubMatrix_mulVec_plantProcNeg, scndSubMatrix_mulVec_dcProcPos,
    scndSubMatrix_mulVec_dcProcNeg, scndSubMatrix_mulVec_demand,
    scndSubMatrix_mulVec_supplierCap, scndSubMatrix_mulVec_facilityCap,
    scndSubMatrix_mulVec_arcUpper, scndSubMatrix_mulVec_arcLower, neg_le_neg_iff]
  have h1 := sub_eq_zero_iff_nonneg
    (fun j : J ↦ ∑ i : I, ∑ m : M, z (Sum.inl (Sum.inl (i, j), m)))
    (fun j : J ↦ ∑ k : K, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j, k)), m)))
  have h2 := sub_eq_zero_iff_nonneg
    (fun k : K ↦ ∑ j : J, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j, k)), m)))
    (fun k : K ↦ ∑ l : L, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inr (k, l)), m)))
  have h3 := neg_add_eq_zero_iff_nonneg
    (fun j : J ↦ ∑ i : I, ∑ m : M, z (Sum.inl (Sum.inl (i, j), m)))
    (fun j : J ↦ ∑ t : T, z (Sum.inr (Sum.inl j, t)))
  have h4 := neg_add_eq_zero_iff_nonneg
    (fun k : K ↦ ∑ j : J, ∑ m : M, z (Sum.inl (Sum.inr (Sum.inl (j, k)), m)))
    (fun k : K ↦ ∑ t : T, z (Sum.inr (Sum.inr k, t)))
  refine ⟨fun ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩, hNonneg⟩ ↦
      ⟨h1.mpr ⟨r1, r2⟩, h2.mpr ⟨r3, r4⟩, h3.mpr ⟨r5, r6⟩, h4.mpr ⟨r7, r8⟩,
        r9, r10, r11, r12, r13,
        fun a m ↦ hNonneg (Sum.inl (a, m)), fun j t ↦ hNonneg (Sum.inr (j, t))⟩,
    fun ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ ↦
      ⟨⟨(h1.mp p1).1, (h1.mp p1).2, (h2.mp p2).1, (h2.mp p2).2,
        (h3.mp p3).1, (h3.mp p3).2, (h4.mp p4).1, (h4.mp p4).2,
        p5, p6, p7, p8, p9⟩,
       fun c ↦ match c with | Sum.inl (a, m) => p10 a m | Sum.inr (j, t) => p11 j t⟩⟩

/-- Equality between the inequality-form LP primal dot-product objective `scndSubCost S w ⬝ᵥ z`
and the weighted second-stage SCND objective `w * scndSecondStageCost S sol + (1 - w) *
scndEmissionObj S sol`. -/
theorem scndSubCost_dotProduct_eq
    (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (sol : SupplyChainSchedule I J K L M T) (z : ScndPrimalVar I J K L M T → ℝ)
    (hFlow : ∀ a m, sol.flow a m = z (Sum.inl (a, m)))
    (hProc : ∀ j t, sol.processed j t = z (Sum.inr (j, t))) :
    scndSubCost S w ⬝ᵥ z =
      w * scndSecondStageCost S sol + (1 - w) * scndEmissionObj S sol := by
  rw [dotProduct, sum_scndPrimalVar, scndSecondStageCost_def S sol, scndEmissionObj_def S sol]
  simp only [scndSubCost_def, ← hFlow, ← hProc, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [add_mul, mul_add, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Schedule-specialized form of `scndSubCost_dotProduct_eq`. -/
theorem scndSubCost_dotProduct_schedule
    (S : SupplyChainInstance I J K L M T) (w : ℝ)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (z : ScndPrimalVar I J K L M T → ℝ) :
    scndSubCost S w ⬝ᵥ z =
      w * scndSecondStageCost S
          { openFacility := openFacility
            selectMode := selectMode
            flow := fun a m ↦ z (Sum.inl (a, m))
            processed := fun j t ↦ z (Sum.inr (j, t)) } +
        (1 - w) * scndEmissionObj S
          { openFacility := openFacility
            selectMode := selectMode
            flow := fun a m ↦ z (Sum.inl (a, m))
            processed := fun j t ↦ z (Sum.inr (j, t)) } :=
  scndSubCost_dotProduct_eq S w _ z (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma transpose_mulVec_scndSubMatrix_arcIJ
    (S : SupplyChainInstance I J K L M T) (u : ScndDualRow I J K L M T → ℝ)
    (i₀ : I) (j₀ : J) (m₀ : M) :
    ((scndSubMatrix S)ᵀ *ᵥ u) (Sum.inl (Sum.inl (i₀, j₀), m₀)) =
      (scndDualVarOfIneqDual u).plantFlowDual j₀ - (scndDualVarOfIneqDual u).plantProcDual j₀ -
        (scndDualVarOfIneqDual u).supplierCapDual i₀ -
        (scndDualVarOfIneqDual u).arcUpperDual (Sum.inl (i₀, j₀)) m₀ +
        (scndDualVarOfIneqDual u).arcLowerDual (Sum.inl (i₀, j₀)) m₀ := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndDualRow]
  simp only [Matrix.transpose_apply, scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases,
    zero_mul, Finset.sum_const_zero, add_zero, sum_ite_eq_mul_left,
    sum_prod_ite_eq_left, scndDualVarOfIneqDual_def]
  ring

private lemma transpose_mulVec_scndSubMatrix_arcJK
    (S : SupplyChainInstance I J K L M T) (u : ScndDualRow I J K L M T → ℝ)
    (j₀ : J) (k₀ : K) (m₀ : M) :
    ((scndSubMatrix S)ᵀ *ᵥ u) (Sum.inl (Sum.inr (Sum.inl (j₀, k₀)), m₀)) =
      -(scndDualVarOfIneqDual u).plantFlowDual j₀ + (scndDualVarOfIneqDual u).dcFlowDual k₀ -
        (scndDualVarOfIneqDual u).dcProcDual k₀ -
        (scndDualVarOfIneqDual u).arcUpperDual (Sum.inr (Sum.inl (j₀, k₀))) m₀ +
        (scndDualVarOfIneqDual u).arcLowerDual (Sum.inr (Sum.inl (j₀, k₀))) m₀ := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndDualRow]
  simp only [Matrix.transpose_apply, scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases,
    zero_mul, Finset.sum_const_zero, add_zero, sum_ite_eq_mul_left,
    sum_prod_ite_eq_left, scndDualVarOfIneqDual_def]
  ring

private lemma transpose_mulVec_scndSubMatrix_arcKL
    (S : SupplyChainInstance I J K L M T) (u : ScndDualRow I J K L M T → ℝ)
    (k₀ : K) (l₀ : L) (m₀ : M) :
    ((scndSubMatrix S)ᵀ *ᵥ u) (Sum.inl (Sum.inr (Sum.inr (k₀, l₀)), m₀)) =
      -(scndDualVarOfIneqDual u).dcFlowDual k₀ + (scndDualVarOfIneqDual u).demandDual l₀ -
        (scndDualVarOfIneqDual u).arcUpperDual (Sum.inr (Sum.inr (k₀, l₀))) m₀ +
        (scndDualVarOfIneqDual u).arcLowerDual (Sum.inr (Sum.inr (k₀, l₀))) m₀ := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndDualRow]
  simp only [Matrix.transpose_apply, scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_ite_eq_mul_left,
    sum_prod_ite_eq_left, scndDualVarOfIneqDual_def]
  ring

private lemma transpose_mulVec_scndSubMatrix_plantProc
    (S : SupplyChainInstance I J K L M T) (u : ScndDualRow I J K L M T → ℝ)
    (j₀ : J) (t₀ : T) :
    ((scndSubMatrix S)ᵀ *ᵥ u) (Sum.inr (Sum.inl j₀, t₀)) =
      (scndDualVarOfIneqDual u).plantProcDual j₀ -
        (scndDualVarOfIneqDual u).facilityCapDual (Sum.inl j₀) t₀ := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndDualRow]
  simp only [Matrix.transpose_apply, scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases,
    zero_mul, Finset.sum_const_zero, add_zero, sum_ite_eq_mul_left,
    sum_prod_ite_eq_left, scndDualVarOfIneqDual_def]
  ring

private lemma transpose_mulVec_scndSubMatrix_dcProc
    (S : SupplyChainInstance I J K L M T) (u : ScndDualRow I J K L M T → ℝ)
    (k₀ : K) (t₀ : T) :
    ((scndSubMatrix S)ᵀ *ᵥ u) (Sum.inr (Sum.inr k₀, t₀)) =
      (scndDualVarOfIneqDual u).dcProcDual k₀ -
        (scndDualVarOfIneqDual u).facilityCapDual (Sum.inr k₀) t₀ := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_scndDualRow]
  simp only [Matrix.transpose_apply, scndSubMatrix_def, Matrix.of_apply, ScndDualRow.cases,
    zero_mul, Finset.sum_const_zero, add_zero, sum_ite_eq_mul_left,
    sum_prod_ite_eq_left, scndDualVarOfIneqDual_def]
  ring

/-- Any inequality-form LP dual feasible vector `u` maps via `scndDualVarOfIneqDual` to an exact
SCND dual feasible assignment `IsScndDualFeasible S w (scndDualVarOfIneqDual u)`. -/
theorem isScndDualFeasible_scndDualVarOfIneqDual
    {S : SupplyChainInstance I J K L M T} {w : ℝ} {u : ScndDualRow I J K L M T → ℝ}
    (hu : LinearProgramming.IsIneqDualFeasible (scndSubMatrix S) (scndSubCost S w) u) :
    IsScndDualFeasible S w (scndDualVarOfIneqDual u) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, forall_scndPrimalVar, forall_scndDualRow] at hu
  rcases hu with ⟨⟨hIJ, hJK, hKL, hJP, hKP⟩,
    ⟨_, _, _, _, _, _, _, _, hDem, hSup, hFac, hUp, hLo⟩⟩
  rw [isScndDualFeasible_iff]
  refine ⟨fun i j m ↦ ?_, fun j k m ↦ ?_, fun k l m ↦ ?_, fun j t ↦ ?_, fun k t ↦ ?_,
    hDem, hSup, fun j t ↦ hFac (j, t), fun a m ↦ hUp (a, m), fun a m ↦ hLo (a, m)⟩
  · simpa [transpose_mulVec_scndSubMatrix_arcIJ, scndSubCost_def] using hIJ i j m
  · simpa [transpose_mulVec_scndSubMatrix_arcJK, scndSubCost_def] using hJK j k m
  · simpa [transpose_mulVec_scndSubMatrix_arcKL, scndSubCost_def] using hKL k l m
  · simpa [transpose_mulVec_scndSubMatrix_plantProc, scndSubCost_def] using hJP j t
  · simpa [transpose_mulVec_scndSubMatrix_dcProc, scndSubCost_def] using hKP k t

/-- Exact objective equality between `scndDualObj` at `scndDualVarOfIneqDual u` and the
inequality-form LP dual objective `scndSubRhs S openFacility selectMode ⬝ᵥ u`. -/
theorem scndDualObj_scndDualVarOfIneqDual
    (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (u : ScndDualRow I J K L M T → ℝ) :
    scndDualObj S openFacility selectMode (scndDualVarOfIneqDual u) =
      scndSubRhs S openFacility selectMode ⬝ᵥ u := by
  rw [dotProduct, sum_scndDualRow, scndDualObj_def S openFacility selectMode]
  simp only [scndSubRhs_def, ScndDualRow.cases, zero_mul, Finset.sum_const_zero, zero_add,
    scndDualVarOfIneqDual_def, Fintype.sum_prod_type]
  simp only [mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [mul_left_comm (boolInd _), ← mul_assoc]
  ring

/-- Any exact SCND dual feasible assignment `dual` maps via `ineqDualOfScndDualVar` to an
inequality-form LP dual feasible vector for `(scndSubMatrix S, scndSubCost S w)`. -/
theorem isIneqDualFeasible_ineqDualOfScndDualVar
    {S : SupplyChainInstance I J K L M T} {w : ℝ} {dual : ScndDualVar I J K L M T}
    (hDual : IsScndDualFeasible S w dual) :
    LinearProgramming.IsIneqDualFeasible
      (scndSubMatrix S) (scndSubCost S w) (ineqDualOfScndDualVar dual) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, forall_scndPrimalVar, forall_scndDualRow]
  refine ⟨⟨fun i j m ↦ ?_, fun j k m ↦ ?_, fun k l m ↦ ?_, fun j t ↦ ?_, fun k t ↦ ?_⟩,
    ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _,
     fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _,
     fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _,
     fun l ↦ hDual.demandDual_nonneg l, fun i ↦ hDual.supplierCapDual_nonneg i,
     fun (j, t) ↦ hDual.facilityCapDual_nonneg j t, fun (a, m) ↦ hDual.arcUpperDual_nonneg a m,
     fun (a, m) ↦ hDual.arcLowerDual_nonneg a m⟩⟩
  · rw [transpose_mulVec_scndSubMatrix_arcIJ, scndDualVarOfIneqDual_ineqDualOfScndDualVar]
    exact hDual.arcIJ_le i j m
  · rw [transpose_mulVec_scndSubMatrix_arcJK, scndDualVarOfIneqDual_ineqDualOfScndDualVar]
    exact hDual.arcJK_le j k m
  · rw [transpose_mulVec_scndSubMatrix_arcKL, scndDualVarOfIneqDual_ineqDualOfScndDualVar]
    exact hDual.arcKL_le k l m
  · rw [transpose_mulVec_scndSubMatrix_plantProc, scndDualVarOfIneqDual_ineqDualOfScndDualVar]
    exact hDual.plantProc_le j t
  · rw [transpose_mulVec_scndSubMatrix_dcProc, scndDualVarOfIneqDual_ineqDualOfScndDualVar]
    exact hDual.dcProc_le k t

/-- Exact objective equality between `scndSubRhs S openFacility selectMode ⬝ᵥ
ineqDualOfScndDualVar dual` and `scndDualObj S openFacility selectMode dual`. -/
theorem scndDualObj_ineqDualOfScndDualVar
    (S : SupplyChainInstance I J K L M T)
    (openFacility : J ⊕ K → T → Bool) (selectMode : SupplyChainArc I J K L → M → Bool)
    (dual : ScndDualVar I J K L M T) :
    scndSubRhs S openFacility selectMode ⬝ᵥ ineqDualOfScndDualVar dual =
      scndDualObj S openFacility selectMode dual := by
  rw [← scndDualObj_scndDualVarOfIneqDual S openFacility selectMode (ineqDualOfScndDualVar dual),
    scndDualVarOfIneqDual_ineqDualOfScndDualVar dual]

/-- **Strong LP duality for the SCND second-stage subproblem (primal optimal to dual optimal)**:
if `solStar` minimizes the weighted second-stage cost over all second-stage feasible schedules
sharing `(openFacility, selectMode)`, then there exists a dual feasible `dualStar` maximizing
`scndDualObj S openFacility selectMode` with zero duality gap. -/
theorem scnd_subproblem_strong_duality_of_optimal
    {S : SupplyChainInstance I J K L M T} {w : ℝ}
    {openFacility : J ⊕ K → T → Bool} {selectMode : SupplyChainArc I J K L → M → Bool}
    {solStar : SupplyChainSchedule I J K L M T}
    (hOpen : solStar.openFacility = openFacility)
    (hMode : solStar.selectMode = selectMode)
    (hFeas : IsScndSecondStageFeasible S solStar)
    (hMin : ∀ sol : SupplyChainSchedule I J K L M T,
      sol.openFacility = openFacility → sol.selectMode = selectMode →
      IsScndSecondStageFeasible S sol →
      w * scndSecondStageCost S solStar + (1 - w) * scndEmissionObj S solStar ≤
        w * scndSecondStageCost S sol + (1 - w) * scndEmissionObj S sol) :
    ∃ dualStar : ScndDualVar I J K L M T,
      IsScndDualFeasible S w dualStar ∧
      (∀ dual', IsScndDualFeasible S w dual' →
        scndDualObj S openFacility selectMode dual' ≤
          scndDualObj S openFacility selectMode dualStar) ∧
      scndDualObj S openFacility selectMode dualStar =
        w * scndSecondStageCost S solStar + (1 - w) * scndEmissionObj S solStar := by
  let zStar : ScndPrimalVar I J K L M T → ℝ :=
    Sum.elim (fun p ↦ solStar.flow p.1 p.2) (fun p ↦ solStar.processed p.1 p.2)
  have hSchedStar :
      { openFacility := openFacility
        selectMode := selectMode
        flow := fun a m ↦ zStar (Sum.inl (a, m))
        processed := fun j t ↦ zStar (Sum.inr (j, t)) } = solStar :=
    schedule_eta_eq hOpen hMode
  have hzStarOpt : LinearProgramming.IsIneqPrimalOptimal
      (scndSubMatrix S) (scndSubRhs S openFacility selectMode) (scndSubCost S w) zStar := by
    refine ⟨(scnd_isIneqPrimalFeasible_iff S openFacility selectMode zStar).mpr
      (hSchedStar.symm ▸ hFeas), fun z' hz' ↦ ?_⟩
    rw [scndSubCost_dotProduct_eq S w solStar zStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      scndSubCost_dotProduct_schedule S w openFacility selectMode z']
    exact hMin _ rfl rfl ((scnd_isIneqPrimalFeasible_iff S openFacility selectMode z').mp hz')
  obtain ⟨uStar, huStarOpt, huStarEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hzStarOpt
  refine ⟨scndDualVarOfIneqDual uStar,
    isScndDualFeasible_scndDualVarOfIneqDual huStarOpt.isIneqDualFeasible,
    fun dual' hdual' ↦ ?_, ?_⟩
  · rw [scndDualObj_scndDualVarOfIneqDual, ← scndDualObj_ineqDualOfScndDualVar]
    exact huStarOpt.dotProduct_le (isIneqDualFeasible_ineqDualOfScndDualVar hdual')
  · rw [scndDualObj_scndDualVarOfIneqDual, huStarEq,
      scndSubCost_dotProduct_eq S w solStar zStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]

/-- **Simultaneous strong LP duality for the SCND second-stage subproblem from primal and dual
feasibility**: whenever there exist a second-stage feasible schedule for `(openFacility,
selectMode)` and any dual feasible `dual₀` at weight `w`, there exist simultaneous primal and
dual optimal solutions with zero duality gap. -/
theorem scnd_subproblem_strong_duality_of_dualFeasible
    {S : SupplyChainInstance I J K L M T} {w : ℝ}
    {openFacility : J ⊕ K → T → Bool} {selectMode : SupplyChainArc I J K L → M → Bool}
    (hPrimal : ∃ sol : SupplyChainSchedule I J K L M T,
      sol.openFacility = openFacility ∧ sol.selectMode = selectMode ∧
      IsScndSecondStageFeasible S sol)
    (hDual : ∃ dual₀ : ScndDualVar I J K L M T, IsScndDualFeasible S w dual₀) :
    ∃ (solStar : SupplyChainSchedule I J K L M T) (dualStar : ScndDualVar I J K L M T),
      solStar.openFacility = openFacility ∧
      solStar.selectMode = selectMode ∧
      IsScndSecondStageFeasible S solStar ∧
      (∀ sol : SupplyChainSchedule I J K L M T,
        sol.openFacility = openFacility → sol.selectMode = selectMode →
        IsScndSecondStageFeasible S sol →
        w * scndSecondStageCost S solStar + (1 - w) * scndEmissionObj S solStar ≤
          w * scndSecondStageCost S sol + (1 - w) * scndEmissionObj S sol) ∧
      IsScndDualFeasible S w dualStar ∧
      (∀ dual', IsScndDualFeasible S w dual' →
        scndDualObj S openFacility selectMode dual' ≤
          scndDualObj S openFacility selectMode dualStar) ∧
      scndDualObj S openFacility selectMode dualStar =
        w * scndSecondStageCost S solStar + (1 - w) * scndEmissionObj S solStar := by
  obtain ⟨sol₀, hOpen₀, hMode₀, hFeas₀⟩ := hPrimal
  obtain ⟨dual₀, hDual₀⟩ := hDual
  let z₀ : ScndPrimalVar I J K L M T → ℝ :=
    Sum.elim (fun p ↦ sol₀.flow p.1 p.2) (fun p ↦ sol₀.processed p.1 p.2)
  have hSched₀ :
      { openFacility := openFacility
        selectMode := selectMode
        flow := fun a m ↦ z₀ (Sum.inl (a, m))
        processed := fun j t ↦ z₀ (Sum.inr (j, t)) } = sol₀ :=
    schedule_eta_eq hOpen₀ hMode₀
  have hz₀ : LinearProgramming.IsIneqPrimalFeasible
      (scndSubMatrix S) (scndSubRhs S openFacility selectMode) z₀ :=
    (scnd_isIneqPrimalFeasible_iff S openFacility selectMode z₀).mpr (hSched₀.symm ▸ hFeas₀)
  obtain ⟨zStar, uStar, hzStarOpt, huStarOpt, hGap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      ⟨z₀, hz₀⟩ ⟨ineqDualOfScndDualVar dual₀, isIneqDualFeasible_ineqDualOfScndDualVar hDual₀⟩
  let solStar : SupplyChainSchedule I J K L M T :=
    { openFacility := openFacility
      selectMode := selectMode
      flow := fun a m ↦ zStar (Sum.inl (a, m))
      processed := fun j t ↦ zStar (Sum.inr (j, t)) }
  refine ⟨solStar, scndDualVarOfIneqDual uStar, rfl, rfl,
    (scnd_isIneqPrimalFeasible_iff S openFacility selectMode zStar).mp
      hzStarOpt.isIneqPrimalFeasible,
    fun sol' hOpen' hMode' hFeas' ↦ ?_,
    isScndDualFeasible_scndDualVarOfIneqDual huStarOpt.isIneqDualFeasible,
    fun dual' hdual' ↦ ?_, ?_⟩
  · let z' : ScndPrimalVar I J K L M T → ℝ :=
      Sum.elim (fun p ↦ sol'.flow p.1 p.2) (fun p ↦ sol'.processed p.1 p.2)
    have hSched' :
        { openFacility := openFacility
          selectMode := selectMode
          flow := fun a m ↦ z' (Sum.inl (a, m))
          processed := fun j t ↦ z' (Sum.inr (j, t)) } = sol' :=
      schedule_eta_eq hOpen' hMode'
    have hz' : LinearProgramming.IsIneqPrimalFeasible
        (scndSubMatrix S) (scndSubRhs S openFacility selectMode) z' :=
      (scnd_isIneqPrimalFeasible_iff S openFacility selectMode z').mpr (hSched'.symm ▸ hFeas')
    rw [← scndSubCost_dotProduct_schedule S w openFacility selectMode zStar,
      ← scndSubCost_dotProduct_eq S w sol' z' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    exact hzStarOpt.le_dotProduct hz'
  · rw [scndDualObj_scndDualVarOfIneqDual, ← scndDualObj_ineqDualOfScndDualVar]
    exact huStarOpt.dotProduct_le (isIneqDualFeasible_ineqDualOfScndDualVar hdual')
  · rw [scndDualObj_scndDualVarOfIneqDual, ← hGap,
      scndSubCost_dotProduct_schedule S w openFacility selectMode zStar]

/-- **Unconditional strong LP duality for the SCND second-stage subproblem under nonnegative
parameters and `w ∈ Set.Icc (0 : ℝ) 1`**: whenever there exists a second-stage feasible schedule
for `(openFacility, selectMode)`, simultaneous primal and dual optima exist with zero duality gap.
-/
theorem scnd_subproblem_strong_duality_of_feasible
    {S : SupplyChainInstance I J K L M T} (hS : S.IsNonneg) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {openFacility : J ⊕ K → T → Bool} {selectMode : SupplyChainArc I J K L → M → Bool}
    (hPrimal : ∃ sol : SupplyChainSchedule I J K L M T,
      sol.openFacility = openFacility ∧ sol.selectMode = selectMode ∧
      IsScndSecondStageFeasible S sol) :
    ∃ (solStar : SupplyChainSchedule I J K L M T) (dualStar : ScndDualVar I J K L M T),
      solStar.openFacility = openFacility ∧
      solStar.selectMode = selectMode ∧
      IsScndSecondStageFeasible S solStar ∧
      (∀ sol : SupplyChainSchedule I J K L M T,
        sol.openFacility = openFacility → sol.selectMode = selectMode →
        IsScndSecondStageFeasible S sol →
        w * scndSecondStageCost S solStar + (1 - w) * scndEmissionObj S solStar ≤
          w * scndSecondStageCost S sol + (1 - w) * scndEmissionObj S sol) ∧
      IsScndDualFeasible S w dualStar ∧
      (∀ dual', IsScndDualFeasible S w dual' →
        scndDualObj S openFacility selectMode dual' ≤
          scndDualObj S openFacility selectMode dualStar) ∧
      scndDualObj S openFacility selectMode dualStar =
        w * scndSecondStageCost S solStar + (1 - w) * scndEmissionObj S solStar :=
  scnd_subproblem_strong_duality_of_dualFeasible hPrimal
    ⟨ScndDualVar.zero I J K L M T, isScndDualFeasible_zero hS hw.1 hw.2⟩

/-- **Validity of SCND Benders optimality cuts across all first-stage decisions**: any dual
feasible multiplier `dual` at weight `w` yields a valid lower bound on `scndWeightedObj S w sol`
for every second-stage feasible schedule `sol`, regardless of `sol.openFacility` and
`sol.selectMode`. -/
theorem scnd_benders_cut_valid_across_firstStage
    {S : SupplyChainInstance I J K L M T} {w : ℝ} {dual : ScndDualVar I J K L M T}
    {sol : SupplyChainSchedule I J K L M T}
    (hDual : IsScndDualFeasible S w dual)
    (hPrimal : IsScndSecondStageFeasible S sol) :
    w * scndFirstStageCost S sol + scndDualObj S sol.openFacility sol.selectMode dual ≤
      scndWeightedObj S w sol := by
  rw [scndWeightedObj_eq_add]
  exact add_le_add_right (scndDualObj_le_weighted_secondStageCost hPrimal hDual) _

end SubproblemEquivalences

end SubproblemMatrixRepresentation

/-! ### 3. Concrete `(2, 2, 4, 10)` SCND instance and non-vacuity witness -/

section Witness22410

/-- Concrete `(2, 2, 4, 10)` sustainable supply chain network design instance with `2` suppliers,
`2` plants, `4` distribution centres, `10` customers, `2` transport modes, and `2` technologies. -/
noncomputable def scndInstance22410 :
    SupplyChainInstance (Fin 2) (Fin 2) (Fin 4) (Fin 10) (Fin 2) (Fin 2) where
  fixedOpenCost := fun j t ↦
    match j, t with
    | Sum.inl _, 0 => 100
    | Sum.inl _, 1 => 140
    | Sum.inr _, 0 => 60
    | Sum.inr _, 1 => 85
  supplierProcCost := fun _ ↦ 3
  facilityProcCost := fun _ t ↦ if t = 0 then 4 else 6
  supplierCap := fun _ ↦ 12
  facilityCap := fun _ ↦ 12
  fixedTransportCost := fun _ m ↦ if m = 0 then 10 else 15
  varTransportCost := fun _ m ↦ if m = 0 then 2 else 3
  minVolume := fun _ _ ↦ 1 / 4
  maxCapacity := fun _ _ ↦ 10
  supplierEmission := fun _ ↦ 5
  facilityEmission := fun _ t ↦ if t = 0 then 6 else 3
  transportEmission := fun _ m ↦ if m = 0 then 4 else 2
  demand := fun _ ↦ 2
  maxPlants := 2
  maxDCs := 4

/-- `scndInstance22410` satisfies parameter nonnegativity `SupplyChainInstance.IsNonneg`. -/
theorem scndInstance22410_isNonneg : scndInstance22410.IsNonneg := by
  rw [SupplyChainInstance.isNonneg_iff]
  refine ⟨fun j t ↦ ?_, fun _ ↦ ?_, fun _ t ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ m ↦ ?_, fun _ m ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_,
    fun _ t ↦ ?_, fun _ m ↦ ?_, fun _ ↦ ?_⟩
  · rcases j with j | k <;> fin_cases t <;> norm_num [scndInstance22410]
  · norm_num [scndInstance22410]
  · fin_cases t <;> norm_num [scndInstance22410]
  · norm_num [scndInstance22410]
  · norm_num [scndInstance22410]
  · fin_cases m <;> norm_num [scndInstance22410]
  · fin_cases m <;> norm_num [scndInstance22410]
  · norm_num [scndInstance22410]
  · norm_num [scndInstance22410]
  · norm_num [scndInstance22410]
  · fin_cases t <;> norm_num [scndInstance22410]
  · fin_cases m <;> norm_num [scndInstance22410]
  · norm_num [scndInstance22410]

/-- Explicit first- and second-stage feasible schedule for `scndInstance22410` routing `20` units
of product across both technologies and both transport modes. -/
noncomputable def scndSchedule22410 :
    SupplyChainSchedule (Fin 2) (Fin 2) (Fin 4) (Fin 10) (Fin 2) (Fin 2) where
  openFacility := fun j t ↦
    match j with
    | Sum.inl j => j == t
    | Sum.inr _ => t == 0
  selectMode := fun a m ↦
    match a with
    | Sum.inl _ => m == 0
    | Sum.inr (Sum.inl _) => m == 1
    | Sum.inr (Sum.inr _) => m == 0
  flow := fun a m ↦
    match a with
    | Sum.inl _ => if m = 0 then 5 else 0
    | Sum.inr (Sum.inl _) => if m = 1 then 5 / 2 else 0
    | Sum.inr (Sum.inr _) => if m = 0 then 1 / 2 else 0
  processed := fun j t ↦
    match j with
    | Sum.inl 0 => if t = 0 then 10 else 0
    | Sum.inl 1 => if t = 1 then 10 else 0
    | Sum.inr _ => if t = 0 then 5 else 0

/-- `scndSchedule22410` satisfies combined first- and second-stage SCND feasibility
`IsScndFeasible scndInstance22410 scndSchedule22410`. -/
theorem isScndFeasible_scndSchedule22410 :
    IsScndFeasible scndInstance22410 scndSchedule22410 := by
  rw [isScndFeasible_iff, isScndFirstStageFeasible_iff, isScndSecondStageFeasible_iff]
  refine ⟨⟨fun j ↦ ?_, fun a ↦ ?_, ?_, ?_⟩,
    ⟨fun j ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun l ↦ ?_, fun i ↦ ?_,
     fun j t ↦ ?_, fun a m ↦ ?_, fun a m ↦ ?_, fun a m ↦ ?_, fun j t ↦ ?_⟩⟩
  · rcases j with j | k
    · fin_cases j <;> simp only [Fin.sum_univ_two, scndSchedule22410] <;>
        norm_num [boolInd_true, boolInd_false]
    · simp only [Fin.sum_univ_two, scndSchedule22410]
      norm_num [boolInd_true, boolInd_false]
  · rcases a with ⟨i, j⟩ | ⟨j, k⟩ | ⟨k, l⟩ <;>
      simp only [Fin.sum_univ_two, scndSchedule22410] <;>
      norm_num [boolInd_true, boolInd_false]
  · simp only [Fin.sum_univ_two, scndSchedule22410, scndInstance22410]
    norm_num [boolInd_true, boolInd_false]
  · simp only [Fin.sum_univ_two, scndSchedule22410, scndInstance22410, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [boolInd_true, boolInd_false]
  · simp only [Fin.sum_univ_two, scndSchedule22410, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [Fin.sum_univ_two, scndSchedule22410, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · fin_cases j <;>
      simp only [Fin.sum_univ_two, scndSchedule22410, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] <;> norm_num
  · simp only [Fin.sum_univ_two, scndSchedule22410, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [Fin.sum_univ_two, scndSchedule22410, scndInstance22410, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [Fin.sum_univ_two, scndSchedule22410, scndInstance22410, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · rcases j with j | k
    · fin_cases j <;> fin_cases t <;>
        simp only [scndSchedule22410, scndInstance22410] <;>
        norm_num [boolInd_true, boolInd_false]
    · fin_cases t <;>
        simp only [scndSchedule22410, scndInstance22410] <;>
        norm_num [boolInd_true, boolInd_false]
  · rcases a with ⟨i, j⟩ | ⟨j, k⟩ | ⟨k, l⟩ <;> fin_cases m <;>
      simp only [scndSchedule22410, scndInstance22410] <;>
      norm_num [boolInd_true, boolInd_false]
  · rcases a with ⟨i, j⟩ | ⟨j, k⟩ | ⟨k, l⟩ <;> fin_cases m <;>
      simp only [scndSchedule22410, scndInstance22410] <;>
      norm_num [boolInd_true, boolInd_false]
  · rcases a with ⟨i, j⟩ | ⟨j, k⟩ | ⟨k, l⟩ <;> fin_cases m <;>
      simp only [scndSchedule22410] <;> norm_num
  · rcases j with j | k
    · fin_cases j <;> fin_cases t <;> simp only [scndSchedule22410] <;> norm_num
    · fin_cases t <;> simp only [scndSchedule22410] <;> norm_num

/-- Explicit dual feasible witness for `scndInstance22410` at scalarization weight `w = 1 / 2`
achieving strictly positive dual objective value `360`. -/
def scndDual22410 :
    ScndDualVar (Fin 2) (Fin 2) (Fin 4) (Fin 10) (Fin 2) (Fin 2) where
  plantFlowDual := fun _ ↦ 10
  dcFlowDual := fun _ ↦ 16
  plantProcDual := fun _ ↦ 4
  dcProcDual := fun _ ↦ 4
  demandDual := fun _ ↦ 18
  supplierCapDual := fun _ ↦ 0
  facilityCapDual := fun _ _ ↦ 0
  arcUpperDual := fun _ _ ↦ 0
  arcLowerDual := fun _ _ ↦ 0

/-- `scndDual22410` is dual feasible for `scndInstance22410` at scalarization weight `1 / 2`. -/
theorem isScndDualFeasible_scndDual22410 :
    IsScndDualFeasible scndInstance22410 (1 / 2) scndDual22410 := by
  rw [isScndDualFeasible_iff]
  refine ⟨fun i j m ↦ ?_, fun j k m ↦ ?_, fun k l m ↦ ?_, fun j t ↦ ?_, fun k t ↦ ?_,
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · fin_cases m <;> norm_num [scndDual22410, scndInstance22410]
  · fin_cases m <;> norm_num [scndDual22410, scndInstance22410]
  · fin_cases m <;> norm_num [scndDual22410, scndInstance22410]
  · fin_cases t <;> norm_num [scndDual22410, scndInstance22410]
  · fin_cases t <;> norm_num [scndDual22410, scndInstance22410]
  · norm_num [scndDual22410]
  · norm_num [scndDual22410]
  · norm_num [scndDual22410]
  · norm_num [scndDual22410]
  · norm_num [scndDual22410]

/-- `scndDual22410` attains strictly positive dual objective value (`360 > 0`) on
`(scndSchedule22410.openFacility, scndSchedule22410.selectMode)`. -/
theorem scndDualObj_scndDual22410_pos :
    0 < scndDualObj scndInstance22410 scndSchedule22410.openFacility
      scndSchedule22410.selectMode scndDual22410 := by
  rw [scndDualObj_def]
  simp only [scndInstance22410, scndDual22410, mul_zero, sub_zero,
    Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Combined non-vacuity witness on `scndInstance22410`: parameter nonnegativity, primal
feasibility of `scndSchedule22410`, dual feasibility of `scndDual22410` at `w = 1 / 2`, and
strictly positive dual objective value. -/
theorem scnd22410_witnesses :
    scndInstance22410.IsNonneg ∧
      IsScndFeasible scndInstance22410 scndSchedule22410 ∧
      IsScndDualFeasible scndInstance22410 (1 / 2) scndDual22410 ∧
      0 < scndDualObj scndInstance22410 scndSchedule22410.openFacility
        scndSchedule22410.selectMode scndDual22410 :=
  ⟨scndInstance22410_isNonneg, isScndFeasible_scndSchedule22410,
    isScndDualFeasible_scndDual22410, scndDualObj_scndDual22410_pos⟩

end Witness22410

end Papers.arxiv_2610_04070

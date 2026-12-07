module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Ranjan Pathy and Hamed Rahimian,
   "An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support",
   arXiv:2609.33946 (v1), https://arxiv.org/abs/2609.33946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_33946.ChanceProblem

/-!
# Supply-Chain Test Formulations, Performance Profiles, and Data Generation Bounds

Formalizes Sections 7.1 and 7.4 and Appendix EC.2 of Soumya
Ranjan Pathy and Hamed Rahimian, *An Intersection Cutting Plane Algorithm for Chance-Constrained
Programs with Finite Support* (`arXiv:2609.33946v1`):

- **Section 7.1.1 (non-recourse model)**: deterministic constraint matrix
  `nrConstraintMatrix d`
  and demand vector `nrRhs r ω` embedding the static production-distribution chance-constrained
  program directly into `ccpFeasibleSet` and `IsCCPOptimal` over `nonRecourseScenarioSet`.
- **Section 7.1.2 (recourse model)**: two-stage recourse supply-chain
  scenario sets `recourseSupplyScenarioSet`, chance-constrained equivalence
  `mem_ccpFeasibleSet_recourseSupply_iff`, reduction to deterministic
  `(recourseSupplyTechMatrix, recourseSupplyRecMatrix d, recourseSupplyRhs r ω)`, and
  verification of standing assumptions **A1** (`hasNonemptyScenarios_recourseSupplyScenarioSet`) and
  **A2** (`hasCommonRecessionCone_recourseSupplyScenarioSet`) whenever every retailer `j` has at
  least one positive delivery rate `0 < d i j`.
- **Section 7.4 (Performance profiles)**: normalized performance scores
  `normalizedPerfScore ∈ [0, 1]` (`0` at minimum via `normalizedPerfScore_eq_zero_iff`, `1` at
  maximum via `normalizedPerfScore_eq_one_iff`) and empirical cumulative distribution functions
  `perfProfileCDF` taking values in `[0, 1]` monotonically in `τ`.
- **Appendix EC.2 (Eqs. (21)–(22))**: delivery-rate clipping
  `clippedDeliveryRate c μ ∈ [0, 1]`, cardinality bound `Nat.floor ((7 / 10 : ℝ) * n) < n`,
  and positive semidefiniteness of the rank-one sample covariance matrix `ecCovMatrix v`
  (`PosSemidef`).

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `nrConstraintMatrix`, `nrRhs`, `mem_ccpFeasibleSet_nr_iff`,
  `mem_ccpFeasibleSet_nr_iff_sum_violated_le`.
- `recourseSupplyScenarioSet`, `mem_ccpFeasibleSet_recourseSupply_iff`,
  `recourseSupplyTechMatrix`, `recourseSupplyRecMatrix`, `recourseSupplyRhs`,
  `recourseSupplyScenarioSet_eq_recourseScenarioSet`,
  `hasNonemptyScenarios_recourseSupplyScenarioSet`,
  `hasCommonRecessionCone_recourseSupplyScenarioSet`.
- `normalizedPerfScore`, `normalizedPerfScore_mem_Icc`, `normalizedPerfScore_eq_zero_iff`,
  `normalizedPerfScore_eq_one_iff`, `perfProfileCDF`, `perfProfileCDF_mem_Icc`,
  `perfProfileCDF_mono`.
- `clippedDeliveryRate`, `clippedDeliveryRate_mem_Icc`, `floor_seven_tenths_lt`, `ecCovMatrix`,
  `posSemidef_ecCovMatrix`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2609_33946

/-! ### Section 7.1.1: Non-Recourse Production-Distribution Formulation -/

section NonRecourseModel

variable {I J Ω : Type*}

/-- Block constraint matrix `A` for Section 7.1.1 mapping shipment variables `x : I × J → ℝ`
to per-retailer effective deliveries `∑ i, d i j * x (i, j)`. -/
def nrConstraintMatrix [DecidableEq J] (d : I → J → ℝ) : Matrix J (I × J) ℝ :=
  Matrix.of fun j e ↦ if e.2 = j then d e.1 j else 0

@[simp, grind =]
theorem nrConstraintMatrix_mulVec [Fintype I] [Fintype J] [DecidableEq J] (d : I → J → ℝ)
    (x : I × J → ℝ) (j : J) :
    (nrConstraintMatrix d *ᵥ x) j = ∑ i : I, d i j * x (i, j) := by
  simp only [nrConstraintMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j' : J, (if j' = j then d i j else 0) * x (i, j')
        = ∑ j' : J, (if j' = j then d i j * x (i, j) else 0) :=
      Finset.sum_congr rfl fun j' _ ↦ by
        by_cases hj : j' = j
        · subst hj; simp
        · simp [hj]
    _ = d i j * x (i, j) := by simp

/-- Right-hand side demand vector `b^ω = r_{·, ω}` for Section 7.1.1. -/
def nrRhs (r : J → Ω → ℝ) (ω : Ω) : J → ℝ :=
  fun j ↦ r j ω

@[simp, grind =]
lemma nrRhs_apply (r : J → Ω → ℝ) (ω : Ω) (j : J) : nrRhs r ω j = r j ω := by
  rw [nrRhs]

/-- Exact equivalence between the static production-distribution chance constraint in
Section 7.1.1 and membership in `ccpFeasibleSet` over `nonRecourseScenarioSet`. -/
theorem mem_ccpFeasibleSet_nr_iff [Fintype I] [Fintype J] [DecidableEq J] [Fintype Ω]
    (d : I → J → ℝ) (r : J → Ω → ℝ) (p : Ω → ℝ) (ε : ℝ) (x : I × J → ℝ) :
    x ∈ ccpFeasibleSet {x | ∀ e, 0 ≤ x e}
        (fun ω ↦ nonRecourseScenarioSet (nrConstraintMatrix d) (nrRhs r ω)) p ε ↔
      (∀ e, 0 ≤ x e) ∧
        1 - ε ≤ ∑ ω : Ω, if (∀ j : J, r j ω ≤ ∑ i : I, d i j * x (i, j)) then p ω else 0 := by
  classical
  rw [mem_ccpFeasibleSet_iff, ChanceConstrained.isWeightedJCCFeasible_def]
  have hsum_eq :
      ∑ ω ∈ ChanceConstrained.feasibleScenarios
          (fun ω ↦ nonRecourseScenarioSet (nrConstraintMatrix d) (nrRhs r ω)) x, p ω =
        ∑ ω : Ω, if (∀ j : J, r j ω ≤ ∑ i : I, d i j * x (i, j)) then p ω else 0 := by
    have hfilt : ChanceConstrained.feasibleScenarios
          (fun ω ↦ nonRecourseScenarioSet (nrConstraintMatrix d) (nrRhs r ω)) x =
        Finset.univ.filter (fun ω ↦ ∀ j : J, r j ω ≤ ∑ i : I, d i j * x (i, j)) := by
      ext ω
      simp [mem_nonRecourseScenarioSet_iff]
    rw [hfilt, Finset.sum_filter]
  rw [Set.mem_ofPred_eq, hsum_eq]

/-- Violated-mass version of `mem_ccpFeasibleSet_nr_iff` when `∑ ω, p ω = 1`. -/
theorem mem_ccpFeasibleSet_nr_iff_sum_violated_le [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype Ω] (d : I → J → ℝ) (r : J → Ω → ℝ) {p : Ω → ℝ} (hsum : ∑ ω, p ω = 1) (ε : ℝ)
    (x : I × J → ℝ) :
    x ∈ ccpFeasibleSet {x | ∀ e, 0 ≤ x e}
        (fun ω ↦ nonRecourseScenarioSet (nrConstraintMatrix d) (nrRhs r ω)) p ε ↔
      (∀ e, 0 ≤ x e) ∧
        ∑ ω : Ω, (if ¬ ∀ j : J, r j ω ≤ ∑ i : I, d i j * x (i, j) then p ω else 0) ≤ ε := by
  classical
  rw [mem_ccpFeasibleSet_iff,
    ChanceConstrained.isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le hsum]
  have hsum_eq :
      ∑ ω ∈ ChanceConstrained.infeasibleScenarios
          (fun ω ↦ nonRecourseScenarioSet (nrConstraintMatrix d) (nrRhs r ω)) x, p ω =
        ∑ ω : Ω, (if ¬ ∀ j : J, r j ω ≤ ∑ i : I, d i j * x (i, j) then p ω else 0) := by
    have hfilt : ChanceConstrained.infeasibleScenarios
          (fun ω ↦ nonRecourseScenarioSet (nrConstraintMatrix d) (nrRhs r ω)) x =
        Finset.univ.filter (fun ω ↦ ¬ ∀ j : J, r j ω ≤ ∑ i : I, d i j * x (i, j)) := by
      ext ω
      simp [mem_nonRecourseScenarioSet_iff]
    rw [hfilt, Finset.sum_filter]
  rw [Set.mem_ofPred_eq, hsum_eq]

end NonRecourseModel

/-! ### Section 7.1.2: Two-Stage Recourse Production-Distribution Formulation -/

section RecourseSupplyModel

variable {I J : Type*}

/-- Scenario-feasible set `S_ω` from Section 7.1.2: nonnegative first-stage productions
`x : I → ℝ` admitting nonnegative second-stage shipments `y : I × J → ℝ` with
`∑ j, y (i, j) ≤ x i` for all `i ∈ I` and `r j ≤ ∑ i, d i j * y (i, j)` for all `j ∈ J`. -/
def recourseSupplyScenarioSet [Fintype I] [Fintype J] (d : I → J → ℝ) (r : J → ℝ) :
    Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ y : I × J → ℝ, (∀ e, 0 ≤ y e) ∧
    (∀ i, ∑ j : J, y (i, j) ≤ x i) ∧ (∀ j, r j ≤ ∑ i : I, d i j * y (i, j))}

lemma recourseSupplyScenarioSet_def [Fintype I] [Fintype J] (d : I → J → ℝ) (r : J → ℝ) :
    recourseSupplyScenarioSet d r =
      {x | (∀ i, 0 ≤ x i) ∧ ∃ y : I × J → ℝ, (∀ e, 0 ≤ y e) ∧
        (∀ i, ∑ j : J, y (i, j) ≤ x i) ∧ (∀ j, r j ≤ ∑ i : I, d i j * y (i, j))} := by
  rw [recourseSupplyScenarioSet]

@[simp, grind =]
lemma mem_recourseSupplyScenarioSet_iff [Fintype I] [Fintype J] {d : I → J → ℝ} {r : J → ℝ}
    {x : I → ℝ} :
    x ∈ recourseSupplyScenarioSet d r ↔
      (∀ i, 0 ≤ x i) ∧ ∃ y : I × J → ℝ, (∀ e, 0 ≤ y e) ∧
        (∀ i, ∑ j : J, y (i, j) ≤ x i) ∧ (∀ j, r j ≤ ∑ i : I, d i j * y (i, j)) := by
  rw [recourseSupplyScenarioSet_def]; rfl

/-- Exact equivalence between the recourse production-distribution chance constraint in
Section 7.1.2 and membership in `ccpFeasibleSet` over `recourseSupplyScenarioSet`. -/
theorem mem_ccpFeasibleSet_recourseSupply_iff {Ω : Type*} [Fintype I] [Fintype J] [Fintype Ω]
    (d : I → J → ℝ) (r : Ω → J → ℝ) (p : Ω → ℝ) (ε : ℝ) (x : I → ℝ) :
    x ∈ ccpFeasibleSet {x | ∀ i, 0 ≤ x i} (fun ω ↦ recourseSupplyScenarioSet d (r ω)) p ε ↔
      (∀ i, 0 ≤ x i) ∧
        1 - ε ≤ ∑ ω : Ω,
          {ω' | ∃ y : I × J → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ i, ∑ j : J, y (i, j) ≤ x i) ∧
            (∀ j, r ω' j ≤ ∑ i : I, d i j * y (i, j))}.indicator p ω := by
  classical
  rw [mem_ccpFeasibleSet_iff, ChanceConstrained.isWeightedJCCFeasible_def, Set.mem_ofPred_eq]
  refine and_congr_right fun hx0 ↦ ?_
  have hfilt : ChanceConstrained.feasibleScenarios
        (fun ω ↦ recourseSupplyScenarioSet d (r ω)) x =
      Finset.univ.filter fun ω ↦ ∃ y : I × J → ℝ, (∀ e, 0 ≤ y e) ∧
        (∀ i, ∑ j : J, y (i, j) ≤ x i) ∧ (∀ j, r ω j ≤ ∑ i : I, d i j * y (i, j)) := by
    ext ω
    simp [mem_recourseSupplyScenarioSet_iff, hx0]
  rw [hfilt, Finset.sum_filter]
  have hsum_eq :
      (∑ ω : Ω, if ∃ y : I × J → ℝ, (∀ e, 0 ≤ y e) ∧
          (∀ i, ∑ j : J, y (i, j) ≤ x i) ∧ (∀ j, r ω j ≤ ∑ i : I, d i j * y (i, j))
        then p ω else 0) =
      ∑ ω : Ω, {ω' | ∃ y : I × J → ℝ, (∀ e, 0 ≤ y e) ∧ (∀ i, ∑ j : J, y (i, j) ≤ x i) ∧
        (∀ j, r ω' j ≤ ∑ i : I, d i j * y (i, j))}.indicator p ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [Set.indicator]
  rw [hsum_eq]

end RecourseSupplyModel

section RecourseSupplyReduction

variable {I J : Type*}

/-- Deterministic technology matrix `T` encoding `x_i - ∑_j y_{ij} ≥ 0` and `x_i ≥ 0`. -/
def recourseSupplyTechMatrix [DecidableEq I] : Matrix ((I ⊕ J) ⊕ I) I ℝ :=
  Matrix.of fun row i ↦ match row with
    | .inl (.inl i') => if i = i' then 1 else 0
    | .inl (.inr _) => 0
    | .inr i' => if i = i' then 1 else 0

/-- Deterministic recourse matrix `W` encoding `-∑_j y_{ij}` and `∑_i d_{ij} y_{ij}`. -/
def recourseSupplyRecMatrix [DecidableEq I] [DecidableEq J] (d : I → J → ℝ) :
    Matrix ((I ⊕ J) ⊕ I) (I × J) ℝ :=
  Matrix.of fun row e ↦ match row with
    | .inl (.inl i') => if e.1 = i' then -1 else 0
    | .inl (.inr j') => if e.2 = j' then d e.1 j' else 0
    | .inr _ => 0

/-- Scenario right-hand side vector for `recourseSupplyTechMatrix` and `recourseSupplyRecMatrix`.
-/
def recourseSupplyRhs (r : J → ℝ) : (I ⊕ J) ⊕ I → ℝ :=
  Sum.elim (Sum.elim 0 r) 0

/-- Exact equivalence between `recourseSupplyScenarioSet d r` (Section 7.1.2) and
`recourseScenarioSet` with deterministic `(T, W)` (Eq. (5)). -/
theorem recourseSupplyScenarioSet_eq_recourseScenarioSet [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (d : I → J → ℝ) (r : J → ℝ) :
    recourseSupplyScenarioSet d r =
      recourseScenarioSet (recourseSupplyTechMatrix (I := I) (J := J))
        (recourseSupplyRecMatrix d) (recourseSupplyRhs r) := by
  ext x
  rw [mem_recourseSupplyScenarioSet_iff, mem_recourseScenarioSet_iff]
  have hT_inl (i' : I) :
      (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x) (.inl (.inl i')) = x i' := by
    simp [recourseSupplyTechMatrix, Matrix.mulVec, dotProduct]
  have hT_j (j' : J) :
      (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x) (.inl (.inr j')) = 0 := by
    simp [recourseSupplyTechMatrix, Matrix.mulVec, dotProduct]
  have hT_inr (i' : I) :
      (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x) (.inr i') = x i' := by
    simp [recourseSupplyTechMatrix, Matrix.mulVec, dotProduct]
  have hW_inl (y : I × J → ℝ) (i' : I) :
      (recourseSupplyRecMatrix d *ᵥ y) (.inl (.inl i')) = -∑ j : J, y (i', j) := by
    simp only [recourseSupplyRecMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hinner : ∀ i : I, (∑ j : J, (if i = i' then (-1 : ℝ) else 0) * y (i, j)) =
        if i = i' then -∑ j : J, y (i', j) else 0 := fun i ↦ by
      by_cases hi : i = i'
      · subst hi; simp [Finset.sum_neg_distrib]
      · simp [hi]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hW_j (y : I × J → ℝ) (j' : J) :
      (recourseSupplyRecMatrix d *ᵥ y) (.inl (.inr j')) = ∑ i : I, d i j' * y (i, j') := by
    simp only [recourseSupplyRecMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ j : J, (if j = j' then d i j' else 0) * y (i, j) =
        if j = j' then d i j' * y (i, j') else 0 := fun j ↦ by
      by_cases hj : j = j'
      · subst hj; simp
      · simp [hj]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hW_inr (y : I × J → ℝ) (i' : I) :
      (recourseSupplyRecMatrix d *ᵥ y) (.inr i') = 0 := by
    simp [recourseSupplyRecMatrix, Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨hx0, y, hy0, hcap, hdem⟩
    refine ⟨y, hy0, fun row ↦ ?_⟩
    rcases row with ((i' | j') | i')
    · change (0 : ℝ) ≤ (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x +
        recourseSupplyRecMatrix d *ᵥ y) (.inl (.inl i'))
      rw [Pi.add_apply, hT_inl, hW_inl]; linarith [hcap i']
    · change r j' ≤ (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x +
        recourseSupplyRecMatrix d *ᵥ y) (.inl (.inr j'))
      rw [Pi.add_apply, hT_j, hW_j, zero_add]; exact hdem j'
    · change (0 : ℝ) ≤ (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x +
        recourseSupplyRecMatrix d *ᵥ y) (.inr i')
      rw [Pi.add_apply, hT_inr, hW_inr, add_zero]; exact hx0 i'
  · rintro ⟨y, hy0, hTW⟩
    refine ⟨fun i ↦ ?_, y, hy0, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : (0 : ℝ) ≤ (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x +
          recourseSupplyRecMatrix d *ᵥ y) (.inr i) := hTW (.inr i)
      rw [Pi.add_apply, hT_inr, hW_inr, add_zero] at hi
      exact hi
    · have hi : (0 : ℝ) ≤ (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x +
          recourseSupplyRecMatrix d *ᵥ y) (.inl (.inl i)) := hTW (.inl (.inl i))
      rw [Pi.add_apply, hT_inl, hW_inl] at hi
      linarith
    · have hj : r j ≤ (recourseSupplyTechMatrix (I := I) (J := J) *ᵥ x +
          recourseSupplyRecMatrix d *ᵥ y) (.inl (.inr j)) := hTW (.inl (.inr j))
      rw [Pi.add_apply, hT_j, hW_j, zero_add] at hj
      exact hj

/-- **Assumption A1** for Section 7.1.2 recourse scenario sets `S_ω`: whenever every retailer `j`
has a compatible manufacturer `i` with `0 < d i j`, every scenario set
`recourseSupplyScenarioSet d (r ω)` is nonempty. -/
theorem hasNonemptyScenarios_recourseSupplyScenarioSet {Ω : Type*} [Fintype I] [Fintype J]
    {d : I → J → ℝ} (hd : ∀ j : J, ∃ i : I, 0 < d i j) (r : Ω → J → ℝ) :
    HasNonemptyScenarios fun ω ↦ recourseSupplyScenarioSet d (r ω) := by
  rw [hasNonemptyScenarios_iff]
  intro ω
  classical
  let m : J → I := fun j ↦ (hd j).choose
  let y : I × J → ℝ := fun e ↦ if e.1 = m e.2 then max (r ω e.2) 0 / d (m e.2) e.2 else 0
  let x : I → ℝ := fun i ↦ ∑ j : J, y (i, j)
  have hd_pos : ∀ j, 0 < d (m j) j := fun j ↦ (hd j).choose_spec
  have hy0 : ∀ e, 0 ≤ y e := fun e ↦ by
    by_cases h : e.1 = m e.2
    · simp only [y, h, ↓reduceIte]
      exact div_nonneg (le_max_right _ _) (hd_pos e.2).le
    · simp only [y, h, ↓reduceIte, le_rfl]
  refine ⟨x, fun i ↦ Finset.sum_nonneg fun j _ ↦ hy0 (i, j), y, hy0, fun i ↦ le_rfl, fun j ↦ ?_⟩
  have hsum : ∑ i : I, d i j * y (i, j) = max (r ω j) 0 := by
    have hterm : ∀ i : I, d i j * y (i, j) =
        if i = m j then d (m j) j * (max (r ω j) 0 / d (m j) j) else 0 := fun i ↦ by
      by_cases h : i = m j
      · subst h; simp [y]
      · simp [y, h]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel₀ _ (hd_pos j).ne'
  rw [hsum]
  exact le_max_left _ _

/-- **Assumption A2** for Section 7.1.2 recourse scenario sets `S_ω`: when `∀ j, ∃ i, 0 < d i j`,
the scenario sets `recourseSupplyScenarioSet d (r ω)` share the common recession cone
`ℝ_+^I = {r : I → ℝ | ∀ i, 0 ≤ r i}`. -/
theorem hasCommonRecessionCone_recourseSupplyScenarioSet {Ω : Type*} [Fintype I] [Fintype J]
    {d : I → J → ℝ} (hd : ∀ j : J, ∃ i : I, 0 < d i j) (r : Ω → J → ℝ) :
    HasCommonRecessionCone
      (fun ω ↦ recourseSupplyScenarioSet d (r ω))
      { carrier := {v : I → ℝ | ∀ i, 0 ≤ v i}
        zero_mem' := fun _ ↦ le_rfl
        add_mem' := fun {_ _} hu hv i ↦ add_nonneg (hu i) (hv i)
        smul_mem' := fun c _ hv i ↦ mul_nonneg c.2 (hv i) } := by
  rw [hasCommonRecessionCone_iff]
  intro ω
  refine SetLike.ext fun v ↦ ?_
  change v ∈ Set.recessionCone ℝ (recourseSupplyScenarioSet d (r ω)) ↔ ∀ i, 0 ≤ v i
  rw [Set.mem_recessionCone]
  change (∀ x : I → ℝ, x ∈ recourseSupplyScenarioSet d (r ω) →
      ∀ t : ℝ, 0 ≤ t → x + t • v ∈ recourseSupplyScenarioSet d (r ω)) ↔ ∀ i, 0 ≤ v i
  constructor
  · intro hv i
    obtain ⟨x₀, hx₀⟩ :=
      (hasNonemptyScenarios_iff.mp (hasNonemptyScenarios_recourseSupplyScenarioSet hd r)) ω
    by_contra hneg
    have hvi : v i < 0 := lt_of_not_ge hneg
    let t : ℝ := -(x₀ i + 1) / v i
    have ht0 : 0 ≤ t := div_nonneg_of_nonpos (by linarith [hx₀.1 i]) hvi.le
    have hxti := (hv x₀ hx₀ t ht0).1 i
    simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hvi.ne] at hxti
    linarith
  · rintro hv0 x ⟨hx0, y, hy0, hcap, hdem⟩ t ht0
    refine ⟨fun i ↦ add_nonneg (hx0 i) (mul_nonneg ht0 (hv0 i)), y, hy0, fun i ↦ ?_, hdem⟩
    have hnn : 0 ≤ t * v i := mul_nonneg ht0 (hv0 i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hcap i]

end RecourseSupplyReduction

/-! ### Section 7.4: Performance Profiles and Empirical CDFs -/

section PerformanceProfiles

variable {A S : Type*}

/-- Normalized performance score
`P_a^s = (val a - min_{a'} val a') / (max_{a'} val a' - min_{a'} val a')`
from Section 7.4 (`main_R0.tex`, lines 1157–1160 and 1199–1201). -/
noncomputable def normalizedPerfScore [Fintype A] [Nonempty A] (val : A → ℝ) (a : A) : ℝ :=
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty val
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty val
  (val a - m) / (M - m)

lemma normalizedPerfScore_def [Fintype A] [Nonempty A] (val : A → ℝ) (a : A) :
    normalizedPerfScore val a =
      (val a - Finset.univ.inf' Finset.univ_nonempty val) /
        (Finset.univ.sup' Finset.univ_nonempty val -
          Finset.univ.inf' Finset.univ_nonempty val) := by
  rw [normalizedPerfScore]

/-- Whenever `min val < max val`, `normalizedPerfScore val a ∈ [0, 1]`. -/
theorem normalizedPerfScore_mem_Icc [Fintype A] [Nonempty A] (val : A → ℝ) (a : A)
    (hspread : Finset.univ.inf' Finset.univ_nonempty val <
      Finset.univ.sup' Finset.univ_nonempty val) :
    normalizedPerfScore val a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [normalizedPerfScore_def, Set.mem_Icc]
  have hden : 0 < Finset.univ.sup' Finset.univ_nonempty val -
      Finset.univ.inf' Finset.univ_nonempty val := sub_pos.mpr hspread
  have hlo : Finset.univ.inf' Finset.univ_nonempty val ≤ val a :=
    Finset.inf'_le val (Finset.mem_univ a)
  have hhi : val a ≤ Finset.univ.sup' Finset.univ_nonempty val :=
    Finset.le_sup' val (Finset.mem_univ a)
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_one hden).mpr (sub_le_sub_right hhi _)⟩

/-- When `min val < max val`, `normalizedPerfScore val a = 0` if and only if `a` attains the
minimum value (`P_a^s = 0` for the fastest approach). -/
theorem normalizedPerfScore_eq_zero_iff [Fintype A] [Nonempty A] (val : A → ℝ) (a : A)
    (hspread : Finset.univ.inf' Finset.univ_nonempty val <
      Finset.univ.sup' Finset.univ_nonempty val) :
    normalizedPerfScore val a = 0 ↔ val a = Finset.univ.inf' Finset.univ_nonempty val := by
  rw [normalizedPerfScore_def, div_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  simp [hspread.ne']

/-- When `min val < max val`, `normalizedPerfScore val a = 1` if and only if `a` attains the
maximum value (`P_a^s = 1` for the slowest approach). -/
theorem normalizedPerfScore_eq_one_iff [Fintype A] [Nonempty A] (val : A → ℝ) (a : A)
    (hspread : Finset.univ.inf' Finset.univ_nonempty val <
      Finset.univ.sup' Finset.univ_nonempty val) :
    normalizedPerfScore val a = 1 ↔ val a = Finset.univ.sup' Finset.univ_nonempty val := by
  rw [normalizedPerfScore_def, div_eq_one_iff_eq (sub_ne_zero.mpr hspread.ne')]
  constructor <;> intro h <;> linarith

/-- Empirical cumulative distribution function `F_a(τ) = (1 / |S|) ∑_{s ∈ S} 1[score a s ≤ τ]`
from Section 7.4. -/
noncomputable def perfProfileCDF [Fintype S] (score : A → S → ℝ) (a : A) (τ : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun s : S ↦ score a s ≤ τ).card : ℝ) / (Fintype.card S : ℝ)

lemma perfProfileCDF_def [Fintype S] (score : A → S → ℝ) (a : A) (τ : ℝ) :
    perfProfileCDF score a τ =
      by classical exact ((Finset.univ.filter fun s : S ↦ score a s ≤ τ).card : ℝ) /
        (Fintype.card S : ℝ) := by
  rw [perfProfileCDF]

/-- `perfProfileCDF score a τ` always takes values in `[0, 1]`. -/
theorem perfProfileCDF_mem_Icc [Fintype S] [Nonempty S] (score : A → S → ℝ) (a : A) (τ : ℝ) :
    perfProfileCDF score a τ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [perfProfileCDF_def, Set.mem_Icc]
  have hpos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Finset.univ.filter fun s : S ↦ score a s ≤ τ).card ≤ Fintype.card S :=
    (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
  exact Nat.cast_le.mpr hcard

/-- `perfProfileCDF score a` is monotone nondecreasing in the threshold `τ`. -/
theorem perfProfileCDF_mono [Fintype S] (score : A → S → ℝ) (a : A) :
    Monotone (perfProfileCDF score a) := by
  classical
  intro τ₁ τ₂ hτ
  rw [perfProfileCDF_def, perfProfileCDF_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.trans hτ⟩)

end PerformanceProfiles

/-! ### Appendix EC.2: Data Generation Bounds and Covariance Positive Semidefiniteness -/

section ECDataGeneration

/-- Clipped effective delivery rate `d_{ij} = min {1, max {0, c_i * μ'_j}}` (Eq. (21)). -/
def clippedDeliveryRate (c μ : ℝ) : ℝ :=
  min 1 (max 0 (c * μ))

lemma clippedDeliveryRate_def (c μ : ℝ) :
    clippedDeliveryRate c μ = min 1 (max 0 (c * μ)) := by
  rw [clippedDeliveryRate]

/-- Clipped delivery rates always lie in `[0, 1]`. -/
theorem clippedDeliveryRate_mem_Icc (c μ : ℝ) :
    clippedDeliveryRate c μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Halting threshold bound: for every positive manufacturer count `n ≥ 1`, `⌊0.7 * n⌋ < n`,
so zeroing at most `⌊0.7 * n⌋` delivery rates leaves at least one positive-rate manufacturer
(`n - ⌊0.7 * n⌋ ≥ 1`), whereas halting only after strictly more than `⌊0.7 * n⌋` zeroings
(`⌊0.7 * n⌋ + 1`) requires `⌊0.7 * n⌋ + 1 < n` (`n ≥ 4`) to avoid reaching `n` (`main_R0.tex`,
lines 1676–1678). -/
theorem floor_seven_tenths_lt {n : ℕ} (hn : 0 < n) :
    Nat.floor ((7 / 10 : ℝ) * (n : ℝ)) < n := by
  rw [Nat.floor_lt (mul_nonneg (by norm_num) (Nat.cast_nonneg n))]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith

/-- Rank-one empirical demand covariance matrix `V = (1.25 / |J|) * (v * vᵀ)` from
Eq. (22). -/
noncomputable def ecCovMatrix {J : Type*} [Fintype J] (v : J → ℝ) : Matrix J J ℝ :=
  ((5 / 4 : ℝ) / (Fintype.card J : ℝ)) • Matrix.vecMulVec v v

lemma ecCovMatrix_def {J : Type*} [Fintype J] (v : J → ℝ) :
    ecCovMatrix v = ((5 / 4 : ℝ) / (Fintype.card J : ℝ)) • Matrix.vecMulVec v v := by
  rw [ecCovMatrix]

/-- The covariance matrix `ecCovMatrix v` from Eq. (22) is always positive semidefinite
(`Matrix.PosSemidef`). -/
theorem posSemidef_ecCovMatrix {J : Type*} [Fintype J] (v : J → ℝ) :
    (ecCovMatrix v).PosSemidef := by
  rw [ecCovMatrix_def]
  have hpsd : (Matrix.vecMulVec v (star v)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hstar : star v = v := rfl
  rw [hstar] at hpsd
  exact hpsd.smul (div_nonneg (by norm_num) (Nat.cast_nonneg _))

end ECDataGeneration

end Papers.arxiv_2609_33946

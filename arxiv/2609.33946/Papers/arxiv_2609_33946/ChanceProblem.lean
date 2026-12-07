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

public import PaperLib.Optimization.ChanceConstrained.Partition
public import PaperLib.Optimization.LatticeFree.IntersectionCut

import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Intersection Cut Preliminaries, Chance-Constrained Formulations, and Mixing Sets

Formalizes Sections 2, 3, and 4.1 of Soumya Ranjan Pathy and Hamed Rahimian, *An Intersection
Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`),
covering:

- **Section 2**: $S$-free closed convex sets,
  boundary exit distances (`stepLength`, `invStepLength`), Balas's intersection cut theorem
  (Theorem 2.1, Eq. (2)), and specialization to mixed-integer points
  $S = \mathbb{Z}^p \times \mathbb{R}^{n-p}$.
- **Section 3**: Finite-support chance-constrained program
  Eq. (3), mandatory enforcement when $p_\omega > \epsilon$, non-recourse polyhedra
  Eq. (4), two-stage recourse feasible sets Eq. (5), structural
  assumptions **A1** and **A2**, deterministic-matrix recession and dual-cone characterizations via
  Farkas duality, and deterministic logical MIP equivalence Eq. (6).
- **Section 4.1**: Non-recourse $w = Ax$ reformulation
  Eq. (7), row-wise decomposition $G = \bigcap_i \{(w,\beta) : (w_i,\beta) \in
  F_i\}$, convex-hull inclusion and valid-inequality transfer, and the generic mixing set with a
  knapsack constraint $F$ (Eq. (8)).

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `IsClosedConvexSFree`, `intersectionCut_valid_and_violated`,
  `intersectionCut_mixedInt_valid_and_violated`.
- `ccpFeasibleSet`, `IsCCPOptimal`, `mem_of_mem_ccpFeasibleSet_of_lt_prob`,
  `nonRecourseScenarioSet`, `isConvexPolyhedron_nonRecourseScenarioSet`, `recourseScenarioSet`,
  `convex_recourseScenarioSet`, `HasNonemptyScenarios`, `HasCommonRecessionCone`,
  `mem_recessionCone_recourseScenarioSet_iff`, `hasCommonRecessionCone_recourse_deterministic`,
  `mem_dualCone_recessionCone_recourseScenarioSet_iff`, `IsDetEquivFeasible`,
  `mem_ccpFeasibleSet_iff_exists_isDetEquivFeasible`, `isCCPOptimal_iff_exists_detEquivOptimal`.
- `IsNonRecourseMIPFeasible`,
  `exists_isDetEquivFeasible_nonRecourse_iff_exists_isNonRecourseMIPFeasible`,
  `chanceMultiRowSet`, `chanceRowSet`, `mem_chanceMultiRowSet_iff_forall_mem_chanceRowSet`,
  `convexHull_chanceMultiRowSet_subset_iInter`, `valid_chanceMultiRowSet_of_row`,
  `valid_convexHull_chanceMultiRowSet_of_row`, `mixingKnapsackSet`,
  `chanceRowSet_eq_mixingKnapsackSet`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2609_33946

/-! ### Section 2: Preliminaries on Intersection Cuts -/

section PrelimIC

variable {E : Type*} [TopologicalSpace E]

/-- Closed, convex $S$-free set: a closed convex subset `B` whose topological interior is disjoint
from `S`. -/
def IsClosedConvexSFree [AddCommMonoid E] [Module ℝ E] (S B : Set E) : Prop :=
  IsClosed B ∧ Convex ℝ B ∧ Optimization.LatticeFree.IsLatticeFreeOn S B

lemma isClosedConvexSFree_def [AddCommMonoid E] [Module ℝ E] (S B : Set E) :
    IsClosedConvexSFree S B =
      (IsClosed B ∧ Convex ℝ B ∧ Optimization.LatticeFree.IsLatticeFreeOn S B) := by
  rw [IsClosedConvexSFree]

@[simp, grind =]
lemma isClosedConvexSFree_iff [AddCommMonoid E] [Module ℝ E] {S B : Set E} :
    IsClosedConvexSFree S B ↔
      IsClosed B ∧ Convex ℝ B ∧ Optimization.LatticeFree.IsLatticeFreeOn S B := by
  rw [IsClosedConvexSFree]

end PrelimIC

section PrelimICThm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Balas's Intersection Cut Theorem**: for a closed convex $S$-free set `B` containing
`xbar ∈ interior B` and a simplicial tableau cone representation `x = xbar + ∑ j, φ j x • r j`
with `φ j x ≥ 0` on `P` and `φ j xbar = 0`, the intersection cut
`∑ j, invStepLength B xbar (r j) * φ j x ≥ 1` is valid for `P ∩ S` and strictly violated by
`xbar`. -/
theorem intersectionCut_valid_and_violated {P S B : Set E} (hB : IsClosedConvexSFree S B)
    {xbar : E} (hxbar : xbar ∈ interior B) {J : Type*} [Fintype J] {r : J → E}
    {φ : J → E → ℝ} (hnn : ∀ x ∈ P, ∀ j, 0 ≤ φ j x)
    (hrep : ∀ x ∈ P, x = xbar + ∑ j, φ j x • r j) (hxbar0 : ∀ j, φ j xbar = 0) :
    (∀ x ∈ P ∩ S, 1 ≤ ∑ j, Optimization.LatticeFree.invStepLength B xbar (r j) * φ j x) ∧
      ∑ j, Optimization.LatticeFree.invStepLength B xbar (r j) * φ j xbar < 1 :=
  Optimization.LatticeFree.intersectionCut_valid_and_violated_of_tableau
    hB.1 hB.2.1 hB.2.2 hxbar hnn hrep hxbar0

/-- Mixed-integer specialization of `intersectionCut_valid_and_violated` to
`mixedIntPoints {i : Fin n | i.val < p}` ($\mathbb{Z}^p \times \mathbb{R}^{n-p}$). -/
theorem intersectionCut_mixedInt_valid_and_violated {n p : ℕ} {P B : Set (Fin n → ℝ)}
    (hB : IsClosedConvexSFree (mixedIntPoints {i : Fin n | i.val < p}) B)
    {xbar : Fin n → ℝ} (hxbar : xbar ∈ interior B) {J : Type*} [Fintype J]
    {r : J → Fin n → ℝ} {φ : J → (Fin n → ℝ) → ℝ} (hnn : ∀ x ∈ P, ∀ j, 0 ≤ φ j x)
    (hrep : ∀ x ∈ P, x = xbar + ∑ j, φ j x • r j) (hxbar0 : ∀ j, φ j xbar = 0) :
    (∀ x ∈ P ∩ mixedIntPoints {i : Fin n | i.val < p},
        1 ≤ ∑ j, Optimization.LatticeFree.invStepLength B xbar (r j) * φ j x) ∧
      ∑ j, Optimization.LatticeFree.invStepLength B xbar (r j) * φ j xbar < 1 :=
  intersectionCut_valid_and_violated hB hxbar hnn hrep hxbar0

end PrelimICThm

/-! ### Section 3: Finite-Support Chance-Constrained Programs -/

section ProblemFormulation

variable {n Ω : Type*} [Fintype Ω]

/-- Feasible set `{x ∈ X | ∑_{ω : x ∈ P ω} p ω ≥ 1 - ε}` of the finite-support chance-constrained
program. -/
def ccpFeasibleSet (X : Set (n → ℝ)) (P : Ω → Set (n → ℝ)) (p : Ω → ℝ) (ε : ℝ) :
    Set (n → ℝ) :=
  {x | ChanceConstrained.IsWeightedJCCFeasible X P p ε x}

lemma ccpFeasibleSet_def (X : Set (n → ℝ)) (P : Ω → Set (n → ℝ)) (p : Ω → ℝ) (ε : ℝ) :
    ccpFeasibleSet X P p ε = {x | ChanceConstrained.IsWeightedJCCFeasible X P p ε x} := by
  rw [ccpFeasibleSet]

@[simp, grind =]
lemma mem_ccpFeasibleSet_iff {X : Set (n → ℝ)} {P : Ω → Set (n → ℝ)} {p : Ω → ℝ} {ε : ℝ}
    {x : n → ℝ} :
    x ∈ ccpFeasibleSet X P p ε ↔ ChanceConstrained.IsWeightedJCCFeasible X P p ε x := by
  rw [ccpFeasibleSet_def]; rfl

/-- Optimality predicate minimizing `c ⬝ᵥ x` over `ccpFeasibleSet X P p ε`. -/
def IsCCPOptimal [Fintype n] (c : n → ℝ) (X : Set (n → ℝ)) (P : Ω → Set (n → ℝ)) (p : Ω → ℝ)
    (ε : ℝ) (x : n → ℝ) : Prop :=
  x ∈ ccpFeasibleSet X P p ε ∧ ∀ x' ∈ ccpFeasibleSet X P p ε, c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isCCPOptimal_def [Fintype n] (c : n → ℝ) (X : Set (n → ℝ)) (P : Ω → Set (n → ℝ))
    (p : Ω → ℝ) (ε : ℝ) (x : n → ℝ) :
    IsCCPOptimal c X P p ε x =
      (x ∈ ccpFeasibleSet X P p ε ∧ ∀ x' ∈ ccpFeasibleSet X P p ε, c ⬝ᵥ x ≤ c ⬝ᵥ x') := by
  rw [IsCCPOptimal]

@[simp, grind =]
lemma isCCPOptimal_iff [Fintype n] {c : n → ℝ} {X : Set (n → ℝ)} {P : Ω → Set (n → ℝ)}
    {p : Ω → ℝ} {ε : ℝ} {x : n → ℝ} :
    IsCCPOptimal c X P p ε x ↔
      x ∈ ccpFeasibleSet X P p ε ∧ ∀ x' ∈ ccpFeasibleSet X P p ε, c ⬝ᵥ x ≤ c ⬝ᵥ x' := by
  rw [IsCCPOptimal]

/-- Whenever `p ≥ 0`, `∑ ω, p ω = 1`, and a scenario `ω` has weight `ε < p ω`, any feasible point
`x ∈ ccpFeasibleSet X P p ε` must satisfy `x ∈ P ω`. -/
theorem mem_of_mem_ccpFeasibleSet_of_lt_prob {X : Set (n → ℝ)} {P : Ω → Set (n → ℝ)}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) {ε : ℝ} {ω : Ω}
    (hgt : ε < p ω) {x : n → ℝ} (hx : x ∈ ccpFeasibleSet X P p ε) :
    x ∈ P ω := by
  by_contra hxnot
  have hle := ((ChanceConstrained.isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le hsum).mp
    hx).2
  have hmem : ω ∈ ChanceConstrained.infeasibleScenarios P x :=
    ChanceConstrained.mem_infeasibleScenarios_iff.mpr hxnot
  have hsingle : p ω ≤ ∑ ω' ∈ ChanceConstrained.infeasibleScenarios P x, p ω' :=
    Finset.single_le_sum (fun ω' _ ↦ hp ω') hmem
  linarith

end ProblemFormulation

section ScenarioSetsAndAssumptions

variable {m n d Ω : Type*}

/-- Non-recourse scenario polyhedron `{x | b ≤ A *ᵥ x}`. -/
def nonRecourseScenarioSet [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | b ≤ A *ᵥ x}

lemma nonRecourseScenarioSet_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    nonRecourseScenarioSet A b = {x | b ≤ A *ᵥ x} := by
  rw [nonRecourseScenarioSet]

@[simp, grind =]
lemma mem_nonRecourseScenarioSet_iff [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ nonRecourseScenarioSet A b ↔ ∀ i, b i ≤ (A *ᵥ x) i := by
  rw [nonRecourseScenarioSet_def]; rfl

/-- Every finite non-recourse scenario set `nonRecourseScenarioSet A b` is a convex polyhedron. -/
theorem isConvexPolyhedron_nonRecourseScenarioSet [Finite m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) :
    TauCeti.IsConvexPolyhedron (nonRecourseScenarioSet A b) := by
  have heq : nonRecourseScenarioSet A b =
      Optimization.LatticeFree.halfspaceInter (fun i j ↦ -A i j) (fun i ↦ -b i) := by
    ext x
    simp only [mem_nonRecourseScenarioSet_iff, Optimization.LatticeFree.mem_halfspaceInter_iff,
      Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
  rw [heq]
  exact Optimization.LatticeFree.isConvexPolyhedron_halfspaceInter _ _

/-- Two-stage recourse scenario feasible set `{x | ∃ y ≥ 0, rhs ≤ T *ᵥ x + W *ᵥ y}`. -/
def recourseScenarioSet [Fintype n] [Fintype d] (T : Matrix m n ℝ) (W : Matrix m d ℝ)
    (rhs : m → ℝ) : Set (n → ℝ) :=
  {x | ∃ y : d → ℝ, 0 ≤ y ∧ rhs ≤ T *ᵥ x + W *ᵥ y}

lemma recourseScenarioSet_def [Fintype n] [Fintype d] (T : Matrix m n ℝ) (W : Matrix m d ℝ)
    (rhs : m → ℝ) :
    recourseScenarioSet T W rhs = {x | ∃ y : d → ℝ, 0 ≤ y ∧ rhs ≤ T *ᵥ x + W *ᵥ y} := by
  rw [recourseScenarioSet]

@[simp, grind =]
lemma mem_recourseScenarioSet_iff [Fintype n] [Fintype d] {T : Matrix m n ℝ} {W : Matrix m d ℝ}
    {rhs : m → ℝ} {x : n → ℝ} :
    x ∈ recourseScenarioSet T W rhs ↔ ∃ y : d → ℝ, 0 ≤ y ∧ rhs ≤ T *ᵥ x + W *ᵥ y := by
  rw [recourseScenarioSet_def]; rfl

/-- Every two-stage recourse scenario set `recourseScenarioSet T W rhs` is convex. -/
theorem convex_recourseScenarioSet [Fintype n] [Fintype d] (T : Matrix m n ℝ) (W : Matrix m d ℝ)
    (rhs : m → ℝ) :
    Convex ℝ (recourseScenarioSet T W rhs) := by
  rw [convex_iff_add_mem]
  rintro x₁ ⟨y₁, hy₁, h₁⟩ x₂ ⟨y₂, hy₂, h₂⟩ a b ha hb hab
  refine ⟨a • y₁ + b • y₂, fun j ↦ add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j)),
    fun i ↦ ?_⟩
  have h1i : rhs i ≤ (T *ᵥ x₁) i + (W *ᵥ y₁) i := h₁ i
  have h2i : rhs i ≤ (T *ᵥ x₂) i + (W *ᵥ y₂) i := h₂ i
  have hlin : (T *ᵥ (a • x₁ + b • x₂) + W *ᵥ (a • y₁ + b • y₂)) i =
      a * ((T *ᵥ x₁) i + (W *ᵥ y₁) i) + b * ((T *ᵥ x₂) i + (W *ᵥ y₂) i) := by
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  calc
    rhs i = a * rhs i + b * rhs i := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ((T *ᵥ x₁) i + (W *ᵥ y₁) i) + b * ((T *ᵥ x₂) i + (W *ᵥ y₂) i) :=
      add_le_add (mul_le_mul_of_nonneg_left h1i ha) (mul_le_mul_of_nonneg_left h2i hb)

/-- Scenario-nonemptiness assumption (**A1**): every scenario set `P ω` is nonempty. -/
def HasNonemptyScenarios (P : Ω → Set (n → ℝ)) : Prop :=
  ∀ ω, (P ω).Nonempty

lemma hasNonemptyScenarios_def (P : Ω → Set (n → ℝ)) :
    HasNonemptyScenarios P = ∀ ω, (P ω).Nonempty := by
  rw [HasNonemptyScenarios]

@[simp, grind =]
lemma hasNonemptyScenarios_iff {P : Ω → Set (n → ℝ)} :
    HasNonemptyScenarios P ↔ ∀ ω, (P ω).Nonempty := by
  rw [HasNonemptyScenarios]

/-- Common-recession-cone assumption (**A2**): every scenario set `P ω` has recession cone
`C`. -/
def HasCommonRecessionCone (P : Ω → Set (n → ℝ)) (C : PointedCone ℝ (n → ℝ)) : Prop :=
  ∀ ω, Set.recessionCone ℝ (P ω) = C

lemma hasCommonRecessionCone_def (P : Ω → Set (n → ℝ)) (C : PointedCone ℝ (n → ℝ)) :
    HasCommonRecessionCone P C = ∀ ω, Set.recessionCone ℝ (P ω) = C := by
  rw [HasCommonRecessionCone]

@[simp, grind =]
lemma hasCommonRecessionCone_iff {P : Ω → Set (n → ℝ)} {C : PointedCone ℝ (n → ℝ)} :
    HasCommonRecessionCone P C ↔ ∀ ω, Set.recessionCone ℝ (P ω) = C := by
  rw [HasCommonRecessionCone]

/-- Exact Farkas characterization of the recession cone of a nonempty recourse scenario set with
deterministic `(T, W)`: `r ∈ rec(P_ω)` iff `0 ≤ (σ ᵥ* T) ⬝ᵥ r` for all `σ ≥ 0` with
`σ ᵥ* W ≤ 0`. -/
theorem mem_recessionCone_recourseScenarioSet_iff [Fintype m] [Fintype n] [Fintype d]
    {T : Matrix m n ℝ} {W : Matrix m d ℝ} {rhs : m → ℝ}
    (hne : (recourseScenarioSet T W rhs).Nonempty) (r : n → ℝ) :
    r ∈ Set.recessionCone ℝ (recourseScenarioSet T W rhs) ↔
      ∀ σ : m → ℝ, 0 ≤ σ → σ ᵥ* W ≤ 0 → 0 ≤ (σ ᵥ* T) ⬝ᵥ r := by
  have hcone_iff :
      r ∈ Set.recessionCone ℝ (recourseScenarioSet T W rhs) ↔
        ∃ ytilde : d → ℝ, 0 ≤ ytilde ∧ (-W) *ᵥ ytilde ≤ T *ᵥ r := by
    constructor
    · intro hr
      obtain ⟨x₀, hx₀⟩ := hne
      by_contra hno
      rw [Matrix.exists_nonneg_mulVec_le_iff_vecMul] at hno
      push Not at hno
      obtain ⟨σ, hσ0, hσWneg, hσTr⟩ := hno
      have hσW : σ ᵥ* W ≤ 0 := fun j ↦ by
        have hj := hσWneg j
        rw [Matrix.vecMul_neg, Pi.neg_apply] at hj
        exact neg_nonneg.mp hj
      let a : ℝ := σ ⬝ᵥ (rhs - T *ᵥ x₀)
      let den : ℝ := -(σ ⬝ᵥ (T *ᵥ r))
      let t : ℝ := max 1 ((1 - a) / den)
      have hpos_den : 0 < den := neg_pos.mpr hσTr
      have ht_nn : 0 ≤ t := zero_le_one.trans (le_max_left _ _)
      have ht_ge : (1 - a) / den ≤ t := le_max_right _ _
      obtain ⟨yt, hyt0, hyt_ineq⟩ := Set.mem_recessionCone.mp hr x₀ hx₀ t ht_nn
      have hWyt : σ ⬝ᵥ (W *ᵥ yt) ≤ 0 := by
        rw [Matrix.dotProduct_mulVec]
        exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hσW j) (hyt0 j)
      have hge : a + t * den ≤ σ ⬝ᵥ (W *ᵥ yt) := by
        have hstep : ∀ i, rhs i - (T *ᵥ x₀) i - t * (T *ᵥ r) i ≤ (W *ᵥ yt) i := fun i ↦ by
          have hi := hyt_ineq i
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul] at hi
          linarith
        have hsum : σ ⬝ᵥ (rhs - T *ᵥ x₀ - t • (T *ᵥ r)) ≤ σ ⬝ᵥ (W *ᵥ yt) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hstep i) (hσ0 i)
        rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsum
        have hneg : -(t * (σ ⬝ᵥ (T *ᵥ r))) = t * den := by simp [den]
        have ha_sub : a = σ ⬝ᵥ rhs - σ ⬝ᵥ (T *ᵥ x₀) := dotProduct_sub σ rhs (T *ᵥ x₀)
        linarith [hsum, hneg, ha_sub]
      have hgt1 : 1 ≤ a + t * den := by
        have hmul := (div_le_iff₀ hpos_den).mp ht_ge
        linarith
      linarith
    · rw [Set.mem_recessionCone]
      rintro ⟨ytilde, hyt0, hWyt⟩ x ⟨y, hy0, hxy⟩ t ht
      refine ⟨y + t • ytilde, fun j ↦ add_nonneg (hy0 j) (mul_nonneg ht (hyt0 j)), fun i ↦ ?_⟩
      have hi : rhs i ≤ (T *ᵥ x) i + (W *ᵥ y) i := hxy i
      have hWi := hWyt i
      rw [Matrix.neg_mulVec, Pi.neg_apply] at hWi
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  rw [hcone_iff, Matrix.exists_nonneg_mulVec_le_iff_vecMul]
  refine forall_congr' fun σ ↦ forall_congr' fun _ ↦ ?_
  have hW : 0 ≤ σ ᵥ* (-W) ↔ σ ᵥ* W ≤ 0 := by
    simp only [Matrix.vecMul_neg, Pi.le_def, Pi.zero_apply, Left.nonneg_neg_iff]
  have hT : σ ⬝ᵥ (T *ᵥ r) = (σ ᵥ* T) ⬝ᵥ r := Matrix.dotProduct_mulVec σ T r
  rw [hW, hT]

/-- For deterministic `(T, W)` with nonempty scenarios, the scenarios share the common recession
cone `{r | ∀ σ ≥ 0, σ ᵥ* W ≤ 0 → 0 ≤ (σ ᵥ* T) ⬝ᵥ r}`. -/
theorem hasCommonRecessionCone_recourse_deterministic {Ω : Type*} [Fintype m] [Fintype n]
    [Fintype d] (T : Matrix m n ℝ) (W : Matrix m d ℝ) (rhs : Ω → m → ℝ)
    (hA1 : HasNonemptyScenarios fun ω ↦ recourseScenarioSet T W (rhs ω)) :
    HasCommonRecessionCone (fun ω ↦ recourseScenarioSet T W (rhs ω))
      { carrier := {r | ∀ σ : m → ℝ, 0 ≤ σ → σ ᵥ* W ≤ 0 → 0 ≤ (σ ᵥ* T) ⬝ᵥ r}
        zero_mem' := fun σ _ _ ↦ by simp
        add_mem' := fun {u v} hu hv σ hσ0 hσW ↦ by
          rw [dotProduct_add]
          exact add_nonneg (hu σ hσ0 hσW) (hv σ hσ0 hσW)
        smul_mem' := fun c u hu σ hσ0 hσW ↦ by
          change 0 ≤ (σ ᵥ* T) ⬝ᵥ ((c : ℝ) • u)
          rw [dotProduct_smul, smul_eq_mul]
          exact mul_nonneg c.2 (hu σ hσ0 hσW) } := fun ω ↦ by
  refine SetLike.ext fun r ↦ ?_
  exact mem_recessionCone_recourseScenarioSet_iff (hA1 ω) r

/-- Exact dual cone characterization for a nonempty deterministic-matrix recourse scenario set: `α`
lies in the dual cone `C^*` of `C = rec(recourseScenarioSet T W rhs)` if and only if
`Tᵀ *ᵥ σ = α` for some `σ ≥ 0` satisfying `σ ᵥ* W ≤ 0`. -/
theorem mem_dualCone_recessionCone_recourseScenarioSet_iff [Fintype m] [Fintype n] [Fintype d]
    {T : Matrix m n ℝ} {W : Matrix m d ℝ} {rhs : m → ℝ}
    (hne : (recourseScenarioSet T W rhs).Nonempty) (α : n → ℝ) :
    (∀ r ∈ Set.recessionCone ℝ (recourseScenarioSet T W rhs), 0 ≤ α ⬝ᵥ r) ↔
      ∃ σ : m → ℝ, 0 ≤ σ ∧ σ ᵥ* W ≤ 0 ∧ Tᵀ *ᵥ σ = α := by
  classical
  let M : Matrix (m ⊕ d) (n ⊕ d) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | .inl i, .inl j => -T i j
      | .inl i, .inr k => -W i k
      | .inr l, .inl _ => 0
      | .inr l, .inr k => if l = k then -1 else 0
  let cvec : n ⊕ d → ℝ := Sum.elim (-α) 0
  have hM_inl (z : n ⊕ d → ℝ) (i : m) :
      (M *ᵥ z) (.inl i) = -(T *ᵥ (z ∘ Sum.inl)) i - (W *ᵥ (z ∘ Sum.inr)) i := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  have hM_inr (z : n ⊕ d → ℝ) (l : d) : (M *ᵥ z) (.inr l) = -z (.inr l) := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hMt_inl (u : m ⊕ d → ℝ) (j : n) :
      (Mᵀ *ᵥ u) (.inl j) = -(Tᵀ *ᵥ (u ∘ Sum.inl)) j := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hMt_inr (u : m ⊕ d → ℝ) (k : d) :
      (Mᵀ *ᵥ u) (.inr k) = -((u ∘ Sum.inl) ᵥ* W) k - u (.inr k) := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMul, mul_comm,
      sub_eq_add_neg]
  have hMmul (z : n ⊕ d → ℝ) :
      M *ᵥ z ≤ 0 ↔
        (0 ≤ z ∘ Sum.inr ∧ 0 ≤ T *ᵥ (z ∘ Sum.inl) + W *ᵥ (z ∘ Sum.inr)) := by
    rw [Pi.le_def, Sum.forall]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun l ↦ ?_, fun i ↦ ?_⟩
      · have hl : (M *ᵥ z) (.inr l) ≤ 0 := h2 l
        rw [hM_inr] at hl
        exact neg_nonpos.mp hl
      · have hi : (M *ᵥ z) (.inl i) ≤ 0 := h1 i
        rw [hM_inl] at hi
        change 0 ≤ (T *ᵥ _) i + (W *ᵥ _) i
        linarith
    · rintro ⟨hy0, hTW⟩
      refine ⟨fun i ↦ ?_, fun l ↦ ?_⟩
      · have hi : 0 ≤ (T *ᵥ (z ∘ Sum.inl)) i + (W *ᵥ (z ∘ Sum.inr)) i := hTW i
        change (M *ᵥ z) (.inl i) ≤ 0
        rw [hM_inl]
        linarith
      · change (M *ᵥ z) (.inr l) ≤ 0
        rw [hM_inr]
        exact neg_nonpos.mpr (hy0 l)
  have hc_dot (z : n ⊕ d → ℝ) : cvec ⬝ᵥ z ≤ 0 ↔ 0 ≤ α ⬝ᵥ (z ∘ Sum.inl) := by
    simp [cvec, dotProduct, Fintype.sum_sum_type]
  have hlhs :
      (∀ r ∈ Set.recessionCone ℝ (recourseScenarioSet T W rhs), 0 ≤ α ⬝ᵥ r) ↔
        ∀ z : n ⊕ d → ℝ, M *ᵥ z ≤ 0 → cvec ⬝ᵥ z ≤ 0 := by
    constructor
    · intro h z hMz
      obtain ⟨hy0, hTW⟩ := (hMmul z).mp hMz
      rw [hc_dot]
      refine h (z ∘ Sum.inl) ?_
      rw [mem_recessionCone_recourseScenarioSet_iff hne]
      intro σ hσ0 hσW
      rw [← Matrix.dotProduct_mulVec]
      have h1 : 0 ≤ σ ⬝ᵥ (T *ᵥ (z ∘ Sum.inl) + W *ᵥ (z ∘ Sum.inr)) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ0 i) (hTW i)
      have h2 : σ ⬝ᵥ (W *ᵥ (z ∘ Sum.inr)) ≤ 0 := by
        rw [Matrix.dotProduct_mulVec]
        exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hσW j) (hy0 j)
      rw [dotProduct_add] at h1
      linarith
    · intro h r hr
      rw [mem_recessionCone_recourseScenarioSet_iff hne] at hr
      have hex : ∃ ytilde : d → ℝ, 0 ≤ ytilde ∧ (-W) *ᵥ ytilde ≤ T *ᵥ r := by
        rw [Matrix.exists_nonneg_mulVec_le_iff_vecMul]
        intro σ hσ0 hσWneg
        have hσW : σ ᵥ* W ≤ 0 := fun j ↦ by
          have hj := hσWneg j
          rw [Matrix.vecMul_neg, Pi.neg_apply] at hj
          exact neg_nonneg.mp hj
        simpa [Matrix.dotProduct_mulVec] using hr σ hσ0 hσW
      obtain ⟨ytilde, hy0, hWyt⟩ := hex
      have hMz : M *ᵥ Sum.elim r ytilde ≤ 0 := (hMmul _).mpr ⟨hy0, fun i ↦ by
        have hWi := hWyt i
        rw [Matrix.neg_mulVec, Pi.neg_apply] at hWi
        change 0 ≤ (T *ᵥ r) i + (W *ᵥ ytilde) i
        linarith⟩
      simpa [hc_dot] using h (Sum.elim r ytilde) hMz
  rw [hlhs, ← Matrix.farkas_homogeneous M cvec]
  constructor
  · rintro ⟨u, hu0, hMu⟩
    let σ : m → ℝ := u ∘ Sum.inl
    refine ⟨σ, fun i ↦ hu0 (.inl i), fun k ↦ ?_, funext fun j ↦ ?_⟩
    · have hk := congrFun hMu (.inr k)
      rw [hMt_inr] at hk
      change -((σ ᵥ* W) k) - u (.inr k) = cvec (.inr k) at hk
      have hc0 : cvec (.inr k) = 0 := rfl
      have hτ : 0 ≤ u (.inr k) := hu0 (.inr k)
      change (σ ᵥ* W) k ≤ 0
      linarith
    · have hj := congrFun hMu (.inl j)
      rw [hMt_inl] at hj
      change -(Tᵀ *ᵥ σ) j = cvec (.inl j) at hj
      have hcα : cvec (.inl j) = -α j := rfl
      linarith
  · rintro ⟨σ, hσ0, hσW, hTσ⟩
    refine ⟨Sum.elim σ (-(Wᵀ *ᵥ σ)), fun r ↦ ?_, funext fun c ↦ ?_⟩
    · cases r with
      | inl i => exact hσ0 i
      | inr l =>
        simp only [Sum.elim_inr, Pi.neg_apply]
        exact neg_nonneg.mpr (by simpa [Matrix.mulVec_transpose] using hσW l)
    · cases c with
      | inl j =>
        rw [hMt_inl]
        change -(Tᵀ *ᵥ σ) j = -α j
        rw [congrFun hTσ j]
      | inr k =>
        rw [hMt_inr]
        change -(σ ᵥ* W) k - (-(Wᵀ *ᵥ σ) k) = 0
        rw [Matrix.mulVec_transpose]
        ring

end ScenarioSetsAndAssumptions

section DetEquiv

variable {n Ω : Type*} [Fintype Ω]

/-- Feasibility predicate for the logical MIP reformulation of a chance-constrained program. -/
def IsDetEquivFeasible (X : Set (n → ℝ)) (P : Ω → Set (n → ℝ)) (p : Ω → ℝ) (ε : ℝ)
    (x : n → ℝ) (β : Ω → ℝ) : Prop :=
  x ∈ X ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧ (∀ ω, β ω = 0 → x ∈ P ω) ∧
    ∑ ω, p ω * β ω ≤ ε

lemma isDetEquivFeasible_def (X : Set (n → ℝ)) (P : Ω → Set (n → ℝ)) (p : Ω → ℝ) (ε : ℝ)
    (x : n → ℝ) (β : Ω → ℝ) :
    IsDetEquivFeasible X P p ε x β =
      (x ∈ X ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧ (∀ ω, β ω = 0 → x ∈ P ω) ∧
        ∑ ω, p ω * β ω ≤ ε) := by
  rw [IsDetEquivFeasible]

@[simp, grind =]
lemma isDetEquivFeasible_iff {X : Set (n → ℝ)} {P : Ω → Set (n → ℝ)} {p : Ω → ℝ} {ε : ℝ}
    {x : n → ℝ} {β : Ω → ℝ} :
    IsDetEquivFeasible X P p ε x β ↔
      x ∈ X ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧ (∀ ω, β ω = 0 → x ∈ P ω) ∧
        ∑ ω, p ω * β ω ≤ ε := by
  rw [IsDetEquivFeasible]

/-- Equivalence between `ccpFeasibleSet` and the projection of `IsDetEquivFeasible` when
`p ≥ 0` and `∑ ω, p ω = 1`. -/
theorem mem_ccpFeasibleSet_iff_exists_isDetEquivFeasible {X : Set (n → ℝ)} {P : Ω → Set (n → ℝ)}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) {ε : ℝ} {x : n → ℝ} :
    x ∈ ccpFeasibleSet X P p ε ↔ ∃ β : Ω → ℝ, IsDetEquivFeasible X P p ε x β := by
  classical
  rw [mem_ccpFeasibleSet_iff,
    ChanceConstrained.isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le hsum]
  constructor
  · rintro ⟨hxX, hinf⟩
    let β : Ω → ℝ := fun ω ↦ if x ∈ P ω then 0 else 1
    refine ⟨β, hxX, fun ω ↦ ?_, fun ω h0 ↦ ?_, ?_⟩
    · dsimp only [β]; split_ifs <;> simp
    · by_contra hxnot
      simp [β, hxnot] at h0
    · have hsum_eq : ∑ ω, p ω * β ω =
          ∑ ω ∈ ChanceConstrained.infeasibleScenarios P x, p ω := by
        have hfilt : ChanceConstrained.infeasibleScenarios P x =
            Finset.univ.filter (fun ω ↦ x ∉ P ω) := by
          ext ω; simp
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hxω : x ∈ P ω
        · simp [β, hxω]
        · simp [β, hxω]
      rwa [hsum_eq]
  · rintro ⟨β, hxX, hbin, himp, hbudget⟩
    refine ⟨hxX, le_trans ?_ hbudget⟩
    have hfilt : ChanceConstrained.infeasibleScenarios P x =
        Finset.univ.filter (fun ω ↦ x ∉ P ω) := by
      ext ω; simp
    have hβ1 : ∀ ω ∈ ChanceConstrained.infeasibleScenarios P x, β ω = 1 := fun ω hω ↦
      (hbin ω).eq_one_of_ne_zero fun h0 ↦
        (ChanceConstrained.mem_infeasibleScenarios_iff.mp hω) (himp ω h0)
    calc
      ∑ ω ∈ ChanceConstrained.infeasibleScenarios P x, p ω =
          ∑ ω ∈ ChanceConstrained.infeasibleScenarios P x, p ω * β ω :=
        Finset.sum_congr rfl fun ω hω ↦ by rw [hβ1 ω hω, mul_one]
      _ ≤ ∑ ω, p ω * β ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ ↦
          mul_nonneg (hp ω) (hbin ω).nonneg

/-- Objective-and-feasibility equivalence between the chance-constrained program (Eq. (3))
and its deterministic logical MIP reformulation (Eq. (6)) when `0 ≤ p` and
`∑ ω, p ω = 1`. -/
theorem isCCPOptimal_iff_exists_detEquivOptimal [Fintype n] {c : n → ℝ} {X : Set (n → ℝ)}
    {P : Ω → Set (n → ℝ)} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) {ε : ℝ}
    {x : n → ℝ} :
    IsCCPOptimal c X P p ε x ↔
      ∃ β : Ω → ℝ, IsDetEquivFeasible X P p ε x β ∧
        ∀ x' β', IsDetEquivFeasible X P p ε x' β' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := by
  rw [isCCPOptimal_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    obtain ⟨β, hfeas⟩ := (mem_ccpFeasibleSet_iff_exists_isDetEquivFeasible hp hsum).mp hx
    refine ⟨β, hfeas, fun x' β' hfeas' ↦ hmin x' ?_⟩
    exact (mem_ccpFeasibleSet_iff_exists_isDetEquivFeasible hp hsum).mpr ⟨β', hfeas'⟩
  · rintro ⟨β, hfeas, hmin⟩
    refine ⟨(mem_ccpFeasibleSet_iff_exists_isDetEquivFeasible hp hsum).mpr ⟨β, hfeas⟩,
      fun x' hx' ↦ ?_⟩
    obtain ⟨β', hfeas'⟩ := (mem_ccpFeasibleSet_iff_exists_isDetEquivFeasible hp hsum).mp hx'
    exact hmin x' β' hfeas'

end DetEquiv

/-! ### Section 4.1: Non-Recourse MIP Reformulation and Row-Wise Decomposition -/

section NonRecourseMIP

variable {m n Ω : Type*} [Fintype Ω]

/-- Feasibility predicate for the auxiliary-variable non-recourse MIP reformulation with
`w = A *ᵥ x ≥ 0`. -/
def IsNonRecourseMIPFeasible [Fintype n] (X : Set (n → ℝ)) (A : Matrix m n ℝ)
    (b : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) (x : n → ℝ) (w : m → ℝ) (β : Ω → ℝ) : Prop :=
  x ∈ X ∧ w = A *ᵥ x ∧ (∀ i, 0 ≤ w i) ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧
    (∀ ω, β ω = 0 → b ω ≤ w) ∧ ∑ ω, p ω * β ω ≤ ε

lemma isNonRecourseMIPFeasible_def [Fintype n] (X : Set (n → ℝ)) (A : Matrix m n ℝ)
    (b : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) (x : n → ℝ) (w : m → ℝ) (β : Ω → ℝ) :
    IsNonRecourseMIPFeasible X A b p ε x w β =
      (x ∈ X ∧ w = A *ᵥ x ∧ (∀ i, 0 ≤ w i) ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧
        (∀ ω, β ω = 0 → b ω ≤ w) ∧ ∑ ω, p ω * β ω ≤ ε) := by
  rw [IsNonRecourseMIPFeasible]

@[simp, grind =]
lemma isNonRecourseMIPFeasible_iff [Fintype n] {X : Set (n → ℝ)} {A : Matrix m n ℝ}
    {b : Ω → m → ℝ} {p : Ω → ℝ} {ε : ℝ} {x : n → ℝ} {w : m → ℝ} {β : Ω → ℝ} :
    IsNonRecourseMIPFeasible X A b p ε x w β ↔
      x ∈ X ∧ w = A *ᵥ x ∧ (∀ i, 0 ≤ w i) ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧
        (∀ ω, β ω = 0 → b ω ≤ w) ∧ ∑ ω, p ω * β ω ≤ ε := by
  rw [IsNonRecourseMIPFeasible]

/-- Exact equivalence between `IsDetEquivFeasible` on non-recourse scenario sets and
`IsNonRecourseMIPFeasible` when `0 ≤ b ω i`, `∑ ω, p ω = 1`, and `ε < 1`. -/
theorem exists_isDetEquivFeasible_nonRecourse_iff_exists_isNonRecourseMIPFeasible [Fintype n]
    {X : Set (n → ℝ)} {A : Matrix m n ℝ} {b : Ω → m → ℝ} (hb : ∀ ω i, 0 ≤ b ω i)
    {p : Ω → ℝ} (hsum : ∑ ω, p ω = 1) {ε : ℝ} (hε : ε < 1) {x : n → ℝ} :
    (∃ β, IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p ε x β) ↔
      ∃ w β, IsNonRecourseMIPFeasible X A b p ε x w β := by
  constructor
  · rintro ⟨β, hxX, hbin, himp, hbudget⟩
    have hex_zero : ∃ ω₀, β ω₀ = 0 := by
      by_contra hnone
      push Not at hnone
      have hall1 : ∀ ω, β ω = 1 := fun ω ↦ (hbin ω).eq_one_of_ne_zero (hnone ω)
      have h1 : ∑ ω, p ω * β ω = 1 := by simp [hall1, hsum]
      linarith
    obtain ⟨ω₀, hω₀⟩ := hex_zero
    have hAx_nn : ∀ i, 0 ≤ (A *ᵥ x) i := fun i ↦
      (hb ω₀ i).trans ((himp ω₀ hω₀) i)
    exact ⟨A *ᵥ x, β, hxX, rfl, hAx_nn, hbin, himp, hbudget⟩
  · rintro ⟨w, β, hxX, rfl, -, hbin, himp, hbudget⟩
    exact ⟨β, hxX, hbin, himp, hbudget⟩

/-- Multi-row `(w, β)` mixing set `G` with knapsack budget `∑ ω, p ω * β ω ≤ ε`. -/
def chanceMultiRowSet (b : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) : Set ((m → ℝ) × (Ω → ℝ)) :=
  {q | (∀ i, 0 ≤ q.1 i) ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
    (∀ ω, q.2 ω = 0 → b ω ≤ q.1) ∧ ∑ ω, p ω * q.2 ω ≤ ε}

lemma chanceMultiRowSet_def (b : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) :
    chanceMultiRowSet b p ε =
      {q | (∀ i, 0 ≤ q.1 i) ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
        (∀ ω, q.2 ω = 0 → b ω ≤ q.1) ∧ ∑ ω, p ω * q.2 ω ≤ ε} := by
  rw [chanceMultiRowSet]

@[simp, grind =]
lemma mem_chanceMultiRowSet_iff {b : Ω → m → ℝ} {p : Ω → ℝ} {ε : ℝ}
    {w : m → ℝ} {β : Ω → ℝ} :
    (w, β) ∈ chanceMultiRowSet b p ε ↔
      (∀ i, 0 ≤ w i) ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧
        (∀ ω, β ω = 0 → b ω ≤ w) ∧ ∑ ω, p ω * β ω ≤ ε := by
  rw [chanceMultiRowSet_def]; rfl

/-- Single-row `(w i, β)` mixing set `F_i` for row `i : m`. -/
def chanceRowSet (b : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) (i : m) : Set (ℝ × (Ω → ℝ)) :=
  {q | 0 ≤ q.1 ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
    (∀ ω, q.2 ω = 0 → b ω i ≤ q.1) ∧ ∑ ω, p ω * q.2 ω ≤ ε}

lemma chanceRowSet_def (b : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) (i : m) :
    chanceRowSet b p ε i =
      {q | 0 ≤ q.1 ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
        (∀ ω, q.2 ω = 0 → b ω i ≤ q.1) ∧ ∑ ω, p ω * q.2 ω ≤ ε} := by
  rw [chanceRowSet]

@[simp, grind =]
lemma mem_chanceRowSet_iff {b : Ω → m → ℝ} {p : Ω → ℝ} {ε : ℝ} {i : m}
    {yi : ℝ} {β : Ω → ℝ} :
    (yi, β) ∈ chanceRowSet b p ε i ↔
      0 ≤ yi ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧
        (∀ ω, β ω = 0 → b ω i ≤ yi) ∧ ∑ ω, p ω * β ω ≤ ε := by
  rw [chanceRowSet_def]; rfl

/-- Row-wise intersection characterization of `chanceMultiRowSet` when `m` is nonempty:
`(w, β) ∈ chanceMultiRowSet b p ε` if and only if `(w i, β) ∈ chanceRowSet b p ε i` for all
`i : m`. -/
theorem mem_chanceMultiRowSet_iff_forall_mem_chanceRowSet [Nonempty m] {b : Ω → m → ℝ}
    {p : Ω → ℝ} {ε : ℝ} {w : m → ℝ} {β : Ω → ℝ} :
    (w, β) ∈ chanceMultiRowSet b p ε ↔ ∀ i : m, (w i, β) ∈ chanceRowSet b p ε i := by
  simp only [mem_chanceMultiRowSet_iff, mem_chanceRowSet_iff]
  constructor
  · rintro ⟨hw, hbin, himp, hsum⟩ i
    exact ⟨hw i, hbin, fun ω h0 ↦ himp ω h0 i, hsum⟩
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty m›
    exact ⟨fun i ↦ (hall i).1, (hall i₀).2.1, fun ω h0 i ↦ (hall i).2.2.1 ω h0, (hall i₀).2.2.2⟩

/-- Row-wise convex-hull inclusion: any point `(w, β)` in `convexHull ℝ (chanceMultiRowSet b p ε)`
projects to `(w i, β) ∈ convexHull ℝ (chanceRowSet b p ε i)` for every row `i`. -/
theorem convexHull_chanceMultiRowSet_subset_iInter {b : Ω → m → ℝ} {p : Ω → ℝ} {ε : ℝ}
    {w : m → ℝ} {β : Ω → ℝ} (hmem : (w, β) ∈ convexHull ℝ (chanceMultiRowSet b p ε)) (i : m) :
    (w i, β) ∈ convexHull ℝ (chanceRowSet b p ε i) := by
  let proj : ((m → ℝ) × (Ω → ℝ)) →ₗ[ℝ] (ℝ × (Ω → ℝ)) :=
    { toFun := fun q ↦ (q.1 i, q.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconv : Convex ℝ (proj ⁻¹' convexHull ℝ (chanceRowSet b p ε i)) :=
    (convex_convexHull ℝ (chanceRowSet b p ε i)).linear_preimage proj
  have hsub : chanceMultiRowSet b p ε ⊆ proj ⁻¹' convexHull ℝ (chanceRowSet b p ε i) := by
    rintro ⟨w', β'⟩ hq
    rw [Set.mem_preimage]
    refine subset_convexHull ℝ (chanceRowSet b p ε i) ?_
    rw [mem_chanceMultiRowSet_iff] at hq
    exact mem_chanceRowSet_iff.mpr ⟨hq.1 i, hq.2.1, fun ω h0 ↦ hq.2.2.1 ω h0 i, hq.2.2.2⟩
  exact convexHull_min hsub hconv hmem

/-- Valid-inequality transfer from row `i` convex hull: any linear inequality valid on
`convexHull ℝ (chanceRowSet b p ε i)` remains valid on `convexHull ℝ (chanceMultiRowSet b p ε)`. -/
theorem valid_chanceMultiRowSet_of_row {b : Ω → m → ℝ} {p : Ω → ℝ} {ε : ℝ} (i : m)
    {a c : ℝ} {γ : Ω → ℝ}
    (hvalid : ∀ (yi : ℝ) (β : Ω → ℝ),
      (yi, β) ∈ convexHull ℝ (chanceRowSet b p ε i) → c ≤ a * yi + γ ⬝ᵥ β)
    {w : m → ℝ} {β : Ω → ℝ} (hmem : (w, β) ∈ convexHull ℝ (chanceMultiRowSet b p ε)) :
    c ≤ a * w i + γ ⬝ᵥ β :=
  hvalid (w i) β (convexHull_chanceMultiRowSet_subset_iInter hmem i)

/-- Valid-inequality transfer from row `i` feasible set: any linear inequality valid on
`chanceRowSet b p ε i` extends to `convexHull ℝ (chanceMultiRowSet b p ε)`. -/
theorem valid_convexHull_chanceMultiRowSet_of_row {b : Ω → m → ℝ} {p : Ω → ℝ} {ε : ℝ} (i : m)
    {a c : ℝ} {γ : Ω → ℝ}
    (hvalid : ∀ (yi : ℝ) (β : Ω → ℝ),
      (yi, β) ∈ chanceRowSet b p ε i → c ≤ a * yi + γ ⬝ᵥ β)
    {w : m → ℝ} {β : Ω → ℝ} (hmem : (w, β) ∈ convexHull ℝ (chanceMultiRowSet b p ε)) :
    c ≤ a * w i + γ ⬝ᵥ β := by
  let ℓ : (ℝ × (Ω → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ a * q.1 + γ ⬝ᵥ q.2
      map_add' := fun q₁ q₂ ↦ by simp [dotProduct_add]; ring
      map_smul' := fun r q ↦ by simp [dotProduct_smul, smul_eq_mul]; ring }
  have hconv : Convex ℝ (ℓ ⁻¹' Set.Ici c) := (convex_Ici c).linear_preimage ℓ
  have hsub : chanceRowSet b p ε i ⊆ ℓ ⁻¹' Set.Ici c := fun ⟨yi, β'⟩ hq ↦ hvalid yi β' hq
  exact convexHull_min hsub hconv (convexHull_chanceMultiRowSet_subset_iInter hmem i)

/-- Generic mixing set with a knapsack constraint:
`{(y, β) ∈ ℝ₊ × {0,1}^Ω | (∀ ω, β ω = 0 → h ω ≤ y) ∧ ∑ ω, p ω * β ω ≤ ε}`. -/
def mixingKnapsackSet (h p : Ω → ℝ) (ε : ℝ) : Set (ℝ × (Ω → ℝ)) :=
  {q | 0 ≤ q.1 ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
    (∀ ω, q.2 ω = 0 → h ω ≤ q.1) ∧ ∑ ω, p ω * q.2 ω ≤ ε}

lemma mixingKnapsackSet_def (h p : Ω → ℝ) (ε : ℝ) :
    mixingKnapsackSet h p ε =
      {q | 0 ≤ q.1 ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
        (∀ ω, q.2 ω = 0 → h ω ≤ q.1) ∧ ∑ ω, p ω * q.2 ω ≤ ε} := by
  rw [mixingKnapsackSet]

@[simp, grind =]
lemma mem_mixingKnapsackSet_iff {h p : Ω → ℝ} {ε : ℝ} {y : ℝ} {β : Ω → ℝ} :
    (y, β) ∈ mixingKnapsackSet h p ε ↔
      0 ≤ y ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧
        (∀ ω, β ω = 0 → h ω ≤ y) ∧ ∑ ω, p ω * β ω ≤ ε := by
  rw [mixingKnapsackSet_def]; rfl

/-- Each row-wise set `chanceRowSet b p ε i` coincides with `mixingKnapsackSet (fun ω ↦ b ω i) p ε`.
-/
theorem chanceRowSet_eq_mixingKnapsackSet (b : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) (i : m) :
    chanceRowSet b p ε i = mixingKnapsackSet (fun ω ↦ b ω i) p ε := by
  rw [chanceRowSet_def, mixingKnapsackSet_def]

end NonRecourseMIP

end Papers.arxiv_2609_33946

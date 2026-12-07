module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schmelzer and Martin Stoll,
   "Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing",
   arXiv:2608.30933, https://arxiv.org/abs/2608.30933. Original paper copyright (c) 2026
   Thomas Schmelzer and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.Algebra.Order.Star.Real

/-!
# Goldfarb–Idnani Quadratic Programming: Optimality Conditions, Subproblem, and Dual Function

Formalization of Section 2 (`sections/s2_problem.tex`) of
Thomas Schmelzer and Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and
the Limits of Guessing* (`arXiv:2608.30933v1`): QP formulation, existence and uniqueness, KKT
sufficiency, working-set subproblem closed form, cold start, dual function, weak duality,
and a counterexample witnessing the necessity of equality-constraint complementarity in
Proposition 2.3.

## Main declarations

- **Objective & feasibility**: `Papers.arxiv_2608_30933.qpObjGI`,
  `qpObjGI_eq_qpObj`, `qpObjGI_add`, `qpObjGI_sub_eq`, `IsFeasibleGI`, `feasibleSetGI`,
  `IsOptimalGI`, `existsUnique_isOptimalGI_of_posDef`.
- **KKT & sufficiency**: `IsStationaryGI`, `IsDualFeasibleGI`, `IsCompSlackGI`, `IsKKTGI`,
  `qpObjGI_lt_of_isKKTGI`, `isOptimalGI_of_isKKTGI`, `eq_of_isKKTGI`.
- **Subproblem & cold start**: `dualHessian`, `posDef_dualHessian_of_injective`,
  `posDef_dualHessian_iff_injective`, `isUnit_dualHessian_iff_injective`, `unconstrainedMinGI`,
  `subproblemMultipliers`, `subproblemPrimal`, `IsSubproblemSol`,
  `subproblemPrimal_isSubproblemSol`, `isSubproblemSol_iff_eq`, `isOptimal_subproblemPrimal`,
  `eq_subproblemPrimal_of_opt`, `extendMultipliers`, `isStationaryGI_of_isSubproblemSol`,
  `isCompSlackGI_of_isSubproblemSol`, `forall_compSlack_of_isSubproblemSol`,
  `qpObjGI_unconstrainedMinGI`.
- **Dual function & counterexample**: `lagrangianGI`, `dualObjGI`, `dualObjGI_le_lagrangianGI`,
  `lagrangianGI_minimizer_eq_dualObjGI`, `isGLB_lagrangianGI_dualObjGI`,
  `convex_dualFeasibleSetGI`, `concaveOn_dualObjGI`, `concaveOn_dualObjGI_dualFeasible`,
  `dualObjGI_eq_qpObjGI_of_stationary_and_comp`, `dualObjGI_eq_qpObjGI_of_isSubproblemSol`,
  `weak_duality_sandwich`, `errata_propDual_equality_counterexample`.

## Source correspondence

Anchored to Section 2 (`sections/s2_problem.tex`):
- Equations (1)–(2): `qpObjGI`, `IsFeasibleGI`, `feasibleSetGI`, `IsOptimalGI`,
  `existsUnique_isOptimalGI_of_posDef`.
- Equations (3)–(6), Proposition 2.1: `IsStationaryGI`,
  `IsDualFeasibleGI`, `IsCompSlackGI`, `IsKKTGI`, `qpObjGI_lt_of_isKKTGI`,
  `isOptimalGI_of_isKKTGI`, `eq_of_isKKTGI`.
- Equations (7)–(8), Proposition 2.2: `dualHessian`,
  `posDef_dualHessian_iff_injective`, `isUnit_dualHessian_iff_injective`, `unconstrainedMinGI`,
  `subproblemMultipliers`, `subproblemPrimal`, `IsSubproblemSol`,
  `subproblemPrimal_isSubproblemSol`, `isSubproblemSol_iff_eq`, `isOptimal_subproblemPrimal`,
  `eq_subproblemPrimal_of_opt`, `extendMultipliers` API.
- Remark 2.1: `qpObjGI_unconstrainedMinGI`.
- Equation (9), Proposition 2.3: `lagrangianGI`, `dualObjGI`,
  `dualObjGI_le_lagrangianGI`, `lagrangianGI_minimizer_eq_dualObjGI`,
  `isGLB_lagrangianGI_dualObjGI`, `convex_dualFeasibleSetGI`, `concaveOn_dualObjGI`,
  `concaveOn_dualObjGI_dualFeasible`, `dualObjGI_eq_qpObjGI_of_stationary_and_comp`,
  `dualObjGI_eq_qpObjGI_of_isSubproblemSol`, `weak_duality_sandwich`,
  `errata_propDual_equality_counterexample` (see `README.md` for details on equality-constraint
  complementarity in Proposition 2.3).
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2608_30933

section Helpers
private lemma isSymm_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
private lemma isUnit_det_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
private lemma mulVec_inv_cancel_left {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (v : Fin n → ℝ) : G *ᵥ (G⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_det_of_posDef hG), one_mulVec]
private lemma inv_mulVec_cancel_left {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (v : Fin n → ℝ) : G⁻¹ *ᵥ (G *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_det_of_posDef hG), one_mulVec]
private lemma mulVec_dotProduct_eq_dotProduct_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
private lemma dotProduct_mulVec_eq_transpose_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (u : Fin m → ℝ) : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
end Helpers

/-! ### 1. Objective, Feasibility, Existence, and Uniqueness -/

section ObjectiveAndFeasibility
variable {n m : ℕ}

/-- Quadratic objective $f(x) = \tfrac{1}{2} x^\top G x - a^\top x$ in the Goldfarb–Idnani sign
convention. -/
noncomputable def qpObjGI (G : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (G *ᵥ x)) - a ⬝ᵥ x
lemma qpObjGI_def (G : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) :
    qpObjGI G a x = (1 / 2 : ℝ) * (x ⬝ᵥ (G *ᵥ x)) - a ⬝ᵥ x := by rfl
@[simp, grind =] lemma qpObjGI_zero (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    qpObjGI G a 0 = 0 := by simp [qpObjGI_def]
@[simp, grind =] lemma qpObjGI_zero_hessian (a x : Fin n → ℝ) :
    qpObjGI (0 : Matrix (Fin n) (Fin n) ℝ) a x = -(a ⬝ᵥ x) := by simp [qpObjGI_def]
@[simp, grind =] lemma qpObjGI_zero_linear (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    qpObjGI G 0 x = (1 / 2 : ℝ) * (x ⬝ᵥ (G *ᵥ x)) := by simp [qpObjGI_def]

/-- Bridge between `qpObjGI` and `Optimization.qpObj` with linear term `-a`. -/
theorem qpObjGI_eq_qpObj (G : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) :
    qpObjGI G a x = Optimization.qpObj G (-a) x := by
  rw [qpObjGI_def, Optimization.qpObj_def, neg_dotProduct]; ring
/-- Exact second-order Taylor increment identity for `qpObjGI` when `G` is symmetric. -/
theorem qpObjGI_add {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm) (a x d : Fin n → ℝ) :
    qpObjGI G a (x + d) =
      qpObjGI G a x + (G *ᵥ x - a) ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (G *ᵥ d)) := by
  rw [qpObjGI_eq_qpObj, qpObjGI_eq_qpObj, Optimization.qpObj_add hG (-a) x d,
    show -a + G *ᵥ x = G *ᵥ x - a by abel]
/-- Exact second-order difference identity for `qpObjGI` when `G` is symmetric. -/
theorem qpObjGI_sub_eq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm) (a x y : Fin n → ℝ) :
    qpObjGI G a y - qpObjGI G a x =
      (G *ᵥ x - a) ⬝ᵥ (y - x) + (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (G *ᵥ (y - x))) := by
  rw [qpObjGI_eq_qpObj, qpObjGI_eq_qpObj, Optimization.qpObj_sub_eq hG (-a) x y,
    show -a + G *ᵥ x = G *ᵥ x - a by abel]

/-- Primal feasibility predicate for mixed equality/inequality constraints: the first `mEq`
columns of `C` hold with equality `(Cᵀ *ᵥ x) i = b i`, and the rest satisfy `b i ≤ (Cᵀ *ᵥ x) i`. -/
def IsFeasibleGI (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin m, (i : ℕ) < mEq → (Cᵀ *ᵥ x) i = b i) ∧
    (∀ i : Fin m, mEq ≤ (i : ℕ) → b i ≤ (Cᵀ *ᵥ x) i)
lemma isFeasibleGI_def (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsFeasibleGI mEq C b x = ((∀ i : Fin m, (i : ℕ) < mEq → (Cᵀ *ᵥ x) i = b i) ∧
      (∀ i : Fin m, mEq ≤ (i : ℕ) → b i ≤ (Cᵀ *ᵥ x) i)) := by rfl
/-- The primal feasible polyhedron `{x | IsFeasibleGI mEq C b x}`. -/
def feasibleSetGI (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | IsFeasibleGI mEq C b x}
lemma feasibleSetGI_def (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) :
    feasibleSetGI mEq C b = {x | IsFeasibleGI mEq C b x} := by rfl
/-- Global optimality predicate for the Goldfarb–Idnani quadratic program. -/
def IsOptimalGI (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  IsFeasibleGI mEq C b x ∧ ∀ y : Fin n → ℝ, IsFeasibleGI mEq C b y → qpObjGI G a x ≤ qpObjGI G a y
lemma isOptimalGI_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsOptimalGI G a mEq C b x = (IsFeasibleGI mEq C b x ∧
      ∀ y : Fin n → ℝ, IsFeasibleGI mEq C b y → qpObjGI G a x ≤ qpObjGI G a y) := by rfl

section FeasibilityAPI
variable {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
  {b : Fin m → ℝ} {x y : Fin n → ℝ}

@[grind =] lemma isFeasibleGI_iff : IsFeasibleGI mEq C b x ↔
    (∀ i : Fin m, (i : ℕ) < mEq → (Cᵀ *ᵥ x) i = b i) ∧
      (∀ i : Fin m, mEq ≤ (i : ℕ) → b i ≤ (Cᵀ *ᵥ x) i) := by exact Iff.rfl
/-- Equality-constraint projection from `IsFeasibleGI`. -/
theorem IsFeasibleGI.eq_of_lt (h : IsFeasibleGI mEq C b x) {i : Fin m} (hi : (i : ℕ) < mEq) :
    (Cᵀ *ᵥ x) i = b i := h.1 i hi
/-- Inequality-constraint projection from `IsFeasibleGI`. -/
theorem IsFeasibleGI.le_of_ge (h : IsFeasibleGI mEq C b x) {i : Fin m} (hi : mEq ≤ (i : ℕ)) :
    b i ≤ (Cᵀ *ᵥ x) i := h.2 i hi
/-- Every feasible point satisfies `b i ≤ (Cᵀ *ᵥ x) i` for all constraints `i : Fin m`. -/
theorem IsFeasibleGI.le_all (h : IsFeasibleGI mEq C b x) (i : Fin m) : b i ≤ (Cᵀ *ᵥ x) i := by
  by_cases hi : (i : ℕ) < mEq
  · exact (h.eq_of_lt hi).ge
  · exact h.le_of_ge (Nat.le_of_not_lt hi)
@[simp, grind =] lemma mem_feasibleSetGI_iff :
    x ∈ feasibleSetGI mEq C b ↔ IsFeasibleGI mEq C b x := by exact Iff.rfl
@[grind =] lemma isOptimalGI_iff : IsOptimalGI G a mEq C b x ↔ IsFeasibleGI mEq C b x ∧
    ∀ y : Fin n → ℝ, IsFeasibleGI mEq C b y → qpObjGI G a x ≤ qpObjGI G a y := by exact Iff.rfl
/-- Primal feasibility projection from `IsOptimalGI`. -/
theorem IsOptimalGI.feasible (h : IsOptimalGI G a mEq C b x) : IsFeasibleGI mEq C b x := h.1
/-- Optimality inequality projection from `IsOptimalGI`. -/
theorem IsOptimalGI.le_of_feasible (h : IsOptimalGI G a mEq C b x) (hy : IsFeasibleGI mEq C b y) :
    qpObjGI G a x ≤ qpObjGI G a y := h.2 y hy
end FeasibilityAPI

private def ineqMatrixGI (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m ⊕ {i : Fin m // (i : ℕ) < mEq}) (Fin n) ℝ :=
  Matrix.of fun k j ↦ match k with | Sum.inl i => -C j i | Sum.inr i => C j i.1
private def ineqRhsGI (mEq : ℕ) (b : Fin m → ℝ) :
    Fin m ⊕ {i : Fin m // (i : ℕ) < mEq} → ℝ :=
  fun k ↦ match k with | Sum.inl i => -b i | Sum.inr i => b i.1

private lemma isFeasibleGI_iff_isQPFeasible (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) : IsFeasibleGI mEq C b x ↔
      Optimization.IsQPFeasible (ineqMatrixGI mEq C) (ineqRhsGI mEq b) x := by
  rw [isFeasibleGI_iff, Optimization.isQPFeasible_iff]
  have hmul_inl : ∀ i : Fin m, (ineqMatrixGI mEq C *ᵥ x) (Sum.inl i) = -((Cᵀ *ᵥ x) i) := fun i ↦
    by simp [ineqMatrixGI, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hmul_inr : ∀ i : {i : Fin m // (i : ℕ) < mEq},
      (ineqMatrixGI mEq C *ᵥ x) (Sum.inr i) = (Cᵀ *ᵥ x) i.1 := fun i ↦
    by simp [ineqMatrixGI, mulVec, dotProduct]
  constructor
  · rintro ⟨heq, hineq⟩ (i | i)
    · rw [hmul_inl, ineqRhsGI, neg_le_neg_iff]
      by_cases hi : (i : ℕ) < mEq
      · exact (heq i hi).ge
      · exact hineq i (Nat.le_of_not_lt hi)
    · rw [hmul_inr, ineqRhsGI]; exact (heq i.1 i.2).le
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · have h1 := h (Sum.inl i); have h2 := h (Sum.inr ⟨i, hi⟩)
      rw [hmul_inl, ineqRhsGI, neg_le_neg_iff] at h1; rw [hmul_inr, ineqRhsGI] at h2
      exact le_antisymm h2 h1
    · have h1 := h (Sum.inl i); rwa [hmul_inl, ineqRhsGI, neg_le_neg_iff] at h1

private lemma isOptimalGI_iff_isQPPrimalOpt (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsOptimalGI G a mEq C b x ↔
      Optimization.IsQPPrimalOpt G (-a) (ineqMatrixGI mEq C) (ineqRhsGI mEq b) x := by
  rw [isOptimalGI_iff, Optimization.isQPPrimalOpt_iff, isFeasibleGI_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [isFeasibleGI_iff_isQPFeasible, qpObjGI_eq_qpObj, qpObjGI_eq_qpObj]

/-- **Existence and uniqueness of the Goldfarb–Idnani minimizer**: when `G` is positive definite
and `feasibleSetGI mEq C b` is nonempty, the quadratic program admits a unique global minimizer. -/
theorem existsUnique_isOptimalGI_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a : Fin n → ℝ) (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (hne : (feasibleSetGI mEq C b).Nonempty) : ∃! x : Fin n → ℝ, IsOptimalGI G a mEq C b x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hfeas : ∃ p₀ : Fin n → ℝ,
      Optimization.IsQPFeasible (ineqMatrixGI mEq C) (ineqRhsGI mEq b) p₀ :=
    ⟨x₀, (isFeasibleGI_iff_isQPFeasible mEq C b x₀).mp hx₀⟩
  obtain ⟨xStar, hxStar, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef hG (-a)
    (ineqMatrixGI mEq C) (ineqRhsGI mEq b) hfeas
  exact ⟨xStar, (isOptimalGI_iff_isQPPrimalOpt G a mEq C b xStar).mpr hxStar,
    fun y hy ↦ huniq y ((isOptimalGI_iff_isQPPrimalOpt G a mEq C b y).mp hy)⟩
end ObjectiveAndFeasibility

/-! ### 2. KKT Conditions and Sufficiency -/

section KKTSufficiency
variable {n m : ℕ}

/-- First-order stationarity $G x - a = C \lambda$ for the Goldfarb–Idnani QP. -/
def IsStationaryGI (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (lam : Fin m → ℝ) : Prop :=
  G *ᵥ x - a = C *ᵥ lam
lemma isStationaryGI_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    IsStationaryGI G a C x lam = (G *ᵥ x - a = C *ᵥ lam) := by rfl
/-- Dual feasibility $\lambda_i \ge 0$ for inequality indices $i \ge m_{\mathrm{eq}}$;
equality multipliers ($i < m_{\mathrm{eq}}$) are unrestricted in sign. -/
def IsDualFeasibleGI (mEq : ℕ) (lam : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, mEq ≤ (i : ℕ) → 0 ≤ lam i
lemma isDualFeasibleGI_def (mEq : ℕ) (lam : Fin m → ℝ) :
    IsDualFeasibleGI mEq lam = (∀ i : Fin m, mEq ≤ (i : ℕ) → 0 ≤ lam i) := by rfl
/-- Complementary slackness $\lambda_i ((C^\top x)_i - b_i) = 0$ for inequality indices
$i \ge m_{\mathrm{eq}}$. -/
def IsCompSlackGI (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (lam : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, mEq ≤ (i : ℕ) → lam i * ((Cᵀ *ᵥ x) i - b i) = 0
lemma isCompSlackGI_def (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    IsCompSlackGI mEq C b x lam =
      (∀ i : Fin m, mEq ≤ (i : ℕ) → lam i * ((Cᵀ *ᵥ x) i - b i) = 0) := by rfl
/-- Full Karush–Kuhn–Tucker optimality system for the Goldfarb–Idnani QP. -/
def IsKKTGI (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) : Prop :=
  IsFeasibleGI mEq C b x ∧ IsStationaryGI G a C x lam ∧
    IsDualFeasibleGI mEq lam ∧ IsCompSlackGI mEq C b x lam
lemma isKKTGI_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    IsKKTGI G a mEq C b x lam = (IsFeasibleGI mEq C b x ∧ IsStationaryGI G a C x lam ∧
      IsDualFeasibleGI mEq lam ∧ IsCompSlackGI mEq C b x lam) := by rfl

section KKTAPI
variable {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
  {b : Fin m → ℝ} {x y : Fin n → ℝ} {lam : Fin m → ℝ}

@[simp, grind =] lemma isStationaryGI_iff :
    IsStationaryGI G a C x lam ↔ G *ᵥ x - a = C *ᵥ lam := by exact Iff.rfl
@[grind =] lemma isDualFeasibleGI_iff :
    IsDualFeasibleGI mEq lam ↔ ∀ i : Fin m, mEq ≤ (i : ℕ) → 0 ≤ lam i := by exact Iff.rfl
@[grind =] lemma isCompSlackGI_iff : IsCompSlackGI mEq C b x lam ↔
    ∀ i : Fin m, mEq ≤ (i : ℕ) → lam i * ((Cᵀ *ᵥ x) i - b i) = 0 := by exact Iff.rfl
@[grind =] lemma isKKTGI_iff : IsKKTGI G a mEq C b x lam ↔ IsFeasibleGI mEq C b x ∧
    IsStationaryGI G a C x lam ∧ IsDualFeasibleGI mEq lam ∧ IsCompSlackGI mEq C b x lam := by
  exact Iff.rfl
/-- Primal feasibility projection from `IsKKTGI`. -/
theorem IsKKTGI.feasible (h : IsKKTGI G a mEq C b x lam) : IsFeasibleGI mEq C b x := h.1
/-- Stationarity projection from `IsKKTGI`. -/
theorem IsKKTGI.stationary (h : IsKKTGI G a mEq C b x lam) : IsStationaryGI G a C x lam := h.2.1
/-- Dual feasibility projection from `IsKKTGI`. -/
theorem IsKKTGI.dualFeasible (h : IsKKTGI G a mEq C b x lam) : IsDualFeasibleGI mEq lam := h.2.2.1
/-- Complementary slackness projection from `IsKKTGI`. -/
theorem IsKKTGI.compSlack (h : IsKKTGI G a mEq C b x lam) : IsCompSlackGI mEq C b x lam := h.2.2.2
/-- Complementarity holds on every constraint index (equalities and inequalities) for any KKT
pair. -/
theorem IsKKTGI.forall_compSlack (h : IsKKTGI G a mEq C b x lam) (i : Fin m) :
    lam i * ((Cᵀ *ᵥ x) i - b i) = 0 := by
  by_cases hi : (i : ℕ) < mEq
  · rw [h.feasible.eq_of_lt hi, sub_self, mul_zero]
  · exact h.compSlack i (Nat.le_of_not_lt hi)

private lemma kkt_linear_term_nonneg (hkkt : IsKKTGI G a mEq C b x lam)
    (hy : IsFeasibleGI mEq C b y) : 0 ≤ (G *ᵥ x - a) ⬝ᵥ (y - x) := by
  rw [hkkt.stationary, mulVec_dotProduct_eq_dotProduct_transpose, mulVec_sub]
  have hsum : lam ⬝ᵥ (Cᵀ *ᵥ y - Cᵀ *ᵥ x) =
      ∑ i : Fin m, lam i * ((Cᵀ *ᵥ y) i - b i) - ∑ i : Fin m, lam i * ((Cᵀ *ᵥ x) i - b i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
  rw [hsum, Finset.sum_eq_zero fun i _ ↦ hkkt.forall_compSlack i, sub_zero]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < mEq
  · rw [hy.eq_of_lt hi, sub_self, mul_zero]
  · exact mul_nonneg (hkkt.dualFeasible i (Nat.le_of_not_lt hi))
      (sub_nonneg.mpr (hy.le_of_ge (Nat.le_of_not_lt hi)))

/-- **KKT sufficiency with strict optimality**: if `G` is positive definite and `(x, lam)`
satisfies `IsKKTGI`, then `qpObjGI G a x < qpObjGI G a y` for every other feasible point `y`. -/
theorem qpObjGI_lt_of_isKKTGI (hG : G.PosDef) (hkkt : IsKKTGI G a mEq C b x lam)
    (hy : IsFeasibleGI mEq C b y) (hne : y ≠ x) : qpObjGI G a x < qpObjGI G a y := by
  have hdiff := qpObjGI_sub_eq (isSymm_of_posDef hG) a x y
  have hlin := kkt_linear_term_nonneg hkkt hy
  have hquad : 0 < (y - x) ⬝ᵥ (G *ᵥ (y - x)) := by
    simpa using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith
/-- **KKT sufficiency**: if `G` is positive definite and `(x, lam)` satisfies `IsKKTGI`, then `x`
is a global minimizer (`IsOptimalGI`) of the Goldfarb–Idnani QP. -/
theorem isOptimalGI_of_isKKTGI (hG : G.PosDef) (hkkt : IsKKTGI G a mEq C b x lam) :
    IsOptimalGI G a mEq C b x := by
  refine ⟨hkkt.feasible, fun y hy ↦ ?_⟩
  by_cases hne : y = x
  · subst hne; exact le_rfl
  · exact (qpObjGI_lt_of_isKKTGI hG hkkt hy hne).le
/-- **KKT uniqueness**: if `G` is positive definite and `(x, lam)` satisfies `IsKKTGI`, then `x`
is the unique optimal solution (every optimal `y` equals `x`). -/
theorem eq_of_isKKTGI (hG : G.PosDef) (hkkt : IsKKTGI G a mEq C b x lam)
    (hy : IsOptimalGI G a mEq C b y) : y = x := by
  by_contra hne
  linarith [qpObjGI_lt_of_isKKTGI hG hkkt hy.feasible hne, hy.le_of_feasible hkkt.feasible]
end KKTAPI
end KKTSufficiency

/-! ### 3. Working-Set Subproblem, Dual Hessian, and Cold Start -/

section WorkingSetSubproblem
variable {n m k : ℕ}

/-- The dual Hessian $A^\top G^{-1} A \in \mathbb{R}^{k \times k}$ of a working-set normal matrix
$A \in \mathbb{R}^{n \times k}$. -/
noncomputable def dualHessian (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := Aᵀ * G⁻¹ * A
lemma dualHessian_def (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
    dualHessian G A = Aᵀ * G⁻¹ * A := by rfl
/-- The unconstrained minimizer $x_u = G^{-1} a$ of `qpObjGI G a`. -/
noncomputable def unconstrainedMinGI (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : Fin n → ℝ :=
  G⁻¹ *ᵥ a
lemma unconstrainedMinGI_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    unconstrainedMinGI G a = G⁻¹ *ᵥ a := by rfl
@[simp, grind =] lemma unconstrainedMinGI_zero (G : Matrix (Fin n) (Fin n) ℝ) :
    unconstrainedMinGI G 0 = 0 := by simp [unconstrainedMinGI_def]
/-- Closed-form working-set multipliers
$u = (A^\top G^{-1} A)^{-1}(b_{\mathcal{A}} - A^\top x_u)$. -/
noncomputable def subproblemMultipliers (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) : Fin k → ℝ :=
  (dualHessian G A)⁻¹ *ᵥ (bAct - Aᵀ *ᵥ unconstrainedMinGI G a)
lemma subproblemMultipliers_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) :
    subproblemMultipliers G a A bAct =
      (dualHessian G A)⁻¹ *ᵥ (bAct - Aᵀ *ᵥ unconstrainedMinGI G a) := by rfl
/-- Closed-form working-set primal solution $x = x_u + G^{-1} A u$. -/
noncomputable def subproblemPrimal (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) : Fin n → ℝ :=
  unconstrainedMinGI G a + G⁻¹ *ᵥ (A *ᵥ subproblemMultipliers G a A bAct)
lemma subproblemPrimal_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) :
    subproblemPrimal G a A bAct =
      unconstrainedMinGI G a + G⁻¹ *ᵥ (A *ᵥ subproblemMultipliers G a A bAct) := by rfl
/-- Equality-constrained working-set subproblem KKT pair predicate:
$A^\top x = b_{\mathcal{A}}$ and $G x - a = A u$. -/
def IsSubproblemSol (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) (x : Fin n → ℝ) (u : Fin k → ℝ) : Prop :=
  Aᵀ *ᵥ x = bAct ∧ G *ᵥ x - a = A *ᵥ u
lemma isSubproblemSol_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) (x : Fin n → ℝ) (u : Fin k → ℝ) :
    IsSubproblemSol G a A bAct x u = (Aᵀ *ᵥ x = bAct ∧ G *ᵥ x - a = A *ᵥ u) := by rfl

section SubproblemAPI
variable {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
  {bAct : Fin k → ℝ} {x y : Fin n → ℝ} {u : Fin k → ℝ}

@[grind =] lemma isSubproblemSol_iff :
    IsSubproblemSol G a A bAct x u ↔ Aᵀ *ᵥ x = bAct ∧ G *ᵥ x - a = A *ᵥ u := by exact Iff.rfl
/-- Primal equality projection from `IsSubproblemSol`. -/
theorem IsSubproblemSol.primal_eq (h : IsSubproblemSol G a A bAct x u) : Aᵀ *ᵥ x = bAct := h.1
/-- Stationarity projection from `IsSubproblemSol`. -/
theorem IsSubproblemSol.stationary (h : IsSubproblemSol G a A bAct x u) :
    G *ᵥ x - a = A *ᵥ u := h.2
/-- The dual Hessian is symmetric whenever `G` is positive definite. -/
theorem isSymm_dualHessian (hG : G.PosDef) (A : Matrix (Fin n) (Fin k) ℝ) :
    (dualHessian G A).IsSymm := by
  rw [dualHessian_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (Matrix.isHermitian_iff_isSymm.mp hG.inv.isHermitian).eq,
    Matrix.mul_assoc]
/-- Quadratic-form identity $v^\top (A^\top G^{-1} A) v = (Av)^\top G^{-1} (Av)$. -/
theorem dotProduct_dualHessian_mulVec (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (v : Fin k → ℝ) :
    v ⬝ᵥ (dualHessian G A *ᵥ v) = (A *ᵥ v) ⬝ᵥ (G⁻¹ *ᵥ (A *ᵥ v)) := by
  rw [dualHessian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec_eq_transpose_mulVec, transpose_transpose]
/-- If `G` is positive definite and `A` has full column rank (`Function.Injective A.mulVec`),
then `dualHessian G A` is positive definite. -/
theorem posDef_dualHessian_of_injective (hG : G.PosDef) (hA : Function.Injective A.mulVec) :
    (dualHessian G A).PosDef := Optimization.posDef_transpose_mul_inv_mul hG hA
/-- For positive definite `G`, `dualHessian G A` is positive definite if and only if `A.mulVec`
is injective (full column rank). -/
theorem posDef_dualHessian_iff_injective (hG : G.PosDef) (A : Matrix (Fin n) (Fin k) ℝ) :
    (dualHessian G A).PosDef ↔ Function.Injective A.mulVec := by
  refine ⟨fun hD v w hvw ↦ ?_, posDef_dualHessian_of_injective hG⟩
  by_contra hne
  have hdiff : A *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos : 0 < (v - w) ⬝ᵥ (dualHessian G A *ᵥ (v - w)) := by
    simpa using hD.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [dotProduct_dualHessian_mulVec, hdiff, zero_dotProduct] at hpos
  exact lt_irrefl 0 hpos
/-- For positive definite `G`, `dualHessian G A` is invertible (`IsUnit`) if and only if
`A.mulVec` is injective (full column rank). -/
theorem isUnit_dualHessian_iff_injective (hG : G.PosDef) (A : Matrix (Fin n) (Fin k) ℝ) :
    IsUnit (dualHessian G A) ↔ Function.Injective A.mulVec := by
  refine ⟨fun hU v w hvw ↦ ?_, fun hA ↦ (posDef_dualHessian_of_injective hG hA).isUnit⟩
  have hdiff : A *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hD0 : dualHessian G A *ᵥ (v - w) = 0 := by
    rw [dualHessian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hdiff,
      mulVec_zero, mulVec_zero]
  have hmul := congrArg ((dualHessian G A)⁻¹ *ᵥ ·) hD0
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    one_mulVec, mulVec_zero] at hmul
  exact sub_eq_zero.mp hmul
/-- Bridge between `unconstrainedMinGI` and `Optimization.qpUnconstrainedMin` with `-a`. -/
theorem unconstrainedMinGI_eq_qpUnconstrainedMin (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    unconstrainedMinGI G a = Optimization.qpUnconstrainedMin G (-a) := by
  rw [unconstrainedMinGI_def, Optimization.qpUnconstrainedMin_def, mulVec_neg, neg_neg]
/-- For positive definite `G`, `G *ᵥ unconstrainedMinGI G a = a`. -/
theorem mulVec_unconstrainedMinGI (hG : G.PosDef) (a : Fin n → ℝ) :
    G *ᵥ unconstrainedMinGI G a = a := mulVec_inv_cancel_left hG a
/-- **Cold-start objective value**: for positive definite `G`, the objective at the unconstrained
minimizer $x_u = G^{-1} a$ equals $-\tfrac{1}{2} a^\top x_u$. -/
theorem qpObjGI_unconstrainedMinGI (hG : G.PosDef) (a : Fin n → ℝ) :
    qpObjGI G a (unconstrainedMinGI G a) = -(1 / 2 : ℝ) * (a ⬝ᵥ unconstrainedMinGI G a) := by
  rw [qpObjGI_def, mulVec_unconstrainedMinGI hG a, dotProduct_comm (unconstrainedMinGI G a) a]; ring
/-- **Closed-form solution of the working-set subproblem**: when `G` is positive definite and `A`
has full column rank, `(subproblemPrimal G a A bAct, subproblemMultipliers G a A bAct)` satisfies
`IsSubproblemSol`. -/
theorem subproblemPrimal_isSubproblemSol (hG : G.PosDef) (a : Fin n → ℝ)
    (hA : Function.Injective A.mulVec) (bAct : Fin k → ℝ) :
    IsSubproblemSol G a A bAct (subproblemPrimal G a A bAct)
      (subproblemMultipliers G a A bAct) := by
  have hD : (dualHessian G A).PosDef := posDef_dualHessian_of_injective hG hA
  constructor
  · rw [subproblemPrimal_def, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← dualHessian_def,
      subproblemMultipliers_def, mulVec_inv_cancel_left hD]; abel
  · rw [subproblemPrimal_def, mulVec_add, mulVec_unconstrainedMinGI hG a,
      mulVec_inv_cancel_left hG, add_sub_cancel_left]
/-- **Uniqueness of the subproblem KKT pair**: under `G.PosDef` and full column rank of `A`,
`IsSubproblemSol G a A bAct x u` holds if and only if `x = subproblemPrimal G a A bAct` and
`u = subproblemMultipliers G a A bAct`. -/
theorem isSubproblemSol_iff_eq (hG : G.PosDef) (a : Fin n → ℝ)
    (hA : Function.Injective A.mulVec) (bAct : Fin k → ℝ) (x : Fin n → ℝ) (u : Fin k → ℝ) :
    IsSubproblemSol G a A bAct x u ↔
      x = subproblemPrimal G a A bAct ∧ u = subproblemMultipliers G a A bAct := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hD : (dualHessian G A).PosDef := posDef_dualHessian_of_injective hG hA
    have hx : x = unconstrainedMinGI G a + G⁻¹ *ᵥ (A *ᵥ u) := by
      have hmul := congrArg (G⁻¹ *ᵥ ·) (eq_add_of_sub_eq' h.stationary)
      rwa [inv_mulVec_cancel_left hG, mulVec_add, ← unconstrainedMinGI_def] at hmul
    have hu : u = subproblemMultipliers G a A bAct := by
      have hAx : Aᵀ *ᵥ unconstrainedMinGI G a + dualHessian G A *ᵥ u = bAct := by
        have h1 := h.primal_eq
        rwa [hx, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← dualHessian_def] at h1
      have hmul := congrArg ((dualHessian G A)⁻¹ *ᵥ ·) (eq_sub_of_add_eq' hAx)
      rwa [inv_mulVec_cancel_left hD] at hmul
    exact ⟨by rw [hx, hu, subproblemPrimal_def], hu⟩
  · rintro ⟨rfl, rfl⟩; exact subproblemPrimal_isSubproblemSol hG a hA bAct

private lemma subproblem_diff_eq (hG : G.PosDef) (hA : Function.Injective A.mulVec)
    (hy : Aᵀ *ᵥ y = bAct) :
    qpObjGI G a y - qpObjGI G a (subproblemPrimal G a A bAct) = (1 / 2 : ℝ) *
      ((y - subproblemPrimal G a A bAct) ⬝ᵥ (G *ᵥ (y - subproblemPrimal G a A bAct))) := by
  have hsol := subproblemPrimal_isSubproblemSol hG a hA bAct
  rw [qpObjGI_sub_eq (isSymm_of_posDef hG) a (subproblemPrimal G a A bAct) y, hsol.stationary,
    mulVec_dotProduct_eq_dotProduct_transpose, mulVec_sub, hy, hsol.primal_eq, sub_self,
    dotProduct_zero, zero_add]

/-- **Optimality of the subproblem solution**: for positive definite `G` and full-column-rank `A`,
`subproblemPrimal G a A bAct` minimizes `qpObjGI G a` over `{y | Aᵀ *ᵥ y = bAct}`. -/
theorem isOptimal_subproblemPrimal (hG : G.PosDef) (a : Fin n → ℝ)
    (hA : Function.Injective A.mulVec) (bAct : Fin k → ℝ) :
    Aᵀ *ᵥ subproblemPrimal G a A bAct = bAct ∧ ∀ y : Fin n → ℝ, Aᵀ *ᵥ y = bAct →
      qpObjGI G a (subproblemPrimal G a A bAct) ≤ qpObjGI G a y := by
  refine ⟨(subproblemPrimal_isSubproblemSol hG a hA bAct).primal_eq, fun y hy ↦ ?_⟩
  have hdiff := subproblem_diff_eq (a := a) hG hA hy
  have hquad : 0 ≤ (y - subproblemPrimal G a A bAct) ⬝ᵥ
      (G *ᵥ (y - subproblemPrimal G a A bAct)) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (y - subproblemPrimal G a A bAct)
  linarith
/-- **Uniqueness of the subproblem minimizer**: any feasible minimizer `y` of `qpObjGI G a` over
`{y | Aᵀ *ᵥ y = bAct}` equals `subproblemPrimal G a A bAct`. -/
theorem eq_subproblemPrimal_of_opt (hG : G.PosDef) (a : Fin n → ℝ)
    (hA : Function.Injective A.mulVec) (bAct : Fin k → ℝ) (hy_feas : Aᵀ *ᵥ y = bAct)
    (hy_opt : ∀ z : Fin n → ℝ, Aᵀ *ᵥ z = bAct → qpObjGI G a y ≤ qpObjGI G a z) :
    y = subproblemPrimal G a A bAct := by
  by_contra hne
  have hdiff := subproblem_diff_eq (a := a) hG hA hy_feas
  have hquad : 0 < (y - subproblemPrimal G a A bAct) ⬝ᵥ
      (G *ᵥ (y - subproblemPrimal G a A bAct)) := by
    simpa using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith [hy_opt (subproblemPrimal G a A bAct)
    (subproblemPrimal_isSubproblemSol hG a hA bAct).primal_eq]
end SubproblemAPI

/-- Zero-extension of working-set multipliers `u : Fin k → ℝ` along an active-set index map
`act : Fin k → Fin m` to the full constraint space `Fin m → ℝ`. -/
def extendMultipliers (act : Fin k → Fin m) (u : Fin k → ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ p : Fin k, if act p = i then u p else 0
lemma extendMultipliers_def (act : Fin k → Fin m) (u : Fin k → ℝ) :
    extendMultipliers act u = fun i ↦ ∑ p : Fin k, if act p = i then u p else 0 := by rfl
@[simp, grind =] lemma extendMultipliers_zero (act : Fin k → Fin m) :
    extendMultipliers act 0 = 0 := by ext i; simp [extendMultipliers_def]

section ExtendAPI
variable {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
  {act : Fin k → Fin m} {b : Fin m → ℝ} {x : Fin n → ℝ} {u : Fin k → ℝ}

/-- At an active index `act p`, the zero-extended multiplier equals `u p` when `act` is
injective. -/
@[simp] theorem extendMultipliers_apply_act (hact : Function.Injective act)
    (u : Fin k → ℝ) (p : Fin k) : extendMultipliers act u (act p) = u p := by
  simp [extendMultipliers_def, hact.eq_iff]
/-- Outside the range of `act`, the zero-extended multiplier vanishes. -/
theorem extendMultipliers_eq_zero_of_notMem (u : Fin k → ℝ) {i : Fin m}
    (hi : i ∉ Set.range act) : extendMultipliers act u i = 0 := by
  rw [extendMultipliers_def]
  exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨p, h⟩ hi
/-- Matrix-vector action of `C` on zero-extended multipliers equals the action of the selected
column submatrix `C.submatrix id act` on `u`. -/
theorem mulVec_extendMultipliers (C : Matrix (Fin n) (Fin m) ℝ) (act : Fin k → Fin m)
    (u : Fin k → ℝ) : C *ᵥ extendMultipliers act u = C.submatrix id act *ᵥ u := by
  ext r
  simp only [mulVec, dotProduct, extendMultipliers_def, submatrix_apply, id_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Zero-extending any working-set subproblem solution satisfies full stationarity
`IsStationaryGI`. -/
theorem isStationaryGI_of_isSubproblemSol
    (hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u) :
    IsStationaryGI G a C x (extendMultipliers act u) := by
  rw [isStationaryGI_iff, mulVec_extendMultipliers]; exact hsol.stationary
/-- Zero-extending any working-set subproblem solution satisfies complementarity across every
constraint `i : Fin m` (both equalities and inequalities). -/
theorem forall_compSlack_of_isSubproblemSol
    (hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u) (i : Fin m) :
    extendMultipliers act u i * ((Cᵀ *ᵥ x) i - b i) = 0 := by
  by_cases hi : i ∈ Set.range act
  · obtain ⟨p, rfl⟩ := hi
    have hrow : (Cᵀ *ᵥ x) (act p) = b (act p) := by
      simpa [mulVec, dotProduct, submatrix_apply] using congr_fun hsol.primal_eq p
    rw [hrow, sub_self, mul_zero]
  · rw [extendMultipliers_eq_zero_of_notMem u hi, zero_mul]
/-- Zero-extending any working-set subproblem solution satisfies inequality complementary slackness
`IsCompSlackGI`. -/
theorem isCompSlackGI_of_isSubproblemSol
    (hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u) :
    IsCompSlackGI mEq C b x (extendMultipliers act u) :=
  fun i _ ↦ forall_compSlack_of_isSubproblemSol hsol i
end ExtendAPI
end WorkingSetSubproblem

/-! ### 4. Lagrangian Dual Function, Weak Duality, and Complementarity Counterexample -/

section DualFunction
variable {n m k : ℕ}

/-- The Lagrangian $L(x, \lambda) = f(x) - \lambda^\top (C^\top x - b)$ of the Goldfarb–Idnani
quadratic program. -/
noncomputable def lagrangianGI (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) : ℝ :=
  qpObjGI G a x - lam ⬝ᵥ (Cᵀ *ᵥ x - b)
lemma lagrangianGI_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    lagrangianGI G a C b x lam = qpObjGI G a x - lam ⬝ᵥ (Cᵀ *ᵥ x - b) := by rfl
@[simp, grind =] lemma lagrangianGI_zero_lam (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    lagrangianGI G a C b x 0 = qpObjGI G a x := by simp [lagrangianGI_def]
/-- The Lagrangian dual function
$\psi(\lambda) = -\tfrac{1}{2}(a + C\lambda)^\top G^{-1}(a + C\lambda) + b^\top \lambda$. -/
noncomputable def dualObjGI (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (lam : Fin m → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((a + C *ᵥ lam) ⬝ᵥ (G⁻¹ *ᵥ (a + C *ᵥ lam))) + b ⬝ᵥ lam
lemma dualObjGI_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (lam : Fin m → ℝ) : dualObjGI G a b C lam =
      -(1 / 2 : ℝ) * ((a + C *ᵥ lam) ⬝ᵥ (G⁻¹ *ᵥ (a + C *ᵥ lam))) + b ⬝ᵥ lam := by rfl
@[simp, grind =] lemma dualObjGI_zero (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) :
    dualObjGI G a b C 0 = -(1 / 2 : ℝ) * (a ⬝ᵥ (G⁻¹ *ᵥ a)) := by simp [dualObjGI_def]

section DualAPI
variable {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
  {act : Fin k → Fin m} {b : Fin m → ℝ} {x xStar xtilde : Fin n → ℝ} {u : Fin k → ℝ}
  {lam : Fin m → ℝ}

private lemma lagrangianGI_eq_qpObjGI_add (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    lagrangianGI G a C b x lam = qpObjGI G (a + C *ᵥ lam) x + b ⬝ᵥ lam := by
  rw [lagrangianGI_def, qpObjGI_def, qpObjGI_def, dotProduct_sub, add_dotProduct,
    mulVec_dotProduct_eq_dotProduct_transpose, dotProduct_comm lam b]; ring
/-- The Lagrangian attains the dual value `dualObjGI G a b C lam` at
$x(\lambda) = G^{-1}(a + C\lambda)$. -/
theorem lagrangianGI_minimizer_eq_dualObjGI (hG : G.PosDef) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (lam : Fin m → ℝ) :
    lagrangianGI G a C b (G⁻¹ *ᵥ (a + C *ᵥ lam)) lam = dualObjGI G a b C lam := by
  rw [lagrangianGI_eq_qpObjGI_add, ← unconstrainedMinGI_def,
    qpObjGI_unconstrainedMinGI hG (a + C *ᵥ lam), unconstrainedMinGI_def, dualObjGI_def]
/-- For positive definite `G`, `dualObjGI G a b C lam` is a global lower bound on
`lagrangianGI G a C b x lam` for all `x`. -/
theorem dualObjGI_le_lagrangianGI (hG : G.PosDef) (a : Fin n → ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    dualObjGI G a b C lam ≤ lagrangianGI G a C b x lam := by
  rw [← lagrangianGI_minimizer_eq_dualObjGI hG a C b lam,
    lagrangianGI_eq_qpObjGI_add, lagrangianGI_eq_qpObjGI_add, ← unconstrainedMinGI_def,
    unconstrainedMinGI_eq_qpUnconstrainedMin, qpObjGI_eq_qpObj, qpObjGI_eq_qpObj]
  linarith [Optimization.qpObj_qpUnconstrainedMin_le hG (-(a + C *ᵥ lam)) x]
/-- For positive definite `G`, `dualObjGI G a b C lam` is the infimum (`IsGLB`) of
`Set.range (fun x ↦ lagrangianGI G a C b x lam)`. -/
theorem isGLB_lagrangianGI_dualObjGI (hG : G.PosDef) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (lam : Fin m → ℝ) :
    IsGLB (Set.range fun x ↦ lagrangianGI G a C b x lam) (dualObjGI G a b C lam) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact dualObjGI_le_lagrangianGI hG a C b x lam
  · intro y hy; rw [← lagrangianGI_minimizer_eq_dualObjGI hG a C b lam]
    exact hy ⟨G⁻¹ *ᵥ (a + C *ᵥ lam), rfl⟩
/-- The dual feasible cone `{lam : Fin m → ℝ | IsDualFeasibleGI mEq lam}` is convex. -/
theorem convex_dualFeasibleSetGI (mEq : ℕ) (m : ℕ) :
    Convex ℝ {lam : Fin m → ℝ | IsDualFeasibleGI mEq lam} := by
  intro lam₁ h₁ lam₂ h₂ t₁ t₂ ht₁ ht₂ _ i hi
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  change 0 ≤ t₁ * lam₁ i + t₂ * lam₂ i
  exact add_nonneg (mul_nonneg ht₁ (h₁ i hi)) (mul_nonneg ht₂ (h₂ i hi))
/-- **Proposition `prop:dual` (dual concavity)**: for positive definite `G`, `dualObjGI G a b C`
is concave on `Set.univ`. -/
theorem concaveOn_dualObjGI (hG : G.PosDef) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) : ConcaveOn ℝ Set.univ (dualObjGI G a b C) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have ht₂' : t₂ = 1 - t₁ := by linarith
  subst ht₂'
  have hsymm : (G⁻¹).IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.inv.isHermitian
  have hquad : ∀ u v : Fin n → ℝ,
      ((t₁ • u + (1 - t₁) • v) ⬝ᵥ (G⁻¹ *ᵥ (t₁ • u + (1 - t₁) • v))) =
        t₁ * (u ⬝ᵥ (G⁻¹ *ᵥ u)) + (1 - t₁) * (v ⬝ᵥ (G⁻¹ *ᵥ v)) -
          t₁ * (1 - t₁) * ((u - v) ⬝ᵥ (G⁻¹ *ᵥ (u - v))) := fun u v ↦ by
    have hcomm : v ⬝ᵥ (G⁻¹ *ᵥ u) = u ⬝ᵥ (G⁻¹ *ᵥ v) := by
      rw [dotProduct_comm v, dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    simp only [add_dotProduct, mulVec_add, dotProduct_add, smul_dotProduct, mulVec_smul,
      dotProduct_smul, sub_dotProduct, mulVec_sub, dotProduct_sub, smul_eq_mul, hcomm]
    ring
  have hvec : a + C *ᵥ (t₁ • lam₁ + (1 - t₁) • lam₂) =
      t₁ • (a + C *ᵥ lam₁) + (1 - t₁) • (a + C *ᵥ lam₂) := by
    ext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_add, mulVec_smul]
    ring
  have hlin : b ⬝ᵥ (t₁ • lam₁ + (1 - t₁) • lam₂) =
      t₁ * (b ⬝ᵥ lam₁) + (1 - t₁) * (b ⬝ᵥ lam₂) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]; simp only [smul_eq_mul]
  have hdiff : 0 ≤ (C *ᵥ (lam₁ - lam₂)) ⬝ᵥ (G⁻¹ *ᵥ (C *ᵥ (lam₁ - lam₂))) := by
    simpa using hG.inv.posSemidef.dotProduct_mulVec_nonneg (C *ᵥ (lam₁ - lam₂))
  have hsub : (a + C *ᵥ lam₁) - (a + C *ᵥ lam₂) = C *ᵥ (lam₁ - lam₂) := by
    rw [mulVec_sub]; abel
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * t₁ * (1 - t₁) *
      (((a + C *ᵥ lam₁) - (a + C *ᵥ lam₂)) ⬝ᵥ
        (G⁻¹ *ᵥ ((a + C *ᵥ lam₁) - (a + C *ᵥ lam₂)))) := by
    rw [hsub]; positivity
  simp only [dualObjGI_def, smul_eq_mul, hvec, hquad, hlin]
  linarith
/-- Concavity of `dualObjGI G a b C` restricted to the dual feasible cone
`{lam | IsDualFeasibleGI mEq lam}` (`prop:dual`). -/
theorem concaveOn_dualObjGI_dualFeasible (hG : G.PosDef) (mEq : ℕ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) (C : Matrix (Fin n) (Fin m) ℝ) :
    ConcaveOn ℝ {lam : Fin m → ℝ | IsDualFeasibleGI mEq lam} (dualObjGI G a b C) :=
  (concaveOn_dualObjGI hG a b C).subset (Set.subset_univ _) (convex_dualFeasibleSetGI mEq m)
/-- **Repaired primal-dual equality**: if `G` is positive definite, `(x, lam)` is stationary
(`IsStationaryGI G a C x lam`), and complementarity `lam i * ((Cᵀ *ᵥ x) i - b i) = 0` holds for
every constraint `i : Fin m` (including equality indices `i < mEq`), then
`dualObjGI G a b C lam = qpObjGI G a x`. -/
theorem dualObjGI_eq_qpObjGI_of_stationary_and_comp (hG : G.PosDef)
    (hstat : IsStationaryGI G a C x lam)
    (hcomp : ∀ i : Fin m, lam i * ((Cᵀ *ᵥ x) i - b i) = 0) :
    dualObjGI G a b C lam = qpObjGI G a x := by
  have hGx : a + C *ᵥ lam = G *ᵥ x :=
    (eq_add_of_sub_eq' (show G *ᵥ x - a = C *ᵥ lam from hstat)).symm
  have hx : G⁻¹ *ᵥ (a + C *ᵥ lam) = x := by rw [hGx, inv_mulVec_cancel_left hG]
  have hzero : lam ⬝ᵥ (Cᵀ *ᵥ x - b) = 0 := Finset.sum_eq_zero fun i _ ↦ hcomp i
  rw [← lagrangianGI_minimizer_eq_dualObjGI hG a C b lam, hx, lagrangianGI_def, hzero, sub_zero]
/-- Along any working-set subproblem solution `(x, u)`, the dual objective at the zero-extended
multipliers equals the primal objective `qpObjGI G a x`. -/
theorem dualObjGI_eq_qpObjGI_of_isSubproblemSol (hG : G.PosDef)
    (hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u) :
    dualObjGI G a b C (extendMultipliers act u) = qpObjGI G a x :=
  dualObjGI_eq_qpObjGI_of_stationary_and_comp hG
    (isStationaryGI_of_isSubproblemSol hsol) (forall_compSlack_of_isSubproblemSol hsol)
/-- **Weak duality**: if `G` is positive definite, `lam` is dual feasible, and `x` is primal
feasible, then `dualObjGI G a b C lam ≤ qpObjGI G a x`. -/
theorem dualObjGI_le_qpObjGI_of_feasible (hG : G.PosDef) (hlam : IsDualFeasibleGI mEq lam)
    (hx : IsFeasibleGI mEq C b x) : dualObjGI G a b C lam ≤ qpObjGI G a x := by
  have hlag := dualObjGI_le_lagrangianGI hG a C b x lam
  have hpen : 0 ≤ lam ⬝ᵥ (Cᵀ *ᵥ x - b) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    by_cases hi : (i : ℕ) < mEq
    · rw [hx.eq_of_lt hi, sub_self, mul_zero]
    · exact mul_nonneg (hlam i (Nat.le_of_not_lt hi))
        (sub_nonneg.mpr (hx.le_of_ge (Nat.le_of_not_lt hi)))
  rw [lagrangianGI_def] at hlag; linarith
/-- **Weak-duality sandwich**: for any dual-feasible `lam`, optimal `xStar`, and primal-feasible
`xtilde`, $\psi(\lambda) \le f(x^\star) \le f(\tilde{x})$. -/
theorem weak_duality_sandwich (hG : G.PosDef) (hlam : IsDualFeasibleGI mEq lam)
    (hopt : IsOptimalGI G a mEq C b xStar) (hfeas : IsFeasibleGI mEq C b xtilde) :
    dualObjGI G a b C lam ≤ qpObjGI G a xStar ∧ qpObjGI G a xStar ≤ qpObjGI G a xtilde :=
  ⟨dualObjGI_le_qpObjGI_of_feasible hG hlam hopt.feasible, hopt.le_of_feasible hfeas⟩
end DualAPI

/-- **Equality-complementarity counterexample (Proposition 2.3)**: with
$n = 1, m = 1, m_{\mathrm{eq}} = 1$, $G = I_1$, $a = 0$, $C = I_1$, $b = 1$, $x = 2$, and
$\lambda = 2$, we have $G \succ 0$, $C$ injective, nonempty feasible set, stationarity
$Gx - a = C\lambda$, and inequality complementarity `IsCompSlackGI 1 C b x lam` (vacuous since
all indices have $i < m_{\mathrm{eq}}$), yet $\psi(\lambda) = 0 \ne 2 = f(x)$. This witnesses
that equality-constraint complementarity is needed for the identity $\psi(\lambda) = f(x)$ in
Proposition 2.3. -/
theorem errata_propDual_equality_counterexample :
    ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin 1 → ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ)
      (b x lam : Fin 1 → ℝ), G.PosDef ∧ Function.Injective C.mulVec ∧
      (feasibleSetGI 1 C b).Nonempty ∧ IsStationaryGI G a C x lam ∧
      IsCompSlackGI 1 C b x lam ∧ dualObjGI G a b C lam ≠ qpObjGI G a x := by
  refine ⟨1, 0, 1, (fun _ ↦ 1), (fun _ ↦ 2), (fun _ ↦ 2), Matrix.PosDef.one, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv; simpa [one_mulVec] using huv
  · exact ⟨fun _ ↦ 1, fun _ _ ↦ by simp, fun _ hi ↦ by omega⟩
  · rw [isStationaryGI_iff]; ext i; simp
  · intro _ hi; omega
  · have hinv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := inv_one
    simp only [dualObjGI_def, qpObjGI_def, hinv, one_mulVec, zero_add, dotProduct,
      Fin.sum_univ_one, Pi.zero_apply]
    norm_num
end DualFunction

end Papers.arxiv_2608_30933

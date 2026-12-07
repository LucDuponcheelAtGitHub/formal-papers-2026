module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Suhan Zhong, Jinling Zhou, Jiawang Nie, and Xindong Tang, "Sparse Copositive Polynomial
Optimization", arXiv:2604.00180 (v1), https://arxiv.org/abs/2604.00180. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.SumOfSquares.CopSOSConvex
public import PaperLib.Optimization.Conic.SparseMoments.Cliques

/-!
# Sparse Copositive Polynomial Optimization: Problem Setup, Sparse Qmod, and Moment–SOS Hierarchy

Formalizes Sections 1, 2.1, 2.2, and 3 (through weak duality) of Zhong–Zhou–Nie–Tang,
*Sparse Copositive Polynomial Optimization* (`arXiv:2604.00180v1`): clique covers, sparse
copositive optimization problems and conic reformulation, sparse orthant quadratic modules
(`\mathrm{Qmod}[x]_{spa, 2k}`) with degree-exactness, sparse truncated multi-sequences and moment/
localizing matrices, and sparse Moment–SOS relaxations with weak duality.

## Main declarations

- `Papers.arxiv_2604_00180.IsCliqueCover`, `Papers.arxiv_2604_00180.nonempty_of_isCliqueCover`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem`, `Papers.arxiv_2604_00180.liftPoly`,
  `Papers.arxiv_2604_00180.restrictVec`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.objective`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.initOrder`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsFeasible`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.feasibleSet`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsStrictlyFeasible`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.optVal`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.optRealVal`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsMinimizer`,
  `Papers.arxiv_2604_00180.conicPolySet`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.conic_reformulation`.
- `Papers.arxiv_2604_00180.IsSparseQMod`,
  `Papers.arxiv_2604_00180.isSparseQMod_of_totalDegree_le`.
- `Papers.arxiv_2604_00180.sparseIndexSet`, `Papers.arxiv_2604_00180.SparseTms`,
  `Papers.arxiv_2604_00180.zeroSparseIndex`, `Papers.arxiv_2604_00180.embedIndex`,
  `Papers.arxiv_2604_00180.subTms`, `Papers.arxiv_2604_00180.subRiesz`,
  `Papers.arxiv_2604_00180.truncTms`, `Papers.arxiv_2604_00180.projVec`,
  `Papers.arxiv_2604_00180.momentMat`, `Papers.arxiv_2604_00180.localizingCoordMat`,
  `Papers.arxiv_2604_00180.globalRiesz`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.evalTms`,
  `Papers.arxiv_2604_00180.evalTms_truncTms_eq`,
  `Papers.arxiv_2604_00180.pointEvalSparseTms`.
- `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsMomentFeasible`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsMomentFeasible.truncTms`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.momentOptVal`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsMomentMinimizer`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.lagrangePoly`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsSOSFeasible`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.sosOptVal`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsSOSMaximizer`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsSOSTight`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsMomentTight`,
  `Papers.arxiv_2604_00180.SparseCopositiveProblem.IsHierarchyTight`,
  `Papers.arxiv_2604_00180.sosFeasible_le_evalTms`,
  `Papers.arxiv_2604_00180.sosOptVal_le_momentOptVal`,
  `Papers.arxiv_2604_00180.pointEvalSparseTms_isMomentFeasible`,
  `Papers.arxiv_2604_00180.momentOptVal_le_optVal`.

## Source correspondence

- Sec. 1 (Eqs. (1.1)–(1.4)):
  `IsCliqueCover`, `SparseCopositiveProblem`, `objective`, `IsFeasible`, `feasibleSet`, `optVal`,
  `conicPolySet`, `conic_reformulation`.
- Sec. 2.2 (`Qmod[x]_{spa, 2k}`, Eqs. (2.3)–(2.5)): `IsSparseQMod`,
  `isSparseQMod_of_totalDegree_le`, `subRiesz`, `truncTms`, `momentMat`, `localizingCoordMat`,
  `globalRiesz_nonneg_of_isSparseQMod`.
- Sec. 3 (Eqs. (3.1)–(3.5)): `initOrder`, `sparseIndexSet`, `SparseTms`, `projVec`, `lagrangePoly`,
  `IsMomentFeasible`, `momentOptVal`, `IsSOSFeasible`, `sosOptVal`, `IsSOSTight`,
  `IsMomentTight`, `IsHierarchyTight`, `sosFeasible_le_evalTms`, `sosOptVal_le_momentOptVal`,
  `pointEvalSparseTms_isMomentFeasible`, `momentOptVal_le_optVal`.
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2604_00180

/-! ### 1. Clique Covers, Problem Structure, Feasibility, and Conic Reformulation -/

section ProblemSetup

/-- `Δ : Fin m → Finset (Fin n)` is a *clique cover* if `Finset.univ.biUnion Δ = Finset.univ`
(equivalently, every `j : Fin n` lies in some `Δ i`). -/
abbrev IsCliqueCover {n m : ℕ} (Δ : Fin m → Finset (Fin n)) : Prop :=
  PaperLib.Optimization.SparseMoments.IsCliqueCover Δ

/-- Definitional formula for `Papers.arxiv_2604_00180.IsCliqueCover`. -/
theorem isCliqueCover_def {n m : ℕ} (Δ : Fin m → Finset (Fin n)) :
    IsCliqueCover Δ = (Finset.univ.biUnion Δ = Finset.univ) :=
  PaperLib.Optimization.SparseMoments.isCliqueCover_def Δ

@[grind =] theorem isCliqueCover_iff {n m : ℕ} {Δ : Fin m → Finset (Fin n)} :
    IsCliqueCover Δ ↔ ∀ j : Fin n, ∃ i : Fin m, j ∈ Δ i := by
  rw [IsCliqueCover, PaperLib.Optimization.SparseMoments.isCliqueCover_iff, Finset.ext_iff]
  simp [Finset.mem_biUnion]

/-- If `n ≠ 0` and `Δ` is a clique cover, then `Fin m` is nonempty. -/
theorem nonempty_of_isCliqueCover {n m : ℕ} [NeZero n] {Δ : Fin m → Finset (Fin n)}
    (hΔ : IsCliqueCover Δ) : Nonempty (Fin m) := let ⟨i, _⟩ := hΔ.exists_mem 0; ⟨i⟩

/-- Data of a sparse copositive polynomial optimization problem:
minimize `∑ i, f_i(x_{Δ_i})` subject to `A x = b`, `C x ≥ d`, and `x ≥ 0`. -/
@[ext]
structure SparseCopositiveProblem (n m m₁ m₂ : ℕ) where
  /-- Clique family `Δ : Fin m → Finset (Fin n)` specifying variable sparsity blocks. -/
  Δ : Fin m → Finset (Fin n)
  /-- Clique objective summands `f_i ∈ ℝ[x_{Δ_i}]`. -/
  f : (i : Fin m) → MvPolynomial (Δ i) ℝ
  /-- Equality constraint matrix `A ∈ ℝ^{m₁ × n}`. -/
  A : Matrix (Fin m₁) (Fin n) ℝ
  /-- Equality constraint right-hand side `b ∈ ℝ^{m₁}`. -/
  b : Fin m₁ → ℝ
  /-- Inequality constraint matrix `C ∈ ℝ^{m₂ × n}`. -/
  C : Matrix (Fin m₂) (Fin n) ℝ
  /-- Inequality constraint right-hand side `d ∈ ℝ^{m₂}`. -/
  d : Fin m₂ → ℝ

/-- Algebra embedding lifting `MvPolynomial Δ ℝ` into `MvPolynomial (Fin n) ℝ`. -/
noncomputable abbrev liftPoly {n : ℕ} (Δ : Finset (Fin n)) :
    MvPolynomial Δ ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  PaperLib.Optimization.SparseMoments.globalLiftPoly Δ

/-- Definitional formula for `Papers.arxiv_2604_00180.liftPoly`. -/
theorem liftPoly_def {n : ℕ} (Δ : Finset (Fin n)) :
    liftPoly Δ = MvPolynomial.rename Subtype.val :=
  PaperLib.Optimization.SparseMoments.globalLiftPoly_def Δ

/-- Image of variable `X j` under `liftPoly Δ`. -/
theorem liftPoly_X {n : ℕ} (Δ : Finset (Fin n)) (j : Δ) :
    liftPoly Δ (X j) = X j.1 :=
  PaperLib.Optimization.SparseMoments.globalLiftPoly_X Δ j

/-- `liftPoly Δ` fixes real constant polynomials `C r`. -/
theorem liftPoly_C {n : ℕ} (Δ : Finset (Fin n)) (r : ℝ) :
    liftPoly Δ (C r) = C r :=
  PaperLib.Optimization.SparseMoments.globalLiftPoly_C Δ r

/-- Image of a monomial under `liftPoly Δ`. -/
theorem liftPoly_monomial {n : ℕ} (Δ : Finset (Fin n)) (α : Δ →₀ ℕ) (r : ℝ) :
    liftPoly Δ (monomial α r) = monomial (α.mapDomain Subtype.val) r := by
  rw [liftPoly, PaperLib.Optimization.SparseMoments.globalLiftPoly_monomial,
    PaperLib.Optimization.SparseMoments.liftFinsupp_def]

/-- Restriction of `x : Fin n → ℝ` to the coordinates in `Δ : Finset (Fin n)`. -/
abbrev restrictVec {n : ℕ} (Δ : Finset (Fin n)) (x : Fin n → ℝ) : Δ → ℝ :=
  PaperLib.Optimization.SparseMoments.globalProj Δ x

/-- Definitional formula for `Papers.arxiv_2604_00180.restrictVec`. -/
theorem restrictVec_def {n : ℕ} (Δ : Finset (Fin n)) (x : Fin n → ℝ) :
    restrictVec Δ x = fun j ↦ x j.1 :=
  PaperLib.Optimization.SparseMoments.globalProj_def Δ x

@[grind =] theorem restrictVec_apply {n : ℕ} (Δ : Finset (Fin n)) (x : Fin n → ℝ) (j : Δ) :
    restrictVec Δ x j = x j.1 :=
  PaperLib.Optimization.SparseMoments.globalProj_apply Δ x j

@[simp] theorem eval_liftPoly {n : ℕ} (Δ : Finset (Fin n)) (x : Fin n → ℝ)
    (p : MvPolynomial Δ ℝ) : eval x (liftPoly Δ p) = eval (restrictVec Δ x) p :=
  PaperLib.Optimization.SparseMoments.eval_globalLiftPoly Δ x p

/-- The clique lifting homomorphism `liftPoly Δ` is injective. -/
theorem liftPoly_injective {n : ℕ} (Δ : Finset (Fin n)) : Function.Injective (liftPoly Δ) :=
  PaperLib.Optimization.SparseMoments.globalLiftPoly_injective Δ

private lemma degree_mapDomain {σ τ : Type*} (f : σ → τ) (α : σ →₀ ℕ) :
    (α.mapDomain f).degree = α.degree := by
  change (α.mapDomain f).sum (fun _ e ↦ e) = α.sum (fun _ e ↦ e)
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- `liftPoly Δ` preserves `totalDegree`. -/
theorem liftPoly_totalDegree {n : ℕ} (Δ : Finset (Fin n)) (p : MvPolynomial Δ ℝ) :
    (liftPoly Δ p).totalDegree = p.totalDegree :=
  PaperLib.Optimization.SparseMoments.totalDegree_globalLiftPoly Δ p

end ProblemSetup

namespace SparseCopositiveProblem

section CoreAPI

variable {n m m₁ m₂ : ℕ}

/-- The sparse polynomial objective `∑ i, liftPoly (P.Δ i) (P.f i)` of `P`. -/
noncomputable def objective (P : SparseCopositiveProblem n m m₁ m₂) : MvPolynomial (Fin n) ℝ :=
  ∑ i, liftPoly (P.Δ i) (P.f i)

/-- Definitional formula for `SparseCopositiveProblem.objective`. -/
theorem objective_def (P : SparseCopositiveProblem n m m₁ m₂) :
    P.objective = ∑ i, liftPoly (P.Δ i) (P.f i) := by rfl

@[simp] theorem eval_objective (P : SparseCopositiveProblem n m m₁ m₂) (x : Fin n → ℝ) :
    eval x P.objective = ∑ i, eval (restrictVec (P.Δ i) x) (P.f i) := by simp [objective_def]

/-- The initial relaxation order `k₀ = ⌈deg(f) / 2⌉` of `P`. -/
noncomputable def initOrder (P : SparseCopositiveProblem n m m₁ m₂) : ℕ :=
  polyHalfDegree P.objective

/-- Definitional formula for `SparseCopositiveProblem.initOrder`. -/
theorem initOrder_def (P : SparseCopositiveProblem n m m₁ m₂) :
    P.initOrder = polyHalfDegree P.objective := by rfl

/-- `P.objective.totalDegree ≤ 2 * P.initOrder`. -/
theorem objective_totalDegree_le_two_mul_initOrder (P : SparseCopositiveProblem n m m₁ m₂) :
    P.objective.totalDegree ≤ 2 * P.initOrder := totalDegree_le_two_mul_polyHalfDegree P.objective

/-- `P.initOrder ≤ k ↔ P.objective.totalDegree ≤ 2 * k`. -/
theorem initOrder_le_iff (P : SparseCopositiveProblem n m m₁ m₂) {k : ℕ} :
    P.initOrder ≤ k ↔ P.objective.totalDegree ≤ 2 * k := polyHalfDegree_le_iff

/-- Feasibility predicate `P.IsFeasible x`: `A x = b`, `C x ≥ d`, and `x ≥ 0`. -/
def IsFeasible (P : SparseCopositiveProblem n m m₁ m₂) (x : Fin n → ℝ) : Prop :=
  P.A *ᵥ x = P.b ∧ (∀ r, P.d r ≤ (P.C *ᵥ x) r) ∧ ∀ j, 0 ≤ x j

/-- Definitional formula for `SparseCopositiveProblem.IsFeasible`. -/
theorem isFeasible_def (P : SparseCopositiveProblem n m m₁ m₂) (x : Fin n → ℝ) :
    P.IsFeasible x = (P.A *ᵥ x = P.b ∧ (∀ r, P.d r ≤ (P.C *ᵥ x) r) ∧ ∀ j, 0 ≤ x j) := by rfl

@[grind =] theorem isFeasible_iff {P : SparseCopositiveProblem n m m₁ m₂} {x : Fin n → ℝ} :
    P.IsFeasible x ↔ P.A *ᵥ x = P.b ∧ (∀ r, P.d r ≤ (P.C *ᵥ x) r) ∧ ∀ j, 0 ≤ x j := Iff.rfl

/-- The feasible set `K = {x ∈ ℝⁿ | A x = b, C x ≥ d, x ≥ 0}` of `P`. -/
def feasibleSet (P : SparseCopositiveProblem n m m₁ m₂) : Set (Fin n → ℝ) := {x | P.IsFeasible x}

/-- Definitional formula for `SparseCopositiveProblem.feasibleSet`. -/
theorem feasibleSet_def (P : SparseCopositiveProblem n m m₁ m₂) :
    P.feasibleSet = {x | P.IsFeasible x} := by rfl

@[simp, grind =] theorem mem_feasibleSet_iff {P : SparseCopositiveProblem n m m₁ m₂}
    {x : Fin n → ℝ} : x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- The feasible set `P.feasibleSet` is convex. -/
theorem convex_feasibleSet (P : SparseCopositiveProblem n m m₁ m₂) : Convex ℝ P.feasibleSet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_feasibleSet_iff, isFeasible_iff] at hx hy ⊢
  refine ⟨?_, fun r ↦ ?_, fun j ↦ add_nonneg (mul_nonneg ha (hx.2.2 j)) (mul_nonneg hb (hy.2.2 j))⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx.1, hy.1]
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [← add_mul, hab, one_mul]
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc P.d r = a * P.d r + b * P.d r := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (P.C *ᵥ x) r + b * (P.C *ᵥ y) r :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 r) ha)
          (mul_le_mul_of_nonneg_left (hy.2.1 r) hb)

/-- Strict feasibility predicate: `A x = b`, `C x > d`, and `x > 0`. -/
def IsStrictlyFeasible (P : SparseCopositiveProblem n m m₁ m₂) (x : Fin n → ℝ) : Prop :=
  P.A *ᵥ x = P.b ∧ (∀ r, P.d r < (P.C *ᵥ x) r) ∧ ∀ j, 0 < x j

/-- Definitional formula for `SparseCopositiveProblem.IsStrictlyFeasible`. -/
theorem isStrictlyFeasible_def (P : SparseCopositiveProblem n m m₁ m₂) (x : Fin n → ℝ) :
    P.IsStrictlyFeasible x = (P.A *ᵥ x = P.b ∧ (∀ r, P.d r < (P.C *ᵥ x) r) ∧ ∀ j, 0 < x j) := by rfl

@[grind =] theorem isStrictlyFeasible_iff {P : SparseCopositiveProblem n m m₁ m₂}
    {x : Fin n → ℝ} :
    P.IsStrictlyFeasible x ↔ P.A *ᵥ x = P.b ∧ (∀ r, P.d r < (P.C *ᵥ x) r) ∧ ∀ j, 0 < x j := Iff.rfl

/-- Every strictly feasible point is feasible. -/
theorem IsStrictlyFeasible.isFeasible {P : SparseCopositiveProblem n m m₁ m₂} {x : Fin n → ℝ}
    (hx : P.IsStrictlyFeasible x) : P.IsFeasible x :=
  ⟨hx.1, fun r ↦ (hx.2.1 r).le, fun j ↦ (hx.2.2 j).le⟩

/-- The extended-real optimal value `f_min ∈ EReal` of `P`. -/
noncomputable def optVal (P : SparseCopositiveProblem n m m₁ m₂) : EReal :=
  sInf ((fun x ↦ ((eval x P.objective : ℝ) : EReal)) '' P.feasibleSet)

/-- Definitional formula for `SparseCopositiveProblem.optVal`. -/
theorem optVal_def (P : SparseCopositiveProblem n m m₁ m₂) :
    P.optVal = sInf ((fun x ↦ ((eval x P.objective : ℝ) : EReal)) '' P.feasibleSet) := by rfl

/-- The real-valued infimum `sInf ((fun x ↦ eval x P.objective) '' P.feasibleSet)` of `P`. -/
noncomputable def optRealVal (P : SparseCopositiveProblem n m m₁ m₂) : ℝ :=
  sInf ((fun x ↦ eval x P.objective) '' P.feasibleSet)

/-- Definitional formula for `SparseCopositiveProblem.optRealVal`. -/
theorem optRealVal_def (P : SparseCopositiveProblem n m m₁ m₂) :
    P.optRealVal = sInf ((fun x ↦ eval x P.objective) '' P.feasibleSet) := by rfl

/-- Global minimizer predicate for `P`. -/
def IsMinimizer (P : SparseCopositiveProblem n m m₁ m₂) (x : Fin n → ℝ) : Prop :=
  x ∈ P.feasibleSet ∧ ∀ z ∈ P.feasibleSet, eval x P.objective ≤ eval z P.objective

/-- Definitional formula for `SparseCopositiveProblem.IsMinimizer`. -/
theorem isMinimizer_def (P : SparseCopositiveProblem n m m₁ m₂) (x : Fin n → ℝ) :
    P.IsMinimizer x =
      (x ∈ P.feasibleSet ∧ ∀ z ∈ P.feasibleSet, eval x P.objective ≤ eval z P.objective) := by rfl

@[grind =] theorem isMinimizer_iff {P : SparseCopositiveProblem n m m₁ m₂} {x : Fin n → ℝ} :
    P.IsMinimizer x ↔
      x ∈ P.feasibleSet ∧ ∀ z ∈ P.feasibleSet, eval x P.objective ≤ eval z P.objective := Iff.rfl

/-- At a global minimizer `x`, `P.optVal = (eval x P.objective : EReal)`. -/
theorem IsMinimizer.optVal_eq {P : SparseCopositiveProblem n m m₁ m₂} {x : Fin n → ℝ}
    (hx : P.IsMinimizer x) : P.optVal = ((eval x P.objective : ℝ) : EReal) :=
  le_antisymm (sInf_le ⟨x, hx.1, rfl⟩)
    (le_sInf fun _ ⟨z, hz, hy⟩ ↦ hy ▸ EReal.coe_le_coe_iff.mpr (hx.2 z hz))

/-- At a global minimizer `x`, `P.optRealVal = eval x P.objective`. -/
theorem IsMinimizer.optRealVal_eq {P : SparseCopositiveProblem n m m₁ m₂} {x : Fin n → ℝ}
    (hx : P.IsMinimizer x) : P.optRealVal = eval x P.objective :=
  le_antisymm
    (csInf_le ⟨eval x P.objective, fun _ ⟨z, hz, hy⟩ ↦ hy ▸ hx.2 z hz⟩ ⟨x, hx.1, rfl⟩)
    (le_csInf ⟨_, ⟨x, hx.1, rfl⟩⟩ fun _ ⟨z, hz, hy⟩ ↦ hy ▸ hx.2 z hz)

end CoreAPI

end SparseCopositiveProblem

section OptValAndConic

variable {n m m₁ m₂ : ℕ}

/-- When `P.feasibleSet` is nonempty and bounded below, `P.optVal = (P.optRealVal : EReal)`. -/
theorem optVal_eq_coe_optRealVal_of_nonempty_of_bddBelow
    {P : SparseCopositiveProblem n m m₁ m₂} (hne : P.feasibleSet.Nonempty)
    (hbdd : BddBelow ((fun x ↦ eval x P.objective) '' P.feasibleSet)) :
    P.optVal = (P.optRealVal : EReal) := by
  cases hopt : P.optVal with
  | bot =>
    obtain ⟨lb, hlb⟩ := hbdd
    have hle : (lb : EReal) ≤ P.optVal :=
      le_sInf fun _ ⟨x, hx, hy⟩ ↦ hy ▸ EReal.coe_le_coe_iff.mpr (hlb ⟨x, hx, rfl⟩)
    rw [hopt] at hle; exact absurd hle (by simp)
  | top =>
    obtain ⟨x₀, hx₀⟩ := hne
    have hle : P.optVal ≤ ((eval x₀ P.objective : ℝ) : EReal) := sInf_le ⟨x₀, hx₀, rfl⟩
    rw [hopt] at hle; exact absurd hle (by simp)
  | coe r =>
    have h_le : r ≤ P.optRealVal := le_csInf ⟨_, ⟨hne.some, hne.some_mem, rfl⟩⟩
      fun _ ⟨z, hz, hy⟩ ↦ hy ▸ EReal.coe_le_coe_iff.mp (hopt ▸ sInf_le ⟨z, hz, rfl⟩)
    have h_ge : P.optRealVal ≤ r := EReal.coe_le_coe_iff.mp <| hopt ▸ le_sInf
      fun _ ⟨z, hz, hy⟩ ↦ hy ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨z, hz, rfl⟩)
    exact congrArg ((↑) : ℝ → EReal) (le_antisymm h_le h_ge)

/-- Every feasible point gives an upper bound on `P.optVal`. -/
theorem optVal_le_of_mem {P : SparseCopositiveProblem n m m₁ m₂} {x : Fin n → ℝ}
    (hx : x ∈ P.feasibleSet) : P.optVal ≤ ((eval x P.objective : ℝ) : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `P.optVal`. -/
theorem le_optVal_iff {P : SparseCopositiveProblem n m m₁ m₂} {γ : EReal} :
    γ ≤ P.optVal ↔ ∀ x ∈ P.feasibleSet, γ ≤ ((eval x P.objective : ℝ) : EReal) :=
  ⟨fun h _ hx ↦ h.trans (optVal_le_of_mem hx), fun h ↦ le_sInf fun _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- Real lower-bound characterization of `P.optVal`. -/
theorem coe_le_optVal_iff {P : SparseCopositiveProblem n m m₁ m₂} {γ : ℝ} :
    (γ : EReal) ≤ P.optVal ↔ ∀ x ∈ P.feasibleSet, γ ≤ eval x P.objective := by
  simp only [le_optVal_iff, EReal.coe_le_coe_iff]

/-- The cone `\mathscr{P}_d(K) = {q ∈ ℝ[x]_d | ∀ x ∈ K, 0 ≤ q(x)}`. -/
def conicPolySet {n : ℕ} (K : Set (Fin n → ℝ)) (d : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  {q | q.totalDegree ≤ d ∧ ∀ x ∈ K, 0 ≤ eval x q}

/-- Definitional formula for `Papers.arxiv_2604_00180.conicPolySet`. -/
theorem conicPolySet_def {n : ℕ} (K : Set (Fin n → ℝ)) (d : ℕ) :
    conicPolySet K d = {q | q.totalDegree ≤ d ∧ ∀ x ∈ K, 0 ≤ eval x q} := by rfl

@[grind =] theorem mem_conicPolySet_iff {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {q : MvPolynomial (Fin n) ℝ} :
    q ∈ conicPolySet K d ↔ q.totalDegree ≤ d ∧ ∀ x ∈ K, 0 ≤ eval x q := Iff.rfl

/-- `conicPolySet K d` is a convex cone in `MvPolynomial (Fin n) ℝ`. -/
theorem convex_conicPolySet {n : ℕ} (K : Set (Fin n → ℝ)) (d : ℕ) :
    Convex ℝ (conicPolySet K d) := by
  intro p hp q hq a b ha hb _; simp only [mem_conicPolySet_iff] at hp hq ⊢
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_smul_le a p).trans hp.1)
    ((totalDegree_smul_le b q).trans hq.1)), fun x hx ↦ ?_⟩
  simp only [map_add, smul_eq_C_mul, map_mul, eval_C]
  exact add_nonneg (mul_nonneg ha (hp.2 x hx)) (mul_nonneg hb (hq.2 x hx))

/-- Monotonicity of `conicPolySet K d` in the degree bound `d`. -/
theorem conicPolySet_mono {n : ℕ} {K : Set (Fin n → ℝ)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    conicPolySet K d₁ ⊆ conicPolySet K d₂ := fun _ hq ↦ ⟨hq.1.trans hd, hq.2⟩

private lemma totalDegree_sub_C_le (p : MvPolynomial (Fin n) ℝ) (γ : ℝ) :
    (p - C γ).totalDegree ≤ p.totalDegree := by
  rw [sub_eq_add_neg, show -(C γ : MvPolynomial (Fin n) ℝ) = (-1 : ℝ) • C γ by simp]
  exact (totalDegree_add _ _).trans
    (max_le le_rfl ((totalDegree_smul_le (-1 : ℝ) (C γ)).trans (by rw [totalDegree_C]; omega)))

private lemma mem_conic_set_iff (P : SparseCopositiveProblem n m m₁ m₂) (γ : ℝ) :
    P.objective - C γ ∈ conicPolySet P.feasibleSet P.objective.totalDegree ↔
      (γ : EReal) ≤ P.optVal := by
  simp only [mem_conicPolySet_iff, coe_le_optVal_iff, map_sub, eval_C, sub_nonneg]
  exact and_iff_right (totalDegree_sub_C_le P.objective γ)

/-- Conic reformulation of `P` in `EReal`:
`P.optVal = sSup { (γ : EReal) | P.objective - C γ ∈ conicPolySet P.feasibleSet d }`. -/
theorem SparseCopositiveProblem.conic_reformulation (P : SparseCopositiveProblem n m m₁ m₂) :
    P.optVal = sSup ((fun γ : ℝ ↦ (γ : EReal)) ''
      {γ : ℝ | P.objective - MvPolynomial.C γ ∈
        conicPolySet P.feasibleSet P.objective.totalDegree}) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨γ, hγ, h⟩ ↦ h ▸ (mem_conic_set_iff P γ).mp hγ)
  cases hopt : P.optVal with
  | bot => exact bot_le
  | coe r => exact le_sSup ⟨r, (mem_conic_set_iff P r).mpr hopt.ge, rfl⟩
  | top =>
    have htop : ∀ a : EReal, (∀ γ : ℝ, (γ : EReal) ≤ a) → ⊤ ≤ a := fun a ha ↦ by
      cases a with
      | bot => exact absurd (ha 0) (by simp)
      | coe r => exact absurd (EReal.coe_le_coe_iff.mp (ha (r + 1))) (by linarith)
      | top => exact le_rfl
    exact htop _ fun γ ↦ le_sSup ⟨γ, (mem_conic_set_iff P γ).mpr (hopt ▸ le_top), rfl⟩

/-- Real conic reformulation when `P.feasibleSet` is nonempty and bounded below. -/
theorem SparseCopositiveProblem.optRealVal_eq_sSup_conic (P : SparseCopositiveProblem n m m₁ m₂)
    (hne : P.feasibleSet.Nonempty)
    (hbdd : BddBelow ((fun x ↦ eval x P.objective) '' P.feasibleSet)) :
    P.optRealVal = sSup {γ : ℝ | P.objective - MvPolynomial.C γ ∈
      conicPolySet P.feasibleSet P.objective.totalDegree} := by
  have hmem : ∀ γ : ℝ, γ ∈ {γ : ℝ | P.objective - MvPolynomial.C γ ∈
      conicPolySet P.feasibleSet P.objective.totalDegree} ↔ γ ≤ P.optRealVal := fun γ ↦ by
    rw [Set.mem_ofPred_eq, mem_conic_set_iff, optVal_eq_coe_optRealVal_of_nonempty_of_bddBelow
      hne hbdd, EReal.coe_le_coe_iff]
  exact le_antisymm
    (le_csSup ⟨P.optRealVal, fun γ hγ ↦ (hmem γ).mp hγ⟩ ((hmem P.optRealVal).mpr le_rfl))
    (csSup_le ⟨P.optRealVal, (hmem P.optRealVal).mpr le_rfl⟩ fun γ hγ ↦ (hmem γ).mp hγ)

end OptValAndConic

/-! ### 2. Sparse Orthant Quadratic Modules (`\mathrm{Qmod}[x]_{spa, 2k}`) -/

section SparseQMod

variable {n m : ℕ}

/-- The order-`k` sparse orthant quadratic module `\mathrm{Qmod}[x]_{spa, 2k}`:
`p = ∑ i, liftPoly (Δ i) (q i)` with each `q i ∈ \mathrm{Qmod}_{Δ_i}[x_{Δ_i}]_{2k}`. -/
def IsSparseQMod (Δ : Fin m → Finset (Fin n)) (k : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ q : (i : Fin m) → MvPolynomial (Δ i) ℝ,
    (∀ i, IsNonnegOrthantQMod k (q i)) ∧ p = ∑ i, liftPoly (Δ i) (q i)

/-- Definitional formula for `Papers.arxiv_2604_00180.IsSparseQMod`. -/
theorem isSparseQMod_def (Δ : Fin m → Finset (Fin n)) (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    IsSparseQMod Δ k p = (∃ q : (i : Fin m) → MvPolynomial (Δ i) ℝ,
      (∀ i, IsNonnegOrthantQMod k (q i)) ∧ p = ∑ i, liftPoly (Δ i) (q i)) := by rfl

@[grind =] theorem isSparseQMod_iff {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} : IsSparseQMod Δ k p ↔ ∃ q : (i : Fin m) → MvPolynomial (Δ i) ℝ,
      (∀ i, IsNonnegOrthantQMod k (q i)) ∧ p = ∑ i, liftPoly (Δ i) (q i) := Iff.rfl

/-- Zero belongs to `IsSparseQMod Δ k` for every `k : ℕ`. -/
theorem isSparseQMod_zero (Δ : Fin m → Finset (Fin n)) (k : ℕ) : IsSparseQMod Δ k 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ isNonnegOrthantQMod_zero k, by simp⟩

/-- Lifting a polynomial in `IsNonnegOrthantQMod k` from `Δ i` stays in `IsSparseQMod Δ k`. -/
theorem isSparseQMod_of_liftPoly (Δ : Fin m → Finset (Fin n)) {k : ℕ} (i : Fin m)
    {q : MvPolynomial (Δ i) ℝ} (hq : IsNonnegOrthantQMod k q) :
    IsSparseQMod Δ k (liftPoly (Δ i) q) := by
  classical
  refine ⟨fun j ↦ if h : j = i then h ▸ q else 0, fun j ↦ ?_, ?_⟩
  · dsimp only; split_ifs with h
    · subst h; exact hq
    · exact isNonnegOrthantQMod_zero k
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `IsSparseQMod Δ k` is closed under addition. -/
theorem IsSparseQMod.add {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    {p₁ p₂ : MvPolynomial (Fin n) ℝ} (hp₁ : IsSparseQMod Δ k p₁) (hp₂ : IsSparseQMod Δ k p₂) :
    IsSparseQMod Δ k (p₁ + p₂) := by
  obtain ⟨q₁, hq₁, rfl⟩ := hp₁; obtain ⟨q₂, hq₂, rfl⟩ := hp₂
  exact ⟨fun i ↦ q₁ i + q₂ i, fun i ↦ (hq₁ i).add (hq₂ i),
    by simp only [map_add, Finset.sum_add_distrib]⟩

/-- `IsSparseQMod Δ k` is closed under nonnegative real scalar multiplication. -/
theorem IsSparseQMod.smul {Δ : Fin m → Finset (Fin n)} {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSparseQMod Δ k p) : IsSparseQMod Δ k (c • p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨fun i ↦ c • q i, fun i ↦ (hq i).smul hc, by simp only [Finset.smul_sum, map_smul]⟩

/-- Finite sums of elements in `IsSparseQMod Δ k` stay in `IsSparseQMod Δ k`. -/
theorem IsSparseQMod.sum {κ : Type*} {Δ : Fin m → Finset (Fin n)} {k : ℕ} {u : Finset κ}
    {f : κ → MvPolynomial (Fin n) ℝ} (hf : ∀ a ∈ u, IsSparseQMod Δ k (f a)) :
    IsSparseQMod Δ k (∑ a ∈ u, f a) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSparseQMod_zero Δ k
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- `IsSparseQMod Δ k` is a convex cone. -/
theorem convex_setOf_isSparseQMod (Δ : Fin m → Finset (Fin n)) (k : ℕ) :
    Convex ℝ {p : MvPolynomial (Fin n) ℝ | IsSparseQMod Δ k p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

/-- Monotonicity of `IsSparseQMod Δ k` in the half-degree `k`. -/
theorem IsSparseQMod.mono {Δ : Fin m → Finset (Fin n)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSparseQMod Δ k₁ p) : IsSparseQMod Δ k₂ p := by
  obtain ⟨q, hq, rfl⟩ := hp; exact ⟨q, fun i ↦ (hq i).mono hk, rfl⟩

/-- Every polynomial in `IsSparseQMod Δ k` has total degree at most `2 * k`. -/
theorem IsSparseQMod.totalDegree_le {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSparseQMod Δ k p) : p.totalDegree ≤ 2 * k := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact totalDegree_finsetSum_le fun i _ ↦ by rw [liftPoly_totalDegree]; exact (hq i).totalDegree_le

/-- Every polynomial in `IsSparseQMod Δ k` is nonnegative on the nonnegative orthant. -/
theorem IsSparseQMod.eval_nonneg {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSparseQMod Δ k p) {x : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval x p := by
  obtain ⟨q, hq, rfl⟩ := hp; rw [map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [eval_liftPoly]; exact (hq i).eval_nonneg fun j ↦ by rw [restrictVec_apply]; exact hx j.1

private lemma isSumSq_liftPoly {Δ : Finset (Fin n)} {p : MvPolynomial Δ ℝ} (hp : IsSumSq p) :
    IsSumSq (liftPoly Δ p) := by
  induction hp with
  | zero => simp [IsSumSq.zero]
  | @sq_add a b _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add _ ih

/-- **Sparse Degree-Exactness**: if `IsSparseQMod Δ k p` and `p.totalDegree ≤ 2 * d`, then
`IsSparseQMod Δ d p`. -/
theorem isSparseQMod_of_totalDegree_le {Δ : Fin m → Finset (Fin n)} {k d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : IsSparseQMod Δ k p) (hdeg : p.totalDegree ≤ 2 * d) :
    IsSparseQMod Δ d p := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hdecomp : ∀ i : Fin m, ∃ (s₀ : MvPolynomial (Δ i) ℝ)
      (s : Δ i → MvPolynomial (Δ i) ℝ), IsSumSq s₀ ∧ (∀ j, IsSumSq (s j)) ∧
      q i = s₀ + ∑ j, X j * s j := fun i ↦ by
    obtain ⟨s₀, s, hs₀, hs, hqi⟩ := isNonnegOrthantQMod_iff.mp (hq i)
    refine ⟨s₀, s, hs₀.isSumSq, fun j ↦ ?_, hqi⟩
    rcases hs j with ⟨_, h⟩ | h; · exact h.isSumSq
    · simp [h, IsSumSq.zero]
  choose s₀ s hs₀ hs hq_eq using hdecomp
  have hp_sum : ∑ i, liftPoly (Δ i) (q i) = ∑ i : Fin m, liftPoly (Δ i) (s₀ i) +
      ∑ idx : (i : Fin m) × Δ i, X idx.2.1 * liftPoly (Δ idx.1) (s idx.1 idx.2) := by
    simp_rw [hq_eq, map_add, map_sum, Finset.sum_add_distrib]; congr 1; rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, liftPoly_X]
  obtain ⟨hdeg₀, hdeg₁⟩ := totalDegree_le_of_eq_sum_isSumSq_add_X_mul
    (fun i ↦ isSumSq_liftPoly (hs₀ i)) (fun idx ↦ isSumSq_liftPoly (hs idx.1 idx.2)) hp_sum hdeg
  refine ⟨q, fun i ↦ ?_, rfl⟩
  have hqi_deg : (q i).totalDegree ≤ 2 * d := by
    rw [hq_eq i]
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun j _ ↦ ?_))
    · simpa only [liftPoly_totalDegree] using hdeg₀ i
    · have h1 := hdeg₁ ⟨i, j⟩; rwa [← liftPoly_X (Δ i) j, ← map_mul, liftPoly_totalDegree] at h1
  exact isNonnegOrthantQMod_of_totalDegree_le (hs₀ i) (hs i) (hq_eq i) hqi_deg

end SparseQMod

/-! ### 3. Sparse Truncated Multi-Sequences, Riesz Functionals, and Moment Matrices -/

section SparseTms

variable {n m : ℕ}

/-- The sparse exponent index set `\mathbb{U}_k = ⋃ i, \mathbb{N}_{2k}^{\Delta_i}` (plus `0`). -/
@[expose] def sparseIndexSet (Δ : Fin m → Finset (Fin n)) (k : ℕ) : Set (Fin n →₀ ℕ) :=
  {α | α.degree ≤ 2 * k ∧ (α = 0 ∨ ∃ i : Fin m, α.support ⊆ Δ i)}

/-- Definitional formula for `Papers.arxiv_2604_00180.sparseIndexSet`. -/
theorem sparseIndexSet_def (Δ : Fin m → Finset (Fin n)) (k : ℕ) :
    sparseIndexSet Δ k = {α | α.degree ≤ 2 * k ∧ (α = 0 ∨ ∃ i : Fin m, α.support ⊆ Δ i)} := by rfl

@[grind =] theorem mem_sparseIndexSet_iff {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    {α : Fin n →₀ ℕ} :
    α ∈ sparseIndexSet Δ k ↔ α.degree ≤ 2 * k ∧ (α = 0 ∨ ∃ i : Fin m, α.support ⊆ Δ i) := Iff.rfl

/-- Finiteness of `sparseIndexSet Δ k` for every `k : ℕ`. -/
noncomputable instance instFintypeSparseIndexSet (Δ : Fin m → Finset (Fin n)) (k : ℕ) :
    Fintype (sparseIndexSet Δ k) :=
  @Fintype.ofFinite _ ((Finsupp.finite_of_degree_le (2 * k)).subset
    fun _ h ↦ (mem_sparseIndexSet_iff.mp h).1).to_subtype

/-- Space `\mathbb{R}^{\mathbb{U}_k}` of sparse truncated multi-sequences of order `k`. -/
abbrev SparseTms (Δ : Fin m → Finset (Fin n)) (k : ℕ) := sparseIndexSet Δ k → ℝ

/-- The zeroth multi-index `0 ∈ sparseIndexSet Δ k`. -/
def zeroSparseIndex (Δ : Fin m → Finset (Fin n)) (k : ℕ) : sparseIndexSet Δ k :=
  ⟨0, by simp [mem_sparseIndexSet_iff]⟩

@[simp] theorem zeroSparseIndex_coe (Δ : Fin m → Finset (Fin n)) (k : ℕ) :
    (zeroSparseIndex Δ k).1 = 0 := by rfl

private lemma mapDomain_subtype_support_subset {Δ : Finset (Fin n)} (α : Δ →₀ ℕ) :
    (α.mapDomain Subtype.val).support ⊆ Δ := fun _ hj ↦
  let ⟨s, _, hs⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj); hs ▸ s.2

/-- Embed a clique exponent index `BoundedDegreeIndex (Δ i) (2 * k)` into `sparseIndexSet Δ k`. -/
noncomputable def embedIndex {Δ : Fin m → Finset (Fin n)} {k : ℕ} (i : Fin m)
    (α : BoundedDegreeIndex (Δ i) (2 * k)) : sparseIndexSet Δ k :=
  ⟨α.1.mapDomain Subtype.val, by
    rw [mem_sparseIndexSet_iff]; exact ⟨(degree_mapDomain Subtype.val α.1).symm ▸ α.2,
      Or.inr ⟨i, mapDomain_subtype_support_subset α.1⟩⟩⟩

@[simp] theorem embedIndex_coe {Δ : Fin m → Finset (Fin n)} {k : ℕ} (i : Fin m)
    (α : BoundedDegreeIndex (Δ i) (2 * k)) :
    (embedIndex i α).1 = α.1.mapDomain Subtype.val := by rfl

@[simp] theorem embedIndex_zero {Δ : Fin m → Finset (Fin n)} {k : ℕ} (i : Fin m) :
    embedIndex i (⟨0, by simp⟩ : BoundedDegreeIndex (Δ i) (2 * k)) = zeroSparseIndex Δ k := by
  ext; simp

/-- `embedIndex i` is injective for every clique `i : Fin m`. -/
theorem embedIndex_injective {Δ : Fin m → Finset (Fin n)} {k : ℕ} (i : Fin m) :
    Function.Injective (embedIndex (Δ := Δ) (k := k) i) := fun _ _ h ↦
  Subtype.ext (Finsupp.mapDomain_injective Subtype.val_injective (congrArg Subtype.val h))

/-- Restriction `y_{Δ_i}` of a sparse truncated multi-sequence `y` to clique `Δ i`. -/
noncomputable def subTms {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) (i : Fin m) :
    BoundedDegreeIndex (Δ i) (2 * k) → ℝ := fun α ↦ y (embedIndex i α)

/-- Definitional formula for `Papers.arxiv_2604_00180.subTms`. -/
theorem subTms_def {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) (i : Fin m) :
    subTms y i = fun α ↦ y (embedIndex i α) := by rfl

@[simp, grind =] theorem subTms_apply {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) (α : BoundedDegreeIndex (Δ i) (2 * k)) :
    subTms y i α = y (embedIndex i α) := by rfl

/-- Clique Riesz linear functional `\mathscr{R}_{y_{Δ_i}}` on `MvPolynomial (Δ i) ℝ`. -/
noncomputable def subRiesz {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) : MvPolynomial (Δ i) ℝ →ₗ[ℝ] ℝ :=
  truncatedRieszMap k (subTms y i)

/-- Definitional formula for `Papers.arxiv_2604_00180.subRiesz`. -/
theorem subRiesz_def {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) (i : Fin m) :
    subRiesz y i = truncatedRieszMap k (subTms y i) := by rfl

/-- Evaluation formula for `Papers.arxiv_2604_00180.subRiesz`. -/
theorem subRiesz_apply {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) (i : Fin m)
    (p : MvPolynomial (Δ i) ℝ) :
    subRiesz y i p = ∑ α : BoundedDegreeIndex (Δ i) (2 * k), p.coeff α.1 * subTms y i α := by
  rw [subRiesz_def, truncatedRieszMap_apply]

@[simp] theorem subRiesz_monomial {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k)
    (i : Fin m) (α : BoundedDegreeIndex (Δ i) (2 * k)) :
    subRiesz y i (monomial α.1 1) = y (embedIndex i α) := by
  rw [subRiesz_def, truncatedRieszMap_monomial, subTms_apply]

@[simp] theorem subRiesz_one {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k)
    (i : Fin m) : subRiesz y i 1 = y (zeroSparseIndex Δ k) := by
  rw [subRiesz_def, truncatedRieszMap_one, subTms_apply, embedIndex_zero]

/-- Evaluating `subRiesz y i` at a coordinate `X j` when `1 ≤ k`. -/
theorem subRiesz_X {Δ : Fin m → Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k) (y : SparseTms Δ k)
    (i : Fin m) (j : Δ i) : subRiesz y i (X j) = y ⟨Finsupp.single j.1 1, by
      rw [mem_sparseIndexSet_iff]
      refine ⟨by simp only [Finsupp.degree_single]; omega, Or.inr ⟨i, fun s hs ↦ ?_⟩⟩
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]; exact j.2⟩ := by
  rw [subRiesz_def, truncatedRieszMap_X hk, subTms_apply]; congr 1; ext; simp

/-- Degree-`2 * t` truncation `y|_{2t}` of a sparse truncated multi-sequence `y : SparseTms Δ k`. -/
def truncTms {Δ : Fin m → Finset (Fin n)} (t : ℕ) {k : ℕ} (htk : t ≤ k)
    (y : SparseTms Δ k) : SparseTms Δ t := fun α ↦ y ⟨α.1, mem_sparseIndexSet_iff.mpr
    ⟨(mem_sparseIndexSet_iff.mp α.2).1.trans (Nat.mul_le_mul_left 2 htk),
      (mem_sparseIndexSet_iff.mp α.2).2⟩⟩

/-- Definitional formula for `Papers.arxiv_2604_00180.truncTms`. -/
theorem truncTms_def {Δ : Fin m → Finset (Fin n)} (t : ℕ) {k : ℕ} (htk : t ≤ k)
    (y : SparseTms Δ k) : truncTms t htk y = fun α ↦ y ⟨α.1, mem_sparseIndexSet_iff.mpr
      ⟨(mem_sparseIndexSet_iff.mp α.2).1.trans (Nat.mul_le_mul_left 2 htk),
        (mem_sparseIndexSet_iff.mp α.2).2⟩⟩ := by rfl

@[simp, grind =] theorem truncTms_apply {Δ : Fin m → Finset (Fin n)} (t : ℕ) {k : ℕ}
    (htk : t ≤ k) (y : SparseTms Δ k) (α : sparseIndexSet Δ t) :
    truncTms t htk y α = y ⟨α.1, mem_sparseIndexSet_iff.mpr
      ⟨(mem_sparseIndexSet_iff.mp α.2).1.trans (Nat.mul_le_mul_left 2 htk),
        (mem_sparseIndexSet_iff.mp α.2).2⟩⟩ := by rfl

/-- Truncation preserves the zeroth moment `y (zeroSparseIndex Δ k)`. -/
theorem truncTms_zeroSparseIndex {Δ : Fin m → Finset (Fin n)} (t : ℕ) {k : ℕ}
    (htk : t ≤ k) (y : SparseTms Δ k) :
    truncTms t htk y (zeroSparseIndex Δ t) = y (zeroSparseIndex Δ k) := by rfl

private lemma poly_eq_sum_boundedDegreeIndex {σ : Type*} [Fintype σ] {d : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d) :
    p = ∑ α : BoundedDegreeIndex σ d, p.coeff α.1 • monomial α.1 (1 : ℝ) := by
  classical
  have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map
      ⟨Subtype.val, Subtype.val_injective⟩ := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  calc p = ∑ s ∈ p.support, monomial s (p.coeff s) := p.as_sum
    _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map
          ⟨Subtype.val, Subtype.val_injective⟩, monomial s (p.coeff s) :=
        Finset.sum_subset hsub fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : BoundedDegreeIndex σ d, p.coeff α.1 • monomial α.1 (1 : ℝ) := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [smul_monomial, smul_eq_mul, mul_one]; rfl

/-- On polynomials of degree `≤ 2 * t`, `subRiesz (truncTms t htk y) i` equals `subRiesz y i`. -/
theorem subRiesz_truncTms_eq {Δ : Fin m → Finset (Fin n)} {t k : ℕ} (htk : t ≤ k)
    (y : SparseTms Δ k) (i : Fin m) {p : MvPolynomial (Δ i) ℝ} (hp : p.totalDegree ≤ 2 * t) :
    subRiesz (truncTms t htk y) i p = subRiesz y i p := by
  conv_lhs => rw [poly_eq_sum_boundedDegreeIndex hp, map_sum]
  conv_rhs => rw [poly_eq_sum_boundedDegreeIndex hp, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; congr 1
  have hle : α.1.degree ≤ 2 * k := α.2.trans (Nat.mul_le_mul_left 2 htk)
  rw [subRiesz_monomial, truncTms_apply, show subRiesz y i (monomial α.1 1) =
    y (embedIndex i ⟨α.1, hle⟩) from subRiesz_monomial y i ⟨α.1, hle⟩]
  exact congrArg y (Subtype.ext rfl)

/-- The first-order moment projection `\pi(y) = (y_{e_1}, ..., y_{e_n})`. -/
noncomputable def projVec (Δ : Fin m → Finset (Fin n)) {k : ℕ} (y : SparseTms Δ k)
    (j : Fin n) : ℝ := by
  classical
  exact if h : Finsupp.single j 1 ∈ sparseIndexSet Δ k then y ⟨Finsupp.single j 1, h⟩ else 0

/-- Definitional formula for `Papers.arxiv_2604_00180.projVec`. -/
theorem projVec_def (Δ : Fin m → Finset (Fin n)) {k : ℕ} (y : SparseTms Δ k) (j : Fin n) :
    projVec Δ y j = by
      classical
      exact if h : Finsupp.single j 1 ∈ sparseIndexSet Δ k
        then y ⟨Finsupp.single j 1, h⟩ else 0 := by rfl

private lemma single_mem_sparseIndexSet_of_mem {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (hk : 1 ≤ k) {i : Fin m} {j : Fin n} (hj : j ∈ Δ i) :
    Finsupp.single j 1 ∈ sparseIndexSet Δ k := by
  rw [mem_sparseIndexSet_iff]
  refine ⟨by simp only [Finsupp.degree_single]; omega, Or.inr ⟨i, fun s hs ↦ ?_⟩⟩
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]

private lemma projVec_eq_of_mem {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k)
    {j : Fin n} (h : Finsupp.single j 1 ∈ sparseIndexSet Δ k) :
    projVec Δ y j = y ⟨Finsupp.single j 1, h⟩ := by
  classical
  rw [projVec_def]; exact dite_eq_left_of_eq_true (eq_true h)

/-- When `1 ≤ k` and `j ∈ Δ i`, `projVec Δ y j` equals `subRiesz y i (X ⟨j, hj⟩)`. -/
theorem projVec_eq_subRiesz_X {Δ : Fin m → Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (y : SparseTms Δ k) {i : Fin m} {j : Fin n} (hj : j ∈ Δ i) :
    projVec Δ y j = subRiesz y i (X ⟨j, hj⟩) := by
  rw [projVec_eq_of_mem y (single_mem_sparseIndexSet_of_mem hk hj), subRiesz_X hk]

/-- For `1 ≤ t ≤ k`, truncation preserves the first-order projection `projVec`. -/
theorem projVec_truncTms {Δ : Fin m → Finset (Fin n)} {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (y : SparseTms Δ k) : projVec Δ (truncTms t htk y) = projVec Δ y := by
  ext j; by_cases hj : ∃ i : Fin m, j ∈ Δ i
  · obtain ⟨i, hij⟩ := hj
    rw [projVec_eq_subRiesz_X ht _ hij, projVec_eq_subRiesz_X (ht.trans htk) _ hij]
    exact subRiesz_truncTms_eq htk y i (by simp only [totalDegree_X]; omega)
  · have hnot : ∀ {d : ℕ}, Finsupp.single j 1 ∉ sparseIndexSet Δ d := fun hmem ↦ by
      rcases (mem_sparseIndexSet_iff.mp hmem).2 with h0 | ⟨i, hi⟩
      · have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h0; simp at this
      · exact hj ⟨i, hi (by simp)⟩
    classical
    simp only [projVec_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- The order-`k` clique moment matrix `M_{\Delta_i}^{(k)}[y_{\Delta_i}]`. -/
noncomputable def momentMat {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) (i : Fin m) :
    Matrix (BoundedDegreeIndex (Δ i) k) (BoundedDegreeIndex (Δ i) k) ℝ :=
  momentMatrix k (subRiesz y i)

/-- Definitional formula for `Papers.arxiv_2604_00180.momentMat`. -/
theorem momentMat_def {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) (i : Fin m) :
    momentMat y i = momentMatrix k (subRiesz y i) := by rfl

@[simp, grind =] theorem momentMat_apply {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) (α β : BoundedDegreeIndex (Δ i) k) :
    momentMat y i α β = subRiesz y i (monomial (α.1 + β.1) 1) := by
  rw [momentMat_def, momentMatrix_apply]

/-- The `(k - 1)`-order coordinate localizing matrix `L_{x_j}^{\Delta_i, k}[y_{\Delta_i}]`. -/
noncomputable def localizingCoordMat {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) (j : Δ i) :
    Matrix (BoundedDegreeIndex (Δ i) (k - 1)) (BoundedDegreeIndex (Δ i) (k - 1)) ℝ :=
  localizingMatrix (k - 1) (X j) (subRiesz y i)

/-- Definitional formula for `Papers.arxiv_2604_00180.localizingCoordMat`. -/
theorem localizingCoordMat_def {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k)
    (i : Fin m) (j : Δ i) :
    localizingCoordMat y i j = localizingMatrix (k - 1) (X j) (subRiesz y i) := by rfl

@[simp, grind =] theorem localizingCoordMat_apply {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) (j : Δ i) (α β : BoundedDegreeIndex (Δ i) (k - 1)) :
    localizingCoordMat y i j α β = subRiesz y i (X j * monomial (α.1 + β.1) 1) := by
  rw [localizingCoordMat_def, localizingMatrix_apply]

/-- When `1 ≤ k`, `Δ` is a clique cover, and all localizing matrices are PSD, `projVec Δ y ≥ 0`. -/
theorem projVec_nonneg_of_posSemidef {Δ : Fin m → Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hΔ : IsCliqueCover Δ) {y : SparseTms Δ k}
    (hloc : ∀ (i : Fin m) (j : Δ i), (localizingCoordMat y i j).PosSemidef) :
    ∀ j : Fin n, 0 ≤ projVec Δ y j := fun j ↦ by
  obtain ⟨i, hj⟩ := hΔ.exists_mem j; rw [projVec_eq_subRiesz_X hk y hj]
  simpa only [mul_one] using
    posSemidef_localizingMatrix_iff.mp (hloc i ⟨j, hj⟩) 1 (isBoundedDegreeSOS_one (k - 1))

private lemma degree_add_bounded_le {σ : Type*} {d : ℕ} (α β : BoundedDegreeIndex σ d) :
    (α.1 + β.1).degree ≤ 2 * d := by
  rw [map_add]; have hα : α.1.degree ≤ d := α.2; have hβ : β.1.degree ≤ d := β.2; omega

/-- Moment matrix of a truncated sequence matches the corresponding sub-order moment matrix. -/
theorem momentMat_truncTms {Δ : Fin m → Finset (Fin n)} {t k : ℕ} (htk : t ≤ k)
    (y : SparseTms Δ k) (i : Fin m) :
    momentMat (truncTms t htk y) i = momentMatrix t (subRiesz y i) := by
  ext α β; rw [momentMat_apply, momentMatrix_apply]
  exact subRiesz_truncTms_eq htk y i
    ((totalDegree_monomial_le _ _).trans (degree_add_bounded_le α β))

/-- For `1 ≤ t ≤ k`, the localizing matrix of `truncTms t htk y` agrees with order `t - 1`. -/
theorem localizingCoordMat_truncTms {Δ : Fin m → Finset (Fin n)} {t k : ℕ} (ht : 1 ≤ t)
    (htk : t ≤ k) (y : SparseTms Δ k) (i : Fin m) (j : Δ i) :
    localizingCoordMat (truncTms t htk y) i j = localizingMatrix (t - 1) (X j) (subRiesz y i) := by
  ext α β; rw [localizingCoordMat_apply, localizingMatrix_apply]
  refine subRiesz_truncTms_eq htk y i ((totalDegree_mul _ _).trans ?_); rw [totalDegree_X]
  have hdeg := (totalDegree_monomial_le (α.1 + β.1) (1 : ℝ)).trans (degree_add_bounded_le α β)
  omega

/-- Global Riesz linear functional on `MvPolynomial (Fin n) ℝ` summing over `sparseIndexSet Δ k`. -/
noncomputable def globalRiesz {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ α : sparseIndexSet Δ k, p.coeff α.1 * y α
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_assoc]

/-- Definitional formula for `Papers.arxiv_2604_00180.globalRiesz`. -/
theorem globalRiesz_def {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k)
    (p : MvPolynomial (Fin n) ℝ) :
    globalRiesz y p = ∑ α : sparseIndexSet Δ k, p.coeff α.1 * y α := by rfl

/-- Evaluation formula for `Papers.arxiv_2604_00180.globalRiesz`. -/
theorem globalRiesz_apply {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k)
    (p : MvPolynomial (Fin n) ℝ) :
    globalRiesz y p = ∑ α : sparseIndexSet Δ k, p.coeff α.1 * y α := by rfl

@[simp] theorem globalRiesz_monomial {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k)
    (α : sparseIndexSet Δ k) : globalRiesz y (monomial α.1 1) = y α := by
  classical
  rw [globalRiesz_apply]
  trans ∑ β : sparseIndexSet Δ k, if α = β then y β else 0
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coeff_monomial]; by_cases h : α = β
    · subst h; simp
    · have hval : α.1 ≠ β.1 := fun heq ↦ h (Subtype.ext heq); simp [h, hval]
  · simp

@[simp] theorem globalRiesz_one {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) :
    globalRiesz y 1 = y (zeroSparseIndex Δ k) := by
  rw [show (1 : MvPolynomial (Fin n) ℝ) = monomial (0 : Fin n →₀ ℕ) 1 by simp]
  exact globalRiesz_monomial y (zeroSparseIndex Δ k)

/-- Evaluating `globalRiesz y` at a constant polynomial `C r`. -/
theorem globalRiesz_C {Δ : Fin m → Finset (Fin n)} {k : ℕ} (y : SparseTms Δ k) (r : ℝ) :
    globalRiesz y (C r) = r * y (zeroSparseIndex Δ k) := by
  rw [C_eq_smul_one, map_smul, globalRiesz_one, smul_eq_mul]

private lemma coeff_liftPoly_eq_zero_of_not_range {Δ : Finset (Fin n)} (p : MvPolynomial Δ ℝ)
    {β : Fin n →₀ ℕ} (hβ : ∀ s : Δ →₀ ℕ, β ≠ s.mapDomain Subtype.val) :
    (liftPoly Δ p).coeff β = 0 := by
  rw [p.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [liftPoly_monomial, coeff_monomial, ite_eq_right (fun h ↦ absurd h.symm (hβ s))]

private lemma support_liftPoly_exists {Δ : Finset (Fin n)} (p : MvPolynomial Δ ℝ)
    {β : Fin n →₀ ℕ} (hβ : β ∈ (liftPoly Δ p).support) :
    ∃ s : Δ →₀ ℕ, β = s.mapDomain Subtype.val := by
  by_contra h
  push Not at h
  exact mem_support_iff.mp hβ (coeff_liftPoly_eq_zero_of_not_range p h)

/-- For every `p : MvPolynomial (Δ i) ℝ`, `subRiesz y i p = globalRiesz y (liftPoly (Δ i) p)`. -/
theorem subRiesz_eq_globalRiesz_liftPoly {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (y : SparseTms Δ k) (i : Fin m) (p : MvPolynomial (Δ i) ℝ) :
    subRiesz y i p = globalRiesz y (liftPoly (Δ i) p) := by
  classical
  rw [subRiesz_apply, globalRiesz_apply]
  have hzero : ∀ β : sparseIndexSet Δ k,
      β ∉ (Finset.univ : Finset (BoundedDegreeIndex (Δ i) (2 * k))).image (embedIndex i) →
        (liftPoly (Δ i) p).coeff β.1 * y β = 0 := by
    intro β hβ
    suffices hcoeff : (liftPoly (Δ i) p).coeff β.1 = 0 by simp [hcoeff]
    by_contra hne
    obtain ⟨s, hs⟩ := support_liftPoly_exists p (mem_support_iff.mpr hne)
    have hs_deg : s.degree ≤ 2 * k := by
      have hbd := (mem_sparseIndexSet_iff.mp β.2).1
      rw [hs, degree_mapDomain] at hbd; exact hbd
    exact hβ (Finset.mem_image.mpr ⟨⟨s, hs_deg⟩, Finset.mem_univ _, Subtype.ext hs.symm⟩)
  rw [← Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset (BoundedDegreeIndex (Δ i) (2 * k))).image (embedIndex i)))
      (fun β _ hβ ↦ hzero β hβ),
    Finset.sum_image (fun _ _ _ _ h ↦ embedIndex_injective i h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [subTms_apply, embedIndex_coe, liftPoly_def,
    MvPolynomial.coeff_rename_mapDomain Subtype.val Subtype.val_injective]

/-- When `1 ≤ k` and `Δ` is a clique cover, `globalRiesz y (X j) = projVec Δ y j`. -/
theorem globalRiesz_X {Δ : Fin m → Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hΔ : IsCliqueCover Δ) (y : SparseTms Δ k) (j : Fin n) :
    globalRiesz y (X j) = projVec Δ y j := by
  obtain ⟨i, hj⟩ := hΔ.exists_mem j
  rw [projVec_eq_subRiesz_X hk y hj, subRiesz_eq_globalRiesz_liftPoly y i (X ⟨j, hj⟩), liftPoly_X]

/-- **Sparse Riesz–Lasserre Positivity**: if `p ∈ IsSparseQMod Δ k` and all clique moment and
coordinate localizing matrices are PSD, then `0 ≤ globalRiesz y p`. -/
theorem globalRiesz_nonneg_of_isSparseQMod {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} {y : SparseTms Δ k} (hp : IsSparseQMod Δ k p)
    (hM : ∀ i, (momentMat y i).PosSemidef)
    (hloc : ∀ (i : Fin m) (j : Δ i), (localizingCoordMat y i j).PosSemidef) :
    0 ≤ globalRiesz y p := by
  obtain ⟨q, hq, rfl⟩ := hp; rw [map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← subRiesz_eq_globalRiesz_liftPoly y i (q i)]
  exact rieszLinearMap_nonneg_of_isNonnegOrthantQMod (hq i) (hM i) fun _ j ↦ hloc i j

end SparseTms

namespace SparseCopositiveProblem

/-- The sparse moment objective pairing `⟨f, y⟩ = ∑ i, subRiesz y i (P.f i)`. -/
noncomputable def evalTms {n m m₁ m₂ k : ℕ} (P : SparseCopositiveProblem n m m₁ m₂)
    (y : SparseTms P.Δ k) : ℝ := ∑ i, subRiesz y i (P.f i)

/-- Definitional formula for `SparseCopositiveProblem.evalTms`. -/
theorem evalTms_def {n m m₁ m₂ k : ℕ} (P : SparseCopositiveProblem n m m₁ m₂)
    (y : SparseTms P.Δ k) : P.evalTms y = ∑ i, subRiesz y i (P.f i) := by rfl

/-- `SparseCopositiveProblem.evalTms` is additive in the sparse moment sequence `y`. -/
theorem evalTms_add {n m m₁ m₂ k : ℕ} (P : SparseCopositiveProblem n m m₁ m₂)
    (y₁ y₂ : SparseTms P.Δ k) : P.evalTms (y₁ + y₂) = P.evalTms y₁ + P.evalTms y₂ := by
  simp only [evalTms_def, subRiesz_apply, subTms_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- `SparseCopositiveProblem.evalTms` is homogeneous in the sparse moment sequence `y`. -/
theorem evalTms_smul {n m m₁ m₂ k : ℕ} (P : SparseCopositiveProblem n m m₁ m₂)
    (c : ℝ) (y : SparseTms P.Δ k) : P.evalTms (c • y) = c * P.evalTms y := by
  simp only [evalTms_def, subRiesz_apply, subTms_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

end SparseCopositiveProblem

section PointEvalTms

variable {n m m₁ m₂ : ℕ}

/-- Unconditionally, `P.evalTms y = globalRiesz y P.objective`. -/
theorem evalTms_eq_globalRiesz_objective {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    (y : SparseTms P.Δ k) : P.evalTms y = globalRiesz y P.objective := by
  rw [SparseCopositiveProblem.evalTms_def, SparseCopositiveProblem.objective_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ subRiesz_eq_globalRiesz_liftPoly y i (P.f i)

/-- Truncation commutes with `P.evalTms` whenever `P.initOrder ≤ t` and `t ≤ k`. -/
theorem evalTms_truncTms_eq {P : SparseCopositiveProblem n m m₁ m₂} {t k : ℕ}
    (ht₀ : P.initOrder ≤ t) (htk : t ≤ k) (y : SparseTms P.Δ k) :
    P.evalTms (truncTms t htk y) = P.evalTms y := by
  classical
  rw [evalTms_eq_globalRiesz_objective, evalTms_eq_globalRiesz_objective,
    globalRiesz_apply, globalRiesz_apply]
  have hsub : ∀ α : Fin n →₀ ℕ, α ∈ P.objective.support → α ∈ sparseIndexSet P.Δ t := by
    intro α hα
    refine mem_sparseIndexSet_iff.mpr ⟨(le_totalDegree hα).trans (P.initOrder_le_iff.mp ht₀), ?_⟩
    rw [SparseCopositiveProblem.objective_def] at hα
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (support_sum hα)
    obtain ⟨s, rfl⟩ := support_liftPoly_exists (P.f i) hi
    exact Or.inr ⟨i, mapDomain_subtype_support_subset s⟩
  let inc : sparseIndexSet P.Δ t → sparseIndexSet P.Δ k := fun α ↦
    ⟨α.1, mem_sparseIndexSet_iff.mpr
      ⟨(mem_sparseIndexSet_iff.mp α.2).1.trans (Nat.mul_le_mul_left 2 htk),
        (mem_sparseIndexSet_iff.mp α.2).2⟩⟩
  have hinc_inj : Function.Injective inc := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : sparseIndexSet P.Δ k ↦ x.1) h)
  have hzero : ∀ β : sparseIndexSet P.Δ k,
      β ∉ (Finset.univ : Finset (sparseIndexSet P.Δ t)).image inc →
        P.objective.coeff β.1 * y β = 0 := by
    intro β hβ
    by_cases hmem : β.1 ∈ P.objective.support
    · let α₀ : sparseIndexSet P.Δ t := ⟨β.1, hsub β.1 hmem⟩
      exact absurd (Finset.mem_image.mpr ⟨α₀, Finset.mem_univ _, Subtype.ext rfl⟩) hβ
    · rw [notMem_support_iff.mp hmem, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset (sparseIndexSet P.Δ t)).image inc)) (fun β _ hβ ↦ hzero β hβ),
    Finset.sum_image (fun a _ b _ h ↦ hinc_inj h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [truncTms_apply]

/-- The rank-one sparse moment sequence `[x]_{\mathbb{U}_k}` evaluated at `x : Fin n → ℝ`. -/
noncomputable def pointEvalSparseTms (Δ : Fin m → Finset (Fin n)) (k : ℕ) (x : Fin n → ℝ) :
    SparseTms Δ k := fun α ↦ ∏ j : Fin n, x j ^ α.1 j

/-- Definitional formula for `Papers.arxiv_2604_00180.pointEvalSparseTms`. -/
theorem pointEvalSparseTms_def (Δ : Fin m → Finset (Fin n)) (k : ℕ) (x : Fin n → ℝ) :
    pointEvalSparseTms Δ k x = fun α ↦ ∏ j : Fin n, x j ^ α.1 j := by rfl

@[simp, grind =] theorem pointEvalSparseTms_apply (Δ : Fin m → Finset (Fin n)) (k : ℕ)
    (x : Fin n → ℝ) (α : sparseIndexSet Δ k) :
    pointEvalSparseTms Δ k x α = ∏ j : Fin n, x j ^ α.1 j := by rfl

/-- Truncating `pointEvalSparseTms Δ k x` to order `t ≤ k` yields `pointEvalSparseTms Δ t x`. -/
@[simp] theorem truncTms_pointEvalSparseTms {Δ : Fin m → Finset (Fin n)} {t k : ℕ} (htk : t ≤ k)
    (x : Fin n → ℝ) :
    truncTms t htk (pointEvalSparseTms Δ k x) = pointEvalSparseTms Δ t x := by
  ext α; rfl

/-- The zeroth moment of `pointEvalSparseTms Δ k x` equals `1`. -/
theorem pointEvalSparseTms_zeroSparseIndex (Δ : Fin m → Finset (Fin n)) (k : ℕ)
    (x : Fin n → ℝ) : pointEvalSparseTms Δ k x (zeroSparseIndex Δ k) = 1 := by
  simp [pointEvalSparseTms_apply]

/-- For `1 ≤ k` and a clique cover `Δ`, `projVec Δ (pointEvalSparseTms Δ k x) = x`. -/
theorem projVec_pointEvalSparseTms {Δ : Fin m → Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hΔ : IsCliqueCover Δ) (x : Fin n → ℝ) : projVec Δ (pointEvalSparseTms Δ k x) = x := by
  ext j; obtain ⟨i, hj⟩ := hΔ.exists_mem j
  rw [projVec_eq_of_mem _ (single_mem_sparseIndexSet_of_mem hk hj), pointEvalSparseTms_apply,
    Finset.prod_eq_single j]
  · simp
  · intro s _ hs; simp [Finsupp.single_eq_of_ne hs]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

private lemma subTms_pointEvalSparseTms_eq_monomialVec {Δ : Fin m → Finset (Fin n)} {k : ℕ}
    (x : Fin n → ℝ) (i : Fin m) :
    subTms (pointEvalSparseTms Δ k x) i = monomialVec (2 * k) (restrictVec (Δ i) x) := by
  ext α; rw [subTms_apply, pointEvalSparseTms_apply, monomialVec_apply]
  have h1 : (∏ j : Fin n, x j ^ (embedIndex i α).1 j) =
      eval x (monomial (α.1.mapDomain Subtype.val) (1 : ℝ)) := by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
  have h2 := eval_liftPoly (Δ i) x (monomial α.1 (1 : ℝ)); rw [liftPoly_monomial] at h2
  rw [h1, h2, eval_monomial_eq_monomialVec, monomialVec_apply]

/-- On polynomials of degree at most `2 * k`, `subRiesz (pointEvalSparseTms Δ k x) i` equals
evaluation at `restrictVec (Δ i) x`. -/
theorem subRiesz_pointEvalSparseTms {Δ : Fin m → Finset (Fin n)} {k : ℕ} (x : Fin n → ℝ)
    (i : Fin m) {p : MvPolynomial (Δ i) ℝ} (hp : p.totalDegree ≤ 2 * k) :
    subRiesz (pointEvalSparseTms Δ k x) i p = eval (restrictVec (Δ i) x) p := by
  conv_lhs => rw [poly_eq_sum_boundedDegreeIndex hp, map_sum]
  conv_rhs => rw [poly_eq_sum_boundedDegreeIndex hp, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, smul_eq_mul, smul_eq_C_mul, map_mul, eval_C, subRiesz_def,
    truncatedRieszMap_monomial, subTms_pointEvalSparseTms_eq_monomialVec,
    eval_monomial_eq_monomialVec]

/-- The clique moment matrix of `pointEvalSparseTms Δ k x` is always positive semidefinite. -/
theorem momentMat_pointEvalSparseTms_posSemidef (Δ : Fin m → Finset (Fin n)) (k : ℕ)
    (x : Fin n → ℝ) (i : Fin m) : (momentMat (pointEvalSparseTms Δ k x) i).PosSemidef := by
  have heq : momentMat (pointEvalSparseTms Δ k x) i =
      momentMatrix k (aeval (restrictVec (Δ i) x)).toLinearMap := by
    ext α β; rw [momentMat_apply, momentMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
    exact subRiesz_pointEvalSparseTms x i
      ((totalDegree_monomial_le _ _).trans (degree_add_bounded_le α β))
  rw [heq]; exact posSemidef_momentMatrix_eval k (restrictVec (Δ i) x)

/-- When `x ≥ 0`, every coordinate localizing matrix of `pointEvalSparseTms Δ k x` is PSD. -/
theorem localizingCoordMat_pointEvalSparseTms_posSemidef (Δ : Fin m → Finset (Fin n)) (k : ℕ)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin m) (j : Δ i) :
    (localizingCoordMat (pointEvalSparseTms Δ k x) i j).PosSemidef := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : localizingCoordMat (pointEvalSparseTms Δ 0 x) i j = 0 := by
      ext α β; rw [localizingCoordMat_apply, Matrix.zero_apply, subRiesz_apply]
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      have hγ0 : γ.1 = 0 := by
        have h : γ.1.degree = 0 := by have := γ.2; omega
        ext s; rw [Finsupp.coe_zero, Pi.zero_apply]; by_contra hs
        have hle : γ.1 s ≤ γ.1.degree :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
        omega
      rw [hγ0, coeff_X_mul']; simp
    rw [h0]; exact Matrix.PosSemidef.zero
  · have heq : localizingCoordMat (pointEvalSparseTms Δ k x) i j =
        localizingMatrix (k - 1) (X j) (aeval (restrictVec (Δ i) x)).toLinearMap := by
      ext α β
      rw [localizingCoordMat_apply, localizingMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
      refine subRiesz_pointEvalSparseTms x i ((totalDegree_mul _ _).trans ?_); rw [totalDegree_X]
      have hdeg := (totalDegree_monomial_le (α.1 + β.1) (1 : ℝ)).trans (degree_add_bounded_le α β)
      omega
    rw [heq]; exact posSemidef_localizingMatrix_eval_of_nonneg (k - 1)
      (by simp only [eval_X, restrictVec_apply]; exact hx j.1)

/-- When `P.initOrder ≤ k`, `P.evalTms (pointEvalSparseTms P.Δ k x) = eval x P.objective`. -/
theorem evalTms_pointEvalSparseTms (P : SparseCopositiveProblem n m m₁ m₂) {k : ℕ}
    (hk₀ : P.initOrder ≤ k) (x : Fin n → ℝ) :
    P.evalTms (pointEvalSparseTms P.Δ k x) = eval x P.objective := by
  classical
  rw [evalTms_eq_globalRiesz_objective, globalRiesz_apply]
  have hsub : P.objective.support ⊆ (Finset.univ : Finset (sparseIndexSet P.Δ k)).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro α hα
    refine Finset.mem_map.mpr ⟨⟨α, mem_sparseIndexSet_iff.mpr
      ⟨(le_totalDegree hα).trans (P.initOrder_le_iff.mp hk₀), ?_⟩⟩, Finset.mem_univ _, rfl⟩
    rw [SparseCopositiveProblem.objective_def] at hα
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (support_sum hα)
    obtain ⟨s, rfl⟩ := support_liftPoly_exists (P.f i) hi
    exact Or.inr ⟨i, mapDomain_subtype_support_subset s⟩
  calc ∑ α : sparseIndexSet P.Δ k, P.objective.coeff α.1 * pointEvalSparseTms P.Δ k x α
      = ∑ α ∈ (Finset.univ : Finset (sparseIndexSet P.Δ k)).map
          ⟨Subtype.val, Subtype.val_injective⟩,
          P.objective.coeff α * ∏ j : Fin n, x j ^ α j := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun α _ ↦ by
          rw [pointEvalSparseTms_apply]; rfl
    _ = ∑ α ∈ P.objective.support, P.objective.coeff α * ∏ j : Fin n, x j ^ α j :=
        (Finset.sum_subset hsub fun α _ hα ↦ by
          rw [notMem_support_iff.mp hα, zero_mul]).symm
    _ = eval x P.objective := by
        conv_rhs => rw [P.objective.as_sum, map_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by
          rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), mul_comm]

end PointEvalTms

/-! ### 4. Sparse Moment–SOS Relaxations and Weak Duality -/

namespace SparseCopositiveProblem

section Relaxations

variable {n m m₁ m₂ : ℕ}

/-- Feasibility predicate for the `k`th-order sparse moment relaxation of `P`. -/
def IsMomentFeasible (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (y : SparseTms P.Δ k) : Prop :=
  P.A *ᵥ projVec P.Δ y = P.b ∧ (∀ r, P.d r ≤ (P.C *ᵥ projVec P.Δ y) r) ∧
    (∀ i, (momentMat y i).PosSemidef) ∧
    (∀ (i : Fin m) (j : P.Δ i), (localizingCoordMat y i j).PosSemidef) ∧
    y (zeroSparseIndex P.Δ k) = 1

/-- Definitional formula for `SparseCopositiveProblem.IsMomentFeasible`. -/
theorem isMomentFeasible_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (y : SparseTms P.Δ k) : P.IsMomentFeasible k y = (P.A *ᵥ projVec P.Δ y = P.b ∧
      (∀ r, P.d r ≤ (P.C *ᵥ projVec P.Δ y) r) ∧ (∀ i, (momentMat y i).PosSemidef) ∧
      (∀ (i : Fin m) (j : P.Δ i), (localizingCoordMat y i j).PosSemidef) ∧
      y (zeroSparseIndex P.Δ k) = 1) := by rfl

@[grind =] theorem isMomentFeasible_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {y : SparseTms P.Δ k} : P.IsMomentFeasible k y ↔ P.A *ᵥ projVec P.Δ y = P.b ∧
      (∀ r, P.d r ≤ (P.C *ᵥ projVec P.Δ y) r) ∧ (∀ i, (momentMat y i).PosSemidef) ∧
      (∀ (i : Fin m) (j : P.Δ i), (localizingCoordMat y i j).PosSemidef) ∧
      y (zeroSparseIndex P.Δ k) = 1 := Iff.rfl

/-- Truncation preserves sparse moment feasibility for `1 ≤ t ≤ k`. -/
theorem IsMomentFeasible.truncTms {P : SparseCopositiveProblem n m m₁ m₂} {t k : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) {y : SparseTms P.Δ k} (hy : P.IsMomentFeasible k y) :
    P.IsMomentFeasible t (Papers.arxiv_2604_00180.truncTms t htk y) := by
  rw [isMomentFeasible_iff, projVec_truncTms ht htk y]
  refine ⟨hy.1, hy.2.1, fun i ↦ ?_, fun i j ↦ ?_, hy.2.2.2.2⟩
  · let inc : BoundedDegreeIndex (P.Δ i) t → BoundedDegreeIndex (P.Δ i) k :=
      fun α ↦ ⟨α.1, α.2.trans htk⟩
    have hsub : momentMat (Papers.arxiv_2604_00180.truncTms t htk y) i =
        (momentMat y i).submatrix inc inc := by
      ext α β; rw [momentMat_truncTms, momentMatrix_apply, Matrix.submatrix_apply, momentMat_apply]
    rw [hsub]; exact (hy.2.2.1 i).submatrix inc
  · let inc : BoundedDegreeIndex (P.Δ i) (t - 1) → BoundedDegreeIndex (P.Δ i) (k - 1) :=
      fun α ↦ ⟨α.1, α.2.trans (Nat.sub_le_sub_right htk 1)⟩
    have hsub : localizingCoordMat (Papers.arxiv_2604_00180.truncTms t htk y) i j =
        (localizingCoordMat y i j).submatrix inc inc := by
      ext α β
      rw [localizingCoordMat_truncTms ht htk, localizingMatrix_apply, Matrix.submatrix_apply,
        localizingCoordMat_apply]
    rw [hsub]; exact (hy.2.2.2.1 i j).submatrix inc

/-- The optimal value `f_k^{smo} ∈ EReal` of the `k`th-order sparse moment relaxation of `P`. -/
noncomputable def momentOptVal (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) : EReal :=
  sInf ((fun y ↦ ((P.evalTms y : ℝ) : EReal)) '' {y | P.IsMomentFeasible k y})

/-- Definitional formula for `SparseCopositiveProblem.momentOptVal`. -/
theorem momentOptVal_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) :
    P.momentOptVal k =
      sInf ((fun y ↦ ((P.evalTms y : ℝ) : EReal)) '' {y | P.IsMomentFeasible k y}) := by rfl

/-- Upper bound on `P.momentOptVal k` from any moment-feasible sequence. -/
theorem momentOptVal_le_of_isMomentFeasible {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {y : SparseTms P.Δ k} (hy : P.IsMomentFeasible k y) :
    P.momentOptVal k ≤ ((P.evalTms y : ℝ) : EReal) := sInf_le ⟨y, hy, rfl⟩

/-- Lower-bound characterization of `P.momentOptVal k`. -/
theorem le_momentOptVal_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} {γ : EReal} :
    γ ≤ P.momentOptVal k ↔ ∀ y, P.IsMomentFeasible k y → γ ≤ ((P.evalTms y : ℝ) : EReal) :=
  ⟨fun h _ hy ↦ h.trans (momentOptVal_le_of_isMomentFeasible hy),
    fun h ↦ le_sInf fun _ ⟨y, hy, he⟩ ↦ he ▸ h y hy⟩

/-- Minimizer predicate for the `k`th-order sparse moment relaxation of `P`. -/
def IsMomentMinimizer (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (y : SparseTms P.Δ k) : Prop :=
  P.IsMomentFeasible k y ∧ ∀ z, P.IsMomentFeasible k z → P.evalTms y ≤ P.evalTms z

/-- Definitional formula for `SparseCopositiveProblem.IsMomentMinimizer`. -/
theorem isMomentMinimizer_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (y : SparseTms P.Δ k) : P.IsMomentMinimizer k y =
      (P.IsMomentFeasible k y ∧ ∀ z, P.IsMomentFeasible k z → P.evalTms y ≤ P.evalTms z) := by rfl

@[grind =] theorem isMomentMinimizer_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {y : SparseTms P.Δ k} : P.IsMomentMinimizer k y ↔
      P.IsMomentFeasible k y ∧ ∀ z, P.IsMomentFeasible k z → P.evalTms y ≤ P.evalTms z := Iff.rfl

/-- At a moment minimizer `y`, `P.momentOptVal k = (P.evalTms y : EReal)`. -/
theorem IsMomentMinimizer.momentOptVal_eq {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {y : SparseTms P.Δ k} (hy : P.IsMomentMinimizer k y) :
    P.momentOptVal k = ((P.evalTms y : ℝ) : EReal) :=
  le_antisymm (momentOptVal_le_of_isMomentFeasible hy.1)
    (le_momentOptVal_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr (hy.2 z hz))

/-- The Lagrange multiplier polynomial `g(x; λ, μ) = λᵀ(Ax - b) + μᵀ(Cx - d)`. -/
noncomputable def lagrangePoly (P : SparseCopositiveProblem n m m₁ m₂)
    (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ r, MvPolynomial.C (lam r) * (∑ j, MvPolynomial.C (P.A r j) * X j - MvPolynomial.C (P.b r)) +
    ∑ r, MvPolynomial.C (mu r) * (∑ j, MvPolynomial.C (P.C r j) * X j - MvPolynomial.C (P.d r))

/-- Definitional formula for `SparseCopositiveProblem.lagrangePoly`. -/
theorem lagrangePoly_def (P : SparseCopositiveProblem n m m₁ m₂)
    (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) : P.lagrangePoly lam mu =
      ∑ r, MvPolynomial.C (lam r) * (∑ j, MvPolynomial.C (P.A r j) * X j - MvPolynomial.C (P.b r)) +
      ∑ r, MvPolynomial.C (mu r) *
        (∑ j, MvPolynomial.C (P.C r j) * X j - MvPolynomial.C (P.d r)) := by
  rfl

/-- Feasibility predicate `(γ, λ, μ)` for the `k`th-order sparse SOS relaxation of `P`. -/
def IsSOSFeasible (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (γ : ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) : Prop :=
  (∀ r, 0 ≤ mu r) ∧ IsSparseQMod P.Δ k (P.objective - P.lagrangePoly lam mu - MvPolynomial.C γ)

/-- Definitional formula for `SparseCopositiveProblem.IsSOSFeasible`. -/
theorem isSOSFeasible_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (γ : ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) : P.IsSOSFeasible k γ lam mu = ((∀ r, 0 ≤ mu r) ∧
      IsSparseQMod P.Δ k (P.objective - P.lagrangePoly lam mu - MvPolynomial.C γ)) := by rfl

@[grind =] theorem isSOSFeasible_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {γ : ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ} : P.IsSOSFeasible k γ lam mu ↔ (∀ r, 0 ≤ mu r) ∧
      IsSparseQMod P.Δ k (P.objective - P.lagrangePoly lam mu - MvPolynomial.C γ) := Iff.rfl

/-- The optimal value `f_k^{spa} ∈ EReal` of the `k`th-order sparse SOS relaxation of `P`. -/
noncomputable def sosOptVal (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ | ∃ lam mu, P.IsSOSFeasible k γ lam mu})

/-- Definitional formula for `SparseCopositiveProblem.sosOptVal`. -/
theorem sosOptVal_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) :
    P.sosOptVal k =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ | ∃ lam mu, P.IsSOSFeasible k γ lam mu}) := by rfl

/-- Lower bound on `P.sosOptVal k` from any SOS-feasible triple `(γ, λ, μ)`. -/
theorem le_sosOptVal_of_isSOSFeasible {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {γ : ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ} (h : P.IsSOSFeasible k γ lam mu) :
    (γ : EReal) ≤ P.sosOptVal k := le_sSup ⟨γ, ⟨lam, mu, h⟩, rfl⟩

/-- Upper-bound characterization of `P.sosOptVal k`. -/
theorem sosOptVal_le_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} {a : EReal} :
    P.sosOptVal k ≤ a ↔ ∀ γ lam mu, P.IsSOSFeasible k γ lam mu → (γ : EReal) ≤ a :=
  ⟨fun h _ _ _ hγ ↦ (le_sosOptVal_of_isSOSFeasible hγ).trans h,
    fun h ↦ sSup_le fun _ ⟨γ, ⟨lam, mu, hγ⟩, he⟩ ↦ he ▸ h γ lam mu hγ⟩

/-- Maximizer predicate for the `k`th-order sparse SOS relaxation of `P`. -/
def IsSOSMaximizer (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (γ : ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) : Prop :=
  P.IsSOSFeasible k γ lam mu ∧ ∀ γ' lam' mu', P.IsSOSFeasible k γ' lam' mu' → γ' ≤ γ

/-- Definitional formula for `SparseCopositiveProblem.IsSOSMaximizer`. -/
theorem isSOSMaximizer_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ)
    (γ : ℝ) (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) : P.IsSOSMaximizer k γ lam mu =
      (P.IsSOSFeasible k γ lam mu ∧ ∀ γ' lam' mu', P.IsSOSFeasible k γ' lam' mu' → γ' ≤ γ) := by rfl

@[grind =] theorem isSOSMaximizer_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {γ : ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ} : P.IsSOSMaximizer k γ lam mu ↔
      P.IsSOSFeasible k γ lam mu ∧ ∀ γ' lam' mu', P.IsSOSFeasible k γ' lam' mu' → γ' ≤ γ := Iff.rfl

/-- At an SOS maximizer `(γ, λ, μ)`, `P.sosOptVal k = (γ : EReal)`. -/
theorem IsSOSMaximizer.sosOptVal_eq {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    {γ : ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ} (h : P.IsSOSMaximizer k γ lam mu) :
    P.sosOptVal k = (γ : EReal) :=
  le_antisymm (sosOptVal_le_iff.mpr fun γ' lam' mu' hγ' ↦
    EReal.coe_le_coe_iff.mpr (h.2 γ' lam' mu' hγ')) (le_sosOptVal_of_isSOSFeasible h.1)

/-- The `k`th-order sparse SOS relaxation is *tight* when `P.sosOptVal k = P.optVal`. -/
def IsSOSTight (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) : Prop :=
  P.sosOptVal k = P.optVal

/-- Definitional formula for `SparseCopositiveProblem.IsSOSTight`. -/
theorem isSOSTight_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) :
    P.IsSOSTight k = (P.sosOptVal k = P.optVal) := by rfl

@[simp, grind =] theorem isSOSTight_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} :
    P.IsSOSTight k ↔ P.sosOptVal k = P.optVal := Iff.rfl

/-- The `k`th-order sparse moment relaxation is *tight* when `P.momentOptVal k = P.optVal`. -/
def IsMomentTight (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) : Prop :=
  P.momentOptVal k = P.optVal

/-- Definitional formula for `SparseCopositiveProblem.IsMomentTight`. -/
theorem isMomentTight_def (P : SparseCopositiveProblem n m m₁ m₂) (k : ℕ) :
    P.IsMomentTight k = (P.momentOptVal k = P.optVal) := by rfl

@[simp, grind =] theorem isMomentTight_iff {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ} :
    P.IsMomentTight k ↔ P.momentOptVal k = P.optVal := Iff.rfl

/-- The sparse Moment–SOS hierarchy is *tight* if `P.sosOptVal k = P.optVal` and
`P.momentOptVal k = P.optVal` for some order `k ≥ max P.initOrder 1`. -/
def IsHierarchyTight (P : SparseCopositiveProblem n m m₁ m₂) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ P.initOrder ≤ k ∧ P.IsSOSTight k ∧ P.IsMomentTight k

/-- Definitional formula for `SparseCopositiveProblem.IsHierarchyTight`. -/
theorem isHierarchyTight_def (P : SparseCopositiveProblem n m m₁ m₂) :
    P.IsHierarchyTight =
      (∃ k : ℕ, 1 ≤ k ∧ P.initOrder ≤ k ∧ P.IsSOSTight k ∧ P.IsMomentTight k) := by rfl

@[grind =] theorem isHierarchyTight_iff {P : SparseCopositiveProblem n m m₁ m₂} :
    P.IsHierarchyTight ↔
      ∃ k : ℕ, 1 ≤ k ∧ P.initOrder ≤ k ∧ P.IsSOSTight k ∧ P.IsMomentTight k := Iff.rfl

end Relaxations

end SparseCopositiveProblem

section LagrangeAndWeakDuality

variable {n m m₁ m₂ : ℕ}

/-- Pointwise evaluation formula for `P.lagrangePoly lam mu`. -/
@[simp] theorem eval_lagrangePoly (P : SparseCopositiveProblem n m m₁ m₂)
    (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) (x : Fin n → ℝ) :
    eval x (P.lagrangePoly lam mu) =
      ∑ r, lam r * ((P.A *ᵥ x) r - P.b r) + ∑ r, mu r * ((P.C *ᵥ x) r - P.d r) := by
  rw [SparseCopositiveProblem.lagrangePoly_def]
  simp only [map_add, map_sum, map_mul, map_sub, eval_C, eval_X, Matrix.mulVec, dotProduct]

/-- The Lagrange multiplier polynomial has total degree at most `1`. -/
theorem lagrangePoly_totalDegree_le (P : SparseCopositiveProblem n m m₁ m₂)
    (lam : Fin m₁ → ℝ) (mu : Fin m₂ → ℝ) : (P.lagrangePoly lam mu).totalDegree ≤ 1 := by
  have hterm : ∀ {m' : ℕ} (c : Fin m' → ℝ) (M : Matrix (Fin m') (Fin n) ℝ) (v : Fin m' → ℝ),
      (∑ r, C (c r) * (∑ j, C (M r j) * X j - C (v r))).totalDegree ≤ 1 := fun c M v ↦ by
    refine totalDegree_finsetSum_le fun r _ ↦ (totalDegree_mul _ _).trans ?_; rw [totalDegree_C]
    simpa only [zero_add] using (totalDegree_sub_C_le _ _).trans
      (totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans
        (by rw [totalDegree_C, totalDegree_X]))
  rw [SparseCopositiveProblem.lagrangePoly_def]
  exact (totalDegree_add _ _).trans (max_le (hterm lam P.A P.b) (hterm mu P.C P.d))

/-- For any feasible point `x` and `μ ≥ 0`, `0 ≤ eval x (P.lagrangePoly lam mu)`. -/
theorem lagrangePoly_nonneg_of_isFeasible {P : SparseCopositiveProblem n m m₁ m₂}
    {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ} (hmu : ∀ r, 0 ≤ mu r)
    {x : Fin n → ℝ} (hx : P.IsFeasible x) : 0 ≤ eval x (P.lagrangePoly lam mu) := by
  rw [eval_lagrangePoly, hx.1]; simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_add]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hmu r) (sub_nonneg.mpr (hx.2.1 r))

private lemma globalRiesz_linear_block {Δ : Fin m → Finset (Fin n)} {k m' : ℕ}
    (hk : 1 ≤ k) (hΔ : IsCliqueCover Δ) {y : SparseTms Δ k} (hy0 : y (zeroSparseIndex Δ k) = 1)
    (c : Fin m' → ℝ) (M : Matrix (Fin m') (Fin n) ℝ) (v : Fin m' → ℝ) :
    globalRiesz y (∑ r, C (c r) * (∑ j, C (M r j) * X j - C (v r))) =
      ∑ r, c r * ((M *ᵥ projVec Δ y) r - v r) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, map_sub, map_sum, globalRiesz_C, hy0, mul_one]
  congr 1; simp only [Matrix.mulVec, dotProduct]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul, globalRiesz_X hk hΔ y j]

private lemma globalRiesz_lagrangePoly_nonneg {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    (hk : 1 ≤ k) (hΔ : IsCliqueCover P.Δ) {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ}
    (hmu : ∀ r, 0 ≤ mu r) {y : SparseTms P.Δ k} (hy : P.IsMomentFeasible k y) :
    0 ≤ globalRiesz y (P.lagrangePoly lam mu) := by
  rw [SparseCopositiveProblem.lagrangePoly_def, map_add,
    globalRiesz_linear_block hk hΔ hy.2.2.2.2 lam P.A P.b,
    globalRiesz_linear_block hk hΔ hy.2.2.2.2 mu P.C P.d, hy.1]
  simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_add]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hmu r) (sub_nonneg.mpr (hy.2.1 r))

/-- **Pointwise Weak Duality**: any SOS-feasible `γ` satisfies `γ ≤ P.evalTms y` for any
moment-feasible sequence `y`. -/
theorem sosFeasible_le_evalTms {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    (hk : 1 ≤ k) (hΔ : IsCliqueCover P.Δ)
    {γ : ℝ} {lam : Fin m₁ → ℝ} {mu : Fin m₂ → ℝ} (hsos : P.IsSOSFeasible k γ lam mu)
    {y : SparseTms P.Δ k} (hy : P.IsMomentFeasible k y) : γ ≤ P.evalTms y := by
  have hnn : 0 ≤ globalRiesz y (P.objective - P.lagrangePoly lam mu - C γ) :=
    globalRiesz_nonneg_of_isSparseQMod hsos.2 hy.2.2.1 hy.2.2.2.1
  rw [map_sub, map_sub, ← evalTms_eq_globalRiesz_objective y,
    globalRiesz_C, hy.2.2.2.2, mul_one] at hnn
  linarith [globalRiesz_lagrangePoly_nonneg (lam := lam) hk hΔ hsos.1 hy]

/-- **Relaxation Weak Duality** (`f_k^{spa} ≤ f_k^{smo}`). -/
theorem sosOptVal_le_momentOptVal {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    (hk : 1 ≤ k) (hΔ : IsCliqueCover P.Δ) : P.sosOptVal k ≤ P.momentOptVal k :=
  SparseCopositiveProblem.sosOptVal_le_iff.mpr fun _ _ _ hsos ↦
    SparseCopositiveProblem.le_momentOptVal_iff.mpr fun _ hy ↦
      EReal.coe_le_coe_iff.mpr (sosFeasible_le_evalTms hk hΔ hsos hy)

/-- Every feasible point `x ∈ P.feasibleSet` lifts to a moment-feasible sequence
`pointEvalSparseTms P.Δ k x` for `1 ≤ k` when `P.Δ` is a clique cover. -/
theorem pointEvalSparseTms_isMomentFeasible {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    (hk : 1 ≤ k) (hΔ : IsCliqueCover P.Δ) {x : Fin n → ℝ} (hx : x ∈ P.feasibleSet) :
    P.IsMomentFeasible k (pointEvalSparseTms P.Δ k x) := by
  rw [SparseCopositiveProblem.mem_feasibleSet_iff, SparseCopositiveProblem.isFeasible_iff] at hx
  rw [SparseCopositiveProblem.isMomentFeasible_iff, projVec_pointEvalSparseTms hk hΔ x]
  exact ⟨hx.1, hx.2.1, momentMat_pointEvalSparseTms_posSemidef P.Δ k x,
    localizingCoordMat_pointEvalSparseTms_posSemidef P.Δ k hx.2.2,
    pointEvalSparseTms_zeroSparseIndex P.Δ k x⟩

/-- **Primal Relaxation Weak Duality** (`f_k^{smo} ≤ f_{min}`). -/
theorem momentOptVal_le_optVal {P : SparseCopositiveProblem n m m₁ m₂} {k : ℕ}
    (hk : 1 ≤ k) (hΔ : IsCliqueCover P.Δ) (hk₀ : P.initOrder ≤ k) :
    P.momentOptVal k ≤ P.optVal :=
  le_optVal_iff.mpr fun x hx ↦ by
    have hle := SparseCopositiveProblem.momentOptVal_le_of_isMomentFeasible
      (pointEvalSparseTms_isMomentFeasible hk hΔ hx)
    rwa [evalTms_pointEvalSparseTms P hk₀ x] at hle

end LagrangeAndWeakDuality

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: a strictly feasible quadratic sparse copositive problem with
clique cover `{0}, {1}` satisfying weak duality at order `k = 1`. -/
theorem fin2_sparseCopositive_witness :
    let Δ : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
    let P : SparseCopositiveProblem 2 2 1 1 :=
      { Δ := Δ, f := fun i ↦ X ⟨i, Finset.mem_singleton_self i⟩ ^ 2,
        A := Matrix.of fun _ _ ↦ 1, b := ![2],
        C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, d := ![0] }
    IsCliqueCover P.Δ ∧ P.IsStrictlyFeasible ![1, 1] ∧ P.IsSOSFeasible 1 0 0 0 ∧
      P.IsMomentFeasible 1 (pointEvalSparseTms P.Δ 1 ![1, 1]) ∧
      P.sosOptVal 1 ≤ P.momentOptVal 1 ∧ P.momentOptVal 1 ≤ P.optVal := by
  intro Δ P
  have hΔ : IsCliqueCover P.Δ := isCliqueCover_iff.mpr fun j ↦ ⟨j, Finset.mem_singleton_self j⟩
  have hstrict : P.IsStrictlyFeasible ![1, 1] := by
    refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_⟩
    · ext r; fin_cases r; simp [P, Matrix.mulVec, dotProduct]; norm_num
    · fin_cases r; simp [P, Matrix.mulVec, dotProduct]
    · fin_cases j <;> norm_num
  have hsos : P.IsSOSFeasible 1 0 0 0 := by
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    rw [show P.objective - P.lagrangePoly 0 0 - C 0 = P.objective by
      simp [SparseCopositiveProblem.lagrangePoly_def]]
    refine ⟨P.f, fun i ↦ ?_, SparseCopositiveProblem.objective_def P⟩
    exact isNonnegOrthantQMod_of_isBoundedDegreeSOS (isBoundedDegreeSOS_sq (by simp [P]))
  have hk₀ : P.initOrder ≤ 1 := P.initOrder_le_iff.mpr <| by
    rw [SparseCopositiveProblem.objective_def]
    exact totalDegree_finsetSum_le fun i _ ↦ by rw [liftPoly_totalDegree]; simp [P]
  exact ⟨hΔ, hstrict, hsos, pointEvalSparseTms_isMomentFeasible le_rfl hΔ hstrict.isFeasible,
    sosOptVal_le_momentOptVal le_rfl hΔ, momentOptVal_le_optVal le_rfl hΔ hk₀⟩

/-- Negative check: `{0} ⊆ Fin 2` alone is not a clique cover of `Fin 2`. -/
theorem not_isCliqueCover_singleton_fin2 :
    ¬ IsCliqueCover (fun _ : Fin 1 ↦ ({0} : Finset (Fin 2))) := fun h ↦ by
  obtain ⟨_, hi⟩ := (isCliqueCover_iff.mp h) 1; simp at hi

end Witnesses

end Papers.arxiv_2604_00180

end

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Shi
Jin, Nana Liu, Maria Lukacova-Medvidova, and Yuhuan Yuan, "Quantum algorithms for Young measures --
applications to nonlinear partial differential equations", arXiv:2604.11825 (v1),
https://arxiv.org/abs/2604.11825. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Finite-Volume Discretization and Kronecker Linear Program for Young Measures

Lean 4 formalization of Section 2.3 (Eqs. (2.11), (2.14), (2.17), lines 395–513) and Appendix A.3
discrete Allen–Cahn finite-volume formulation (lines 1188–1204) of Shi Jin, Nana Liu,
Mária Lukáčová-Medviďová, and Yuhuan Yuan, *Quantum algorithms for Young measures --
applications to nonlinear partial differential equations* (`arXiv:2604.11825v1`,
`arXiv1.tex`):

1. **Grids, periodic shifts, cell averages, and sparsity**: `SpaceGrid`, `PhaseGrid`,
   `periodicShiftPlus`, `periodicShiftMinus`, `periodicShiftEquiv`, `phaseCellAverage`, and
   `maxRowColSparsity` with Kronecker and row-stacking `Matrix.nnz` identities.
2. **Kronecker LP assembly and discrete Allen–Cahn formulation**: `jordanNilpotent`,
   `periodicPlusMatrix`, `dirPlusMatrix`, `dirMinusMatrix`, Lax–Friedrichs stencils,
   `detSingleStep*` and `detAllStep*` (Eq. (2.17)), and `IsDiscreteAllenCahnTrajectory`.
3. **Equivalence, `ℓ¹`-norm, `nnz`, sparsity, CFL feasibility, and Erratum 2**:
   `isPrimalFeasible_detAllStepMatrix_iff`, `detFeasible_l1Norm_eq`, `nnz` and
   `maxRowColSparsity` bounds, `cfl_exists_isPrimalFeasible_and_optimal`, and
   `erratum2_multidim_stencil_and_nnz`.

## Main declarations

- `Papers.arxiv_2604_11825.SpaceGrid`, `Papers.arxiv_2604_11825.PhaseGrid`,
  `Papers.arxiv_2604_11825.phaseCellAverage`, `Papers.arxiv_2604_11825.maxRowColSparsity`.
- `Papers.arxiv_2604_11825.laxFriedrichsViscosity`,
  `Papers.arxiv_2604_11825.detSingleStepM`, `Papers.arxiv_2604_11825.detAllStepMatrix`,
  `Papers.arxiv_2604_11825.detAllStepRHS`, `Papers.arxiv_2604_11825.detAllStepXi`,
  `Papers.arxiv_2604_11825.IsDiscreteAllenCahnTrajectory`.
- `Papers.arxiv_2604_11825.isPrimalFeasible_detAllStepMatrix_iff`,
  `Papers.arxiv_2604_11825.detFeasible_l1Norm_eq`,
  `Papers.arxiv_2604_11825.nnz_detAllStepMatrix_le`,
  `Papers.arxiv_2604_11825.nnz_detAllStepMatrix_lt`,
  `Papers.arxiv_2604_11825.cfl_exists_isPrimalFeasible_and_optimal`,
  `Papers.arxiv_2604_11825.erratum2_multidim_stencil_and_nnz`.

## Source correspondence

- Section 2.3, Eqs. (2.11), (2.14), (2.17) (lines 395–513): `phaseCellAverage`,
  `laxFriedrichsViscosity`, `detSingleStep*`, `detAllStep*`,
  `isPrimalFeasible_detAllStepMatrix_iff`, `detFeasible_l1Norm_eq`, `nnz_detAllStepMatrix_le`,
  `nnz_detAllStepMatrix_lt`.
- Appendix A.3 (lines 1188–1204): `allenCahnCellResidual`,
  `allenCahnStepObjective`, `IsDiscreteAllenCahnTrajectory`.

See `README.md#formalization-notes` (Note 2) for the multidimensional central-stencil, initial-step
RHS, and nonzero-bound details recorded in `erratum2_multidim_stencil_and_nnz`.
-/

public section

namespace Papers.arxiv_2604_11825

open MeasureTheory
open scoped Kronecker Matrix

/-! ### 1. Grid Index Types, Periodic Shifts, Cell Averages, and Sparsity -/

/-- Uniform `d`-dimensional spatial grid `{0, …, Nx - 1}^d` of cardinality `Nx ^ d`. -/
abbrev SpaceGrid (d Nx : ℕ) : Type := Fin d → Fin Nx

/-- Uniform `n`-dimensional phase-space grid `{0, …, Nξ - 1}^n` of cardinality `Nξ ^ n`. -/
abbrev PhaseGrid (n Nξ : ℕ) : Type := Fin n → Fin Nξ

/-- Cardinality `Nx ^ d` of `SpaceGrid d Nx`. -/
theorem card_spaceGrid (d Nx : ℕ) : Fintype.card (SpaceGrid d Nx) = Nx ^ d := by
  simp [SpaceGrid]

/-- Cardinality `Nξ ^ n` of `PhaseGrid n Nξ`. -/
theorem card_phaseGrid (n Nξ : ℕ) : Fintype.card (PhaseGrid n Nξ) = Nξ ^ n := by
  simp [PhaseGrid]

section PeriodicShifts
variable {d Nx : ℕ} [NeZero Nx]

/-- Positive periodic shift `k + e_i (mod Nx)` along coordinate `i : Fin d`. -/
def periodicShiftPlus (i : Fin d) (k : SpaceGrid d Nx) : SpaceGrid d Nx :=
  Function.update k i ⟨((k i).1 + 1) % Nx, Nat.mod_lt _ (NeZero.pos Nx)⟩

/-- Negative periodic shift `k - e_i (mod Nx)` along coordinate `i : Fin d`. -/
def periodicShiftMinus (i : Fin d) (k : SpaceGrid d Nx) : SpaceGrid d Nx :=
  Function.update k i ⟨((k i).1 + Nx - 1) % Nx, Nat.mod_lt _ (NeZero.pos Nx)⟩

theorem periodicShiftPlus_def (i : Fin d) (k : SpaceGrid d Nx) :
    periodicShiftPlus i k =
      Function.update k i ⟨((k i).1 + 1) % Nx, Nat.mod_lt _ (NeZero.pos Nx)⟩ := by rfl

theorem periodicShiftMinus_def (i : Fin d) (k : SpaceGrid d Nx) :
    periodicShiftMinus i k =
      Function.update k i ⟨((k i).1 + Nx - 1) % Nx, Nat.mod_lt _ (NeZero.pos Nx)⟩ := by rfl

@[simp] theorem periodicShiftPlus_apply_same (i : Fin d) (k : SpaceGrid d Nx) :
    (periodicShiftPlus i k i).1 = ((k i).1 + 1) % Nx := by simp [periodicShiftPlus]

/-- Off-axis coordinates are unchanged by `periodicShiftPlus`. -/
theorem periodicShiftPlus_apply_of_ne (i m : Fin d) (k : SpaceGrid d Nx) (hm : m ≠ i) :
    periodicShiftPlus i k m = k m := by simp [periodicShiftPlus, hm]

@[simp] theorem periodicShiftMinus_apply_same (i : Fin d) (k : SpaceGrid d Nx) :
    (periodicShiftMinus i k i).1 = ((k i).1 + Nx - 1) % Nx := by simp [periodicShiftMinus]

/-- Off-axis coordinates are unchanged by `periodicShiftMinus`. -/
theorem periodicShiftMinus_apply_of_ne (i m : Fin d) (k : SpaceGrid d Nx) (hm : m ≠ i) :
    periodicShiftMinus i k m = k m := by simp [periodicShiftMinus, hm]

@[simp] theorem periodicShiftMinus_periodicShiftPlus (i : Fin d) (k : SpaceGrid d Nx) :
    periodicShiftMinus i (periodicShiftPlus i k) = k := by
  ext m; by_cases hm : m = i
  · subst hm; simp only [periodicShiftMinus_apply_same, periodicShiftPlus_apply_same]
    have hk : (k m).1 < Nx := (k m).2
    by_cases hlt : (k m).1 + 1 < Nx
    · rw [Nat.mod_eq_of_lt hlt, show (k m).1 + 1 + Nx - 1 = (k m).1 + Nx by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hsub : Nx - 1 < Nx := by omega
      rw [show (k m).1 + 1 = Nx by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hsub]
      omega
  · rw [periodicShiftMinus_apply_of_ne i m _ hm, periodicShiftPlus_apply_of_ne i m _ hm]

@[simp] theorem periodicShiftPlus_periodicShiftMinus (i : Fin d) (k : SpaceGrid d Nx) :
    periodicShiftPlus i (periodicShiftMinus i k) = k := by
  ext m; by_cases hm : m = i
  · subst hm; simp only [periodicShiftPlus_apply_same, periodicShiftMinus_apply_same]
    have hk : (k m).1 < Nx := (k m).2
    have hpos : 0 < Nx := NeZero.pos Nx
    by_cases h0 : (k m).1 = 0
    · have hsub : Nx - 1 < Nx := by omega
      rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hsub, show Nx - 1 + 1 = Nx by omega, Nat.mod_self]
    · have hlt : (k m).1 - 1 < Nx := by omega
      rw [show (k m).1 + Nx - 1 = ((k m).1 - 1) + Nx by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show (k m).1 - 1 + 1 = (k m).1 by omega, Nat.mod_eq_of_lt hk]
  · rw [periodicShiftPlus_apply_of_ne i m _ hm, periodicShiftMinus_apply_of_ne i m _ hm]

/-- Periodic coordinate shift along `i : Fin d` bundled as a permutation of `SpaceGrid d Nx`. -/
def periodicShiftEquiv (i : Fin d) : SpaceGrid d Nx ≃ SpaceGrid d Nx where
  toFun := periodicShiftPlus i
  invFun := periodicShiftMinus i
  left_inv := periodicShiftMinus_periodicShiftPlus i
  right_inv := periodicShiftPlus_periodicShiftMinus i

@[simp] theorem periodicShiftEquiv_apply (i : Fin d) (k : SpaceGrid d Nx) :
    periodicShiftEquiv i k = periodicShiftPlus i k := by rfl

@[simp] theorem periodicShiftEquiv_symm_apply (i : Fin d) (k : SpaceGrid d Nx) :
    (periodicShiftEquiv i).symm k = periodicShiftMinus i k := by rfl

end PeriodicShifts

/-- Phase-space cell average `(hξ ^ n)⁻¹ • ∫ ξ in K, g ξ` over a cell `K`. -/
noncomputable def phaseCellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hξ : ℝ) (K : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → E) : E :=
  (hξ ^ n)⁻¹ • ∫ ξ in K, g ξ

theorem phaseCellAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hξ : ℝ) (K : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → E) :
    phaseCellAverage hξ K g = (hξ ^ n)⁻¹ • ∫ ξ in K, g ξ := by rfl

/-- Exact recovery of constant functions under `phaseCellAverage` when
`(volume K).toReal = hξ ^ n`. -/
theorem phaseCellAverage_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {hξ : ℝ} {K : Set (Fin n → ℝ)} (hhξ : 0 < hξ)
    (hvol : (volume K).toReal = hξ ^ n) (c : E) :
    phaseCellAverage hξ K (fun _ ↦ c) = c := by
  rw [phaseCellAverage_def, MeasureTheory.setIntegral_const, Measure.real, hvol, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n hhξ.ne'), one_smul]

/-- Maximum number of nonzero entries in any row or column of `M`. -/
noncomputable def maxRowColSparsity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ℕ :=
  max (Finset.univ.sup fun i ↦ {j : κ | M i j ≠ 0}.ncard)
      (Finset.univ.sup fun j ↦ (Matrix.colSparsity M.supportPattern j).ncard)

theorem maxRowColSparsity_def {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    maxRowColSparsity M =
      max (Finset.univ.sup fun i ↦ {j : κ | M i j ≠ 0}.ncard)
          (Finset.univ.sup fun j ↦ (Matrix.colSparsity M.supportPattern j).ncard) := by rfl

@[simp] theorem maxRowColSparsity_zero (ι κ : Type*) [Fintype ι] [Fintype κ] :
    maxRowColSparsity (0 : Matrix ι κ ℝ) = 0 := by
  have hc : ∀ j : κ, Matrix.colSparsity (∅ : Set (ι × κ)) j = ∅ := fun j ↦ by ext; simp
  simp [maxRowColSparsity, hc]

/-- Each row support of `M` has cardinality at most `maxRowColSparsity M`. -/
theorem row_ncard_le_maxRowColSparsity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (i : ι) : {j : κ | M i j ≠ 0}.ncard ≤ maxRowColSparsity M := by
  exact (Finset.le_sup (f := fun i' ↦ {j : κ | M i' j ≠ 0}.ncard) (Finset.mem_univ i)).trans
    (le_max_left _ _)

/-- Each column support of `M` has cardinality at most `maxRowColSparsity M`. -/
theorem col_ncard_le_maxRowColSparsity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (j : κ) :
    (Matrix.colSparsity M.supportPattern j).ncard ≤ maxRowColSparsity M := by
  exact (Finset.le_sup (f := fun j' ↦ (Matrix.colSparsity M.supportPattern j').ncard)
    (Finset.mem_univ j)).trans (le_max_right _ _)

/-- Total nonzeros satisfy `M.nnz ≤ Fintype.card ι * maxRowColSparsity M`. -/
theorem nnz_le_card_mul_maxRowColSparsity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : M.nnz ≤ Fintype.card ι * maxRowColSparsity M := by
  classical
  let R : ι → Finset κ := fun i ↦ Finset.univ.filter fun j ↦ M i j ≠ 0
  let S : Finset (ι × κ) := (Finset.univ.sigma R).map
    ⟨fun p ↦ (p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  have hS : (S : Set (ι × κ)) = M.supportPattern := by
    ext ⟨i, j⟩
    simp only [Finset.mem_coe, S, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, R,
      Finset.mem_filter, true_and, Matrix.mem_supportPattern_iff]
    exact ⟨fun ⟨⟨_, _⟩, hne, he⟩ ↦ by cases he; exact hne, fun hne ↦ ⟨⟨i, j⟩, hne, rfl⟩⟩
  have hR : ∀ i : ι, (R i).card ≤ maxRowColSparsity M := fun i ↦ by
    have heq : (R i : Set κ) = {j : κ | M i j ≠ 0} := by ext j; simp [R]
    simpa [← Set.ncard_coe_finset, heq] using row_ncard_le_maxRowColSparsity M i
  rw [Matrix.nnz_def, ← hS, Set.ncard_coe_finset]
  calc S.card = ∑ i : ι, (R i).card := by simp [S, Finset.card_sigma]
    _ ≤ ∑ _i : ι, maxRowColSparsity M := Finset.sum_le_sum fun i _ ↦ hR i
    _ = Fintype.card ι * maxRowColSparsity M := by simp

/-- `maxRowColSparsity M` is bounded by `max (Fintype.card ι) (Fintype.card κ)`. -/
theorem maxRowColSparsity_le_max_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : maxRowColSparsity M ≤ max (Fintype.card ι) (Fintype.card κ) := by
  rw [maxRowColSparsity_def, Nat.max_comm (Fintype.card ι)]
  refine max_le_max (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
  · simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card {j : κ | M i j ≠ 0}
  · simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (Matrix.colSparsity M.supportPattern j)

/-- Block-row evaluation of `(A ⊗ₖ B) *ᵥ v`. -/
theorem mulVec_kronecker_apply {α β ι κ : Type*} [Fintype β] [Fintype κ]
    (A : Matrix α β ℝ) (B : Matrix ι κ ℝ) (v : β × κ → ℝ) (a : α) (i : ι) :
    ((A ⊗ₖ B) *ᵥ v) (a, i) = ∑ b : β, A a b * (B *ᵥ fun j ↦ v (b, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, mul_assoc,
    Finset.mul_sum]

/-- Evaluation of `((1 : Matrix α α ℝ) ⊗ₖ B) *ᵥ v` at `(a, i)`. -/
@[scoped simp] theorem one_kronecker_mulVec_apply {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] (B : Matrix ι κ ℝ) (v : α × κ → ℝ) (a : α) (i : ι) :
    (((1 : Matrix α α ℝ) ⊗ₖ B) *ᵥ v) (a, i) = (B *ᵥ fun j ↦ v (a, j)) i := by
  rw [mulVec_kronecker_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Matrix.one_apply_ne (Ne.symm hba)]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Number of nonzeros of the `α × α` identity matrix. -/
@[scoped simp] theorem nnz_one (α : Type*) [Fintype α] [DecidableEq α] :
    (1 : Matrix α α ℝ).nnz = Fintype.card α := by
  have hdiag : Matrix.diagSparsity α = Set.range (fun a : α ↦ (a, a)) := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [Matrix.nnz_def, Matrix.supportPattern_one, hdiag,
    Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_eq_fintype_card]

/-- Multiplicativity of `Matrix.nnz` under Kronecker products over `ℝ`. -/
theorem nnz_kronecker {α β ι κ : Type*} (A : Matrix α β ℝ) (B : Matrix ι κ ℝ) :
    (A ⊗ₖ B).nnz = A.nnz * B.nnz := by
  let e : (α × β) × (ι × κ) ≃ (α × ι) × (β × κ) := Equiv.prodProdProdComm α β ι κ
  have hsupp : (A ⊗ₖ B).supportPattern = e '' (A.supportPattern ×ˢ B.supportPattern) := by
    ext ⟨⟨a, i⟩, ⟨b, j⟩⟩
    exact ⟨fun h ↦ ⟨((a, b), (i, j)), by simpa [mul_ne_zero_iff] using h, rfl⟩,
      fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hm, he⟩ ↦ by cases he; simpa [mul_ne_zero_iff] using hm⟩
  rw [Matrix.nnz_def, Matrix.nnz_def, Matrix.nnz_def, hsupp,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_prod]

/-- Additivity of `Matrix.nnz` under `Matrix.fromRows` over finite index types. -/
theorem nnz_fromRows {ι₁ ι₂ κ : Type*} [Finite ι₁] [Finite ι₂] [Finite κ]
    (M₁ : Matrix ι₁ κ ℝ) (M₂ : Matrix ι₂ κ ℝ) :
    (Matrix.fromRows M₁ M₂).nnz = M₁.nnz + M₂.nnz := by
  let f₁ : ι₁ × κ → (ι₁ ⊕ ι₂) × κ := fun p ↦ (Sum.inl p.1, p.2)
  let f₂ : ι₂ × κ → (ι₁ ⊕ ι₂) × κ := fun p ↦ (Sum.inr p.1, p.2)
  have hf₁ : Function.Injective f₁ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hf₂ : Function.Injective f₂ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hsupp : (Matrix.fromRows M₁ M₂).supportPattern =
      (f₁ '' M₁.supportPattern) ∪ (f₂ '' M₂.supportPattern) := by
    ext ⟨r, j⟩; cases r with
    | inl i₁ =>
      exact ⟨fun h ↦ Or.inl ⟨(i₁, j), h, rfl⟩, fun h ↦ h.elim
        (fun ⟨⟨_, _⟩, hm, he⟩ ↦ by cases he; exact hm) (fun ⟨_, _, he⟩ ↦ by cases he)⟩
    | inr i₂ =>
      exact ⟨fun h ↦ Or.inr ⟨(i₂, j), h, rfl⟩, fun h ↦ h.elim
        (fun ⟨_, _, he⟩ ↦ by cases he) (fun ⟨⟨_, _⟩, hm, he⟩ ↦ by cases he; exact hm)⟩
  have hdisj : Disjoint (f₁ '' M₁.supportPattern) (f₂ '' M₂.supportPattern) := by
    rw [Set.disjoint_iff]; rintro ⟨_, _⟩ ⟨⟨_, _, h₁⟩, ⟨_, _, h₂⟩⟩; rw [← h₁] at h₂; cases h₂
  rw [Matrix.nnz_def, Matrix.nnz_def, Matrix.nnz_def, hsupp,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hf₁, Set.ncard_image_of_injective _ hf₂]

/-- Subadditivity of `Matrix.nnz` over finite sums. -/
theorem nnz_sum_le {γ ι κ : Type*} [Finite ι] [Finite κ] (s : Finset γ)
    (M : γ → Matrix ι κ ℝ) : (∑ g ∈ s, M g).nnz ≤ ∑ g ∈ s, (M g).nnz := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert g s hgs ih =>
    rw [Finset.sum_insert hgs, Finset.sum_insert hgs]
    exact (Matrix.nnz_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem row_ncard_one_kronecker {α ι κ : Type*} [DecidableEq α]
    (B : Matrix ι κ ℝ) (a : α) (i : ι) :
    {p : α × κ | ((1 : Matrix α α ℝ) ⊗ₖ B) (a, i) p ≠ 0}.ncard = {j : κ | B i j ≠ 0}.ncard := by
  have heq : {p : α × κ | ((1 : Matrix α α ℝ) ⊗ₖ B) (a, i) p ≠ 0} =
      (fun j : κ ↦ (a, j)) '' {j : κ | B i j ≠ 0} := by
    ext ⟨a', j⟩; by_cases ha : a = a'
    · subst ha; simp
    · simp [Matrix.one_apply_ne ha, ha]
  rw [heq, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]

private theorem col_ncard_one_kronecker {α ι κ : Type*} [DecidableEq α]
    (B : Matrix ι κ ℝ) (a : α) (j : κ) :
    (Matrix.colSparsity ((1 : Matrix α α ℝ) ⊗ₖ B).supportPattern (a, j)).ncard =
      (Matrix.colSparsity B.supportPattern j).ncard := by
  have heq : Matrix.colSparsity ((1 : Matrix α α ℝ) ⊗ₖ B).supportPattern (a, j) =
      (fun i : ι ↦ (a, i)) '' Matrix.colSparsity B.supportPattern j := by
    ext ⟨a', i⟩; by_cases ha : a' = a
    · subst ha; simp
    · have hne : a ≠ a' := Ne.symm ha; simp [Matrix.one_apply_ne ha, hne]
  rw [heq, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]

/-- Tensoring on the left with `1` does not increase `maxRowColSparsity`. -/
theorem maxRowColSparsity_one_kronecker_le {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    maxRowColSparsity ((1 : Matrix α α ℝ) ⊗ₖ B) ≤ maxRowColSparsity B := by
  rw [maxRowColSparsity_def]
  refine max_le (Finset.sup_le fun ⟨a, i⟩ _ ↦ ?_) (Finset.sup_le fun ⟨a, j⟩ _ ↦ ?_)
  · rw [row_ncard_one_kronecker]; exact row_ncard_le_maxRowColSparsity B i
  · rw [col_ncard_one_kronecker]; exact col_ncard_le_maxRowColSparsity B j

@[simp] theorem maxRowColSparsity_one_kronecker {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    maxRowColSparsity ((1 : Matrix α α ℝ) ⊗ₖ B) = maxRowColSparsity B := by
  refine le_antisymm (maxRowColSparsity_one_kronecker_le B) ?_
  obtain ⟨a₀⟩ := ‹Nonempty α›; rw [maxRowColSparsity_def]
  refine max_le (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
  · rw [← row_ncard_one_kronecker (α := α) B a₀ i]; exact row_ncard_le_maxRowColSparsity _ (a₀, i)
  · rw [← col_ncard_one_kronecker (α := α) B a₀ j]; exact col_ncard_le_maxRowColSparsity _ (a₀, j)

/-! ### 2. Kronecker-Product Matrix Assembly and Discrete Allen–Cahn LP -/

/-- Superdiagonal `N × N` Jordan nilpotent matrix `\mathbb{J}_N(0)`. -/
def jordanNilpotent (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦ if p.1 + 1 = q.1 then 1 else 0

theorem jordanNilpotent_def (N : ℕ) :
    jordanNilpotent N = Matrix.of fun p q ↦ if p.1 + 1 = q.1 then 1 else 0 := by rfl

@[simp] theorem jordanNilpotent_apply (N : ℕ) (p q : Fin N) :
    jordanNilpotent N p q = if p.1 + 1 = q.1 then 1 else 0 := by rfl

@[simp] theorem nnz_jordanNilpotent (N : ℕ) : (jordanNilpotent N).nnz = N - 1 := by
  cases N with
  | zero =>
    have h0 : jordanNilpotent 0 = 0 := by ext p; exact Fin.elim0 p
    simp [h0]
  | succ m =>
    have hsupp : (jordanNilpotent (m + 1)).supportPattern =
        Set.range (fun i : Fin m ↦ (i.castSucc, i.succ)) := by
      ext ⟨p, q⟩
      simp only [Matrix.mem_supportPattern_iff, jordanNilpotent_apply, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, Decidable.not_not, Set.mem_range]
      exact ⟨fun hpq ↦ ⟨⟨p.1, by omega⟩, by ext <;> simp [hpq]⟩, fun ⟨i, hi⟩ ↦ by cases hi; simp⟩
    rw [Matrix.nnz_def, hsupp, Set.ncard_range_of_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.add_sub_cancel]
    exact fun _ _ h ↦ Fin.castSucc_injective m (Prod.mk.inj h).1

/-- 1D periodic wrap-around matrix with entry `1` at `(Nx - 1, 0)`. -/
def boundaryPlusMatrix (Nx : ℕ) : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun p q ↦ if p.1 + 1 = Nx ∧ q.1 = 0 then 1 else 0

@[simp] theorem boundaryPlusMatrix_apply (Nx : ℕ) (p q : Fin Nx) :
    boundaryPlusMatrix Nx p q = if p.1 + 1 = Nx ∧ q.1 = 0 then 1 else 0 := by rfl

/-- 1D periodic forward shift matrix on `Fin Nx`. -/
def periodicPlusMatrix (Nx : ℕ) : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun p q ↦ if (p.1 + 1) % Nx = q.1 then 1 else 0

theorem periodicPlusMatrix_def (Nx : ℕ) :
    periodicPlusMatrix Nx = Matrix.of fun p q ↦ if (p.1 + 1) % Nx = q.1 then 1 else 0 := by rfl

@[simp] theorem periodicPlusMatrix_apply (Nx : ℕ) (p q : Fin Nx) :
    periodicPlusMatrix Nx p q = if (p.1 + 1) % Nx = q.1 then 1 else 0 := by rfl

/-- Decomposition of `periodicPlusMatrix` into `jordanNilpotent` plus `boundaryPlusMatrix`. -/
theorem periodicPlusMatrix_eq_jordanNilpotent_add_boundaryPlusMatrix (Nx : ℕ) :
    periodicPlusMatrix Nx = jordanNilpotent Nx + boundaryPlusMatrix Nx := by
  ext p q
  simp only [periodicPlusMatrix_apply, Matrix.add_apply, jordanNilpotent_apply,
    boundaryPlusMatrix_apply]
  have hp : p.1 < Nx := p.2; have hq : q.1 < Nx := q.2
  by_cases hlt : p.1 + 1 < Nx
  · rw [Nat.mod_eq_of_lt hlt]; split_ifs <;> first | omega | norm_num
  · have heq : p.1 + 1 = Nx := by omega
    rw [heq, Nat.mod_self]; split_ifs <;> first | omega | norm_num

/-- Multi-dimensional interior directional Jordan shift `\mathbb{K}_{Nx^d}^i(0)`. -/
def dirJordanMatrix (d Nx : ℕ) (i : Fin d) : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ :=
  Matrix.of fun k k' ↦ ∏ m : Fin d,
    if m = i then jordanNilpotent Nx (k m) (k' m) else (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m)

@[simp] theorem dirJordanMatrix_apply (d Nx : ℕ) (i : Fin d) (k k' : SpaceGrid d Nx) :
    dirJordanMatrix d Nx i k k' = ∏ m : Fin d,
      if m = i then jordanNilpotent Nx (k m) (k' m)
      else (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m) := by rfl

/-- Multi-dimensional directional periodic boundary matrix `\mathbb{R}^i_+`. -/
def dirBoundaryPlusMatrix (d Nx : ℕ) (i : Fin d) : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ :=
  Matrix.of fun k k' ↦ ∏ m : Fin d,
    if m = i then boundaryPlusMatrix Nx (k m) (k' m)
    else (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m)

/-- Multi-dimensional periodic forward shift matrix `\mathbb{K}_{Nx^d}^i(0) + \mathbb{R}^i_+`. -/
def dirPlusMatrix (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ :=
  Matrix.of fun k k' ↦ if k' = periodicShiftPlus i k then 1 else 0

/-- Multi-dimensional periodic backward shift matrix `\mathbb{K}_{Nx^d}^i(0)^T + \mathbb{R}^i_-`. -/
def dirMinusMatrix (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ :=
  Matrix.of fun k k' ↦ if k' = periodicShiftMinus i k then 1 else 0

theorem dirPlusMatrix_def (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    dirPlusMatrix d Nx i = Matrix.of fun k k' ↦ if k' = periodicShiftPlus i k then 1 else 0 := by
  rfl

theorem dirMinusMatrix_def (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    dirMinusMatrix d Nx i = Matrix.of fun k k' ↦ if k' = periodicShiftMinus i k then 1 else 0 := by
  rfl

@[simp] theorem dirPlusMatrix_apply (d Nx : ℕ) [NeZero Nx] (i : Fin d) (k k' : SpaceGrid d Nx) :
    dirPlusMatrix d Nx i k k' = if k' = periodicShiftPlus i k then 1 else 0 := by rfl

@[simp] theorem dirMinusMatrix_apply (d Nx : ℕ) [NeZero Nx] (i : Fin d) (k k' : SpaceGrid d Nx) :
    dirMinusMatrix d Nx i k k' = if k' = periodicShiftMinus i k then 1 else 0 := by rfl

/-- Decomposition of `dirPlusMatrix` into `dirJordanMatrix` plus `dirBoundaryPlusMatrix`. -/
theorem dirPlusMatrix_eq_dirJordanMatrix_add_dirBoundaryPlusMatrix (d Nx : ℕ) [NeZero Nx]
    (i : Fin d) :
    dirPlusMatrix d Nx i = dirJordanMatrix d Nx i + dirBoundaryPlusMatrix d Nx i := by
  ext k k'
  have hsplit : ∀ M : Matrix (Fin Nx) (Fin Nx) ℝ,
      (∏ m : Fin d, if m = i then M (k m) (k' m)
        else (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m)) =
      M (k i) (k' i) * ∏ m ∈ Finset.univ.erase i,
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m) := fun M ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1; refine Finset.prod_congr rfl fun m hm ↦ ?_
    simp [Finset.ne_of_mem_erase hm]
  change (if k' = periodicShiftPlus i k then (1 : ℝ) else 0) =
    (∏ m : Fin d, if m = i then jordanNilpotent Nx (k m) (k' m)
      else (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m)) +
    (∏ m : Fin d, if m = i then boundaryPlusMatrix Nx (k m) (k' m)
      else (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m))
  rw [hsplit (jordanNilpotent Nx), hsplit (boundaryPlusMatrix Nx), ← add_mul, ← Matrix.add_apply,
    ← periodicPlusMatrix_eq_jordanNilpotent_add_boundaryPlusMatrix]
  by_cases hk : k' = periodicShiftPlus i k
  · subst hk; simp only [↓reduceIte, periodicPlusMatrix_apply, periodicShiftPlus_apply_same,
      one_mul]
    symm; refine Finset.prod_eq_one fun m hm ↦ ?_
    rw [periodicShiftPlus_apply_of_ne i m k (Finset.ne_of_mem_erase hm), Matrix.one_apply_eq]
  · simp only [hk, ↓reduceIte]
    by_cases h1 : ((k i).1 + 1) % Nx = (k' i).1
    · obtain ⟨m, hm, hkm⟩ : ∃ m ≠ i, k m ≠ k' m := by
        by_contra hall
        apply hk; ext m
        by_cases hmi : m = i
        · subst hmi; simp [h1.symm]
        · have heqm : k m = k' m := Decidable.byContradiction fun hne ↦ hall ⟨m, hmi, hne⟩
          rw [periodicShiftPlus_apply_of_ne i m k hmi, heqm]
      symm; exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩) (Matrix.one_apply_ne hkm))
    · simp [periodicPlusMatrix_apply, h1]

/-- `dirMinusMatrix` is the transpose of `dirPlusMatrix`. -/
theorem dirMinusMatrix_eq_transpose (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    dirMinusMatrix d Nx i = (dirPlusMatrix d Nx i)ᵀ := by
  ext k k'
  have hiff : (k' = periodicShiftMinus i k) = (k = periodicShiftPlus i k') :=
    propext ⟨fun h ↦ by rw [h, periodicShiftPlus_periodicShiftMinus],
      fun h ↦ by rw [h, periodicShiftMinus_periodicShiftPlus]⟩
  simp only [dirMinusMatrix_apply, Matrix.transpose_apply, dirPlusMatrix_apply, hiff]

@[simp] theorem dirPlusMatrix_mulVec_apply {d Nx : ℕ} [NeZero Nx] (i : Fin d)
    (v : SpaceGrid d Nx → ℝ) (k : SpaceGrid d Nx) :
    (dirPlusMatrix d Nx i *ᵥ v) k = v (periodicShiftPlus i k) := by simp [Matrix.mulVec, dotProduct]

@[simp] theorem dirMinusMatrix_mulVec_apply {d Nx : ℕ} [NeZero Nx] (i : Fin d)
    (v : SpaceGrid d Nx → ℝ) (k : SpaceGrid d Nx) :
    (dirMinusMatrix d Nx i *ᵥ v) k = v (periodicShiftMinus i k) := by
  simp [Matrix.mulVec, dotProduct]

@[simp] theorem nnz_dirPlusMatrix (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    (dirPlusMatrix d Nx i).nnz = Nx ^ d := by
  have hsupp : (dirPlusMatrix d Nx i).supportPattern =
      Set.range (fun k : SpaceGrid d Nx ↦ (k, periodicShiftPlus i k)) := by
    ext ⟨k, k'⟩; simp [eq_comm]
  rw [Matrix.nnz_def, hsupp, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1),
    Nat.card_eq_fintype_card, card_spaceGrid]

@[simp] theorem nnz_dirMinusMatrix (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    (dirMinusMatrix d Nx i).nnz = Nx ^ d := by
  rw [dirMinusMatrix_eq_transpose, Matrix.nnz_transpose, nnz_dirPlusMatrix]

/-- Phase-cell Lax–Friedrichs numerical viscosity `ε_l = (1 / 2) * hx * ρ(K_ξ^l)` determined by
spatial mesh size `hx` and maximum absolute characteristic speed `ρMax`. -/
noncomputable def laxFriedrichsViscosity {n Nξ : ℕ} (hx : ℝ) (ρMax : PhaseGrid n Nξ → ℝ)
    (l : PhaseGrid n Nξ) : ℝ :=
  (1 / 2 : ℝ) * hx * ρMax l

@[simp] theorem laxFriedrichsViscosity_apply {n Nξ : ℕ} (hx : ℝ) (ρMax : PhaseGrid n Nξ → ℝ)
    (l : PhaseGrid n Nξ) :
    laxFriedrichsViscosity hx ρMax l = (1 / 2 : ℝ) * hx * ρMax l := by rfl

/-- Backward directional Lax–Friedrichs stencil coefficient `a_l^{(i)}`. -/
noncomputable def stencilA {d n Nξ : ℕ} (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (i : Fin d) (a : Fin n) (l : PhaseGrid n Nξ) : ℝ :=
  -fAvg l a i * (dt / (2 * hx)) - εVisc l * uAvg l a * (dt / hx ^ 2)

/-- Forward directional Lax–Friedrichs stencil coefficient `c_l^{(i)}`. -/
noncomputable def stencilC {d n Nξ : ℕ} (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (i : Fin d) (a : Fin n) (l : PhaseGrid n Nξ) : ℝ :=
  fAvg l a i * (dt / (2 * hx)) - εVisc l * uAvg l a * (dt / hx ^ 2)

/-- Central Lax–Friedrichs stencil coefficient `b_l` (keeping `-uAvg` outside `∑ i : Fin d`). -/
noncomputable def stencilB {n Nξ : ℕ} (d : ℕ) (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (a : Fin n) (l : PhaseGrid n Nξ) : ℝ :=
  -uAvg l a + 2 * (d : ℝ) * εVisc l * uAvg l a * (dt / hx ^ 2)

theorem stencilA_def {d n Nξ : ℕ} (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (i : Fin d) (a : Fin n) (l : PhaseGrid n Nξ) :
    stencilA dt hx uAvg fAvg εVisc i a l =
      -fAvg l a i * (dt / (2 * hx)) - εVisc l * uAvg l a * (dt / hx ^ 2) := by rfl

theorem stencilC_def {d n Nξ : ℕ} (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (i : Fin d) (a : Fin n) (l : PhaseGrid n Nξ) :
    stencilC dt hx uAvg fAvg εVisc i a l =
      fAvg l a i * (dt / (2 * hx)) - εVisc l * uAvg l a * (dt / hx ^ 2) := by rfl

theorem stencilB_def {n Nξ : ℕ} (d : ℕ) (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (a : Fin n) (l : PhaseGrid n Nξ) :
    stencilB d dt hx uAvg εVisc a l =
      -uAvg l a + 2 * (d : ℝ) * εVisc l * uAvg l a * (dt / hx ^ 2) := by rfl

/-- Single-step column index type `SpaceGrid d Nx × PhaseGrid n Nξ`. -/
abbrev DetSingleCol (d n Nx Nξ : ℕ) : Type := SpaceGrid d Nx × PhaseGrid n Nξ

/-- Single-step row index type `(SpaceGrid d Nx × Unit) ⊕ (SpaceGrid d Nx × Fin n)`. -/
abbrev DetSingleRow (d n Nx : ℕ) : Type := (SpaceGrid d Nx × Unit) ⊕ (SpaceGrid d Nx × Fin n)

/-- Column count `Nx ^ d * Nξ ^ n` of `DetSingleCol d n Nx Nξ`. -/
theorem card_detSingleCol (d n Nx Nξ : ℕ) :
    Fintype.card (DetSingleCol d n Nx Nξ) = Nx ^ d * Nξ ^ n := by simp [DetSingleCol]

/-- Row count `Nx ^ d * (1 + n)` of `DetSingleRow d n Nx`. -/
theorem card_detSingleRow (d n Nx : ℕ) :
    Fintype.card (DetSingleRow d n Nx) = Nx ^ d * (1 + n) := by simp [DetSingleRow]; ring

/-- Single-step discrete entropy objective vector `\widetilde{\Xi}`. -/
def detSingleStepXi {n Nξ : ℕ} (d Nx : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ) :
    DetSingleCol d n Nx Nξ → ℝ := fun kl ↦ ηAvg kl.2

@[simp] theorem detSingleStepXi_apply {n Nξ : ℕ} (d Nx : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ)
    (kl : DetSingleCol d n Nx Nξ) : detSingleStepXi d Nx ηAvg kl = ηAvg kl.2 := by rfl

/-- Kronecker-product representation `\mathbf{1}_{1 × Nx^d} ⊗ η_{Nξ^n}` of `detSingleStepXi`. -/
theorem detSingleStepXi_eq_kronecker {n Nξ : ℕ} (d Nx : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ)
    (kl : DetSingleCol d n Nx Nξ) :
    detSingleStepXi d Nx ηAvg kl =
      ((Matrix.of fun (_ : Unit) (_ : SpaceGrid d Nx) ↦ (1 : ℝ)) ⊗ₖ
        Matrix.of fun (_ : Unit) (l : PhaseGrid n Nξ) ↦ ηAvg l) ((), ()) kl := by
  simp [detSingleStepXi_apply]

/-- Single-step normalization block `\widetilde{A} = \mathbb{I}_{Nx^d} ⊗ \mathbf{1}_{1×Nξ^n}`. -/
def detSingleStepA (d n Nx Nξ : ℕ) :
    Matrix (SpaceGrid d Nx × Unit) (DetSingleCol d n Nx Nξ) ℝ :=
  (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
    Matrix.of fun (_ : Unit) (_ : PhaseGrid n Nξ) ↦ (1 : ℝ)

theorem detSingleStepA_def (d n Nx Nξ : ℕ) :
    detSingleStepA d n Nx Nξ =
      (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
        Matrix.of fun (_ : Unit) (_ : PhaseGrid n Nξ) ↦ (1 : ℝ) := by rfl

/-- Single-step moment block `\widetilde{B} = \mathbb{I}_{Nx^d} ⊗ u_{Nξ^n}`. -/
def detSingleStepB {n Nξ : ℕ} (d Nx : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ :=
  (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ Matrix.of fun a l ↦ uAvg l a

theorem detSingleStepB_def {n Nξ : ℕ} (d Nx : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    detSingleStepB d Nx uAvg =
      (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ Matrix.of fun a l ↦ uAvg l a := by rfl

/-- Single-step explicit Lax–Friedrichs transport-viscosity block `\widetilde{D}` under periodic
boundary conditions (see `detSingleStepDWithBoundary` in `FiniteVolumeBoundaryLP.lean` for the
arbitrary boundary-matrix formulation `R` of Section 2.3). -/
noncomputable def detSingleStepD {d n Nξ : ℕ} (Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ :=
  (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ Matrix.of (stencilB d dt hx uAvg εVisc) +
    ∑ i : Fin d,
      (dirMinusMatrix d Nx i ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
        dirPlusMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i))

theorem detSingleStepD_def {d n Nξ : ℕ} (Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    detSingleStepD Nx dt hx uAvg fAvg εVisc =
      (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ Matrix.of (stencilB d dt hx uAvg εVisc) +
        ∑ i : Fin d,
          (dirMinusMatrix d Nx i ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
            dirPlusMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i)) := by rfl

/-- Single-step stacked constraint matrix `\widetilde{M} = (\widetilde{A}; \widetilde{B})`. -/
def detSingleStepM {n Nξ : ℕ} (d Nx : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    Matrix (DetSingleRow d n Nx) (DetSingleCol d n Nx Nξ) ℝ :=
  Matrix.fromRows (detSingleStepA d n Nx Nξ) (detSingleStepB d Nx uAvg)

theorem detSingleStepM_def {n Nξ : ℕ} (d Nx : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    detSingleStepM d Nx uAvg =
      Matrix.fromRows (detSingleStepA d n Nx Nξ) (detSingleStepB d Nx uAvg) := by rfl

@[simp] theorem detSingleStepA_mulVec_apply {d n Nx Nξ : ℕ} (F : DetSingleCol d n Nx Nξ → ℝ)
    (k : SpaceGrid d Nx) (u : Unit) :
    (detSingleStepA d n Nx Nξ *ᵥ F) (k, u) = ∑ l : PhaseGrid n Nξ, F (k, l) := by
  rw [detSingleStepA_def, one_kronecker_mulVec_apply]; simp [Matrix.mulVec, dotProduct]

@[simp] theorem detSingleStepB_mulVec_apply {d n Nx Nξ : ℕ} (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (F : DetSingleCol d n Nx Nξ → ℝ) (k : SpaceGrid d Nx) (a : Fin n) :
    (detSingleStepB d Nx uAvg *ᵥ F) (k, a) = ∑ l : PhaseGrid n Nξ, uAvg l a * F (k, l) := by
  rw [detSingleStepB_def, one_kronecker_mulVec_apply]; simp [Matrix.mulVec, dotProduct]

theorem detSingleStepD_mulVec_apply {d n Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F : DetSingleCol d n Nx Nξ → ℝ)
    (k : SpaceGrid d Nx) (a : Fin n) :
    (detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ F) (k, a) =
      (∑ l : PhaseGrid n Nξ, stencilB d dt hx uAvg εVisc a l * F (k, l)) +
        ∑ i : Fin d,
          ((∑ l : PhaseGrid n Nξ,
              stencilA dt hx uAvg fAvg εVisc i a l * F (periodicShiftMinus i k, l)) +
            ∑ l : PhaseGrid n Nξ,
              stencilC dt hx uAvg fAvg εVisc i a l * F (periodicShiftPlus i k, l)) := by
  rw [detSingleStepD_def, Matrix.add_mulVec, Pi.add_apply, one_kronecker_mulVec_apply]
  refine congrArg₂ (· + ·) (by simp [Matrix.mulVec, dotProduct]) ?_
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.add_mulVec, Pi.add_apply, mulVec_kronecker_apply, mulVec_kronecker_apply,
    Finset.sum_eq_single (periodicShiftMinus i k), Finset.sum_eq_single (periodicShiftPlus i k)]
  · simp [Matrix.mulVec, dotProduct]
  · intro k' _ hk'; simp [dirPlusMatrix_apply, hk']
  · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro k' _ hk'; simp [dirMinusMatrix_apply, hk']
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- All-time-steps column index type `Fin Nt × DetSingleCol d n Nx Nξ`. -/
abbrev DetAllCol (d n Nt Nx Nξ : ℕ) : Type := Fin Nt × DetSingleCol d n Nx Nξ

/-- All-time-steps row index type `(Fin Nt × (SpaceGrid d Nx × Unit)) ⊕
(Fin Nt × (SpaceGrid d Nx × Fin n))`. -/
abbrev DetAllRow (d n Nt Nx : ℕ) : Type :=
  (Fin Nt × (SpaceGrid d Nx × Unit)) ⊕ (Fin Nt × (SpaceGrid d Nx × Fin n))

/-- Row count `r = Nt * Nx ^ d * (1 + n)` of `DetAllRow d n Nt Nx`. -/
theorem card_detAllRow (d n Nt Nx : ℕ) :
    Fintype.card (DetAllRow d n Nt Nx) = Nt * Nx ^ d * (1 + n) := by simp [DetAllRow]; ring

/-- Column count `s = Nt * Nx ^ d * Nξ ^ n` of `DetAllCol d n Nt Nx Nξ`. -/
theorem card_detAllCol (d n Nt Nx Nξ : ℕ) :
    Fintype.card (DetAllCol d n Nt Nx Nξ) = Nt * Nx ^ d * Nξ ^ n := by simp [DetAllCol, mul_assoc]

/-- All-time-steps discrete entropy vector `\Xi = \mathbf{1}_{1×Nt} ⊗ \widetilde{\Xi}`. -/
def detAllStepXi {n Nξ : ℕ} (d Nt Nx : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ) :
    DetAllCol d n Nt Nx Nξ → ℝ := fun jkl ↦ ηAvg jkl.2.2

@[simp] theorem detAllStepXi_apply {n Nξ : ℕ} (d Nt Nx : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ)
    (jkl : DetAllCol d n Nt Nx Nξ) : detAllStepXi d Nt Nx ηAvg jkl = ηAvg jkl.2.2 := by rfl

/-- All-time-steps normalization block `A = \mathbb{I}_{Nt} ⊗ \widetilde{A}`. -/
def detAllStepA (d n Nt Nx Nξ : ℕ) :
    Matrix (Fin Nt × (SpaceGrid d Nx × Unit)) (DetAllCol d n Nt Nx Nξ) ℝ :=
  (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepA d n Nx Nξ

theorem detAllStepA_def (d n Nt Nx Nξ : ℕ) :
    detAllStepA d n Nt Nx Nξ = (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepA d n Nx Nξ := by
  rfl

/-- All-time-steps conservation block
`B = \mathbb{J}_{Nt}(0)^T ⊗ \widetilde{D} + \mathbb{I}_{Nt} ⊗ \widetilde{B}`. -/
noncomputable def detAllStepB {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Matrix (Fin Nt × (SpaceGrid d Nx × Fin n)) (DetAllCol d n Nt Nx Nξ) ℝ :=
  (jordanNilpotent Nt)ᵀ ⊗ₖ detSingleStepD Nx dt hx uAvg fAvg εVisc +
    (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepB d Nx uAvg

theorem detAllStepB_def {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    detAllStepB Nt Nx dt hx uAvg fAvg εVisc =
      (jordanNilpotent Nt)ᵀ ⊗ₖ detSingleStepD Nx dt hx uAvg fAvg εVisc +
        (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepB d Nx uAvg := by rfl

/-- Full space-time Kronecker LP constraint matrix `M = (A; B)`. -/
noncomputable def detAllStepMatrix {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Matrix (DetAllRow d n Nt Nx) (DetAllCol d n Nt Nx Nξ) ℝ :=
  Matrix.fromRows (detAllStepA d n Nt Nx Nξ) (detAllStepB Nt Nx dt hx uAvg fAvg εVisc)

theorem detAllStepMatrix_def {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc =
      Matrix.fromRows (detAllStepA d n Nt Nx Nξ) (detAllStepB Nt Nx dt hx uAvg fAvg εVisc) := by
  rfl

/-- Right-hand side vector for `detAllStepMatrix` (with `-\widetilde{D} F0` at `j = 0`). -/
noncomputable def detAllStepRHS {d n Nx Nξ : ℕ} [NeZero Nx] (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : DetSingleCol d n Nx Nξ → ℝ) :
    DetAllRow d n Nt Nx → ℝ
  | Sum.inl _ => 1
  | Sum.inr (j, ka) =>
      if j.1 = 0 then -(detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ F0) ka else 0

@[simp] theorem detAllStepRHS_inl {d n Nx Nξ : ℕ} [NeZero Nx] (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : DetSingleCol d n Nx Nξ → ℝ)
    (r : Fin Nt × (SpaceGrid d Nx × Unit)) :
    detAllStepRHS Nt dt hx uAvg fAvg εVisc F0 (Sum.inl r) = 1 := by rfl

@[simp] theorem detAllStepRHS_inr {d n Nx Nξ : ℕ} [NeZero Nx] (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : DetSingleCol d n Nx Nξ → ℝ)
    (j : Fin Nt) (ka : SpaceGrid d Nx × Fin n) :
    detAllStepRHS Nt dt hx uAvg fAvg εVisc F0 (Sum.inr (j, ka)) =
      if j.1 = 0 then -(detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ F0) ka else 0 := by rfl

/-- Cell-level Lax–Friedrichs finite-volume conservation residual. -/
noncomputable def laxFriedrichsCellResidual {d n Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (Fprev Fnext : DetSingleCol d n Nx Nξ → ℝ)
    (k : SpaceGrid d Nx) (a : Fin n) : ℝ :=
  ∑ l : PhaseGrid n Nξ,
    (uAvg l a * ((Fnext (k, l) - Fprev (k, l)) / dt) +
      ∑ i : Fin d,
        (fAvg l a i *
            ((Fprev (periodicShiftPlus i k, l) - Fprev (periodicShiftMinus i k, l)) / (2 * hx)) -
          εVisc l * uAvg l a *
            ((Fprev (periodicShiftPlus i k, l) - 2 * Fprev (k, l) +
              Fprev (periodicShiftMinus i k, l)) / hx ^ 2)))

theorem laxFriedrichsCellResidual_def {d n Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (Fprev Fnext : DetSingleCol d n Nx Nξ → ℝ)
    (k : SpaceGrid d Nx) (a : Fin n) :
    laxFriedrichsCellResidual dt hx uAvg fAvg εVisc Fprev Fnext k a =
      ∑ l : PhaseGrid n Nξ,
        (uAvg l a * ((Fnext (k, l) - Fprev (k, l)) / dt) +
          ∑ i : Fin d,
            (fAvg l a i *
                ((Fprev (periodicShiftPlus i k, l) -
                  Fprev (periodicShiftMinus i k, l)) / (2 * hx)) -
              εVisc l * uAvg l a *
                ((Fprev (periodicShiftPlus i k, l) - 2 * Fprev (k, l) +
                  Fprev (periodicShiftMinus i k, l)) / hx ^ 2))) := by rfl

/-- Previous time-slice `F^{j-1}` of `F : DetAllCol d n Nt Nx Nξ → ℝ` (equal to `F0` at `j = 0`). -/
def prevTimeSlice {d n Nt Nx Nξ : ℕ} (F0 : DetSingleCol d n Nx Nξ → ℝ)
    (F : DetAllCol d n Nt Nx Nξ → ℝ) (j : Fin Nt) : DetSingleCol d n Nx Nξ → ℝ :=
  if hj : j.1 = 0 then F0 else fun kl ↦ F (⟨j.1 - 1, by omega⟩, kl)

@[simp] theorem prevTimeSlice_of_zero {d n Nt Nx Nξ : ℕ} (F0 : DetSingleCol d n Nx Nξ → ℝ)
    (F : DetAllCol d n Nt Nx Nξ → ℝ) (j : Fin Nt) (hj : j.1 = 0) :
    prevTimeSlice F0 F j = F0 := by simp [prevTimeSlice, hj]

/-- Evaluation of `prevTimeSlice` at positive time-step index `j.1 ≠ 0`. -/
theorem prevTimeSlice_of_ne_zero {d n Nt Nx Nξ : ℕ} (F0 : DetSingleCol d n Nx Nξ → ℝ)
    (F : DetAllCol d n Nt Nx Nξ → ℝ) (j : Fin Nt) (hj : j.1 ≠ 0) :
    prevTimeSlice F0 F j = fun kl ↦ F (⟨j.1 - 1, by omega⟩, kl) := by simp [prevTimeSlice, hj]

/-- Discrete 1D Allen–Cahn finite-volume residual on a periodic grid. -/
noncomputable def allenCahnCellResidual {Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg dGAvg : Fin Nξ → ℝ) (Fprev Fnext : Fin Nx × Fin Nξ → ℝ) (k : Fin Nx) : ℝ :=
  let kPlus : Fin Nx := ⟨(k.1 + 1) % Nx, Nat.mod_lt _ (NeZero.pos Nx)⟩
  let kMinus : Fin Nx := ⟨(k.1 + Nx - 1) % Nx, Nat.mod_lt _ (NeZero.pos Nx)⟩
  ∑ l : Fin Nξ,
    (uAvg l * ((Fnext (k, l) - Fprev (k, l)) / dt) -
      uAvg l * ((Fprev (kPlus, l) - 2 * Fprev (k, l) + Fprev (kMinus, l)) / hx ^ 2) +
      dGAvg l * Fprev (k, l))

/-- Discrete 1D Allen–Cahn regularized potential objective
`\sum_{k, l} \overline{\widetilde{G}}_l F_{kl}^j`. -/
def allenCahnStepObjective {Nx Nξ : ℕ} (gTildeAvg : Fin Nξ → ℝ) (Fj : Fin Nx × Fin Nξ → ℝ) : ℝ :=
  ∑ k : Fin Nx, ∑ l : Fin Nξ, gTildeAvg l * Fj (k, l)

/-- Feasible discrete Allen–Cahn Young-measure trajectory across `Nt` time steps. -/
def IsDiscreteAllenCahnTrajectory {Nt Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg dGAvg : Fin Nξ → ℝ) (F : Fin (Nt + 1) → Fin Nx × Fin Nξ → ℝ) : Prop :=
  (∀ j k l, 0 ≤ F j (k, l)) ∧ (∀ j k, ∑ l : Fin Nξ, F j (k, l) = 1) ∧
    ∀ (j : Fin Nt) (k : Fin Nx),
      allenCahnCellResidual dt hx uAvg dGAvg (F j.castSucc) (F j.succ) k = 0

theorem isDiscreteAllenCahnTrajectory_def {Nt Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg dGAvg : Fin Nξ → ℝ) (F : Fin (Nt + 1) → Fin Nx × Fin Nξ → ℝ) :
    IsDiscreteAllenCahnTrajectory dt hx uAvg dGAvg F =
      ((∀ j k l, 0 ≤ F j (k, l)) ∧ (∀ j k, ∑ l : Fin Nξ, F j (k, l) = 1) ∧
        ∀ (j : Fin Nt) (k : Fin Nx),
          allenCahnCellResidual dt hx uAvg dGAvg (F j.castSucc) (F j.succ) k = 0) := by rfl

/-- Spatially homogeneous stationary distributions with `∑ l, dGAvg l * w l = 0` (including
double-well equilibrium mixtures) satisfy `IsDiscreteAllenCahnTrajectory`. -/
theorem isDiscreteAllenCahnTrajectory_const_of_equilibrium (Nt Nx Nξ : ℕ) [NeZero Nx]
    (dt hx : ℝ) (uAvg dGAvg w : Fin Nξ → ℝ) (hw_nn : ∀ l, 0 ≤ w l)
    (hw_sum : ∑ l : Fin Nξ, w l = 1) (hw_eq : ∑ l : Fin Nξ, dGAvg l * w l = 0) :
    IsDiscreteAllenCahnTrajectory (Nt := Nt) (Nx := Nx) dt hx uAvg dGAvg (fun _ kl ↦ w kl.2) := by
  refine ⟨fun _ _ l ↦ hw_nn l, fun _ _ ↦ hw_sum, fun _ _ ↦ ?_⟩
  simp only [allenCahnCellResidual]; convert hw_eq using 2; ring

/-! ### 3. Primal Feasibility Equivalence, Feasible `ℓ¹`-Norm, `nnz`, and Sparsity Bounds -/

/-- Single-step matrix balance `B̃ F^{j+1} + D̃ F^j` equals `dt` times
`laxFriedrichsCellResidual`. -/
theorem detSingleStep_mulVec_eq_dt_mul_residual {d n Nx Nξ : ℕ} [NeZero Nx] {dt hx : ℝ}
    (hdt : 0 < dt) (hhx : 0 < hx) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (Fprev Fnext : DetSingleCol d n Nx Nξ → ℝ) (k : SpaceGrid d Nx) (a : Fin n) :
    (detSingleStepB d Nx uAvg *ᵥ Fnext + detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ Fprev) (k, a) =
      dt * laxFriedrichsCellResidual dt hx uAvg fAvg εVisc Fprev Fnext k a := by
  have hdt0 : dt ≠ 0 := hdt.ne'; have hhx0 : hx ≠ 0 := hhx.ne'
  rw [Pi.add_apply, detSingleStepB_mulVec_apply, detSingleStepD_mulVec_apply,
    laxFriedrichsCellResidual_def, Finset.mul_sum]
  have hcomm :
      (∑ i : Fin d, ((∑ l : PhaseGrid n Nξ,
          stencilA dt hx uAvg fAvg εVisc i a l * Fprev (periodicShiftMinus i k, l)) +
        ∑ l : PhaseGrid n Nξ,
          stencilC dt hx uAvg fAvg εVisc i a l * Fprev (periodicShiftPlus i k, l))) =
      ∑ l : PhaseGrid n Nξ, ∑ i : Fin d,
        (stencilA dt hx uAvg fAvg εVisc i a l * Fprev (periodicShiftMinus i k, l) +
          stencilC dt hx uAvg fAvg εVisc i a l * Fprev (periodicShiftPlus i k, l)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib.symm
  rw [hcomm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcent : stencilB d dt hx uAvg εVisc a l * Fprev (k, l) =
      -uAvg l a * Fprev (k, l) +
        ∑ _i : Fin d, 2 * εVisc l * uAvg l a * (dt / hx ^ 2) * Fprev (k, l) := by
    simp [stencilB_def, mul_assoc, mul_left_comm, mul_comm]; ring
  rw [hcent, add_assoc, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have htime : dt * (uAvg l a * ((Fnext (k, l) - Fprev (k, l)) / dt)) =
      uAvg l a * Fnext (k, l) + -uAvg l a * Fprev (k, l) := by field_simp [hdt0]; ring
  rw [htime, add_assoc]; congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [stencilA_def, stencilC_def]; field_simp [hhx0]; ring

@[simp] theorem detAllStepA_mulVec_apply {d n Nt Nx Nξ : ℕ} (F : DetAllCol d n Nt Nx Nξ → ℝ)
    (j : Fin Nt) (k : SpaceGrid d Nx) (u : Unit) :
    (detAllStepA d n Nt Nx Nξ *ᵥ F) (j, (k, u)) = ∑ l : PhaseGrid n Nξ, F (j, (k, l)) := by
  rw [detAllStepA_def, one_kronecker_mulVec_apply, detSingleStepA_mulVec_apply]

theorem detAllStepB_mulVec_apply {d n Nt Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F : DetAllCol d n Nt Nx Nξ → ℝ)
    (j : Fin Nt) (ka : SpaceGrid d Nx × Fin n) :
    (detAllStepB Nt Nx dt hx uAvg fAvg εVisc *ᵥ F) (j, ka) =
      (if hj : j.1 = 0 then 0
        else (detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ
          fun kl ↦ F (⟨j.1 - 1, by omega⟩, kl)) ka) +
        (detSingleStepB d Nx uAvg *ᵥ fun kl ↦ F (j, kl)) ka := by
  rw [detAllStepB_def, Matrix.add_mulVec, Pi.add_apply, one_kronecker_mulVec_apply,
    mulVec_kronecker_apply]
  congr 1; by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [Matrix.transpose_apply, jordanNilpotent_apply, hj]
  · simp only [hj, ↓reduceDIte]
    let jPrev : Fin Nt := ⟨j.1 - 1, by omega⟩
    rw [Finset.sum_eq_single jPrev]
    · have hjPrev : jPrev.1 + 1 = j.1 := by simp [jPrev]; omega
      simp [Matrix.transpose_apply, jordanNilpotent_apply, hjPrev, jPrev]
    · intro j' _ hj'
      have hne : j'.1 + 1 ≠ j.1 := fun heq ↦ hj' (Fin.ext (by simp [jPrev]; omega))
      simp [Matrix.transpose_apply, jordanNilpotent_apply, hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ jPrev))

/-- **Primal Feasibility Equivalence Theorem**: for `0 < dt` and `0 < hx`, `F` satisfies
`LinearProgramming.IsPrimalFeasible` for `detAllStepMatrix` iff `F ≥ 0`, `∑ l, F_{kl}^j = 1`, and
`laxFriedrichsCellResidual` vanishes on every `(j, k, a)`. -/
theorem isPrimalFeasible_detAllStepMatrix_iff {d n Nt Nx Nξ : ℕ} [NeZero Nx] {dt hx : ℝ}
    (hdt : 0 < dt) (hhx : 0 < hx) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (F0 : DetSingleCol d n Nx Nξ → ℝ) (F : DetAllCol d n Nt Nx Nξ → ℝ) :
    LinearProgramming.IsPrimalFeasible
        (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
        (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F ↔
      (∀ j k l, 0 ≤ F (j, (k, l))) ∧ (∀ j k, ∑ l : PhaseGrid n Nξ, F (j, (k, l)) = 1) ∧
        ∀ (j : Fin Nt) (k : SpaceGrid d Nx) (a : Fin n),
          laxFriedrichsCellResidual dt hx uAvg fAvg εVisc
            (prevTimeSlice F0 F j) (fun kl ↦ F (j, kl)) k a = 0 := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  have hnn : (∀ idx : DetAllCol d n Nt Nx Nξ, 0 ≤ F idx) ↔ ∀ j k l, 0 ≤ F (j, (k, l)) :=
    ⟨fun h j k l ↦ h (j, (k, l)), fun h ⟨j, ⟨k, l⟩⟩ ↦ h j k l⟩
  have heq :
      detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc *ᵥ F =
          detAllStepRHS Nt dt hx uAvg fAvg εVisc F0 ↔
        (∀ j k, ∑ l : PhaseGrid n Nξ, F (j, (k, l)) = 1) ∧
          ∀ (j : Fin Nt) (k : SpaceGrid d Nx) (a : Fin n),
            laxFriedrichsCellResidual dt hx uAvg fAvg εVisc
              (prevTimeSlice F0 F j) (fun kl ↦ F (j, kl)) k a = 0 := by
    rw [funext_iff, Sum.forall]; refine and_congr ?_ ?_
    · exact ⟨fun h j k ↦ by simpa [detAllStepMatrix_def] using h (j, (k, ())),
        fun h ⟨j, ⟨k, u⟩⟩ ↦ by cases u; simpa [detAllStepMatrix_def] using h j k⟩
    · refine ⟨fun h j k a ↦ ?_, fun h ⟨j, ⟨k, a⟩⟩ ↦ ?_⟩
      · have hrow := h (j, (k, a))
        simp only [detAllStepMatrix_def, Matrix.fromRows_mulVec, Sum.elim_inr, detAllStepRHS_inr,
          detAllStepB_mulVec_apply] at hrow
        have hbd : (detSingleStepB d Nx uAvg *ᵥ fun kl ↦ F (j, kl)) (k, a) +
            (detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ prevTimeSlice F0 F j) (k, a) = 0 := by
          by_cases hj : j.1 = 0
          · simp only [hj, ↓reduceDIte, ↓reduceIte, zero_add] at hrow
            rw [prevTimeSlice_of_zero F0 F j hj]; linarith
          · simp only [hj, ↓reduceDIte, ↓reduceIte] at hrow
            rw [prevTimeSlice_of_ne_zero F0 F j hj]; linarith
        have hres := detSingleStep_mulVec_eq_dt_mul_residual hdt hhx uAvg fAvg εVisc
          (prevTimeSlice F0 F j) (fun kl ↦ F (j, kl)) k a
        rw [Pi.add_apply] at hres
        exact (mul_eq_zero.mp (hres.symm.trans hbd)).resolve_left hdt.ne'
      · simp only [detAllStepMatrix_def, Matrix.fromRows_mulVec, Sum.elim_inr, detAllStepRHS_inr,
          detAllStepB_mulVec_apply]
        have hres := detSingleStep_mulVec_eq_dt_mul_residual hdt hhx uAvg fAvg εVisc
          (prevTimeSlice F0 F j) (fun kl ↦ F (j, kl)) k a
        rw [Pi.add_apply, h j k a, mul_zero] at hres
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte, ↓reduceIte, zero_add]
          rw [prevTimeSlice_of_zero F0 F j hj] at hres; linarith
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          rw [prevTimeSlice_of_ne_zero F0 F j hj] at hres; linarith
  rw [heq, hnn]; tauto

/-- **Exact Feasible `ℓ¹`-Norm Theorem**: every primal-feasible `F` of `detAllStepMatrix` has
exact `ℓ¹` norm `Nt * Nx ^ d`. -/
theorem detFeasible_l1Norm_eq {d n Nt Nx Nξ : ℕ} [NeZero Nx] {dt hx : ℝ}
    {uAvg : PhaseGrid n Nξ → Fin n → ℝ} {fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ}
    {εVisc : PhaseGrid n Nξ → ℝ} {F0 : DetSingleCol d n Nx Nξ → ℝ}
    {F : DetAllCol d n Nt Nx Nξ → ℝ}
    (hF : LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) :
    ∑ idx : DetAllCol d n Nt Nx Nξ, |F idx| = (Nt * Nx ^ d : ℝ) := by
  have hnorm : ∀ (j : Fin Nt) (k : SpaceGrid d Nx), ∑ l : PhaseGrid n Nξ, F (j, (k, l)) = 1 :=
    fun j k ↦ by simpa [detAllStepMatrix_def] using congrFun hF.mulVec_eq (Sum.inl (j, (k, ())))
  have habs : ∀ idx : DetAllCol d n Nt Nx Nξ, |F idx| = F idx :=
    fun idx ↦ abs_of_nonneg (hF.nonneg idx)
  simp_rw [habs, Fintype.sum_prod_type, hnorm]; simp

@[simp] theorem nnz_detSingleStepA (d n Nx Nξ : ℕ) :
    (detSingleStepA d n Nx Nξ).nnz = Nx ^ d * Nξ ^ n := by
  rw [detSingleStepA_def, nnz_kronecker, nnz_one, card_spaceGrid]; congr 1
  have hu : (Matrix.of fun (_ : Unit) (_ : PhaseGrid n Nξ) ↦ (1 : ℝ)).supportPattern = Set.univ :=
    by ext ⟨_, _⟩; simp
  rw [Matrix.nnz_def, hu, Set.ncard_univ, Nat.card_eq_fintype_card]; simp

/-- Nonzero upper bound `Nx ^ d * Nξ ^ n * n` for `detSingleStepB`. -/
theorem nnz_detSingleStepB_le {n Nξ : ℕ} (d Nx : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    (detSingleStepB d Nx uAvg).nnz ≤ Nx ^ d * Nξ ^ n * n := by
  rw [detSingleStepB_def, nnz_kronecker, nnz_one, card_spaceGrid]
  have hle := Matrix.nnz_le_card_mul (Matrix.of fun a l ↦ uAvg l a)
  rw [Fintype.card_fin, card_phaseGrid] at hle
  calc Nx ^ d * (Matrix.of fun a l ↦ uAvg l a).nnz ≤ Nx ^ d * (n * Nξ ^ n) :=
      Nat.mul_le_mul_left _ hle
    _ = Nx ^ d * Nξ ^ n * n := by ring

/-- Nonzero upper bound `Nx ^ d * Nξ ^ n * (n + 1)` for `detSingleStepM`. -/
theorem nnz_detSingleStepM_le {n Nξ : ℕ} (d Nx : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    (detSingleStepM d Nx uAvg).nnz ≤ Nx ^ d * Nξ ^ n * (n + 1) := by
  rw [detSingleStepM_def, nnz_fromRows, nnz_detSingleStepA]
  calc Nx ^ d * Nξ ^ n + (detSingleStepB d Nx uAvg).nnz
      ≤ Nx ^ d * Nξ ^ n + Nx ^ d * Nξ ^ n * n :=
        Nat.add_le_add_left (nnz_detSingleStepB_le d Nx uAvg) _
    _ = Nx ^ d * Nξ ^ n * (n + 1) := by ring

/-- Exact nonzero count `Nx ^ d * Nξ ^ n * (n + 1)` of `detSingleStepM` when `uAvg` is nonzero. -/
theorem nnz_detSingleStepM_eq {n Nξ : ℕ} (d Nx : ℕ) {uAvg : PhaseGrid n Nξ → Fin n → ℝ}
    (hu : ∀ l a, uAvg l a ≠ 0) :
    (detSingleStepM d Nx uAvg).nnz = Nx ^ d * Nξ ^ n * (n + 1) := by
  have hsupp : (Matrix.of fun a l ↦ uAvg l a).supportPattern = Set.univ := by
    ext ⟨a, l⟩; simp [hu l a]
  have hB : (detSingleStepB d Nx uAvg).nnz = Nx ^ d * (n * Nξ ^ n) := by
    rw [detSingleStepB_def, nnz_kronecker, nnz_one, card_spaceGrid, Matrix.nnz_def, hsupp,
      Set.ncard_univ, Nat.card_eq_fintype_card]; simp
  rw [detSingleStepM_def, nnz_fromRows, nnz_detSingleStepA, hB]; ring

/-- Nonzero upper bound `Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)` for `detSingleStepD`. -/
theorem nnz_detSingleStepD_le {d n Nξ : ℕ} (Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    (detSingleStepD Nx dt hx uAvg fAvg εVisc).nnz ≤ Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) := by
  rw [detSingleStepD_def]
  have hst : ∀ M : Matrix (Fin n) (PhaseGrid n Nξ) ℝ, M.nnz ≤ n * Nξ ^ n := fun M ↦ by
    simpa using Matrix.nnz_le_card_mul M
  refine ((Matrix.nnz_add_le _ _).trans (Nat.add_le_add_left ((nnz_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Matrix.nnz_add_le _ _)) _)).trans ?_
  calc ((1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
          Matrix.of (stencilB d dt hx uAvg εVisc)).nnz +
        ∑ i : Fin d, ((dirMinusMatrix d Nx i ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i)).nnz +
          (dirPlusMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i)).nnz)
      ≤ Nx ^ d * (n * Nξ ^ n) + ∑ _i : Fin d, (Nx ^ d * (n * Nξ ^ n) + Nx ^ d * (n * Nξ ^ n)) := by
        refine Nat.add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ Nat.add_le_add ?_ ?_)
        · rw [nnz_kronecker, nnz_one, card_spaceGrid]; exact Nat.mul_le_mul_left _ (hst _)
        · rw [nnz_kronecker, nnz_dirMinusMatrix]; exact Nat.mul_le_mul_left _ (hst _)
        · rw [nnz_kronecker, nnz_dirPlusMatrix]; exact Nat.mul_le_mul_left _ (hst _)
    _ = Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) := by simp; ring

@[simp] theorem nnz_detAllStepA (d n Nt Nx Nξ : ℕ) :
    (detAllStepA d n Nt Nx Nξ).nnz = Nt * Nx ^ d * Nξ ^ n := by
  rw [detAllStepA_def, nnz_kronecker, nnz_one, Fintype.card_fin, nnz_detSingleStepA, mul_assoc]

/-- Refined nonzero bound for `detAllStepMatrix` tracking the `Nt - 1` Jordan superdiagonal. -/
theorem nnz_detAllStepMatrix_le_exact {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc).nnz ≤
      Nt * Nx ^ d * Nξ ^ n * (n + 1) + (Nt - 1) * Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) := by
  rw [detAllStepMatrix_def, nnz_fromRows, nnz_detAllStepA, detAllStepB_def]
  have hB : ((jordanNilpotent Nt)ᵀ ⊗ₖ detSingleStepD Nx dt hx uAvg fAvg εVisc +
      (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepB d Nx uAvg).nnz ≤
      (Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)) + Nt * (Nx ^ d * Nξ ^ n * n) := by
    refine (Matrix.nnz_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [nnz_kronecker, Matrix.nnz_transpose, nnz_jordanNilpotent]
      exact Nat.mul_le_mul_left _ (nnz_detSingleStepD_le Nx dt hx uAvg fAvg εVisc)
    · rw [nnz_kronecker, nnz_one, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (nnz_detSingleStepB_le d Nx uAvg)
  calc Nt * Nx ^ d * Nξ ^ n + _ ≤ Nt * Nx ^ d * Nξ ^ n +
      ((Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)) + Nt * (Nx ^ d * Nξ ^ n * n)) :=
      Nat.add_le_add_left hB _
    _ = Nt * Nx ^ d * Nξ ^ n * (n + 1) + (Nt - 1) * Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) := by ring

/-- Overall nonzero upper bound `Nt * Nx ^ d * Nξ ^ n * (2 * (d + 1) * n + 1)` for
`detAllStepMatrix`. -/
theorem nnz_detAllStepMatrix_le {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc).nnz ≤
      Nt * Nx ^ d * Nξ ^ n * (2 * (d + 1) * n + 1) := by
  refine (nnz_detAllStepMatrix_le_exact Nt Nx dt hx uAvg fAvg εVisc).trans ?_
  have hsub : (Nt - 1) * Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) ≤
      Nt * Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le Nt 1)))
  calc Nt * Nx ^ d * Nξ ^ n * (n + 1) + (Nt - 1) * Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)
      ≤ Nt * Nx ^ d * Nξ ^ n * (n + 1) + Nt * Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) :=
        Nat.add_le_add_left hsub _
    _ = Nt * Nx ^ d * Nξ ^ n * (2 * (d + 1) * n + 1) := by ring

/-- Strict inequality `(detAllStepMatrix ...).nnz < Nt * Nx ^ d * Nξ ^ n * (2 * (d + 1) * n + 1)`
for every positive grid `(1 ≤ n, 1 ≤ Nt, 1 ≤ Nξ)` because `jordanNilpotent Nt` has `Nt - 1 < Nt`
superdiagonal nonzeros. -/
theorem nnz_detAllStepMatrix_lt {d n Nt Nx Nξ : ℕ} [NeZero Nx] (hn : 1 ≤ n) (hNt : 1 ≤ Nt)
    (hNξ : 1 ≤ Nξ) (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ) :
    (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc).nnz <
      Nt * Nx ^ d * Nξ ^ n * (2 * (d + 1) * n + 1) := by
  refine lt_of_le_of_lt (nnz_detAllStepMatrix_le_exact Nt Nx dt hx uAvg fAvg εVisc) ?_
  have hpos : 0 < Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (NeZero.pos Nx)) (Nat.pow_pos hNξ))
      (Nat.mul_pos (by omega) hn)
  have hlt : (Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)) <
      Nt * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  calc Nt * Nx ^ d * Nξ ^ n * (n + 1) + (Nt - 1) * Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)
      = Nt * Nx ^ d * Nξ ^ n * (n + 1) + (Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)) := by
        ring
    _ < Nt * Nx ^ d * Nξ ^ n * (n + 1) + Nt * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n)) :=
        Nat.add_lt_add_left hlt _
    _ = Nt * Nx ^ d * Nξ ^ n * (2 * (d + 1) * n + 1) := by ring

/-- Exact row/column sparsity `Nξ ^ n` of `detAllStepA`. -/
theorem maxRowColSparsity_detAllStepA {d n Nt Nx Nξ : ℕ} (hNt : 1 ≤ Nt) (hNx : 1 ≤ Nx)
    (hNξ : 1 ≤ Nξ) : maxRowColSparsity (detAllStepA d n Nt Nx Nξ) = Nξ ^ n := by
  have : Nonempty (Fin Nt) := ⟨⟨0, hNt⟩⟩
  have : Nonempty (SpaceGrid d Nx) := ⟨fun _ ↦ ⟨0, hNx⟩⟩
  have : Nonempty (PhaseGrid n Nξ) := ⟨fun _ ↦ ⟨0, hNξ⟩⟩
  let ones : Matrix Unit (PhaseGrid n Nξ) ℝ := Matrix.of fun _ _ ↦ 1
  rw [detAllStepA_def, maxRowColSparsity_one_kronecker, detSingleStepA_def,
    maxRowColSparsity_one_kronecker, maxRowColSparsity_def]
  have hrow : (Finset.univ.sup fun i : Unit ↦ {j : PhaseGrid n Nξ | ones i j ≠ 0}.ncard) =
      Nξ ^ n := by
    rw [Finset.univ_unique, Finset.sup_singleton]
    have hu : {j : PhaseGrid n Nξ | ones () j ≠ 0} = Set.univ := by ext; simp [ones]
    rw [hu, Set.ncard_univ, Nat.card_eq_fintype_card, card_phaseGrid]
  have hcol : (Finset.univ.sup fun j : PhaseGrid n Nξ ↦
      (Matrix.colSparsity ones.supportPattern j).ncard) = 1 := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
    · simpa [Nat.card_eq_fintype_card] using
        Set.ncard_le_card (Matrix.colSparsity ones.supportPattern j)
    · obtain ⟨l₀⟩ := ‹Nonempty (PhaseGrid n Nξ)›
      refine le_trans ?_ (Finset.le_sup (f := fun j : PhaseGrid n Nξ ↦
        (Matrix.colSparsity ones.supportPattern j).ncard) (Finset.mem_univ l₀))
      have hu : Matrix.colSparsity ones.supportPattern l₀ = Set.univ := by ext; simp [ones]
      rw [hu, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unit]
  change max (Finset.univ.sup fun i : Unit ↦ {j : PhaseGrid n Nξ | ones i j ≠ 0}.ncard)
    (Finset.univ.sup fun j : PhaseGrid n Nξ ↦ (Matrix.colSparsity ones.supportPattern j).ncard) = _
  rw [hrow, hcol]; exact max_eq_left (Nat.one_le_pow n Nξ hNξ)

/-- Row/column sparsity bound `max n (Nξ ^ n)` for `detSingleStepB`. -/
theorem maxRowColSparsity_detSingleStepB_le {n Nξ : ℕ} (d Nx : ℕ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    maxRowColSparsity (detSingleStepB d Nx uAvg) ≤ max n (Nξ ^ n) := by
  rw [detSingleStepB_def]
  exact (maxRowColSparsity_one_kronecker_le _).trans <| by
    simpa using maxRowColSparsity_le_max_card (Matrix.of fun a l ↦ uAvg l a)

/-! ### 4. CFL Invariant-Domain Primal Feasibility and Optimal Attainment -/

/-- The primal-feasible polytope of `detAllStepMatrix` is compact (`⊆ [0, 1]^s` and closed). -/
theorem isCompact_detPrimalFeasible {d n Nt Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : DetSingleCol d n Nx Nξ → ℝ) :
    IsCompact {F : DetAllCol d n Nt Nx Nξ → ℝ |
      LinearProgramming.IsPrimalFeasible
        (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
        (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F} := by
  let M := detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc
  let b := detAllStepRHS Nt dt hx uAvg fAvg εVisc F0
  refine (isCompact_univ_pi fun (_ : DetAllCol d n Nt Nx Nξ) ↦ isCompact_Icc (a := (0 : ℝ))
    (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [LinearProgramming.isPrimalFeasible_iff, Set.ofPred_and]
    have hlin : Continuous (fun F : DetAllCol d n Nt Nx Nξ → ℝ ↦ M *ᵥ F) :=
      continuous_pi fun r ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hnn : {F : DetAllCol d n Nt Nx Nξ → ℝ | ∀ idx, 0 ≤ F idx} =
        ⋂ idx, {F | 0 ≤ F idx} := by ext; simp
    refine (isClosed_eq hlin continuous_const).inter ?_
    rw [hnn]; exact isClosed_iInter fun idx ↦ isClosed_Ici.preimage (continuous_apply idx)
  · intro F hF ⟨j, ⟨k, l⟩⟩ _
    refine ⟨hF.nonneg (j, (k, l)), ?_⟩
    have hrow : ∑ l' : PhaseGrid n Nξ, F (j, (k, l')) = 1 := by
      simpa [detAllStepMatrix_def] using congrFun hF.mulVec_eq (Sum.inl (j, (k, ())))
    rw [← hrow]; exact Finset.single_le_sum (fun l' _ ↦ hF.nonneg (j, (k, l'))) (Finset.mem_univ l)

/-- Every feasible instance of `detAllStepMatrix` attains a primal-optimal solution maximizing
total discrete entropy `detAllStepXi d Nt Nx ηAvg ⬝ᵥ F`. -/
theorem exists_isPrimalOptimal_detAllStepMatrix_of_feasible {d n Nt Nx Nξ : ℕ} [NeZero Nx]
    (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc ηAvg : PhaseGrid n Nξ → ℝ) (F0 : DetSingleCol d n Nx Nξ → ℝ)
    (hfeas : ∃ F, LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) :
    ∃ FStar, LinearProgramming.IsPrimalOptimal
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0)
      (-detAllStepXi d Nt Nx ηAvg) FStar := by
  let S := {F : DetAllCol d n Nt Nx Nξ → ℝ |
    LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F}
  have hcont : Continuous
      (fun F : DetAllCol d n Nt Nx Nξ → ℝ ↦ (-detAllStepXi d Nt Nx ηAvg) ⬝ᵥ F) := by
    simp only [dotProduct]; fun_prop
  have hcomp := isCompact_detPrimalFeasible (Nt := Nt) dt hx uAvg fAvg εVisc F0
  obtain ⟨FStar, hFStar, hmin⟩ := hcomp.exists_isMinOn hfeas hcont.continuousOn
  exact ⟨FStar, hFStar, fun _ hF' ↦ hmin hF'⟩

private theorem cfl_target_moment_bounds {d Nx Nξ : ℕ} [NeZero Nx] {dt hx L : ℝ}
    (hdt : 0 < dt) (hhx : 0 < hx) {uAvg : PhaseGrid 1 Nξ → Fin 1 → ℝ}
    {fAvg : PhaseGrid 1 Nξ → Fin 1 → Fin d → ℝ} {εVisc : PhaseGrid 1 Nξ → ℝ}
    {lMin lMax : PhaseGrid 1 Nξ} (hlMin : ∀ l, uAvg lMin 0 ≤ uAvg l 0)
    (hlMax : ∀ l, uAvg l 0 ≤ uAvg lMax 0)
    (hfMin : ∀ l i, |fAvg l 0 i - fAvg lMin 0 i| ≤ L * (uAvg l 0 - uAvg lMin 0))
    (hfMax : ∀ l i, |fAvg lMax 0 i - fAvg l 0 i| ≤ L * (uAvg lMax 0 - uAvg l 0))
    (hVisc : ∀ l, εVisc l = hx * L / 2) (hCFL : (d : ℝ) * L * dt ≤ hx)
    {Fprev : DetSingleCol d 1 Nx Nξ → ℝ} (hF_nn : ∀ kl, 0 ≤ Fprev kl)
    (hF_sum : ∀ k, ∑ l : PhaseGrid 1 Nξ, Fprev (k, l) = 1) (k : SpaceGrid d Nx) :
    uAvg lMin 0 ≤ -(detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ Fprev) (k, 0) ∧
      -(detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ Fprev) (k, 0) ≤ uAvg lMax 0 := by
  have hhx0 : hx ≠ 0 := hhx.ne'; set lam : ℝ := dt / hx
  have hlam_pos : 0 < lam := div_pos hdt hhx
  have h1mlam : 0 ≤ 1 - (d : ℝ) * L * lam := by
    have hle : (d : ℝ) * L * lam ≤ 1 := by
      simpa [lam, mul_div_assoc] using (div_le_one hhx).mpr hCFL
    linarith
  have hexp : -(detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ Fprev) (k, 0) =
      (1 - (d : ℝ) * L * lam) * (∑ l : PhaseGrid 1 Nξ, uAvg l 0 * Fprev (k, l)) +
        (lam / 2) * ∑ i : Fin d,
          ((∑ l : PhaseGrid 1 Nξ, (L * uAvg l 0 + fAvg l 0 i) * Fprev (periodicShiftMinus i k, l)) +
            ∑ l : PhaseGrid 1 Nξ, (L * uAvg l 0 - fAvg l 0 i) *
              Fprev (periodicShiftPlus i k, l)) := by
    rw [detSingleStepD_mulVec_apply]
    have hb : ∀ l, stencilB d dt hx uAvg εVisc 0 l = -(1 - (d : ℝ) * L * lam) * uAvg l 0 := by
      intro l; rw [stencilB_def, hVisc l]; simp only [lam]; field_simp [hhx0]; ring
    have ha : ∀ i l, stencilA dt hx uAvg fAvg εVisc i 0 l =
        -(lam / 2) * (L * uAvg l 0 + fAvg l 0 i) := by
      intro i l; rw [stencilA_def, hVisc l]; simp only [lam]; field_simp [hhx0]; ring
    have hc : ∀ i l, stencilC dt hx uAvg fAvg εVisc i 0 l =
        -(lam / 2) * (L * uAvg l 0 - fAvg l 0 i) := by
      intro i l; rw [stencilC_def, hVisc l]; simp only [lam]; field_simp [hhx0]; ring
    simp_rw [hb, ha, hc, mul_assoc, ← Finset.mul_sum, ← mul_add, ← Finset.mul_sum]; ring
  rw [hexp]
  have hwb : ∀ (k' : SpaceGrid d Nx) (g : PhaseGrid 1 Nξ → ℝ) (lo hi : ℝ),
      (∀ l, lo ≤ g l) → (∀ l, g l ≤ hi) →
      lo ≤ ∑ l : PhaseGrid 1 Nξ, g l * Fprev (k', l) ∧
        ∑ l : PhaseGrid 1 Nξ, g l * Fprev (k', l) ≤ hi := fun k' g lo hi hlo hhi ↦
    ⟨calc lo = ∑ l : PhaseGrid 1 Nξ, lo * Fprev (k', l) := by
            rw [← Finset.mul_sum, hF_sum k', mul_one]
        _ ≤ ∑ l : PhaseGrid 1 Nξ, g l * Fprev (k', l) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hlo l) (hF_nn (k', l)),
     calc ∑ l : PhaseGrid 1 Nξ, g l * Fprev (k', l)
          ≤ ∑ l : PhaseGrid 1 Nξ, hi * Fprev (k', l) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hhi l) (hF_nn (k', l))
        _ = hi := by rw [← Finset.mul_sum, hF_sum k', mul_one]⟩
  have hcent := hwb k (fun l ↦ uAvg l 0) (uAvg lMin 0) (uAvg lMax 0) hlMin hlMax
  have hflux : ∀ i : Fin d,
      2 * L * uAvg lMin 0 ≤
        (∑ l : PhaseGrid 1 Nξ, (L * uAvg l 0 + fAvg l 0 i) * Fprev (periodicShiftMinus i k, l)) +
          (∑ l : PhaseGrid 1 Nξ, (L * uAvg l 0 - fAvg l 0 i) * Fprev (periodicShiftPlus i k, l)) ∧
      (∑ l : PhaseGrid 1 Nξ, (L * uAvg l 0 + fAvg l 0 i) * Fprev (periodicShiftMinus i k, l)) +
          (∑ l : PhaseGrid 1 Nξ, (L * uAvg l 0 - fAvg l 0 i) * Fprev (periodicShiftPlus i k, l)) ≤
        2 * L * uAvg lMax 0 := fun i ↦ by
    have hp := hwb (periodicShiftMinus i k) (fun l ↦ L * uAvg l 0 + fAvg l 0 i)
      (L * uAvg lMin 0 + fAvg lMin 0 i) (L * uAvg lMax 0 + fAvg lMax 0 i)
      (fun l ↦ by linarith [neg_le_of_abs_le (hfMin l i)])
      (fun l ↦ by linarith [neg_le_of_abs_le (hfMax l i)])
    have hm := hwb (periodicShiftPlus i k) (fun l ↦ L * uAvg l 0 - fAvg l 0 i)
      (L * uAvg lMin 0 - fAvg lMin 0 i) (L * uAvg lMax 0 - fAvg lMax 0 i)
      (fun l ↦ by linarith [le_of_abs_le (hfMin l i)])
      (fun l ↦ by linarith [le_of_abs_le (hfMax l i)])
    exact ⟨by linarith [hp.1, hm.1], by linarith [hp.2, hm.2]⟩
  have hlo := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hflux i).1) (half_pos hlam_pos).le
  have hhi := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hflux i).2) (half_pos hlam_pos).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hcent.1 h1mlam],
    by linarith [mul_le_mul_of_nonneg_left hcent.2 h1mlam]⟩

private noncomputable def cflBarycentricStep {d Nx Nξ : ℕ} (uAvg : PhaseGrid 1 Nξ → Fin 1 → ℝ)
    (lMin lMax : PhaseGrid 1 Nξ) (R : SpaceGrid d Nx → ℝ) : DetSingleCol d 1 Nx Nξ → ℝ :=
  fun ⟨k, l⟩ ↦
    if uAvg lMin 0 = uAvg lMax 0 then if l = lMin then 1 else 0
    else
      let θ := (uAvg lMax 0 - R k) / (uAvg lMax 0 - uAvg lMin 0)
      if l = lMin then θ else if l = lMax then 1 - θ else 0

private theorem cflBarycentricStep_spec {d Nx Nξ : ℕ} {uAvg : PhaseGrid 1 Nξ → Fin 1 → ℝ}
    {lMin lMax : PhaseGrid 1 Nξ} (hle : uAvg lMin 0 ≤ uAvg lMax 0) {R : SpaceGrid d Nx → ℝ}
    (hR : ∀ k, uAvg lMin 0 ≤ R k ∧ R k ≤ uAvg lMax 0) :
    (∀ kl, 0 ≤ cflBarycentricStep uAvg lMin lMax R kl) ∧
      (∀ k, ∑ l : PhaseGrid 1 Nξ, cflBarycentricStep uAvg lMin lMax R (k, l) = 1) ∧
      ∀ k, ∑ l : PhaseGrid 1 Nξ, uAvg l 0 * cflBarycentricStep uAvg lMin lMax R (k, l) = R k := by
  by_cases heq : uAvg lMin 0 = uAvg lMax 0
  · refine ⟨fun ⟨k, l⟩ ↦ ?_, fun k ↦ by simp [cflBarycentricStep, heq], fun k ↦ ?_⟩
    · simp only [cflBarycentricStep, heq, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [cflBarycentricStep, heq, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      linarith [(hR k).1, (hR k).2]
  · have hpos : 0 < uAvg lMax 0 - uAvg lMin 0 := sub_pos.mpr (lt_of_le_of_ne hle heq)
    have hlne : lMin ≠ lMax := fun h ↦ heq (by rw [h])
    refine ⟨fun ⟨k, l⟩ ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simp only [cflBarycentricStep, heq, ↓reduceIte]
      have h0 : 0 ≤ (uAvg lMax 0 - R k) / (uAvg lMax 0 - uAvg lMin 0) :=
        div_nonneg (sub_nonneg.mpr (hR k).2) hpos.le
      have h1 : (uAvg lMax 0 - R k) / (uAvg lMax 0 - uAvg lMin 0) ≤ 1 :=
        (div_le_one hpos).mpr (by linarith [(hR k).1])
      split_ifs <;> linarith
    · simp only [cflBarycentricStep, heq, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lMin),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlne.symm, Finset.mem_univ lMax⟩)]
      simp only [↓reduceIte, hlne.symm]
      have hrest : ∑ x ∈ (Finset.univ.erase lMin).erase lMax,
          (if x = lMin then (uAvg lMax 0 - R k) / (uAvg lMax 0 - uAvg lMin 0)
            else if x = lMax then 1 - (uAvg lMax 0 - R k) / (uAvg lMax 0 - uAvg lMin 0)
            else 0) = 0 := Finset.sum_eq_zero fun x hx ↦ by
        simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
      rw [hrest]; ring
    · simp only [cflBarycentricStep, heq, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lMin),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlne.symm, Finset.mem_univ lMax⟩)]
      simp only [↓reduceIte, hlne.symm]
      have hrest : ∑ x ∈ (Finset.univ.erase lMin).erase lMax,
          uAvg x 0 * (if x = lMin then (uAvg lMax 0 - R k) / (uAvg lMax 0 - uAvg lMin 0)
            else if x = lMax then 1 - (uAvg lMax 0 - R k) / (uAvg lMax 0 - uAvg lMin 0)
            else 0) = 0 := Finset.sum_eq_zero fun x hx ↦ by
        simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
      rw [hrest, add_zero]; field_simp [hpos.ne']; ring

/-- **CFL Invariant-Domain Primal Feasibility and Optimal Attainment Theorem**: for scalar
conservation laws (`n = 1`, `0 < dt`, `0 < hx`, `[NeZero Nx]`) under `L`-Lipschitz flux bounds,
uniform Lax–Friedrichs viscosity `εVisc l = hx * L / 2`, and CFL `(d : ℝ) * L * dt ≤ hx`, every
initial discrete Young measure `F0` admits a primal-feasible space-time solution `F` and attains a
primal-optimal entropy maximizer `FStar`. -/
theorem cfl_exists_isPrimalFeasible_and_optimal {d Nt Nx Nξ : ℕ} [NeZero Nx] {dt hx L : ℝ}
    (hdt : 0 < dt) (hhx : 0 < hx) {uAvg : PhaseGrid 1 Nξ → Fin 1 → ℝ}
    {fAvg : PhaseGrid 1 Nξ → Fin 1 → Fin d → ℝ} {εVisc : PhaseGrid 1 Nξ → ℝ}
    (ηAvg : PhaseGrid 1 Nξ → ℝ) {lMin lMax : PhaseGrid 1 Nξ}
    (hlMin : ∀ l, uAvg lMin 0 ≤ uAvg l 0) (hlMax : ∀ l, uAvg l 0 ≤ uAvg lMax 0)
    (hfMin : ∀ l i, |fAvg l 0 i - fAvg lMin 0 i| ≤ L * (uAvg l 0 - uAvg lMin 0))
    (hfMax : ∀ l i, |fAvg lMax 0 i - fAvg l 0 i| ≤ L * (uAvg lMax 0 - uAvg l 0))
    (hVisc : ∀ l, εVisc l = hx * L / 2) (hCFL : (d : ℝ) * L * dt ≤ hx)
    {F0 : DetSingleCol d 1 Nx Nξ → ℝ} (hF0_nn : ∀ kl, 0 ≤ F0 kl)
    (hF0_sum : ∀ k, ∑ l : PhaseGrid 1 Nξ, F0 (k, l) = 1) :
    (∃ F, LinearProgramming.IsPrimalFeasible
        (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
        (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) ∧
      ∃ FStar, LinearProgramming.IsPrimalOptimal
        (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
        (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0)
        (-detAllStepXi d Nt Nx ηAvg) FStar := by
  let stepFn : (DetSingleCol d 1 Nx Nξ → ℝ) → (DetSingleCol d 1 Nx Nξ → ℝ) := fun Fprev ↦
    cflBarycentricStep uAvg lMin lMax
      (fun k ↦ -(detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ Fprev) (k, 0))
  let seq : ℕ → DetSingleCol d 1 Nx Nξ → ℝ := fun m ↦ stepFn^[m] F0
  have hvalid : ∀ m : ℕ, (∀ kl, 0 ≤ seq m kl) ∧ ∀ k, ∑ l : PhaseGrid 1 Nξ, seq m (k, l) = 1 := by
    intro m; induction m with
    | zero => exact ⟨hF0_nn, hF0_sum⟩
    | succ m ih =>
      rw [show seq (m + 1) = stepFn (seq m) from Function.iterate_succ_apply' stepFn m F0]
      have hs := cflBarycentricStep_spec (hlMin lMax) fun k ↦
        cfl_target_moment_bounds hdt hhx hlMin hlMax hfMin hfMax hVisc hCFL ih.1 ih.2 k
      exact ⟨hs.1, hs.2.1⟩
  let F : DetAllCol d 1 Nt Nx Nξ → ℝ := fun ⟨j, kl⟩ ↦ seq (j.1 + 1) kl
  have hfeas : LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨?_, fun ⟨j, kl⟩ ↦ (hvalid (j.1 + 1)).1 kl⟩
    rw [funext_iff, Sum.forall]
    refine ⟨fun ⟨j, ⟨k, u⟩⟩ ↦ by cases u; simpa [detAllStepMatrix_def, F] using (hvalid _).2 k,
      fun ⟨j, ⟨k, a⟩⟩ ↦ ?_⟩
    have ha : a = 0 := Subsingleton.elim a 0; subst ha
    simp only [detAllStepMatrix_def, Matrix.fromRows_mulVec, Sum.elim_inr, detAllStepRHS_inr,
      detAllStepB_mulVec_apply, detSingleStepB_mulVec_apply, F]
    have hstep : ∀ m : ℕ, ∑ l : PhaseGrid 1 Nξ, uAvg l 0 * seq (m + 1) (k, l) =
        -(detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ seq m) (k, 0) := fun m ↦ by
      rw [show seq (m + 1) = stepFn (seq m) from Function.iterate_succ_apply' stepFn m F0]
      exact (cflBarycentricStep_spec (hlMin lMax) fun k' ↦
        cfl_target_moment_bounds hdt hhx hlMin hlMax hfMin hfMax hVisc hCFL
          (hvalid m).1 (hvalid m).2 k').2.2 k
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte, ↓reduceIte, zero_add]; exact hstep 0
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have heq_m : j.1 - 1 + 1 = j.1 := by omega
      simp only [heq_m]
      have hs := hstep j.1
      have hfn : (fun kl ↦ seq j.1 kl) = seq j.1 := rfl
      rw [hfn]; linarith
  exact ⟨⟨F, hfeas⟩,
    exists_isPrimalOptimal_detAllStepMatrix_of_feasible dt hx uAvg fAvg εVisc ηAvg F0 ⟨F, hfeas⟩⟩

/-- Specialization of `cfl_exists_isPrimalFeasible_and_optimal` to a monotone `Nξ`-cell scalar
phase grid with `2 ≤ Nξ` distinct endpoint cells `0` and `Nξ - 1`. -/
theorem cfl_monotoneGrid_exists_isPrimalFeasible_and_optimal {d Nt Nx Nξ : ℕ} [NeZero Nx]
    {dt hx L : ℝ} (hNξ : 2 ≤ Nξ) (hdt : 0 < dt) (hhx : 0 < hx)
    {uAvg : PhaseGrid 1 Nξ → Fin 1 → ℝ} {fAvg : PhaseGrid 1 Nξ → Fin 1 → Fin d → ℝ}
    {εVisc : PhaseGrid 1 Nξ → ℝ} (ηAvg : PhaseGrid 1 Nξ → ℝ)
    (hu_mono : ∀ p q : Fin Nξ, p ≤ q → uAvg (fun _ ↦ p) 0 ≤ uAvg (fun _ ↦ q) 0)
    (hf_lip : ∀ l₁ l₂ i, |fAvg l₁ 0 i - fAvg l₂ 0 i| ≤ L * |uAvg l₁ 0 - uAvg l₂ 0|)
    (hVisc : ∀ l, εVisc l = hx * L / 2) (hCFL : (d : ℝ) * L * dt ≤ hx)
    {F0 : DetSingleCol d 1 Nx Nξ → ℝ} (hF0_nn : ∀ kl, 0 ≤ F0 kl)
    (hF0_sum : ∀ k, ∑ l : PhaseGrid 1 Nξ, F0 (k, l) = 1) :
    (fun _ : Fin 1 ↦ (⟨0, by omega⟩ : Fin Nξ)) ≠ (fun _ : Fin 1 ↦ ⟨Nξ - 1, by omega⟩) ∧
      (∃ F, LinearProgramming.IsPrimalFeasible
        (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
        (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) ∧
      ∃ FStar, LinearProgramming.IsPrimalOptimal
        (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
        (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0)
        (-detAllStepXi d Nt Nx ηAvg) FStar := by
  let lMin : PhaseGrid 1 Nξ := fun _ ↦ ⟨0, by omega⟩
  let lMax : PhaseGrid 1 Nξ := fun _ ↦ ⟨Nξ - 1, by omega⟩
  have hne : lMin ≠ lMax := fun h ↦ by
    have h0 := congrArg Fin.val (congrFun h 0); simp only [lMin, lMax] at h0; omega
  have hlMin : ∀ l, uAvg lMin 0 ≤ uAvg l 0 := fun l ↦ by
    rw [show l = fun _ ↦ l 0 from funext fun a ↦ by fin_cases a; rfl]
    exact hu_mono ⟨0, by omega⟩ (l 0) (Fin.le_def.mpr (Nat.zero_le _))
  have hlMax : ∀ l, uAvg l 0 ≤ uAvg lMax 0 := fun l ↦ by
    rw [show l = fun _ ↦ l 0 from funext fun a ↦ by fin_cases a; rfl]
    exact hu_mono (l 0) ⟨Nξ - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; have := (l 0).2; omega))
  refine ⟨hne, cfl_exists_isPrimalFeasible_and_optimal hdt hhx ηAvg hlMin hlMax
    (fun l i ↦ ?_) (fun l i ↦ ?_) hVisc hCFL hF0_nn hF0_sum⟩
  · simpa [abs_of_nonneg (sub_nonneg.mpr (hlMin l))] using hf_lip l lMin i
  · simpa [abs_of_nonneg (sub_nonneg.mpr (hlMax l))] using hf_lip lMax l i

/-! ### 5. Source Erratum 2 Counterexamples -/

/-- **Multidimensional Central-Stencil, Zero-RHS, and Nonzero-Count Counterexamples**:
(a) Summing `1 ⊗ₖ b` inside `∑ i : Fin d` breaks constant-state preservation for
`d = 2, n = 1, Nx = 2, Nξ = 1`, whereas `detSingleStepD` preserves it.
(b) On `Nt = 1, Nx = 1, Nξ = 1, d = 1, n = 1`, `M.nnz ≤ 2 < 5 = Nt * Nx^d * Nξ^n * (2(d+1)n + 1)`
and zeroing the `B`-block right-hand side makes `IsPrimalFeasible` unsatisfiable for `uAvg = 1`. -/
theorem erratum2_multidim_stencil_and_nnz :
    (let uAvg2 : PhaseGrid 1 1 → Fin 1 → ℝ := fun _ _ ↦ 1
     let fAvg2 : PhaseGrid 1 1 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ 0
     let εVisc2 : PhaseGrid 1 1 → ℝ := fun _ ↦ 1 / 4
     let Fconst : DetSingleCol 2 1 2 1 → ℝ := fun _ ↦ 1
     let D_literal : Matrix (SpaceGrid 2 2 × Fin 1) (DetSingleCol 2 1 2 1) ℝ :=
       ∑ i : Fin 2,
         (dirMinusMatrix 2 2 i ⊗ₖ Matrix.of (stencilA 1 1 uAvg2 fAvg2 εVisc2 i) +
           (1 : Matrix (SpaceGrid 2 2) (SpaceGrid 2 2) ℝ) ⊗ₖ
             Matrix.of (stencilB 1 1 1 uAvg2 εVisc2) +
           dirPlusMatrix 2 2 i ⊗ₖ Matrix.of (stencilC 1 1 uAvg2 fAvg2 εVisc2 i))
     detSingleStepB 2 2 uAvg2 *ᵥ Fconst + D_literal *ᵥ Fconst ≠ 0 ∧
       detSingleStepB 2 2 uAvg2 *ᵥ Fconst +
         detSingleStepD 2 1 1 uAvg2 fAvg2 εVisc2 *ᵥ Fconst = 0) ∧
    (let uAvg1 : PhaseGrid 1 1 → Fin 1 → ℝ := fun _ _ ↦ 1
     let fAvg1 : PhaseGrid 1 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
     let εVisc1 : PhaseGrid 1 1 → ℝ := fun _ ↦ 1 / 2
     let F01 : DetSingleCol 1 1 1 1 → ℝ := fun _ ↦ 1
     let M1 := detAllStepMatrix 1 1 1 1 uAvg1 fAvg1 εVisc1
     M1.nnz ≤ 2 ∧ 2 < 1 * 1 ^ 1 * 1 ^ 1 * (2 * (1 + 1) * 1 + 1) ∧
       (¬ ∃ F, LinearProgramming.IsPrimalFeasible M1 (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) F) ∧
       LinearProgramming.IsPrimalFeasible M1 (detAllStepRHS 1 1 1 uAvg1 fAvg1 εVisc1 F01)
         (fun _ ↦ 1)) := by
  have hsum1 : ∀ f : PhaseGrid 1 1 → ℝ, (∑ l : PhaseGrid 1 1, f l) = f (fun _ ↦ 0) := fun f ↦ by
    rw [Finset.sum_eq_single (fun _ ↦ 0)]
    · intro l _ hl; exact False.elim (hl (funext fun _ ↦ Subsingleton.elim _ _))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨⟨?_, ?_⟩, ?_, by norm_num, ?_, ?_⟩
  · intro h0
    have hk := congrFun h0 (fun _ ↦ 0, 0)
    simp only [Pi.add_apply, Pi.zero_apply, detSingleStepB_mulVec_apply, Matrix.sum_mulVec,
      Finset.sum_apply, Matrix.add_mulVec, mulVec_kronecker_apply] at hk
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hsum1, Fin.sum_univ_two, stencilA_def,
      stencilB_def, stencilC_def] at hk
    have h1 : (∑ b : SpaceGrid 2 2,
        (1 : Matrix (SpaceGrid 2 2) (SpaceGrid 2 2) ℝ) (fun _ ↦ 0) b * (1 / 2 : ℝ)) = 1 / 2 := by
      rw [Finset.sum_eq_single (fun _ ↦ 0)]
      · simp
      · intro b _ hb; simp [Matrix.one_apply_ne (Ne.symm hb)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hdm : ∀ i : Fin 2,
        (∑ b : SpaceGrid 2 2, dirMinusMatrix 2 2 i (fun _ ↦ 0) b *
          ((-0 * (1 / (2 * 1)) - 1 / 4 * 1 * (1 / 1 ^ 2)) * 1)) = -1 / 4 := by
      intro i; rw [Finset.sum_eq_single (periodicShiftMinus i (fun _ ↦ 0))]
      · simp; norm_num
      · intro b _ hb; simp [dirMinusMatrix_apply, hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hdp : ∀ i : Fin 2,
        (∑ b : SpaceGrid 2 2, dirPlusMatrix 2 2 i (fun _ ↦ 0) b *
          ((0 * (1 / (2 * 1)) - 1 / 4 * 1 * (1 / 1 ^ 2)) * 1)) = -1 / 4 := by
      intro i; rw [Finset.sum_eq_single (periodicShiftPlus i (fun _ ↦ 0))]
      · simp; norm_num
      · intro b _ hb; simp [dirPlusMatrix_apply, hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hdm 0, hdm 1, hdp 0, hdp 1] at hk
    norm_num [h1] at hk
  · ext ⟨k, a⟩
    have ha : a = 0 := Subsingleton.elim a 0; subst ha
    have hres := detSingleStep_mulVec_eq_dt_mul_residual (d := 2) (n := 1) (Nx := 2) (Nξ := 1)
      zero_lt_one zero_lt_one (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ ↦ 1 / 4)
      (fun _ ↦ 1) (fun _ ↦ 1) k 0
    simp only [laxFriedrichsCellResidual_def, hsum1] at hres
    rw [Pi.zero_apply]
    exact hres.trans (by norm_num)
  · simpa using nnz_detAllStepMatrix_le_exact (d := 1) (n := 1) (Nξ := 1) 1 1 1 1
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ ↦ 1 / 2)
  · rintro ⟨F, hF⟩
    have hA := congrFun hF.mulVec_eq (Sum.inl (0, (fun _ ↦ 0, ())))
    have hB := congrFun hF.mulVec_eq (Sum.inr (0, (fun _ ↦ 0, 0)))
    simp only [detAllStepMatrix_def, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr,
      detAllStepA_mulVec_apply, detAllStepB_mulVec_apply, Fin.val_zero, ↓reduceDIte, zero_add,
      detSingleStepB_mulVec_apply, one_mul, hsum1] at hA hB
    linarith
  · rw [isPrimalFeasible_detAllStepMatrix_iff zero_lt_one zero_lt_one]
    refine ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by rw [hsum1], fun j _ _ ↦ ?_⟩
    simp only [laxFriedrichsCellResidual_def, hsum1]
    by_cases hj : j.1 = 0
    · rw [prevTimeSlice_of_zero _ _ j hj]; norm_num
    · rw [prevTimeSlice_of_ne_zero _ _ j hj]; norm_num

end Papers.arxiv_2604_11825

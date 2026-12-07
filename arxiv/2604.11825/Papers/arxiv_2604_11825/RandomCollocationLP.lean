module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Shi
Jin, Nana Liu, Maria Lukacova-Medvidova, and Yuhuan Yuan, "Quantum algorithms for Young measures --
applications to nonlinear partial differential equations", arXiv:2604.11825 (v1),
https://arxiv.org/abs/2604.11825. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2604_11825.FiniteVolumeLP

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Stochastic Collocation and Kronecker Linear Program for Random Young Measures

Lean 4 formalization of Section 4.2 (Eqs. (4.9)–(4.11), lines 732–810, Table 6, and line 849)
of Shi Jin, Nana Liu, Mária Lukáčová-Medviďová, and Yuhuan Yuan, *Quantum algorithms for Young
measures -- applications to nonlinear partial differential equations* (`arXiv:2604.11825v1`,
`arXiv1.tex`):

1. **Collocation grids and random LP index sets**: `CollocationGrid`, `SpaceCollocationGrid`,
   `RandSingleCol`, `RandSingleRow`, `RandAllCol`, and `RandAllRow` with Table 6 cardinalities.
2. **Kronecker matrix assembly**: `randSingleStep*`, `randDirPlusMatrix`, `randDirMinusMatrix`,
   `randAllStep*`, and `randPrevTimeSlice`.
3. **Equivalence and Table 6 invariants**: `isPrimalFeasible_randAllStepMatrix_iff`,
   `randFeasible_l1Norm_eq`, `nnz_randAllStep*`, and `maxRowColSparsity_randAllStep*`.
4. **Collocation CFL feasibility and discrete observable**: `isCompact_randPrimalFeasible`,
   `rand_cfl_exists_isPrimalFeasible_and_optimal`, and `randDiscreteExpectedSolution`.

## Main declarations

- `Papers.arxiv_2604_11825.CollocationGrid`, `Papers.arxiv_2604_11825.RandAllCol`,
  `Papers.arxiv_2604_11825.RandAllRow`, `Papers.arxiv_2604_11825.randAllStepMatrix`,
  `Papers.arxiv_2604_11825.randAllStepRHS`, `Papers.arxiv_2604_11825.randAllStepXi`.
- `Papers.arxiv_2604_11825.isPrimalFeasible_randAllStepMatrix_iff`,
  `Papers.arxiv_2604_11825.randFeasible_l1Norm_eq`,
  `Papers.arxiv_2604_11825.nnz_randAllStepMatrix_le`,
  `Papers.arxiv_2604_11825.maxRowColSparsity_randAllStepA`,
  `Papers.arxiv_2604_11825.maxRowColSparsity_detAllStepMatrix_le`,
  `Papers.arxiv_2604_11825.maxRowColSparsity_randAllStepMatrix_le`,
  `Papers.arxiv_2604_11825.rand_cfl_exists_isPrimalFeasible_and_optimal`,
  `Papers.arxiv_2604_11825.randDiscreteExpectedSolution`.

## Source correspondence

- Section 4.2, Eqs. (4.9)–(4.11) (lines 732–792): `randSingleStep*`,
  `randAllStep*`, `isPrimalFeasible_randAllStepMatrix_iff`.
- Table 6 and line 849 (lines 798–810, 849): `card_randAll*`, `randFeasible_l1Norm_eq`,
  `nnz_randAllStep*`, `maxRowColSparsity_detAllStepMatrix_le`, `maxRowColSparsity_randAllStep*`,
  `randDiscreteExpectedSolution`.

See `README.md#formalization-notes` (Note 2) for the multidimensional central-stencil, initial-step
RHS, and nonzero-bound details inherited from Section 2.3.
-/

public section

namespace Papers.arxiv_2604_11825

open scoped Papers.arxiv_2604_11825 Kronecker Matrix

/-! ### 1. Collocation Grids, Random LP Index Sets, and Sparsity Helpers -/

/-- Uniform `m`-dimensional random collocation grid `{0, …, Nω - 1}^m` of size `Nω ^ m`. -/
abbrev CollocationGrid (m Nω : ℕ) : Type := Fin m → Fin Nω

/-- Joint spatial and collocation grid `SpaceGrid d Nx × CollocationGrid m Nω`. -/
abbrev SpaceCollocationGrid (d m Nx Nω : ℕ) : Type := SpaceGrid d Nx × CollocationGrid m Nω

/-- Single-step random LP column index type `SpaceCollocationGrid d m Nx Nω × PhaseGrid n Nξ`. -/
abbrev RandSingleCol (d m n Nx Nω Nξ : ℕ) : Type :=
  SpaceCollocationGrid d m Nx Nω × PhaseGrid n Nξ

/-- Single-step random LP row index type combining normalization and conservation blocks. -/
abbrev RandSingleRow (d m n Nx Nω : ℕ) : Type :=
  (SpaceGrid d Nx × Unit) ⊕ (SpaceCollocationGrid d m Nx Nω × Fin n)

/-- All-time-steps random LP column index type `Fin Nt × RandSingleCol d m n Nx Nω Nξ`. -/
abbrev RandAllCol (d m n Nt Nx Nω Nξ : ℕ) : Type := Fin Nt × RandSingleCol d m n Nx Nω Nξ

/-- All-time-steps random LP row index type across `Nt` time steps. -/
abbrev RandAllRow (d m n Nt Nx Nω : ℕ) : Type :=
  (Fin Nt × (SpaceGrid d Nx × Unit)) ⊕ (Fin Nt × (SpaceCollocationGrid d m Nx Nω × Fin n))

/-- Cardinality `Nω ^ m` of `CollocationGrid m Nω`. -/
theorem card_collocationGrid (m Nω : ℕ) : Fintype.card (CollocationGrid m Nω) = Nω ^ m := by
  simp [CollocationGrid]

/-- Cardinality `Nx ^ d * Nω ^ m` of `SpaceCollocationGrid d m Nx Nω`. -/
theorem card_spaceCollocationGrid (d m Nx Nω : ℕ) :
    Fintype.card (SpaceCollocationGrid d m Nx Nω) = Nx ^ d * Nω ^ m := by
  simp [SpaceCollocationGrid]

/-- Column count `Nx ^ d * Nω ^ m * Nξ ^ n` of `RandSingleCol d m n Nx Nω Nξ`. -/
theorem card_randSingleCol (d m n Nx Nω Nξ : ℕ) :
    Fintype.card (RandSingleCol d m n Nx Nω Nξ) = Nx ^ d * Nω ^ m * Nξ ^ n := by
  simp [RandSingleCol, SpaceCollocationGrid]

/-- Row count `Nx ^ d * (1 + Nω ^ m * n)` of `RandSingleRow d m n Nx Nω`. -/
theorem card_randSingleRow (d m n Nx Nω : ℕ) :
    Fintype.card (RandSingleRow d m n Nx Nω) = Nx ^ d * (1 + Nω ^ m * n) := by
  simp [RandSingleRow, SpaceCollocationGrid]; ring

/-- Total column count `s = Nt * Nx ^ d * Nω ^ m * Nξ ^ n` of `RandAllCol`. -/
theorem card_randAllCol (d m n Nt Nx Nω Nξ : ℕ) :
    Fintype.card (RandAllCol d m n Nt Nx Nω Nξ) = Nt * Nx ^ d * Nω ^ m * Nξ ^ n := by
  simp [RandAllCol, RandSingleCol, SpaceCollocationGrid, mul_assoc]

/-- Total row count `r = Nt * Nx ^ d * (1 + Nω ^ m * n)` of `RandAllRow`. -/
theorem card_randAllRow (d m n Nt Nx Nω : ℕ) :
    Fintype.card (RandAllRow d m n Nt Nx Nω) = Nt * Nx ^ d * (1 + Nω ^ m * n) := by
  simp [RandAllRow, SpaceCollocationGrid]; ring

private theorem nnz_reindex {ι₁ ι₂ κ₁ κ₂ : Type*} (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂)
    (M : Matrix ι₁ κ₁ ℝ) : (Matrix.reindex e₁ e₂ M).nnz = M.nnz := by
  let ep : ι₁ × κ₁ ≃ ι₂ × κ₂ := Equiv.prodCongr e₁ e₂
  have hsupp : (Matrix.reindex e₁ e₂ M).supportPattern = ep '' M.supportPattern := by
    ext ⟨i₂, j₂⟩
    exact ⟨fun h ↦ ⟨(e₁.symm i₂, e₂.symm j₂), h, by simp [ep]⟩,
      fun ⟨⟨_, _⟩, hm, he⟩ ↦ by cases he; simpa [ep] using hm⟩
  rw [Matrix.nnz_def, Matrix.nnz_def, hsupp, Set.ncard_image_of_injective _ ep.injective]

private noncomputable def maxRowSparsity {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) : ℕ :=
  Finset.univ.sup fun i ↦ {j : κ | M i j ≠ 0}.ncard

private theorem row_le_maxRowSparsity {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (i : ι) :
    {j : κ | M i j ≠ 0}.ncard ≤ maxRowSparsity M :=
  Finset.le_sup (f := fun i' ↦ {j : κ | M i' j ≠ 0}.ncard) (Finset.mem_univ i)

private theorem maxRowColSparsity_eq_max_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : maxRowColSparsity M = max (maxRowSparsity M) (maxRowSparsity Mᵀ) := by
  rw [maxRowColSparsity_def]; rfl

private theorem transpose_kronecker {α β ι κ : Type*} (P : Matrix α β ℝ) (Q : Matrix ι κ ℝ) :
    (P ⊗ₖ Q)ᵀ = Pᵀ ⊗ₖ Qᵀ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

private theorem maxRowColSparsity_reindex_le {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M : Matrix ι₁ κ₁ ℝ) :
    maxRowColSparsity (Matrix.reindex e₁ e₂ M) ≤ maxRowColSparsity M := by
  rw [maxRowColSparsity_def]
  refine max_le (Finset.sup_le fun i₂ _ ↦ ?_) (Finset.sup_le fun j₂ _ ↦ ?_)
  · have heq : {j₂ : κ₂ | Matrix.reindex e₁ e₂ M i₂ j₂ ≠ 0} =
        e₂ '' {j₁ : κ₁ | M (e₁.symm i₂) j₁ ≠ 0} := by
      ext j₂
      exact ⟨fun h ↦ ⟨e₂.symm j₂, h, e₂.apply_symm_apply j₂⟩,
        fun ⟨j₁, hj₁, hj₂⟩ ↦ by subst hj₂; simpa using hj₁⟩
    rw [heq, Set.ncard_image_of_injective _ e₂.injective]
    exact row_ncard_le_maxRowColSparsity M (e₁.symm i₂)
  · have heq : Matrix.colSparsity (Matrix.reindex e₁ e₂ M).supportPattern j₂ =
        e₁ '' Matrix.colSparsity M.supportPattern (e₂.symm j₂) := by
      ext i₂
      exact ⟨fun h ↦ ⟨e₁.symm i₂, h, e₁.apply_symm_apply i₂⟩,
        fun ⟨i₁, hi₁, hi₂⟩ ↦ by subst hi₂; simpa using hi₁⟩
    rw [heq, Set.ncard_image_of_injective _ e₁.injective]
    exact col_ncard_le_maxRowColSparsity M (e₂.symm j₂)

private theorem maxRowColSparsity_reindex {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M : Matrix ι₁ κ₁ ℝ) :
    maxRowColSparsity (Matrix.reindex e₁ e₂ M) = maxRowColSparsity M := by
  refine le_antisymm (maxRowColSparsity_reindex_le e₁ e₂ M) ?_
  have hinv : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ M) = M := by ext; simp
  simpa [hinv] using maxRowColSparsity_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ M)

private theorem maxRowColSparsity_le_fromRows_left {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ] (M₁ : Matrix ι₁ κ ℝ) (M₂ : Matrix ι₂ κ ℝ) :
    maxRowColSparsity M₁ ≤ maxRowColSparsity (Matrix.fromRows M₁ M₂) := by
  rw [maxRowColSparsity_def]
  refine max_le (Finset.sup_le fun i₁ _ ↦
      row_ncard_le_maxRowColSparsity (Matrix.fromRows M₁ M₂) (Sum.inl i₁))
    (Finset.sup_le fun j _ ↦ ?_)
  have hsub : Sum.inl '' Matrix.colSparsity M₁.supportPattern j ⊆
      Matrix.colSparsity (Matrix.fromRows M₁ M₂).supportPattern j := by
    rintro _ ⟨i₁, hi₁, rfl⟩; exact hi₁
  rw [← Set.ncard_image_of_injective _ Sum.inl_injective]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (col_ncard_le_maxRowColSparsity (Matrix.fromRows M₁ M₂) j)

private theorem maxRowSparsity_le_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : maxRowSparsity M ≤ Fintype.card κ :=
  Finset.sup_le fun i _ ↦ by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card {j : κ | M i j ≠ 0}

private theorem maxRowSparsity_add_le {ι κ : Type*} [Fintype ι] [Finite κ]
    (P Q : Matrix ι κ ℝ) : maxRowSparsity (P + Q) ≤ maxRowSparsity P + maxRowSparsity Q :=
  Finset.sup_le fun i _ ↦ by
    have hsub : {j : κ | (P + Q) i j ≠ 0} ⊆ {j | P i j ≠ 0} ∪ {j | Q i j ≠ 0} := fun j hj ↦ by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Decidable.not_not] at h
      exact hj (by simp [h.1, h.2])
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (row_le_maxRowSparsity P i) (row_le_maxRowSparsity Q i)))

private theorem maxRowSparsity_sum_le {γ ι κ : Type*} [Fintype ι] [Finite κ] (s : Finset γ)
    (M : γ → Matrix ι κ ℝ) : maxRowSparsity (∑ g ∈ s, M g) ≤ ∑ g ∈ s, maxRowSparsity (M g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxRowSparsity]
  | @insert g s hgs ih =>
    rw [Finset.sum_insert hgs, Finset.sum_insert hgs]
    exact (maxRowSparsity_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem maxRowSparsity_kronecker_le {α β ι κ : Type*} [Fintype α] [Fintype ι]
    (P : Matrix α β ℝ) (Q : Matrix ι κ ℝ) :
    maxRowSparsity (P ⊗ₖ Q) ≤ maxRowSparsity P * maxRowSparsity Q :=
  Finset.sup_le fun ⟨a, i⟩ _ ↦ by
    have heq : {bj : β × κ | (P ⊗ₖ Q) (a, i) bj ≠ 0} =
        {b : β | P a b ≠ 0} ×ˢ {j : κ | Q i j ≠ 0} := by ext ⟨b, j⟩; simp
    rw [heq, Set.ncard_prod]
    exact Nat.mul_le_mul (row_le_maxRowSparsity P a) (row_le_maxRowSparsity Q i)

private theorem maxRowSparsity_fromRows_le {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁ : Matrix ι₁ κ ℝ) (M₂ : Matrix ι₂ κ ℝ) :
    maxRowSparsity (Matrix.fromRows M₁ M₂) ≤ max (maxRowSparsity M₁) (maxRowSparsity M₂) :=
  Finset.sup_le fun r _ ↦ by
    cases r with
    | inl i₁ => exact (row_le_maxRowSparsity M₁ i₁).trans (le_max_left _ _)
    | inr i₂ => exact (row_le_maxRowSparsity M₂ i₂).trans (le_max_right _ _)

private theorem maxRowSparsity_transpose_fromRows_le {ι₁ ι₂ κ : Type*} [Finite ι₁] [Finite ι₂]
    [Fintype κ] (M₁ : Matrix ι₁ κ ℝ) (M₂ : Matrix ι₂ κ ℝ) :
    maxRowSparsity (Matrix.fromRows M₁ M₂)ᵀ ≤ maxRowSparsity M₁ᵀ + maxRowSparsity M₂ᵀ :=
  Finset.sup_le fun j _ ↦ by
    have hsub : {r : ι₁ ⊕ ι₂ | (Matrix.fromRows M₁ M₂)ᵀ j r ≠ 0} ⊆
        (Sum.inl '' {i₁ : ι₁ | M₁ᵀ j i₁ ≠ 0}) ∪ (Sum.inr '' {i₂ : ι₂ | M₂ᵀ j i₂ ≠ 0}) := by
      rintro (i₁ | i₂) h
      · exact Or.inl ⟨i₁, h, rfl⟩
      · exact Or.inr ⟨i₂, h, rfl⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    exact Nat.add_le_add (row_le_maxRowSparsity M₁ᵀ j) (row_le_maxRowSparsity M₂ᵀ j)

private theorem maxRowSparsity_le_one_of_unique {ι κ : Type*} [Fintype ι] {P : Matrix ι κ ℝ}
    (h : ∀ i j₁ j₂, P i j₁ ≠ 0 → P i j₂ ≠ 0 → j₁ = j₂) : maxRowSparsity P ≤ 1 :=
  Finset.sup_le fun i _ ↦ by
    by_cases hne : {j : κ | P i j ≠ 0}.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      have heq : {j : κ | P i j ≠ 0} = {j₀} :=
        Set.Subset.antisymm (fun j hj ↦ h i j j₀ hj hj₀) (Set.singleton_subset_iff.mpr hj₀)
      simp [heq]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

private def IsSubperm {α : Type*} [Fintype α] (P : Matrix α α ℝ) : Prop :=
  maxRowSparsity P ≤ 1 ∧ maxRowSparsity Pᵀ ≤ 1

private theorem isSubperm_one (α : Type*) [Fintype α] [DecidableEq α] :
    IsSubperm (1 : Matrix α α ℝ) := by
  have h1 : maxRowSparsity (1 : Matrix α α ℝ) ≤ 1 :=
    maxRowSparsity_le_one_of_unique fun i j₁ j₂ h₁ h₂ ↦ by
      have e₁ : i = j₁ := Decidable.byContradiction fun hne ↦ h₁ (Matrix.one_apply_ne hne)
      have e₂ : i = j₂ := Decidable.byContradiction fun hne ↦ h₂ (Matrix.one_apply_ne hne)
      exact e₁.symm.trans e₂
  exact ⟨h1, by simpa only [Matrix.transpose_one] using h1⟩

private theorem isSubperm_kronecker {α β : Type*} [Fintype α] [Fintype β] {P : Matrix α α ℝ}
    {Q : Matrix β β ℝ} (hP : IsSubperm P) (hQ : IsSubperm Q) : IsSubperm (P ⊗ₖ Q) :=
  ⟨(maxRowSparsity_kronecker_le P Q).trans (by simpa using Nat.mul_le_mul hP.1 hQ.1), by
    rw [transpose_kronecker]
    exact (maxRowSparsity_kronecker_le Pᵀ Qᵀ).trans (by simpa using Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem kronecker_sparsity_of_isSubperm {α ι κ : Type*} [Fintype α] [Fintype ι]
    [Fintype κ] {P : Matrix α α ℝ} (hP : IsSubperm P) (Q : Matrix ι κ ℝ) :
    maxRowSparsity (P ⊗ₖ Q) ≤ maxRowSparsity Q ∧ maxRowSparsity (P ⊗ₖ Q)ᵀ ≤ maxRowSparsity Qᵀ :=
  ⟨(maxRowSparsity_kronecker_le P Q).trans (by simpa using Nat.mul_le_mul hP.1 (le_refl _)), by
    rw [transpose_kronecker]
    exact (maxRowSparsity_kronecker_le Pᵀ Qᵀ).trans
      (by simpa using Nat.mul_le_mul hP.2 (le_refl _))⟩

/-! ### 2. Kronecker-Product Matrix Assembly for Stochastic Collocation -/

/-- Single-step discrete random entropy objective vector. -/
def randSingleStepXi {n Nξ : ℕ} (d m Nx Nω : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ) :
    RandSingleCol d m n Nx Nω Nξ → ℝ := fun kql ↦ ηAvg kql.2

@[simp] theorem randSingleStepXi_apply {n Nξ : ℕ} (d m Nx Nω : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ)
    (kql : RandSingleCol d m n Nx Nω Nξ) : randSingleStepXi d m Nx Nω ηAvg kql = ηAvg kql.2 := by
  rfl

/-- Kronecker representation of `randSingleStepXi` as all-ones tensored with `ηAvg`. -/
theorem randSingleStepXi_eq_kronecker {n Nξ : ℕ} (d m Nx Nω : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ)
    (kql : RandSingleCol d m n Nx Nω Nξ) :
    randSingleStepXi d m Nx Nω ηAvg kql =
      ((Matrix.of fun (_ : Unit) (_ : SpaceCollocationGrid d m Nx Nω) ↦ (1 : ℝ)) ⊗ₖ
        Matrix.of fun (_ : Unit) (l : PhaseGrid n Nξ) ↦ ηAvg l) ((), ()) kql := by
  simp [randSingleStepXi_apply]

/-- Single-step normalization block summing over `(q, l)` at each spatial cell `k`. -/
def randSingleStepA (d m n Nx Nω Nξ : ℕ) :
    Matrix (SpaceGrid d Nx × Unit) (RandSingleCol d m n Nx Nω Nξ) ℝ :=
  Matrix.reindex (Equiv.refl _)
    (Equiv.prodAssoc (SpaceGrid d Nx) (CollocationGrid m Nω) (PhaseGrid n Nξ)).symm
    ((1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
      Matrix.of fun (_ : Unit) (_ : CollocationGrid m Nω × PhaseGrid n Nξ) ↦ (1 : ℝ))

theorem randSingleStepA_def (d m n Nx Nω Nξ : ℕ) :
    randSingleStepA d m n Nx Nω Nξ =
      Matrix.reindex (Equiv.refl _)
        (Equiv.prodAssoc (SpaceGrid d Nx) (CollocationGrid m Nω) (PhaseGrid n Nξ)).symm
        ((1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
          Matrix.of fun (_ : Unit) (_ : CollocationGrid m Nω × PhaseGrid n Nξ) ↦ (1 : ℝ)) := by rfl

@[simp] theorem randSingleStepA_mulVec_apply {d m n Nx Nω Nξ : ℕ}
    (F : RandSingleCol d m n Nx Nω Nξ → ℝ) (k : SpaceGrid d Nx) (u : Unit) :
    (randSingleStepA d m n Nx Nω Nξ *ᵥ F) (k, u) =
      ∑ q : CollocationGrid m Nω, ∑ l : PhaseGrid n Nξ, F ((k, q), l) := by
  rw [randSingleStepA_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [Matrix.one_apply_ne (Ne.symm hk')]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Single-step collocation moment block tensoring the `SpaceCollocationGrid` identity with
`uAvg`. -/
def randSingleStepB {n Nξ : ℕ} (d m Nx Nω : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    Matrix (SpaceCollocationGrid d m Nx Nω × Fin n) (RandSingleCol d m n Nx Nω Nξ) ℝ :=
  (1 : Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ) ⊗ₖ
    Matrix.of fun a l ↦ uAvg l a

theorem randSingleStepB_def {n Nξ : ℕ} (d m Nx Nω : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    randSingleStepB d m Nx Nω uAvg =
      (1 : Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ) ⊗ₖ
        Matrix.of fun a l ↦ uAvg l a := by rfl

@[simp] theorem randSingleStepB_mulVec_apply {d m n Nx Nω Nξ : ℕ}
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (F : RandSingleCol d m n Nx Nω Nξ → ℝ)
    (kq : SpaceCollocationGrid d m Nx Nω) (a : Fin n) :
    (randSingleStepB d m Nx Nω uAvg *ᵥ F) (kq, a) = ∑ l : PhaseGrid n Nξ, uAvg l a * F (kq, l) := by
  rw [randSingleStepB_def, one_kronecker_mulVec_apply]; simp [Matrix.mulVec, dotProduct]

/-- Directional periodic forward spatial shift on `SpaceCollocationGrid d m Nx Nω`. -/
def randDirPlusMatrix (d m Nx Nω : ℕ) [NeZero Nx] (i : Fin d) :
    Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ :=
  dirPlusMatrix d Nx i ⊗ₖ (1 : Matrix (CollocationGrid m Nω) (CollocationGrid m Nω) ℝ)

/-- Directional periodic backward spatial shift on `SpaceCollocationGrid d m Nx Nω`. -/
def randDirMinusMatrix (d m Nx Nω : ℕ) [NeZero Nx] (i : Fin d) :
    Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ :=
  dirMinusMatrix d Nx i ⊗ₖ (1 : Matrix (CollocationGrid m Nω) (CollocationGrid m Nω) ℝ)

theorem randDirPlusMatrix_def (d m Nx Nω : ℕ) [NeZero Nx] (i : Fin d) :
    randDirPlusMatrix d m Nx Nω i =
      dirPlusMatrix d Nx i ⊗ₖ (1 : Matrix (CollocationGrid m Nω) (CollocationGrid m Nω) ℝ) := by rfl

theorem randDirMinusMatrix_def (d m Nx Nω : ℕ) [NeZero Nx] (i : Fin d) :
    randDirMinusMatrix d m Nx Nω i =
      dirMinusMatrix d Nx i ⊗ₖ (1 : Matrix (CollocationGrid m Nω) (CollocationGrid m Nω) ℝ) := by
  rfl

/-- `randDirMinusMatrix` is the transpose of `randDirPlusMatrix`. -/
theorem randDirMinusMatrix_eq_transpose (d m Nx Nω : ℕ) [NeZero Nx] (i : Fin d) :
    randDirMinusMatrix d m Nx Nω i = (randDirPlusMatrix d m Nx Nω i)ᵀ := by
  rw [randDirMinusMatrix_def, randDirPlusMatrix_def, transpose_kronecker,
    dirMinusMatrix_eq_transpose, Matrix.transpose_one]

@[simp] theorem randDirPlusMatrix_mulVec_apply {d m Nx Nω : ℕ} [NeZero Nx] (i : Fin d)
    (v : SpaceCollocationGrid d m Nx Nω → ℝ) (k : SpaceGrid d Nx) (q : CollocationGrid m Nω) :
    (randDirPlusMatrix d m Nx Nω i *ᵥ v) (k, q) = v (periodicShiftPlus i k, q) := by
  rw [randDirPlusMatrix_def, mulVec_kronecker_apply, Finset.sum_eq_single (periodicShiftPlus i k)]
  · rw [Matrix.one_mulVec]; simp
  · intro k' _ hk'; simp [dirPlusMatrix_apply, hk']
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp] theorem randDirMinusMatrix_mulVec_apply {d m Nx Nω : ℕ} [NeZero Nx] (i : Fin d)
    (v : SpaceCollocationGrid d m Nx Nω → ℝ) (k : SpaceGrid d Nx) (q : CollocationGrid m Nω) :
    (randDirMinusMatrix d m Nx Nω i *ᵥ v) (k, q) = v (periodicShiftMinus i k, q) := by
  rw [randDirMinusMatrix_def, mulVec_kronecker_apply, Finset.sum_eq_single (periodicShiftMinus i k)]
  · rw [Matrix.one_mulVec]; simp
  · intro k' _ hk'; simp [dirMinusMatrix_apply, hk']
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp] theorem nnz_randDirPlusMatrix (d m Nx Nω : ℕ) [NeZero Nx] (i : Fin d) :
    (randDirPlusMatrix d m Nx Nω i).nnz = Nx ^ d * Nω ^ m := by
  rw [randDirPlusMatrix_def, nnz_kronecker, nnz_dirPlusMatrix, nnz_one, card_collocationGrid]

@[simp] theorem nnz_randDirMinusMatrix (d m Nx Nω : ℕ) [NeZero Nx] (i : Fin d) :
    (randDirMinusMatrix d m Nx Nω i).nnz = Nx ^ d * Nω ^ m := by
  rw [randDirMinusMatrix_def, nnz_kronecker, nnz_dirMinusMatrix, nnz_one, card_collocationGrid]

/-- Single-step Lax–Friedrichs transport-viscosity block on `SpaceCollocationGrid` (keeping
`stencilB` outside `∑ i : Fin d`). -/
noncomputable def randSingleStepD {d n Nξ : ℕ} (m Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Matrix (SpaceCollocationGrid d m Nx Nω × Fin n) (RandSingleCol d m n Nx Nω Nξ) ℝ :=
  (1 : Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ) ⊗ₖ
      Matrix.of (stencilB d dt hx uAvg εVisc) +
    ∑ i : Fin d,
      (randDirMinusMatrix d m Nx Nω i ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
        randDirPlusMatrix d m Nx Nω i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i))

theorem randSingleStepD_def {d n Nξ : ℕ} (m Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc =
      (1 : Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ) ⊗ₖ
          Matrix.of (stencilB d dt hx uAvg εVisc) +
        ∑ i : Fin d,
          (randDirMinusMatrix d m Nx Nω i ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
            randDirPlusMatrix d m Nx Nω i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i)) := by rfl

/-- Single-step stacked random constraint matrix
`Matrix.fromRows randSingleStepA randSingleStepB`. -/
def randSingleStepM {n Nξ : ℕ} (d m Nx Nω : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    Matrix (RandSingleRow d m n Nx Nω) (RandSingleCol d m n Nx Nω Nξ) ℝ :=
  Matrix.fromRows (randSingleStepA d m n Nx Nω Nξ) (randSingleStepB d m Nx Nω uAvg)

/-- Evaluation of `randSingleStepD *ᵥ F` at `((k, q), a)` agrees with `detSingleStepD` on the
`q`-th collocation slice. -/
theorem randSingleStepD_mulVec_eq_detSingleStepD {d m n Nx Nω Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F : RandSingleCol d m n Nx Nω Nξ → ℝ)
    (k : SpaceGrid d Nx) (q : CollocationGrid m Nω) (a : Fin n) :
    (randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc *ᵥ F) ((k, q), a) =
      (detSingleStepD Nx dt hx uAvg fAvg εVisc *ᵥ fun kl ↦ F ((kl.1, q), kl.2)) (k, a) := by
  have hkr : ∀ (A : Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ)
      (S : Matrix (Fin n) (PhaseGrid n Nξ) ℝ),
      ((A ⊗ₖ S) *ᵥ F) ((k, q), a) = (A *ᵥ fun kq' ↦ (S *ᵥ fun l ↦ F (kq', l)) a) (k, q) :=
    fun A S ↦ mulVec_kronecker_apply A S F (k, q) a
  rw [randSingleStepD_def, detSingleStepD_mulVec_apply, Matrix.add_mulVec, Pi.add_apply,
    one_kronecker_mulVec_apply]
  refine congrArg₂ (· + ·) (by simp [Matrix.mulVec, dotProduct]) ?_
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.add_mulVec, Pi.add_apply, hkr, hkr, randDirMinusMatrix_mulVec_apply,
    randDirPlusMatrix_mulVec_apply]
  simp [Matrix.mulVec, dotProduct]

/-- All-time-steps discrete random entropy objective vector. -/
def randAllStepXi {n Nξ : ℕ} (d m Nt Nx Nω : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ) :
    RandAllCol d m n Nt Nx Nω Nξ → ℝ := fun jkql ↦ ηAvg jkql.2.2

@[simp] theorem randAllStepXi_apply {n Nξ : ℕ} (d m Nt Nx Nω : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ)
    (jkql : RandAllCol d m n Nt Nx Nω Nξ) :
    randAllStepXi d m Nt Nx Nω ηAvg jkql = ηAvg jkql.2.2 := by rfl

/-- Kronecker representation of `randAllStepXi` across all `Nt` time steps. -/
theorem randAllStepXi_eq_kronecker {n Nξ : ℕ} (d m Nt Nx Nω : ℕ) (ηAvg : PhaseGrid n Nξ → ℝ)
    (jkql : RandAllCol d m n Nt Nx Nω Nξ) :
    randAllStepXi d m Nt Nx Nω ηAvg jkql =
      ((Matrix.of fun (_ : Unit) (_ : Fin Nt) ↦ (1 : ℝ)) ⊗ₖ
        Matrix.of fun (_ : Unit) (kql : RandSingleCol d m n Nx Nω Nξ) ↦
          randSingleStepXi d m Nx Nω ηAvg kql) ((), ()) jkql := by simp [randAllStepXi_apply]

/-- All-time-steps normalization block `(1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ randSingleStepA`. -/
def randAllStepA (d m n Nt Nx Nω Nξ : ℕ) :
    Matrix (Fin Nt × (SpaceGrid d Nx × Unit)) (RandAllCol d m n Nt Nx Nω Nξ) ℝ :=
  (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ randSingleStepA d m n Nx Nω Nξ

theorem randAllStepA_def (d m n Nt Nx Nω Nξ : ℕ) :
    randAllStepA d m n Nt Nx Nω Nξ =
      (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ randSingleStepA d m n Nx Nω Nξ := by rfl

@[simp] theorem randAllStepA_mulVec_apply {d m n Nt Nx Nω Nξ : ℕ}
    (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ) (j : Fin Nt) (k : SpaceGrid d Nx) (u : Unit) :
    (randAllStepA d m n Nt Nx Nω Nξ *ᵥ F) (j, (k, u)) =
      ∑ q : CollocationGrid m Nω, ∑ l : PhaseGrid n Nξ, F (j, ((k, q), l)) := by
  rw [randAllStepA_def, one_kronecker_mulVec_apply, randSingleStepA_mulVec_apply]

/-- All-time-steps random conservation block coupling consecutive time slices via
`jordanNilpotent Nt`. -/
noncomputable def randAllStepB {d n Nξ : ℕ} (m Nt Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Matrix (Fin Nt × (SpaceCollocationGrid d m Nx Nω × Fin n))
      (RandAllCol d m n Nt Nx Nω Nξ) ℝ :=
  (jordanNilpotent Nt)ᵀ ⊗ₖ randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc +
    (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ randSingleStepB d m Nx Nω uAvg

theorem randAllStepB_def {d n Nξ : ℕ} (m Nt Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    randAllStepB m Nt Nx Nω dt hx uAvg fAvg εVisc =
      (jordanNilpotent Nt)ᵀ ⊗ₖ randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc +
        (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ randSingleStepB d m Nx Nω uAvg := by rfl

/-- Evaluation of `randAllStepB *ᵥ F` at `(j, kqa)`. -/
theorem randAllStepB_mulVec_apply {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ)
    (j : Fin Nt) (kqa : SpaceCollocationGrid d m Nx Nω × Fin n) :
    (randAllStepB m Nt Nx Nω dt hx uAvg fAvg εVisc *ᵥ F) (j, kqa) =
      (if hj : j.1 = 0 then 0
        else (randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc *ᵥ
          fun kql ↦ F (⟨j.1 - 1, by omega⟩, kql)) kqa) +
        (randSingleStepB d m Nx Nω uAvg *ᵥ fun kql ↦ F (j, kql)) kqa := by
  rw [randAllStepB_def, Matrix.add_mulVec, Pi.add_apply, one_kronecker_mulVec_apply,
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

/-- Full space-time-collocation Kronecker LP constraint matrix `Matrix.fromRows A B`. -/
noncomputable def randAllStepMatrix {d n Nξ : ℕ} (m Nt Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Matrix (RandAllRow d m n Nt Nx Nω) (RandAllCol d m n Nt Nx Nω Nξ) ℝ :=
  Matrix.fromRows (randAllStepA d m n Nt Nx Nω Nξ)
    (randAllStepB m Nt Nx Nω dt hx uAvg fAvg εVisc)

theorem randAllStepMatrix_def {d n Nξ : ℕ} (m Nt Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc =
      Matrix.fromRows (randAllStepA d m n Nt Nx Nω Nξ)
        (randAllStepB m Nt Nx Nω dt hx uAvg fAvg εVisc) := by rfl

/-- Right-hand side vector for `randAllStepMatrix` (with `-randSingleStepD *ᵥ F0` at `j = 0`). -/
noncomputable def randAllStepRHS {d m n Nx Nω Nξ : ℕ} [NeZero Nx] (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ) :
    RandAllRow d m n Nt Nx Nω → ℝ
  | Sum.inl _ => 1
  | Sum.inr (j, kqa) =>
      if j.1 = 0 then -(randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc *ᵥ F0) kqa else 0

@[simp] theorem randAllStepRHS_inl {d m n Nx Nω Nξ : ℕ} [NeZero Nx] (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ)
    (r : Fin Nt × (SpaceGrid d Nx × Unit)) :
    randAllStepRHS Nt dt hx uAvg fAvg εVisc F0 (Sum.inl r) = 1 := by rfl

@[simp] theorem randAllStepRHS_inr {d m n Nx Nω Nξ : ℕ} [NeZero Nx] (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ)
    (j : Fin Nt) (kqa : SpaceCollocationGrid d m Nx Nω × Fin n) :
    randAllStepRHS Nt dt hx uAvg fAvg εVisc F0 (Sum.inr (j, kqa)) =
      if j.1 = 0 then -(randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc *ᵥ F0) kqa else 0 := by rfl

/-- Previous time-slice of `F : RandAllCol d m n Nt Nx Nω Nξ → ℝ` (equal to `F0` at `j = 0`). -/
def randPrevTimeSlice {d m n Nt Nx Nω Nξ : ℕ} (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ)
    (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ) (j : Fin Nt) : RandSingleCol d m n Nx Nω Nξ → ℝ :=
  if hj : j.1 = 0 then F0 else fun kql ↦ F (⟨j.1 - 1, by omega⟩, kql)

@[simp] theorem randPrevTimeSlice_of_zero {d m n Nt Nx Nω Nξ : ℕ}
    (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ) (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ)
    (j : Fin Nt) (hj : j.1 = 0) : randPrevTimeSlice F0 F j = F0 := by simp [randPrevTimeSlice, hj]

/-- Evaluation of `randPrevTimeSlice` at positive time-step index `j.1 ≠ 0`. -/
theorem randPrevTimeSlice_of_ne_zero {d m n Nt Nx Nω Nξ : ℕ}
    (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ) (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ)
    (j : Fin Nt) (hj : j.1 ≠ 0) :
    randPrevTimeSlice F0 F j = fun kql ↦ F (⟨j.1 - 1, by omega⟩, kql) := by
  simp [randPrevTimeSlice, hj]

/-! ### 3. Primal Feasibility Equivalence, Feasible `ℓ¹`-Norm, `nnz`, and Sparsity Bounds -/

/-- Single-step random matrix balance at `((k, q), a)` equals `dt` times
`laxFriedrichsCellResidual` on the `q`-th collocation slice. -/
theorem randSingleStep_mulVec_eq_dt_mul_residual {d m n Nx Nω Nξ : ℕ} [NeZero Nx] {dt hx : ℝ}
    (hdt : 0 < dt) (hhx : 0 < hx) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (Fprev Fnext : RandSingleCol d m n Nx Nω Nξ → ℝ)
    (k : SpaceGrid d Nx) (q : CollocationGrid m Nω) (a : Fin n) :
    (randSingleStepB d m Nx Nω uAvg *ᵥ Fnext +
        randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc *ᵥ Fprev) ((k, q), a) =
      dt * laxFriedrichsCellResidual dt hx uAvg fAvg εVisc
        (fun kl ↦ Fprev ((kl.1, q), kl.2)) (fun kl ↦ Fnext ((kl.1, q), kl.2)) k a := by
  rw [Pi.add_apply, randSingleStepD_mulVec_eq_detSingleStepD, randSingleStepB_mulVec_apply,
    ← detSingleStepB_mulVec_apply (d := d) (Nx := Nx) uAvg (fun kl ↦ Fnext ((kl.1, q), kl.2)),
    ← Pi.add_apply]
  exact detSingleStep_mulVec_eq_dt_mul_residual hdt hhx uAvg fAvg εVisc _ _ k a

/-- **Random Collocation Primal Feasibility Equivalence Theorem**: for `0 < dt` and `0 < hx`, `F`
satisfies `LinearProgramming.IsPrimalFeasible` for `randAllStepMatrix` iff `F ≥ 0`, joint
collocation-phase normalization holds on every `(j, k)`, and the Lax–Friedrichs conservation law
holds at every `(j, k, q, a)`. -/
theorem isPrimalFeasible_randAllStepMatrix_iff {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx] {dt hx : ℝ}
    (hdt : 0 < dt) (hhx : 0 < hx) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ) (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ) :
    LinearProgramming.IsPrimalFeasible
        (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
        (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F ↔
      (∀ j k q l, 0 ≤ F (j, ((k, q), l))) ∧
        (∀ j k, ∑ q : CollocationGrid m Nω, ∑ l : PhaseGrid n Nξ, F (j, ((k, q), l)) = 1) ∧
        ∀ (j : Fin Nt) (k : SpaceGrid d Nx) (q : CollocationGrid m Nω) (a : Fin n),
          laxFriedrichsCellResidual dt hx uAvg fAvg εVisc
            (fun kl ↦ randPrevTimeSlice F0 F j ((kl.1, q), kl.2))
            (fun kl ↦ F (j, ((kl.1, q), kl.2))) k a = 0 := by
  have hnn : (∀ idx : RandAllCol d m n Nt Nx Nω Nξ, 0 ≤ F idx) ↔
      ∀ j k q l, 0 ≤ F (j, ((k, q), l)) :=
    ⟨fun h j k q l ↦ h (j, ((k, q), l)), fun h ⟨j, ⟨⟨k, q⟩, l⟩⟩ ↦ h j k q l⟩
  have hrowB : ∀ (j : Fin Nt) (k : SpaceGrid d Nx) (q : CollocationGrid m Nω) (a : Fin n),
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc *ᵥ F) (Sum.inr (j, ((k, q), a))) =
          randAllStepRHS Nt dt hx uAvg fAvg εVisc F0 (Sum.inr (j, ((k, q), a))) ↔
        laxFriedrichsCellResidual dt hx uAvg fAvg εVisc
          (fun kl ↦ randPrevTimeSlice F0 F j ((kl.1, q), kl.2))
          (fun kl ↦ F (j, ((kl.1, q), kl.2))) k a = 0 := fun j k q a ↦ by
    simp only [randAllStepMatrix_def, Matrix.fromRows_mulVec, Sum.elim_inr, randAllStepRHS_inr,
      randAllStepB_mulVec_apply]
    have hres := randSingleStep_mulVec_eq_dt_mul_residual hdt hhx uAvg fAvg εVisc
      (randPrevTimeSlice F0 F j) (fun kql ↦ F (j, kql)) k q a
    rw [Pi.add_apply] at hres
    rw [← mul_eq_zero_iff_left hdt.ne', ← hres]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte, ↓reduceIte, zero_add, randPrevTimeSlice_of_zero F0 F j hj]
      constructor <;> intro h <;> linarith
    · simp only [hj, ↓reduceDIte, ↓reduceIte, randPrevTimeSlice_of_ne_zero F0 F j hj]
      constructor <;> intro h <;> linarith
  rw [LinearProgramming.isPrimalFeasible_iff, funext_iff, Sum.forall, hnn]
  have hA : (∀ r : Fin Nt × (SpaceGrid d Nx × Unit),
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc *ᵥ F) (Sum.inl r) =
        randAllStepRHS Nt dt hx uAvg fAvg εVisc F0 (Sum.inl r)) ↔
      ∀ j k, ∑ q : CollocationGrid m Nω, ∑ l : PhaseGrid n Nξ, F (j, ((k, q), l)) = 1 :=
    ⟨fun h j k ↦ by simpa [randAllStepMatrix_def] using h (j, (k, ())),
      fun h ⟨j, ⟨k, u⟩⟩ ↦ by cases u; simpa [randAllStepMatrix_def] using h j k⟩
  have hB : (∀ r : Fin Nt × (SpaceCollocationGrid d m Nx Nω × Fin n),
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc *ᵥ F) (Sum.inr r) =
        randAllStepRHS Nt dt hx uAvg fAvg εVisc F0 (Sum.inr r)) ↔
      ∀ j k q a, laxFriedrichsCellResidual dt hx uAvg fAvg εVisc
        (fun kl ↦ randPrevTimeSlice F0 F j ((kl.1, q), kl.2))
        (fun kl ↦ F (j, ((kl.1, q), kl.2))) k a = 0 :=
    ⟨fun h j k q a ↦ (hrowB j k q a).mp (h (j, ((k, q), a))),
      fun h ⟨j, ⟨⟨k, q⟩, a⟩⟩ ↦ (hrowB j k q a).mpr (h j k q a)⟩
  rw [hA, hB]; tauto

/-- **Exact Feasible `ℓ¹`-Norm Theorem for Stochastic Collocation**: every primal-feasible random
Young-measure vector `F` has exact `ℓ¹` norm `Nt * Nx ^ d`, independent of `Nω` and `Nξ`. -/
theorem randFeasible_l1Norm_eq {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx] {dt hx : ℝ}
    {uAvg : PhaseGrid n Nξ → Fin n → ℝ} {fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ}
    {εVisc : PhaseGrid n Nξ → ℝ} {F0 : RandSingleCol d m n Nx Nω Nξ → ℝ}
    {F : RandAllCol d m n Nt Nx Nω Nξ → ℝ}
    (hF : LinearProgramming.IsPrimalFeasible
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
      (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) :
    ∑ idx : RandAllCol d m n Nt Nx Nω Nξ, |F idx| = (Nt * Nx ^ d : ℝ) := by
  have hnorm : ∀ (j : Fin Nt) (k : SpaceGrid d Nx),
      ∑ q : CollocationGrid m Nω, ∑ l : PhaseGrid n Nξ, F (j, ((k, q), l)) = 1 :=
    fun j k ↦ by simpa [randAllStepMatrix_def] using congrFun hF.mulVec_eq (Sum.inl (j, (k, ())))
  have habs : ∀ idx : RandAllCol d m n Nt Nx Nω Nξ, |F idx| = F idx :=
    fun idx ↦ abs_of_nonneg (hF.nonneg idx)
  simp_rw [habs, Fintype.sum_prod_type, hnorm]; simp

@[simp] theorem nnz_randSingleStepA (d m n Nx Nω Nξ : ℕ) :
    (randSingleStepA d m n Nx Nω Nξ).nnz = Nx ^ d * Nω ^ m * Nξ ^ n := by
  rw [randSingleStepA_def, nnz_reindex, nnz_kronecker, nnz_one, card_spaceGrid, mul_assoc]
  congr 1
  have hu : (Matrix.of fun (_ : Unit) (_ : CollocationGrid m Nω × PhaseGrid n Nξ) ↦
      (1 : ℝ)).supportPattern = Set.univ := by ext ⟨_, _⟩; simp
  rw [Matrix.nnz_def, hu, Set.ncard_univ, Nat.card_eq_fintype_card]; simp

/-- Nonzero upper bound `Nx ^ d * Nω ^ m * Nξ ^ n * n` for `randSingleStepB`. -/
theorem nnz_randSingleStepB_le {n Nξ : ℕ} (d m Nx Nω : ℕ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) :
    (randSingleStepB d m Nx Nω uAvg).nnz ≤ Nx ^ d * Nω ^ m * Nξ ^ n * n := by
  rw [randSingleStepB_def, nnz_kronecker, nnz_one, card_spaceCollocationGrid]
  have hle : (Matrix.of fun a l ↦ uAvg l a).nnz ≤ n * Nξ ^ n := by
    simpa [card_phaseGrid] using Matrix.nnz_le_card_mul (Matrix.of fun a l ↦ uAvg l a)
  exact (Nat.mul_le_mul_left _ hle).trans (le_of_eq (by ring))

/-- Nonzero upper bound `Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n)` for `randSingleStepD`. -/
theorem nnz_randSingleStepD_le {d n Nξ : ℕ} (m Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    (randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc).nnz ≤
      Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n) := by
  rw [randSingleStepD_def]
  have hst : ∀ M : Matrix (Fin n) (PhaseGrid n Nξ) ℝ, M.nnz ≤ n * Nξ ^ n := fun M ↦ by
    simpa using Matrix.nnz_le_card_mul M
  refine ((Matrix.nnz_add_le _ _).trans (Nat.add_le_add_left ((nnz_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Matrix.nnz_add_le _ _)) _)).trans ?_
  let SG := SpaceCollocationGrid d m Nx Nω
  calc ((1 : Matrix SG SG ℝ) ⊗ₖ Matrix.of (stencilB d dt hx uAvg εVisc)).nnz +
        ∑ i : Fin d,
          ((randDirMinusMatrix d m Nx Nω i ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i)).nnz +
            (randDirPlusMatrix d m Nx Nω i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i)).nnz)
      ≤ (Nx ^ d * Nω ^ m) * (n * Nξ ^ n) +
          ∑ _i : Fin d, ((Nx ^ d * Nω ^ m) * (n * Nξ ^ n) + (Nx ^ d * Nω ^ m) * (n * Nξ ^ n)) := by
        refine Nat.add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ Nat.add_le_add ?_ ?_)
        · rw [nnz_kronecker, nnz_one, card_spaceCollocationGrid]
          exact Nat.mul_le_mul_left _ (hst _)
        · rw [nnz_kronecker, nnz_randDirMinusMatrix]; exact Nat.mul_le_mul_left _ (hst _)
        · rw [nnz_kronecker, nnz_randDirPlusMatrix]; exact Nat.mul_le_mul_left _ (hst _)
    _ = Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n) := by simp; ring

@[simp] theorem nnz_randAllStepA (d m n Nt Nx Nω Nξ : ℕ) :
    (randAllStepA d m n Nt Nx Nω Nξ).nnz = Nt * Nx ^ d * Nω ^ m * Nξ ^ n := by
  rw [randAllStepA_def, nnz_kronecker, nnz_one, Fintype.card_fin, nnz_randSingleStepA]; ring

/-- Refined nonzero upper bound for `randAllStepMatrix` tracking `Nt - 1` superdiagonal ones. -/
theorem nnz_randAllStepMatrix_le_exact {d n Nξ : ℕ} (m Nt Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc).nnz ≤
      Nt * Nx ^ d * Nω ^ m * Nξ ^ n * (n + 1) +
        (Nt - 1) * Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n) := by
  rw [randAllStepMatrix_def, nnz_fromRows, nnz_randAllStepA, randAllStepB_def]
  have hB : ((jordanNilpotent Nt)ᵀ ⊗ₖ randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc +
      (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ randSingleStepB d m Nx Nω uAvg).nnz ≤
      (Nt - 1) * (Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n)) +
        Nt * (Nx ^ d * Nω ^ m * Nξ ^ n * n) := by
    refine (Matrix.nnz_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [nnz_kronecker, Matrix.nnz_transpose, nnz_jordanNilpotent]
      exact Nat.mul_le_mul_left _ (nnz_randSingleStepD_le m Nx Nω dt hx uAvg fAvg εVisc)
    · rw [nnz_kronecker, nnz_one, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (nnz_randSingleStepB_le d m Nx Nω uAvg)
  calc Nt * Nx ^ d * Nω ^ m * Nξ ^ n + _ ≤ Nt * Nx ^ d * Nω ^ m * Nξ ^ n +
      ((Nt - 1) * (Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n)) +
        Nt * (Nx ^ d * Nω ^ m * Nξ ^ n * n)) := Nat.add_le_add_left hB _
    _ = Nt * Nx ^ d * Nω ^ m * Nξ ^ n * (n + 1) +
        (Nt - 1) * Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n) := by ring

/-- Overall nonzero upper bound `Nt * Nx ^ d * Nω ^ m * Nξ ^ n * (2 * (d + 1) * n + 1)` for
`randAllStepMatrix`. -/
theorem nnz_randAllStepMatrix_le {d n Nξ : ℕ} (m Nt Nx Nω : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc).nnz ≤
      Nt * Nx ^ d * Nω ^ m * Nξ ^ n * (2 * (d + 1) * n + 1) := by
  refine (nnz_randAllStepMatrix_le_exact m Nt Nx Nω dt hx uAvg fAvg εVisc).trans ?_
  have hsub : (Nt - 1) * Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n) ≤
      Nt * Nx ^ d * Nω ^ m * Nξ ^ n * ((2 * d + 1) * n) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le Nt 1))))
  exact (Nat.add_le_add_left hsub _).trans (le_of_eq (by ring))

/-- Exact row/column sparsity `Nω ^ m * Nξ ^ n` of the normalization block `randAllStepA`. -/
theorem maxRowColSparsity_randAllStepA {d m n Nt Nx Nω Nξ : ℕ} (hNt : 1 ≤ Nt) (hNx : 1 ≤ Nx)
    (hNω : 1 ≤ Nω) (hNξ : 1 ≤ Nξ) :
    maxRowColSparsity (randAllStepA d m n Nt Nx Nω Nξ) = Nω ^ m * Nξ ^ n := by
  have : Nonempty (Fin Nt) := ⟨⟨0, hNt⟩⟩
  have : Nonempty (SpaceGrid d Nx) := ⟨fun _ ↦ ⟨0, hNx⟩⟩
  have : Nonempty (CollocationGrid m Nω × PhaseGrid n Nξ) :=
    ⟨(fun _ ↦ ⟨0, hNω⟩, fun _ ↦ ⟨0, hNξ⟩)⟩
  let ones : Matrix Unit (CollocationGrid m Nω × PhaseGrid n Nξ) ℝ := Matrix.of fun _ _ ↦ 1
  rw [randAllStepA_def, maxRowColSparsity_one_kronecker, randSingleStepA_def,
    maxRowColSparsity_reindex, maxRowColSparsity_one_kronecker, maxRowColSparsity_def]
  have hrow : (Finset.univ.sup fun i : Unit ↦
      {j : CollocationGrid m Nω × PhaseGrid n Nξ | ones i j ≠ 0}.ncard) = Nω ^ m * Nξ ^ n := by
    rw [Finset.univ_unique, Finset.sup_singleton]
    have hu : {j : CollocationGrid m Nω × PhaseGrid n Nξ | ones () j ≠ 0} = Set.univ := by
      ext; simp [ones]
    rw [hu, Set.ncard_univ, Nat.card_eq_fintype_card]; simp
  have hcol : (Finset.univ.sup fun j : CollocationGrid m Nω × PhaseGrid n Nξ ↦
      (Matrix.colSparsity ones.supportPattern j).ncard) = 1 := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
    · simpa [Nat.card_eq_fintype_card] using
        Set.ncard_le_card (Matrix.colSparsity ones.supportPattern j)
    · obtain ⟨ql₀⟩ := ‹Nonempty (CollocationGrid m Nω × PhaseGrid n Nξ)›
      refine le_trans ?_ (Finset.le_sup (f := fun j : CollocationGrid m Nω × PhaseGrid n Nξ ↦
        (Matrix.colSparsity ones.supportPattern j).ncard) (Finset.mem_univ ql₀))
      have hu : Matrix.colSparsity ones.supportPattern ql₀ = Set.univ := by ext; simp [ones]
      rw [hu, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unit]
  change max (Finset.univ.sup fun i : Unit ↦
      {j : CollocationGrid m Nω × PhaseGrid n Nξ | ones i j ≠ 0}.ncard)
    (Finset.univ.sup fun j : CollocationGrid m Nω × PhaseGrid n Nξ ↦
      (Matrix.colSparsity ones.supportPattern j).ncard) = _
  rw [hrow, hcol]
  exact max_eq_left (Nat.mul_le_mul (Nat.one_le_pow m Nω hNω) (Nat.one_le_pow n Nξ hNξ))

/-- Lower bound `Nω ^ m * Nξ ^ n ≤ maxRowColSparsity (randAllStepMatrix ...)` from
`randAllStepA`. -/
theorem le_maxRowColSparsity_randAllStepMatrix {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx]
    (hNt : 1 ≤ Nt) (hNx : 1 ≤ Nx) (hNω : 1 ≤ Nω) (hNξ : 1 ≤ Nξ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Nω ^ m * Nξ ^ n ≤ maxRowColSparsity (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc) := by
  rw [← maxRowColSparsity_randAllStepA (d := d) (n := n) hNt hNx hNω hNξ, randAllStepMatrix_def]
  exact maxRowColSparsity_le_fromRows_left _ _

private theorem isSubperm_jordanNilpotent_transpose (Nt : ℕ) :
    IsSubperm (jordanNilpotent Nt)ᵀ :=
  ⟨maxRowSparsity_le_one_of_unique fun _ j₁ j₂ h₁ h₂ ↦ Fin.ext <| by
      simp only [Matrix.transpose_apply, jordanNilpotent_apply, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, Decidable.not_not] at h₁ h₂; omega,
    maxRowSparsity_le_one_of_unique fun _ i₁ i₂ h₁ h₂ ↦ Fin.ext <| by
      simp only [Matrix.transpose_transpose, jordanNilpotent_apply, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, Decidable.not_not] at h₁ h₂; omega⟩

private theorem isSubperm_dirPlusMatrix (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    IsSubperm (dirPlusMatrix d Nx i) :=
  ⟨maxRowSparsity_le_one_of_unique fun _ k₁ k₂ h₁ h₂ ↦ by
      simp only [dirPlusMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Decidable.not_not] at h₁ h₂; exact h₁.trans h₂.symm,
    maxRowSparsity_le_one_of_unique fun _ k₁ k₂ h₁ h₂ ↦ by
      simp only [Matrix.transpose_apply, dirPlusMatrix_apply, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, Decidable.not_not] at h₁ h₂
      simpa using congrArg (periodicShiftMinus i) (h₁.symm.trans h₂)⟩

/-- Explicit row/column sparsity upper bound
`maxRowColSparsity (detAllStepMatrix ...) ≤ max (2 * (d + 1) * Nξ ^ n) (2 * (d + 1) * n + 1)`
for the deterministic Kronecker LP matrix. -/
theorem maxRowColSparsity_detAllStepMatrix_le {d n Nt Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    maxRowColSparsity (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc) ≤
      max (2 * (d + 1) * Nξ ^ n) (2 * (d + 1) * n + 1) := by
  have hJ := isSubperm_jordanNilpotent_transpose Nt
  have hDP : ∀ i : Fin d, IsSubperm (dirPlusMatrix d Nx i) := isSubperm_dirPlusMatrix d Nx
  have hDM : ∀ i : Fin d, IsSubperm (dirMinusMatrix d Nx i) := fun i ↦ by
    rw [dirMinusMatrix_eq_transpose]; exact ⟨(hDP i).2, (hDP i).1⟩
  have hst : ∀ (P : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ)
      (S : Matrix (Fin n) (PhaseGrid n Nξ) ℝ), IsSubperm P →
      maxRowSparsity (P ⊗ₖ S) ≤ Nξ ^ n ∧ maxRowSparsity (P ⊗ₖ S)ᵀ ≤ n := fun P S hP ↦
    ⟨(kronecker_sparsity_of_isSubperm hP S).1.trans (by simpa using maxRowSparsity_le_card S),
      (kronecker_sparsity_of_isSubperm hP S).2.trans (by simpa using maxRowSparsity_le_card Sᵀ)⟩
  have hD : maxRowSparsity (detSingleStepD Nx dt hx uAvg fAvg εVisc) ≤ (2 * d + 1) * Nξ ^ n ∧
      maxRowSparsity (detSingleStepD Nx dt hx uAvg fAvg εVisc)ᵀ ≤ (2 * d + 1) * n := by
    rw [detSingleStepD_def]; constructor
    · calc maxRowSparsity _ ≤ maxRowSparsity ((1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
              Matrix.of (stencilB d dt hx uAvg εVisc)) +
            ∑ i : Fin d, (maxRowSparsity (dirMinusMatrix d Nx i ⊗ₖ
              Matrix.of (stencilA dt hx uAvg fAvg εVisc i)) + maxRowSparsity
              (dirPlusMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i))) :=
            (maxRowSparsity_add_le _ _).trans (Nat.add_le_add_left
              ((maxRowSparsity_sum_le _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ maxRowSparsity_add_le _ _)) _)
        _ ≤ Nξ ^ n + ∑ _i : Fin d, (Nξ ^ n + Nξ ^ n) :=
            Nat.add_le_add (hst _ _ (isSubperm_one _)).1
              (Finset.sum_le_sum fun i _ ↦ Nat.add_le_add (hst _ _ (hDM i)).1 (hst _ _ (hDP i)).1)
        _ = (2 * d + 1) * Nξ ^ n := by simp; ring
    · rw [Matrix.transpose_add, Matrix.transpose_sum]
      have hsumT : maxRowSparsity (∑ i : Fin d, (dirMinusMatrix d Nx i ⊗ₖ
            Matrix.of (stencilA dt hx uAvg fAvg εVisc i) + dirPlusMatrix d Nx i ⊗ₖ
            Matrix.of (stencilC dt hx uAvg fAvg εVisc i))ᵀ) ≤ ∑ _i : Fin d, (n + n) :=
        (maxRowSparsity_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [Matrix.transpose_add]
          exact (maxRowSparsity_add_le _ _).trans
            (Nat.add_le_add (hst _ _ (hDM i)).2 (hst _ _ (hDP i)).2))
      calc maxRowSparsity _ ≤ n + ∑ _i : Fin d, (n + n) :=
            (maxRowSparsity_add_le _ _).trans (Nat.add_le_add (hst _ _ (isSubperm_one _)).2 hsumT)
        _ = (2 * d + 1) * n := by simp; ring
  have hsB := hst _ (Matrix.of fun a l ↦ uAvg l a) (isSubperm_one _)
  have hB : maxRowSparsity (detAllStepB Nt Nx dt hx uAvg fAvg εVisc) ≤ 2 * (d + 1) * Nξ ^ n ∧
      maxRowSparsity (detAllStepB Nt Nx dt hx uAvg fAvg εVisc)ᵀ ≤ 2 * (d + 1) * n := by
    rw [detAllStepB_def, detSingleStepB_def]; constructor
    · exact (maxRowSparsity_add_le _ _).trans ((Nat.add_le_add
        ((kronecker_sparsity_of_isSubperm hJ _).1.trans hD.1)
        ((kronecker_sparsity_of_isSubperm (isSubperm_one _) _).1.trans hsB.1)).trans
          (le_of_eq (by ring)))
    · rw [Matrix.transpose_add]
      exact (maxRowSparsity_add_le _ _).trans ((Nat.add_le_add
        ((kronecker_sparsity_of_isSubperm hJ _).2.trans hD.2)
        ((kronecker_sparsity_of_isSubperm (isSubperm_one _) _).2.trans hsB.2)).trans
          (le_of_eq (by ring)))
  let onePhase : Matrix Unit (PhaseGrid n Nξ) ℝ :=
    Matrix.of fun (_ : Unit) (_ : PhaseGrid n Nξ) ↦ (1 : ℝ)
  have hA : maxRowSparsity (detAllStepA d n Nt Nx Nξ) ≤ Nξ ^ n ∧
      maxRowSparsity (detAllStepA d n Nt Nx Nξ)ᵀ ≤ 1 := by
    rw [detAllStepA_def, detSingleStepA_def]
    refine ⟨(kronecker_sparsity_of_isSubperm (isSubperm_one _) _).1.trans
      ((kronecker_sparsity_of_isSubperm (isSubperm_one _) _).1.trans
        (by simpa [onePhase] using maxRowSparsity_le_card onePhase)),
      (kronecker_sparsity_of_isSubperm (isSubperm_one _) _).2.trans
        ((kronecker_sparsity_of_isSubperm (isSubperm_one _) _).2.trans
          (by simpa [onePhase] using maxRowSparsity_le_card onePhaseᵀ))⟩
  rw [maxRowColSparsity_eq_max_transpose, detAllStepMatrix_def]
  refine max_le_max ((maxRowSparsity_fromRows_le _ _).trans (max_le ?_ hB.1)) ?_
  · exact hA.1.trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact (maxRowSparsity_transpose_fromRows_le _ _).trans (by have := hA.2; have := hB.2; omega)

/-- Explicit row/column sparsity upper bound
`maxRowColSparsity (randAllStepMatrix ...) ≤ max (max (Nω^m * Nξ^n) (2*(d+1)*Nξ^n)) (2*(d+1)*n+1)`,
establishing `s_M = Θ(Nω ^ m * Nξ ^ n)` for fixed `(d, n)`. -/
theorem maxRowColSparsity_randAllStepMatrix_le {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    maxRowColSparsity (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc) ≤
      max (max (Nω ^ m * Nξ ^ n) (2 * (d + 1) * Nξ ^ n)) (2 * (d + 1) * n + 1) := by
  have hJ := isSubperm_jordanNilpotent_transpose Nt
  have hDP : ∀ i : Fin d, IsSubperm (randDirPlusMatrix d m Nx Nω i) := fun i ↦ by
    rw [randDirPlusMatrix_def]
    exact isSubperm_kronecker (isSubperm_dirPlusMatrix d Nx i) (isSubperm_one _)
  have hDM : ∀ i : Fin d, IsSubperm (randDirMinusMatrix d m Nx Nω i) := fun i ↦ by
    rw [randDirMinusMatrix_eq_transpose]; exact ⟨(hDP i).2, (hDP i).1⟩
  have hst : ∀ (P : Matrix (SpaceCollocationGrid d m Nx Nω) (SpaceCollocationGrid d m Nx Nω) ℝ)
      (S : Matrix (Fin n) (PhaseGrid n Nξ) ℝ), IsSubperm P →
      maxRowSparsity (P ⊗ₖ S) ≤ Nξ ^ n ∧ maxRowSparsity (P ⊗ₖ S)ᵀ ≤ n := fun P S hP ↦
    ⟨(kronecker_sparsity_of_isSubperm hP S).1.trans (by simpa using maxRowSparsity_le_card S),
      (kronecker_sparsity_of_isSubperm hP S).2.trans (by simpa using maxRowSparsity_le_card Sᵀ)⟩
  have hD : maxRowSparsity (randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc) ≤ (2 * d + 1) * Nξ ^ n ∧
      maxRowSparsity (randSingleStepD m Nx Nω dt hx uAvg fAvg εVisc)ᵀ ≤ (2 * d + 1) * n := by
    rw [randSingleStepD_def]; constructor
    · refine ((maxRowSparsity_add_le _ _).trans (Nat.add_le_add_left
        ((maxRowSparsity_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ maxRowSparsity_add_le _ _)) _)).trans ?_
      exact (Nat.add_le_add (hst _ _ (isSubperm_one _)).1
        (Finset.sum_le_sum fun i _ ↦ Nat.add_le_add
          (hst _ _ (hDM i)).1 (hst _ _ (hDP i)).1)).trans (le_of_eq (by simp; ring))
    · rw [Matrix.transpose_add, Matrix.transpose_sum]
      have hsumT : maxRowSparsity (∑ i : Fin d, (randDirMinusMatrix d m Nx Nω i ⊗ₖ
            Matrix.of (stencilA dt hx uAvg fAvg εVisc i) + randDirPlusMatrix d m Nx Nω i ⊗ₖ
            Matrix.of (stencilC dt hx uAvg fAvg εVisc i))ᵀ) ≤ ∑ _i : Fin d, (n + n) :=
        (maxRowSparsity_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [Matrix.transpose_add]
          exact (maxRowSparsity_add_le _ _).trans
            (Nat.add_le_add (hst _ _ (hDM i)).2 (hst _ _ (hDP i)).2))
      calc maxRowSparsity _ ≤ n + ∑ _i : Fin d, (n + n) :=
            (maxRowSparsity_add_le _ _).trans (Nat.add_le_add (hst _ _ (isSubperm_one _)).2 hsumT)
        _ = (2 * d + 1) * n := by simp; ring
  have hsB := hst _ (Matrix.of fun a l ↦ uAvg l a) (isSubperm_one _)
  have hB : maxRowSparsity (randAllStepB m Nt Nx Nω dt hx uAvg fAvg εVisc) ≤
        2 * (d + 1) * Nξ ^ n ∧
      maxRowSparsity (randAllStepB m Nt Nx Nω dt hx uAvg fAvg εVisc)ᵀ ≤ 2 * (d + 1) * n := by
    rw [randAllStepB_def]; constructor
    · exact (maxRowSparsity_add_le _ _).trans ((Nat.add_le_add
        ((kronecker_sparsity_of_isSubperm hJ _).1.trans hD.1)
        ((kronecker_sparsity_of_isSubperm (isSubperm_one _) _).1.trans hsB.1)).trans
          (le_of_eq (by ring)))
    · rw [Matrix.transpose_add]
      exact (maxRowSparsity_add_le _ _).trans ((Nat.add_le_add
        ((kronecker_sparsity_of_isSubperm hJ _).2.trans hD.2)
        ((kronecker_sparsity_of_isSubperm (isSubperm_one _) _).2.trans hsB.2)).trans
          (le_of_eq (by ring)))
  have hA : maxRowSparsity (randAllStepA d m n Nt Nx Nω Nξ) ≤ Nω ^ m * Nξ ^ n ∧
      maxRowSparsity (randAllStepA d m n Nt Nx Nω Nξ)ᵀ ≤ 1 := by
    rw [randAllStepA_def]; refine ⟨(kronecker_sparsity_of_isSubperm (isSubperm_one _) _).1.trans
      (Finset.sup_le fun ⟨k, _⟩ _ ↦ ?_),
      (kronecker_sparsity_of_isSubperm (isSubperm_one _) _).2.trans ?_⟩
    · have hsub : {kql : RandSingleCol d m n Nx Nω Nξ |
          randSingleStepA d m n Nx Nω Nξ (k, ()) kql ≠ 0} ⊆
          (fun ql : CollocationGrid m Nω × PhaseGrid n Nξ ↦ ((k, ql.1), ql.2)) '' Set.univ := by
        rintro ⟨⟨k', q⟩, l⟩ hne
        have hk : k = k' := Decidable.byContradiction fun h ↦
          hne (by simp [randSingleStepA_def, Matrix.one_apply_ne h])
        exact ⟨(q, l), trivial, by simp [hk]⟩
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl), Set.ncard_univ,
        Nat.card_eq_fintype_card]; simp
    · exact maxRowSparsity_le_one_of_unique fun ⟨⟨k, _⟩, _⟩ ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h₁ h₂ ↦ by
        cases u₁; cases u₂
        have e₁ : k₁ = k := Decidable.byContradiction fun h ↦
          h₁ (by simp [randSingleStepA_def, Matrix.one_apply_ne h])
        have e₂ : k₂ = k := Decidable.byContradiction fun h ↦
          h₂ (by simp [randSingleStepA_def, Matrix.one_apply_ne h])
        simp [e₁, e₂]
  rw [maxRowColSparsity_eq_max_transpose, randAllStepMatrix_def]
  refine max_le_max ((maxRowSparsity_fromRows_le _ _).trans (max_le_max hA.1 hB.1)) ?_
  exact (maxRowSparsity_transpose_fromRows_le _ _).trans
    (by have := hA.2; have := hB.2; omega)

/-! ### 4. Collocation CFL Primal Feasibility, Optimal Attainment, and Discrete Observable -/

/-- The primal-feasible polytope of `randAllStepMatrix` is compact (`⊆ [0, 1]^s` and closed). -/
theorem isCompact_randPrimalFeasible {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ) :
    IsCompact {F : RandAllCol d m n Nt Nx Nω Nξ → ℝ |
      LinearProgramming.IsPrimalFeasible
        (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
        (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F} := by
  let M := randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc
  refine (isCompact_univ_pi fun (_ : RandAllCol d m n Nt Nx Nω Nξ) ↦ isCompact_Icc (a := (0 : ℝ))
    (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [LinearProgramming.isPrimalFeasible_iff, Set.ofPred_and]
    have hlin : Continuous (fun F : RandAllCol d m n Nt Nx Nω Nξ → ℝ ↦ M *ᵥ F) :=
      continuous_pi fun r ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hnn : {F : RandAllCol d m n Nt Nx Nω Nξ → ℝ | ∀ idx, 0 ≤ F idx} =
        ⋂ idx, {F | 0 ≤ F idx} := by ext; simp
    refine (isClosed_eq hlin continuous_const).inter ?_
    rw [hnn]; exact isClosed_iInter fun idx ↦ isClosed_Ici.preimage (continuous_apply idx)
  · intro F hF ⟨j, ⟨⟨k, q⟩, l⟩⟩ _
    refine ⟨hF.nonneg (j, ((k, q), l)), ?_⟩
    have hrow : ∑ q' : CollocationGrid m Nω, ∑ l' : PhaseGrid n Nξ, F (j, ((k, q'), l')) = 1 := by
      simpa [randAllStepMatrix_def] using congrFun hF.mulVec_eq (Sum.inl (j, (k, ())))
    rw [← hrow]
    exact (Finset.single_le_sum (fun l' _ ↦ hF.nonneg (j, ((k, q), l'))) (Finset.mem_univ l)).trans
      (Finset.single_le_sum
        (fun q' _ ↦ Finset.sum_nonneg fun l' _ ↦ hF.nonneg (j, ((k, q'), l')))
        (Finset.mem_univ q))

/-- Every feasible instance of `randAllStepMatrix` attains a primal-optimal entropy maximizer. -/
theorem exists_isPrimalOptimal_randAllStepMatrix_of_feasible {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx]
    (dt hx : ℝ) (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc ηAvg : PhaseGrid n Nξ → ℝ) (F0 : RandSingleCol d m n Nx Nω Nξ → ℝ)
    (hfeas : ∃ F, LinearProgramming.IsPrimalFeasible
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
      (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) :
    ∃ FStar, LinearProgramming.IsPrimalOptimal
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
      (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0)
      (-randAllStepXi d m Nt Nx Nω ηAvg) FStar := by
  have hcont : Continuous
      (fun F : RandAllCol d m n Nt Nx Nω Nξ → ℝ ↦ (-randAllStepXi d m Nt Nx Nω ηAvg) ⬝ᵥ F) := by
    simp only [dotProduct]; fun_prop
  have hcomp := isCompact_randPrimalFeasible (Nt := Nt) dt hx uAvg fAvg εVisc F0
  obtain ⟨FStar, hFStar, hmin⟩ := hcomp.exists_isMinOn hfeas hcont.continuousOn
  exact ⟨FStar, hFStar, fun _ hF' ↦ hmin hF'⟩

/-- Homogeneity of `laxFriedrichsCellResidual` under simultaneous scalar multiplication. -/
theorem laxFriedrichsCellResidual_smul {d n Nx Nξ : ℕ} [NeZero Nx] (dt hx c : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (Fprev Fnext : DetSingleCol d n Nx Nξ → ℝ)
    (k : SpaceGrid d Nx) (a : Fin n) :
    laxFriedrichsCellResidual dt hx uAvg fAvg εVisc (c • Fprev) (c • Fnext) k a =
      c * laxFriedrichsCellResidual dt hx uAvg fAvg εVisc Fprev Fnext k a := by
  rw [laxFriedrichsCellResidual_def, laxFriedrichsCellResidual_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Collocation CFL Primal Feasibility and Optimal Attainment Theorem**: given nonnegative
collocation weights `w` summing to `1` and conditional initial discrete Young measures `f0 q` on
`DetSingleCol d 1 Nx Nξ`, the product initial datum `F0 ((k, q), l) = w q * f0 q (k, l)` admits a
primal-feasible trajectory `F` and a primal-optimal entropy maximizer `FStar` for
`randAllStepMatrix` under the scalar Lax–Friedrichs CFL condition `(d : ℝ) * L * dt ≤ hx`. -/
theorem rand_cfl_exists_isPrimalFeasible_and_optimal {d m Nt Nx Nω Nξ : ℕ} [NeZero Nx]
    {dt hx L : ℝ} (hdt : 0 < dt) (hhx : 0 < hx) {uAvg : PhaseGrid 1 Nξ → Fin 1 → ℝ}
    {fAvg : PhaseGrid 1 Nξ → Fin 1 → Fin d → ℝ} {εVisc : PhaseGrid 1 Nξ → ℝ}
    (ηAvg : PhaseGrid 1 Nξ → ℝ) {lMin lMax : PhaseGrid 1 Nξ}
    (hlMin : ∀ l, uAvg lMin 0 ≤ uAvg l 0) (hlMax : ∀ l, uAvg l 0 ≤ uAvg lMax 0)
    (hfMin : ∀ l i, |fAvg l 0 i - fAvg lMin 0 i| ≤ L * (uAvg l 0 - uAvg lMin 0))
    (hfMax : ∀ l i, |fAvg lMax 0 i - fAvg l 0 i| ≤ L * (uAvg lMax 0 - uAvg l 0))
    (hVisc : ∀ l, εVisc l = hx * L / 2) (hCFL : (d : ℝ) * L * dt ≤ hx)
    {w : CollocationGrid m Nω → ℝ} (hw_nn : ∀ q, 0 ≤ w q)
    (hw_sum : ∑ q : CollocationGrid m Nω, w q = 1)
    {f0 : CollocationGrid m Nω → DetSingleCol d 1 Nx Nξ → ℝ}
    (hf0_nn : ∀ q kl, 0 ≤ f0 q kl)
    (hf0_sum : ∀ q k, ∑ l : PhaseGrid 1 Nξ, f0 q (k, l) = 1) :
    let F0 : RandSingleCol d m 1 Nx Nω Nξ → ℝ := fun ⟨⟨k, q⟩, l⟩ ↦ w q * f0 q (k, l)
    (∃ F, LinearProgramming.IsPrimalFeasible
        (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
        (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) ∧
      ∃ FStar, LinearProgramming.IsPrimalOptimal
        (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
        (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0)
        (-randAllStepXi d m Nt Nx Nω ηAvg) FStar := by
  classical
  intro F0
  have hex : ∀ q : CollocationGrid m Nω, ∃ Fq, LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc (f0 q)) Fq := fun q ↦
    (cfl_exists_isPrimalFeasible_and_optimal hdt hhx ηAvg hlMin hlMax hfMin hfMax hVisc hCFL
      (hf0_nn q) (hf0_sum q)).1
  let Fq : CollocationGrid m Nω → DetAllCol d 1 Nt Nx Nξ → ℝ := fun q ↦ (hex q).choose
  have hFq : ∀ q, (∀ j k l, 0 ≤ Fq q (j, (k, l))) ∧
      (∀ j k, ∑ l : PhaseGrid 1 Nξ, Fq q (j, (k, l)) = 1) ∧
      ∀ j k a, laxFriedrichsCellResidual dt hx uAvg fAvg εVisc
        (prevTimeSlice (f0 q) (Fq q) j) (fun kl ↦ Fq q (j, kl)) k a = 0 := fun q ↦
    (isPrimalFeasible_detAllStepMatrix_iff hdt hhx uAvg fAvg εVisc (f0 q) (Fq q)).mp
      (hex q).choose_spec
  let F : RandAllCol d m 1 Nt Nx Nω Nξ → ℝ := fun ⟨j, ⟨⟨k, q⟩, l⟩⟩ ↦ w q * Fq q (j, (k, l))
  have hfeas : LinearProgramming.IsPrimalFeasible
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
      (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F := by
    rw [isPrimalFeasible_randAllStepMatrix_iff hdt hhx]
    refine ⟨fun j k q l ↦ mul_nonneg (hw_nn q) ((hFq q).1 j k l), fun j k ↦ ?_, fun j k q a ↦ ?_⟩
    · simp_rw [F, ← Finset.mul_sum, (hFq _).2.1 j k, mul_one, hw_sum]
    · have hprev : (fun kl : DetSingleCol d 1 Nx Nξ ↦ randPrevTimeSlice F0 F j ((kl.1, q), kl.2)) =
          w q • prevTimeSlice (f0 q) (Fq q) j := by
        ext ⟨k', l'⟩; by_cases hj : j.1 = 0
        · simp [hj, F0]
        · simp [randPrevTimeSlice_of_ne_zero F0 F j hj,
            prevTimeSlice_of_ne_zero (f0 q) (Fq q) j hj, F]
      have hnext : (fun kl : DetSingleCol d 1 Nx Nξ ↦ F (j, ((kl.1, q), kl.2))) =
          w q • fun kl ↦ Fq q (j, kl) := rfl
      rw [hprev, hnext, laxFriedrichsCellResidual_smul, (hFq q).2.2 j k a, mul_zero]
  exact ⟨⟨F, hfeas⟩,
    exists_isPrimalOptimal_randAllStepMatrix_of_feasible dt hx uAvg fAvg εVisc ηAvg F0 ⟨F, hfeas⟩⟩

/-- Discrete expected-value observable integrated across the collocation and phase-space grids. -/
def randDiscreteExpectedSolution {d m n Nt Nx Nω Nξ : ℕ}
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ)
    (j : Fin Nt) (k : SpaceGrid d Nx) (a : Fin n) : ℝ :=
  ∑ q : CollocationGrid m Nω, ∑ l : PhaseGrid n Nξ, uAvg l a * F (j, ((k, q), l))

@[simp] theorem randDiscreteExpectedSolution_apply {d m n Nt Nx Nω Nξ : ℕ}
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ)
    (j : Fin Nt) (k : SpaceGrid d Nx) (a : Fin n) :
    randDiscreteExpectedSolution uAvg F j k a =
      ∑ q : CollocationGrid m Nω, ∑ l : PhaseGrid n Nξ, uAvg l a * F (j, ((k, q), l)) := by rfl

/-- Single-sum quadrature form of `randDiscreteExpectedSolution` over
`CollocationGrid m Nω × PhaseGrid n Nξ` of cardinality `Nω ^ m * Nξ ^ n`. -/
theorem randDiscreteExpectedSolution_eq_prod_sum_and_card {d m n Nt Nx Nω Nξ : ℕ}
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (F : RandAllCol d m n Nt Nx Nω Nξ → ℝ)
    (j : Fin Nt) (k : SpaceGrid d Nx) (a : Fin n) :
    randDiscreteExpectedSolution uAvg F j k a =
        (∑ ql : CollocationGrid m Nω × PhaseGrid n Nξ,
          uAvg ql.2 a * F (j, ((k, ql.1), ql.2))) ∧
      Fintype.card (CollocationGrid m Nω × PhaseGrid n Nξ) = Nω ^ m * Nξ ^ n :=
  ⟨by rw [randDiscreteExpectedSolution_apply, Fintype.sum_prod_type], by simp⟩

/-- Exact collocation-expectation recovery of `randDiscreteExpectedSolution` on weighted product
trajectories `F (j, ((k, q), l)) = w q * Fq q (j, (k, l))`. -/
theorem randDiscreteExpectedSolution_weighted {d m n Nt Nx Nω Nξ : ℕ}
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (w : CollocationGrid m Nω → ℝ)
    (Fq : CollocationGrid m Nω → DetAllCol d n Nt Nx Nξ → ℝ)
    (j : Fin Nt) (k : SpaceGrid d Nx) (a : Fin n) :
    randDiscreteExpectedSolution uAvg
        (fun ⟨j', ⟨⟨k', q⟩, l⟩⟩ ↦ w q * Fq q (j', (k', l))) j k a =
      ∑ q : CollocationGrid m Nω,
        w q * ∑ l : PhaseGrid n Nξ, uAvg l a * Fq q (j, (k, l)) := by
  simp only [randDiscreteExpectedSolution_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Papers.arxiv_2604_11825

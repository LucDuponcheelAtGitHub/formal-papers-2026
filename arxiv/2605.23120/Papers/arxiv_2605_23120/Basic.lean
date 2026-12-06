module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Preliminaries and Generalized Massey Theorem

This module formalizes the foundational definitions and results of Sections 2.1, 2.3, 3, and 4
(including Example `\label{ex:lcd}`, the structure matrix `aI + bJ`, its nondegeneracy determinant
formula, permutation closure of `M`-LCD codes, and the definition of GI-reducibility) of Keita
Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized Inner Products"*
(`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.IsGraphIso`: isomorphism of edge-weighted directed graphs on `Fin n`
  via permutation conjugation `Pᵀ * A₁ * P = A₂`.
* `Papers.arxiv_2605_23120.permCode`: right coordinate-permutation action `C P` on linear
  codes, compatible with `TauCeti.IsPermutationEquivalent`.
* `Papers.arxiv_2605_23120.mDual`, `Papers.arxiv_2605_23120.mHull`,
  `Papers.arxiv_2605_23120.IsMLCD`: generalized `M`-dual code, `M`-hull, and `M`-LCD code
  predicates, reducing to Euclidean dual and `Submodule.IsLCD` at `M = 1`.
* `Papers.arxiv_2605_23120.finrank_mHull_eq_sub_rank`: hull dimension formula
  `dim Hull_M(C) = k - rank(G * M * Gᵀ)`.
* `Papers.arxiv_2605_23120.IsOrthProjector`, `Papers.arxiv_2605_23120.genProj`,
  `Papers.arxiv_2605_23120.codeProj`, `Papers.arxiv_2605_23120.isMLCD_iff_isUnit_gram`,
  `Papers.arxiv_2605_23120.isOrthProjector_genProj`,
  `Papers.arxiv_2605_23120.codeProj_eq_genProj`,
  `Papers.arxiv_2605_23120.isOrthProjector_codeProj`: Generalized Massey Theorem and
  basis-independence of `Π_{C, M}`.
* `Papers.arxiv_2605_23120.massey_isLCD_iff_isUnit`,
  `Papers.arxiv_2605_23120.codeProj_one_permCode`,
  `Papers.arxiv_2605_23120.bardet_gi_reduction`,
  `Papers.arxiv_2605_23120.example_lcd_reduction`: Massey's theorem, Bardet et al.'s
  LCD-to-GI reduction, and the worked ternary `[4, 2]₃` LCD example.
* `Papers.arxiv_2605_23120.onesMatrix`, `Papers.arxiv_2605_23120.affineAllOnes`,
  `Papers.arxiv_2605_23120.det_affineAllOnes`, `Papers.arxiv_2605_23120.IsGIReducible`:
  all-ones matrix `J`, permutation-invariant structure matrices `M = aI + bJ`, determinant
  formula `a^{n-1}(a + nb)`, and GI-reducibility via orthogonal projectors.

## Source correspondence

* Section 2.1 (`\label{sec:preliminaries}`, Codes, graphs, and the LCD-to-GI reduction):
  `IsGraphIso`, `permMatrix_mul_transpose_permMatrix`, `transpose_permMatrix_mul_permMatrix`,
  `isGraphIso_refl`, `isGraphIso_symm`, `isGraphIso_trans`, `isGraphIso_transpose`, `permCode`,
  `isPermutationEquivalent_iff_exists_permCode`, `massey_isLCD_iff_isUnit`,
  `massey_isOrthProjector`, `codeProj_one_permCode`, `bardet_gi_reduction`,
  `exLcdGenG`, `exLcdPerm`, `exLcdCodeC`, `exLcdCodeC'`, `exLcdProjC`, `exLcdProjC'`,
  `example_lcd_reduction`.
* Section 2.3 (`Generalized hulls`): `mDual`, `mHull`, `IsMLCD`,
  `finrank_mHull_eq_card_sub_rank`, `finrank_mHull_eq_sub_rank`,
  `finrank_mHull_eq_finrank_sub_rank`,
  `permMatrix_mul_affineAllOnes_mul_transpose`, `onesMatrix`, `affineAllOnes`,
  `det_affineAllOnes`, `isUnit_affineAllOnes_iff`.
* Section 3: `IsOrthProjector`, `genProj`, `codeProj`, `isMLCD_iff_isUnit_gram`,
  `isMLCD_iff_det_gram_ne_zero`, `isOrthProjector_genProj`, `codeProj_eq_genProj`,
  `isOrthProjector_codeProj`, `codeProj_permCode`,
  `IsMLCD.permCode_of_conj_eq`, `isPermutationEquivalent_of_isGraphIso_codeProj`,
  `IsMLCD.permCode`, `isPermutationEquivalent_iff_isGraphIso_affineAllOnes`.
* Section 4: `IsGIReducible`,
  `isGIReducible_def`, `isGIReducible_iff_exists_isMLCD`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule TauCeti
open scoped Matrix

section GraphIsomorphism

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Two edge-weighted directed graphs on `Fin n` with adjacency matrices `A₁, A₂` are isomorphic
if there exists a permutation `π : Equiv.Perm (Fin n)` such that `P_πᵀ * A₁ * P_π = A₂`. -/
def IsGraphIso (A₁ A₂ : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ π : Equiv.Perm (Fin n),
    (π.permMatrix F)ᵀ * A₁ * π.permMatrix F = A₂

/-- Definitional unfolding of `IsGraphIso`. -/
theorem isGraphIso_def (A₁ A₂ : Matrix (Fin n) (Fin n) F) :
    IsGraphIso A₁ A₂ ↔
      ∃ π : Equiv.Perm (Fin n), (π.permMatrix F)ᵀ * A₁ * π.permMatrix F = A₂ :=
  Iff.rfl

/-- Right-multiplying `π.permMatrix F` by `(π⁻¹).permMatrix F` gives the identity matrix. -/
@[local simp]
theorem permMatrix_mul_inv (π : Equiv.Perm (Fin n)) :
    π.permMatrix F * (π⁻¹).permMatrix F = 1 := by
  rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Left-multiplying `π.permMatrix F` by `(π⁻¹).permMatrix F` gives the identity matrix. -/
@[local simp]
theorem permMatrix_inv_mul (π : Equiv.Perm (Fin n)) :
    (π⁻¹).permMatrix F * π.permMatrix F = 1 := by
  rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Orthogonality identity `P_π * P_πᵀ = 1` for permutation matrices. -/
theorem permMatrix_mul_transpose_permMatrix (π : Equiv.Perm (Fin n)) :
    π.permMatrix F * (π.permMatrix F)ᵀ = 1 := by
  rw [transpose_permMatrix, permMatrix_mul_inv]

/-- Orthogonality identity `P_πᵀ * P_π = 1` for permutation matrices. -/
theorem transpose_permMatrix_mul_permMatrix (π : Equiv.Perm (Fin n)) :
    (π.permMatrix F)ᵀ * π.permMatrix F = 1 := by
  rw [transpose_permMatrix, permMatrix_inv_mul]

/-- Graph isomorphism is reflexive. -/
@[refl]
theorem isGraphIso_refl (A : Matrix (Fin n) (Fin n) F) : IsGraphIso A A :=
  ⟨1, by simp⟩

/-- Graph isomorphism is symmetric. -/
@[symm]
theorem isGraphIso_symm {A₁ A₂ : Matrix (Fin n) (Fin n) F} (h : IsGraphIso A₁ A₂) :
    IsGraphIso A₂ A₁ := by
  obtain ⟨π, rfl⟩ := h
  refine ⟨π⁻¹, ?_⟩
  simp only [transpose_permMatrix, inv_inv]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permMatrix_mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, permMatrix_mul_inv, Matrix.mul_one]

/-- Graph isomorphism is transitive. -/
@[trans]
theorem isGraphIso_trans {A₁ A₂ A₃ : Matrix (Fin n) (Fin n) F}
    (h₁₂ : IsGraphIso A₁ A₂) (h₂₃ : IsGraphIso A₂ A₃) : IsGraphIso A₁ A₃ := by
  obtain ⟨π, rfl⟩ := h₁₂
  obtain ⟨σ, rfl⟩ := h₂₃
  refine ⟨σ * π, ?_⟩
  rw [permMatrix_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Graph isomorphism commutes with transposition (preserving undirectedness). -/
theorem isGraphIso_transpose {A₁ A₂ : Matrix (Fin n) (Fin n) F}
    (h : IsGraphIso A₁ A₂) : IsGraphIso A₁ᵀ A₂ᵀ := by
  obtain ⟨π, rfl⟩ := h
  refine ⟨π, ?_⟩
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

end GraphIsomorphism

section PermCodes

variable {F : Type*} [Field F] {n : ℕ}

/-- Right action of a coordinate permutation `π` on a linear code `C`, sending row vectors
`x ↦ x ᵥ* π.permMatrix F`. -/
def permCode (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)) : LinearCode F (Fin n) :=
  C.map (LinearEquiv.funCongrLeft F F π.symm : (Fin n → F) →ₗ[F] (Fin n → F))

/-- Definitional unfolding of `permCode`. -/
theorem permCode_def (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)) :
    permCode C π = C.map (LinearEquiv.funCongrLeft F F π.symm : (Fin n → F) →ₗ[F] (Fin n → F)) := by
  rfl

/-- Membership in `permCode C π` corresponds to right-multiplying a codeword of `C` by
`π.permMatrix F`. -/
theorem mem_permCode_iff {C : LinearCode F (Fin n)} {π : Equiv.Perm (Fin n)} {y : Fin n → F} :
    y ∈ permCode C π ↔ ∃ x ∈ C, x ᵥ* π.permMatrix F = y := by
  simp only [permCode, Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ vecMul_permMatrix π⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ (vecMul_permMatrix π).symm⟩⟩

/-- Acting by the identity permutation leaves `C` unchanged. -/
@[simp]
theorem permCode_one (C : LinearCode F (Fin n)) : permCode C 1 = C := by
  ext y; simp [mem_permCode_iff]

/-- Right action associativity `permCode (permCode C π) σ = permCode C (σ * π)`. -/
theorem permCode_mul (C : LinearCode F (Fin n)) (π σ : Equiv.Perm (Fin n)) :
    permCode (permCode C π) σ = permCode C (σ * π) := by
  ext y; simp only [mem_permCode_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by rw [permMatrix_mul, Matrix.vecMul_vecMul]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x ᵥ* π.permMatrix F, ⟨x, hx, rfl⟩, by rw [permMatrix_mul, Matrix.vecMul_vecMul]⟩

/-- Two codes over `Fin n` are permutation equivalent if and only if one is `permCode` of the
other for some `π : Equiv.Perm (Fin n)`. -/
theorem isPermutationEquivalent_iff_exists_permCode {C₁ C₂ : LinearCode F (Fin n)} :
    IsPermutationEquivalent C₁ C₂ ↔ ∃ π : Equiv.Perm (Fin n), permCode C₁ π = C₂ :=
  TauCeti.isPermutationEquivalent_iff

/-- Right-multiplying a generator matrix `G` by `π.permMatrix F` generates `permCode C π`. -/
theorem generatedBy_mul_permMatrix {ρ : Type*} [Fintype ρ] {C : LinearCode F (Fin n)}
    {G : Matrix ρ (Fin n) F} (hG : C.IsGeneratorMatrix G) (π : Equiv.Perm (Fin n)) :
    (permCode C π).IsGeneratorMatrix (G * π.permMatrix F) := by
  rw [LinearCode.isGeneratorMatrix_def] at hG ⊢
  ext y
  rw [Matrix.mem_generatedBy_iff, mem_permCode_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* G, hG ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
      Matrix.vecMul_vecMul a G (π.permMatrix F)⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hG, Matrix.mem_generatedBy_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, (Matrix.vecMul_vecMul a G (π.permMatrix F)).symm⟩

/-- Right-multiplying a full-row-rank generator matrix by `π.permMatrix F` preserves linear
independence of its rows. -/
theorem linearIndependent_row_mul_permMatrix {ρ : Type*} [Finite ρ]
    {G : Matrix ρ (Fin n) F} (hli : LinearIndependent F G.row) (π : Equiv.Perm (Fin n)) :
    LinearIndependent F (G * π.permMatrix F).row := by
  cases nonempty_fintype ρ
  rw [← Matrix.vecMul_injective_iff] at hli ⊢
  intro a b hab
  apply hli
  have h1 := congrArg (· ᵥ* (π⁻¹).permMatrix F) hab
  simpa only [Matrix.vecMul_vecMul, Matrix.mul_assoc, permMatrix_mul_inv, Matrix.mul_one] using h1

/-- Coordinate permutation preserves the dimension of a linear code. -/
@[simp]
theorem finrank_permCode (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)) :
    Module.finrank F (permCode C π) = Module.finrank F C := by
  exact (LinearEquiv.ofSubmodules (LinearEquiv.funCongrLeft F F π.symm) C
    (permCode C π) rfl).finrank_eq.symm

end PermCodes

section GeneralizedMassey

variable {F : Type*} [Field F] {n : ℕ}

/-- The generalized `M`-dual of a linear code `C ≤ (Fin n → F)`:
`C^{⊥_M} = {y : x ⬝ᵥ (M *ᵥ y) = 0 for all x ∈ C}`. -/
def mDual (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) : LinearCode F (Fin n) :=
  LinearMap.BilinForm.orthogonal (Matrix.toBilin' M) C

/-- Definitional unfolding of `mDual`. -/
theorem mDual_def (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) :
    mDual M C = LinearMap.BilinForm.orthogonal (Matrix.toBilin' M) C := by
  rfl

@[simp]
theorem mem_mDual_iff {M : Matrix (Fin n) (Fin n) F} {C : LinearCode F (Fin n)}
    {y : Fin n → F} :
    y ∈ mDual M C ↔ ∀ x ∈ C, x ⬝ᵥ (M *ᵥ y) = 0 := by
  simp only [mDual, LinearMap.BilinForm.mem_orthogonal_iff, Matrix.toBilin'_apply']

@[simp]
theorem mDual_one (C : LinearCode F (Fin n)) :
    mDual (1 : Matrix (Fin n) (Fin n) F) C = C.euclideanDual := by
  ext y; simp [mem_mDual_iff, Submodule.mem_euclideanDual]

/-- The generalized `M`-hull of `C`: `Hull_M(C) = C ⊓ C^{⊥_M}`. -/
def mHull (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) : LinearCode F (Fin n) :=
  C ⊓ mDual M C

/-- Definitional unfolding of `mHull`. -/
theorem mHull_def (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) :
    mHull M C = C ⊓ mDual M C := by
  rfl

/-- Membership in `mHull M C` means belonging to `C` and being `M`-orthogonal to all of `C`. -/
theorem mem_mHull_iff {M : Matrix (Fin n) (Fin n) F} {C : LinearCode F (Fin n)}
    {x : Fin n → F} :
    x ∈ mHull M C ↔ x ∈ C ∧ ∀ y ∈ C, y ⬝ᵥ (M *ᵥ x) = 0 := by
  simp only [mHull, Submodule.mem_inf, mem_mDual_iff]

@[simp]
theorem mHull_one (C : LinearCode F (Fin n)) :
    mHull (1 : Matrix (Fin n) (Fin n) F) C = C ⊓ C.euclideanDual := by
  simp [mHull]

/-- A code `C` is `M`-LCD when `Hull_M(C) = {0}`, i.e., `Disjoint C (mDual M C)`. -/
def IsMLCD (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) : Prop :=
  Disjoint C (mDual M C)

/-- Definitional unfolding of `IsMLCD`. -/
theorem isMLCD_def (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) :
    IsMLCD M C ↔ Disjoint C (mDual M C) := by
  rfl

/-- `C` is `M`-LCD if and only if its `M`-hull is trivial (`⊥`). -/
theorem isMLCD_iff_mHull_eq_bot (M : Matrix (Fin n) (Fin n) F) (C : LinearCode F (Fin n)) :
    IsMLCD M C ↔ mHull M C = ⊥ := by
  exact disjoint_iff

@[simp]
theorem isMLCD_one_iff (C : LinearCode F (Fin n)) :
    IsMLCD (1 : Matrix (Fin n) (Fin n) F) C ↔ C.IsLCD := by
  rw [isMLCD_def, mDual_one, Submodule.isLCD_def]

/-- Zero is the unique vector lying both in an `M`-LCD code `C` and in `mDual M C`. -/
theorem IsMLCD.eq_zero_of_mem_of_mem_mDual {M : Matrix (Fin n) (Fin n) F}
    {C : LinearCode F (Fin n)} (hC : IsMLCD M C) {x : Fin n → F}
    (hx : x ∈ C) (hx' : x ∈ mDual M C) : x = 0 :=
  (Submodule.mem_bot F).mp (Disjoint.le_bot hC ⟨hx, hx'⟩)

/-- Index-generic hull dimension formula: for any full-row-rank generator matrix
`G : Matrix ρ (Fin n) F` of `C`, `dim Hull_M(C) = |ρ| - rank(G * M * Gᵀ)`. -/
theorem finrank_mHull_eq_card_sub_rank {ρ : Type*} [Fintype ρ]
    {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (M : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (mHull M C) = Fintype.card ρ - (G * M * Gᵀ).rank := by
  classical
  have hmem : ∀ a : ρ → F, a ᵥ* G ∈ mHull M C ↔ a ∈ (G * M * Gᵀ).checkedBy := by
    intro a
    rw [mem_mHull_iff, Matrix.mem_checkedBy_iff]
    have haC : a ᵥ* G ∈ C :=
      (LinearCode.isGeneratorMatrix_def C G).mp hG ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    rw [and_iff_right haC]
    have hforall : (∀ y ∈ C, y ⬝ᵥ (M *ᵥ (a ᵥ* G)) = 0) ↔
        ∀ b : ρ → F, (b ᵥ* G) ⬝ᵥ (M *ᵥ (a ᵥ* G)) = 0 := by
      refine ⟨fun h b => h _ ((LinearCode.isGeneratorMatrix_def C G).mp hG ▸
        Matrix.mem_generatedBy_iff.mpr ⟨b, rfl⟩), fun h y hy => ?_⟩
      rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff] at hy
      obtain ⟨b, rfl⟩ := hy
      exact h b
    rw [hforall]
    have hdot : ∀ b : ρ → F,
        (b ᵥ* G) ⬝ᵥ (M *ᵥ (a ᵥ* G)) = b ⬝ᵥ ((G * M * Gᵀ) *ᵥ a) := fun b => by
      rw [← Matrix.mulVec_transpose G a, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    simp_rw [hdot]
    exact ⟨fun hb => funext fun i => by simpa using hb (Pi.single i 1),
      fun ha b => by rw [ha, dotProduct_zero]⟩
  have hmap : Submodule.map G.vecMulLinear (G * M * Gᵀ).checkedBy = mHull M C := by
    ext x; rw [Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (hmem a).mpr ha
    · intro hx
      have hxC : x ∈ C := hx.1
      rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff] at hxC
      obtain ⟨a, rfl⟩ := hxC
      exact ⟨a, (hmem a).mp hx, rfl⟩
  have hinj : Function.Injective G.vecMulLinear := by
    rw [Matrix.coe_vecMulLinear]
    exact Matrix.vecMul_injective_iff.mpr hli
  have heq : Module.finrank F (mHull M C) = Module.finrank F (G * M * Gᵀ).checkedBy := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective G.vecMulLinear hinj (G * M * Gᵀ).checkedBy).finrank_eq.symm
  have hchk := Matrix.finrank_checkedBy (G * M * Gᵀ)
  omega

/-- For an `[n, k]` code `C` with full-row-rank generator matrix `G : Matrix (Fin k) (Fin n) F`,
`dim Hull_M(C) = k - rank(G * M * Gᵀ)`. -/
theorem finrank_mHull_eq_sub_rank {k : ℕ}
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (M : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (mHull M C) = k - (G * M * Gᵀ).rank := by
  simpa using finrank_mHull_eq_card_sub_rank hG hli M

/-- Hull dimension formula expressed directly in terms of `Module.finrank F C` for any
full-row-rank generator matrix `G : Matrix ρ (Fin n) F` of `C`. -/
theorem finrank_mHull_eq_finrank_sub_rank {ρ : Type*} [Fintype ρ]
    {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (M : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (mHull M C) = Module.finrank F C - (G * M * Gᵀ).rank := by
  rw [finrank_mHull_eq_card_sub_rank hG hli M,
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli]

/-- Generalized Massey Gram criterion: a code `C` with full-row-rank generator matrix `G` is
`M`-LCD if and only if `G * M * Gᵀ` is nonsingular (`IsUnit (G * M * Gᵀ)`). -/
theorem isMLCD_iff_isUnit_gram {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (M : Matrix (Fin n) (Fin n) F) :
    IsMLCD M C ↔ IsUnit (G * M * Gᵀ) := by
  rw [isMLCD_iff_mHull_eq_bot, ← Submodule.finrank_eq_zero,
    finrank_mHull_eq_card_sub_rank hG hli M, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot.symm, ← Submodule.finrank_eq_zero,
    ← Matrix.checkedBy_def]
  have hchk := Matrix.finrank_checkedBy (G * M * Gᵀ)
  omega

/-- Determinant form of Generalized Massey: `C` is `M`-LCD if and only if
`(G * M * Gᵀ).det ≠ 0`. -/
theorem isMLCD_iff_det_gram_ne_zero {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (M : Matrix (Fin n) (Fin n) F) :
    IsMLCD M C ↔ (G * M * Gᵀ).det ≠ 0 := by
  rw [isMLCD_iff_isUnit_gram hG hli M, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Predicate that `P` is the `M`-orthogonal projector onto `C` (row-vector convention):
`P * P = P`, `Im(P) = C`, and `v ᵥ* P = v → w ᵥ* P = 0 → v ⬝ᵥ (M *ᵥ w) = 0`. -/
structure IsOrthProjector (M : Matrix (Fin n) (Fin n) F)
    (C : LinearCode F (Fin n)) (P : Matrix (Fin n) (Fin n) F) : Prop where
  /-- Idempotence `P² = P`. -/
  idem : P * P = P
  /-- Row-space image `Im(P) = C`. -/
  range_eq : LinearMap.range P.vecMulLinear = C
  /-- `M`-orthogonality between fixed vectors (`Im(P)`) and annihilated vectors (`ker(P)`). -/
  orth : ∀ v w : Fin n → F, v ᵥ* P = v → w ᵥ* P = 0 → v ⬝ᵥ (M *ᵥ w) = 0

/-- Explicit formula `Π_{G, M} = M * Gᵀ * (G * M * Gᵀ)⁻¹ * G` for the generalized orthogonal
projector attached to generator matrix `G` and structure matrix `M`. -/
def genProj {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (G : Matrix ρ (Fin n) F) (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  M * Gᵀ * (G * M * Gᵀ)⁻¹ * G

/-- Definitional unfolding of `genProj`. -/
theorem genProj_def {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (G : Matrix ρ (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    genProj G M = M * Gᵀ * (G * M * Gᵀ)⁻¹ * G := by
  rfl

/-- Generalized Massey projector theorem: when `M` is symmetric and `C` is `M`-LCD with
full-row-rank generator matrix `G`, `genProj G M` is an `M`-orthogonal projector onto `C`. -/
theorem isOrthProjector_genProj {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hLCD : IsMLCD M C) :
    IsOrthProjector M C (genProj G M) := by
  let Gram : Matrix ρ ρ F := G * M * Gᵀ
  have hunit : IsUnit Gram := (isMLCD_iff_isUnit_gram hG hli M).mp hLCD
  have hdet : IsUnit Gram.det := hunit.map Matrix.detMonoidHom
  have hmul_inv : Gram * Gram⁻¹ = 1 := Matrix.mul_nonsing_inv Gram hdet
  have hinv_mul : Gram⁻¹ * Gram = 1 := Matrix.nonsing_inv_mul Gram hdet
  refine ⟨?_, ?_, ?_⟩
  · -- Idempotence: Π * Π = Π
    calc
      genProj G M * genProj G M
        = (M * Gᵀ) * (Gram⁻¹ * Gram) * Gram⁻¹ * G := by
          simp only [genProj, Gram, Matrix.mul_assoc]
      _ = (M * Gᵀ) * (1 : Matrix ρ ρ F) * Gram⁻¹ * G := by rw [hinv_mul]
      _ = genProj G M := by simp [genProj, Gram, Matrix.mul_assoc]
  · -- Range = C
    ext y
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff]
      refine ⟨w ᵥ* (M * Gᵀ * Gram⁻¹), ?_⟩
      simp only [genProj, Gram, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    · intro hy
      rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff] at hy
      obtain ⟨c, rfl⟩ := hy
      refine ⟨c ᵥ* G, ?_⟩
      rw [Matrix.vecMulLinear_apply]
      calc
        (c ᵥ* G) ᵥ* (M * Gᵀ * Gram⁻¹ * G)
          = (c ᵥ* (Gram * Gram⁻¹)) ᵥ* G := by
            simp only [Gram, Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = c ᵥ* G := by rw [hmul_inv, Matrix.vecMul_one]
  · -- M-orthogonality
    intro v w hv hw
    have hvC : v ∈ C := by
      rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff]
      refine ⟨v ᵥ* (M * Gᵀ * Gram⁻¹), ?_⟩
      simpa only [genProj, Gram, Matrix.vecMul_vecMul, Matrix.mul_assoc] using hv
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff] at hvC
    obtain ⟨c, rfl⟩ := hvC
    have hw1 : (w ᵥ* (M * Gᵀ * Gram⁻¹)) ᵥ* G = 0 := by
      simpa only [genProj, Gram, Matrix.vecMul_vecMul, Matrix.mul_assoc] using hw
    have hinj : Function.Injective G.vecMul := Matrix.vecMul_injective_iff.mpr hli
    have hw2 : w ᵥ* (M * Gᵀ * Gram⁻¹) = 0 :=
      hinj (hw1.trans (Matrix.zero_vecMul G).symm)
    have hw3 : w ᵥ* (M * Gᵀ) = 0 := by
      calc
        w ᵥ* (M * Gᵀ) = (w ᵥ* (M * Gᵀ * Gram⁻¹)) ᵥ* Gram := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_assoc (M * Gᵀ) Gram⁻¹ Gram, hinv_mul,
            Matrix.mul_one]
        _ = 0 ᵥ* Gram := by rw [hw2]
        _ = 0 := Matrix.zero_vecMul _
    have hgm : (G * M) *ᵥ w = w ᵥ* (M * Gᵀ) := by
      calc
        (G * M) *ᵥ w = (G * Mᵀ) *ᵥ w := by rw [hM]
        _ = (M * Gᵀ)ᵀ *ᵥ w := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = w ᵥ* (M * Gᵀ) := Matrix.mulVec_transpose (M * Gᵀ) w
    calc
      (c ᵥ* G) ⬝ᵥ (M *ᵥ w) = c ⬝ᵥ (G *ᵥ (M *ᵥ w)) :=
        (Matrix.dotProduct_mulVec c G (M *ᵥ w)).symm
      _ = c ⬝ᵥ ((G * M) *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
      _ = c ⬝ᵥ (w ᵥ* (M * Gᵀ)) := by rw [hgm]
      _ = 0 := by rw [hw3, dotProduct_zero]

/-- Uniqueness of the `M`-orthogonal projector onto an `M`-LCD code `C`. -/
theorem eq_of_isOrthProjector {M : Matrix (Fin n) (Fin n) F}
    {C : LinearCode F (Fin n)} (hLCD : IsMLCD M C)
    {P₁ P₂ : Matrix (Fin n) (Fin n) F}
    (h₁ : IsOrthProjector M C P₁) (h₂ : IsOrthProjector M C P₂) :
    P₁ = P₂ := by
  ext i j
  have hrow : ∀ w : Fin n → F, w ᵥ* P₁ = w ᵥ* P₂ := by
    intro w
    let z : Fin n → F := w - w ᵥ* P₂
    have hz2 : z ᵥ* P₂ = 0 := by
      rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, h₂.idem, sub_self]
    have hw2C : w ᵥ* P₂ ∈ C := by
      rw [← h₂.range_eq]
      exact ⟨w, rfl⟩
    have hw2_1 : (w ᵥ* P₂) ᵥ* P₁ = w ᵥ* P₂ := by
      rw [← h₁.range_eq] at hw2C
      obtain ⟨y, hy⟩ := hw2C
      rw [Matrix.vecMulLinear_apply] at hy
      rw [← hy, Matrix.vecMul_vecMul, h₁.idem]
    let u : Fin n → F := z ᵥ* P₁
    have huC : u ∈ C := by
      rw [← h₁.range_eq]
      exact ⟨z, rfl⟩
    have hu1 : u ᵥ* P₁ = u := by
      rw [Matrix.vecMul_vecMul, h₁.idem]
    have hzu1 : (z - u) ᵥ* P₁ = 0 := by
      rw [Matrix.sub_vecMul, hu1, sub_self]
    have huDual : u ∈ mDual M C := by
      rw [mem_mDual_iff]
      intro v hvC
      have hv1 : v ᵥ* P₁ = v := by
        rw [← h₁.range_eq] at hvC
        obtain ⟨y, hy⟩ := hvC
        rw [Matrix.vecMulLinear_apply] at hy
        rw [← hy, Matrix.vecMul_vecMul, h₁.idem]
      have hv2 : v ᵥ* P₂ = v := by
        rw [← h₂.range_eq] at hvC
        obtain ⟨y, hy⟩ := hvC
        rw [Matrix.vecMulLinear_apply] at hy
        rw [← hy, Matrix.vecMul_vecMul, h₂.idem]
      have horth1 : v ⬝ᵥ (M *ᵥ (z - u)) = 0 := h₁.orth v (z - u) hv1 hzu1
      have horth2 : v ⬝ᵥ (M *ᵥ z) = 0 := h₂.orth v z hv2 hz2
      rw [Matrix.mulVec_sub, dotProduct_sub, horth2, zero_sub, neg_eq_zero] at horth1
      exact horth1
    have hu0 : u = 0 := hLCD.eq_zero_of_mem_of_mem_mDual huC huDual
    have hw_split : w = w ᵥ* P₂ + z := by simp [z]
    calc
      w ᵥ* P₁ = (w ᵥ* P₂ + z) ᵥ* P₁ := by rw [← hw_split]
      _ = (w ᵥ* P₂) ᵥ* P₁ + z ᵥ* P₁ := Matrix.add_vecMul _ _ _
      _ = w ᵥ* P₂ + u := by rw [hw2_1]
      _ = w ᵥ* P₂ := by rw [hu0, add_zero]
  simpa using congrFun (hrow (Pi.single i 1)) j

/-- Basis-independence of the generalized orthogonal projector: any two full-row-rank generator
matrices of `C` produce the same matrix `genProj G M`. -/
theorem genProj_eq_of_isGeneratorMatrix {ρ₁ ρ₂ : Type*}
    [Fintype ρ₁] [DecidableEq ρ₁] [Fintype ρ₂] [DecidableEq ρ₂]
    {C : LinearCode F (Fin n)}
    {G₁ : Matrix ρ₁ (Fin n) F} (hG₁ : C.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    {G₂ : Matrix ρ₂ (Fin n) F} (hG₂ : C.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hLCD : IsMLCD M C) :
    genProj G₁ M = genProj G₂ M :=
  eq_of_isOrthProjector hLCD
    (isOrthProjector_genProj hG₁ hli₁ hM hLCD)
    (isOrthProjector_genProj hG₂ hli₂ hM hLCD)

/-- Canonical generalized orthogonal projector `Π_{C, M}` attached to a linear code `C` and
structure matrix `M`. -/
def codeProj (C : LinearCode F (Fin n)) (M : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  genProj C.exists_isGeneratorMatrix.choose M

/-- `codeProj C M` agrees with `genProj G M` for any full-row-rank generator matrix `G` of `C`. -/
theorem codeProj_eq_genProj {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hLCD : IsMLCD M C) :
    codeProj C M = genProj G M := by
  have hc := C.exists_isGeneratorMatrix.choose_spec
  exact genProj_eq_of_isGeneratorMatrix hc.1 hc.2 hG hli hM hLCD

/-- Generalized orthogonal projector property for `codeProj C M` when `M` is symmetric and `C`
is `M`-LCD. -/
theorem isOrthProjector_codeProj {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M)
    {C : LinearCode F (Fin n)} (hLCD : IsMLCD M C) :
    IsOrthProjector M C (codeProj C M) := by
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  rw [codeProj_eq_genProj hG hli hM hLCD]
  exact isOrthProjector_genProj hG hli hM hLCD

/-- When `P * M * Pᵀ = M`, permuting an `M`-LCD code preserves the `M`-LCD property. -/
theorem IsMLCD.permCode_of_conj_eq {C : LinearCode F (Fin n)} {M : Matrix (Fin n) (Fin n) F}
    (hLCD : IsMLCD M C) (π : Equiv.Perm (Fin n))
    (hPM : π.permMatrix F * M * (π.permMatrix F)ᵀ = M) :
    IsMLCD M (permCode C π) := by
  set P : Matrix (Fin n) (Fin n) F := π.permMatrix F
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  have hGP : (permCode C π).IsGeneratorMatrix (G * P) := generatedBy_mul_permMatrix hG π
  have hliP : LinearIndependent F (G * P).row := linearIndependent_row_mul_permMatrix hli π
  have hgramP : (G * P) * M * (G * P)ᵀ = G * M * Gᵀ := by
    calc
      (G * P) * M * (G * P)ᵀ
        = G * (P * M * Pᵀ) * Gᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G * M * Gᵀ := by rw [hPM]
  rw [isMLCD_iff_isUnit_gram hGP hliP M, hgramP]
  exact (isMLCD_iff_isUnit_gram hG hli M).mp hLCD

/-- When `P * M * Pᵀ = M`, permuting a code conjugates its generalized orthogonal projector:
`Π_{C P, M} = Pᵀ * Π_{C, M} * P`. -/
theorem codeProj_permCode {C : LinearCode F (Fin n)} {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (hLCD : IsMLCD M C) (π : Equiv.Perm (Fin n))
    (hPM : π.permMatrix F * M * (π.permMatrix F)ᵀ = M) :
    codeProj (permCode C π) M = (π.permMatrix F)ᵀ * codeProj C M * π.permMatrix F := by
  set P : Matrix (Fin n) (Fin n) F := π.permMatrix F
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  have hGP : (permCode C π).IsGeneratorMatrix (G * P) := generatedBy_mul_permMatrix hG π
  have hliP : LinearIndependent F (G * P).row := linearIndependent_row_mul_permMatrix hli π
  have hgramP : (G * P) * M * (G * P)ᵀ = G * M * Gᵀ := by
    calc
      (G * P) * M * (G * P)ᵀ
        = G * (P * M * Pᵀ) * Gᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G * M * Gᵀ := by rw [hPM]
  have hLCDP : IsMLCD M (permCode C π) := hLCD.permCode_of_conj_eq π hPM
  have hPM_comm : P * M = M * P := by
    calc
      P * M = P * M * (Pᵀ * P) := by
        rw [transpose_permMatrix_mul_permMatrix, Matrix.mul_one]
      _ = (P * M * Pᵀ) * P := by simp only [Matrix.mul_assoc]
      _ = M * P := by rw [hPM]
  have hMPt : M * Pᵀ = Pᵀ * M := by
    have ht := congrArg Matrix.transpose hPM_comm
    simpa only [Matrix.transpose_mul, hM] using ht
  rw [codeProj_eq_genProj hGP hliP hM hLCDP, codeProj_eq_genProj hG hli hM hLCD]
  simp only [genProj, hgramP]
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M Pᵀ _, hMPt]
  simp only [Matrix.mul_assoc]

/-- Graph isomorphism of generalized orthogonal projectors always implies permutation equivalence
of the underlying `M`-LCD codes, for any symmetric matrix `M`. -/
theorem isPermutationEquivalent_of_isGraphIso_codeProj
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M)
    {C₁ C₂ : LinearCode F (Fin n)} (h₁ : IsMLCD M C₁) (h₂ : IsMLCD M C₂)
    (hiso : IsGraphIso (codeProj C₁ M) (codeProj C₂ M)) :
    IsPermutationEquivalent C₁ C₂ := by
  obtain ⟨π, hpi⟩ := hiso
  rw [isPermutationEquivalent_iff_exists_permCode]
  refine ⟨π, ?_⟩
  have hproj₁ := isOrthProjector_codeProj hM h₁
  have hproj₂ := isOrthProjector_codeProj hM h₂
  ext y
  rw [mem_permCode_iff, ← hproj₂.range_eq, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hproj₁.range_eq, LinearMap.mem_range] at hx
    obtain ⟨w, rfl⟩ := hx
    refine ⟨w ᵥ* π.permMatrix F, ?_⟩
    rw [← hpi]
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
    rw [permMatrix_mul_transpose_permMatrix, Matrix.one_mul]
  · rintro ⟨w, rfl⟩
    refine ⟨(w ᵥ* (π.permMatrix F)ᵀ) ᵥ* codeProj C₁ M, ?_, ?_⟩
    · have hmem : (w ᵥ* (π.permMatrix F)ᵀ) ᵥ* codeProj C₁ M ∈
          LinearMap.range (codeProj C₁ M).vecMulLinear :=
        ⟨w ᵥ* (π.permMatrix F)ᵀ, rfl⟩
      rwa [hproj₁.range_eq] at hmem
    · rw [← hpi]
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- Massey's criterion (1992): a linear code `C` with full-row-rank generator matrix `G` is
standard LCD if and only if `G * Gᵀ` is nonsingular. -/
theorem massey_isLCD_iff_isUnit {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode F (Fin n)} {G : Matrix ρ (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.IsLCD ↔ IsUnit (G * Gᵀ) := by
  simpa only [isMLCD_one_iff, Matrix.mul_one] using isMLCD_iff_isUnit_gram hG hli 1

/-- Standard orthogonal projector property for `codeProj C 1` when `C` is LCD. -/
theorem massey_isOrthProjector {C : LinearCode F (Fin n)} (hLCD : C.IsLCD) :
    IsOrthProjector (1 : Matrix (Fin n) (Fin n) F) C (codeProj C 1) :=
  isOrthProjector_codeProj Matrix.transpose_one ((isMLCD_one_iff C).mpr hLCD)

/-- For an LCD code `C`, permuting coordinates conjugates the standard orthogonal projector:
`Π_{C P} = Pᵀ * Π_C * P`. -/
theorem codeProj_one_permCode {C : LinearCode F (Fin n)} (hLCD : C.IsLCD)
    (π : Equiv.Perm (Fin n)) :
    codeProj (permCode C π) 1 = (π.permMatrix F)ᵀ * codeProj C 1 * π.permMatrix F :=
  codeProj_permCode Matrix.transpose_one ((isMLCD_one_iff C).mpr hLCD) π
    (by simp [permMatrix_mul_inv])

/-- Bardet et al. (2019): two LCD codes `C₁, C₂` of length `n` are permutation equivalent if and
only if their standard orthogonal projectors `Π_{C₁}, Π_{C₂}` are isomorphic as weighted graphs. -/
theorem bardet_gi_reduction {C₁ C₂ : LinearCode F (Fin n)}
    (h₁ : C₁.IsLCD) (h₂ : C₂.IsLCD) :
    IsPermutationEquivalent C₁ C₂ ↔ IsGraphIso (codeProj C₁ 1) (codeProj C₂ 1) := by
  have h₁' : IsMLCD (1 : Matrix (Fin n) (Fin n) F) C₁ := (isMLCD_one_iff C₁).mpr h₁
  have h₂' : IsMLCD (1 : Matrix (Fin n) (Fin n) F) C₂ := (isMLCD_one_iff C₂).mpr h₂
  constructor
  · rw [isPermutationEquivalent_iff_exists_permCode]
    rintro ⟨π, rfl⟩
    exact ⟨π, (codeProj_one_permCode h₁ π).symm⟩
  · exact isPermutationEquivalent_of_isGraphIso_codeProj Matrix.transpose_one h₁' h₂'

end GeneralizedMassey

section LCDExample

local instance instFactPrimeThreeBasic : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Generator matrix `G = [[1, 1, 0, 0], [0, 0, 1, 1]]` of the ternary `[4, 2]₃` LCD code in
Example `\ref{ex:lcd}`. -/
def exLcdGenG : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  !![1, 1, 0, 0; 0, 0, 1, 1]

/-- Definitional unfolding of `exLcdGenG`. -/
theorem exLcdGenG_def :
    exLcdGenG = !![(1 : ZMod 3), 1, 0, 0; 0, 0, 1, 1] := by
  rfl

/-- Coordinate transposition `σ = (2 3)` in 1-based paper notation (`Equiv.swap 1 2` on
`Fin 4`). -/
def exLcdPerm : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- Definitional unfolding of `exLcdPerm`. -/
theorem exLcdPerm_def : exLcdPerm = Equiv.swap (1 : Fin 4) 2 := by
  rfl

/-- The `[4, 2]₃` linear code `C = ⟨(1, 1, 0, 0), (0, 0, 1, 1)⟩` of Example `\ref{ex:lcd}`. -/
def exLcdCodeC : LinearCode (ZMod 3) (Fin 4) := exLcdGenG.generatedBy

/-- Definitional unfolding of `exLcdCodeC`. -/
theorem exLcdCodeC_def : exLcdCodeC = exLcdGenG.generatedBy := by
  rfl

/-- `exLcdCodeC` coincides with the submodule spanned by `(1, 1, 0, 0)` and `(0, 0, 1, 1)`. -/
theorem exLcdCodeC_eq_span :
    exLcdCodeC = Submodule.span (ZMod 3) {![(1 : ZMod 3), 1, 0, 0], ![0, 0, 1, 1]} := by
  ext x
  rw [exLcdCodeC_def, Matrix.mem_generatedBy_iff, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a 0, a 1, ?_⟩
    ext j
    fin_cases j <;> simp [exLcdGenG, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rintro ⟨c₀, c₁, rfl⟩
    refine ⟨![c₀, c₁], ?_⟩
    ext j
    fin_cases j <;> simp [exLcdGenG, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Permuted ternary `[4, 2]₃` code `C' = permCode C σ` of Example `\ref{ex:lcd}`. -/
def exLcdCodeC' : LinearCode (ZMod 3) (Fin 4) := permCode exLcdCodeC exLcdPerm

/-- Definitional unfolding of `exLcdCodeC'`. -/
theorem exLcdCodeC'_def : exLcdCodeC' = permCode exLcdCodeC exLcdPerm := by
  rfl

/-- Explicit `4 × 4` orthogonal projector `Π_C` of `exLcdCodeC`. -/
def exLcdProjC : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![2, 2, 0, 0; 2, 2, 0, 0; 0, 0, 2, 2; 0, 0, 2, 2]

/-- Definitional unfolding of `exLcdProjC`. -/
theorem exLcdProjC_def :
    exLcdProjC = !![(2 : ZMod 3), 2, 0, 0; 2, 2, 0, 0; 0, 0, 2, 2; 0, 0, 2, 2] := by
  rfl

/-- Explicit `4 × 4` orthogonal projector `Π_{C'}` of `exLcdCodeC'`. -/
def exLcdProjC' : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![2, 0, 2, 0; 0, 2, 0, 2; 2, 0, 2, 0; 0, 2, 0, 2]

/-- Definitional unfolding of `exLcdProjC'`. -/
theorem exLcdProjC'_def :
    exLcdProjC' = !![(2 : ZMod 3), 0, 2, 0; 0, 2, 0, 2; 2, 0, 2, 0; 0, 2, 0, 2] := by
  rfl

private theorem linearIndependent_exLcdGenG : LinearIndependent (ZMod 3) exLcdGenG.row := by
  rw [← Matrix.vecMul_injective_iff]
  decide

private theorem isGeneratorMatrix_exLcdCodeC : exLcdCodeC.IsGeneratorMatrix exLcdGenG := by
  rw [LinearCode.isGeneratorMatrix_def, exLcdCodeC_def]

/-- Gram matrix calculation `G * Gᵀ = diag(2, 2)` for `exLcdGenG`. -/
theorem exLcdGenG_mul_transpose : exLcdGenG * exLcdGenGᵀ = Matrix.diagonal ![2, 2] := by
  decide

/-- The ternary code `exLcdCodeC` is standard LCD. -/
theorem exLcdCodeC_isLCD : exLcdCodeC.IsLCD := by
  rw [massey_isLCD_iff_isUnit isGeneratorMatrix_exLcdCodeC linearIndependent_exLcdGenG,
    exLcdGenG_mul_transpose, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  decide

/-- The permuted ternary code `exLcdCodeC'` is standard LCD. -/
theorem exLcdCodeC'_isLCD : exLcdCodeC'.IsLCD := by
  rw [exLcdCodeC'_def, ← isMLCD_one_iff]
  exact ((isMLCD_one_iff exLcdCodeC).mpr exLcdCodeC_isLCD).permCode_of_conj_eq exLcdPerm
    (by simp [permMatrix_mul_inv])

/-- Explicit orthogonal projector `Π_C = !![2,2,0,0; 2,2,0,0; 0,0,2,2; 0,0,2,2]`. -/
theorem codeProj_exLcdCodeC_one :
    codeProj exLcdCodeC 1 = !![2, 2, 0, 0; 2, 2, 0, 0; 0, 0, 2, 2; 0, 0, 2, 2] := by
  rw [codeProj_eq_genProj isGeneratorMatrix_exLcdCodeC linearIndependent_exLcdGenG
    Matrix.transpose_one ((isMLCD_one_iff exLcdCodeC).mpr exLcdCodeC_isLCD), genProj_def,
    Matrix.mul_one, exLcdGenG_mul_transpose]
  have hinv : (Matrix.diagonal ![(2 : ZMod 3), 2])⁻¹ = Matrix.diagonal ![2, 2] :=
    Matrix.inv_eq_left_inv (by decide)
  rw [hinv]
  decide

/-- Explicit orthogonal projector `Π_{C'} = !![2,0,2,0; 0,2,0,2; 2,0,2,0; 0,2,0,2]`. -/
theorem codeProj_exLcdCodeC'_one :
    codeProj exLcdCodeC' 1 = !![2, 0, 2, 0; 0, 2, 0, 2; 2, 0, 2, 0; 0, 2, 0, 2] := by
  rw [exLcdCodeC'_def, codeProj_one_permCode exLcdCodeC_isLCD exLcdPerm, codeProj_exLcdCodeC_one]
  decide

/-- Conjugation identity `Pᵀ * Π_C * P = Π_{C'}` for `exLcdCodeC` and `exLcdPerm`. -/
theorem exLcd_conj_proj :
    (exLcdPerm.permMatrix (ZMod 3))ᵀ * codeProj exLcdCodeC 1 * exLcdPerm.permMatrix (ZMod 3) =
      codeProj exLcdCodeC' 1 := by
  rw [exLcdCodeC'_def, codeProj_one_permCode exLcdCodeC_isLCD exLcdPerm]

/-- The orthogonal projectors `Π_C` and `Π_{C'}` are isomorphic as edge-weighted graphs. -/
theorem exLcd_isGraphIso :
    IsGraphIso (codeProj exLcdCodeC 1) (codeProj exLcdCodeC' 1) :=
  ⟨exLcdPerm, exLcd_conj_proj⟩

/-- The codes `exLcdCodeC` and `exLcdCodeC'` are permutation equivalent. -/
theorem exLcd_isPermutationEquivalent :
    IsPermutationEquivalent exLcdCodeC exLcdCodeC' :=
  isPermutationEquivalent_iff_exists_permCode.mpr ⟨exLcdPerm, rfl⟩

/-- Bundled verification of Example `\ref{ex:lcd}` (`main.tex`):
over `ZMod 3`, `G = !![1,1,0,0; 0,0,1,1]` satisfies `G * Gᵀ = diagonal ![2, 2]`, `C` and
`C' = permCode C (Equiv.swap 1 2)` are LCD, their projectors match the explicit `4 × 4`
matrices related by permutation conjugation, `IsGraphIso (codeProj C 1) (codeProj C' 1)`,
and `IsPermutationEquivalent C C'`. -/
theorem example_lcd_reduction :
    exLcdGenG * exLcdGenGᵀ = Matrix.diagonal ![2, 2] ∧
      exLcdCodeC.IsLCD ∧
      exLcdCodeC'.IsLCD ∧
      codeProj exLcdCodeC 1 = !![2, 2, 0, 0; 2, 2, 0, 0; 0, 0, 2, 2; 0, 0, 2, 2] ∧
      codeProj exLcdCodeC' 1 = !![2, 0, 2, 0; 0, 2, 0, 2; 2, 0, 2, 0; 0, 2, 0, 2] ∧
      (exLcdPerm.permMatrix (ZMod 3))ᵀ * codeProj exLcdCodeC 1 *
          exLcdPerm.permMatrix (ZMod 3) = codeProj exLcdCodeC' 1 ∧
      IsGraphIso (codeProj exLcdCodeC 1) (codeProj exLcdCodeC' 1) ∧
      IsPermutationEquivalent exLcdCodeC exLcdCodeC' :=
  ⟨exLcdGenG_mul_transpose, exLcdCodeC_isLCD, exLcdCodeC'_isLCD, codeProj_exLcdCodeC_one,
    codeProj_exLcdCodeC'_one, exLcd_conj_proj, exLcd_isGraphIso,
    exLcd_isPermutationEquivalent⟩

end LCDExample

section AffineAllOnesAndGIReducible

variable {F : Type*} [Field F] {n : ℕ}

/-- The `n × n` all-ones matrix `J`. -/
def onesMatrix (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => 1

/-- Definitional unfolding of `onesMatrix`. -/
theorem onesMatrix_def (n : ℕ) (R : Type*) [One R] :
    onesMatrix n R = Matrix.of fun _ _ => (1 : R) := by
  rfl

@[simp]
theorem onesMatrix_apply (i j : Fin n) : onesMatrix n F i j = 1 := by
  rfl

@[simp]
theorem transpose_onesMatrix : (onesMatrix n F)ᵀ = onesMatrix n F := by
  rfl

/-- Permutation-invariant symmetric structure matrix `M = a • I + b • J`. -/
def affineAllOnes (a b : F) : Matrix (Fin n) (Fin n) F :=
  a • (1 : Matrix (Fin n) (Fin n) F) + b • onesMatrix n F

/-- Definitional unfolding of `affineAllOnes`. -/
theorem affineAllOnes_def (a b : F) :
    affineAllOnes (n := n) a b = a • (1 : Matrix (Fin n) (Fin n) F) + b • onesMatrix n F := by
  rfl

@[simp]
theorem affineAllOnes_apply (a b : F) (i j : Fin n) :
    affineAllOnes (n := n) a b i j = (if i = j then a else 0) + b := by
  simp [affineAllOnes, Matrix.one_apply]

@[simp]
theorem affineAllOnes_one_zero :
    affineAllOnes (n := n) (1 : F) 0 = 1 := by
  simp [affineAllOnes]

@[simp]
theorem transpose_affineAllOnes (a b : F) :
    (affineAllOnes (n := n) a b)ᵀ = affineAllOnes (n := n) a b := by
  simp [affineAllOnes]

/-- Every matrix `a • I + b • J` is invariant under `P * M * Pᵀ` for all permutation
matrices `P`. -/
theorem permMatrix_mul_affineAllOnes_mul_transpose (a b : F) (π : Equiv.Perm (Fin n)) :
    π.permMatrix F * affineAllOnes a b * (π.permMatrix F)ᵀ = affineAllOnes a b := by
  have hPJ : ∀ σ : Equiv.Perm (Fin n), σ.permMatrix F * onesMatrix n F = onesMatrix n F := by
    intro σ; ext i j
    simp [Matrix.mul_apply, Equiv.Perm.permMatrix]
  have hJ : π.permMatrix F * onesMatrix n F * (π.permMatrix F)ᵀ = onesMatrix n F := by
    rw [hPJ π, ← transpose_onesMatrix, ← Matrix.transpose_mul, hPJ π, transpose_onesMatrix]
  calc
    π.permMatrix F * affineAllOnes a b * (π.permMatrix F)ᵀ
      = a • (π.permMatrix F * (π.permMatrix F)ᵀ) +
          b • (π.permMatrix F * onesMatrix n F * (π.permMatrix F)ᵀ) := by
        simp [affineAllOnes, Matrix.mul_add, Matrix.add_mul]
    _ = affineAllOnes a b := by
        rw [permMatrix_mul_transpose_permMatrix, hJ, affineAllOnes]

/-- Determinant formula `det(aI + bJ) = a^{n-1}(a + nb)` for `1 ≤ n`. -/
theorem det_affineAllOnes (hn : 1 ≤ n) (a b : F) :
    (affineAllOnes (n := n) a b).det = a ^ (n - 1) * (a + (n : F) * b) := by
  by_cases ha : a = 0
  · subst ha
    rcases eq_or_lt_of_le hn with h1 | hgt
    · subst h1
      have hM : affineAllOnes (n := 1) (0 : F) b = Matrix.diagonal fun _ => b := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hM, Matrix.det_diagonal]
      simp
    · let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let v : Fin n → F := Pi.single i0 1 - Pi.single i1 1
      have hv0 : v ≠ 0 := by
        intro hv
        have h0 := congrFun hv i0
        have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        simp [v, h01] at h0
      have hMv : affineAllOnes (n := n) (0 : F) b *ᵥ v = 0 := by
        ext k
        simp [v, Matrix.mulVec_sub, Matrix.mulVec_single]
      have hnot_unit : ¬ IsUnit (affineAllOnes (n := n) (0 : F) b).det := by
        rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
        exact fun hinj => hv0 (hinj (hMv.trans (Matrix.mulVec_zero _).symm))
      have hdet0 : (affineAllOnes (n := n) (0 : F) b).det = 0 :=
        not_ne_iff.mp (isUnit_iff_ne_zero.not.mp hnot_unit)
      rw [hdet0, zero_pow (by omega), zero_mul]
  · let U : Matrix (Fin n) (Fin 1) F := Matrix.of fun _ _ => 1
    let V : Matrix (Fin 1) (Fin n) F := Matrix.of fun _ _ => b
    have hUV : U * V = b • onesMatrix n F := by
      ext i j; simp [U, V, Matrix.mul_apply]
    have hA_det : (a • (1 : Matrix (Fin n) (Fin n) F)).det = a ^ n := by simp
    have hA_unit : IsUnit (a • (1 : Matrix (Fin n) (Fin n) F)).det := by
      rw [hA_det]; exact (isUnit_iff_ne_zero.mpr ha).pow n
    have hA_inv : (a • (1 : Matrix (Fin n) (Fin n) F))⁻¹ = a⁻¹ • 1 :=
      Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_mul, one_smul])
    have h1_mat : (1 : Matrix (Fin 1) (Fin 1) F) +
        V * (a • (1 : Matrix (Fin n) (Fin n) F))⁻¹ * U =
        Matrix.diagonal fun _ => 1 + (n : F) * b * a⁻¹ := by
      rw [hA_inv]
      ext i j; fin_cases i; fin_cases j
      simp [U, V, Matrix.mul_apply]
      ring
    calc
      (affineAllOnes (n := n) a b).det
        = (a • (1 : Matrix (Fin n) (Fin n) F) + U * V).det := by rw [affineAllOnes, hUV]
      _ = (a • (1 : Matrix (Fin n) (Fin n) F)).det *
            ((1 : Matrix (Fin 1) (Fin 1) F) +
              V * (a • (1 : Matrix (Fin n) (Fin n) F))⁻¹ * U).det :=
          Matrix.det_add_mul U V hA_unit
      _ = a ^ n * (1 + (n : F) * b * a⁻¹) := by
          rw [hA_det, h1_mat, Matrix.det_diagonal]; simp
      _ = a ^ (n - 1) * (a * (1 + (n : F) * b * a⁻¹)) := by
          have hn' : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
          nth_rw 1 [hn']
          rw [pow_succ, mul_assoc]
      _ = a ^ (n - 1) * (a + (n : F) * b) := by
          congr 1; field_simp

/-- Nondegeneracy criterion for `M = aI + bJ` when `2 ≤ n`: `aI + bJ` is invertible if and only
if `a ≠ 0` and `a + n * b ≠ 0`. -/
theorem isUnit_affineAllOnes_iff (hn : 2 ≤ n) (a b : F) :
    IsUnit (affineAllOnes (n := n) a b) ↔ a ≠ 0 ∧ a + (n : F) * b ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_affineAllOnes (by omega),
    mul_ne_zero_iff, pow_ne_zero_iff (by omega : n - 1 ≠ 0)]

/-- Permutation closure of `M`-LCD codes for `M = aI + bJ`: if `C` is `(aI + bJ)`-LCD, then every
permuted code `permCode C π` is also `(aI + bJ)`-LCD. -/
theorem IsMLCD.permCode {a b : F} {C : LinearCode F (Fin n)}
    (hLCD : IsMLCD (affineAllOnes a b) C) (π : Equiv.Perm (Fin n)) :
    IsMLCD (affineAllOnes a b) (permCode C π) :=
  hLCD.permCode_of_conj_eq π (permMatrix_mul_affineAllOnes_mul_transpose a b π)

/-- Projector reduction equivalence for `M = aI + bJ`: any two `(aI + bJ)`-LCD codes are
permutation equivalent if and only if their generalized orthogonal projectors are isomorphic. -/
theorem isPermutationEquivalent_iff_isGraphIso_affineAllOnes {a b : F}
    {C₁ C₂ : LinearCode F (Fin n)}
    (h₁ : IsMLCD (affineAllOnes a b) C₁) (h₂ : IsMLCD (affineAllOnes a b) C₂) :
    IsPermutationEquivalent C₁ C₂ ↔
      IsGraphIso (codeProj C₁ (affineAllOnes a b)) (codeProj C₂ (affineAllOnes a b)) := by
  constructor
  · rw [isPermutationEquivalent_iff_exists_permCode]
    rintro ⟨π, rfl⟩
    exact ⟨π, (codeProj_permCode (transpose_affineAllOnes a b) h₁ π
      (permMatrix_mul_affineAllOnes_mul_transpose a b π)).symm⟩
  · exact isPermutationEquivalent_of_isGraphIso_codeProj (transpose_affineAllOnes a b) h₁ h₂

/-- A linear code `C` is *GI-reducible* (via the orthogonal projector method) if there exists a
nondegenerate structure matrix `M = aI + bJ` such that every code in the permutation equivalence
class of `C` is `M`-LCD and the orthogonal projector reduction holds across that class. -/
def IsGIReducible (C : LinearCode F (Fin n)) : Prop :=
  ∃ a b : F, IsUnit (affineAllOnes (n := n) a b) ∧
    (∀ C' : LinearCode F (Fin n), IsPermutationEquivalent C C' →
      IsMLCD (affineAllOnes a b) C') ∧
    (∀ C₁ C₂ : LinearCode F (Fin n),
      IsPermutationEquivalent C C₁ → IsPermutationEquivalent C C₂ →
      (IsPermutationEquivalent C₁ C₂ ↔
        IsGraphIso (codeProj C₁ (affineAllOnes a b)) (codeProj C₂ (affineAllOnes a b))))

/-- Definitional unfolding of `IsGIReducible`. -/
theorem isGIReducible_def (C : LinearCode F (Fin n)) :
    IsGIReducible C ↔
      ∃ a b : F, IsUnit (affineAllOnes (n := n) a b) ∧
        (∀ C' : LinearCode F (Fin n), IsPermutationEquivalent C C' →
          IsMLCD (affineAllOnes a b) C') ∧
        (∀ C₁ C₂ : LinearCode F (Fin n),
          IsPermutationEquivalent C C₁ → IsPermutationEquivalent C C₂ →
          (IsPermutationEquivalent C₁ C₂ ↔
            IsGraphIso (codeProj C₁ (affineAllOnes a b))
              (codeProj C₂ (affineAllOnes a b)))) := by
  rfl

/-- By permutation closure and invariance of `aI + bJ`, `C` is GI-reducible if and only if there
exist `a, b : F` with `aI + bJ` invertible and `C` `(aI + bJ)`-LCD. -/
theorem isGIReducible_iff_exists_isMLCD (C : LinearCode F (Fin n)) :
    IsGIReducible C ↔
      ∃ a b : F, IsUnit (affineAllOnes (n := n) a b) ∧ IsMLCD (affineAllOnes a b) C := by
  constructor
  · rintro ⟨a, b, hunit, hclass, -⟩
    have hrefl : IsPermutationEquivalent C C := by
      rw [isPermutationEquivalent_iff_exists_permCode]
      exact ⟨1, permCode_one C⟩
    exact ⟨a, b, hunit, hclass C hrefl⟩
  · rintro ⟨a, b, hunit, hLCD⟩
    have hclass : ∀ C' : LinearCode F (Fin n), IsPermutationEquivalent C C' →
        IsMLCD (affineAllOnes a b) C' := by
      intro C' hC'
      rw [isPermutationEquivalent_iff_exists_permCode] at hC'
      obtain ⟨π, rfl⟩ := hC'
      exact hLCD.permCode π
    exact ⟨a, b, hunit, hclass, fun C₁ C₂ h₁ h₂ =>
      isPermutationEquivalent_iff_isGraphIso_affineAllOnes (hclass C₁ h₁) (hclass C₂ h₂)⟩

end AffineAllOnesAndGIReducible

end Papers.arxiv_2605_23120

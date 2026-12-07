module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Conti, Patrizio Frosini, Nicola
   Quercioli, "An Algebraic Representation Theorem for Linear GENEOs in Machine Learning",
   arXiv:2601.03910 (v1), https://arxiv.org/abs/2601.03910. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.RectStochastic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# Perception Pairs, Linear GEOs/GENEOs, Stochastic Matrices, and Conjugation Action

Foundational definitions and constructions for Section 2 and the conjugation action $\alpha_T$ in
Section 3 of Francesco Conti, Patrizio Frosini, and Nicola Quercioli, *An Algebraic Representation
Theorem for Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`):

1. **Perception pairs, GEOs, and GENEOs**: right composition action of a subgroup
   `G : Subgroup (Equiv.Perm X)` on `X → ℝ` equipped with the uniform norm `‖·‖` (`Pi.norm_def`),
   `IsGroupEquivariant` ($T$-equivariance `F (φ ∘ g) = F φ ∘ T g`), `IsNonExpansive`
   (`‖F φ₁ - F φ₂‖ ≤ ‖φ₁ - φ₂‖`), `IsGENEO`, `IsLinearGEO`, and `IsLinearGENEO`.
2. **Rectangular stochastic matrix decomposition**: specialization of
   `Matrix.exists_convex_rectPermMatrix_of_isRectRowStochastic` and the $2 \times 3$
   non-uniqueness witness from `PaperLib.LinearAlgebra.Matrix.RectStochastic`.
3. **Conjugation action $\alpha_T$**: the left group action
   `permutantAction T g h := (g : X → X) ∘ h ∘ ((T g)⁻¹ : Y → Y)` of `G` on `Y → X`, its bundled
   `MulAction G (Y → X)` structure, action equivalences, and orbits `permutantOrbit T h`.

## Main declarations

- `Papers.arxiv_2601_03910.IsGroupEquivariant`, `Papers.arxiv_2601_03910.IsNonExpansive`,
  `Papers.arxiv_2601_03910.IsGENEO`, `Papers.arxiv_2601_03910.IsLinearGEO`,
  `Papers.arxiv_2601_03910.IsLinearGENEO`, `Papers.arxiv_2601_03910.IsLinearGENEO.isGENEO`
- `Papers.arxiv_2601_03910.stochastic_matrix_convex_rectPerm`,
  `Papers.arxiv_2601_03910.stochastic_decomp_not_unique`
- `Papers.arxiv_2601_03910.permutantAction`, `Papers.arxiv_2601_03910.permutantMulAction`,
  `Papers.arxiv_2601_03910.permutantActionEquiv`, `Papers.arxiv_2601_03910.permutantOrbit`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Sections 2–3:
  - Section 2.1 definitions: `Papers.arxiv_2601_03910.IsGroupEquivariant`,
    `Papers.arxiv_2601_03910.IsNonExpansive`, `Papers.arxiv_2601_03910.IsGENEO`,
    `Papers.arxiv_2601_03910.IsLinearGEO`, `Papers.arxiv_2601_03910.IsLinearGENEO`.
  - `\label{thmrectangular}`: `Papers.arxiv_2601_03910.stochastic_matrix_convex_rectPerm`.
  - `\label{notunique}`: `Papers.arxiv_2601_03910.stochastic_decomp_not_unique`.
  - Section 3 action $\alpha_T$: `Papers.arxiv_2601_03910.permutantAction`,
    `Papers.arxiv_2601_03910.permutantMulAction`, `Papers.arxiv_2601_03910.permutantOrbit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function

/-! ### 1. Perception pairs, GEOs, and GENEOs -/

section Definitions

variable {X Y : Type*}

/-- A map `F : (X → ℝ) → (Y → ℝ)` is *$T$-equivariant* with respect to a group homomorphism
`T : G →* K` between permutation subgroups `G ≤ Equiv.Perm X` and `K ≤ Equiv.Perm Y` if
`F (φ ∘ g) = F φ ∘ T g` for all `φ : X → ℝ` and `g : G`. -/
def IsGroupEquivariant {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) : Prop :=
  ∀ (φ : X → ℝ) (g : G), F (φ ∘ (g : Equiv.Perm X)) = F φ ∘ (T g : Equiv.Perm Y)

@[simp, grind =]
theorem isGroupEquivariant_iff {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) :
    IsGroupEquivariant T F ↔
      ∀ (φ : X → ℝ) (g : G), F (φ ∘ (g : Equiv.Perm X)) = F φ ∘ (T g : Equiv.Perm Y) :=
  Iff.rfl

/-- A map `F : (X → ℝ) → (Y → ℝ)` is *non-expansive* with respect to the uniform norms on
`X → ℝ` and `Y → ℝ` if `‖F φ₁ - F φ₂‖ ≤ ‖φ₁ - φ₂‖` for all `φ₁, φ₂ : X → ℝ`. -/
def IsNonExpansive [Fintype X] [Fintype Y] (F : (X → ℝ) → (Y → ℝ)) : Prop :=
  ∀ φ₁ φ₂ : X → ℝ, ‖F φ₁ - F φ₂‖ ≤ ‖φ₁ - φ₂‖

@[simp, grind =]
theorem isNonExpansive_iff [Fintype X] [Fintype Y] (F : (X → ℝ) → (Y → ℝ)) :
    IsNonExpansive F ↔ ∀ φ₁ φ₂ : X → ℝ, ‖F φ₁ - F φ₂‖ ≤ ‖φ₁ - φ₂‖ :=
  Iff.rfl

/-- A pair `(F, T)` is a *Group Equivariant Non-Expansive Operator (GENEO)* from `(ℝ^X, G)` to
`(ℝ^Y, K)` if `F` is `T`-equivariant and non-expansive. -/
def IsGENEO [Fintype X] [Fintype Y] {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) : Prop :=
  IsGroupEquivariant T F ∧ IsNonExpansive F

@[simp, grind =]
theorem isGENEO_iff [Fintype X] [Fintype Y] {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) :
    IsGENEO T F ↔ IsGroupEquivariant T F ∧ IsNonExpansive F :=
  Iff.rfl

/-- A pair `(F, T)` is a *linear Group Equivariant Operator (linear GEO)* from `(ℝ^X, G)` to
`(ℝ^Y, K)` if `F` is `ℝ`-linear and `T`-equivariant. -/
def IsLinearGEO {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) : Prop :=
  IsLinearMap ℝ F ∧ IsGroupEquivariant T F

@[simp, grind =]
theorem isLinearGEO_iff {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) :
    IsLinearGEO T F ↔ IsLinearMap ℝ F ∧ IsGroupEquivariant T F :=
  Iff.rfl

/-- A pair `(F, T)` is a *linear Group Equivariant Non-Expansive Operator (linear GENEO)* from
`(ℝ^X, G)` to `(ℝ^Y, K)` if `(F, T)` is a linear GEO and `F` is non-expansive. -/
def IsLinearGENEO [Fintype X] [Fintype Y] {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) : Prop :=
  IsLinearGEO T F ∧ IsNonExpansive F

@[simp, grind =]
theorem isLinearGENEO_iff [Fintype X] [Fintype Y] {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) :
    IsLinearGENEO T F ↔ IsLinearGEO T F ∧ IsNonExpansive F :=
  Iff.rfl

/-- A linear GENEO is equivalently a linear map forming a GENEO. -/
theorem isLinearGENEO_iff_isLinearMap_and_isGENEO [Fintype X] [Fintype Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) :
    IsLinearGENEO T F ↔ IsLinearMap ℝ F ∧ IsGENEO T F := by
  rw [isLinearGENEO_iff, isLinearGEO_iff, isGENEO_iff, and_assoc]

/-- Every linear GENEO is a GENEO. -/
theorem IsLinearGENEO.isGENEO [Fintype X] [Fintype Y] {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} {T : G →* K} {F : (X → ℝ) → (Y → ℝ)}
    (hF : IsLinearGENEO T F) : IsGENEO T F :=
  ⟨hF.1.2, hF.2⟩

/-- For a linear map `F : (X → ℝ) → (Y → ℝ)`, non-expansivity is equivalent to `‖F φ‖ ≤ ‖φ‖`
for all `φ : X → ℝ`. -/
theorem isNonExpansive_iff_norm_le_of_isLinearMap [Fintype X] [Fintype Y]
    {F : (X → ℝ) → (Y → ℝ)} (hlin : IsLinearMap ℝ F) :
    IsNonExpansive F ↔ ∀ φ : X → ℝ, ‖F φ‖ ≤ ‖φ‖ := by
  constructor
  · intro hne φ
    have h0 : F 0 = 0 := by
      have := hlin.map_smul (0 : ℝ) φ
      simpa using this
    simpa [h0] using hne φ 0
  · intro hle φ₁ φ₂
    have hsub : F (φ₁ - φ₂) = F φ₁ - F φ₂ := by
      rw [sub_eq_add_neg, hlin.map_add, ← neg_one_smul ℝ φ₂, hlin.map_smul, neg_one_smul,
        ← sub_eq_add_neg]
    rw [← hsub]
    exact hle (φ₁ - φ₂)

/-- Uniform norm of a pullback `φ ∘ h` is bounded by `‖φ‖`. -/
theorem norm_comp_le [Fintype X] [Fintype Y] (φ : X → ℝ) (h : Y → X) :
    ‖φ ∘ h‖ ≤ ‖φ‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg φ)]
  intro y
  exact norm_le_pi_norm φ (h y)

end Definitions

/-! ### 2. Stochastic matrix decomposition (Section 2.2) -/

section StochasticMatrices

/-- Every $m \times n$ real rectangular row-stochastic matrix can be expressed as a convex
combination of rectangular permutation matrices. -/
theorem stochastic_matrix_convex_rectPerm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Matrix.IsRectRowStochastic A) :
    ∃ w : (Fin m → Fin n) → ℝ,
      (∀ h, 0 ≤ w h) ∧ ∑ h, w h = 1 ∧ ∑ h, w h • Matrix.rectPermMatrix ℝ h = A :=
  Matrix.exists_convex_rectPermMatrix_of_isRectRowStochastic hA

/-- Convex decompositions of rectangular row-stochastic matrices into rectangular permutation
matrices are not unique in general, witnessed on `Fin 2 × Fin 3`. -/
theorem stochastic_decomp_not_unique :
    ∃ w₁ w₂ : (Fin 2 → Fin 3) → ℝ,
      w₁ ≠ w₂ ∧
      (∀ h, 0 ≤ w₁ h) ∧ ∑ h, w₁ h = 1 ∧
      ∑ h, w₁ h • Matrix.rectPermMatrix ℝ h = Matrix.rectStochasticNonuniqueMatrix ∧
      (∀ h, 0 ≤ w₂ h) ∧ ∑ h, w₂ h = 1 ∧
      ∑ h, w₂ h • Matrix.rectPermMatrix ℝ h = Matrix.rectStochasticNonuniqueMatrix :=
  Matrix.exists_distinct_rectPermMatrix_convex_comb

end StochasticMatrices

/-! ### 3. Conjugation action $\alpha_T$ and orbits -/

section PermutantAction

variable {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- The left group action $\alpha_T \colon G \times X^Y \to X^Y$,
$\alpha_T(g, h) = g \circ h \circ T(g)^{-1}$. -/
def permutantAction (T : G →* K) (g : G) (h : Y → X) : Y → X :=
  (g : Equiv.Perm X) ∘ h ∘ ((T g)⁻¹ : Equiv.Perm Y)

theorem permutantAction_def (T : G →* K) (g : G) (h : Y → X) :
    permutantAction T g h = (g : Equiv.Perm X) ∘ h ∘ ((T g)⁻¹ : Equiv.Perm Y) :=
  rfl

@[simp, grind =]
theorem permutantAction_apply (T : G →* K) (g : G) (h : Y → X) (y : Y) :
    permutantAction T g h y = (g : Equiv.Perm X) (h (((T g)⁻¹ : Equiv.Perm Y) y)) :=
  rfl

@[simp]
theorem permutantAction_one (T : G →* K) (h : Y → X) :
    permutantAction T 1 h = h := by
  ext y
  simp [permutantAction_apply]

@[simp]
theorem permutantAction_mul (T : G →* K) (g₁ g₂ : G) (h : Y → X) :
    permutantAction T (g₁ * g₂) h = permutantAction T g₁ (permutantAction T g₂ h) := by
  ext y
  simp [permutantAction_apply, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

/-- `permutantAction T` as a `MulAction G (Y → X)`. -/
@[instance_reducible]
def permutantMulAction (T : G →* K) : MulAction G (Y → X) where
  smul := permutantAction T
  one_smul := permutantAction_one T
  mul_smul := permutantAction_mul T

/-- For fixed `g : G`, `h ↦ permutantAction T g h` is a bijection on `Y → X`. -/
def permutantActionEquiv (T : G →* K) (g : G) : (Y → X) ≃ (Y → X) where
  toFun := permutantAction T g
  invFun := permutantAction T g⁻¹
  left_inv h := by rw [← permutantAction_mul, inv_mul_cancel, permutantAction_one]
  right_inv h := by rw [← permutantAction_mul, mul_inv_cancel, permutantAction_one]

@[simp]
theorem permutantActionEquiv_apply (T : G →* K) (g : G) (h : Y → X) :
    permutantActionEquiv T g h = permutantAction T g h :=
  rfl

@[simp]
theorem permutantActionEquiv_symm_apply (T : G →* K) (g : G) (h : Y → X) :
    (permutantActionEquiv T g).symm h = permutantAction T g⁻¹ h :=
  rfl

/-- The orbit of `h : Y → X` under `permutantAction T`. -/
def permutantOrbit (T : G →* K) (h : Y → X) : Set (Y → X) :=
  Set.range (fun g : G ↦ permutantAction T g h)

theorem mem_permutantOrbit_iff (T : G →* K) {h f : Y → X} :
    f ∈ permutantOrbit T h ↔ ∃ g : G, permutantAction T g h = f :=
  Iff.rfl

/-- Every function `h : Y → X` belongs to its own `permutantAction T` orbit. -/
theorem mem_permutantOrbit_self (T : G →* K) (h : Y → X) :
    h ∈ permutantOrbit T h :=
  ⟨1, permutantAction_one T h⟩

/-- Orbit membership for `permutantOrbit T` is symmetric. -/
theorem mem_permutantOrbit_symm (T : G →* K) {h f : Y → X}
    (hf : f ∈ permutantOrbit T h) : h ∈ permutantOrbit T f := by
  rcases hf with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  change permutantAction T g⁻¹ (permutantAction T g h) = h
  rw [← permutantAction_mul, inv_mul_cancel, permutantAction_one]

/-- Functions in the same `permutantOrbit` have equal orbits. -/
theorem permutantOrbit_eq_of_mem (T : G →* K) {h f : Y → X}
    (hf : f ∈ permutantOrbit T h) : permutantOrbit T f = permutantOrbit T h := by
  rcases hf with ⟨g₀, rfl⟩
  ext u
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g * g₀, ?_⟩
    exact permutantAction_mul T g g₀ h
  · rintro ⟨g, rfl⟩
    refine ⟨g * g₀⁻¹, ?_⟩
    change permutantAction T (g * g₀⁻¹) (permutantAction T g₀ h) = permutantAction T g h
    rw [← permutantAction_mul, mul_assoc, inv_mul_cancel, mul_one]

end PermutantAction

end Papers.arxiv_2601_03910

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xerxes D. Arsiwalla, Fernando Olivie
   Méndez Méndez, "Pre-Lie Structures for Semisimple Lie Algebras", arXiv:2603.11218 (v1),
   https://arxiv.org/abs/2603.11218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Complex.Module
public import Papers.arxiv_2603_11218.StructureConstants
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $\mathfrak{sl}(2, \mathbb{C})$ and $\mathfrak{su}(2)$ Anti-Flexible Structures (Examples 5.1–5.2)

Formalization of Examples 5.1 and 5.2 in Section 5.1 of Xerxes D. Arsiwalla and Fernando Olivie
Méndez Méndez, *Pre-Lie Structures for Semisimple Lie Algebras* (`arXiv:2603.11218v1`).

## Main declarations

- `sl2AfaCoordMul`, `isAntiFlexible_sl2AfaCoordMul`, `sl2AfaMul`, `sl2AfaMul_basis_products`,
  `sl2Grade`, `sl2AfaMul_graded`, `isAntiFlexibleStructure_sl2AfaMul`,
  `admitsAntiFlexibleStructure_sl2`, `not_lsa_and_not_rsa_sl2AfaMul`: explicit $\mathbb{Z}$-graded
  anti-flexible structure on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` (Example 5.1).
- `sl2PauliX1`, `sl2PauliX2`, `sl2PauliX3`, `sl2Pauli_brackets`, `sl2AfaMul_pauli_products`,
  `sl2PauliBasis`, `basisProjectionOrder_sl2PauliBasis`: Pauli-type basis transformation of
  Example 5.1 with $\mathfrak{su}(2)$-type brackets `[Xᵢ, Xⱼ] = 2 ε_{ijk} X_k` and projection
  order `p = 2` (Example 5.2).
- `suTwo`, `suTwoEquivFun`, `suTwoBasis`, `suTwoPauliX1`, `suTwoPauliX2`, `suTwoPauliX3`,
  `suTwoPauli_brackets`, `not_mem_suTwo_sl2AfaMul_pauliX1_pauliX1`: genuine real Lie algebra
  $\mathfrak{su}(2)$ (traceless skew-Hermitian `2 × 2` complex matrices), spanned over `ℝ` by
  the Pauli basis `(X₁, X₂, X₃)`, together with the witness that the complex-coefficient AFA
  product `X₁ · X₁ = i X₃` of Example 5.2 leaves real `suTwo` and hence lives on its
  complexification `SpecialLinear.sl (Fin 2) ℂ`.

## Source correspondence

- `csa1.tex` (`arXiv:2603.11218v1`):
  - Example 5.1 (`csa1.tex:768–806`) — `sl2AfaMul`, `sl2AfaMul_basis_products`, `sl2Grade`,
    `sl2AfaMul_graded`, `isAntiFlexibleStructure_sl2AfaMul`, `admitsAntiFlexibleStructure_sl2`,
    `not_lsa_and_not_rsa_sl2AfaMul`
  - Example 5.2 (`csa1.tex:809–818`) — `sl2PauliX1`, `sl2PauliX2`, `sl2PauliX3`,
    `sl2Pauli_brackets`, `sl2AfaMul_pauli_products`, `sl2PauliBasis`,
    `basisProjectionOrder_sl2PauliBasis`, `suTwo`, `not_mem_suTwo_sl2AfaMul_pauliX1_pauliX1`
-/

public section

namespace Papers.arxiv_2603_11218

open LinearMap LieAlgebra

/-! ### 1. Example 5.1: $\mathbb{Z}$-Graded Anti-Flexible Structure -/

section Example51

/-- Coordinate multiplication on `Fin 3 → ℂ` (in the standard basis `(E, F, H)` of
`sl (Fin 2) ℂ`) realizing Example 5.1 with `λ = 2`:
`E · F = H`, `F · H = 2 F`, `H · E = 2 E`, `H · H = 2 H`, and all other basis products zero. -/
def sl2AfaCoordMul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![2 * x 2 * y 0, 2 * x 1 * y 2, x 0 * y 1 + 2 * x 2 * y 2])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- `sl2AfaCoordMul` is anti-flexible: `(x, y, z) = (z, y, x)` for all `x, y, z : Fin 3 → ℂ`. -/
theorem isAntiFlexible_sl2AfaCoordMul : IsAntiFlexible sl2AfaCoordMul := by
  intro x y z
  ext i
  fin_cases i <;> simp [mulAssociator_apply, sl2AfaCoordMul] <;> ring

/-- Example 5.1 (`csa1.tex:768–806`): explicit $\mathbb{Z}$-graded anti-flexible bilinear
multiplication on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` transported along
`TauCeti.slFinTwoEquivFun ℂ`. -/
noncomputable def sl2AfaMul :
    SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ (TauCeti.slFinTwoEquivFun ℂ).symm
      (sl2AfaCoordMul (TauCeti.slFinTwoEquivFun ℂ x) (TauCeti.slFinTwoEquivFun ℂ y)))
    (fun x₁ x₂ y ↦ by
      apply (TauCeti.slFinTwoEquivFun ℂ).injective
      simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply])
    (fun c x y ↦ by
      apply (TauCeti.slFinTwoEquivFun ℂ).injective
      simp only [LinearEquiv.apply_symm_apply, map_smul, LinearMap.smul_apply])
    (fun x y₁ y₂ ↦ by
      apply (TauCeti.slFinTwoEquivFun ℂ).injective
      simp only [LinearEquiv.apply_symm_apply, map_add])
    (fun c x y ↦ by
      apply (TauCeti.slFinTwoEquivFun ℂ).injective
      simp only [LinearEquiv.apply_symm_apply, map_smul])

theorem slFinTwoEquivFun_sl2AfaMul (x y : SpecialLinear.sl (Fin 2) ℂ) :
    TauCeti.slFinTwoEquivFun ℂ (sl2AfaMul x y) =
      sl2AfaCoordMul (TauCeti.slFinTwoEquivFun ℂ x) (TauCeti.slFinTwoEquivFun ℂ y) := by
  simp [sl2AfaMul]

theorem slFinTwoEquivFun_slFinTwoBasis_zero :
    TauCeti.slFinTwoEquivFun ℂ (TauCeti.slFinTwoBasis ℂ 0) = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [TauCeti.slFinTwoEquivFun_apply]

theorem slFinTwoEquivFun_slFinTwoBasis_one :
    TauCeti.slFinTwoEquivFun ℂ (TauCeti.slFinTwoBasis ℂ 1) = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [TauCeti.slFinTwoEquivFun_apply]

theorem slFinTwoEquivFun_slFinTwoBasis_two :
    TauCeti.slFinTwoEquivFun ℂ (TauCeti.slFinTwoBasis ℂ 2) = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [TauCeti.slFinTwoEquivFun_apply]

/-- All nine basis products of `sl2AfaMul` on `(E, F, H) = (b 0, b 1, b 2)` in
`SpecialLinear.sl (Fin 2) ℂ` (Example 5.1 with `λ = 2`). -/
theorem sl2AfaMul_basis_products :
    let E := TauCeti.slFinTwoBasis ℂ 0
    let F := TauCeti.slFinTwoBasis ℂ 1
    let H := TauCeti.slFinTwoBasis ℂ 2
    sl2AfaMul E E = 0 ∧ sl2AfaMul F F = 0 ∧
      sl2AfaMul E H = 0 ∧ sl2AfaMul F E = 0 ∧ sl2AfaMul H F = 0 ∧
      sl2AfaMul E F = H ∧ sl2AfaMul F H = (2 : ℂ) • F ∧
      sl2AfaMul H E = (2 : ℂ) • E ∧ sl2AfaMul H H = (2 : ℂ) • H := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply (TauCeti.slFinTwoEquivFun ℂ).injective <;>
    simp only [slFinTwoEquivFun_sl2AfaMul, slFinTwoEquivFun_slFinTwoBasis_zero,
      slFinTwoEquivFun_slFinTwoBasis_one, slFinTwoEquivFun_slFinTwoBasis_two,
      map_zero, map_smul] <;>
    ext i <;> fin_cases i <;> simp [sl2AfaCoordMul]

/-- The standard $\mathbb{Z}$-grading `𝔤 = 𝔤_{-1} ⊕ 𝔤_0 ⊕ 𝔤_1` of `sl (Fin 2) ℂ`, with
`𝔤_{-1} = ℂ ∙ F`, `𝔤_0 = ℂ ∙ H`, `𝔤_1 = ℂ ∙ E`, and `𝔤_k = 0` for `|k| ≥ 2`. -/
noncomputable def sl2Grade (k : ℤ) : Submodule ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
  if k = 1 then ℂ ∙ TauCeti.slFinTwoBasis ℂ 0
  else if k = -1 then ℂ ∙ TauCeti.slFinTwoBasis ℂ 1
  else if k = 0 then ℂ ∙ TauCeti.slFinTwoBasis ℂ 2
  else ⊥

/-- `sl2AfaMul` respects the $\mathbb{Z}$-grading: `𝔤_i · 𝔤_j ⊆ 𝔤_{i + j}` for all `i, j : ℤ`. -/
theorem sl2AfaMul_graded (i j : ℤ) {x y : SpecialLinear.sl (Fin 2) ℂ}
    (hx : x ∈ sl2Grade i) (hy : y ∈ sl2Grade j) :
    sl2AfaMul x y ∈ sl2Grade (i + j) := by
  have ⟨hEE, hFF, hEH, hFE, hHF, hEF, hFH, hHE, hHH⟩ := sl2AfaMul_basis_products
  unfold sl2Grade at hx hy ⊢
  split_ifs at hx with hi1 him1 hi0 <;> split_ifs at hy with hj1 hjm1 hj0 <;>
    simp only [Submodule.mem_bot, Submodule.mem_span_singleton] at hx hy
  all_goals
    try (subst hx; simp)
    try (subst hy; simp)
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, hEE, smul_zero, zero_mem]
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [hi1, hjm1, map_smul, LinearMap.smul_apply, hEF]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · exact Submodule.mem_span_singleton.mpr ⟨b * a, by module⟩
    · omega
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, hEH, smul_zero, zero_mem]
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, hFE, smul_zero, zero_mem]
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, hFF, smul_zero, zero_mem]
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [him1, hj0, map_smul, LinearMap.smul_apply, hFH]
    split_ifs with h1 h2 h3
    · omega
    · exact Submodule.mem_span_singleton.mpr ⟨a * b * 2, by module⟩
    · omega
    · omega
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [hi0, hj1, map_smul, LinearMap.smul_apply, hHE]
    split_ifs with h1 h2 h3
    · exact Submodule.mem_span_singleton.mpr ⟨a * b * 2, by module⟩
    · omega
    · omega
    · omega
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, hHF, smul_zero, zero_mem]
  · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp only [hi0, hj0, map_smul, LinearMap.smul_apply, hHH]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · exact Submodule.mem_span_singleton.mpr ⟨a * b * 2, by module⟩
    · omega

/-- `sl2AfaMul` is an anti-flexible structure on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`. -/
theorem isAntiFlexibleStructure_sl2AfaMul : IsAntiFlexibleStructure sl2AfaMul := by
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · apply (TauCeti.slFinTwoEquivFun ℂ).injective
    simp only [mulAssociator_apply, map_sub, slFinTwoEquivFun_sl2AfaMul]
    exact isAntiFlexible_sl2AfaCoordMul
      (TauCeti.slFinTwoEquivFun ℂ x) (TauCeti.slFinTwoEquivFun ℂ y) (TauCeti.slFinTwoEquivFun ℂ z)
  · apply (TauCeti.slFinTwoEquivFun ℂ).injective
    have hx := x.2
    have hy := y.2
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_fin_two] at hx hy
    have hx11 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      eq_neg_of_add_eq_zero_right hx
    have hy11 : (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      eq_neg_of_add_eq_zero_right hy
    rw [map_sub, slFinTwoEquivFun_sl2AfaMul, slFinTwoEquivFun_sl2AfaMul]
    ext i
    fin_cases i <;>
      dsimp <;>
      simp only [sl2AfaCoordMul, LinearMap.mk₂_apply,
        TauCeti.slFinTwoEquivFun_apply, LieSubalgebra.coe_bracket, Ring.lie_def,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        hx11, hy11] <;>
      ring

/-- Example 5.1: the simple Lie algebra `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` admits an
anti-flexible structure. -/
theorem admitsAntiFlexibleStructure_sl2 :
    AdmitsAntiFlexibleStructure ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
  ⟨sl2AfaMul, isAntiFlexibleStructure_sl2AfaMul⟩

/-- `sl2AfaMul` is neither left-symmetric nor right-symmetric. -/
theorem not_lsa_and_not_rsa_sl2AfaMul :
    ¬ IsLeftSymmetric sl2AfaMul ∧ ¬ IsRightSymmetric sl2AfaMul := by
  let E := TauCeti.slFinTwoBasis ℂ 0
  let F := TauCeti.slFinTwoBasis ℂ 1
  refine ⟨fun hlsa ↦ ?_, fun hrsa ↦ ?_⟩
  · have h := congrFun (congrArg (TauCeti.slFinTwoEquivFun ℂ) (hlsa E F E)) 0
    simp only [E, F, mulAssociator_apply, map_sub, slFinTwoEquivFun_sl2AfaMul,
      slFinTwoEquivFun_slFinTwoBasis_zero, slFinTwoEquivFun_slFinTwoBasis_one,
      sl2AfaCoordMul, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.sub_apply] at h
    norm_num at h
  · have h := congrFun (congrArg (TauCeti.slFinTwoEquivFun ℂ) (hrsa E F E)) 0
    simp only [E, F, mulAssociator_apply, map_sub, slFinTwoEquivFun_sl2AfaMul,
      slFinTwoEquivFun_slFinTwoBasis_zero, slFinTwoEquivFun_slFinTwoBasis_one,
      sl2AfaCoordMul, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.sub_apply] at h
    norm_num at h

end Example51

/-! ### 2. Example 5.2: Pauli-Type Basis of $\mathfrak{sl}(2, \mathbb{C})$ and Projection Order -/

section Example52

/-- First Pauli-type generator `X₁ = E - F` in `SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2PauliX1 : SpecialLinear.sl (Fin 2) ℂ :=
  TauCeti.slFinTwoBasis ℂ 0 - TauCeti.slFinTwoBasis ℂ 1

/-- Second Pauli-type generator `X₂ = i (E + F)` in `SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2PauliX2 : SpecialLinear.sl (Fin 2) ℂ :=
  Complex.I • (TauCeti.slFinTwoBasis ℂ 0 + TauCeti.slFinTwoBasis ℂ 1)

/-- Third Pauli-type generator `X₃ = i H` in `SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2PauliX3 : SpecialLinear.sl (Fin 2) ℂ :=
  Complex.I • TauCeti.slFinTwoBasis ℂ 2

/-- The Pauli-type generators satisfy `[Xᵢ, Xⱼ] = 2 ε_{ijk} X_k`. -/
theorem sl2Pauli_brackets :
    ⁅sl2PauliX1, sl2PauliX2⁆ = (2 : ℂ) • sl2PauliX3 ∧
      ⁅sl2PauliX2, sl2PauliX3⁆ = (2 : ℂ) • sl2PauliX1 ∧
      ⁅sl2PauliX3, sl2PauliX1⁆ = (2 : ℂ) • sl2PauliX2 := by
  let E := TauCeti.slFinTwoBasis ℂ 0
  let F := TauCeti.slFinTwoBasis ℂ 1
  let H := TauCeti.slFinTwoBasis ℂ 2
  have hEF : ⁅E, F⁆ = H := TauCeti.lie_slFinTwoBasis_zero_one ℂ
  have hFE : ⁅F, E⁆ = -H := by rw [← lie_skew, hEF]
  have hHE : ⁅H, E⁆ = (2 : ℂ) • E := TauCeti.lie_slFinTwoBasis_two_zero ℂ
  have hEH : ⁅E, H⁆ = -((2 : ℂ) • E) := by rw [← lie_skew, hHE]
  have hHF : ⁅H, F⁆ = -((2 : ℂ) • F) := TauCeti.lie_slFinTwoBasis_two_one ℂ
  have hFH : ⁅F, H⁆ = (2 : ℂ) • F := by rw [← lie_skew, hHF, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · change ⁅E - F, Complex.I • (E + F)⁆ = (2 : ℂ) • (Complex.I • H)
    simp only [sub_lie, lie_add, lie_smul, lie_self, hEF, hFE]
    module
  · change ⁅Complex.I • (E + F), Complex.I • H⁆ = (2 : ℂ) • (E - F)
    simp only [smul_lie, lie_smul, add_lie, hEH, hFH]
    calc
      Complex.I • (Complex.I • (-((2 : ℂ) • E) + (2 : ℂ) • F)) =
          (Complex.I ^ 2) • (-((2 : ℂ) • E) + (2 : ℂ) • F) := by
        rw [smul_smul, sq]
      _ = (-1 : ℂ) • (-((2 : ℂ) • E) + (2 : ℂ) • F) := by rw [Complex.I_sq]
      _ = (2 : ℂ) • (E - F) := by module
  · change ⁅Complex.I • H, E - F⁆ = (2 : ℂ) • (Complex.I • (E + F))
    simp only [smul_lie, lie_sub, hHE, hHF]
    module

/-- All nine products of `sl2AfaMul` in the Pauli-type basis `(X₁, X₂, X₃)` (Example 5.2). -/
theorem sl2AfaMul_pauli_products :
    sl2AfaMul sl2PauliX1 sl2PauliX1 = Complex.I • sl2PauliX3 ∧
      sl2AfaMul sl2PauliX2 sl2PauliX2 = Complex.I • sl2PauliX3 ∧
      sl2AfaMul sl2PauliX3 sl2PauliX3 = (2 * Complex.I) • sl2PauliX3 ∧
      sl2AfaMul sl2PauliX1 sl2PauliX2 = sl2PauliX3 ∧
      sl2AfaMul sl2PauliX2 sl2PauliX3 = sl2PauliX1 + Complex.I • sl2PauliX2 ∧
      sl2AfaMul sl2PauliX3 sl2PauliX1 = Complex.I • sl2PauliX1 + sl2PauliX2 ∧
      sl2AfaMul sl2PauliX2 sl2PauliX1 = -sl2PauliX3 ∧
      sl2AfaMul sl2PauliX3 sl2PauliX2 = -sl2PauliX1 + Complex.I • sl2PauliX2 ∧
      sl2AfaMul sl2PauliX1 sl2PauliX3 = Complex.I • sl2PauliX1 - sl2PauliX2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply (TauCeti.slFinTwoEquivFun ℂ).injective <;>
    rw [slFinTwoEquivFun_sl2AfaMul] <;>
    simp only [sl2PauliX1, sl2PauliX2, sl2PauliX3,
      map_add, map_sub, map_neg, map_smul,
      slFinTwoEquivFun_slFinTwoBasis_zero, slFinTwoEquivFun_slFinTwoBasis_one,
      slFinTwoEquivFun_slFinTwoBasis_two, sl2AfaCoordMul] <;>
    ext i <;>
    fin_cases i <;>
    dsimp <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    norm_num

/-- The Pauli-type basis `(X₁, X₂, X₃)` of `SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2PauliBasis : Module.Basis (Fin 3) ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (b := ![sl2PauliX1, sl2PauliX2, sl2PauliX3])
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have h0 := congrArg ((TauCeti.slFinTwoBasis ℂ).repr · 0) hg
      have h1 := congrArg ((TauCeti.slFinTwoBasis ℂ).repr · 1) hg
      have h2 := congrArg ((TauCeti.slFinTwoBasis ℂ).repr · 2) hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, sl2PauliX1, sl2PauliX2, sl2PauliX3, map_add, map_sub, map_smul,
        map_zero, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        smul_eq_mul] at h0 h1 h2
      have hg2 : g 2 = 0 := by
        have hI : g 2 * Complex.I = 0 := by linear_combination h2
        exact (mul_eq_zero.mp hI).resolve_right Complex.I_ne_zero
      have hg0 : g 0 = 0 := by linear_combination (h0 - h1) / 2
      have hg1 : g 1 = 0 := by
        have hI : g 1 * Complex.I = 0 := by linear_combination (h0 + h1) / 2
        exact (mul_eq_zero.mp hI).resolve_right Complex.I_ne_zero
      intro i; fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2)
    (by rw [Fintype.card_fin, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun])

@[simp]
theorem sl2PauliBasis_zero : sl2PauliBasis 0 = sl2PauliX1 := by
  simp [sl2PauliBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

@[simp]
theorem sl2PauliBasis_one : sl2PauliBasis 1 = sl2PauliX2 := by
  simp [sl2PauliBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

@[simp]
theorem sl2PauliBasis_two : sl2PauliBasis 2 = sl2PauliX3 := by
  simp [sl2PauliBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma card_filter_fin3_le_two (p : Fin 3 → Prop) [DecidablePred p]
    (h : ¬ (p 0 ∧ p 1 ∧ p 2)) :
    (Finset.univ.filter p).card ≤ 2 := by
  have hlt : (Finset.univ.filter p).card < (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ h
      ⟨(Finset.mem_filter.mp (hsub (Finset.mem_univ 0))).2,
       (Finset.mem_filter.mp (hsub (Finset.mem_univ 1))).2,
       (Finset.mem_filter.mp (hsub (Finset.mem_univ 2))).2⟩⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hlt
  omega

private lemma card_filter_fin3_le_one (p : Fin 3 → Prop) [DecidablePred p]
    (h01 : ¬ (p 0 ∧ p 1)) (h02 : ¬ (p 0 ∧ p 2)) (h12 : ¬ (p 1 ∧ p 2)) :
    (Finset.univ.filter p).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact False.elim (h01 ⟨ha, hb⟩)
    | exact False.elim (h01 ⟨hb, ha⟩)
    | exact False.elim (h02 ⟨ha, hb⟩)
    | exact False.elim (h02 ⟨hb, ha⟩)
    | exact False.elim (h12 ⟨ha, hb⟩)
    | exact False.elim (h12 ⟨hb, ha⟩)

private lemma l0Norm_sl2PauliBasis_le_two (i j : Fin 3) :
    l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis i) (sl2PauliBasis j))) ≤ 2 := by
  have ⟨h11, h22, h33, h12, h23, h31, h21, h32, h13⟩ := sl2AfaMul_pauli_products
  fin_cases i <;> fin_cases j
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 0) (sl2PauliBasis 0))) ≤ 2
    rw [sl2PauliBasis_zero, h11, ← sl2PauliBasis_two, map_smul, sl2PauliBasis.repr_self,
      l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 0) (sl2PauliBasis 1))) ≤ 2
    rw [sl2PauliBasis_zero, sl2PauliBasis_one, h12, ← sl2PauliBasis_two,
      sl2PauliBasis.repr_self, l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 0) (sl2PauliBasis 2))) ≤ 2
    rw [sl2PauliBasis_zero, sl2PauliBasis_two, h13, ← sl2PauliBasis_zero,
      ← sl2PauliBasis_one, map_sub, map_smul, sl2PauliBasis.repr_self,
      sl2PauliBasis.repr_self, l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 1) (sl2PauliBasis 0))) ≤ 2
    rw [sl2PauliBasis_one, sl2PauliBasis_zero, h21, ← sl2PauliBasis_two, map_neg,
      sl2PauliBasis.repr_self, l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 1) (sl2PauliBasis 1))) ≤ 2
    rw [sl2PauliBasis_one, h22, ← sl2PauliBasis_two, map_smul, sl2PauliBasis.repr_self,
      l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 1) (sl2PauliBasis 2))) ≤ 2
    rw [sl2PauliBasis_one, sl2PauliBasis_two, h23, ← sl2PauliBasis_zero,
      ← sl2PauliBasis_one, map_add, map_smul, sl2PauliBasis.repr_self,
      sl2PauliBasis.repr_self, l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 2) (sl2PauliBasis 0))) ≤ 2
    rw [sl2PauliBasis_two, sl2PauliBasis_zero, h31, ← sl2PauliBasis_zero,
      ← sl2PauliBasis_one, map_add, map_smul, sl2PauliBasis.repr_self,
      sl2PauliBasis.repr_self, l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 2) (sl2PauliBasis 1))) ≤ 2
    rw [sl2PauliBasis_two, sl2PauliBasis_one, h32, ← sl2PauliBasis_zero,
      ← sl2PauliBasis_one, map_add, map_neg, map_smul, sl2PauliBasis.repr_self,
      sl2PauliBasis.repr_self, l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp
  · change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 2) (sl2PauliBasis 2))) ≤ 2
    rw [sl2PauliBasis_two, h33, ← sl2PauliBasis_two, map_smul, sl2PauliBasis.repr_self,
      l0Norm_apply]
    refine card_filter_fin3_le_two _ ?_; simp

private lemma l0Norm_slFinTwoBasis_le_one (i j : Fin 3) :
    l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ i) (TauCeti.slFinTwoBasis ℂ j))) ≤ 1 := by
  have ⟨hEE, hFF, hEH, hFE, hHF, hEF, hFH, hHE, hHH⟩ := sl2AfaMul_basis_products
  fin_cases i <;> fin_cases j
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 0) (TauCeti.slFinTwoBasis ℂ 0))) ≤ 1
    rw [hEE, map_zero, l0Norm_apply]; simp
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 0) (TauCeti.slFinTwoBasis ℂ 1))) ≤ 1
    rw [hEF, (TauCeti.slFinTwoBasis ℂ).repr_self, l0Norm_apply]
    refine card_filter_fin3_le_one _ (by simp) (by simp) (by simp)
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 0) (TauCeti.slFinTwoBasis ℂ 2))) ≤ 1
    rw [hEH, map_zero, l0Norm_apply]; simp
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 1) (TauCeti.slFinTwoBasis ℂ 0))) ≤ 1
    rw [hFE, map_zero, l0Norm_apply]; simp
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 1) (TauCeti.slFinTwoBasis ℂ 1))) ≤ 1
    rw [hFF, map_zero, l0Norm_apply]; simp
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 1) (TauCeti.slFinTwoBasis ℂ 2))) ≤ 1
    rw [hFH, map_smul, (TauCeti.slFinTwoBasis ℂ).repr_self, l0Norm_apply]
    refine card_filter_fin3_le_one _ (by simp) (by simp) (by simp)
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 0))) ≤ 1
    rw [hHE, map_smul, (TauCeti.slFinTwoBasis ℂ).repr_self, l0Norm_apply]
    refine card_filter_fin3_le_one _ (by simp) (by simp) (by simp)
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 1))) ≤ 1
    rw [hHF, map_zero, l0Norm_apply]; simp
  · change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
      (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 2))) ≤ 1
    rw [hHH, map_smul, (TauCeti.slFinTwoBasis ℂ).repr_self, l0Norm_apply]
    refine card_filter_fin3_le_one _ (by simp) (by simp) (by simp)

/-- Example 5.2: the anti-flexible structure `sl2AfaMul` has projection order `p = 2` in the
Pauli-type basis `sl2PauliBasis` (whereas it has projection order `p = 1` in the Chevalley basis
`TauCeti.slFinTwoBasis ℂ`). -/
theorem basisProjectionOrder_sl2PauliBasis :
    basisProjectionOrder sl2PauliBasis sl2AfaMul = 2 ∧
      basisProjectionOrder (TauCeti.slFinTwoBasis ℂ) sl2AfaMul = 1 := by
  have ⟨_, _, _, _, _, _, _, _, h13⟩ := sl2AfaMul_pauli_products
  have ⟨_, _, _, _, _, hEF, _, _, _⟩ := sl2AfaMul_basis_products
  constructor
  · rw [basisProjectionOrder_def]
    apply le_antisymm
    · exact Finset.sup_le fun p _ ↦ l0Norm_sl2PauliBasis_le_two p.1 p.2
    · have hle : l0Norm (sl2PauliBasis.repr (sl2AfaMul
            (sl2PauliBasis ((0 : Fin 3), (2 : Fin 3)).1)
            (sl2PauliBasis ((0 : Fin 3), (2 : Fin 3)).2))) ≤
          Finset.univ.sup (fun p : Fin 3 × Fin 3 ↦
            l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis p.1) (sl2PauliBasis p.2)))) :=
        Finset.le_sup (f := fun p : Fin 3 × Fin 3 ↦
          l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis p.1) (sl2PauliBasis p.2))))
          (Finset.mem_univ ((0 : Fin 3), (2 : Fin 3)))
      have hval :
          l0Norm (sl2PauliBasis.repr (sl2AfaMul
            (sl2PauliBasis ((0 : Fin 3), (2 : Fin 3)).1)
            (sl2PauliBasis ((0 : Fin 3), (2 : Fin 3)).2))) = 2 := by
        change l0Norm (sl2PauliBasis.repr (sl2AfaMul (sl2PauliBasis 0) (sl2PauliBasis 2))) = 2
        rw [sl2PauliBasis_zero, sl2PauliBasis_two, h13, ← sl2PauliBasis_zero,
          ← sl2PauliBasis_one, map_sub, map_smul, sl2PauliBasis.repr_self,
          sl2PauliBasis.repr_self, l0Norm_apply]
        have hsupp :
            ((Complex.I • Finsupp.single (0 : Fin 3) (1 : ℂ) -
              Finsupp.single (1 : Fin 3) (1 : ℂ)).support) = {0, 1} := by
          ext k
          fin_cases k <;> simp [Complex.I_ne_zero]
        have hcard :
            (Finset.univ.filter (fun k : Fin 3 ↦
              (Complex.I • Finsupp.single (0 : Fin 3) (1 : ℂ) -
                Finsupp.single (1 : Fin 3) (1 : ℂ)) k ≠ 0)).card =
              ((Complex.I • Finsupp.single (0 : Fin 3) (1 : ℂ) -
                Finsupp.single (1 : Fin 3) (1 : ℂ)).support).card := by
          congr 1; ext k; simp
        rw [hcard, hsupp]
        decide
      exact le_trans (le_of_eq hval.symm) hle
  · rw [basisProjectionOrder_def]
    apply le_antisymm
    · exact Finset.sup_le fun p _ ↦ l0Norm_slFinTwoBasis_le_one p.1 p.2
    · have hle : l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
            (sl2AfaMul (TauCeti.slFinTwoBasis ℂ ((0 : Fin 3), (1 : Fin 3)).1)
              (TauCeti.slFinTwoBasis ℂ ((0 : Fin 3), (1 : Fin 3)).2))) ≤
          Finset.univ.sup (fun p : Fin 3 × Fin 3 ↦
            l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
              (sl2AfaMul (TauCeti.slFinTwoBasis ℂ p.1) (TauCeti.slFinTwoBasis ℂ p.2)))) :=
        Finset.le_sup (f := fun p : Fin 3 × Fin 3 ↦
          l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
            (sl2AfaMul (TauCeti.slFinTwoBasis ℂ p.1) (TauCeti.slFinTwoBasis ℂ p.2))))
          (Finset.mem_univ ((0 : Fin 3), (1 : Fin 3)))
      have hval : l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
          (sl2AfaMul (TauCeti.slFinTwoBasis ℂ ((0 : Fin 3), (1 : Fin 3)).1)
            (TauCeti.slFinTwoBasis ℂ ((0 : Fin 3), (1 : Fin 3)).2))) = 1 := by
        change l0Norm ((TauCeti.slFinTwoBasis ℂ).repr
          (sl2AfaMul (TauCeti.slFinTwoBasis ℂ 0) (TauCeti.slFinTwoBasis ℂ 1))) = 1
        rw [hEF, (TauCeti.slFinTwoBasis ℂ).repr_self, l0Norm_apply]
        have hsupp : (Finsupp.single (2 : Fin 3) (1 : ℂ)).support = {2} := by
          ext k; fin_cases k <;> simp
        have hcard : (Finset.univ.filter (fun k : Fin 3 ↦
            Finsupp.single (2 : Fin 3) (1 : ℂ) k ≠ 0)).card =
            (Finsupp.single (2 : Fin 3) (1 : ℂ)).support.card := by
          congr 1; ext k; fin_cases k <;> simp
        rw [hcard, hsupp, Finset.card_singleton]
      exact le_trans (le_of_eq hval.symm) hle

end Example52

/-! ### 3. Genuine Real Lie Algebra $\mathfrak{su}(2)$ and Example 5.2 Complexification Witness -/

section SuTwo

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Predicate characterizing elements of $\mathfrak{su}(2)$ inside `Matrix (Fin 2) (Fin 2) ℂ`:
skew-Hermitian (`A.conjTranspose = -A`) and traceless (`A.trace = 0`). -/
@[expose] def IsSuTwoMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A.conjTranspose = -A ∧ A.trace = 0

/-- The real special unitary Lie algebra $\mathfrak{su}(2)$ as a `LieSubalgebra ℝ` of
`Matrix (Fin 2) (Fin 2) ℂ`: traceless skew-Hermitian `2 × 2` complex matrices. -/
def suTwoSubalgebra : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { A | IsSuTwoMatrix A }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {A B} hA hB ↦
    ⟨by rw [Matrix.conjTranspose_add, hA.1, hB.1]; abel, by simp [hA.2, hB.2]⟩
  smul_mem' := fun r {A} hA ↦
    ⟨by rw [Matrix.conjTranspose_smul, star_trivial, hA.1, smul_neg],
     by simp [hA.2]⟩
  lie_mem' := fun {A B} hA hB ↦
    ⟨by
      rw [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hA.1, hB.1, neg_mul_neg, neg_mul_neg, neg_sub],
     by rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

/-- The real special unitary Lie algebra $\mathfrak{su}(2)$: traceless skew-Hermitian
`2 × 2` complex matrices, equipped with its canonical `LieSubalgebra` real Lie algebra structure. -/
abbrev suTwo : Type := ↥suTwoSubalgebra

@[simp] theorem suTwo_val_zero : (0 : suTwo).val = 0 := by rfl
@[simp] theorem suTwo_val_add (A B : suTwo) : (A + B).val = A.val + B.val := by rfl
@[simp] theorem suTwo_val_neg (A : suTwo) : (-A).val = -A.val := by rfl
@[simp] theorem suTwo_val_sub (A B : suTwo) : (A - B).val = A.val - B.val := by rfl
@[simp] theorem suTwo_val_smul (r : ℝ) (A : suTwo) :
    (r • A).val = (r : ℂ) • A.val := by
  ext i j; simp [Complex.real_smul]
theorem suTwo_val_bracket (A B : suTwo) :
    ⁅A, B⁆.val = A.val * B.val - B.val * A.val := by rfl

private lemma sl2PauliX1_matrix :
    (sl2PauliX1 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2PauliX1, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one]

private lemma sl2PauliX2_matrix :
    (sl2PauliX2 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2PauliX2, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one]

private lemma sl2PauliX3_matrix :
    (sl2PauliX3 : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, -Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2PauliX3, TauCeti.slFinTwoBasis_two]

/-- The Pauli generator `X₁ = E - F` lies in the real Lie algebra `suTwo`. -/
theorem sl2PauliX1_mem_suTwo : IsSuTwoMatrix (sl2PauliX1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [IsSuTwoMatrix, sl2PauliX1_matrix]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.trace_fin_two]

/-- The Pauli generator `X₂ = i (E + F)` lies in the real Lie algebra `suTwo`. -/
theorem sl2PauliX2_mem_suTwo : IsSuTwoMatrix (sl2PauliX2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [IsSuTwoMatrix, sl2PauliX2_matrix]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.trace_fin_two]

/-- The Pauli generator `X₃ = i H` lies in the real Lie algebra `suTwo`. -/
theorem sl2PauliX3_mem_suTwo : IsSuTwoMatrix (sl2PauliX3 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [IsSuTwoMatrix, sl2PauliX3_matrix]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.trace_fin_two]

/-- First Pauli generator `X₁` viewed in `suTwo`. -/
noncomputable def suTwoPauliX1 : suTwo :=
  ⟨sl2PauliX1, sl2PauliX1_mem_suTwo⟩

/-- Second Pauli generator `X₂` viewed in `suTwo`. -/
noncomputable def suTwoPauliX2 : suTwo :=
  ⟨sl2PauliX2, sl2PauliX2_mem_suTwo⟩

/-- Third Pauli generator `X₃` viewed in `suTwo`. -/
noncomputable def suTwoPauliX3 : suTwo :=
  ⟨sl2PauliX3, sl2PauliX3_mem_suTwo⟩

/-- Real linear coordinate equivalence `suTwo ≃ₗ[ℝ] (Fin 3 → ℝ)` sending
`x • X₁ + y • X₂ + z • X₃` to `![x, y, z]`. -/
noncomputable def suTwoEquivFun : suTwo ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A.val 0 1).re, (A.val 0 1).im, (A.val 0 0).im]
  map_add' A B := by
    funext i
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  map_smul' r A := by
    funext i
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  invFun v :=
    ⟨!![(v 2 : ℂ) * Complex.I, (v 0 : ℂ) + (v 1 : ℂ) * Complex.I;
        -(v 0 : ℂ) + (v 1 : ℂ) * Complex.I, -(v 2 : ℂ) * Complex.I],
      ⟨by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.conjTranspose_apply, Complex.star_def] <;> ring,
      by simp [Matrix.trace_fin_two]⟩⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have hconj := A.2.1
    have htr := A.2.2
    have h00 := congrFun (congrFun hconj 0) 0
    have h10 := congrFun (congrFun hconj 1) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h00 h10
    have h00_re : (A.val 0 0).re = 0 := by
      have hre := congrArg Complex.re h00
      simp only [Complex.conj_re, Complex.neg_re] at hre
      linear_combination hre / 2
    have htr' : A.val 0 0 + A.val 1 1 = 0 := by
      simpa [Matrix.trace_fin_two] using htr
    have h11 : A.val 1 1 = -A.val 0 0 := eq_neg_of_add_eq_zero_right htr'
    have h10' : A.val 1 0 = -starRingEnd ℂ (A.val 0 1) := by
      rw [← neg_eq_iff_eq_neg]; exact h10.symm
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [h00_re]
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [h10']
    · apply Complex.ext <;> simp [h11, h00_re]
  right_inv v := by
    funext i
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp

@[simp]
theorem suTwoEquivFun_apply (A : suTwo) :
    suTwoEquivFun A = ![(A.val 0 1).re, (A.val 0 1).im, (A.val 0 0).im] := by rfl

@[simp]
theorem suTwoEquivFun_symm_val (v : Fin 3 → ℝ) :
    (suTwoEquivFun.symm v).val =
      !![(v 2 : ℂ) * Complex.I, (v 0 : ℂ) + (v 1 : ℂ) * Complex.I;
        -(v 0 : ℂ) + (v 1 : ℂ) * Complex.I, -(v 2 : ℂ) * Complex.I] := by rfl

theorem suTwoEquivFun_suTwoPauliX1 : suTwoEquivFun suTwoPauliX1 = ![1, 0, 0] := by
  funext i
  match i with
  | ⟨0, _⟩ => simp [suTwoPauliX1, sl2PauliX1_matrix]
  | ⟨1, _⟩ => simp [suTwoPauliX1, sl2PauliX1_matrix]
  | ⟨2, _⟩ => simp [suTwoPauliX1, sl2PauliX1_matrix]

theorem suTwoEquivFun_suTwoPauliX2 : suTwoEquivFun suTwoPauliX2 = ![0, 1, 0] := by
  funext i
  match i with
  | ⟨0, _⟩ => simp [suTwoPauliX2, sl2PauliX2_matrix]
  | ⟨1, _⟩ => simp [suTwoPauliX2, sl2PauliX2_matrix]
  | ⟨2, _⟩ => simp [suTwoPauliX2, sl2PauliX2_matrix]

theorem suTwoEquivFun_suTwoPauliX3 : suTwoEquivFun suTwoPauliX3 = ![0, 0, 1] := by
  funext i
  match i with
  | ⟨0, _⟩ => simp [suTwoPauliX3, sl2PauliX3_matrix]
  | ⟨1, _⟩ => simp [suTwoPauliX3, sl2PauliX3_matrix]
  | ⟨2, _⟩ => simp [suTwoPauliX3, sl2PauliX3_matrix]

/-- The real Pauli basis `(X₁, X₂, X₃)` of `suTwo`. -/
noncomputable def suTwoBasis : Module.Basis (Fin 3) ℝ suTwo :=
  Module.Basis.ofEquivFun suTwoEquivFun

@[simp]
theorem suTwoBasis_zero : suTwoBasis 0 = suTwoPauliX1 := by
  apply suTwoEquivFun.injective
  rw [suTwoBasis, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [suTwoEquivFun.apply_symm_apply, suTwoEquivFun_suTwoPauliX1]
  funext i
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp

@[simp]
theorem suTwoBasis_one : suTwoBasis 1 = suTwoPauliX2 := by
  apply suTwoEquivFun.injective
  rw [suTwoBasis, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [suTwoEquivFun.apply_symm_apply, suTwoEquivFun_suTwoPauliX2]
  funext i
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp

@[simp]
theorem suTwoBasis_two : suTwoBasis 2 = suTwoPauliX3 := by
  apply suTwoEquivFun.injective
  rw [suTwoBasis, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [suTwoEquivFun.apply_symm_apply, suTwoEquivFun_suTwoPauliX3]
  funext i
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp

/-- In `suTwo`, the Pauli generators satisfy `[Xᵢ, Xⱼ] = 2 ε_{ijk} X_k`. -/
theorem suTwoPauli_brackets :
    ⁅suTwoPauliX1, suTwoPauliX2⁆ = (2 : ℝ) • suTwoPauliX3 ∧
      ⁅suTwoPauliX2, suTwoPauliX3⁆ = (2 : ℝ) • suTwoPauliX1 ∧
      ⁅suTwoPauliX3, suTwoPauliX1⁆ = (2 : ℝ) • suTwoPauliX2 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, suTwoPauliX1, suTwoPauliX2, suTwoPauliX3, sl2PauliX1_matrix,
        sl2PauliX2_matrix, sl2PauliX3_matrix] <;> ring)

/-- Example 5.2 clarification: although the Pauli generators `(X₁, X₂, X₃)` lie in real `suTwo`,
the complex-coefficient AFA product `sl2AfaMul sl2PauliX1 sl2PauliX1 = i X₃` is Hermitian rather
than skew-Hermitian and hence does not stay inside real `suTwo` (it defines an AFA on the
complexification `sl (Fin 2) ℂ = su(2) ⊗_ℝ ℂ`). -/
theorem not_mem_suTwo_sl2AfaMul_pauliX1_pauliX1 :
    ¬ IsSuTwoMatrix (sl2AfaMul sl2PauliX1 sl2PauliX1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro ⟨hconj, _⟩
  have ⟨h11, _, _, _, _, _, _, _, _⟩ := sl2AfaMul_pauli_products
  have h00 := congrFun (congrFun hconj 0) 0
  rw [h11] at h00
  simp [sl2PauliX3_matrix] at h00
  norm_num at h00

end SuTwo

end Papers.arxiv_2603_11218

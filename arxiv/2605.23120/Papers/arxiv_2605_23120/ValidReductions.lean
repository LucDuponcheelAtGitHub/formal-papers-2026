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

public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2605_23120.QuadraticForms

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Characterization of Valid Projector Reductions and GI-Reducibility Example

This module formalizes Section 3 (together with the SSA characterization and worked examples from
Sections 2.1, 2.3, and 4) of Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized
Inner Products"* (`arXiv:2605.23120v2`), characterizing the symmetric nondegenerate structure
matrices `M` whose generalized orthogonal projector `C ↦ Π_{C, M}` yields a valid reduction from
linear code permutation equivalence to weighted graph isomorphism, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.conj_permMatrix_eq_iff_exists_affineAllOnes`,
  `Papers.arxiv_2605_23120.mul_permMatrix_transpose_eq_iff_exists_affineAllOnes`: centralizer of
  the coordinate-permutation action on `n × n` matrices equals `span {I, J}` (`affineAllOnes a b`).
* `Papers.arxiv_2605_23120.exists_smul_eq_of_quadForm_eq_zero_iff`: over a finite field of odd
  characteristic and for `n ≥ 3`, two nondegenerate symmetric bilinear forms with identical
  isotropic cones are nonzero scalar multiples of each other.
* `Papers.arxiv_2605_23120.IsValidProjectorReduction`,
  `Papers.arxiv_2605_23120.isValidProjectorReduction_affineAllOnes`,
  `Papers.arxiv_2605_23120.isMLCD_permCode_iff`: validity predicate for projector reductions and
  conjugation equivalence for `IsMLCD`.
* `Papers.arxiv_2605_23120.permMatrix_mul_transpose_eq_self_of_exists_smul`,
  `Papers.arxiv_2605_23120.permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_one`,
  `Papers.arxiv_2605_23120.permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_le_two`: orbit
  scalar triviality over arbitrary fields and permutation-invariance reduction from `1`- and
  `(≤ 2)`-dimensional `M`-LCD equivalence in odd and even characteristic.
* `Papers.arxiv_2605_23120.isValidProjectorReduction_iff_perm_invariant`,
  `Papers.arxiv_2605_23120.isValidProjectorReduction_iff_odd`,
  `Papers.arxiv_2605_23120.isValidProjectorReduction_iff`, `Papers.arxiv_2605_23120.tfae_sac`,
  `Papers.arxiv_2605_23120.mHull_permCode_iff_exists_affineAllOnes`: complete characterization of
  valid projector reductions `M = aI + bJ` (`a ≠ 0`, `a + nb ≠ 0`) and SSA `M`-hull
  compatibility for `n ≥ 3` over all finite fields.
* `Papers.arxiv_2605_23120.exampleGenG`, `Papers.arxiv_2605_23120.exampleGenG_mul_transpose`,
  `Papers.arxiv_2605_23120.examplePerm`, `Papers.arxiv_2605_23120.exampleGenG'`,
  `Papers.arxiv_2605_23120.exampleCodeC`, `Papers.arxiv_2605_23120.exampleCodeC'`,
  `Papers.arxiv_2605_23120.exampleMatrixM`, `Papers.arxiv_2605_23120.exampleProjC`,
  `Papers.arxiv_2605_23120.exampleProjC'`,
  `Papers.arxiv_2605_23120.exampleCodeC_euclideanHull`,
  `Papers.arxiv_2605_23120.exampleHullVec_dot_ones`,
  `Papers.arxiv_2605_23120.example_gi_reduction`: complete verification of the worked `[4, 2]₃`
  non-LCD example reduced via `M = I + J`.

## Source correspondence

* Section 2.1: `exampleGenG`, `exampleGenG_mul_transpose`, `exampleCodeC`,
  `example_not_isLCD_C`, `example_not_isLCD_C'`.
* Section 2.3: `conj_permMatrix_eq_iff_exists_affineAllOnes`,
  `mul_permMatrix_transpose_eq_iff_exists_affineAllOnes`, `tfae_sac`,
  `mHull_permCode_iff_exists_affineAllOnes`.
* Section 3:
  * `\label{def:valid}`: `IsValidProjectorReduction`, `isValidProjectorReduction_def`.
  * `\label{lem:orbit}`: `permMatrix_mul_transpose_eq_self_of_exists_smul`.
  * `\label{lem:quadratic_proportionality}`: `exists_smul_eq_of_quadForm_eq_zero_iff`,
    `permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_one`.
  * `\label{lem:even}`: `permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_le_two`.
  * `\label{thm:main_characterization}`: `isValidProjectorReduction_iff_perm_invariant`,
    `isValidProjectorReduction_affineAllOnes`, `isValidProjectorReduction_iff_odd`.
  * `\label{cor:aIbJ}`: `isValidProjectorReduction_iff`.
* Section 4: `exampleGenG`, `examplePerm`, `exampleGenG'`,
  `exampleGenG'_eq`, `exampleCodeC`, `exampleCodeC'`, `exampleCodeC'_eq_permCode`,
  `exampleMatrixM`, `exampleProjC`, `exampleProjC'`, `exampleCodeC_euclideanHull`,
  `exampleHullVec_dot_ones`, `example_not_isLCD_C`, `example_not_isLCD_C'`, `example_isMLCD_C`,
  `example_isMLCD_C'`, `example_codeProj_C`, `example_codeProj_C'`, `example_conj_proj`,
  `example_isGraphIso_proj`, `example_isGIReducible_C`, `example_gi_reduction`,
  `example_isOrthProjector_C`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

noncomputable section

/-! ### Centralizer of the Coordinate-Permutation Action -/

section Centralizer

variable {F : Type*} [Field F] {n : ℕ}

/-- Entrywise action of `P_π * X * P_πᵀ` on `X : Matrix (Fin n) (Fin n) R`. -/
private theorem permMatrix_mul_transpose_apply {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (π.permMatrix R * X * (π.permMatrix R)ᵀ) i j = X (π i) (π j) := by
  have h1 : (π.permMatrix R * X * (π.permMatrix R)ᵀ) i j =
      ((π.permMatrix R * X * (π.permMatrix R)ᵀ) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec_single]
  have h2 : (π⁻¹).permMatrix R *ᵥ (Pi.single j 1 : Fin n → R) = Pi.single (π j) 1 := by
    ext l
    rw [permMatrix_mulVec, Function.comp_apply]
    simp only [Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rw [h1, transpose_permMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2,
    permMatrix_mulVec, Function.comp_apply]
  simp [Matrix.mulVec_single]

/-- Explicit 2-transitivity helper on `Fin n`: for `i₀ ≠ j₀` and `i ≠ j`, some permutation sends
`i₀ ↦ i` and `j₀ ↦ j`. -/
private theorem exists_perm_map_pair {i₀ j₀ i j : Fin n} (h₀ : i₀ ≠ j₀) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin n), π i₀ = i ∧ π j₀ = j := by
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  have hσ₁_i₀ : σ₁ i₀ = i := Equiv.swap_apply_left i₀ i
  have hσ₁_ne : σ₁ j₀ ≠ i := fun h => h₀ (σ₁.injective (hσ₁_i₀.trans h.symm))
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ j₀) j
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hσ₁_i₀]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁_ne.symm hij
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (σ₁ j₀) j

/-- Explicit 3-transitivity helper on `Fin n`: between any two pairwise-distinct triples, some
permutation maps the first triple onto the second. -/
private theorem exists_perm_map_triple {i₀ j₀ k₀ i j k : Fin n}
    (hij₀ : i₀ ≠ j₀) (hik₀ : i₀ ≠ k₀) (hjk₀ : j₀ ≠ k₀)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π : Equiv.Perm (Fin n), π i₀ = i ∧ π j₀ = j ∧ π k₀ = k := by
  obtain ⟨π₂, hπ₂i, hπ₂j⟩ := exists_perm_map_pair hij₀ hij
  have hk_ne_i : π₂ k₀ ≠ i := fun h => hik₀ (π₂.injective (hπ₂i.trans h.symm))
  have hk_ne_j : π₂ k₀ ≠ j := fun h => hjk₀ (π₂.injective (hπ₂j.trans h.symm))
  let σ₃ : Equiv.Perm (Fin n) := Equiv.swap (π₂ k₀) k
  refine ⟨σ₃ * π₂, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hπ₂i]
    exact Equiv.swap_apply_of_ne_of_ne hk_ne_i.symm hik
  · rw [Equiv.Perm.mul_apply, hπ₂j]
    exact Equiv.swap_apply_of_ne_of_ne hk_ne_j.symm hjk
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (π₂ k₀) k

/-- Centralizer of the permutation action (`P * X * Pᵀ = X` form): a matrix `X` satisfies
`P_π * X * P_πᵀ = X` for all `π : Equiv.Perm (Fin n)` if and only if `X = aI + bJ` for some
`a, b : F`. -/
theorem mul_permMatrix_transpose_eq_iff_exists_affineAllOnes (X : Matrix (Fin n) (Fin n) F) :
    (∀ π : Equiv.Perm (Fin n), π.permMatrix F * X * (π.permMatrix F)ᵀ = X) ↔
      ∃ a b : F, X = affineAllOnes a b := by
  constructor
  · intro hX
    rcases n with _ | _ | m
    · exact ⟨0, 0, Matrix.ext fun i => Fin.elim0 i⟩
    · refine ⟨X 0 0, 0, ?_⟩
      ext i j; fin_cases i; fin_cases j; simp
    · let i₀ : Fin (m + 2) := 0
      let j₀ : Fin (m + 2) := 1
      have h01 : i₀ ≠ j₀ := by simp [i₀, j₀]
      refine ⟨X i₀ i₀ - X i₀ j₀, X i₀ j₀, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        have hdiag := congrArg (fun A => A i₀ i₀) (hX (Equiv.swap i₀ i))
        rw [permMatrix_mul_transpose_apply, Equiv.swap_apply_left] at hdiag
        simp [hdiag]
      · obtain ⟨π, hπi, hπj⟩ := exists_perm_map_pair h01 hij
        have hoff := congrArg (fun A => A i₀ j₀) (hX π)
        rw [permMatrix_mul_transpose_apply, hπi, hπj] at hoff
        simp [hij, hoff]
  · rintro ⟨a, b, rfl⟩ π
    exact permMatrix_mul_affineAllOnes_mul_transpose a b π

/-- Centralizer of the permutation action (`Pᵀ * X * P = X` form): a matrix `X` commutes with all
permutation matrices if and only if `X = aI + bJ` for some `a, b : F`. -/
theorem conj_permMatrix_eq_iff_exists_affineAllOnes (X : Matrix (Fin n) (Fin n) F) :
    (∀ π : Equiv.Perm (Fin n), (π.permMatrix F)ᵀ * X * π.permMatrix F = X) ↔
      ∃ a b : F, X = affineAllOnes a b := by
  rw [← mul_permMatrix_transpose_eq_iff_exists_affineAllOnes]
  exact ⟨fun h π => by simpa [transpose_permMatrix] using h π⁻¹,
    fun h π => by simpa [transpose_permMatrix] using h π⁻¹⟩

end Centralizer

/-! ### Proportionality of Quadratic Forms with Equal Zero Loci -/

section QuadraticProportionality

variable {F : Type*} [Field F] {n : ℕ}

/-- Symmetry of the bilinear form `x ⬝ᵥ (M *ᵥ y)` attached to a symmetric matrix `M`. -/
private theorem dotProduct_mulVec_symm {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M)
    (x y : Fin n → F) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

/-- Quadratic expansion `(x + t • y) ⬝ᵥ (M *ᵥ (x + t • y))` for a symmetric matrix `M`. -/
private theorem quadForm_add_smul {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M)
    (x y : Fin n → F) (t : F) :
    (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_symm hM y x]
  ring

/-- Over a finite field of odd characteristic and for `n ≥ 3`, the isotropic vectors of any
nondegenerate symmetric matrix `M` span `(Fin n → F)`. -/
private theorem span_isotropic_eq_top [Finite F] (hF : ringChar F ≠ 2) (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hu : IsUnit M) :
    Submodule.span F {w : Fin n → F | w ⬝ᵥ (M *ᵥ w) = 0} = ⊤ := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨m, r, hmn, W, hr, -, -, -, hcongr⟩ := exists_witt_decomposition hF hM hu
  have hm : 1 ≤ m := by omega
  let j₀ : Fin m := ⟨0, hm⟩
  rw [isCongruent_def] at hcongr
  obtain ⟨Q, hQ, hQM⟩ := hcongr
  let B : Matrix ((Fin 2 × Fin m) ⊕ Fin r) ((Fin 2 × Fin m) ⊕ Fin r) F :=
    Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin m => hyperbolicPlaneMatrix F) 0 0 W
  let e := wittBlockEquiv hmn
  have hB_span : Submodule.span F {z : (Fin 2 × Fin m) ⊕ Fin r → F | z ⬝ᵥ (B *ᵥ z) = 0} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sum : x = ∑ idx : (Fin 2 × Fin m) ⊕ Fin r, x idx • Pi.single idx (1 : F) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ (x idx) ?_
    rcases idx with ⟨a, j⟩ | k
    · refine Submodule.subset_span ?_
      change (Pi.single (Sum.inl (a, j)) (1 : F)) ⬝ᵥ
        (B *ᵥ Pi.single (Sum.inl (a, j)) (1 : F)) = 0
      simp [B, single_dotProduct, Matrix.mulVec_single, Matrix.blockDiagonal_apply]
    · let e₀ : (Fin 2 × Fin m) ⊕ Fin r → F := Pi.single (Sum.inl (0, j₀)) 1
      let e₁ : (Fin 2 × Fin m) ⊕ Fin r → F := Pi.single (Sum.inl (1, j₀)) 1
      let wk : (Fin 2 × Fin m) ⊕ Fin r → F := Pi.single (Sum.inr k) 1
      let c : F := W k k
      let z : (Fin 2 × Fin m) ⊕ Fin r → F := e₀ - (c / 2) • e₁ + wk
      have he₀ : e₀ ∈ {v | v ⬝ᵥ (B *ᵥ v) = 0} := by
        change e₀ ⬝ᵥ (B *ᵥ e₀) = 0
        simp [e₀, B, single_dotProduct, Matrix.mulVec_single, Matrix.blockDiagonal_apply]
      have he₁ : e₁ ∈ {v | v ⬝ᵥ (B *ᵥ v) = 0} := by
        change e₁ ⬝ᵥ (B *ᵥ e₁) = 0
        simp [e₁, B, single_dotProduct, Matrix.mulVec_single, Matrix.blockDiagonal_apply]
      have hz : z ∈ {v | v ⬝ᵥ (B *ᵥ v) = 0} := by
        change z ⬝ᵥ (B *ᵥ z) = 0
        have he₀₁ : e₀ ⬝ᵥ (B *ᵥ e₁) = 1 := by
          simp [e₀, e₁, B, single_dotProduct, Matrix.mulVec_single, Matrix.blockDiagonal_apply]
        have he₁₀ : e₁ ⬝ᵥ (B *ᵥ e₀) = 1 := by
          simp [e₀, e₁, B, single_dotProduct, Matrix.mulVec_single, Matrix.blockDiagonal_apply]
        have hwk : wk ⬝ᵥ (B *ᵥ wk) = c := by simp [wk, c, B]
        have horth₀k : e₀ ⬝ᵥ (B *ᵥ wk) = 0 := by simp [e₀, wk, B]
        have horthk₀ : wk ⬝ᵥ (B *ᵥ e₀) = 0 := by simp [e₀, wk, B]
        have horth₁k : e₁ ⬝ᵥ (B *ᵥ wk) = 0 := by simp [e₁, wk, B]
        have horthk₁ : wk ⬝ᵥ (B *ᵥ e₁) = 0 := by simp [e₁, wk, B]
        have he₀' : e₀ ⬝ᵥ (B *ᵥ e₀) = 0 := he₀
        have he₁' : e₁ ⬝ᵥ (B *ᵥ e₁) = 0 := he₁
        simp only [z, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
          add_dotProduct, neg_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_neg,
          dotProduct_smul, smul_eq_mul, he₀', he₁', he₀₁, he₁₀, hwk,
          horth₀k, horthk₀, horth₁k, horthk₁]
        field_simp; ring
      have hdecomp : wk = z - e₀ + (c / 2) • e₁ := by dsimp only [z]; abel
      change wk ∈ _
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.sub_mem _ (Submodule.subset_span hz) (Submodule.subset_span he₀))
        (Submodule.smul_mem _ _ (Submodule.subset_span he₁))
  let ψ : ((Fin 2 × Fin m) ⊕ Fin r → F) →ₗ[F] (Fin n → F) :=
    Q.vecMulLinear.comp (LinearEquiv.funCongrLeft F F e.symm).toLinearMap
  have hψ_quad : ∀ z, ψ z ⬝ᵥ (M *ᵥ ψ z) = z ⬝ᵥ (B *ᵥ z) := by
    intro z
    let y : Fin n → F := z ∘ e.symm
    have hre : y ⬝ᵥ (Matrix.reindex e e B *ᵥ y) = z ⬝ᵥ (B *ᵥ z) := by
      simp only [y, dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      rw [e.symm.sum_comp fun s => z s * ∑ j : Fin n, B s (e.symm j) * z (e.symm j)]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      exact e.symm.sum_comp fun t => B s t * z t
    calc
      ψ z ⬝ᵥ (M *ᵥ ψ z) = (y ᵥ* Q) ⬝ᵥ (M *ᵥ (y ᵥ* Q)) := rfl
      _ = y ⬝ᵥ ((Q * M * Qᵀ) *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose Q y, Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (Matrix.reindex e e B *ᵥ y) := by rw [hQM]
      _ = z ⬝ᵥ (B *ᵥ z) := hre
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hψ_surj : Function.Surjective ψ := fun x => by
    refine ⟨(x ᵥ* Q⁻¹) ∘ e, ?_⟩
    change (((x ᵥ* Q⁻¹) ∘ e) ∘ e.symm) ᵥ* Q = x
    have hcomp : ((x ᵥ* Q⁻¹) ∘ e) ∘ e.symm = x ᵥ* Q⁻¹ := by ext i; simp
    rw [hcomp, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Q hQdet, Matrix.vecMul_one]
  rw [eq_top_iff]
  intro x _
  obtain ⟨z, rfl⟩ := hψ_surj x
  have hmap := Submodule.mem_map_of_mem (f := ψ) (hB_span ▸ Submodule.mem_top : z ∈ _)
  rw [Submodule.map_span] at hmap
  exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact (hψ_quad v).trans hv) hmap

/-- Proportionality of nondegenerate quadratic forms with equal zero sets: over a finite field of
odd characteristic and for `n ≥ 3`, if symmetric invertible matrices `M₁, M₂` define quadratic
forms with the same isotropic vectors, then `M₂ = c • M₁` for a nonzero scalar `c : Fˣ`. -/
theorem exists_smul_eq_of_quadForm_eq_zero_iff [Finite F] (hF : ringChar F ≠ 2) (hn : 3 ≤ n)
    {M₁ M₂ : Matrix (Fin n) (Fin n) F}
    (hM₁ : M₁ᵀ = M₁) (hu₁ : IsUnit M₁) (hM₂ : M₂ᵀ = M₂) (hu₂ : IsUnit M₂)
    (hzero : ∀ x : Fin n → F, x ⬝ᵥ (M₁ *ᵥ x) = 0 ↔ x ⬝ᵥ (M₂ *ᵥ x) = 0) :
    ∃ c : Fˣ, M₂ = (c : F) • M₁ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hiso_span : Submodule.span F {w : Fin n → F | w ⬝ᵥ (M₁ *ᵥ w) = 0} = ⊤ :=
    span_isotropic_eq_top hF hn hM₁ hu₁
  have hex_aniso₂ : ∃ u₀ : Fin n → F, u₀ ⬝ᵥ (M₂ *ᵥ u₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hM₂_zero : M₂ = 0 := by
      ext i j
      have hpol := quadForm_add_smul hM₂ (Pi.single i 1) (Pi.single j 1) 1
      rw [hall, hall, hall] at hpol
      have hmul : 2 * ((Pi.single i (1 : F)) ⬝ᵥ (M₂ *ᵥ Pi.single j 1)) = 0 := by
        linear_combination -hpol
      simpa [single_dotProduct, Matrix.mulVec_single] using (mul_eq_zero.mp hmul).resolve_left h2
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ((Matrix.isUnit_iff_isUnit_det M₂).mp hu₂).ne_zero (by rw [hM₂_zero, Matrix.det_zero])
  obtain ⟨u₀, hu₀_2⟩ := hex_aniso₂
  have hu₀ : u₀ ⬝ᵥ (M₁ *ᵥ u₀) ≠ 0 := fun h => hu₀_2 ((hzero u₀).mp h)
  have haniso_span : Submodule.span F {u : Fin n → F | u ⬝ᵥ (M₁ *ᵥ u) ≠ 0} = ⊤ := by
    rw [eq_top_iff, ← hiso_span, Submodule.span_le]
    intro w hw
    change w ⬝ᵥ (M₁ *ᵥ w) = 0 at hw
    have hu₀_mem : u₀ ∈ Submodule.span F {u : Fin n → F | u ⬝ᵥ (M₁ *ᵥ u) ≠ 0} :=
      Submodule.subset_span hu₀
    by_cases hsum : (u₀ + w) ⬝ᵥ (M₁ *ᵥ (u₀ + w)) ≠ 0
    · rw [show w = (u₀ + w) - u₀ by abel]
      exact Submodule.sub_mem _ (Submodule.subset_span hsum) hu₀_mem
    · push Not at hsum
      have hdiff : (u₀ - w) ⬝ᵥ (M₁ *ᵥ (u₀ - w)) ≠ 0 := by
        have hp1 := quadForm_add_smul hM₁ u₀ w 1
        have hp2 := quadForm_add_smul hM₁ u₀ w (-1)
        have hsub : u₀ + (-1 : F) • w = u₀ - w := by ext i; simp [sub_eq_add_neg]
        rw [one_smul] at hp1; rw [hsub] at hp2
        intro hdiff0
        apply mul_ne_zero h2 hu₀
        linear_combination (hp1.symm.trans hsum) + (hp2.symm.trans hdiff0) - 2 * hw
      rw [show w = u₀ - (u₀ - w) by abel]
      exact Submodule.sub_mem _ hu₀_mem (Submodule.subset_span hdiff)
  let lam : (Fin n → F) → F := fun u => (u ⬝ᵥ (M₂ *ᵥ u)) / (u ⬝ᵥ (M₁ *ᵥ u))
  have hbilin_lam : ∀ (u : Fin n → F), u ⬝ᵥ (M₁ *ᵥ u) ≠ 0 →
      ∀ v : Fin n → F, u ⬝ᵥ (M₂ *ᵥ v) = lam u * (u ⬝ᵥ (M₁ *ᵥ v)) := by
    intro u hu
    have hon_iso : ∀ w : Fin n → F, w ⬝ᵥ (M₁ *ᵥ w) = 0 →
        u ⬝ᵥ (M₂ *ᵥ w) = lam u * (u ⬝ᵥ (M₁ *ᵥ w)) := by
      intro w hw₁
      have hw₂ : w ⬝ᵥ (M₂ *ᵥ w) = 0 := (hzero w).mp hw₁
      have hline : ∀ t : F,
          u ⬝ᵥ (M₁ *ᵥ u) + 2 * t * (u ⬝ᵥ (M₁ *ᵥ w)) = 0 ↔
            u ⬝ᵥ (M₂ *ᵥ u) + 2 * t * (u ⬝ᵥ (M₂ *ᵥ w)) = 0 := by
        intro t
        have h1 := quadForm_add_smul hM₁ u w t
        have h2' := quadForm_add_smul hM₂ u w t
        rw [hw₁, mul_zero, add_zero] at h1; rw [hw₂, mul_zero, add_zero] at h2'
        rw [← h1, ← h2']
        exact hzero (u + t • w)
      by_cases hb₁ : u ⬝ᵥ (M₁ *ᵥ w) = 0
      · have hb₂ : u ⬝ᵥ (M₂ *ᵥ w) = 0 := by
          by_contra hb₂
          have ht := (hline (-(u ⬝ᵥ (M₂ *ᵥ u)) / (2 * (u ⬝ᵥ (M₂ *ᵥ w))))).mpr
            (by have : 2 * (u ⬝ᵥ (M₂ *ᵥ w)) ≠ 0 := mul_ne_zero h2 hb₂; field_simp; ring)
          rw [hb₁, mul_zero, add_zero] at ht
          exact hu ht
        simp [hb₁, hb₂]
      · have ht := (hline (-(u ⬝ᵥ (M₁ *ᵥ u)) / (2 * (u ⬝ᵥ (M₁ *ᵥ w))))).mp
          (by have : 2 * (u ⬝ᵥ (M₁ *ᵥ w)) ≠ 0 := mul_ne_zero h2 hb₁; field_simp; ring)
        have h2b₁ : 2 * (u ⬝ᵥ (M₁ *ᵥ w)) ≠ 0 := mul_ne_zero h2 hb₁
        dsimp only [lam]
        field_simp at ht ⊢
        linear_combination -ht
    let L : (Fin n → F) →ₗ[F] F :=
      { toFun := fun v => u ⬝ᵥ (M₂ *ᵥ v) - lam u * (u ⬝ᵥ (M₁ *ᵥ v))
        map_add' := fun x y => by simp only [Matrix.mulVec_add, dotProduct_add]; ring
        map_smul' := fun c x => by
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
    have hker : Submodule.span F {w : Fin n → F | w ⬝ᵥ (M₁ *ᵥ w) = 0} ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      exact fun w hw => sub_eq_zero.mpr (hon_iso w hw)
    rw [hiso_span, top_le_iff] at hker
    exact fun v => sub_eq_zero.mp (hker ▸ Submodule.mem_top : v ∈ LinearMap.ker L)
  have hlam_adj : ∀ {u₁ u₂ : Fin n → F},
      u₁ ⬝ᵥ (M₁ *ᵥ u₁) ≠ 0 → u₂ ⬝ᵥ (M₁ *ᵥ u₂) ≠ 0 → u₁ ⬝ᵥ (M₁ *ᵥ u₂) ≠ 0 →
      lam u₁ = lam u₂ := by
    intro u₁ u₂ h1 h2' h12
    apply mul_right_cancel₀ h12
    calc
      lam u₁ * (u₁ ⬝ᵥ (M₁ *ᵥ u₂)) = u₁ ⬝ᵥ (M₂ *ᵥ u₂) := (hbilin_lam u₁ h1 u₂).symm
      _ = u₂ ⬝ᵥ (M₂ *ᵥ u₁) := dotProduct_mulVec_symm hM₂ u₁ u₂
      _ = lam u₂ * (u₂ ⬝ᵥ (M₁ *ᵥ u₁)) := hbilin_lam u₂ h2' u₁
      _ = lam u₂ * (u₁ ⬝ᵥ (M₁ *ᵥ u₂)) := by rw [dotProduct_mulVec_symm hM₁ u₂ u₁]
  have hlam_eq : ∀ u : Fin n → F, u ⬝ᵥ (M₁ *ᵥ u) ≠ 0 → lam u = lam u₀ := by
    intro u hu
    by_cases h12 : u ⬝ᵥ (M₁ *ᵥ u₀) ≠ 0
    · exact hlam_adj hu hu₀ h12
    · push Not at h12
      have h01 : u₀ ⬝ᵥ (M₁ *ᵥ u) = 0 := (dotProduct_mulVec_symm hM₁ u₀ u).trans h12
      by_cases hsum : (u₀ + u) ⬝ᵥ (M₁ *ᵥ (u₀ + u)) ≠ 0
      · have hip₀ : u₀ ⬝ᵥ (M₁ *ᵥ (u₀ + u)) ≠ 0 := by
          rw [Matrix.mulVec_add, dotProduct_add, h01, add_zero]; exact hu₀
        have hipu : u ⬝ᵥ (M₁ *ᵥ (u₀ + u)) ≠ 0 := by
          rw [Matrix.mulVec_add, dotProduct_add, h12, zero_add]; exact hu
        exact (hlam_adj hu hsum hipu).trans (hlam_adj hu₀ hsum hip₀).symm
      · push Not at hsum
        have hsum₁ : u₀ ⬝ᵥ (M₁ *ᵥ u₀) + u ⬝ᵥ (M₁ *ᵥ u) = 0 := by
          have hp := quadForm_add_smul hM₁ u₀ u 1
          rw [one_smul, h01] at hp; linear_combination -hp + hsum
        have hsum₂ : (u₀ + u) ⬝ᵥ (M₂ *ᵥ (u₀ + u)) = 0 := (hzero (u₀ + u)).mp hsum
        have h01_2 : u₀ ⬝ᵥ (M₂ *ᵥ u) = 0 := by rw [hbilin_lam u₀ hu₀ u, h01, mul_zero]
        have hp₂ := quadForm_add_smul hM₂ u₀ u 1
        rw [one_smul, h01_2] at hp₂
        have hq₀ : u₀ ⬝ᵥ (M₂ *ᵥ u₀) = lam u₀ * (u₀ ⬝ᵥ (M₁ *ᵥ u₀)) := (div_mul_cancel₀ _ hu₀).symm
        have hqu : u ⬝ᵥ (M₂ *ᵥ u) = lam u * (u ⬝ᵥ (M₁ *ᵥ u)) := (div_mul_cancel₀ _ hu).symm
        have hdiff : (lam u - lam u₀) * (u₀ ⬝ᵥ (M₁ *ᵥ u₀)) = 0 := by
          linear_combination hp₂ - hsum₂ + hq₀ + hqu + lam u * hsum₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hu₀)
  have hlam₀_ne : lam u₀ ≠ 0 := div_ne_zero hu₀_2 hu₀
  refine ⟨Units.mk0 (lam u₀) hlam₀_ne, ?_⟩
  have hker_mat : Submodule.span F {u : Fin n → F | u ⬝ᵥ (M₁ *ᵥ u) ≠ 0} ≤
      LinearMap.ker (M₂ - lam u₀ • M₁).mulVecLin := by
    rw [Submodule.span_le]
    intro u hu
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, sub_eq_zero]
    ext i
    have hi := hbilin_lam u hu (Pi.single i 1)
    rw [hlam_eq u hu, dotProduct_mulVec_symm hM₂ u (Pi.single i 1),
      dotProduct_mulVec_symm hM₁ u (Pi.single i 1)] at hi
    simpa [single_dotProduct] using hi
  rw [haniso_span, top_le_iff, LinearMap.ker_eq_top] at hker_mat
  ext i j
  have hij := congrFun (LinearMap.congr_fun hker_mat (Pi.single j 1)) i
  rw [Matrix.mulVecLin_apply, LinearMap.zero_apply, Pi.zero_apply, Matrix.mulVec_single_one] at hij
  exact sub_eq_zero.mp (by simpa using hij)

end QuadraticProportionality

/-! ### Characterization of Valid Projector Reductions -/

section ValidReductions

variable {F : Type*} [Field F] {n : ℕ}

/-- A structure matrix `M` defines a *valid projector reduction* if the class of `M`-LCD codes is
closed under coordinate permutations (so `Π_{C P, M}` stays well-defined across every permutation
equivalence class) and two equal-dimension `M`-LCD codes are permutation equivalent if and only if
their generalized orthogonal projectors are isomorphic as weighted graphs. -/
def IsValidProjectorReduction (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
    IsMLCD M C → IsMLCD M (permCode C π)) ∧
  (∀ C₁ C₂ : LinearCode F (Fin n),
    Module.finrank F C₁ = Module.finrank F C₂ →
    IsMLCD M C₁ → IsMLCD M C₂ →
    (IsPermutationEquivalent C₁ C₂ ↔ IsGraphIso (codeProj C₁ M) (codeProj C₂ M)))

/-- Definitional unfolding of `IsValidProjectorReduction`. -/
theorem isValidProjectorReduction_def (M : Matrix (Fin n) (Fin n) F) :
    IsValidProjectorReduction M ↔
      (∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
        IsMLCD M C → IsMLCD M (permCode C π)) ∧
      (∀ C₁ C₂ : LinearCode F (Fin n),
        Module.finrank F C₁ = Module.finrank F C₂ →
        IsMLCD M C₁ → IsMLCD M C₂ →
        (IsPermutationEquivalent C₁ C₂ ↔ IsGraphIso (codeProj C₁ M) (codeProj C₂ M))) :=
  Iff.rfl

/-- Every permutation-invariant matrix `M = aI + bJ` yields a valid projector reduction. -/
theorem isValidProjectorReduction_affineAllOnes (a b : F) :
    IsValidProjectorReduction (affineAllOnes (n := n) a b) :=
  ⟨fun _ π hC => hC.permCode π,
   fun _ _ _ h₁ h₂ => isPermutationEquivalent_iff_isGraphIso_affineAllOnes h₁ h₂⟩

/-- Permutation-conjugation identity for `IsMLCD` (`\eqref{eq:CP_Mprime}`): `permCode C π` is
`M`-LCD if and only if `C` is `(P_π * M * P_πᵀ)`-LCD. -/
theorem isMLCD_permCode_iff (M : Matrix (Fin n) (Fin n) F)
    (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)) :
    IsMLCD M (permCode C π) ↔
      IsMLCD (π.permMatrix F * M * (π.permMatrix F)ᵀ) C := by
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  have hGP := generatedBy_mul_permMatrix hG π
  have hliP := linearIndependent_row_mul_permMatrix hli π
  rw [isMLCD_iff_isUnit_gram hGP hliP M,
    isMLCD_iff_isUnit_gram hG hli (π.permMatrix F * M * (π.permMatrix F)ᵀ)]
  have hgram :
      (G * π.permMatrix F) * M * (G * π.permMatrix F)ᵀ =
        G * (π.permMatrix F * M * (π.permMatrix F)ᵀ) * Gᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hgram]

/-- Orbit scalars: for `n ≥ 3` and any nonzero symmetric matrix `N` over any
field `F`, if `P_π * N * P_πᵀ = ν_π • N` (`ν_π ∈ Fˣ`) for every permutation `π`, then
`P_π * N * P_πᵀ = N` for all `π`. -/
theorem permMatrix_mul_transpose_eq_self_of_exists_smul (hn : 3 ≤ n)
    {N : Matrix (Fin n) (Fin n) F} (hN_symm : Nᵀ = N) (hN_ne : N ≠ 0)
    (hex : ∀ π : Equiv.Perm (Fin n),
      ∃ ν : Fˣ, π.permMatrix F * N * (π.permMatrix F)ᵀ = (ν : F) • N) :
    ∀ π : Equiv.Perm (Fin n), π.permMatrix F * N * (π.permMatrix F)ᵀ = N := by
  have hsmul_inj : ∀ {c₁ c₂ : F}, c₁ • N = c₂ • N → c₁ = c₂ := by
    intro c₁ c₂ hc
    by_contra hne
    have hsub : (c₁ - c₂) • N = 0 := by rw [sub_smul, hc, sub_self]
    exact hN_ne ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
  choose nu hnu using hex
  let lam : Equiv.Perm (Fin n) → F := fun π => (nu π : F)
  have hlam : ∀ π : Equiv.Perm (Fin n), π.permMatrix F * N * (π.permMatrix F)ᵀ = lam π • N :=
    hnu
  have hlam_one : lam 1 = 1 := hsmul_inj (by simpa using (hlam 1).symm)
  have hlam_mul : ∀ σ τ : Equiv.Perm (Fin n), lam (σ * τ) = lam σ * lam τ := fun σ τ =>
    hsmul_inj <| by
      calc
        lam (σ * τ) • N = (σ * τ).permMatrix F * N * ((σ * τ).permMatrix F)ᵀ := (hlam _).symm
        _ = τ.permMatrix F * (σ.permMatrix F * N * (σ.permMatrix F)ᵀ) * (τ.permMatrix F)ᵀ := by
            rw [permMatrix_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = τ.permMatrix F * (lam σ • N) * (τ.permMatrix F)ᵀ := by rw [hlam σ]
        _ = lam σ • (τ.permMatrix F * N * (τ.permMatrix F)ᵀ) := by simp
        _ = (lam σ * lam τ) • N := by rw [hlam τ, smul_smul]
  have hlam_swap : ∀ i j : Fin n, lam (Equiv.swap i j) = 1 := by
    intro i₀ j₀
    by_cases hij₀ : i₀ = j₀
    · subst hij₀; rw [Equiv.swap_self]; exact hlam_one
    have hsq : lam (Equiv.swap i₀ j₀) * lam (Equiv.swap i₀ j₀) = 1 := by
      rw [← hlam_mul, Equiv.swap_mul_self, hlam_one]
    rcases mul_self_eq_one_iff.mp hsq with h1 | hneg1
    · exact h1
    · by_cases h2 : (2 : F) = 0
      · rw [hneg1]; linear_combination -h2
      · exfalso
        have hall_swap : ∀ {i j : Fin n}, i ≠ j → lam (Equiv.swap i j) = -1 := by
          intro i j hij
          obtain ⟨π, hπi, hπj⟩ := exists_perm_map_pair hij₀ hij
          have hconj : π * Equiv.swap i₀ j₀ * π⁻¹ = Equiv.swap i j := by
            ext x
            simp only [Equiv.Perm.mul_apply]
            by_cases hxi : x = i
            · subst hxi
              have hinv_i : π⁻¹ (π i₀) = i₀ := π.symm_apply_apply i₀
              rw [← hπi, hinv_i, Equiv.swap_apply_left, hπj, Equiv.swap_apply_left]
            · by_cases hxj : x = j
              · subst hxj
                have hinv_j : π⁻¹ (π j₀) = j₀ := π.symm_apply_apply j₀
                rw [← hπj, hinv_j, Equiv.swap_apply_right, hπi, Equiv.swap_apply_right]
              · have hne1 : π⁻¹ x ≠ i₀ := fun h => hxi (by rw [← hπi, ← h]; simp)
                have hne2 : π⁻¹ x ≠ j₀ := fun h => hxj (by rw [← hπj, ← h]; simp)
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hxi hxj]
                simp
          have hinv : lam π * lam π⁻¹ = 1 := by rw [← hlam_mul, mul_inv_cancel, hlam_one]
          rw [← hconj, hlam_mul, hlam_mul, hneg1]
          linear_combination -hinv
        apply hN_ne
        ext i j
        by_cases hij : i = j
        · subst hij
          let a : Fin n := ⟨0, by omega⟩
          let b : Fin n := ⟨1, by omega⟩
          let c : Fin n := ⟨2, by omega⟩
          have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
          have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
          have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
          obtain ⟨r, s, hrs, hri, hsi⟩ : ∃ r s : Fin n, r ≠ s ∧ r ≠ i ∧ s ≠ i := by
            by_cases hia : i = a
            · exact ⟨b, c, hbc, hia ▸ hab.symm, hia ▸ hac.symm⟩
            · by_cases hib : i = b
              · exact ⟨a, c, hac, hib ▸ hab, hib ▸ hbc.symm⟩
              · exact ⟨a, b, hab, Ne.symm hia, Ne.symm hib⟩
          have hent := congrArg (fun A => A i i) (hlam (Equiv.swap r s))
          rw [permMatrix_mul_transpose_apply, Equiv.swap_apply_of_ne_of_ne hri.symm hsi.symm,
            hall_swap hrs] at hent
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hent ⊢
          exact (mul_eq_zero.mp
            (show (2 : F) * N i i = 0 by linear_combination hent)).resolve_left h2
        · have hent := congrArg (fun A => A i j) (hlam (Equiv.swap i j))
          rw [permMatrix_mul_transpose_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            hall_swap hij] at hent
          have hsym_ij : N j i = N i j := by simpa using congrArg (fun A => A i j) hN_symm
          rw [hsym_ij] at hent
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hent ⊢
          exact (mul_eq_zero.mp
            (show (2 : F) * N i j = 0 by linear_combination hent)).resolve_left h2
  have hlam_all : ∀ π : Equiv.Perm (Fin n), lam π = 1 := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact hlam_one
    | swap_mul f x y _ ih => rw [hlam_mul, hlam_swap, ih, one_mul]
  exact fun π => by rw [hlam π, hlam_all π, one_smul]

/-- Helper: right-multiplying a standard basis vector `Pi.single k 1` by `π.permMatrix F` gives
`Pi.single (π k) 1`. -/
private theorem single_vecMul_permMatrix {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (Pi.single k 1 : Fin n → R) ᵥ* π.permMatrix R = Pi.single (π k) 1 := by
  ext l
  rw [vecMul_permMatrix, Function.comp_apply]
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- Helper: a 1-dimensional code `Submodule.span F {u}` (`u ≠ 0`) is `M`-LCD if and only if `u` is
`M`-anisotropic (`u ⬝ᵥ (M *ᵥ u) ≠ 0`). -/
private theorem isMLCD_span_singleton_iff {M : Matrix (Fin n) (Fin n) F}
    {u : Fin n → F} (hu : u ≠ 0) :
    IsMLCD M (Submodule.span F {u}) ↔ u ⬝ᵥ (M *ᵥ u) ≠ 0 := by
  constructor
  · intro hLCD hiso
    have huDual : u ∈ mDual M (Submodule.span F {u}) := by
      rw [mem_mDual_iff]
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_dotProduct, smul_eq_mul, hiso, mul_zero]
    exact hu (hLCD.eq_zero_of_mem_of_mem_mDual (Submodule.mem_span_singleton_self u) huDual)
  · intro haniso
    rw [isMLCD_def, Submodule.disjoint_def]
    intro x hx hxDual
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h0 := mem_mDual_iff.mp hxDual u (Submodule.mem_span_singleton_self u)
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at h0
    rw [(mul_eq_zero.mp h0).resolve_right haniso, zero_smul]

/-- Helper: permuting a 1-dimensional span `Submodule.span F {u}` by `π` yields
`Submodule.span F {u ᵥ* π.permMatrix F}`. -/
private theorem permCode_span_singleton (u : Fin n → F) (π : Equiv.Perm (Fin n)) :
    permCode (Submodule.span F {u}) π = Submodule.span F {u ᵥ* π.permMatrix F} := by
  rw [permCode_def, Submodule.map_span, Set.image_singleton]
  congr 2
  exact (vecMul_permMatrix π).symm

/-- Helper: permuting a 2-generator span `Submodule.span F {u, v}` by `π` yields
`Submodule.span F {u ᵥ* π.permMatrix F, v ᵥ* π.permMatrix F}`. -/
private theorem permCode_span_pair (u v : Fin n → F) (π : Equiv.Perm (Fin n)) :
    permCode (Submodule.span F {u, v}) π =
      Submodule.span F {u ᵥ* π.permMatrix F, v ᵥ* π.permMatrix F} := by
  rw [permCode_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
  congr 2
  · exact (vecMul_permMatrix π).symm
  · congr 1; exact (vecMul_permMatrix π).symm

/-- Helper: a 2-dimensional code `Submodule.span F {u, v}` generated by linearly independent
vectors `u, v` is `M`-LCD (for symmetric `M`) if and only if its `2 × 2` Gram determinant
`(u ⬝ᵥ M u) * (v ⬝ᵥ M v) - (u ⬝ᵥ M v)^2` is nonzero. -/
private theorem isMLCD_span_pair_iff {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M)
    {u v : Fin n → F} (hli : LinearIndependent F ![u, v]) :
    IsMLCD M (Submodule.span F {u, v}) ↔
      (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) - (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≠ 0 := by
  let G : Matrix (Fin 2) (Fin n) F := Matrix.of ![u, v]
  have hG : LinearCode.IsGeneratorMatrix (Submodule.span F {u, v}) G := by
    rw [LinearCode.isGeneratorMatrix_def]
    ext y
    rw [Matrix.mem_generatedBy_iff, Submodule.mem_span_pair]
    exact ⟨fun ⟨a, ha⟩ => ⟨a 0, a 1, ha ▸ by ext j; simp [G, Matrix.vecMul, dotProduct]⟩,
      fun ⟨a₀, a₁, ha⟩ => ⟨![a₀, a₁], ha ▸ by ext j; simp [G, Matrix.vecMul, dotProduct]⟩⟩
  have hliG : LinearIndependent F G.row := hli
  rw [isMLCD_iff_det_gram_ne_zero hG hliG M, Matrix.det_fin_two]
  have hentry : ∀ r s : Fin 2, (G * M * Gᵀ) r s = (![u, v] r) ⬝ᵥ (M *ᵥ (![u, v] s)) := fun r s => by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [dotProduct_mulVec_symm hM v u, sq]

/-- Odd-characteristic permutation invariance: over a
finite field of odd characteristic and for `n ≥ 3`, if every `1`-dimensional code is `M`-LCD iff
it is `(P_π * M * P_πᵀ)`-LCD for all permutations `π`, then `P_π * M * P_πᵀ = M` for all `π`. -/
theorem permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_one [Finite F]
    (hF : ringChar F ≠ 2) (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (hunit : IsUnit M)
    (h : ∀ (π : Equiv.Perm (Fin n)) (C : LinearCode F (Fin n)),
      Module.finrank F C = 1 →
      (IsMLCD M C ↔ IsMLCD (π.permMatrix F * M * (π.permMatrix F)ᵀ) C)) :
    ∀ π : Equiv.Perm (Fin n), π.permMatrix F * M * (π.permMatrix F)ᵀ = M := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM_ne : M ≠ 0 := by
    rintro rfl
    exact ((Matrix.isUnit_iff_isUnit_det (0 : Matrix (Fin n) (Fin n) F)).mp hunit).ne_zero
      Matrix.det_zero
  refine permMatrix_mul_transpose_eq_self_of_exists_smul hn hM hM_ne fun π => ?_
  let Mπ := π.permMatrix F * M * (π.permMatrix F)ᵀ
  have hMπ_symm : Mπᵀ = Mπ := by simp [Mπ, Matrix.transpose_mul, Matrix.mul_assoc, hM]
  have hP_unit : IsUnit (π.permMatrix F) :=
    ⟨⟨π.permMatrix F, (π.permMatrix F)ᵀ,
      permMatrix_mul_transpose_permMatrix π, transpose_permMatrix_mul_permMatrix π⟩, rfl⟩
  have hPt_unit : IsUnit (π.permMatrix F)ᵀ :=
    ⟨⟨(π.permMatrix F)ᵀ, π.permMatrix F,
      transpose_permMatrix_mul_permMatrix π, permMatrix_mul_transpose_permMatrix π⟩, rfl⟩
  have hzero : ∀ x : Fin n → F, x ⬝ᵥ (M *ᵥ x) = 0 ↔ x ⬝ᵥ (Mπ *ᵥ x) = 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hdim : Module.finrank F (Submodule.span F {x}) = 1 := finrank_span_singleton hx
      rw [← not_iff_not]
      change x ⬝ᵥ (M *ᵥ x) ≠ 0 ↔ x ⬝ᵥ (Mπ *ᵥ x) ≠ 0
      rw [← isMLCD_span_singleton_iff hx, ← isMLCD_span_singleton_iff hx]
      exact h π (Submodule.span F {x}) hdim
  exact exists_smul_eq_of_quadForm_eq_zero_iff hF hn hM hunit hMπ_symm
    ((hP_unit.mul hunit).mul hPt_unit) hzero

/-- Characterization of valid projector reductions in odd characteristic: over a finite field of
odd characteristic and for `n ≥ 3`, a symmetric invertible structure matrix `M` defines a valid
projector reduction if and only if `M = aI + bJ` with `a ≠ 0` and `a + nb ≠ 0`. -/
theorem isValidProjectorReduction_iff_odd [Finite F] (hF : ringChar F ≠ 2) (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    IsValidProjectorReduction M ↔
      ∃ a b : F, a ≠ 0 ∧ a + (n : F) * b ≠ 0 ∧ M = affineAllOnes a b := by
  constructor
  · intro hvalid
    have hiff : ∀ (π : Equiv.Perm (Fin n)) (C : LinearCode F (Fin n)),
        Module.finrank F C = 1 →
        (IsMLCD M C ↔ IsMLCD (π.permMatrix F * M * (π.permMatrix F)ᵀ) C) := fun π C _ => by
      rw [← isMLCD_permCode_iff]
      refine ⟨fun h => hvalid.1 C π h, fun h => ?_⟩
      have h' := hvalid.1 (permCode C π) π⁻¹ h
      rwa [permCode_mul, inv_mul_cancel, permCode_one] at h'
    have hinv := permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_one hF hn hM hunit hiff
    obtain ⟨a, b, rfl⟩ := (mul_permMatrix_transpose_eq_iff_exists_affineAllOnes M).mp hinv
    obtain ⟨ha, hanb⟩ := (isUnit_affineAllOnes_iff (by omega) a b).mp hunit
    exact ⟨a, b, ha, hanb, rfl⟩
  · rintro ⟨a, b, -, -, rfl⟩
    exact isValidProjectorReduction_affineAllOnes a b

/-- Helper for characteristic `2`: if all off-diagonal entries of a symmetric matrix `N` agree on
every row (`∀ i j k` pairwise distinct, `N i j = N i k`) and all diagonal entries equal `d`, then
`N = affineAllOnes (d - b) b` for some `b : F`. -/
private theorem eq_affineAllOnes_of_const_offDiag (hn : 3 ≤ n)
    {N : Matrix (Fin n) (Fin n) F} (hN : Nᵀ = N) (d : F) (hdiag : ∀ i : Fin n, N i i = d)
    (hoff : ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k → N i j = N i k) :
    ∃ a b : F, N = affineAllOnes a b := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by simp [idx0, idx1, Fin.ext_iff]
  let b : F := N idx0 idx1
  have hsym : ∀ r s : Fin n, N r s = N s r := fun r s => by simpa using congrArg (fun A => A s r) hN
  refine ⟨d - b, b, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · have hij_eq : N i j = b := by
      by_cases hi0 : i = idx0
      · subst hi0
        by_cases hj1 : j = idx1
        · subst hj1; rfl
        · exact (hoff h01 hij (Ne.symm hj1)).symm
      · by_cases hj0 : j = idx0
        · subst hj0; rw [hsym i idx0]
          by_cases hi1 : i = idx1
          · subst hi1; rfl
          · exact (hoff h01 (Ne.symm hi0) (Ne.symm hi1)).symm
        · rw [hoff hij hi0 hj0, hsym i idx0]
          by_cases hi1 : i = idx1
          · subst hi1; rfl
          · exact (hoff h01 (Ne.symm hi0) (Ne.symm hi1)).symm
    simp [hij, hij_eq]

/-- Helper: standard basis bilinear pairing `(Pi.single i 1) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j`. -/
private theorem single_dotProduct_mulVec_single (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (Pi.single i 1 : Fin n → F) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  simp

/-- Helper: a singleton-spanned subspace has dimension at most `1`. -/
private theorem finrank_span_singleton_le_one (u : Fin n → F) :
    Module.finrank F (Submodule.span F {u}) ≤ 1 := by
  by_cases hu : u = 0
  · subst hu; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hu]

/-- Helper: a two-vector-spanned subspace has dimension at most `2`. -/
private theorem finrank_span_pair_le_two (u v : Fin n → F) :
    Module.finrank F (Submodule.span F {u, v}) ≤ 2 := by
  have hspan : Submodule.span F {u, v} = Submodule.span F {u} ⊔ Submodule.span F {v} := by
    rw [Set.insert_eq, Submodule.span_union]
  rw [hspan]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F {u}) (Submodule.span F {v})
  have hu := finrank_span_singleton_le_one u
  have hv := finrank_span_singleton_le_one v
  omega

/-- Characteristic-`2` branch of the characterization: over a finite field of characteristic `2`
and for `n ≥ 3`, if `IsMLCD M` is closed under coordinate permutations on codes of dimension `≤ 2`
for a symmetric invertible matrix `M`, then `M = affineAllOnes a b` for some `a, b : F`. -/
private theorem exists_affineAllOnes_of_perm_closed_char_two [Finite F]
    (h2 : (2 : F) = 0) (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (hunit : IsUnit M)
    (hperm : ∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
      Module.finrank F C ≤ 2 → IsMLCD M C → IsMLCD M (permCode C π)) :
    ∃ a b : F, M = affineAllOnes a b := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsymM : ∀ r s : Fin n, M r s = M s r := fun r s => by
    simpa using congrArg (fun A => A s r) hM
  have hli_eval : ∀ {u v : Fin n → F} {i j : Fin n},
      u i = 1 → v i = 0 → v j = 1 → LinearIndependent F ![u, v] := by
    intro u v i j hui hvi hvj
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hi := congrFun hg i; have hj := congrFun hg j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      hui, hvi, hvj, mul_one, mul_zero, add_zero] at hi hj
    rw [hi, zero_mul, zero_add] at hj
    fin_cases r <;> assumption
  have hli_pair_single : ∀ {i j : Fin n}, i ≠ j →
      LinearIndependent F ![(Pi.single i 1 : Fin n → F), (Pi.single j 1 : Fin n → F)] :=
    fun {i j} hij => hli_eval (i := i) (j := j) (by simp) (by simp [hij]) (by simp)
  by_cases hdiag0 : ∀ i : Fin n, M i i = 0
  · -- Case 1: zero diagonal `∀ i, M i i = 0`
    have hex_off : ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ M i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hM0 : M = 0 := Matrix.ext fun i j =>
        if hij : i = j then hij ▸ hdiag0 i else hall i j hij
      exact ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero (by rw [hM0, Matrix.det_zero])
    obtain ⟨i₀, j₀, hij₀, hm₀⟩ := hex_off
    have hoff_ne : ∀ {i j : Fin n}, i ≠ j → M i j ≠ 0 := by
      intro i j hij
      obtain ⟨π, hπi, hπj⟩ := exists_perm_map_pair hij₀ hij
      have h₀ : IsMLCD M (Submodule.span F {Pi.single i₀ 1, Pi.single j₀ 1}) := by
        rw [isMLCD_span_pair_iff hM (hli_pair_single hij₀)]
        simp [hdiag0, hm₀]
      have h₁ := hperm _ π (finrank_span_pair_le_two _ _) h₀
      rw [permCode_span_pair, single_vecMul_permMatrix, single_vecMul_permMatrix, hπi, hπj,
        isMLCD_span_pair_iff hM (hli_pair_single hij)] at h₁
      simpa [single_dotProduct_mulVec_single, hdiag0] using h₁
    refine eq_affineAllOnes_of_const_offDiag hn hM 0 hdiag0 ?_
    intro i j k hij hik hjk
    let t : F := -M i j / M k j
    let u : Fin n → F := Pi.single i 1 + t • Pi.single k 1
    let v : Fin n → F := Pi.single j 1
    have hli_uv : LinearIndependent F ![u, v] :=
      hli_eval (i := i) (j := j) (by simp [u, hik]) (by simp [v, hij]) (by simp [v])
    have hnot_uv : ¬ IsMLCD M (Submodule.span F {u, v}) := by
      rw [isMLCD_span_pair_iff hM hli_uv]
      have hvv : v ⬝ᵥ (M *ᵥ v) = 0 := by
        simpa [v, single_dotProduct_mulVec_single] using hdiag0 j
      have huv : u ⬝ᵥ (M *ᵥ v) = 0 := by
        have hmkj : M k j ≠ 0 := hoff_ne hjk.symm
        simp only [u, v, add_dotProduct, smul_dotProduct, single_dotProduct_mulVec_single,
          smul_eq_mul, t]
        field_simp; ring
      simp [hvv, huv]
    let u' : Fin n → F := Pi.single i 1 + t • Pi.single j 1
    let v' : Fin n → F := Pi.single k 1
    have hperm_uv : permCode (Submodule.span F {u', v'}) (Equiv.swap j k) =
        Submodule.span F {u, v} := by
      rw [permCode_span_pair]
      congr 2
      · dsimp only [u', u]
        rw [Matrix.add_vecMul, Matrix.smul_vecMul, single_vecMul_permMatrix,
          single_vecMul_permMatrix, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]
      · congr 1
        dsimp only [v', v]
        rw [single_vecMul_permMatrix, Equiv.swap_apply_right]
    have hnot_u'v' : ¬ IsMLCD M (Submodule.span F {u', v'}) := fun h =>
      hnot_uv (hperm_uv ▸ hperm _ (Equiv.swap j k) (finrank_span_pair_le_two _ _) h)
    have hli_u'v' : LinearIndependent F ![u', v'] :=
      hli_eval (i := i) (j := k) (by simp [u', hij]) (by simp [v', hik]) (by simp [v'])
    rw [isMLCD_span_pair_iff hM hli_u'v', not_not] at hnot_u'v'
    have hv'v' : v' ⬝ᵥ (M *ᵥ v') = 0 := by
      simpa [v', single_dotProduct_mulVec_single] using hdiag0 k
    rw [hv'v', mul_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hnot_u'v'
    have hu'v' : M i k + t * M j k = 0 := by
      simpa [u', v', add_dotProduct, smul_dotProduct, single_dotProduct_mulVec_single]
        using hnot_u'v'
    have hmkj : M k j ≠ 0 := hoff_ne hjk.symm
    dsimp only [t] at hu'v'
    rw [hsymM j k] at hu'v'
    field_simp at hu'v'
    exact sub_eq_zero.mp (by linear_combination -hu'v')
  · -- Case 2: nonzero constant diagonal `∀ i, M i i = d ≠ 0`
    push Not at hdiag0
    obtain ⟨i₀, hdi₀⟩ := hdiag0
    have hsingle_ne : ∀ r : Fin n, (Pi.single r 1 : Fin n → F) ≠ 0 :=
      fun r h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h r)
    have hdiag_ne : ∀ i : Fin n, M i i ≠ 0 := by
      intro i
      have h₀ : IsMLCD M (Submodule.span F {Pi.single i₀ 1}) := by
        rw [isMLCD_span_singleton_iff (hsingle_ne i₀)]
        simpa [single_dotProduct_mulVec_single] using hdi₀
      have h₁ := hperm _ (Equiv.swap i₀ i)
        (Nat.le_trans (finrank_span_singleton_le_one _) (by decide)) h₀
      rw [permCode_span_singleton, single_vecMul_permMatrix, Equiv.swap_apply_left,
        isMLCD_span_singleton_iff (hsingle_ne i)] at h₁
      simpa [single_dotProduct_mulVec_single] using h₁
    have hsq_surj : Function.Surjective (fun s : F => s ^ 2) :=
      Finite.injective_iff_surjective.mp fun x y hxy =>
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hxy + (y ^ 2 - x * y) * h2))
    have hdiag_const : ∀ i j : Fin n, M i i = M j j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      obtain ⟨s, hs⟩ := hsq_surj (M i i / M j j)
      dsimp only at hs
      have hs_mul : s ^ 2 * M j j = M i i := by rw [hs, div_mul_cancel₀ _ (hdiag_ne j)]
      let u : Fin n → F := Pi.single i 1 + s • Pi.single j 1
      have hu0 : u ≠ 0 :=
        fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [u, hij] using congrFun h i)
      have hu_iso : u ⬝ᵥ (M *ᵥ u) = 0 := by
        have hq := quadForm_add_smul hM (Pi.single i 1) (Pi.single j 1) s
        simp only [single_dotProduct_mulVec_single] at hq
        rw [hq, hs_mul]
        linear_combination (M i i + s * M i j) * h2
      have hnot_u : ¬ IsMLCD M (Submodule.span F {u}) := by
        rw [isMLCD_span_singleton_iff hu0, not_not]; exact hu_iso
      let u' : Fin n → F := Pi.single j 1 + s • Pi.single i 1
      have hu'0 : u' ≠ 0 :=
        fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [u', Ne.symm hij] using congrFun h j)
      have hperm_u : permCode (Submodule.span F {u'}) (Equiv.swap i j) =
          Submodule.span F {u} := by
        rw [permCode_span_singleton]
        congr 2
        dsimp only [u', u]
        rw [Matrix.add_vecMul, Matrix.smul_vecMul, single_vecMul_permMatrix,
          single_vecMul_permMatrix, Equiv.swap_apply_right, Equiv.swap_apply_left]
      have hnot_u' : ¬ IsMLCD M (Submodule.span F {u'}) := fun h =>
        hnot_u (hperm_u ▸ hperm _ (Equiv.swap i j)
          (Nat.le_trans (finrank_span_singleton_le_one _) (by decide)) h)
      rw [isMLCD_span_singleton_iff hu'0, not_not] at hnot_u'
      have hq' := quadForm_add_smul hM (Pi.single j 1) (Pi.single i 1) s
      simp only [single_dotProduct_mulVec_single] at hq'
      have hs4 : (1 + s ^ 4) * M j j = 0 := by
        linear_combination hnot_u' - hq' - s * M j i * h2 + s ^ 2 * hs_mul
      have h1s4 : 1 + s ^ 4 = 0 := (mul_eq_zero.mp hs4).resolve_right (hdiag_ne j)
      have hs1_pow : ((s - 1) ^ 2) ^ 2 = 0 := by
        linear_combination h1s4 + (-2 * s ^ 3 + 3 * s ^ 2 - 2 * s) * h2
      have hs1 : s = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hs1_pow))
      rw [← hs_mul, hs1, one_pow, one_mul]
    -- Normalize diagonal to `1` via `N := d⁻¹ • M`
    let idx0 : Fin n := ⟨0, by omega⟩
    let d : F := M idx0 idx0
    have hd : d ≠ 0 := hdiag_ne idx0
    let N : Matrix (Fin n) (Fin n) F := d⁻¹ • M
    have hN_symm : Nᵀ = N := by simp [N, hM]
    have hsymN : ∀ r s : Fin n, N r s = N s r := fun r s => by
      simpa using congrArg (fun A => A s r) hN_symm
    have hN_diag : ∀ i : Fin n, N i i = 1 := fun i => by
      simp only [N, Matrix.smul_apply, smul_eq_mul, hdiag_const i idx0]
      exact inv_mul_cancel₀ hd
    have hN_unit : IsUnit N := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero n (inv_ne_zero hd))
        ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero)
    have hisMLCD_N : ∀ C : LinearCode F (Fin n), IsMLCD N C ↔ IsMLCD M C := fun C => by
      have hmDual_eq : mDual N C = mDual M C := by
        ext y
        simp [mem_mDual_iff, N, Matrix.smul_mulVec, dotProduct_smul, inv_ne_zero hd]
      rw [isMLCD_def, isMLCD_def, hmDual_eq]
    have hpermN : ∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
        Module.finrank F C ≤ 2 → IsMLCD N C → IsMLCD N (permCode C π) :=
      fun C π hfin hC => (hisMLCD_N _).mpr (hperm C π hfin ((hisMLCD_N C).mp hC))
    suffices hN_aff : ∃ a' b' : F, N = affineAllOnes a' b' by
      obtain ⟨a', b', hN_eq⟩ := hN_aff
      refine ⟨d * a', d * b', ?_⟩
      calc
        M = d • N := by simp [N, smul_smul, mul_inv_cancel₀ hd]
        _ = d • affineAllOnes a' b' := by rw [hN_eq]
        _ = affineAllOnes (d * a') (d * b') := by simp [affineAllOnes_def, smul_add, smul_smul]
    have hoff_ne_one : ∀ {i j : Fin n}, i ≠ j → N i j ≠ 1 := by
      intro i₁ j₁ hij₁ h1
      have hall1 : ∀ {i j : Fin n}, i ≠ j → N i j = 1 := by
        intro i j hij
        obtain ⟨π, hπi, hπj⟩ := exists_perm_map_pair hij₁ hij
        have hnot₁ : ¬ IsMLCD N (Submodule.span F {Pi.single i₁ 1, Pi.single j₁ 1}) := by
          rw [isMLCD_span_pair_iff hN_symm (hli_pair_single hij₁), not_not]
          simp [hN_diag, h1]
        have hnot : ¬ IsMLCD N (Submodule.span F {Pi.single i 1, Pi.single j 1}) := by
          intro h
          have h' := hpermN _ π⁻¹ (finrank_span_pair_le_two _ _) h
          have hi' : π⁻¹ i = i₁ := by rw [← hπi, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          have hj' : π⁻¹ j = j₁ := by rw [← hπj, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          rw [permCode_span_pair, single_vecMul_permMatrix, single_vecMul_permMatrix,
            hi', hj'] at h'
          exact hnot₁ h'
        rw [isMLCD_span_pair_iff hN_symm (hli_pair_single hij), not_not] at hnot
        simp only [single_dotProduct_mulVec_single, hN_diag, mul_one] at hnot
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination -hnot + (-N i j + 1) * h2))
      have hN_ones : N = affineAllOnes 0 1 := Matrix.ext fun i j => by
        by_cases hij : i = j
        · subst hij; simp [hN_diag i]
        · simp [hij, hall1 hij]
      rw [hN_ones] at hN_unit
      exact ((isUnit_affineAllOnes_iff (by omega) 0 1).mp hN_unit).1 rfl
    have htriple_lcd : ∀ {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : F),
        IsMLCD N (Submodule.span F
          {Pi.single i 1 + Pi.single k 1, Pi.single j 1 + t • Pi.single k 1}) ↔
          (N i j + N j k) + t * (N i k + 1) ≠ 0 := by
      intro i j k hij hik hjk t
      let u := (Pi.single i 1 : Fin n → F) + Pi.single k 1
      let v := (Pi.single j 1 : Fin n → F) + t • Pi.single k 1
      have hli : LinearIndependent F ![u, v] :=
        hli_eval (i := i) (j := j) (by simp [u, hik]) (by simp [v, hij, hik]) (by simp [v, hjk])
      rw [isMLCD_span_pair_iff hN_symm hli]
      have huu : u ⬝ᵥ (N *ᵥ u) = 0 := by
        have hq := quadForm_add_smul hN_symm (Pi.single i 1) (Pi.single k 1) 1
        simp only [one_smul, single_dotProduct_mulVec_single, hN_diag] at hq
        rw [show u = Pi.single i 1 + Pi.single k 1 from rfl, hq]
        linear_combination (1 + N i k) * h2
      have huv : u ⬝ᵥ (N *ᵥ v) = (N i j + N j k) + t * (N i k + 1) := by
        simp only [u, v, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_smul, single_dotProduct_mulVec_single, smul_eq_mul, hN_diag, hsymN k j]
      rw [huu, zero_mul, zero_sub, neg_ne_zero, pow_ne_zero_iff (by decide : 2 ≠ 0), huv]
    have htriple_prod : ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k →
        (N i k - N j k) * (N i j + N i k + N j k + 1) = 0 := by
      intro i j k hij hik hjk
      have hnik1 : N i k + 1 ≠ 0 := fun h0 => hoff_ne_one hik (by linear_combination h0 - h2)
      let t₀ : F := -(N i j + N j k) / (N i k + 1)
      have hnot₁ : ¬ IsMLCD N (Submodule.span F
          {Pi.single i 1 + Pi.single k 1, Pi.single j 1 + t₀ • Pi.single k 1}) := by
        rw [htriple_lcd hij hik hjk t₀, not_not]; dsimp only [t₀]; field_simp; ring
      have hperm_eq : permCode (Submodule.span F
          {Pi.single j 1 + Pi.single k 1, Pi.single i 1 + t₀ • Pi.single k 1})
          (Equiv.swap i j) = Submodule.span F
            {Pi.single i 1 + Pi.single k 1, Pi.single j 1 + t₀ • Pi.single k 1} := by
        rw [permCode_span_pair]
        congr 2
        · rw [Matrix.add_vecMul, single_vecMul_permMatrix, single_vecMul_permMatrix,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
        · congr 1
          rw [Matrix.add_vecMul, Matrix.smul_vecMul, single_vecMul_permMatrix,
            single_vecMul_permMatrix, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      have hnot₂ : ¬ IsMLCD N (Submodule.span F
          {Pi.single j 1 + Pi.single k 1, Pi.single i 1 + t₀ • Pi.single k 1}) := fun h =>
        hnot₁ (hperm_eq ▸ hpermN _ (Equiv.swap i j) (finrank_span_pair_le_two _ _) h)
      rw [htriple_lcd hij.symm hjk hik t₀, not_not, hsymN j i] at hnot₂
      dsimp only [t₀] at hnot₂; field_simp at hnot₂; linear_combination hnot₂
    by_cases hall_nz : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        N i j + N i k + N j k + 1 ≠ 0
    · refine eq_affineAllOnes_of_const_offDiag hn hN_symm 1 hN_diag ?_
      intro i j k hij hik hjk
      have hprod := htriple_prod hjk hij.symm hik.symm
      rw [hsymN j i, hsymN k i,
        show N j k + N i j + N i k + 1 = N i j + N i k + N j k + 1 by ring] at hprod
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (hall_nz i j k hij hik hjk))
    · exfalso
      push Not at hall_nz
      obtain ⟨i₀, j₀, k₀, hij₀, hik₀, hjk₀, hsum₀⟩ := hall_nz
      have hall_zero : ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k →
          N i j + N i k + N j k + 1 = 0 := by
        intro i j k hij hik hjk
        obtain ⟨π, hπi, hπj, hπk⟩ := exists_perm_map_triple hij₀ hik₀ hjk₀ hij hik hjk
        have hnot₀ : ¬ IsMLCD N (Submodule.span F
            {Pi.single i₀ 1 + Pi.single k₀ 1, Pi.single j₀ 1 + (1 : F) • Pi.single k₀ 1}) := by
          rw [htriple_lcd hij₀ hik₀ hjk₀ 1, not_not]; linear_combination hsum₀
        have hnot : ¬ IsMLCD N (Submodule.span F
            {Pi.single i 1 + Pi.single k 1, Pi.single j 1 + (1 : F) • Pi.single k 1}) := by
          intro h
          have h' := hpermN _ π⁻¹ (finrank_span_pair_le_two _ _) h
          have hi' : π⁻¹ i = i₀ := by rw [← hπi, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          have hj' : π⁻¹ j = j₀ := by rw [← hπj, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          have hk' : π⁻¹ k = k₀ := by rw [← hπk, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          rw [permCode_span_pair, Matrix.add_vecMul, Matrix.add_vecMul, Matrix.smul_vecMul,
            single_vecMul_permMatrix, single_vecMul_permMatrix, single_vecMul_permMatrix,
            hi', hj', hk'] at h'
          exact hnot₀ h'
        rw [htriple_lcd hij hik hjk 1, not_not] at hnot
        linear_combination hnot
      let c : Fin n → F := fun r => 1 + N idx0 r
      have hN_rank2 : ∀ r s : Fin n, N r s = 1 + c r + c s := by
        intro r s
        by_cases hrs : r = s
        · subst hrs; rw [hN_diag r]; linear_combination -(c r) * h2
        · by_cases hr0 : r = idx0
          · subst hr0; dsimp only [c]; rw [hN_diag idx0]; linear_combination -2 * h2
          · by_cases hs0 : s = idx0
            · subst hs0; dsimp only [c]; rw [hN_diag idx0, hsymN r idx0]; linear_combination -2 * h2
            · have hz := hall_zero (Ne.symm hr0) (Ne.symm hs0) hrs
              dsimp only [c]; linear_combination -hz + (N r s - 1) * h2
      let A : Matrix (Fin 2) (Fin n) F := Matrix.of fun a s => if a = 0 then 1 else c s
      have hdim_dom : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
      have hle_range : Module.finrank F (LinearMap.range A.mulVecLin) ≤ 2 := by
        simpa using Submodule.finrank_le (LinearMap.range A.mulVecLin)
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hker_pos : 0 < Module.finrank F (LinearMap.ker A.mulVecLin) := by omega
      have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_ker
      have hv0 : ∑ s : Fin n, v s = 0 := by
        simpa [A, Matrix.mulVec, dotProduct] using congrFun hv_ker 0
      have hv1 : ∑ s : Fin n, c s * v s = 0 := by
        simpa [A, Matrix.mulVec, dotProduct] using congrFun hv_ker 1
      have hNv : N *ᵥ v = 0 := by
        ext r
        calc
          (N *ᵥ v) r = ∑ s : Fin n, (1 + c r + c s) * v s := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun s _ => by rw [hN_rank2 r s]
          _ = (1 + c r) * (∑ s : Fin n, v s) + ∑ s : Fin n, c s * v s := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ => by ring
          _ = 0 := by rw [hv0, hv1, mul_zero, add_zero]
      exact hv_ne ((Matrix.mulVec_injective_iff_isUnit.mpr hN_unit)
        (hNv.trans (Matrix.mulVec_zero N).symm))

/-- Even-characteristic permutation invariance: over a finite field of
characteristic `2` and for `n ≥ 3`, if every code of dimension at most `2` is `M`-LCD iff it is
`(P_π * M * P_πᵀ)`-LCD for all permutations `π`, then `P_π * M * P_πᵀ = M` for all `π`. -/
theorem permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_le_two [Finite F]
    (h2 : (2 : F) = 0) (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (hunit : IsUnit M)
    (h : ∀ (π : Equiv.Perm (Fin n)) (C : LinearCode F (Fin n)),
      Module.finrank F C ≤ 2 →
      (IsMLCD M C ↔ IsMLCD (π.permMatrix F * M * (π.permMatrix F)ᵀ) C)) :
    ∀ π : Equiv.Perm (Fin n), π.permMatrix F * M * (π.permMatrix F)ᵀ = M := by
  have hperm : ∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
      Module.finrank F C ≤ 2 → IsMLCD M C → IsMLCD M (permCode C π) := by
    intro C π hfin hC
    rw [isMLCD_permCode_iff]
    exact (h π C hfin).mp hC
  obtain ⟨a, b, rfl⟩ := exists_affineAllOnes_of_perm_closed_char_two h2 hn hM hunit hperm
  exact fun π => permMatrix_mul_affineAllOnes_mul_transpose a b π

private theorem permMatrix_mul_transpose_eq_self_of_perm_closed [Finite F] (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    (hperm : ∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
      IsMLCD M C → IsMLCD M (permCode C π)) :
    ∀ π : Equiv.Perm (Fin n), π.permMatrix F * M * (π.permMatrix F)ᵀ = M := by
  have hiff : ∀ (π : Equiv.Perm (Fin n)) (C : LinearCode F (Fin n)),
      IsMLCD M C ↔ IsMLCD (π.permMatrix F * M * (π.permMatrix F)ᵀ) C := fun π C => by
    rw [← isMLCD_permCode_iff]
    refine ⟨fun h => hperm C π h, fun h => ?_⟩
    have h' := hperm (permCode C π) π⁻¹ h
    rwa [permCode_mul, inv_mul_cancel, permCode_one] at h'
  by_cases hF : ringChar F = 2
  · have h2 : (2 : F) = 0 := by exact_mod_cast (hF ▸ ringChar.Nat.cast_ringChar (R := F))
    exact permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_le_two h2 hn hM hunit
      fun π C _ => hiff π C
  · exact permMatrix_mul_transpose_eq_self_of_isMLCD_finrank_one hF hn hM hunit
      fun π C _ => hiff π C

/-- Characterization of valid projector reductions:
for `n ≥ 3` and any symmetric invertible `M`, `M` yields a valid projector reduction if and only
if `M` is permutation-invariant (`P_π * M * P_πᵀ = M` for all `π`). -/
theorem isValidProjectorReduction_iff_perm_invariant [Finite F] (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    IsValidProjectorReduction M ↔
      ∀ π : Equiv.Perm (Fin n), π.permMatrix F * M * (π.permMatrix F)ᵀ = M := by
  constructor
  · intro hvalid
    exact permMatrix_mul_transpose_eq_self_of_perm_closed hn hM hunit hvalid.1
  · intro hinv
    obtain ⟨a, b, rfl⟩ := (mul_permMatrix_transpose_eq_iff_exists_affineAllOnes M).mp hinv
    exact isValidProjectorReduction_affineAllOnes a b

/-- Unconditional characterization of valid projector reductions:
for `n ≥ 3` and any symmetric invertible matrix `M : Matrix (Fin n) (Fin n) F`, `M` yields a valid
projector reduction if and only if `M = aI + bJ` with `a ≠ 0` and `a + nb ≠ 0`. -/
theorem isValidProjectorReduction_iff [Finite F] (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    IsValidProjectorReduction M ↔
      ∃ a b : F, a ≠ 0 ∧ a + (n : F) * b ≠ 0 ∧ M = affineAllOnes a b := by
  rw [isValidProjectorReduction_iff_perm_invariant hn hM hunit,
    mul_permMatrix_transpose_eq_iff_exists_affineAllOnes]
  constructor
  · rintro ⟨a, b, rfl⟩
    obtain ⟨ha, hanb⟩ := (isUnit_affineAllOnes_iff (by omega) a b).mp hunit
    exact ⟨a, b, ha, hanb, rfl⟩
  · rintro ⟨a, b, -, -, rfl⟩
    exact ⟨a, b, rfl⟩

/-- SSA compatibility of the `M`-hull: for a symmetric invertible matrix `M`
with `n ≥ 3` over a finite field, the following are equivalent:
(a) `mHull M (permCode C π) = permCode (mHull M C) π` for all codes `C` and permutations `π`;
(b) `P_π * M * P_πᵀ = M` for all permutations `π`;
(c) `M = affineAllOnes a b` for some scalars `a, b : F`. -/
theorem tfae_sac [Finite F] (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : Mᵀ = M) (hunit : IsUnit M) :
    List.TFAE
      [∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
         mHull M (permCode C π) = permCode (mHull M C) π,
       ∀ π : Equiv.Perm (Fin n), π.permMatrix F * M * (π.permMatrix F)ᵀ = M,
       ∃ a b : F, M = affineAllOnes a b] := by
  tfae_have 1 → 2 := fun h => by
    refine permMatrix_mul_transpose_eq_self_of_perm_closed hn hM hunit fun C π hC => ?_
    rw [isMLCD_iff_mHull_eq_bot] at hC ⊢
    rw [h C π, hC, permCode_def, Submodule.map_bot]
  tfae_have 2 → 3 := (mul_permMatrix_transpose_eq_iff_exists_affineAllOnes M).mp
  tfae_have 3 → 1 := by
    rintro ⟨a, b, rfl⟩ C π
    have hinv := permMatrix_mul_affineAllOnes_mul_transpose a b π
    ext y
    rw [mem_mHull_iff, mem_permCode_iff, mem_permCode_iff]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, mem_mHull_iff.mpr ⟨hx, fun w hw => ?_⟩, rfl⟩
      have hwP : w ᵥ* π.permMatrix F ∈ permCode C π := mem_permCode_iff.mpr ⟨w, hw, rfl⟩
      have h0 := hy _ hwP
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose (π.permMatrix F) x,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv] at h0
      exact h0
    · rintro ⟨x, hx, rfl⟩
      rw [mem_mHull_iff] at hx
      refine ⟨⟨x, hx.1, rfl⟩, fun z hz => ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_permCode_iff.mp hz
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose (π.permMatrix F) x,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv]
      exact hx.2 w hw
  tfae_finish

/-- Characterization of `M`-hull permutation equivariance: `mHull M` commutes
with coordinate permutations iff `M = affineAllOnes a b` for some `a, b : F`. -/
theorem mHull_permCode_iff_exists_affineAllOnes [Finite F] (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    (∀ (C : LinearCode F (Fin n)) (π : Equiv.Perm (Fin n)),
      mHull M (permCode C π) = permCode (mHull M C) π) ↔
      ∃ a b : F, M = affineAllOnes a b :=
  (tfae_sac hn hM hunit).out 1 3

end ValidReductions

end

/-! ### Worked `[4, 2]₃` Example via `M = I + J` -/

section GIReductionExample

/-- Generator matrix `G = [[1, 1, 0, 0], [0, 1, 1, 0]]` of the ternary `[4, 2]₃` code `C`. -/
def exampleGenG : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of fun i => if i = 0 then ![1, 1, 0, 0] else ![0, 1, 1, 0]

/-- Definitional unfolding of `exampleGenG`. -/
theorem exampleGenG_def :
    exampleGenG = Matrix.of fun i => if i = 0 then ![1, 1, 0, 0] else ![0, 1, 1, 0] := by rfl

/-- Coordinate transposition `P = (0 1)` swapping the first two coordinates of `Fin 4`. -/
def examplePerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- Definitional unfolding of `examplePerm`. -/
theorem examplePerm_def : examplePerm = Equiv.swap (0 : Fin 4) 1 := by rfl

/-- Permuted generator matrix `G' = G * P = [[1, 1, 0, 0], [1, 0, 1, 0]]`. -/
def exampleGenG' : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  exampleGenG * examplePerm.permMatrix (ZMod 3)

/-- Definitional unfolding of `exampleGenG'`. -/
theorem exampleGenG'_def :
    exampleGenG' = exampleGenG * examplePerm.permMatrix (ZMod 3) := by rfl

/-- The `[4, 2]₃` linear code `C` generated by `exampleGenG`. -/
noncomputable def exampleCodeC : LinearCode (ZMod 3) (Fin 4) := exampleGenG.generatedBy

/-- Definitional unfolding of `exampleCodeC`. -/
theorem exampleCodeC_def : exampleCodeC = exampleGenG.generatedBy := by rfl

/-- The permuted `[4, 2]₃` linear code `C' = C P` generated by `exampleGenG'`. -/
noncomputable def exampleCodeC' : LinearCode (ZMod 3) (Fin 4) := exampleGenG'.generatedBy

/-- Definitional unfolding of `exampleCodeC'`. -/
theorem exampleCodeC'_def : exampleCodeC' = exampleGenG'.generatedBy := by rfl

/-- Structure matrix `M = I + J` (`affineAllOnes 1 1`) over `ZMod 3` of size `4 × 4`. -/
noncomputable def exampleMatrixM : Matrix (Fin 4) (Fin 4) (ZMod 3) := affineAllOnes 1 1

/-- Definitional unfolding of `exampleMatrixM`. -/
theorem exampleMatrixM_def : exampleMatrixM = affineAllOnes (n := 4) (1 : ZMod 3) 1 := by rfl

/-- Explicit `4 × 4` projector matrix `Π_{C, M}` over `ZMod 3`. -/
def exampleProjC : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of fun i =>
    if i = 0 then ![1, 1, 0, 0]
    else if i = 1 then ![0, 0, 0, 0]
    else if i = 2 then ![0, 1, 1, 0]
    else ![1, 2, 1, 0]

/-- Definitional unfolding of `exampleProjC`. -/
theorem exampleProjC_def :
    exampleProjC = Matrix.of fun i =>
      if i = 0 then ![1, 1, 0, 0]
      else if i = 1 then ![0, 0, 0, 0]
      else if i = 2 then ![0, 1, 1, 0]
      else ![1, 2, 1, 0] := by rfl

/-- Explicit `4 × 4` projector matrix `Π_{C', M}` over `ZMod 3`. -/
def exampleProjC' : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  Matrix.of fun i =>
    if i = 0 then ![0, 0, 0, 0]
    else if i = 1 then ![1, 1, 0, 0]
    else if i = 2 then ![1, 0, 1, 0]
    else ![2, 1, 1, 0]

/-- Definitional unfolding of `exampleProjC'`. -/
theorem exampleProjC'_def :
    exampleProjC' = Matrix.of fun i =>
      if i = 0 then ![0, 0, 0, 0]
      else if i = 1 then ![1, 1, 0, 0]
      else if i = 2 then ![1, 0, 1, 0]
      else ![2, 1, 1, 0] := by rfl

/-- Computable form of `exampleMatrixM = I + J` for finite evaluation over `ZMod 3`. -/
private theorem exampleMatrixM_eq :
    exampleMatrixM = Matrix.of fun i j : Fin 4 => if i = j then 2 else 1 := by
  ext i j
  rw [exampleMatrixM_def, affineAllOnes_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> decide

private theorem linearIndependent_exampleGenG : LinearIndependent (ZMod 3) exampleGenG.row := by
  rw [← Matrix.vecMul_injective_iff]
  decide

private theorem isGeneratorMatrix_exampleCodeC :
    exampleCodeC.IsGeneratorMatrix exampleGenG := by
  rw [LinearCode.isGeneratorMatrix_def, exampleCodeC_def]

private theorem isGeneratorMatrix_exampleCodeC' :
    exampleCodeC'.IsGeneratorMatrix exampleGenG' := by
  rw [LinearCode.isGeneratorMatrix_def, exampleCodeC'_def]

private theorem linearIndependent_exampleGenG' :
    LinearIndependent (ZMod 3) exampleGenG'.row :=
  linearIndependent_row_mul_permMatrix linearIndependent_exampleGenG examplePerm

/-- Gram matrix calculation `G * Gᵀ = !![2, 1; 1, 2]` for `exampleGenG`. -/
theorem exampleGenG_mul_transpose : exampleGenG * exampleGenGᵀ = !![2, 1; 1, 2] := by
  decide

/-- Explicit row form `[[1, 1, 0, 0], [1, 0, 1, 0]]` of `exampleGenG' = G * P`. -/
theorem exampleGenG'_eq :
    exampleGenG' = Matrix.of fun i => if i = 0 then ![1, 1, 0, 0] else ![1, 0, 1, 0] := by
  decide

/-- `exampleCodeC'` equals the coordinate-permuted code `permCode exampleCodeC examplePerm`. -/
theorem exampleCodeC'_eq_permCode : exampleCodeC' = permCode exampleCodeC examplePerm := by
  ext y
  simp only [exampleCodeC'_def, exampleCodeC_def, exampleGenG'_def, mem_permCode_iff,
    Matrix.mem_generatedBy_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a ᵥ* exampleGenG, ⟨a, rfl⟩, (Matrix.vecMul_vecMul _ _ _).trans ha⟩,
    fun ⟨_, ⟨a, rfl⟩, hy⟩ => ⟨a, (Matrix.vecMul_vecMul _ _ _).symm.trans hy⟩⟩

/-- `exampleCodeC` is not standard LCD (`det(G * Gᵀ) = 0` in `ZMod 3`). -/
theorem example_not_isLCD_C : ¬ exampleCodeC.IsLCD := by
  rw [massey_isLCD_iff_isUnit isGeneratorMatrix_exampleCodeC linearIndependent_exampleGenG,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  decide

/-- `exampleCodeC'` is not standard LCD (`det(G' * G'ᵀ) = 0` in `ZMod 3`). -/
theorem example_not_isLCD_C' : ¬ exampleCodeC'.IsLCD := by
  rw [massey_isLCD_iff_isUnit isGeneratorMatrix_exampleCodeC' linearIndependent_exampleGenG',
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  decide

/-- Explicit Euclidean hull `Hull(C) = span {![1, 2, 1, 0]}` for `exampleCodeC`. -/
theorem exampleCodeC_euclideanHull :
    exampleCodeC.euclideanHull = Submodule.span (ZMod 3) {![1, 2, 1, 0]} := by
  let x : Fin 4 → ZMod 3 := ![1, 2, 1, 0]
  have hx_gen : ![(1 : ZMod 3), 1] ᵥ* exampleGenG = x := by decide
  have hx_mem : x ∈ exampleCodeC := by
    rw [exampleCodeC_def, Matrix.mem_generatedBy_iff]
    exact ⟨![1, 1], hx_gen⟩
  have hx_orth : exampleGenG *ᵥ x = 0 := by decide
  have hx_dual : x ∈ exampleCodeC.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro w hw
    rw [exampleCodeC_def, Matrix.mem_generatedBy_iff] at hw
    obtain ⟨a, rfl⟩ := hw
    rw [← Matrix.dotProduct_mulVec, hx_orth, dotProduct_zero]
  ext v
  rw [Submodule.mem_euclideanHull, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hvC, hvD⟩
    rw [exampleCodeC_def, Matrix.mem_generatedBy_iff] at hvC
    obtain ⟨a, rfl⟩ := hvC
    have hr0 : (![(1 : ZMod 3), 0] ᵥ* exampleGenG) ∈ exampleCodeC := by
      rw [exampleCodeC_def, Matrix.mem_generatedBy_iff]
      exact ⟨![1, 0], rfl⟩
    have hdot := Submodule.mem_euclideanDual.mp hvD _ hr0
    have hr0_eq : ![(1 : ZMod 3), 0] ᵥ* exampleGenG = ![1, 1, 0, 0] := by decide
    rw [hr0_eq] at hdot
    have ha_eq : a 1 = a 0 := by
      have hsum : a 0 + (a 0 + a 1) = 0 := by
        simpa [exampleGenG, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] using hdot
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination hsum - a 0 * h3
    refine ⟨a 0, ?_⟩
    calc
      a 0 • x = a 0 • (![(1 : ZMod 3), 1] ᵥ* exampleGenG) := by rw [hx_gen]
      _ = (a 0 • ![(1 : ZMod 3), 1]) ᵥ* exampleGenG := by rw [Matrix.smul_vecMul]
      _ = a ᵥ* exampleGenG := by congr 1; ext i; fin_cases i <;> simp [ha_eq]
  · rintro ⟨c, rfl⟩
    exact ⟨Submodule.smul_mem _ c hx_mem, Submodule.smul_mem _ c hx_dual⟩

/-- Coordinate sum `(![1, 2, 1, 0], 1) = 1 ≠ 0` for the hull generator of `exampleCodeC`. -/
theorem exampleHullVec_dot_ones :
    (![1, 2, 1, 0] : Fin 4 → ZMod 3) ⬝ᵥ (1 : Fin 4 → ZMod 3) = 1 := by
  decide

/-- `exampleCodeC` is `M`-LCD for `M = I + J` (`det(G * M * Gᵀ) = 2 ≠ 0` in `ZMod 3`). -/
theorem example_isMLCD_C : IsMLCD exampleMatrixM exampleCodeC := by
  rw [isMLCD_iff_det_gram_ne_zero isGeneratorMatrix_exampleCodeC
    linearIndependent_exampleGenG exampleMatrixM, exampleMatrixM_eq]
  decide

/-- `exampleCodeC'` is `M`-LCD for `M = I + J` (`det(G' * M * G'ᵀ) = 2 ≠ 0` in `ZMod 3`). -/
theorem example_isMLCD_C' : IsMLCD exampleMatrixM exampleCodeC' := by
  rw [isMLCD_iff_det_gram_ne_zero isGeneratorMatrix_exampleCodeC'
    linearIndependent_exampleGenG' exampleMatrixM, exampleMatrixM_eq]
  decide

/-- Explicit evaluation of `Π_{C, M}` for `exampleCodeC` and `M = I + J`. -/
theorem example_codeProj_C : codeProj exampleCodeC exampleMatrixM = exampleProjC := by
  have hM : exampleMatrixMᵀ = exampleMatrixM := transpose_affineAllOnes 1 1
  rw [codeProj_eq_genProj isGeneratorMatrix_exampleCodeC linearIndependent_exampleGenG
    hM example_isMLCD_C, genProj_def, exampleMatrixM_eq]
  let M₀ : Matrix (Fin 4) (Fin 4) (ZMod 3) := Matrix.of fun i j => if i = j then 2 else 1
  have hinv : (exampleGenG * M₀ * exampleGenGᵀ)⁻¹ = exampleGenG * M₀ * exampleGenGᵀ :=
    Matrix.inv_eq_left_inv (by decide)
  change M₀ * exampleGenGᵀ * (exampleGenG * M₀ * exampleGenGᵀ)⁻¹ * exampleGenG = exampleProjC
  rw [hinv]
  decide

/-- Explicit evaluation of `Π_{C', M}` for `exampleCodeC'` and `M = I + J`. -/
theorem example_codeProj_C' : codeProj exampleCodeC' exampleMatrixM = exampleProjC' := by
  have hM : exampleMatrixMᵀ = exampleMatrixM := transpose_affineAllOnes 1 1
  rw [codeProj_eq_genProj isGeneratorMatrix_exampleCodeC' linearIndependent_exampleGenG'
    hM example_isMLCD_C', genProj_def, exampleMatrixM_eq]
  let M₀ : Matrix (Fin 4) (Fin 4) (ZMod 3) := Matrix.of fun i j => if i = j then 2 else 1
  have hinv : (exampleGenG' * M₀ * exampleGenG'ᵀ)⁻¹ = exampleGenG' * M₀ * exampleGenG'ᵀ :=
    Matrix.inv_eq_left_inv (by decide)
  change M₀ * exampleGenG'ᵀ * (exampleGenG' * M₀ * exampleGenG'ᵀ)⁻¹ * exampleGenG' = exampleProjC'
  rw [hinv]
  decide

/-- Direct conjugation identity `Pᵀ * Π_{C, M} * P = Π_{C', M}` witnessed by `examplePerm`. -/
theorem example_conj_proj :
    (examplePerm.permMatrix (ZMod 3))ᵀ * codeProj exampleCodeC exampleMatrixM *
        examplePerm.permMatrix (ZMod 3) =
      codeProj exampleCodeC' exampleMatrixM := by
  rw [example_codeProj_C, example_codeProj_C']
  decide

/-- The generalized orthogonal projectors of `exampleCodeC` and `exampleCodeC'` are isomorphic as
weighted graphs. -/
theorem example_isGraphIso_proj :
    IsGraphIso (codeProj exampleCodeC exampleMatrixM) (codeProj exampleCodeC' exampleMatrixM) := by
  rw [isGraphIso_def]
  exact ⟨examplePerm, example_conj_proj⟩

/-- `exampleCodeC` is GI-reducible via `M = I + J`. -/
theorem example_isGIReducible_C : IsGIReducible exampleCodeC := by
  rw [isGIReducible_iff_exists_isMLCD]
  exact ⟨1, 1, (isUnit_affineAllOnes_iff (by omega) 1 1).mpr (by decide), example_isMLCD_C⟩

/-- Bundled summary of the `[4, 2]₃` non-LCD example reduced via `M = I + J`: `G * Gᵀ = !![2,1;1,2]`
is singular (`C`, `C'` are not standard LCD), `Hull(C) = span {![1, 2, 1, 0]}` with coordinate sum
`1`, both codes are `M`-LCD, their projectors match the explicit `4 × 4` matrices, `P = (0 1)`
conjugates `Π_{C, M}` to `Π_{C', M}` certifying `C ≅ C'`, and `C` is GI-reducible. -/
theorem example_gi_reduction :
    exampleGenG * exampleGenGᵀ = !![2, 1; 1, 2] ∧
    exampleCodeC.euclideanHull = Submodule.span (ZMod 3) {![1, 2, 1, 0]} ∧
    (![1, 2, 1, 0] : Fin 4 → ZMod 3) ⬝ᵥ (1 : Fin 4 → ZMod 3) = 1 ∧
    ¬ exampleCodeC.IsLCD ∧ ¬ exampleCodeC'.IsLCD ∧
    IsMLCD exampleMatrixM exampleCodeC ∧ IsMLCD exampleMatrixM exampleCodeC' ∧
    codeProj exampleCodeC exampleMatrixM = exampleProjC ∧
    codeProj exampleCodeC' exampleMatrixM = exampleProjC' ∧
    IsGraphIso (codeProj exampleCodeC exampleMatrixM) (codeProj exampleCodeC' exampleMatrixM) ∧
    IsPermutationEquivalent exampleCodeC exampleCodeC' ∧ IsGIReducible exampleCodeC :=
  ⟨exampleGenG_mul_transpose, exampleCodeC_euclideanHull, exampleHullVec_dot_ones,
   example_not_isLCD_C, example_not_isLCD_C', example_isMLCD_C, example_isMLCD_C',
   example_codeProj_C, example_codeProj_C', example_isGraphIso_proj,
   (isPermutationEquivalent_iff_isGraphIso_affineAllOnes
     example_isMLCD_C example_isMLCD_C').mpr example_isGraphIso_proj,
   example_isGIReducible_C⟩

/-- Explicit verification that `exampleProjC` is the `exampleMatrixM`-orthogonal projector onto
`exampleCodeC`. -/
theorem example_isOrthProjector_C :
    IsOrthProjector exampleMatrixM exampleCodeC exampleProjC := by
  have hM : exampleMatrixMᵀ = exampleMatrixM := transpose_affineAllOnes 1 1
  rw [← example_codeProj_C, codeProj_eq_genProj isGeneratorMatrix_exampleCodeC
    linearIndependent_exampleGenG hM example_isMLCD_C]
  exact isOrthProjector_genProj isGeneratorMatrix_exampleCodeC
    linearIndependent_exampleGenG hM example_isMLCD_C

end GIReductionExample

end Papers.arxiv_2605_23120

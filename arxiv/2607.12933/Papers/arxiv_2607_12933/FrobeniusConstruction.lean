module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, Robin Simoens, "Large sets of
   mutually orthogonal quantum Latin squares", arXiv:2607.12933,
   https://arxiv.org/abs/2607.12933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.QuasiFrobenius.GeneratingCharacter
public import PaperLib.Combinatorics.LatinSquare.Quantum.Sudoku

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Frobenius Ring MOQLS Construction and Non-Commutative Slope Counterexample

This module formalizes the Frobenius-ring construction of large non-classical sets of mutually
orthogonal quantum Latin squares (MOQLS), including generating-character orthogonality, the
Frobenius permutation quantum Latin square `frobeniusQLS`, its affine-additive classicality
characterization `isClassical_frobeniusQLS_iff`, the slope squares `rightSlopeQLS` and
`leftSlopeQLS` with Fourier unitary isotopy via `frobeniusFourierUnitary`, pairwise orthogonality,
an explicit `Matrix (Fin 2) (Fin 2) (ZMod 2)` counterexample for left-slope squares, and the main
slope-family MOQLS construction theorems. All results are proved under standard Lean axioms.

## Source correspondence (`arXiv:2607.12933v2`)

- Section 2.5 (`lem:frobenius`, L239–246): `sum_generatingCharacter_leftMul_eq_zero`,
  `sum_generatingCharacter_rightMul_eq_zero`.
- Section 4 (`def:construction`, `lem:construction`, L319–338): `frobeniusQLSEntry`,
  `frobeniusQLSEntry_def`, `frobeniusQLSEntry_apply`, `inner_frobeniusQLSEntry`, `frobeniusQLS`,
  `frobeniusQLS_def`, `frobeniusQLS_apply`.
- Section 4 (`lem:classical`, L340–357): `IsAffineAdditive`, `isAffineAdditive_def`,
  `isAffineAdditive_iff`, `isAffineAdditive_sub_mul_iff`, `isClassical_frobeniusQLS_iff`.
- Section 4 (L359–360): `rightSlopeLatinSquare`, `rightSlopeQLS`, `leftSlopeLatinSquare`,
  `leftSlopeQLS`, `frobeniusFourierUnitary`, `frobeniusFourierUnitary_def`,
  `frobeniusFourierUnitary_apply_basisFun`, `isotopic_frobeniusQLS_rightSlopeQLS`,
  `isotopic_frobeniusQLS_leftSlopeQLS_of_commute`, `isotopic_frobeniusQLS_leftSlopeQLS`.
- Section 4 (`lem:orthogonal`, L362–373): `frobeniusQLS_orthogonal_rightSlopeQLS`,
  `frobeniusQLS_orthogonal_leftSlopeQLS_of_commute`, `frobeniusQLS_orthogonal_leftSlopeQLS`,
  `rightSlopeQLS_orthogonal_rightSlopeQLS`, `leftSlopeQLS_orthogonal_leftSlopeQLS`, `mat2F2Unit`,
  `mat2F2Map`, `bijective_mat2F2Map`, `not_orthogonal_frobeniusQLS_leftSlopeQLS_mat2_f2`.
- Sections 1 & 4 (`thm:construction`, L113–115, L375–377):
  `exists_moqls_of_frobenius_slopes_carrier`, `exists_moqls_of_frobenius_slopes`,
  `existsNonclassicalMOQLS_of_frobenius_slopes`, `card_le_maxNonclassicalMOQLS_of_frobenius_slopes`.

## Formalization Notes

In Section 4 of `arXiv:2607.12933v2` (L359–373), finite Frobenius rings are defined in Section 2.5
(L233–235) without commutativity, while `Φ^(m)` uses left multiplication `|m * i + j⟩`
(`leftSlopeQLS`). Over `M₂(𝔽₂)` (`Matrix (Fin 2) (Fin 2) (ZMod 2)`), `leftSlopeQLS` fails Fourier
isotopy and orthogonality (`not_orthogonal_frobeniusQLS_leftSlopeQLS_mat2_f2`). Right multiplication
`|i * m + j⟩` (`rightSlopeQLS`) repairs all Section 4 results over arbitrary finite Frobenius
rings; left multiplication holds when `m` is central (in particular under `[CommRing R]`).
-/

public section

namespace Papers.arxiv_2607_12933

/-! ### Generating character orthogonality (Section 2.5, `lem:frobenius`) -/

/-- Left-multiplication character orthogonality over a finite (possibly non-commutative) ring
`R`: if `χ : AddChar R Circle` is a generating character and `a ≠ 0`, then
`∑ x : R, (χ (a * x) : ℂ) = 0`. -/
theorem sum_generatingCharacter_leftMul_eq_zero {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) {a : R} (ha : a ≠ 0) :
    ∑ x : R, (χ (a * x) : ℂ) = 0 := hχ.sum_leftMul_eq_zero ha

/-- Right-multiplication character orthogonality over a finite (possibly non-commutative) ring
`R`: if `χ : AddChar R Circle` is a generating character and `a ≠ 0`, then
`∑ x : R, (χ (x * a) : ℂ) = 0`. -/
theorem sum_generatingCharacter_rightMul_eq_zero {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) {a : R} (ha : a ≠ 0) :
    ∑ x : R, (χ (x * a) : ℂ) = 0 := hχ.sum_rightMul_eq_zero ha

/-! ### Frobenius permutation quantum Latin squares (`def:construction`, `lem:construction`) -/

/-- Entry vector `(i, j)` of the Frobenius-ring quantum Latin square `Ψ^(f)` associated with an
additive character `χ : AddChar R Circle` and map `f : R → R`. -/
noncomputable def frobeniusQLSEntry {R : Type*} [Ring R] [Fintype R]
    (χ : AddChar R Circle) (f : R → R) (i j : R) : EuclideanSpace ℂ R :=
  ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) •
    ∑ x : R, (χ (i * f x + j * x) : ℂ) • EuclideanSpace.basisFun R ℂ x

/-- Definitional expansion of `frobeniusQLSEntry`. -/
theorem frobeniusQLSEntry_def {R : Type*} [Ring R] [Fintype R]
    (χ : AddChar R Circle) (f : R → R) (i j : R) :
    frobeniusQLSEntry χ f i j = ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) •
      ∑ x : R, (χ (i * f x + j * x) : ℂ) • EuclideanSpace.basisFun R ℂ x := by
  unfold frobeniusQLSEntry; rfl

/-- Coordinate evaluation of `frobeniusQLSEntry` at `x : R`. -/
@[simp]
theorem frobeniusQLSEntry_apply {R : Type*} [Ring R] [Fintype R]
    (χ : AddChar R Circle) (f : R → R) (i j x : R) :
    frobeniusQLSEntry χ f i j x =
      ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) * (χ (i * f x + j * x) : ℂ) := by
  classical
  rw [← EuclideanSpace.basisFun_inner R ℂ (frobeniusQLSEntry χ f i j) x,
    frobeniusQLSEntry_def, inner_smul_right, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp (EuclideanSpace.basisFun R ℂ).orthonormal x]
  simp

private lemma inv_sqrt_card_mul_self {R : Type*} [Fintype R] :
    ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) *
      ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) = ((Fintype.card R : ℂ)⁻¹) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma inv_sqrt_card_ne_zero {R : Type*} [Nonempty R] [Fintype R] :
    ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  simp [Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_ne_zero'.mpr hpos]

/-- Inner product between two `frobeniusQLSEntry` vectors over an arbitrary finite ring `R`. -/
theorem inner_frobeniusQLSEntry {R : Type*} [Ring R] [Fintype R]
    (χ : AddChar R Circle) (f : R → R) (i₁ j₁ i₂ j₂ : R) :
    inner ℂ (frobeniusQLSEntry χ f i₁ j₁) (frobeniusQLSEntry χ f i₂ j₂) =
      ((Fintype.card R : ℂ)⁻¹) * ∑ x : R, (χ ((i₂ - i₁) * f x + (j₂ - j₁) * x) : ℂ) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply, frobeniusQLSEntry_apply, frobeniusQLSEntry_apply, map_mul,
    ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv,
    ← Circle.coe_inv_eq_conj, ← χ.map_neg_eq_inv]
  have hmul : (χ (-(i₁ * f x + j₁ * x)) : ℂ) * (χ (i₂ * f x + j₂ * x) : ℂ) =
      (χ ((i₂ - i₁) * f x + (j₂ - j₁) * x) : ℂ) := by
    rw [← Circle.coe_mul, ← χ.map_add_eq_mul]
    exact congrArg (fun a : R ↦ (χ a : ℂ)) (by simp only [sub_mul]; abel)
  rw [mul_mul_mul_comm, inv_sqrt_card_mul_self, mul_comm (χ (i₂ * f x + j₂ * x) : ℂ), hmul]

private lemma frobeniusQLSEntry_row_orthonormal {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (f : R → R) (i : R) :
    Orthonormal ℂ (frobeniusQLSEntry χ f i) := by
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · have h1 : inner ℂ (frobeniusQLSEntry χ f i j) (frobeniusQLSEntry χ f i j) = 1 := by
      rw [inner_frobeniusQLSEntry]
      simp [sub_self, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    rw [inner_self_eq_norm_sq_to_K] at h1
    have hn := congrArg norm h1
    simp only [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_one] at hn
    exact (sq_eq_one_iff.mp hn).resolve_right
      (by linarith [norm_nonneg (frobeniusQLSEntry χ f i j)])
  · dsimp only; rw [inner_frobeniusQLSEntry]
    simp only [sub_self, zero_mul, zero_add,
      sum_generatingCharacter_leftMul_eq_zero hχ (sub_ne_zero.mpr hj.symm), mul_zero]

private lemma frobeniusQLSEntry_col_orthonormal {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ)
    {f : R → R} (hf : Function.Bijective f) (j : R) :
    Orthonormal ℂ (fun i ↦ frobeniusQLSEntry χ f i j) := by
  refine ⟨fun i ↦ (frobeniusQLSEntry_row_orthonormal hχ f i).1 j, fun i₁ i₂ hi ↦ ?_⟩
  dsimp only; rw [inner_frobeniusQLSEntry]
  simp only [sub_self, zero_mul, add_zero]
  rw [Fintype.sum_bijective f hf (fun x ↦ (χ ((i₂ - i₁) * f x) : ℂ))
    (fun y ↦ (χ ((i₂ - i₁) * y) : ℂ)) (fun _ ↦ rfl),
    sum_generatingCharacter_leftMul_eq_zero hχ (sub_ne_zero.mpr hi.symm), mul_zero]

/-- The Frobenius-ring quantum Latin square `Ψ^(f)` associated with a generating character `χ` of
a finite ring `R` and a bijection `f : R → R`. -/
noncomputable def frobeniusQLS {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ)
    {f : R → R} (hf : Function.Bijective f) : QuantumLatinSquareOn R where
  toFun := frobeniusQLSEntry χ f
  row_orthonormal := frobeniusQLSEntry_row_orthonormal hχ f
  col_orthonormal := frobeniusQLSEntry_col_orthonormal hχ hf

/-- Definitional unfolding of the underlying entry array of `frobeniusQLS`. -/
theorem frobeniusQLS_def {R : Type*} [Ring R] [Fintype R] {χ : AddChar R Circle}
    (hχ : Ring.IsGeneratingCharacter χ) {f : R → R} (hf : Function.Bijective f) :
    (frobeniusQLS hχ hf).toFun = frobeniusQLSEntry χ f := by unfold frobeniusQLS; rfl

/-- Entrywise evaluation of `frobeniusQLS`. -/
@[simp] theorem frobeniusQLS_apply {R : Type*} [Ring R] [Fintype R] {χ : AddChar R Circle}
    (hχ : Ring.IsGeneratingCharacter χ) {f : R → R} (hf : Function.Bijective f) (i j : R) :
    frobeniusQLS hχ hf i j = frobeniusQLSEntry χ f i j := by unfold frobeniusQLS; rfl

/-! ### Classicality characterization (`lem:classical`) -/

/-- A function `f : R → R` on an additive group `R` is affine-additive if it is the sum of an
additive endomorphism `g : R →+ R` and a constant `c : R`. -/
def IsAffineAdditive {R : Type*} [AddGroup R] (f : R → R) : Prop :=
  ∃ (g : R →+ R) (c : R), ∀ x : R, f x = g x + c

/-- Definitional equality for `IsAffineAdditive`. -/
theorem isAffineAdditive_def {R : Type*} [AddGroup R] (f : R → R) :
    IsAffineAdditive f = ∃ (g : R →+ R) (c : R), ∀ x : R, f x = g x + c := by
  unfold IsAffineAdditive; rfl

/-- Equivalence unfolding `IsAffineAdditive`. -/
@[simp] theorem isAffineAdditive_iff {R : Type*} [AddGroup R] {f : R → R} :
    IsAffineAdditive f ↔ ∃ (g : R →+ R) (c : R), ∀ x : R, f x = g x + c := by
  unfold IsAffineAdditive; rfl

/-- Subtracting a left-multiplication linear term `m * x` preserves and reflects
`IsAffineAdditive`. -/
theorem isAffineAdditive_sub_mul_iff {R : Type*} [Ring R] (f : R → R) (m : R) :
    IsAffineAdditive (fun x ↦ f x - m * x) ↔ IsAffineAdditive f := by
  constructor
  · rintro ⟨g, c, hgc⟩
    refine ⟨g + AddMonoidHom.mulLeft m, c, fun x ↦ ?_⟩
    have hx := hgc x; dsimp only at hx; rw [sub_eq_iff_eq_add] at hx
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulLeft]; rw [hx]; abel
  · rintro ⟨g, c, hgc⟩
    refine ⟨g - AddMonoidHom.mulLeft m, c, fun x ↦ ?_⟩
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_mulLeft]; rw [hgc x]; abel

private lemma isClassical_frobeniusQLS_of_zero_iff {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ)
    {f : R → R} (hf : Function.Bijective f) (hf0 : f 0 = 0) :
    (frobeniusQLS hχ hf).IsClassical ↔ IsAffineAdditive f := by
  constructor
  · intro hC
    have hmem := (QuantumLatinSquareOn.isClassical_iff_forall_mem_row (0 : R)).mp hC
    have hchar : ∀ i : R, ∃ j : R, ∀ x : R, χ (i * f x) = χ (j * x) := fun i ↦ by
      obtain ⟨j, c, hij⟩ := hmem i 0
      have hratio : ∀ x : R, (χ (i * f x) : ℂ) = (c : ℂ) * (χ (j * x) : ℂ) := fun x ↦ by
        apply mul_left_cancel₀ (inv_sqrt_card_ne_zero (R := R))
        simpa [frobeniusQLS_apply, frobeniusQLSEntry_apply, PiLp.smul_apply, smul_eq_mul,
          mul_left_comm] using congrArg (fun v : EuclideanSpace ℂ R ↦ v x) hij
      have hc1 : (c : ℂ) = 1 := by simpa [hf0] using (hratio 0).symm
      exact ⟨j, fun x ↦ Circle.coe_inj.mp (by rw [hratio x, hc1, one_mul])⟩
    have hadd : ∀ x y : R, f (x + y) = f x + f y := fun x y ↦ by
      have hker : ∀ i : R, χ (i * (f (x + y) - f x - f y)) = 1 := fun i ↦ by
        obtain ⟨j, hj⟩ := hchar i
        have hmul : χ (i * f (x + y)) = χ (i * (f x + f y)) := by
          rw [hj (x + y), mul_add, χ.map_add_eq_mul, ← hj x, ← hj y, mul_add, χ.map_add_eq_mul]
        have hdiff : i * (f (x + y) - f x - f y) = i * f (x + y) - i * (f x + f y) := by
          simp only [mul_sub, mul_add]; abel
        rw [hdiff, χ.map_sub_eq_div, hmul, div_self']
      have h0 := hχ.eq_zero_of_forall_left_mul_eq_one hker
      rw [sub_sub] at h0; exact sub_eq_zero.mp h0
    exact ⟨{ toFun := f, map_zero' := hf0, map_add' := hadd }, 0, fun x ↦ by simp⟩
  · rintro ⟨g, c, hgc⟩
    have hc0 : c = 0 := by have h0 := hgc 0; rw [hf0, map_zero, zero_add] at h0; exact h0.symm
    have hfg : ∀ x : R, f x = g x := fun x ↦ by rw [hgc x, hc0, add_zero]
    rw [QuantumLatinSquareOn.isClassical_iff_forall_mem_row (0 : R)]
    intro i j
    let ψ : AddChar R Circle := χ.compAddMonoidHom ((AddMonoidHom.mulLeft i).comp g)
    obtain ⟨a, ha⟩ := hχ.surjective ψ
    refine ⟨a + j, 1, ?_⟩; ext x
    simp only [frobeniusQLS_apply, frobeniusQLSEntry_apply, PiLp.smul_apply, smul_eq_mul,
      Circle.coe_one, one_mul, zero_mul, zero_add]
    refine congrArg (fun z : ℂ ↦ ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) * z) ?_
    have hax : χ (a * x) = χ (i * f x) := by
      simpa [ψ, AddChar.leftMulShift_apply, hfg x] using DFunLike.congr_fun ha x
    rw [Circle.coe_inj, χ.map_add_eq_mul, ← hax, ← χ.map_add_eq_mul, add_mul]

/-- A Frobenius-ring quantum Latin square `frobeniusQLS hχ hf` is classical if and only if `f` is
affine-additive (`f x = g x + c` for an additive endomorphism `g : R →+ R` and constant `c`). -/
theorem isClassical_frobeniusQLS_iff {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ)
    {f : R → R} (hf : Function.Bijective f) :
    (frobeniusQLS hχ hf).IsClassical ↔ IsAffineAdditive f := by
  let f₀ : R → R := fun x ↦ f x - f 0
  have hf₀ : Function.Bijective f₀ := (Equiv.subRight (f 0)).bijective.comp hf
  have hIso : (frobeniusQLS hχ hf₀).Isotopic (frobeniusQLS hχ hf) := by
    refine QuantumLatinSquareOn.isotopic_iff.mpr
      ⟨⟨Equiv.refl R, Equiv.refl R, LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ R),
        fun i _ ↦ χ (i * f 0), fun i j ↦ ?_⟩⟩
    ext x
    simp only [Equiv.refl_apply, LinearIsometryEquiv.coe_refl, id_eq, PiLp.smul_apply,
      smul_eq_mul, frobeniusQLS_apply, frobeniusQLSEntry_apply]
    have hexp : i * f x + j * x = i * f 0 + (i * f₀ x + j * x) := by
      dsimp only [f₀]; rw [mul_sub]; abel
    rw [hexp, χ.map_add_eq_mul, Circle.coe_mul]; ring
  have hAff : IsAffineAdditive f ↔ IsAffineAdditive f₀ :=
    ⟨fun ⟨g, c, hgc⟩ ↦ ⟨g, c - f 0, fun x ↦ by dsimp only [f₀]; rw [hgc x]; abel⟩,
      fun ⟨g, c, hgc⟩ ↦
        ⟨g, c + f 0, fun x ↦ by rw [← add_assoc, ← hgc x]; dsimp only [f₀]; abel⟩⟩
  rw [← hIso.isClassical_iff, isClassical_frobeniusQLS_of_zero_iff hχ hf₀ (sub_self (f 0))]
  exact hAff.symm

/-! ### Slope classical Latin squares and Fourier unitary isotopy (Section 4) -/

/-- Right-slope classical Latin square `(i, j) ↦ i * (m : R) + j` over `R` for `m : Rˣ`. -/
def rightSlopeLatinSquare {R : Type*} [Ring R] (m : Rˣ) : LatinSquare R where
  toFun i j := i * (m : R) + j
  row_bijective i := (Equiv.addLeft (i * (m : R))).bijective
  col_bijective j := (Equiv.addRight j).bijective.comp (Units.mulRight_bijective m)

/-- Definitional unfolding of `rightSlopeLatinSquare`. -/
theorem rightSlopeLatinSquare_def {R : Type*} [Ring R] (m : Rˣ) :
    rightSlopeLatinSquare m = ⟨fun i j ↦ i * (m : R) + j,
      fun i ↦ (Equiv.addLeft (i * (m : R))).bijective,
      fun j ↦ (Equiv.addRight j).bijective.comp (Units.mulRight_bijective m)⟩ := by
  unfold rightSlopeLatinSquare; rfl

/-- Entrywise evaluation of `rightSlopeLatinSquare`. -/
@[simp] theorem rightSlopeLatinSquare_apply {R : Type*} [Ring R] (m : Rˣ) (i j : R) :
    rightSlopeLatinSquare m i j = i * (m : R) + j := by unfold rightSlopeLatinSquare; rfl

/-- Right-slope classical quantum Latin square `(i, j) ↦ |i * (m : R) + j⟩`. -/
noncomputable def rightSlopeQLS {R : Type*} [Ring R] [Fintype R] (m : Rˣ) :
    QuantumLatinSquareOn R := QuantumLatinSquareOn.ofLatinSquare (rightSlopeLatinSquare m)

/-- Definitional unfolding of `rightSlopeQLS`. -/
theorem rightSlopeQLS_def {R : Type*} [Ring R] [Fintype R] (m : Rˣ) :
    rightSlopeQLS m = QuantumLatinSquareOn.ofLatinSquare (rightSlopeLatinSquare m) := by
  unfold rightSlopeQLS; rfl

/-- Entrywise evaluation of `rightSlopeQLS`. -/
@[simp] theorem rightSlopeQLS_apply {R : Type*} [Ring R] [Fintype R] (m : Rˣ) (i j : R) :
    rightSlopeQLS m i j = EuclideanSpace.basisFun R ℂ (i * (m : R) + j) := by
  rw [rightSlopeQLS_def, QuantumLatinSquareOn.ofLatinSquare_apply, rightSlopeLatinSquare_apply]

/-- Left-slope classical Latin square `(i, j) ↦ (m : R) * i + j` over `R` for `m : Rˣ`. -/
def leftSlopeLatinSquare {R : Type*} [Ring R] (m : Rˣ) : LatinSquare R where
  toFun i j := (m : R) * i + j
  row_bijective i := (Equiv.addLeft ((m : R) * i)).bijective
  col_bijective j := (Equiv.addRight j).bijective.comp (Units.mulLeft_bijective m)

/-- Definitional unfolding of `leftSlopeLatinSquare`. -/
theorem leftSlopeLatinSquare_def {R : Type*} [Ring R] (m : Rˣ) :
    leftSlopeLatinSquare m = ⟨fun i j ↦ (m : R) * i + j,
      fun i ↦ (Equiv.addLeft ((m : R) * i)).bijective,
      fun j ↦ (Equiv.addRight j).bijective.comp (Units.mulLeft_bijective m)⟩ := by
  unfold leftSlopeLatinSquare; rfl

/-- Entrywise evaluation of `leftSlopeLatinSquare`. -/
@[simp] theorem leftSlopeLatinSquare_apply {R : Type*} [Ring R] (m : Rˣ) (i j : R) :
    leftSlopeLatinSquare m i j = (m : R) * i + j := by unfold leftSlopeLatinSquare; rfl

/-- Left-slope classical quantum Latin square `(i, j) ↦ |(m : R) * i + j⟩`. -/
noncomputable def leftSlopeQLS {R : Type*} [Ring R] [Fintype R] (m : Rˣ) :
    QuantumLatinSquareOn R := QuantumLatinSquareOn.ofLatinSquare (leftSlopeLatinSquare m)

/-- Definitional unfolding of `leftSlopeQLS`. -/
theorem leftSlopeQLS_def {R : Type*} [Ring R] [Fintype R] (m : Rˣ) :
    leftSlopeQLS m = QuantumLatinSquareOn.ofLatinSquare (leftSlopeLatinSquare m) := by
  unfold leftSlopeQLS; rfl

/-- Entrywise evaluation of `leftSlopeQLS`. -/
@[simp] theorem leftSlopeQLS_apply {R : Type*} [Ring R] [Fintype R] (m : Rˣ) (i j : R) :
    leftSlopeQLS m i j = EuclideanSpace.basisFun R ℂ ((m : R) * i + j) := by
  rw [leftSlopeQLS_def, QuantumLatinSquareOn.ofLatinSquare_apply, leftSlopeLatinSquare_apply]

/-- Quantum Fourier unitary on `EuclideanSpace ℂ R` associated with a generating character `χ`,
sending `|y⟩` to `|R|⁻¹/² ∑ x, χ (y * x) |x⟩`. -/
noncomputable def frobeniusFourierUnitary {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) :
    EuclideanSpace ℂ R ≃ₗᵢ[ℂ] EuclideanSpace ℂ R :=
  (EuclideanSpace.basisFun R ℂ).equiv
    ((frobeniusQLS hχ Function.bijective_id).rowBasis 0) (Equiv.refl R)

/-- Definitional unfolding of `frobeniusFourierUnitary`. -/
theorem frobeniusFourierUnitary_def {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) :
    frobeniusFourierUnitary hχ = (EuclideanSpace.basisFun R ℂ).equiv
      ((frobeniusQLS hχ Function.bijective_id).rowBasis 0) (Equiv.refl R) := by
  unfold frobeniusFourierUnitary; rfl

/-- Action of `frobeniusFourierUnitary` on standard basis vectors. -/
@[simp] theorem frobeniusFourierUnitary_apply_basisFun {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (y : R) :
    frobeniusFourierUnitary hχ (EuclideanSpace.basisFun R ℂ y) =
      ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) •
        ∑ x : R, (χ (y * x) : ℂ) • EuclideanSpace.basisFun R ℂ x := by
  rw [frobeniusFourierUnitary_def, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply,
    QuantumLatinSquareOn.rowBasis_apply, frobeniusQLS_apply, frobeniusQLSEntry_def]
  simp only [zero_mul, id_eq, zero_add]

/-- Over any finite ring `R`, `frobeniusQLS` for `x ↦ (m : R) * x` is isotopic to
`rightSlopeQLS m` via `frobeniusFourierUnitary`. -/
theorem isotopic_frobeniusQLS_rightSlopeQLS {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (m : Rˣ) :
    (frobeniusQLS hχ (Units.mulLeft_bijective m)).Isotopic (rightSlopeQLS m) := by
  have hmap : ∀ i j : R, frobeniusFourierUnitary hχ (rightSlopeQLS m i j) =
      frobeniusQLS hχ (Units.mulLeft_bijective m) i j := fun i j ↦ by
    rw [rightSlopeQLS_apply, frobeniusFourierUnitary_apply_basisFun,
      frobeniusQLS_apply, frobeniusQLSEntry_def]
    exact congrArg (fun v ↦ ((Real.sqrt (Fintype.card R) : ℝ)⁻¹ : ℂ) • v)
      (Finset.sum_congr rfl fun x _ ↦ by rw [add_mul, mul_assoc])
  refine QuantumLatinSquareOn.isotopic_iff.mpr
    ⟨⟨Equiv.refl R, Equiv.refl R, (frobeniusFourierUnitary hχ).symm, fun _ _ ↦ 1, fun i j ↦ ?_⟩⟩
  simp only [Equiv.refl_apply, Circle.coe_one, one_smul, ← hmap i j,
    LinearIsometryEquiv.symm_apply_apply]

/-- When `m : Rˣ` is central in `R`, `frobeniusQLS` for `x ↦ (m : R) * x` is isotopic to
`leftSlopeQLS m`. -/
theorem isotopic_frobeniusQLS_leftSlopeQLS_of_commute {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (m : Rˣ)
    (hm : ∀ r : R, Commute (m : R) r) :
    (frobeniusQLS hχ (Units.mulLeft_bijective m)).Isotopic (leftSlopeQLS m) := by
  have hEq : leftSlopeQLS m = rightSlopeQLS m := by
    ext i j; simp [leftSlopeQLS_apply, rightSlopeQLS_apply, (hm i).eq]
  rw [hEq]; exact isotopic_frobeniusQLS_rightSlopeQLS hχ m

/-- Over a finite commutative ring `R`, `frobeniusQLS` for `x ↦ (m : R) * x` is isotopic to
`leftSlopeQLS m`. -/
theorem isotopic_frobeniusQLS_leftSlopeQLS {R : Type*} [CommRing R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (m : Rˣ) :
    (frobeniusQLS hχ (Units.mulLeft_bijective m)).Isotopic (leftSlopeQLS m) :=
  isotopic_frobeniusQLS_leftSlopeQLS_of_commute hχ m (fun r ↦ mul_comm (m : R) r)

/-! ### Orthogonality lemma (`lem:orthogonal`) and `M₂(𝔽₂)` counterexample -/

/-- Over an arbitrary finite ring `R`, if `f` and `x ↦ f x - (m : R) * x` are bijective, then
`frobeniusQLS hχ hf` is orthogonal to `rightSlopeQLS m`. -/
theorem frobeniusQLS_orthogonal_rightSlopeQLS {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (m : Rˣ)
    {f : R → R} (hf : Function.Bijective f)
    (hfm : Function.Bijective (fun x : R ↦ f x - (m : R) * x)) :
    (frobeniusQLS hχ hf).Orthogonal (rightSlopeQLS m) := by
  rw [QuantumLatinSquareOn.orthogonal_iff_inner]
  intro i₁ j₁ i₂ j₂ hne
  by_cases hslope : i₁ * (m : R) + j₁ = i₂ * (m : R) + j₂
  · have hi : i₁ ≠ i₂ := fun heq ↦ hne (Prod.ext heq (add_left_cancel (heq ▸ hslope)))
    have hj : j₂ - j₁ = -((i₂ - i₁) * (m : R)) := by
      rw [sub_mul, neg_sub, sub_eq_sub_iff_add_eq_add, hslope, add_comm]
    have hzero : inner ℂ (frobeniusQLS hχ hf i₁ j₁) (frobeniusQLS hχ hf i₂ j₂) = 0 := by
      rw [frobeniusQLS_apply, frobeniusQLS_apply, inner_frobeniusQLSEntry]
      simp_rw [show ∀ x : R, (i₂ - i₁) * f x + (j₂ - j₁) * x = (i₂ - i₁) * (f x - (m : R) * x)
        from fun x ↦ by rw [hj, neg_mul, mul_sub, mul_assoc, ← sub_eq_add_neg]]
      rw [Fintype.sum_bijective (fun x : R ↦ f x - (m : R) * x) hfm
        (fun x ↦ (χ ((i₂ - i₁) * (f x - (m : R) * x)) : ℂ))
        (fun y ↦ (χ ((i₂ - i₁) * y) : ℂ)) (fun _ ↦ rfl),
        sum_generatingCharacter_leftMul_eq_zero hχ (sub_ne_zero.mpr hi.symm), mul_zero]
    rw [hzero, zero_mul]
  · rw [rightSlopeQLS_apply, rightSlopeQLS_apply,
      (EuclideanSpace.basisFun R ℂ).orthonormal.2 hslope, mul_zero]

/-- When `m : Rˣ` is central in `R`, `frobeniusQLS hχ hf` is orthogonal to `leftSlopeQLS m`
whenever `f` and `x ↦ f x - (m : R) * x` are bijective. -/
theorem frobeniusQLS_orthogonal_leftSlopeQLS_of_commute {R : Type*} [Ring R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (m : Rˣ)
    (hm : ∀ r : R, Commute (m : R) r) {f : R → R} (hf : Function.Bijective f)
    (hfm : Function.Bijective (fun x : R ↦ f x - (m : R) * x)) :
    (frobeniusQLS hχ hf).Orthogonal (leftSlopeQLS m) := by
  have hEq : leftSlopeQLS m = rightSlopeQLS m := by
    ext i j; simp [leftSlopeQLS_apply, rightSlopeQLS_apply, (hm i).eq]
  rw [hEq]; exact frobeniusQLS_orthogonal_rightSlopeQLS hχ m hf hfm

/-- Over a finite commutative ring `R`, if `f` and `x ↦ f x - (m : R) * x` are bijective, then
`frobeniusQLS hχ hf` is orthogonal to `leftSlopeQLS m`. -/
theorem frobeniusQLS_orthogonal_leftSlopeQLS {R : Type*} [CommRing R] [Fintype R]
    {χ : AddChar R Circle} (hχ : Ring.IsGeneratingCharacter χ) (m : Rˣ)
    {f : R → R} (hf : Function.Bijective f)
    (hfm : Function.Bijective (fun x : R ↦ f x - (m : R) * x)) :
    (frobeniusQLS hχ hf).Orthogonal (leftSlopeQLS m) :=
  frobeniusQLS_orthogonal_leftSlopeQLS_of_commute hχ m (fun r ↦ mul_comm (m : R) r) hf hfm

/-- Two right-slope quantum Latin squares `rightSlopeQLS m` and `rightSlopeQLS m'` are orthogonal
whenever `(m : R) - (m' : R)` is a unit in `R`. -/
theorem rightSlopeQLS_orthogonal_rightSlopeQLS {R : Type*} [Ring R] [Fintype R]
    {m m' : Rˣ} (hmm' : IsUnit ((m : R) - (m' : R))) :
    (rightSlopeQLS m).Orthogonal (rightSlopeQLS m') := by
  rw [rightSlopeQLS_def, rightSlopeQLS_def, QuantumLatinSquareOn.orthogonal_ofLatinSquare_iff,
    LatinSquare.orthogonal_iff_injective]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  simp only [rightSlopeLatinSquare_apply] at h1 h2
  have hdiff : i₁ * ((m : R) - (m' : R)) = i₂ * ((m : R) - (m' : R)) := by
    rw [mul_sub, mul_sub]; simpa only [add_sub_add_right_eq_sub] using congrArg₂ (· - ·) h1 h2
  have hi : i₁ = i₂ := by
    simpa [mul_assoc, hmm'.unit_spec] using congrArg (· * ((hmm'.unit⁻¹ : Rˣ) : R)) hdiff
  exact Prod.ext hi (add_left_cancel (hi ▸ h1))

/-- Two left-slope quantum Latin squares `leftSlopeQLS m` and `leftSlopeQLS m'` are orthogonal
whenever `(m : R) - (m' : R)` is a unit in `R`. -/
theorem leftSlopeQLS_orthogonal_leftSlopeQLS {R : Type*} [Ring R] [Fintype R]
    {m m' : Rˣ} (hmm' : IsUnit ((m : R) - (m' : R))) :
    (leftSlopeQLS m).Orthogonal (leftSlopeQLS m') := by
  rw [leftSlopeQLS_def, leftSlopeQLS_def, QuantumLatinSquareOn.orthogonal_ofLatinSquare_iff,
    LatinSquare.orthogonal_iff_injective]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  simp only [leftSlopeLatinSquare_apply] at h1 h2
  have hdiff : ((m : R) - (m' : R)) * i₁ = ((m : R) - (m' : R)) * i₂ := by
    rw [sub_mul, sub_mul]; simpa only [add_sub_add_right_eq_sub] using congrArg₂ (· - ·) h1 h2
  have hi : i₁ = i₂ := by
    simpa [← mul_assoc, hmm'.unit_spec] using congrArg (((hmm'.unit⁻¹ : Rˣ) : R) * ·) hdiff
  exact Prod.ext hi (add_left_cancel (hi ▸ h1))

private def mat2F2Base : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1

private def mat2F2BaseInv : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

private lemma mat2F2Base_mul_inv : mat2F2Base * mat2F2BaseInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mat2F2Base, mat2F2BaseInv,
      Matrix.of_apply]; decide

private lemma mat2F2BaseInv_mul_base : mat2F2BaseInv * mat2F2Base = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, mat2F2Base, mat2F2BaseInv,
      Matrix.of_apply]; decide

/-- Explicit invertible element `[[1, 1], [1, 0]]` in `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
def mat2F2Unit : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ :=
  ⟨mat2F2Base, mat2F2BaseInv, mat2F2Base_mul_inv, mat2F2BaseInv_mul_base⟩

/-- Entrywise evaluation of `mat2F2Unit`. -/
theorem mat2F2Unit_apply (i j : Fin 2) :
    (mat2F2Unit : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j =
      if i = 1 ∧ j = 1 then 0 else 1 := by
  unfold mat2F2Unit mat2F2Base; rfl

/-- Counterexample left-multiplication map `X ↦ m ^ 2 * X` on `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
def mat2F2Map (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  ((mat2F2Unit ^ 2 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod 2)) * X

/-- Definitional expansion of `mat2F2Map`. -/
theorem mat2F2Map_def :
    mat2F2Map = fun X ↦ ((mat2F2Unit ^ 2 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) :
      Matrix (Fin 2) (Fin 2) (ZMod 2)) * X := by unfold mat2F2Map; rfl

/-- Evaluation of `mat2F2Map`. -/
@[simp] theorem mat2F2Map_apply (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    mat2F2Map X = ((mat2F2Unit ^ 2 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) :
      Matrix (Fin 2) (Fin 2) (ZMod 2)) * X := by unfold mat2F2Map; rfl

/-- `mat2F2Map` is a permutation of `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem bijective_mat2F2Map : Function.Bijective mat2F2Map :=
  Units.mulLeft_bijective (mat2F2Unit ^ 2)

/-- Non-commutative counterexample over `M₂(𝔽₂)` (`Matrix (Fin 2) (Fin 2) (ZMod 2)`): `M₂(𝔽₂)` is
a finite Frobenius ring with generating trace character `χ`, both `mat2F2Map` and
`X ↦ mat2F2Map X - mat2F2Unit * X` are permutations, yet `frobeniusQLS` is not orthogonal to the
literal left-slope square `leftSlopeQLS mat2F2Unit`. -/
theorem not_orthogonal_frobeniusQLS_leftSlopeQLS_mat2_f2 :
    Ring.IsFrobeniusRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      Ring.IsGeneratingCharacter (Matrix.traceCircleChar (k := Fin 2) (ZMod.toCircle (N := 2))) ∧
      Function.Bijective mat2F2Map ∧
      Function.Bijective
        (fun X ↦ mat2F2Map X - (mat2F2Unit : Matrix (Fin 2) (Fin 2) (ZMod 2)) * X) ∧
      ¬ (frobeniusQLS
          (Matrix.isGeneratingCharacter_traceCircleChar (ZMod.isGeneratingCharacter_toCircle 2))
          bijective_mat2F2Map).Orthogonal (leftSlopeQLS mat2F2Unit) := by
  let χ := Matrix.traceCircleChar (k := Fin 2) (ZMod.toCircle (N := 2))
  have hχ : Ring.IsGeneratingCharacter χ :=
    Matrix.isGeneratingCharacter_traceCircleChar (ZMod.isGeneratingCharacter_toCircle 2)
  have hm_val : (mat2F2Unit : Matrix (Fin 2) (Fin 2) (ZMod 2)) = mat2F2Base := rfl
  have hsq_sub : ((mat2F2Unit ^ 2 : _) : Matrix (Fin 2) (Fin 2) (ZMod 2)) -
      (mat2F2Unit : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
    ext i j; rw [Units.val_pow_eq_pow_val, hm_val]; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.sub_apply, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        mat2F2Base, Matrix.of_apply]; decide
  have hsub_id :
      (fun X ↦ mat2F2Map X - (mat2F2Unit : Matrix (Fin 2) (Fin 2) (ZMod 2)) * X) = id := by
    ext1 X; simp only [mat2F2Map_apply, ← sub_mul, hsq_sub, one_mul, id_eq]
  refine ⟨Matrix.isFrobeniusRing, hχ, bijective_mat2F2Map, hsub_id ▸ Function.bijective_id, ?_⟩
  intro horth
  let s : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let j₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := (mat2F2Unit : Matrix (Fin 2) (Fin 2) (ZMod 2)) * s
  have hs_ne : s ≠ 0 := fun hs0 ↦ by simpa [s] using congrArg (fun M ↦ M 0 1) hs0
  have hleft_eq : leftSlopeQLS mat2F2Unit s j₀ = leftSlopeQLS mat2F2Unit 0 0 := by
    simp only [leftSlopeQLS_apply, mul_zero, add_zero]
    refine congrArg (EuclideanSpace.basisFun (Matrix (Fin 2) (Fin 2) (ZMod 2)) ℂ) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [j₀, hm_val, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.zero_apply, mat2F2Base, s, Matrix.of_apply]; decide
  have hsum_zero : s * ((mat2F2Unit ^ 2 : _) : Matrix (Fin 2) (Fin 2) (ZMod 2)) + j₀ = 0 := by
    ext i j; rw [Units.val_pow_eq_pow_val, hm_val]; fin_cases i <;> fin_cases j <;>
    · simp only [j₀, hm_val, sq, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.zero_apply, mat2F2Base, s, Matrix.of_apply]; decide
  have hfrob_eq :
      frobeniusQLS hχ bijective_mat2F2Map s j₀ = frobeniusQLS hχ bijective_mat2F2Map 0 0 := by
    ext X
    simp only [frobeniusQLS_apply, frobeniusQLSEntry_apply, mat2F2Map_apply, zero_mul, add_zero]
    rw [show s * (((mat2F2Unit ^ 2 : _) : Matrix (Fin 2) (Fin 2) (ZMod 2)) * X) + j₀ * X = 0 by
      rw [← mul_assoc, ← add_mul, hsum_zero, zero_mul]]
  have hinner := (QuantumLatinSquareOn.orthogonal_iff_inner.mp horth) s j₀ 0 0
    (fun heq ↦ hs_ne (Prod.mk.inj heq).1)
  rw [hfrob_eq, hleft_eq, (frobeniusQLS hχ bijective_mat2F2Map).inner_self_apply,
    (leftSlopeQLS mat2F2Unit).inner_self_apply, mul_one] at hinner
  exact one_ne_zero hinner

/-! ### Main Frobenius slope-family MOQLS construction (`thm:construction`) -/

/-- Main Frobenius-ring MOQLS construction on the ring carrier `R`: if `R` is a finite Frobenius
ring, `f : R → R` is not affine-additive, and `M : Finset R` is a nonempty set of slopes such that
`x ↦ f x - m * x` is bijective for every `m ∈ M` and `m - m'` is a unit for all distinct
`m, m' ∈ M`, then there exist `|M|` mutually orthogonal quantum Latin squares on `R`, exactly one
of which is non-classical. -/
theorem exists_moqls_of_frobenius_slopes_carrier {R : Type*} [Ring R] [Fintype R]
    (hR : Ring.IsFrobeniusRing R) {f : R → R} (hf_na : ¬ IsAffineAdditive f)
    {M : Finset R} (hM_ne : M.Nonempty)
    (hperm : ∀ m ∈ M, Function.Bijective (fun x : R ↦ f x - m * x))
    (hunit : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → IsUnit (m - m')) :
    ∃ F : Fin M.card → QuantumLatinSquareOn R,
      QuantumLatinSquareOn.AreMutuallyOrthogonal F ∧ ∃! r : Fin M.card, ¬ (F r).IsClassical := by
  classical
  obtain ⟨χ, hχ⟩ := hR.exists_isGeneratingCharacter; obtain ⟨m₀, hm₀⟩ := hM_ne
  let f' : R → R := fun x ↦ f x - m₀ * x
  have hf' : Function.Bijective f' := hperm m₀ hm₀
  have hf'_na : ¬ IsAffineAdditive f' := by rwa [isAffineAdditive_sub_mul_iff]
  let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let r₀ : Fin M.card := eM.symm ⟨m₀, hm₀⟩
  have he_ne : ∀ r : Fin M.card, r ≠ r₀ → (eM r : R) ≠ m₀ := fun r hr heq ↦
    hr (eM.injective (by ext; simpa [r₀] using heq))
  let u : ∀ r : Fin M.card, r ≠ r₀ → Rˣ := fun r hr ↦
    (hunit (eM r).1 (eM r).2 m₀ hm₀ (he_ne r hr)).unit
  have hu_val : ∀ (r : Fin M.card) (hr : r ≠ r₀), ((u r hr : Rˣ) : R) = (eM r).1 - m₀ :=
    fun r hr ↦ (hunit (eM r).1 (eM r).2 m₀ hm₀ (he_ne r hr)).unit_spec
  let F : Fin M.card → QuantumLatinSquareOn R := fun r ↦
    if hr : r = r₀ then frobeniusQLS hχ hf' else rightSlopeQLS (u r hr)
  have hnc_r₀ : ¬ (F r₀).IsClassical := by
    simp only [F, dite_eq_left rfl]; rwa [isClassical_frobeniusQLS_iff hχ hf']
  have hc_ne : ∀ r : Fin M.card, r ≠ r₀ → (F r).IsClassical := fun r hr ↦ by
    simp only [F, dite_eq_right hr]; exact QuantumLatinSquareOn.isClassical_ofLatinSquare _
  have horth_r₀ : ∀ s : Fin M.card, ∀ hs : s ≠ r₀,
      (frobeniusQLS hχ hf').Orthogonal (rightSlopeQLS (u s hs)) := fun s hs ↦ by
    refine frobeniusQLS_orthogonal_rightSlopeQLS hχ (u s hs) hf' ?_
    rw [show (fun x : R ↦ f' x - ((u s hs : Rˣ) : R) * x) = (fun x : R ↦ f x - (eM s).1 * x) by
      ext x; simp only [f', hu_val s hs, sub_mul]; abel]
    exact hperm (eM s).1 (eM s).2
  have horth : QuantumLatinSquareOn.AreMutuallyOrthogonal F := by
    rw [QuantumLatinSquareOn.areMutuallyOrthogonal_iff]; intro r s hrs
    by_cases hr : r = r₀
    · subst hr; have hs : s ≠ r₀ := hrs.symm
      simp only [F, dite_eq_left rfl, dite_eq_right hs]; exact horth_r₀ s hs
    · by_cases hs : s = r₀
      · subst hs; simp only [F, dite_eq_right hr, dite_eq_left rfl]; exact (horth_r₀ r hr).symm
      · simp only [F, dite_eq_right hr, dite_eq_right hs]
        refine rightSlopeQLS_orthogonal_rightSlopeQLS ?_
        rw [show ((u r hr : Rˣ) : R) - ((u s hs : Rˣ) : R) = (eM r).1 - (eM s).1 by
          rw [hu_val r hr, hu_val s hs]; abel]
        exact hunit (eM r).1 (eM r).2 (eM s).1 (eM s).2
          (fun heq ↦ hrs (eM.injective (Subtype.ext heq)))
  exact ⟨F, horth, ⟨r₀, hnc_r₀, fun r hr ↦ by by_contra hne; exact hr (hc_ne r hne)⟩⟩

/-- Main Frobenius-ring MOQLS construction transported to `Fin n`: if `R` is a finite Frobenius
ring of cardinality `n`, `f : R → R` is not affine-additive, and `M` is a nonempty set of pairwise
unit-separated slopes `m` for which `x ↦ f x - m * x` is bijective, then there exist `M.card`
mutually orthogonal quantum Latin squares of order `n`, exactly one of which is non-classical. -/
theorem exists_moqls_of_frobenius_slopes {R : Type*} [Ring R] [Fintype R] {n : ℕ}
    (hn : Fintype.card R = n) (hR : Ring.IsFrobeniusRing R)
    {f : R → R} (hf_na : ¬ IsAffineAdditive f) {M : Finset R} (hM_ne : M.Nonempty)
    (hperm : ∀ m ∈ M, Function.Bijective (fun x : R ↦ f x - m * x))
    (hunit : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → IsUnit (m - m')) :
    ∃ F : Fin M.card → QuantumLatinSquareOn (Fin n),
      QuantumLatinSquareOn.AreMutuallyOrthogonal F ∧ ∃! r : Fin M.card, ¬ (F r).IsClassical := by
  obtain ⟨F₀, hF₀_orth, r₀, hr₀_nc, hr₀_uniq⟩ :=
    exists_moqls_of_frobenius_slopes_carrier hR hf_na hM_ne hperm hunit
  let e : R ≃ Fin n := Fintype.equivFinOfCardEq hn
  let U : EuclideanSpace ℂ R ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.basisFun R ℂ).equiv (EuclideanSpace.basisFun (Fin n) ℂ) e
  let F : Fin M.card → QuantumLatinSquareOn (Fin n) :=
    fun r ↦ (F₀ r).isotopicMap e e U (fun _ _ ↦ 1)
  have hIso : ∀ r : Fin M.card, (F₀ r).Isotopic (F r) :=
    fun r ↦ (F₀ r).isotopic_isotopicMap e e U (fun _ _ ↦ 1)
  refine ⟨F, hF₀_orth.isotopicMap e e (fun _ ↦ U) (fun _ _ _ ↦ 1), r₀, ?_, fun r hr ↦ ?_⟩
  · dsimp only; rwa [← (hIso r₀).isClassical_iff]
  · exact hr₀_uniq r (by dsimp only; dsimp only at hr; rwa [(hIso r).isClassical_iff])

/-- Existence of a non-classical `|M|`-MOQLS of order `n` from Frobenius-ring slopes. -/
theorem existsNonclassicalMOQLS_of_frobenius_slopes {R : Type*} [Ring R] [Fintype R] {n : ℕ}
    (hn : Fintype.card R = n) (hR : Ring.IsFrobeniusRing R)
    {f : R → R} (hf_na : ¬ IsAffineAdditive f) {M : Finset R} (hM_ne : M.Nonempty)
    (hperm : ∀ m ∈ M, Function.Bijective (fun x : R ↦ f x - m * x))
    (hunit : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → IsUnit (m - m')) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS M.card n := by
  obtain ⟨F, hF_orth, r₀, hr₀_nc, -⟩ :=
    exists_moqls_of_frobenius_slopes hn hR hf_na hM_ne hperm hunit
  exact (QuantumLatinSquareOn.existsNonclassicalMOQLS_def M.card n).mpr
    ⟨F, hF_orth, fun hCF ↦
      hr₀_nc ((QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hCF) r₀)⟩

/-- Lower bound `M.card ≤ M(n)` from Frobenius-ring slopes. -/
theorem card_le_maxNonclassicalMOQLS_of_frobenius_slopes {R : Type*} [Ring R] [Fintype R] {n : ℕ}
    (hn : Fintype.card R = n) (hR : Ring.IsFrobeniusRing R)
    {f : R → R} (hf_na : ¬ IsAffineAdditive f) {M : Finset R} (hM_ne : M.Nonempty)
    (hperm : ∀ m ∈ M, Function.Bijective (fun x : R ↦ f x - m * x))
    (hunit : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → IsUnit (m - m')) :
    M.card ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n :=
  QuantumLatinSquareOn.le_maxNonclassicalMOQLS
    (existsNonclassicalMOQLS_of_frobenius_slopes hn hR hf_na hM_ne hperm hunit)

end Papers.arxiv_2607_12933

end

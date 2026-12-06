module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya P. Das, Durgesh Kumar, "A Quantum
   Latin Square of Order Six with Cardinality 29", arXiv:2608.12607,
   https://arxiv.org/abs/2608.12607. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Preliminaries on Quantum Latin Squares and Punctured Orthonormal Arrays

Foundational definitions and structural lemmas for quantum Latin squares, projective ray
equivalence, punctured orthonormal arrays, diagonal extension, and single-column completion:

- `realToComplex`: isometric real-linear embedding `ℝ^m →ₗᵢ[ℝ] ℂ^m` preserving inner products
  and orthonormality.
- `projectivization_mk_eq_iff_phase`, `projectivization_realToComplex_eq_iff`: global-phase
  characterization of projective rays of unit vectors and real subspaces.
- `QuantumLatinSquare`, `QuantumLatinSquare.IsReal`, `QuantumLatinSquare.card`, `qlsSpectrum`:
  quantum Latin squares of order `n`, real quantum Latin squares, ray cardinality, and spectrum.
- `PuncturedOrthonormalArray`, `PuncturedOrthonormalArray.toComplex`,
  `PuncturedOrthonormalArray.offDiagRayCard`: punctured orthonormal arrays of order `n` and their
  off-diagonal ray counts.
- `embedTail`, `diagonalExtension`, `diagonalExtension_card`, `diagonalExtension_isReal`:
  extension of a punctured orthonormal array of order `n` by a common diagonal unit vector in an
  orthogonal one-dimensional summand.
- `punctured_missing_column`, `punctured_missing_column_real`: recovery of a single missing
  punctured column from orthonormal punctured rows and the remaining `n - 1` punctured columns.

## Source correspondence

From `QLS6_cardinality_29.tex` (`arXiv:2608.12607`):
- Section 2 (`QLS6_cardinality_29.tex:107-149`, Definitions 2.1–2.2): `QuantumLatinSquare`,
  `QuantumLatinSquare.IsReal`, `QuantumLatinSquare.card`, `qlsSpectrum`,
  `PuncturedOrthonormalArray`.
- Proposition 2.3 (`QLS6_cardinality_29.tex:154-168`): `diagonalExtension`,
  `diagonalExtension_card`, `diagonalExtension_isReal`.
- Lemma 2.4 (`QLS6_cardinality_29.tex:182-187`): `punctured_missing_column`,
  `punctured_missing_column_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12607

open scoped Matrix

/-! ### Real-to-complex isometric embedding -/

/-- Canonical isometric `ℝ`-linear embedding of `EuclideanSpace ℝ (Fin m)` into
`EuclideanSpace ℂ (Fin m)` via coordinatewise coercion `ℝ → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def realToComplex (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toLinearMap :=
    { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin m ↦ (u i : ℂ))
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun r u ↦ by ext i; simp }
  norm_map' := fun u ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.norm_real]

@[simp]
theorem realToComplex_apply (m : ℕ) (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    realToComplex m u i = (u i : ℂ) := by rfl

/-- The embedding `realToComplex m` preserves inner products up to coercion `ℝ → ℂ`. -/
theorem realToComplex_inner (m : ℕ) (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℂ (realToComplex m u) (realToComplex m v) = (inner ℝ u v : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, realToComplex_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- A family in `EuclideanSpace ℝ (Fin m)` is orthonormal over `ℝ` if and only if its image under
`realToComplex m` is orthonormal over `ℂ`. -/
theorem realToComplex_orthonormal_iff {ι : Type*} (m : ℕ)
    (v : ι → EuclideanSpace ℝ (Fin m)) :
    Orthonormal ℂ (fun i ↦ realToComplex m (v i)) ↔ Orthonormal ℝ v := by
  simp only [Orthonormal, (realToComplex m).norm_map, realToComplex_inner, Complex.ofReal_eq_zero]

/-- `realToComplex m` is injective. -/
theorem realToComplex_injective (m : ℕ) : Function.Injective (realToComplex m) :=
  (realToComplex m).injective

/-- `realToComplex m u` is nonzero if and only if `u` is nonzero. -/
theorem realToComplex_ne_zero_iff (m : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    realToComplex m u ≠ 0 ↔ u ≠ 0 :=
  map_ne_zero_iff (realToComplex m) (realToComplex_injective m)

/-! ### Projective rays and phase equivalence -/

/-- Two unit vectors in `EuclideanSpace ℂ (Fin n)` represent the same projective ray if and only
if they differ by a unit-modulus phase factor `exp (i θ)` for some `θ : ℝ`. -/
theorem projectivization_mk_eq_iff_phase {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx₀ : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
    (hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) :
    Projectivization.mk ℂ x hx₀ = Projectivization.mk ℂ y hy₀ ↔
      ∃ θ : ℝ, y = Complex.exp ((θ : ℂ) * Complex.I) • x := by
  rw [eq_comm, Projectivization.mk_eq_mk_iff' ℂ y x hy₀ hx₀]
  constructor
  · rintro ⟨a, ha⟩
    have hnorm : ‖a‖ = 1 := by simpa [norm_smul, hx, hy] using congrArg norm ha
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff a).mp hnorm
    exact ⟨θ, ha.symm⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨Complex.exp ((θ : ℂ) * Complex.I), rfl⟩

/-- Two nonzero real vectors represent the same complex projective ray under `realToComplex m` if
and only if one is a nonzero real scalar multiple of the other. -/
theorem projectivization_realToComplex_eq_iff {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huℂ : realToComplex m u ≠ 0 := (realToComplex_ne_zero_iff m u).mpr hu)
    (hvℂ : realToComplex m v ≠ 0 := (realToComplex_ne_zero_iff m v).mpr hv) :
    Projectivization.mk ℂ (realToComplex m u) huℂ =
      Projectivization.mk ℂ (realToComplex m v) hvℂ ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  rw [eq_comm, Projectivization.mk_eq_mk_iff' ℂ (realToComplex m v) (realToComplex m u) hvℂ huℂ]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, u i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu (by ext i; exact h i)
    have hzim : z.im = 0 := by
      have him := congrArg Complex.im (by
        simpa using congrArg (fun w : EuclideanSpace ℂ (Fin m) ↦ w i₀) hz)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add] at him
      exact (mul_eq_zero.mp him).resolve_right hi₀
    have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have hv_eq : v = z.re • u := by
      ext i
      have hci := congrArg (fun w : EuclideanSpace ℂ (Fin m) ↦ w i) hz
      rw [hzre] at hci
      simpa [← Complex.ofReal_mul, Complex.ofReal_inj] using hci.symm
    exact ⟨z.re, fun h0 ↦ hv (by rw [hv_eq, h0, zero_smul]), hv_eq⟩
  · rintro ⟨c, _, rfl⟩
    exact ⟨(c : ℂ), by ext i; simp⟩

/-- Two nonzero real vectors represent the same complex projective ray under `realToComplex m` if
and only if they represent the same real projective ray. -/
theorem projectivization_realToComplex_eq_iff_real {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huℂ : realToComplex m u ≠ 0 := (realToComplex_ne_zero_iff m u).mpr hu)
    (hvℂ : realToComplex m v ≠ 0 := (realToComplex_ne_zero_iff m v).mpr hv) :
    Projectivization.mk ℂ (realToComplex m u) huℂ =
      Projectivization.mk ℂ (realToComplex m v) hvℂ ↔
      Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv := by
  rw [projectivization_realToComplex_eq_iff hu hv, eq_comm,
    Projectivization.mk_eq_mk_iff' ℝ v u hv hu]
  exact ⟨fun ⟨c, _, h⟩ ↦ ⟨c, h.symm⟩,
    fun ⟨c, h⟩ ↦ ⟨c, fun hc ↦ hv (by rw [← h, hc, zero_smul]), h.symm⟩⟩

/-- Two unit real vectors represent the same complex projective ray under `realToComplex m` if
and only if they are equal or opposite. -/
theorem projectivization_realToComplex_eq_iff_of_norm_eq_one {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huℂ : realToComplex m u ≠ 0 :=
      (realToComplex_ne_zero_iff m u).mpr (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)))
    (hvℂ : realToComplex m v ≠ 0 :=
      (realToComplex_ne_zero_iff m v).mpr (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))) :
    Projectivization.mk ℂ (realToComplex m u) huℂ =
      Projectivization.mk ℂ (realToComplex m v) hvℂ ↔ v = u ∨ v = -u := by
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  rw [projectivization_realToComplex_eq_iff hu₀ hv₀]
  constructor
  · rintro ⟨c, _, hcv⟩
    have hc : |c| = 1 := by
      have hv' : ‖c • u‖ = 1 := hcv ▸ hv
      simpa [norm_smul, hu] using hv'
    rcases abs_eq zero_le_one |>.mp hc with hc1 | hc1
    · exact Or.inl (by rw [hcv, hc1, one_smul])
    · exact Or.inr (by rw [hcv, hc1, neg_one_smul])
  · rintro (h | h)
    · exact ⟨1, one_ne_zero, by rw [h, one_smul]⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by rw [h, neg_one_smul]⟩

/-! ### Helper for constructing orthonormal bases from orthonormal families -/

private noncomputable def orthonormalBasisOfOrthonormal {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] {m : ℕ}
    (hcard : Fintype.card ι = m) {v : ι → EuclideanSpace 𝕜 (Fin m)} (hv : Orthonormal 𝕜 v) :
    OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (Fin m)) :=
  (basisOfLinearIndependentOfCardEqFinrank' v hv.linearIndependent
    (by simp [hcard])).toOrthonormalBasis (by simpa using hv)

private theorem coe_orthonormalBasisOfOrthonormal {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] {m : ℕ}
    (hcard : Fintype.card ι = m) {v : ι → EuclideanSpace 𝕜 (Fin m)} (hv : Orthonormal 𝕜 v) :
    ⇑(orthonormalBasisOfOrthonormal hcard hv) = v := by
  simp [orthonormalBasisOfOrthonormal]

/-! ### Quantum Latin squares -/

/-- A quantum Latin square of order `n` is an `n × n` array of vectors in `ℂ^n` such that every
row and every column forms an orthonormal basis of `ℂ^n`. -/
@[ext]
structure QuantumLatinSquare (n : ℕ) where
  /-- The underlying `n × n` array of vectors in `EuclideanSpace ℂ (Fin n)`. -/
  entries : Fin n → Fin n → EuclideanSpace ℂ (Fin n)
  /-- Every row is an orthonormal family in `EuclideanSpace ℂ (Fin n)`. -/
  row_orthonormal : ∀ i : Fin n, Orthonormal ℂ (entries i)
  /-- Every column is an orthonormal family in `EuclideanSpace ℂ (Fin n)`. -/
  col_orthonormal : ∀ j : Fin n, Orthonormal ℂ (fun i : Fin n ↦ entries i j)

attribute [nolint defsWithUnderscore] QuantumLatinSquare.entries

namespace QuantumLatinSquare

@[nolint defsWithUnderscore]
instance instFunLike (n : ℕ) :
    FunLike (QuantumLatinSquare n) (Fin n) (Fin n → EuclideanSpace ℂ (Fin n)) where
  coe Φ := Φ.entries
  coe_injective Φ₁ Φ₂ h := by cases Φ₁; cases Φ₂; congr

@[simp]
theorem coe_entries {n : ℕ} (Φ : QuantumLatinSquare n) : Φ.entries = ⇑Φ := by rfl

@[simp]
theorem coe_mk {n : ℕ} (entries : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i : Fin n, Orthonormal ℂ (entries i))
    (hcol : ∀ j : Fin n, Orthonormal ℂ (fun i : Fin n ↦ entries i j)) :
    ⇑(⟨entries, hrow, hcol⟩ : QuantumLatinSquare n) = entries := by rfl

/-- Two quantum Latin squares are equal if and only if they agree entrywise. -/
theorem ext_entries_iff {n : ℕ} (Φ₁ Φ₂ : QuantumLatinSquare n) :
    Φ₁ = Φ₂ ↔ ∀ i j, Φ₁ i j = Φ₂ i j :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ QuantumLatinSquare.ext (funext fun i ↦ funext fun j ↦ h i j)⟩

/-- Every entry of a quantum Latin square has unit norm. -/
theorem norm_eq_one {n : ℕ} (Φ : QuantumLatinSquare n) (i j : Fin n) : ‖Φ i j‖ = 1 :=
  (Φ.row_orthonormal i).norm_eq_one j

/-- Every entry of a quantum Latin square is nonzero. -/
theorem entry_ne_zero {n : ℕ} (Φ : QuantumLatinSquare n) (i j : Fin n) : Φ i j ≠ 0 :=
  norm_ne_zero_iff.mp ((Φ.norm_eq_one i j).trans_ne one_ne_zero)

/-- The `i`-th row of `Φ` as an orthonormal basis of `EuclideanSpace ℂ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def rowOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (i : Fin n) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  orthonormalBasisOfOrthonormal (Fintype.card_fin n) (Φ.row_orthonormal i)

@[simp]
theorem coe_rowOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (i : Fin n) :
    ⇑(Φ.rowOrthonormalBasis i) = Φ i :=
  coe_orthonormalBasisOfOrthonormal (Fintype.card_fin n) (Φ.row_orthonormal i)

/-- The `j`-th column of `Φ` as an orthonormal basis of `EuclideanSpace ℂ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def colOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (j : Fin n) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  orthonormalBasisOfOrthonormal (Fintype.card_fin n) (Φ.col_orthonormal j)

@[simp]
theorem coe_colOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (j : Fin n) :
    ⇑(Φ.colOrthonormalBasis j) = fun i ↦ Φ i j :=
  coe_orthonormalBasisOfOrthonormal (Fintype.card_fin n) (Φ.col_orthonormal j)

/-- An `n × n` array of vectors in `ℂ^n` defines a quantum Latin square if and only if every row
and every column is an orthonormal basis of `ℂ^n`. -/
theorem isQuantumLatinSquare_iff_orthonormalBasis {n : ℕ}
    (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)) :
    (∃ Q : QuantumLatinSquare n, ⇑Q = Φ) ↔
      (∀ i, ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ⇑b = Φ i) ∧
        (∀ j, ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
          ⇑b = fun i ↦ Φ i j) := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨fun i ↦ ⟨Q.rowOrthonormalBasis i, Q.coe_rowOrthonormalBasis i⟩,
      fun j ↦ ⟨Q.colOrthonormalBasis j, Q.coe_colOrthonormalBasis j⟩⟩
  · rintro ⟨hrow, hcol⟩
    refine ⟨{ entries := Φ, row_orthonormal := fun i ↦ ?_, col_orthonormal := fun j ↦ ?_ }, rfl⟩
    · obtain ⟨b, hb⟩ := hrow i; rw [← hb]; exact b.orthonormal
    · obtain ⟨b, hb⟩ := hcol j; rw [← hb]; exact b.orthonormal

/-- A quantum Latin square is real if all coordinates of all its entries have zero imaginary
part. -/
@[nolint defsWithUnderscore]
def IsReal {n : ℕ} (Φ : QuantumLatinSquare n) : Prop :=
  ∀ i j k, (Φ i j k).im = 0

/-- A quantum Latin square is real if and only if every entry lies in the image of
`realToComplex n`. -/
theorem isReal_iff_exists_real {n : ℕ} (Φ : QuantumLatinSquare n) :
    Φ.IsReal ↔ ∀ i j, ∃ u : EuclideanSpace ℝ (Fin n), realToComplex n u = Φ i j := by
  constructor
  · intro h i j
    refine ⟨WithLp.toLp 2 (fun k ↦ (Φ i j k).re), ?_⟩
    ext k; exact Complex.ext rfl (h i j k).symm
  · rintro h i j k
    obtain ⟨u, hu⟩ := h i j
    rw [← hu]; rfl

/-- The cardinality of a quantum Latin square `Φ`, defined as the number of distinct projective
rays represented by its entries. -/
@[nolint defsWithUnderscore]
noncomputable def card {n : ℕ} (Φ : QuantumLatinSquare n) : ℕ :=
  (@Finset.image _ _ (Classical.typeDecidableEq _)
    (fun p : Fin n × Fin n ↦ Projectivization.mk ℂ (Φ p.1 p.2) (Φ.entry_ne_zero p.1 p.2))
    Finset.univ).card

theorem card_def {n : ℕ} (Φ : QuantumLatinSquare n)
    [DecidableEq (Projectivization ℂ (EuclideanSpace ℂ (Fin n)))] :
    Φ.card = (Finset.univ.image fun p : Fin n × Fin n ↦
      Projectivization.mk ℂ (Φ p.1 p.2) (Φ.entry_ne_zero p.1 p.2)).card := by
  change (@Finset.image _ _ (Classical.typeDecidableEq _) _ Finset.univ).card = _
  congr 1; ext r; simp

end QuantumLatinSquare

/-- The cardinality spectrum of quantum Latin squares of order `n`. -/
@[nolint defsWithUnderscore]
def qlsSpectrum (n : ℕ) : Set ℕ :=
  { c : ℕ | ∃ Φ : QuantumLatinSquare n, Φ.card = c }

@[simp]
theorem mem_qlsSpectrum_iff (n c : ℕ) :
    c ∈ qlsSpectrum n ↔ ∃ Φ : QuantumLatinSquare n, Φ.card = c := by rfl

/-! ### Punctured orthonormal arrays -/

/-- A punctured orthonormal array of order `n` over `𝕜` is an off-diagonal family
`(v_{ij})_{i ≠ j}` of vectors in `𝕜^{n-1}` whose punctured rows and punctured columns are
orthonormal bases. -/
@[ext]
structure PuncturedOrthonormalArray (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) where
  /-- The off-diagonal entries `v_{ij}` for `i ≠ j`. -/
  entries : ∀ i j : Fin n, i ≠ j → EuclideanSpace 𝕜 (Fin (n - 1))
  /-- Every punctured row `(v_{ij})_{j ≠ i}` is orthonormal. -/
  row_orthonormal : ∀ i : Fin n,
    Orthonormal 𝕜 (fun j : { j : Fin n // j ≠ i } ↦ entries i j.1 j.2.symm)
  /-- Every punctured column `(v_{ij})_{i ≠ j}` is orthonormal. -/
  col_orthonormal : ∀ j : Fin n,
    Orthonormal 𝕜 (fun i : { i : Fin n // i ≠ j } ↦ entries i.1 j i.2)

attribute [nolint defsWithUnderscore] PuncturedOrthonormalArray.entries

private theorem card_subtype_ne_fin (n : ℕ) (i : Fin n) :
    Fintype.card { j : Fin n // j ≠ i } = n - 1 := by
  let s : Finset (Fin n) := Finset.univ.erase i
  have heq : { j : Fin n // j ≠ i } ≃ { j : Fin n // j ∈ s } :=
    Equiv.subtypeEquivRight fun j ↦ by simp [s, ne_comm]
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

namespace PuncturedOrthonormalArray

/-- Every off-diagonal entry of a punctured orthonormal array has unit norm. -/
theorem norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (V : PuncturedOrthonormalArray 𝕜 n) (i j : Fin n) (hij : i ≠ j) :
    ‖V.entries i j hij‖ = 1 :=
  (V.row_orthonormal i).norm_eq_one ⟨j, hij.symm⟩

/-- Every off-diagonal entry of a punctured orthonormal array is nonzero. -/
theorem entry_ne_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (V : PuncturedOrthonormalArray 𝕜 n) (i j : Fin n) (hij : i ≠ j) :
    V.entries i j hij ≠ 0 :=
  norm_ne_zero_iff.mp ((V.norm_eq_one i j hij).trans_ne one_ne_zero)

/-- The `i`-th punctured row of `V` as an orthonormal basis of
`EuclideanSpace 𝕜 (Fin (n - 1))`. -/
@[nolint defsWithUnderscore]
noncomputable def rowOrthonormalBasis {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (V : PuncturedOrthonormalArray 𝕜 n) (i : Fin n) :
    OrthonormalBasis { j : Fin n // j ≠ i } 𝕜 (EuclideanSpace 𝕜 (Fin (n - 1))) :=
  orthonormalBasisOfOrthonormal (card_subtype_ne_fin n i) (V.row_orthonormal i)

@[simp]
theorem coe_rowOrthonormalBasis {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (V : PuncturedOrthonormalArray 𝕜 n) (i : Fin n) :
    ⇑(V.rowOrthonormalBasis i) = fun j : { j : Fin n // j ≠ i } ↦ V.entries i j.1 j.2.symm :=
  coe_orthonormalBasisOfOrthonormal (card_subtype_ne_fin n i) (V.row_orthonormal i)

/-- The `j`-th punctured column of `V` as an orthonormal basis of
`EuclideanSpace 𝕜 (Fin (n - 1))`. -/
@[nolint defsWithUnderscore]
noncomputable def colOrthonormalBasis {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (V : PuncturedOrthonormalArray 𝕜 n) (j : Fin n) :
    OrthonormalBasis { i : Fin n // i ≠ j } 𝕜 (EuclideanSpace 𝕜 (Fin (n - 1))) :=
  orthonormalBasisOfOrthonormal (card_subtype_ne_fin n j) (V.col_orthonormal j)

@[simp]
theorem coe_colOrthonormalBasis {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (V : PuncturedOrthonormalArray 𝕜 n) (j : Fin n) :
    ⇑(V.colOrthonormalBasis j) = fun i : { i : Fin n // i ≠ j } ↦ V.entries i.1 j i.2 :=
  coe_orthonormalBasisOfOrthonormal (card_subtype_ne_fin n j) (V.col_orthonormal j)

/-- Embed a real punctured orthonormal array into a complex punctured orthonormal array via
`realToComplex (n - 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def toComplex {n : ℕ} (V : PuncturedOrthonormalArray ℝ n) :
    PuncturedOrthonormalArray ℂ n where
  entries i j hij := realToComplex (n - 1) (V.entries i j hij)
  row_orthonormal i := (realToComplex_orthonormal_iff (n - 1) _).mpr (V.row_orthonormal i)
  col_orthonormal j := (realToComplex_orthonormal_iff (n - 1) _).mpr (V.col_orthonormal j)

@[simp]
theorem toComplex_entries {n : ℕ} (V : PuncturedOrthonormalArray ℝ n)
    (i j : Fin n) (hij : i ≠ j) :
    V.toComplex.entries i j hij = realToComplex (n - 1) (V.entries i j hij) := by rfl

/-- The number of distinct projective rays in `ℙ ℂ (EuclideanSpace ℂ (Fin (n - 1)))` represented
by the off-diagonal entries of `V`. -/
@[nolint defsWithUnderscore]
noncomputable def offDiagRayCard {n : ℕ} (V : PuncturedOrthonormalArray ℂ n) : ℕ :=
  (@Finset.image _ _ (Classical.typeDecidableEq _)
    (fun p : { p : Fin n × Fin n // p.1 ≠ p.2 } ↦
      Projectivization.mk ℂ (V.entries p.1.1 p.1.2 p.2) (V.entry_ne_zero p.1.1 p.1.2 p.2))
    Finset.univ).card

theorem offDiagRayCard_def {n : ℕ} (V : PuncturedOrthonormalArray ℂ n)
    [DecidableEq (Projectivization ℂ (EuclideanSpace ℂ (Fin (n - 1))))] :
    V.offDiagRayCard = (Finset.univ.image fun p : { p : Fin n × Fin n // p.1 ≠ p.2 } ↦
      Projectivization.mk ℂ (V.entries p.1.1 p.1.2 p.2)
        (V.entry_ne_zero p.1.1 p.1.2 p.2)).card := by
  change (@Finset.image _ _ (Classical.typeDecidableEq _)
    (fun p : { p : Fin n × Fin n // p.1 ≠ p.2 } ↦
      Projectivization.mk ℂ (V.entries p.1.1 p.1.2 p.2)
        (V.entry_ne_zero p.1.1 p.1.2 p.2)) Finset.univ).card = _
  congr 1; ext r; simp

/-- If the off-diagonal cells are partitioned by a surjective labeling into `Fin k` whose fibers
coincide with projective ray equality, then `V.offDiagRayCard = k`. -/
theorem offDiagRayCard_eq_of_label {n k : ℕ} (V : PuncturedOrthonormalArray ℂ n)
    (label : { p : Fin n × Fin n // p.1 ≠ p.2 } → Fin k)
    (hsurj : Function.Surjective label)
    (hker : ∀ p q : { p : Fin n × Fin n // p.1 ≠ p.2 },
      Projectivization.mk ℂ (V.entries p.1.1 p.1.2 p.2) (V.entry_ne_zero p.1.1 p.1.2 p.2) =
      Projectivization.mk ℂ (V.entries q.1.1 q.1.2 q.2) (V.entry_ne_zero q.1.1 q.1.2 q.2) ↔
        label p = label q) :
    V.offDiagRayCard = k := by
  classical
  rw [V.offDiagRayCard_def]
  let f : { p : Fin n × Fin n // p.1 ≠ p.2 } →
      Projectivization ℂ (EuclideanSpace ℂ (Fin (n - 1))) :=
    fun p ↦ Projectivization.mk ℂ (V.entries p.1.1 p.1.2 p.2) (V.entry_ne_zero p.1.1 p.1.2 p.2)
  have hbij : (Finset.univ.image f).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij
      (fun r hr ↦ label (Classical.choose (Finset.mem_image.mp hr))) (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_) (fun c _ ↦ ?_)
    · have hp₁ := (Classical.choose_spec (Finset.mem_image.mp hr₁)).2
      have hp₂ := (Classical.choose_spec (Finset.mem_image.mp hr₂)).2
      rw [← hp₁, ← hp₂]; exact (hker _ _).mpr hEq
    · obtain ⟨p, rfl⟩ := hsurj c
      have hmem := Finset.mem_image_of_mem f (Finset.mem_univ p)
      exact ⟨f p, hmem, (hker _ p).mp (Classical.choose_spec (Finset.mem_image.mp hmem)).2⟩
  simpa using hbij

/-- Real version of `offDiagRayCard_eq_of_label` using nonzero real scalar proportionality on a
real punctured orthonormal array. -/
theorem toComplex_offDiagRayCard_eq_of_label {n k : ℕ} (V : PuncturedOrthonormalArray ℝ n)
    (label : { p : Fin n × Fin n // p.1 ≠ p.2 } → Fin k)
    (hsurj : Function.Surjective label)
    (hker : ∀ p q : { p : Fin n × Fin n // p.1 ≠ p.2 },
      (∃ c : ℝ, c ≠ 0 ∧ V.entries q.1.1 q.1.2 q.2 = c • V.entries p.1.1 p.1.2 p.2) ↔
        label p = label q) :
    V.toComplex.offDiagRayCard = k := by
  refine V.toComplex.offDiagRayCard_eq_of_label label hsurj fun p q ↦ ?_
  have hp : V.entries p.1.1 p.1.2 p.2 ≠ 0 := V.entry_ne_zero p.1.1 p.1.2 p.2
  have hq : V.entries q.1.1 q.1.2 q.2 ≠ 0 := V.entry_ne_zero q.1.1 q.1.2 q.2
  simpa only [toComplex_entries] using
    (projectivization_realToComplex_eq_iff hp hq).trans (hker p q)

end PuncturedOrthonormalArray

/-! ### Diagonal extension -/

/-- Isometric embedding `v ↦ (0, v)` of `EuclideanSpace ℂ (Fin (n - 1))` into the last `n - 1`
coordinates of `EuclideanSpace ℂ (Fin n)` when `1 ≤ n`. -/
@[nolint defsWithUnderscore]
noncomputable def embedTail {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℂ (Fin (n - 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearMap :=
    { toFun := fun v ↦
        WithLp.toLp 2 (fun k : Fin n ↦ if hk : k.val = 0 then 0 else v ⟨k.val - 1, by omega⟩)
      map_add' := fun u v ↦ by ext k; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
  norm_map' := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
    let f : Fin n → ℝ := fun k ↦ ‖(WithLp.toLp 2 (fun k : Fin n ↦
      if hk : k.val = 0 then (0 : ℂ) else v ⟨k.val - 1, by omega⟩)) k‖ ^ 2
    change ∑ k : Fin n, f k = ∑ j : Fin (n - 1), ‖v j‖ ^ 2
    rw [← Fintype.sum_equiv e (fun j ↦ f (e j)) f (fun _ ↦ rfl), Fin.sum_univ_succ]
    have h0 : f (e 0) = 0 := by simp [f, e]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : (e j.succ).val ≠ 0 := by simp [e]
    have hidx : (⟨(e j.succ).val - 1, by omega⟩ : Fin (n - 1)) = j := by ext; simp [e]
    simp [f, hsucc, hidx]

theorem embedTail_apply {n : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℂ (Fin (n - 1))) (k : Fin n) :
    embedTail hn v k = if hk : k.val = 0 then 0 else v ⟨k.val - 1, by omega⟩ := by rfl

@[simp]
theorem embedTail_zero_coord {n : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℂ (Fin (n - 1))) :
    embedTail hn v ⟨0, hn⟩ = 0 := by
  simp [embedTail_apply]

@[simp]
theorem embedTail_succ_coord {n : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℂ (Fin (n - 1)))
    (m : Fin (n - 1)) :
    embedTail hn v ⟨m.val + 1, by omega⟩ = v m := by
  simp [embedTail_apply]

@[simp]
theorem inner_single_zero_embedTail {n : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℂ (Fin (n - 1))) :
    inner ℂ (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)) (embedTail hn v) = 0 := by
  rw [EuclideanSpace.inner_single_left]; simp

@[simp]
theorem inner_embedTail_single_zero {n : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℂ (Fin (n - 1))) :
    inner ℂ (embedTail hn v) (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)) = 0 := by
  rw [EuclideanSpace.inner_single_right]; simp

private theorem orthonormal_insert_single_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (w : ∀ j : Fin n, j ≠ i → EuclideanSpace ℂ (Fin (n - 1)))
    (hw : Orthonormal ℂ (fun j : { j : Fin n // j ≠ i } ↦ w j.1 j.2)) :
    Orthonormal ℂ (fun j : Fin n ↦
      if hj : j = i then EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ) else embedTail hn (w j hj)) := by
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · dsimp only; split_ifs with hji
    · simp
    · rw [(embedTail hn).norm_map]; exact hw.norm_eq_one ⟨j, hji⟩
  · dsimp only; split_ifs with h₁ h₂ h₂
    · exact False.elim (hj (h₁.trans h₂.symm))
    · exact inner_single_zero_embedTail hn _
    · exact inner_embedTail_single_zero hn _
    · rw [(embedTail hn).inner_map_map]
      exact hw.inner_eq_zero (show (⟨j₁, h₁⟩ : { j : Fin n // j ≠ i }) ≠ ⟨j₂, h₂⟩ from
        fun h ↦ hj (congrArg Subtype.val h))

/-- Adjoin a common diagonal unit vector `e_0` to a punctured orthonormal array `V` of order `n`
to obtain a quantum Latin square of order `n`. -/
@[nolint defsWithUnderscore]
noncomputable def diagonalExtension {n : ℕ} (hn : 1 ≤ n)
    (V : PuncturedOrthonormalArray ℂ n) : QuantumLatinSquare n where
  entries i j :=
    if hij : i = j then EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
    else embedTail hn (V.entries i j hij)
  row_orthonormal i := by
    convert orthonormal_insert_single_zero hn i (fun j hj ↦ V.entries i j hj.symm)
      (V.row_orthonormal i) using 2 with j
    split_ifs with hji hij hij
    · rfl
    · exact False.elim (hij hji.symm)
    · exact False.elim (hji hij.symm)
    · rfl
  col_orthonormal j :=
    orthonormal_insert_single_zero hn j (fun i hi ↦ V.entries i j hi) (V.col_orthonormal j)

theorem diagonalExtension_apply {n : ℕ} (hn : 1 ≤ n)
    (V : PuncturedOrthonormalArray ℂ n) (i j : Fin n) :
    diagonalExtension hn V i j =
      if hij : i = j then EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
      else embedTail hn (V.entries i j hij) := by rfl

@[simp]
theorem diagonalExtension_diag {n : ℕ} (hn : 1 ≤ n)
    (V : PuncturedOrthonormalArray ℂ n) (i : Fin n) :
    diagonalExtension hn V i i = EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ) := by
  simp [diagonalExtension_apply hn V]

@[simp]
theorem diagonalExtension_offDiag {n : ℕ} (hn : 1 ≤ n)
    (V : PuncturedOrthonormalArray ℂ n) {i j : Fin n} (hij : i ≠ j) :
    diagonalExtension hn V i j = embedTail hn (V.entries i j hij) := by
  simp [diagonalExtension_apply hn V, hij]

/-- The ray cardinality of `diagonalExtension hn V` equals `1 + V.offDiagRayCard`. -/
theorem diagonalExtension_card {n : ℕ} (hn : 1 ≤ n) (V : PuncturedOrthonormalArray ℂ n) :
    (diagonalExtension hn V).card = 1 + V.offDiagRayCard := by
  classical
  let Φ := diagonalExtension hn V
  let d : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
  have hd : d ≠ 0 := by simp [d]
  let r₀ : Projectivization ℂ (EuclideanSpace ℂ (Fin n)) := Projectivization.mk ℂ d hd
  let embRay : Projectivization ℂ (EuclideanSpace ℂ (Fin (n - 1))) →
      Projectivization ℂ (EuclideanSpace ℂ (Fin n)) :=
    Projectivization.map (embedTail hn).toLinearMap (embedTail hn).injective
  have hr₀_not_mem : ∀ q, embRay q ≠ r₀ := by
    intro q hq
    induction q using Projectivization.ind with | h v hv =>
    dsimp only [embRay] at hq
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff' ℂ] at hq
    rcases hq with ⟨a, ha⟩
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦ w ⟨0, hn⟩) ha
    simp only [PiLp.smul_apply, d, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      LinearIsometry.coe_toLinearMap, embedTail_zero_coord] at h0
    rw [h0, zero_smul] at ha
    exact hv ((embedTail hn).injective (ha.symm.trans (map_zero (embedTail hn)).symm))
  let S_Φ := Finset.univ.image fun p : Fin n × Fin n ↦
    Projectivization.mk ℂ (Φ p.1 p.2) (Φ.entry_ne_zero p.1 p.2)
  let S_V := Finset.univ.image fun p : { p : Fin n × Fin n // p.1 ≠ p.2 } ↦
    Projectivization.mk ℂ (V.entries p.1.1 p.1.2 p.2) (V.entry_ne_zero p.1.1 p.1.2 p.2)
  have hS : S_Φ = insert r₀ (S_V.image embRay) := by
    ext r
    simp only [S_Φ, S_V, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      by_cases hij : i = j
      · subst hij; exact Or.inl (by simp [Φ, r₀, d])
      · exact Or.inr ⟨Projectivization.mk ℂ (V.entries i j hij) (V.entry_ne_zero i j hij),
          ⟨⟨(i, j), hij⟩, rfl⟩, by simp [embRay, Projectivization.map_mk, Φ, hij]⟩
    · rintro (rfl | ⟨q, ⟨p, rfl⟩, rfl⟩)
      · exact ⟨(⟨0, hn⟩, ⟨0, hn⟩), by simp [Φ, r₀, d]⟩
      · exact ⟨p.1, by simp [embRay, Projectivization.map_mk, Φ, p.2]⟩
  have hr₀_not_img : r₀ ∉ S_V.image embRay := by
    rw [Finset.mem_image]; rintro ⟨q, _, hq⟩; exact hr₀_not_mem q hq
  rw [Φ.card_def, V.offDiagRayCard_def]
  change S_Φ.card = 1 + S_V.card
  rw [hS, Finset.card_insert_of_notMem hr₀_not_img,
    Finset.card_image_of_injective _
      (Projectivization.map_injective (embedTail hn).toLinearMap (embedTail hn).injective),
    Nat.add_comm]

/-- The diagonal extension of a real punctured orthonormal array is a real quantum Latin
square. -/
theorem diagonalExtension_isReal {n : ℕ} (hn : 1 ≤ n) (V : PuncturedOrthonormalArray ℝ n) :
    (diagonalExtension hn V.toComplex).IsReal := by
  intro i j k
  rw [diagonalExtension_apply hn V.toComplex]
  split_ifs with hij
  · simp only [PiLp.single_apply]; split_ifs <;> simp
  · rw [embedTail_apply]; split_ifs <;> rfl

/-! ### Recovery of one missing punctured column -/

private noncomputable def frameMatrix {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {d : ℕ}
    (b : ι → EuclideanSpace 𝕜 (Fin d)) : Matrix (Fin d) (Fin d) 𝕜 :=
  Matrix.of fun r s ↦ ∑ a : ι, b a r * star (b a s)

private theorem frameMatrix_eq_mul_star {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {d : ℕ}
    (e : Fin d ≃ ι) (b : ι → EuclideanSpace 𝕜 (Fin d)) :
    frameMatrix b = (Matrix.of fun r c ↦ b (e c) r) * star (Matrix.of fun r c ↦ b (e c) r) := by
  ext r s
  simp only [frameMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  exact (Fintype.sum_equiv e (fun c ↦ b (e c) r * star (b (e c) s))
    (fun a ↦ b a r * star (b a s)) (fun _ ↦ rfl)).symm

private theorem frameMatrix_eq_one_of_orthonormal {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] {d : ℕ} (hcard : Fintype.card ι = d)
    {b : ι → EuclideanSpace 𝕜 (Fin d)} (hb : Orthonormal 𝕜 b) :
    frameMatrix b = 1 := by
  classical
  let e : Fin d ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let U : Matrix (Fin d) (Fin d) 𝕜 := Matrix.of fun r c ↦ b (e c) r
  have hUU : star U * U = 1 := by
    ext c₁ c₂
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ r : Fin d, Uᴴ c₁ r * U r c₂ = inner 𝕜 (b (e c₁)) (b (e c₂)) := by
      simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hb (e c₁) (e c₂)]
    simp [e.injective.eq_iff]
  rw [frameMatrix_eq_mul_star e b]
  exact Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hUU)

private theorem pairwise_inner_zero_of_frameMatrix_eq_one {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] {d : ℕ} (hcard : Fintype.card ι = d)
    {b : ι → EuclideanSpace 𝕜 (Fin d)} (hframe : frameMatrix b = 1) :
    Pairwise fun a₁ a₂ ↦ inner 𝕜 (b a₁) (b a₂) = 0 := by
  classical
  let e : Fin d ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let U : Matrix (Fin d) (Fin d) 𝕜 := Matrix.of fun r c ↦ b (e c) r
  have hUU' : U * star U = 1 := by rw [← frameMatrix_eq_mul_star e b, hframe]
  have hUU : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hUU')
  intro a₁ a₂ ha
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ M (e.symm a₁) (e.symm a₂)) hUU
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
    e.symm.injective.eq_iff, ha, ↓reduceIte] at hentry
  have hinner : inner 𝕜 (b a₁) (b a₂) = ∑ r : Fin d, Uᴴ (e.symm a₁) r * U r (e.symm a₂) := by
    simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hinner, hentry]

private theorem sum_subtype_ne_dite {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a : α) (f : ∀ x : α, x ≠ a → β) :
    (∑ x : { x : α // x ≠ a }, f x.1 x.2) = ∑ x : α, if hx : x ≠ a then f x hx else 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    dite_eq_right_iff.mpr (fun h ↦ False.elim (h rfl)), zero_add]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, Finset.ne_of_mem_erase hx⟩, Finset.mem_univ _, rfl⟩)
    fun x _ ↦ by
      split_ifs with hx
      · rfl
      · exact False.elim (hx x.2)

private theorem punctured_missing_column_aux {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : ∀ i j : Fin n, i ≠ j → EuclideanSpace 𝕜 (Fin (n - 1)))
    (hnorm : ∀ i j (hij : i ≠ j), ‖v i j hij‖ = 1)
    (hrow : ∀ i : Fin n,
      Orthonormal 𝕜 (fun j : { j : Fin n // j ≠ i } ↦ v i j.1 j.2.symm))
    (j₀ : Fin n)
    (hcol : ∀ j : Fin n, j ≠ j₀ →
      Orthonormal 𝕜 (fun i : { i : Fin n // i ≠ j } ↦ v i.1 j i.2)) :
    Orthonormal 𝕜 (fun i : { i : Fin n // i ≠ j₀ } ↦ v i.1 j₀ i.2) := by
  classical
  let rowFrame : Fin n → Matrix (Fin (n - 1)) (Fin (n - 1)) 𝕜 :=
    fun i ↦ frameMatrix (fun j : { j : Fin n // j ≠ i } ↦ v i j.1 j.2.symm)
  let colFrame : Fin n → Matrix (Fin (n - 1)) (Fin (n - 1)) 𝕜 :=
    fun j ↦ frameMatrix (fun i : { i : Fin n // i ≠ j } ↦ v i.1 j i.2)
  have hsum_eq : ∑ i : Fin n, rowFrame i = ∑ j : Fin n, colFrame j := by
    ext r s
    simp only [rowFrame, colFrame, frameMatrix, Matrix.sum_apply, Matrix.of_apply]
    let term : Fin n → Fin n → 𝕜 := fun i j ↦
      if hij : i ≠ j then v i j hij r * star (v i j hij s) else 0
    have hrow_ite : ∀ i : Fin n,
        (∑ j : { j : Fin n // j ≠ i }, v i j.1 j.2.symm r * star (v i j.1 j.2.symm s)) =
          ∑ j : Fin n, term i j := fun i ↦ by
      rw [sum_subtype_ne_dite i (fun j hj ↦ v i j hj.symm r * star (v i j hj.symm s))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact False.elim (h₂ h₁.symm)
      · exact False.elim (h₁ h₂.symm)
      · rfl
    simp_rw [hrow_ite, fun j ↦ sum_subtype_ne_dite j (fun i hi ↦ v i j hi r * star (v i j hi s))]
    exact Finset.sum_comm
  have hj₀_one : colFrame j₀ = 1 := by
    have hrow_one : ∀ i : Fin n, rowFrame i = 1 := fun i ↦
      frameMatrix_eq_one_of_orthonormal (card_subtype_ne_fin n i) (hrow i)
    have h1 : (∑ _i : Fin n, (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) 𝕜)) =
        ∑ j : Fin n, colFrame j := by simpa only [hrow_one] using hsum_eq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ colFrame (Finset.mem_univ j₀),
      Finset.sum_congr rfl fun j hj ↦
        frameMatrix_eq_one_of_orthonormal (card_subtype_ne_fin n j)
          (hcol j (Finset.ne_of_mem_erase hj))] at h1
    exact (add_right_cancel h1).symm
  exact ⟨fun i ↦ hnorm i.1 j₀ i.2,
    pairwise_inner_zero_of_frameMatrix_eq_one (card_subtype_ne_fin n j₀) hj₀_one⟩

/-- If every punctured row and all but one punctured column of an off-diagonal array of unit
vectors in `ℂ^{n-1}` are orthonormal, then the remaining punctured column is also orthonormal. -/
theorem punctured_missing_column {n : ℕ}
    (v : ∀ i j : Fin n, i ≠ j → EuclideanSpace ℂ (Fin (n - 1)))
    (hnorm : ∀ i j (hij : i ≠ j), ‖v i j hij‖ = 1)
    (hrow : ∀ i : Fin n,
      Orthonormal ℂ (fun j : { j : Fin n // j ≠ i } ↦ v i j.1 j.2.symm))
    (j₀ : Fin n)
    (hcol : ∀ j : Fin n, j ≠ j₀ →
      Orthonormal ℂ (fun i : { i : Fin n // i ≠ j } ↦ v i.1 j i.2)) :
    Orthonormal ℂ (fun i : { i : Fin n // i ≠ j₀ } ↦ v i.1 j₀ i.2) :=
  punctured_missing_column_aux v hnorm hrow j₀ hcol

/-- Real version of `punctured_missing_column`: if every punctured row and all but one punctured
column of an off-diagonal array of unit vectors in `ℝ^{n-1}` are orthonormal, then the remaining
punctured column is also orthonormal. -/
theorem punctured_missing_column_real {n : ℕ}
    (v : ∀ i j : Fin n, i ≠ j → EuclideanSpace ℝ (Fin (n - 1)))
    (hnorm : ∀ i j (hij : i ≠ j), ‖v i j hij‖ = 1)
    (hrow : ∀ i : Fin n,
      Orthonormal ℝ (fun j : { j : Fin n // j ≠ i } ↦ v i j.1 j.2.symm))
    (j₀ : Fin n)
    (hcol : ∀ j : Fin n, j ≠ j₀ →
      Orthonormal ℝ (fun i : { i : Fin n // i ≠ j } ↦ v i.1 j i.2)) :
    Orthonormal ℝ (fun i : { i : Fin n // i ≠ j₀ } ↦ v i.1 j₀ i.2) :=
  punctured_missing_column_aux v hnorm hrow j₀ hcol

end Papers.arxiv_2608_12607

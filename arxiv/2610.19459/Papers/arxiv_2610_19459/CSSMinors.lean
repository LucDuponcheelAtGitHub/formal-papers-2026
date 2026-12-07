module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19459.InvariantRank
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# CSS Codes from Polynomial Matrix Minors

This module formalizes the CSS code orthogonality condition, dimension formula, logical distance
definitions, minor-based
kernel vector construction (Lemma 1), minor CSS code
theorem and exact dimension formula for `L = J_X + 1` (Theorem 2), and submatrix supercode and
generalized bicycle observations (Remark 3) of Section II of Nourozi, Smarandache, and Mitchell,
*Quantum LDPC Codes from
Polynomial Minors* (`arXiv:2610.19459v1`).

## Main declarations

* `Papers.arxiv_2610_19459.binaryCSSOrthogonal_iff` &
  `Papers.arxiv_2610_19459.cssOrthogonal_iff`: equivalence of `H_X * H_Zᵀ = 0`,
  `C_Z^\perp \le C_X`, `C_X^\perp \le C_Z`, and `H_X * polyMatrixTranspose N H_Z = 0`.
* `Papers.arxiv_2610_19459.cssDimension`: CSS code dimension
  `k = |L| \cdot N - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)`.
* `Papers.arxiv_2610_19459.cssDistX`, `Papers.arxiv_2610_19459.cssDistZ`, &
  `Papers.arxiv_2610_19459.cssDist`: X-type, Z-type, and minimum CSS logical distances.
* `Papers.arxiv_2610_19459.minorKernelVec` &
  `mulVec_minorKernelVec_eq_zero`: Lemma 1, kernel vectors constructed from `J \times J` minors of
  a `(J + 1)`-column subset.
* `Papers.arxiv_2610_19459.minorsCheckMatrix`,
  `Papers.arxiv_2610_19459.minorsCode_orthogonal`,
  `Papers.arxiv_2610_19459.minorsCode_dimension_pos`, &
  `Papers.arxiv_2610_19459.minorsCode_dimension_eq_of_succ`: Theorem 2 and
  its `L = J_X + 1` dimension formula.
* `Papers.arxiv_2610_19459.remark3_submatrix_supercode` &
  `Papers.arxiv_2610_19459.remark3_generalized_bicycle`: Remark 3, row-subset
  supercodes and generalized bicycle codes as instances of Theorem 2.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Section II:
  Eq. (5), Lemma 1, Theorem 2,
  and Remark 3.

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. CSS orthogonality and distance -/

/-- Binary CSS orthogonality (Eq. (5) context): for binary parity-check matrices
`H_X` and `H_Z`, `H_X * H_Zᵀ = 0` holds iff `C_Z^\perp \le C_X` and `C_X^\perp \le C_Z`, where
`C_X = H_X.checkedBy` and `C_Z = H_Z.checkedBy`. -/
theorem binaryCSSOrthogonal_iff {ι ρ_X ρ_Z : Type*} [Fintype ι] [Finite ρ_X] [Finite ρ_Z]
    (H_X : Matrix ρ_X ι (ZMod 2)) (H_Z : Matrix ρ_Z ι (ZMod 2)) :
    H_X * H_Zᵀ = 0 ↔
      Submodule.euclideanDual H_Z.checkedBy ≤ H_X.checkedBy ∧
        Submodule.euclideanDual H_X.checkedBy ≤ H_Z.checkedBy := by
  let _ := Fintype.ofFinite ρ_X
  let _ := Fintype.ofFinite ρ_Z
  have hZ : Submodule.euclideanDual H_Z.checkedBy = H_Z.generatedBy := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  have hX : Submodule.euclideanDual H_X.checkedBy = H_X.generatedBy := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  rw [← Matrix.generatedBy_le_checkedBy_iff, hZ, hX]
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy] at h ⊢
  exact Submodule.le_euclideanDual_comm.mp h

/-- Number of encoded qubits `k = n - \mathrm{finrank}(\mathrm{row}(H_X)) -
\mathrm{finrank}(\mathrm{row}(H_Z))` of a binary CSS code. -/
@[expose] noncomputable def binaryCSSDimension {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_X]
    [Fintype ρ_Z] (H_X : Matrix ρ_X ι (ZMod 2)) (H_Z : Matrix ρ_Z ι (ZMod 2)) : ℕ :=
  Fintype.card ι - Module.finrank (ZMod 2) H_X.generatedBy -
    Module.finrank (ZMod 2) H_Z.generatedBy

/-- Rank formulation `k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)` of
`binaryCSSDimension`. -/
theorem binaryCSSDimension_eq_sub_rank {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_X] [Fintype ρ_Z]
    (H_X : Matrix ρ_X ι (ZMod 2)) (H_Z : Matrix ρ_Z ι (ZMod 2)) :
    binaryCSSDimension H_X H_Z = Fintype.card ι - H_X.rank - H_Z.rank := by
  rw [binaryCSSDimension, Matrix.finrank_generatedBy, Matrix.finrank_generatedBy]

/-- X-type logical distance `d_X = \min \{ \mathrm{wt}(u) \mid u \in \ker H_Z \setminus
\mathrm{row}(H_X) \}` of a binary CSS code. -/
noncomputable def binaryCSSDistX {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_X]
    (H_X : Matrix ρ_X ι (ZMod 2)) (H_Z : Matrix ρ_Z ι (ZMod 2)) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ H_Z.checkedBy, u ∉ H_X.generatedBy ∧ hammingNorm u = d}

/-- Z-type logical distance `d_Z = \min \{ \mathrm{wt}(u) \mid u \in \ker H_X \setminus
\mathrm{row}(H_Z) \}` of a binary CSS code. -/
noncomputable def binaryCSSDistZ {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_Z]
    (H_X : Matrix ρ_X ι (ZMod 2)) (H_Z : Matrix ρ_Z ι (ZMod 2)) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ H_X.checkedBy, u ∉ H_Z.generatedBy ∧ hammingNorm u = d}

/-- Minimum logical distance `d = \min(d_X, d_Z)` of a binary CSS code. -/
noncomputable def binaryCSSDist {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_X] [Fintype ρ_Z]
    (H_X : Matrix ρ_X ι (ZMod 2)) (H_Z : Matrix ρ_Z ι (ZMod 2)) : ℕ :=
  min (binaryCSSDistX H_X H_Z) (binaryCSSDistZ H_X H_Z)

/-- Upper bound on `binaryCSSDistX` from an X-type logical operator. -/
theorem binaryCSSDistX_le {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_X]
    {H_X : Matrix ρ_X ι (ZMod 2)} {H_Z : Matrix ρ_Z ι (ZMod 2)} {u : ι → ZMod 2}
    (huZ : u ∈ H_Z.checkedBy) (huX : u ∉ H_X.generatedBy) :
    binaryCSSDistX H_X H_Z ≤ hammingNorm u :=
  Nat.sInf_le ⟨u, huZ, huX, rfl⟩

/-- Upper bound on `binaryCSSDistZ` from a Z-type logical operator. -/
theorem binaryCSSDistZ_le {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_Z]
    {H_X : Matrix ρ_X ι (ZMod 2)} {H_Z : Matrix ρ_Z ι (ZMod 2)} {u : ι → ZMod 2}
    (huX : u ∈ H_X.checkedBy) (huZ : u ∉ H_Z.generatedBy) :
    binaryCSSDistZ H_X H_Z ≤ hammingNorm u :=
  Nat.sInf_le ⟨u, huX, huZ, rfl⟩

/-- Lower bound on `binaryCSSDistX` when logical operators exist and none has weight `< d`. -/
theorem le_binaryCSSDistX {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_X]
    {H_X : Matrix ρ_X ι (ZMod 2)} {H_Z : Matrix ρ_Z ι (ZMod 2)} {d : ℕ}
    (hne : ∃ u₀ ∈ H_Z.checkedBy, u₀ ∉ H_X.generatedBy)
    (hlb : ∀ u ∈ H_Z.checkedBy, u ∉ H_X.generatedBy → d ≤ hammingNorm u) :
    d ≤ binaryCSSDistX H_X H_Z := by
  obtain ⟨u₀, hu₀Z, hu₀X⟩ := hne
  refine le_csInf ⟨hammingNorm u₀, u₀, hu₀Z, hu₀X, rfl⟩ ?_
  rintro _ ⟨u, huZ, huX, rfl⟩
  exact hlb u huZ huX

/-- Lower bound on `binaryCSSDistZ` when logical operators exist and none has weight `< d`. -/
theorem le_binaryCSSDistZ {ι ρ_X ρ_Z : Type*} [Fintype ι] [Fintype ρ_Z]
    {H_X : Matrix ρ_X ι (ZMod 2)} {H_Z : Matrix ρ_Z ι (ZMod 2)} {d : ℕ}
    (hne : ∃ u₀ ∈ H_X.checkedBy, u₀ ∉ H_Z.generatedBy)
    (hlb : ∀ u ∈ H_X.checkedBy, u ∉ H_Z.generatedBy → d ≤ hammingNorm u) :
    d ≤ binaryCSSDistZ H_X H_Z := by
  obtain ⟨u₀, hu₀X, hu₀Z⟩ := hne
  refine le_csInf ⟨hammingNorm u₀, u₀, hu₀X, hu₀Z, rfl⟩ ?_
  rintro _ ⟨u, huX, huZ, rfl⟩
  exact hlb u huX huZ

/-- `blockCirculant N H = 0` iff `H = 0`. -/
theorem blockCirculant_eq_zero_iff (N : ℕ) [NeZero N] {J L : Type*}
    (H : Matrix J L (PolyQuotRing N)) :
    blockCirculant N H = 0 ↔ H = 0 := by
  constructor
  · intro h
    ext j l
    apply polyCirculant_injective N
    ext r c
    have h0 : (0 : Matrix J L (PolyQuotRing N)) j l = 0 := rfl
    rw [h0, polyCirculant_zero, Matrix.zero_apply]
    exact congrFun (congrFun h (j, r)) (l, c)
  · rintro rfl
    exact blockCirculant_zero N

/-- Polynomial-matrix CSS orthogonality equivalence (Eq. (5) context):
`(blockCirculant N H_X) * (blockCirculant N H_Z)ᵀ = 0` holds iff
`H_X * polyMatrixTranspose N H_Z = 0`, iff `C_Z^\perp \le C_X`, and iff `C_X^\perp \le C_Z`, where
`C_X = (blockCirculant N H_X).checkedBy` and `C_Z = (blockCirculant N H_Z).checkedBy`. -/
theorem cssOrthogonal_iff (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Finite J_X] [Finite J_Z] [Fintype L]
    (H_X : Matrix J_X L (PolyQuotRing N)) (H_Z : Matrix J_Z L (PolyQuotRing N)) :
    blockCirculant N H_X * (blockCirculant N H_Z)ᵀ = 0 ↔
      H_X * polyMatrixTranspose N H_Z = 0 ∧
        Submodule.euclideanDual (blockCirculant N H_Z).checkedBy ≤
          (blockCirculant N H_X).checkedBy ∧
        Submodule.euclideanDual (blockCirculant N H_X).checkedBy ≤
          (blockCirculant N H_Z).checkedBy := by
  let _ := Fintype.ofFinite J_X
  let _ := Fintype.ofFinite J_Z
  have hmul : blockCirculant N H_X * (blockCirculant N H_Z)ᵀ =
      blockCirculant N (H_X * polyMatrixTranspose N H_Z) := by
    rw [← blockCirculant_polyMatrixTranspose, blockCirculant_mul]
  have hpoly : blockCirculant N H_X * (blockCirculant N H_Z)ᵀ = 0 ↔
      H_X * polyMatrixTranspose N H_Z = 0 := by
    rw [hmul, blockCirculant_eq_zero_iff]
  have hdual := binaryCSSOrthogonal_iff (blockCirculant N H_X) (blockCirculant N H_Z)
  exact ⟨fun h ↦ ⟨hpoly.mp h, hdual.mp h⟩, fun h ↦ hpoly.mpr h.1⟩

/-- CSS code dimension `k = |L \times \mathrm{Fin}\,N| - \mathrm{finrank}(\mathrm{row}(H_X)) -
\mathrm{finrank}(\mathrm{row}(H_Z))` for polynomial parity-check matrices `H_X, H_Z` over `R_N`. -/
@[expose] noncomputable def cssDimension (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Fintype J_X] [Fintype J_Z] [Fintype L]
    (H_X : Matrix J_X L (PolyQuotRing N)) (H_Z : Matrix J_Z L (PolyQuotRing N)) : ℕ :=
  binaryCSSDimension (blockCirculant N H_X) (blockCirculant N H_Z)

/-- Defining equation for `cssDimension`. -/
theorem cssDimension_def (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Fintype J_X] [Fintype J_Z] [Fintype L]
    (H_X : Matrix J_X L (PolyQuotRing N)) (H_Z : Matrix J_Z L (PolyQuotRing N)) :
    cssDimension N H_X H_Z =
      Fintype.card (L × Fin N) -
        Module.finrank (ZMod 2) (blockCirculant N H_X).generatedBy -
        Module.finrank (ZMod 2) (blockCirculant N H_Z).generatedBy := rfl

/-- Rank formula `k = |L| \cdot N - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)` for `cssDimension`. -/
theorem cssDimension_eq_sub_rank (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Fintype J_X] [Fintype J_Z] [Fintype L]
    (H_X : Matrix J_X L (PolyQuotRing N)) (H_Z : Matrix J_Z L (PolyQuotRing N)) :
    cssDimension N H_X H_Z =
      Fintype.card L * N - (blockCirculant N H_X).rank - (blockCirculant N H_Z).rank := by
  rw [cssDimension_def, Fintype.card_prod, Fintype.card_fin,
    Matrix.finrank_generatedBy, Matrix.finrank_generatedBy]

/-- X-type logical distance `d_X = \min \{ \mathrm{wt}(u) \mid u \in \ker H_Z \setminus
\mathrm{row}(H_X) \}` of the CSS code for `H_X, H_Z`. -/
noncomputable def cssDistX (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Fintype J_X] [Fintype L]
    (H_X : Matrix J_X L (PolyQuotRing N)) (H_Z : Matrix J_Z L (PolyQuotRing N)) : ℕ :=
  binaryCSSDistX (blockCirculant N H_X) (blockCirculant N H_Z)

/-- Z-type logical distance `d_Z = \min \{ \mathrm{wt}(u) \mid u \in \ker H_X \setminus
\mathrm{row}(H_Z) \}` of the CSS code for `H_X, H_Z`. -/
noncomputable def cssDistZ (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Fintype J_Z] [Fintype L]
    (H_X : Matrix J_X L (PolyQuotRing N)) (H_Z : Matrix J_Z L (PolyQuotRing N)) : ℕ :=
  binaryCSSDistZ (blockCirculant N H_X) (blockCirculant N H_Z)

/-- Minimum logical distance `d = \min(d_X, d_Z)` of the CSS code for `H_X, H_Z`. -/
noncomputable def cssDist (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Fintype J_X] [Fintype J_Z] [Fintype L]
    (H_X : Matrix J_X L (PolyQuotRing N)) (H_Z : Matrix J_Z L (PolyQuotRing N)) : ℕ :=
  min (cssDistX N H_X H_Z) (cssDistZ N H_X H_Z)

/-- Upper bound on `cssDistX` from an explicit X-type logical operator. -/
theorem cssDistX_le (N : ℕ) [NeZero N] {J_X J_Z L : Type*} [Fintype J_X] [Fintype L]
    {H_X : Matrix J_X L (PolyQuotRing N)} {H_Z : Matrix J_Z L (PolyQuotRing N)}
    {u : L × Fin N → ZMod 2} (huZ : u ∈ (blockCirculant N H_Z).checkedBy)
    (huX : u ∉ (blockCirculant N H_X).generatedBy) : cssDistX N H_X H_Z ≤ hammingNorm u :=
  binaryCSSDistX_le huZ huX

/-- Upper bound on `cssDistZ` from an explicit Z-type logical operator. -/
theorem cssDistZ_le (N : ℕ) [NeZero N] {J_X J_Z L : Type*} [Fintype J_Z] [Fintype L]
    {H_X : Matrix J_X L (PolyQuotRing N)} {H_Z : Matrix J_Z L (PolyQuotRing N)}
    {u : L × Fin N → ZMod 2} (huX : u ∈ (blockCirculant N H_X).checkedBy)
    (huZ : u ∉ (blockCirculant N H_Z).generatedBy) : cssDistZ N H_X H_Z ≤ hammingNorm u :=
  binaryCSSDistZ_le huX huZ

/-- Lower bound on `cssDistX` when X-type logical operators exist and none has weight `< d`. -/
theorem le_cssDistX (N : ℕ) [NeZero N] {J_X J_Z L : Type*} [Fintype J_X] [Fintype L]
    {H_X : Matrix J_X L (PolyQuotRing N)} {H_Z : Matrix J_Z L (PolyQuotRing N)} {d : ℕ}
    (hne : ∃ u₀ ∈ (blockCirculant N H_Z).checkedBy, u₀ ∉ (blockCirculant N H_X).generatedBy)
    (hlb : ∀ u ∈ (blockCirculant N H_Z).checkedBy,
      u ∉ (blockCirculant N H_X).generatedBy → d ≤ hammingNorm u) : d ≤ cssDistX N H_X H_Z :=
  le_binaryCSSDistX hne hlb

/-- Lower bound on `cssDistZ` when Z-type logical operators exist and none has weight `< d`. -/
theorem le_cssDistZ (N : ℕ) [NeZero N] {J_X J_Z L : Type*} [Fintype J_Z] [Fintype L]
    {H_X : Matrix J_X L (PolyQuotRing N)} {H_Z : Matrix J_Z L (PolyQuotRing N)} {d : ℕ}
    (hne : ∃ u₀ ∈ (blockCirculant N H_X).checkedBy, u₀ ∉ (blockCirculant N H_Z).generatedBy)
    (hlb : ∀ u ∈ (blockCirculant N H_X).checkedBy,
      u ∉ (blockCirculant N H_Z).generatedBy → d ≤ hammingNorm u) : d ≤ cssDistZ N H_X H_Z :=
  le_binaryCSSDistZ hne hlb

/-- Lower bound on `cssDist` from lower bounds on `cssDistX` and `cssDistZ`. -/
theorem le_cssDist (N : ℕ) [NeZero N] {J_X J_Z L : Type*}
    [Fintype J_X] [Fintype J_Z] [Fintype L]
    {H_X : Matrix J_X L (PolyQuotRing N)} {H_Z : Matrix J_Z L (PolyQuotRing N)} {d : ℕ}
    (hdX : d ≤ cssDistX N H_X H_Z) (hdZ : d ≤ cssDistZ N H_X H_Z) : d ≤ cssDist N H_X H_Z :=
  le_min hdX hdZ

/-! ### 2. Lemma 1: minor kernel vectors -/

/-- Minor-based kernel vector `c_S(x) \in R_N^L` for `H : Matrix (Fin J) (Fin L) (PolyQuotRing N)`
and a `(J + 1)`-element column subset `S \subseteq \mathrm{Fin}\,L`: `c_{S, i} = \det
H_{\mathrm{univ}, S \setminus \{i\}}`
if `i \in S`, and `0` otherwise. -/
noncomputable def minorKernelVec {N J L : ℕ}
    (H : Matrix (Fin J) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J + 1) : Fin L → PolyQuotRing N :=
  fun i ↦ if hi : i ∈ S then
    minorDet (i := J) H Finset.univ (S.erase i) (Finset.card_fin J)
      (by rw [Finset.card_erase_of_mem hi, hS]; exact Nat.add_sub_cancel J 1)
  else 0

/-- Entry of `minorKernelVec H S hS` at `i \in S`. -/
@[simp]
theorem minorKernelVec_apply_of_mem {N J L : ℕ}
    (H : Matrix (Fin J) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J + 1) {i : Fin L} (hi : i ∈ S) :
    minorKernelVec H S hS i =
      minorDet (i := J) H Finset.univ (S.erase i) (Finset.card_fin J)
        (by rw [Finset.card_erase_of_mem hi, hS]; exact Nat.add_sub_cancel J 1) := by
  simp [minorKernelVec, hi]

/-- Entry of `minorKernelVec H S hS` at `i \notin S`. -/
@[simp]
theorem minorKernelVec_apply_of_notMem {N J L : ℕ}
    (H : Matrix (Fin J) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J + 1) {i : Fin L} (hi : i ∉ S) :
    minorKernelVec H S hS i = 0 := by
  simp [minorKernelVec, hi]

private lemma neg_one_eq_one_polyQuotRing (N : ℕ) : (-1 : PolyQuotRing N) = 1 := by
  rw [← map_one (polyQuotMk N), ← map_neg, CharTwo.neg_eq]

private lemma orderEmbOfFin_univ_apply {J : ℕ} (h : (Finset.univ : Finset (Fin J)).card = J)
    (a : Fin J) :
    (Finset.univ : Finset (Fin J)).orderEmbOfFin h a = a := by
  cases J with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hlt : ∀ x y : Fin (m + 1), x < y →
        ((Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin h x : ℕ) <
          ((Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin h y : ℕ) :=
      fun _ _ hxy ↦ (Finset.univ.orderEmbOfFin h).strictMono hxy
    have hge : ∀ x : Fin (m + 1),
        (x : ℕ) ≤ ((Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin h x : ℕ) := by
      intro x
      induction x using Fin.inductionOn with
      | zero => exact Nat.zero_le _
      | succ x ih =>
        have h1 := hlt x.castSucc x.succ (Fin.castSucc_lt_succ (n := m))
        simp only [Fin.val_castSucc, Fin.val_succ] at ih h1 ⊢
        omega
    have hle : ∀ x : Fin (m + 1),
        ((Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin h x : ℕ) ≤ (x : ℕ) := by
      intro x
      obtain ⟨d, hd⟩ : ∃ d, m = (x : ℕ) + d := ⟨m - (x : ℕ), by omega⟩
      induction d generalizing x with
      | zero =>
        have hx := ((Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin h x).isLt
        omega
      | succ d ih =>
        let x' : Fin (m + 1) := ⟨(x : ℕ) + 1, by omega⟩
        have h1 := hlt x x' (Fin.lt_def.mpr (by dsimp [x']; omega))
        have ihx' := ih x' (by dsimp [x']; omega)
        dsimp [x'] at h1 ihx'
        have hge_x := hge x
        omega
    exact Fin.ext (Nat.le_antisymm (hle a) (hge a))

private lemma strictMono_eq_of_surjective {J : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin J → α} (hf : StrictMono f) (hg : StrictMono g)
    (hfsurj : Function.Surjective f) (hgsurj : Function.Surjective g) :
    f = g := by
  funext b
  cases J with
  | zero => exact Fin.elim0 b
  | succ m =>
    induction b using Fin.inductionOn with
    | zero =>
      obtain ⟨m₁, hm₁⟩ := hfsurj (g 0)
      obtain ⟨m₂, hm₂⟩ := hgsurj (f 0)
      have h1 : f 0 ≤ g 0 := hm₁ ▸ hf.monotone (Fin.zero_le m₁)
      have h2 : g 0 ≤ f 0 := hm₂ ▸ hg.monotone (Fin.zero_le m₂)
      exact le_antisymm h1 h2
    | succ b ih =>
      obtain ⟨m₁, hm₁⟩ := hfsurj (g b.succ)
      obtain ⟨m₂, hm₂⟩ := hgsurj (f b.succ)
      have hlt1 : f b.castSucc < f m₁ := by
        rw [ih, hm₁]; exact hg (Fin.castSucc_lt_succ (n := m))
      have hlt2 : g b.castSucc < g m₂ := by
        rw [← ih, hm₂]; exact hf (Fin.castSucc_lt_succ (n := m))
      have hm1_ge : b.succ ≤ m₁ := Nat.succ_le_of_lt (hf.lt_iff_lt.mp hlt1)
      have hm2_ge : b.succ ≤ m₂ := Nat.succ_le_of_lt (hg.lt_iff_lt.mp hlt2)
      have h1 : f b.succ ≤ g b.succ := hm₁ ▸ hf.monotone hm1_ge
      have h2 : g b.succ ≤ f b.succ := hm₂ ▸ hg.monotone hm2_ge
      exact le_antisymm h1 h2

private lemma orderEmbOfFin_erase_orderEmbOfFin_apply {L J : ℕ}
    (S : Finset (Fin L)) (hS : S.card = J + 1) (k : Fin (J + 1))
    (hSk : (S.erase (S.orderEmbOfFin hS k)).card = J) (b : Fin J) :
    (S.erase (S.orderEmbOfFin hS k)).orderEmbOfFin hSk b =
      S.orderEmbOfFin hS (k.succAbove b) := by
  let embS := S.orderEmbOfFin hS
  let T := S.erase (embS k)
  let embT := T.orderEmbOfFin hSk
  have hg_mem : ∀ x : Fin J, embS (k.succAbove x) ∈ T := by
    intro x
    refine Finset.mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne k x (embS.injective h), ?_⟩
    exact Finset.orderEmbOfFin_mem S hS (k.succAbove x)
  let φ : Fin J → T := fun x ↦ ⟨embS (k.succAbove x), hg_mem x⟩
  let ψ : Fin J → T := fun x ↦ ⟨embT x, Finset.orderEmbOfFin_mem T hSk x⟩
  have hφ_strict : StrictMono φ := fun _ _ hxy ↦ embS.strictMono (Fin.strictMono_succAbove k hxy)
  have hψ_strict : StrictMono ψ := fun _ _ hxy ↦ embT.strictMono hxy
  have hcardT : Fintype.card (Fin J) = Fintype.card T := by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hSk.symm
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_strict.injective, hcardT⟩).2
  have hψ_surj : Function.Surjective ψ :=
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_strict.injective, hcardT⟩).2
  have heq := strictMono_eq_of_surjective hφ_strict hψ_strict hφ_surj hψ_surj
  exact (congrArg Subtype.val (congrFun heq b)).symm

/-- Lemma 1: for any `J \times L` polynomial matrix `H`
over `R_N` and any `(J + 1)`-element subset `S \subseteq \mathrm{Fin}\,L`, the minor vector
`minorKernelVec H S hS` lies in `\ker H`. -/
theorem mulVec_minorKernelVec_eq_zero {N J L : ℕ}
    (H : Matrix (Fin J) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J + 1) :
    H *ᵥ minorKernelVec H S hS = 0 := by
  ext r
  rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply]
  simp only [Matrix.row_apply]
  let embS := S.orderEmbOfFin hS
  let B : Matrix (Fin (J + 1)) (Fin (J + 1)) (PolyQuotRing N) :=
    Matrix.of fun row col ↦
      Fin.cases (H r (embS col)) (fun j ↦ H j (embS col)) row
  have hBdet : B.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm (funext fun _ ↦ rfl)
  rw [Matrix.det_succ_row_zero] at hBdet
  have hterm : ∀ k : Fin (J + 1),
      (-1 : PolyQuotRing N) ^ (k : ℕ) * B 0 k * (B.submatrix Fin.succ k.succAbove).det =
        H r (embS k) * minorKernelVec H S hS (embS k) := by
    intro k
    have hsign : (-1 : PolyQuotRing N) ^ (k : ℕ) = 1 := by
      rw [neg_one_eq_one_polyQuotRing, one_pow]
    have hmem : embS k ∈ S := Finset.orderEmbOfFin_mem S hS k
    have hSk : (S.erase (embS k)).card = J := by
      rw [Finset.card_erase_of_mem hmem, hS]
      exact Nat.add_sub_cancel J 1
    have hsub : B.submatrix Fin.succ k.succAbove =
        H.submatrix ((Finset.univ : Finset (Fin J)).orderEmbOfFin (Finset.card_fin J))
          ((S.erase (embS k)).orderEmbOfFin hSk) := by
      ext a b
      simp only [Matrix.submatrix_apply, B, Matrix.of_apply, Fin.cases_succ,
        orderEmbOfFin_univ_apply]
      congr 1
      exact (orderEmbOfFin_erase_orderEmbOfFin_apply S hS k hSk b).symm
    rw [hsign, one_mul, minorKernelVec_apply_of_mem H S hS hmem]
    change H r (embS k) * (B.submatrix Fin.succ k.succAbove).det = _
    rw [hsub]
    rfl
  simp_rw [hterm] at hBdet
  have hsumS : (∑ i : Fin L, H r i * minorKernelVec H S hS i) =
      ∑ i ∈ S, H r i * minorKernelVec H S hS i := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
    rw [minorKernelVec_apply_of_notMem H S hS hi, mul_zero]
  let f : Fin (J + 1) → S := fun k ↦ ⟨embS k, Finset.orderEmbOfFin_mem S hS k⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    embS.injective (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin (J + 1)) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hS.symm
  let e : Fin (J + 1) ≃ S :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  rw [hsumS, ← Finset.sum_coe_sort S (fun i ↦ H r i * minorKernelVec H S hS i)]
  rw [← Fintype.sum_equiv e (fun k ↦ H r (embS k) * minorKernelVec H S hS (embS k))
    (fun x ↦ H r x.1 * minorKernelVec H S hS x.1) (fun _ ↦ rfl)]
  exact hBdet

/-- Taking a minor determinant commutes with the quotient homomorphism `polyQuotMk N`. -/
theorem minorDet_map_polyQuotMk (N : ℕ) {J L i : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X])
    (I : Finset (Fin J)) (K : Finset (Fin L)) (hI : I.card = i) (hK : K.card = i) :
    minorDet (M.map (polyQuotMk N)) I K hI hK = polyQuotMk N (minorDet M I K hI hK) := by
  change ((M.map (polyQuotMk N)).submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)).det =
    polyQuotMk N ((M.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)).det)
  rw [RingHom.map_det (polyQuotMk N)]
  congr 1

/-! ### 3. Theorem 2: CSS codes from polynomial minors -/

/-- Parity-check matrix `H_Z` constructed from the `(J_X + 1)`-column minor kernel vectors of `H_X`
extending a `J_X`-element column subset `S \subseteq \mathrm{Fin}\,L`:
row `i \notin S` is `c_{S \cup \{i\}}^\top`. -/
@[expose] noncomputable def minorsCheckMatrix {N J_X L : ℕ}
    (H_X : Matrix (Fin J_X) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J_X) :
    Matrix {i : Fin L // i ∉ S} (Fin L) (PolyQuotRing N) :=
  Matrix.of fun i j ↦
    polyTranspose N
      (minorKernelVec H_X (insert i.1 S) (by rw [Finset.card_insert_of_notMem i.2, hS]) j)

/-- Entry evaluation of `minorsCheckMatrix`. -/
@[simp]
theorem minorsCheckMatrix_apply {N J_X L : ℕ}
    (H_X : Matrix (Fin J_X) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J_X)
    (i : {i : Fin L // i ∉ S}) (j : Fin L) :
    minorsCheckMatrix H_X S hS i j =
      polyTranspose N
        (minorKernelVec H_X (insert i.1 S) (by rw [Finset.card_insert_of_notMem i.2, hS]) j) :=
  rfl

/-- Polynomial-matrix orthogonality `H_X * polyMatrixTranspose N H_Z = 0` for the minor-based
parity-check matrix `H_Z = minorsCheckMatrix H_X S hS`. -/
theorem minorsCheckMatrix_mul_polyMatrixTranspose_eq_zero {N J_X L : ℕ} [NeZero N]
    (H_X : Matrix (Fin J_X) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J_X) :
    H_X * polyMatrixTranspose N (minorsCheckMatrix H_X S hS) = 0 := by
  ext r i
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hcol : ∀ j : Fin L,
      polyMatrixTranspose N (minorsCheckMatrix H_X S hS) j i =
        minorKernelVec H_X (insert i.1 S) (by rw [Finset.card_insert_of_notMem i.2, hS]) j := by
    intro j
    rw [polyMatrixTranspose_apply, minorsCheckMatrix_apply, polyTranspose_involutive]
  simp_rw [hcol]
  have hsz : (insert i.1 S).card = J_X + 1 := by
    rw [Finset.card_insert_of_notMem i.2, hS]
  exact congrFun (mulVec_minorKernelVec_eq_zero H_X (insert i.1 S) hsz) r

/-- Theorem 2, part 1: for any `H_X : Matrix (Fin J_X) (Fin L) R_N` and
`S \subseteq \mathrm{Fin}\,L` with `|S| = J_X`, `H_Z = minorsCheckMatrix H_X S hS` satisfies
`(blockCirculant N H_X) * (blockCirculant N H_Z)ᵀ = 0`, `C_X^\perp \le C_Z`, and
`C_Z^\perp \le C_X`. -/
theorem minorsCode_orthogonal {N J_X L : ℕ} [NeZero N]
    (H_X : Matrix (Fin J_X) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J_X) :
    let H_Z := minorsCheckMatrix H_X S hS
    blockCirculant N H_X * (blockCirculant N H_Z)ᵀ = 0 ∧
      Submodule.euclideanDual (blockCirculant N H_X).checkedBy ≤
        (blockCirculant N H_Z).checkedBy ∧
      Submodule.euclideanDual (blockCirculant N H_Z).checkedBy ≤
        (blockCirculant N H_X).checkedBy := by
  have hp := minorsCheckMatrix_mul_polyMatrixTranspose_eq_zero H_X S hS
  have hcirc : blockCirculant N H_X * (blockCirculant N (minorsCheckMatrix H_X S hS))ᵀ = 0 := by
    rw [← blockCirculant_polyMatrixTranspose, ← blockCirculant_mul, hp, blockCirculant_zero]
  obtain ⟨_, hZX, hXZ⟩ := (cssOrthogonal_iff N H_X (minorsCheckMatrix H_X S hS)).mp hcirc
  exact ⟨hcirc, hXZ, hZX⟩

/-- Theorem 2, part 2: if
`\mathrm{rank}(H_X) + \mathrm{rank}(H_Z) < L \cdot N`, then `0 < cssDimension N H_X H_Z`. -/
theorem minorsCode_dimension_pos {N J_X L : ℕ} [NeZero N]
    (H_X : Matrix (Fin J_X) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J_X)
    (hrank : (blockCirculant N H_X).rank +
      (blockCirculant N (minorsCheckMatrix H_X S hS)).rank < L * N) :
    0 < cssDimension N H_X (minorsCheckMatrix H_X S hS) := by
  rw [cssDimension_eq_sub_rank, Fintype.card_fin]
  omega

/-- When `L = J_X + 1` and `|S| = J_X`, the complement `{i : Fin (J_X + 1) // i \notin S}` has
cardinality `1`. -/
theorem card_compl_eq_one_of_card_eq {J_X : ℕ}
    (S : Finset (Fin (J_X + 1))) (hS : S.card = J_X) :
    Fintype.card {i : Fin (J_X + 1) // i ∉ S} = 1 := by
  rw [Fintype.card_subtype_compl (· ∈ S), Fintype.card_fin, Fintype.card_coe, hS]
  omega

/-- Theorem 2, part 3a: when `L = J_X + 1`, every entry `(i, j)` of
`minorsCheckMatrix H_X S hS` equals `(\Delta_j)^\top`, the polynomial transpose of the
`J_X \times J_X` minor of `H_X` obtained by deleting column `j`. -/
theorem minorsCheckMatrix_apply_of_succ {N J_X : ℕ}
    (H_X : Matrix (Fin J_X) (Fin (J_X + 1)) (PolyQuotRing N))
    (S : Finset (Fin (J_X + 1))) (hS : S.card = J_X)
    (i : {i : Fin (J_X + 1) // i ∉ S}) (j : Fin (J_X + 1)) :
    minorsCheckMatrix H_X S hS i j =
      polyTranspose N (minorDet (i := J_X) H_X Finset.univ (Finset.univ.erase j)
        (Finset.card_fin J_X) (by simp)) := by
  have huniv : insert i.1 S = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem i.2, hS, Fintype.card_fin]
  rw [minorsCheckMatrix_apply]
  congr 1
  have hmem : j ∈ insert i.1 S := huniv ▸ Finset.mem_univ j
  rw [minorKernelVec_apply_of_mem H_X (insert i.1 S) _ hmem]
  simp only [huniv]

private lemma natDegree_invariantFactor_le (N : ℕ) [NeZero N] {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (i : ℕ) :
    (invariantFactor N M i).natDegree ≤ N := by
  rw [invariantFactor_def]
  have hdvd : EuclideanDomain.gcd (gammaMinor M i / gammaMinor M (i - 1)) (polyModulus N) ∣
      polyModulus N :=
    EuclideanDomain.gcd_dvd_right _ _
  exact (Polynomial.natDegree_le_of_dvd hdvd (polyModulus_ne_zero N)).trans_eq
    (natDegree_polyModulus N)

private lemma gammaMinor_single_row_minors_eq {J_X : ℕ}
    (M_X : Matrix (Fin J_X) (Fin (J_X + 1)) (ZMod 2)[X]) :
    gammaMinor
        (Matrix.of fun (_ : Fin 1) (j : Fin (J_X + 1)) ↦
          minorDet (i := J_X) M_X Finset.univ (Finset.univ.erase j)
            (Finset.card_fin J_X) (by simp)) 1 =
      gammaMinor M_X J_X := by
  let W : Matrix (Fin 1) (Fin (J_X + 1)) (ZMod 2)[X] :=
    Matrix.of fun _ j ↦ minorDet (i := J_X) M_X Finset.univ (Finset.univ.erase j)
      (Finset.card_fin J_X) (by simp)
  change gammaMinor W 1 = gammaMinor M_X J_X
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · refine dvd_gammaMinor M_X fun I K hI hK ↦ ?_
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
    have hK_compl_pos : 0 < Fintype.card {j : Fin (J_X + 1) // j ∉ K} := by
      rw [Fintype.card_subtype_compl (· ∈ K), Fintype.card_fin, Fintype.card_coe, hK]
      omega
    obtain ⟨⟨j, hjK⟩⟩ := Fintype.card_pos_iff.mp hK_compl_pos
    have hK_eq : K = Finset.univ.erase j := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxj ↦ hjK (hxj ▸ hx), Finset.mem_univ x⟩
      · rw [hK, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        exact Nat.le_sub_one_of_lt (Nat.lt_succ_self J_X)
    have hdet_eq : minorDet M_X I K hI hK =
        minorDet W ({0} : Finset (Fin 1)) ({j} : Finset (Fin (J_X + 1)))
          (Finset.card_singleton 0) (Finset.card_singleton j) := by
      subst hI_univ
      subst hK_eq
      change minorDet (i := J_X) M_X Finset.univ (Finset.univ.erase j)
          (Finset.card_fin J_X) (by simp) =
        (W.submatrix (({0} : Finset (Fin 1)).orderEmbOfFin (Finset.card_singleton 0))
          (({j} : Finset (Fin (J_X + 1))).orderEmbOfFin (Finset.card_singleton j))).det
      rw [Matrix.det_fin_one]
      have h0 : ({0} : Finset (Fin 1)).orderEmbOfFin (Finset.card_singleton 0) 0 = 0 :=
        Subsingleton.elim _ _
      have hj : ({j} : Finset (Fin (J_X + 1))).orderEmbOfFin (Finset.card_singleton j) 0 = j :=
        Finset.mem_singleton.mp
          (Finset.orderEmbOfFin_mem ({j} : Finset (Fin (J_X + 1))) (Finset.card_singleton j) 0)
      simp only [Matrix.submatrix_apply, h0, hj, W, Matrix.of_apply]
    rw [hdet_eq]
    exact gammaMinor_dvd_minorDet W (Finset.card_singleton 0) (Finset.card_singleton j)
  · refine dvd_gammaMinor W fun I K hI hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hI
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hK
    have hr0_eq : r₀ = 0 := Subsingleton.elim r₀ 0
    subst hr₀
    subst hr0_eq
    subst hj₀
    have hdet_eq : minorDet W ({0} : Finset (Fin 1)) ({j₀} : Finset (Fin (J_X + 1))) hI hK =
        minorDet (i := J_X) M_X Finset.univ (Finset.univ.erase j₀)
          (Finset.card_fin J_X) (by simp) := by
      change (W.submatrix (({0} : Finset (Fin 1)).orderEmbOfFin hI)
          (({j₀} : Finset (Fin (J_X + 1))).orderEmbOfFin hK)).det = _
      rw [Matrix.det_fin_one]
      have h0 : ({0} : Finset (Fin 1)).orderEmbOfFin hI 0 = 0 := Subsingleton.elim _ _
      have hj : ({j₀} : Finset (Fin (J_X + 1))).orderEmbOfFin hK 0 = j₀ :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({j₀} : Finset (Fin (J_X + 1))) hK 0)
      simp only [Matrix.submatrix_apply, h0, hj, W, Matrix.of_apply]
    rw [hdet_eq]
    exact gammaMinor_dvd_minorDet M_X (Finset.card_fin J_X) (by simp)

/-- Theorem 2, part 3b: when `L = J_X + 1`, for any polynomial lift
`M_X : Matrix (Fin J_X) (Fin (J_X + 1)) (ZMod 2)[X]` with `M_X.map (polyQuotMk N) = H_X`, the CSS
code dimension is
`K = \sum_{i=1}^{J_X} \deg d_{i, X}(x) + \deg \gcd(\gamma_{J_X, X}(x), x^N + 1)`. -/
theorem minorsCode_dimension_eq_of_succ {N J_X : ℕ} [NeZero N]
    (H_X : Matrix (Fin J_X) (Fin (J_X + 1)) (PolyQuotRing N))
    (S : Finset (Fin (J_X + 1))) (hS : S.card = J_X)
    (M_X : Matrix (Fin J_X) (Fin (J_X + 1)) (ZMod 2)[X])
    (hM : M_X.map (polyQuotMk N) = H_X) :
    cssDimension N H_X (minorsCheckMatrix H_X S hS) =
      (∑ i ∈ Finset.Icc 1 J_X, (invariantFactor N M_X i).natDegree) +
        (EuclideanDomain.gcd (gammaMinor M_X J_X) (polyModulus N)).natDegree := by
  let H_Z := minorsCheckMatrix H_X S hS
  have hrankX : (blockCirculant N H_X).rank =
      J_X * N - ∑ i ∈ Finset.Icc 1 J_X, (invariantFactor N M_X i).natDegree := by
    rw [← hM, rank_blockCirculant_eq N M_X]
  let W : Matrix (Fin 1) (Fin (J_X + 1)) (ZMod 2)[X] :=
    Matrix.of fun _ j ↦ minorDet (i := J_X) M_X Finset.univ (Finset.univ.erase j)
      (Finset.card_fin J_X) (by simp)
  have hcard1 : Fintype.card {i : Fin (J_X + 1) // i ∉ S} = 1 :=
    card_compl_eq_one_of_card_eq S hS
  let e : {i : Fin (J_X + 1) // i ∉ S} ≃ Fin 1 := Fintype.equivFinOfCardEq hcard1
  have hHZ_tr : H_Z.map (polyTranspose N) = (W.map (polyQuotMk N)).submatrix e id := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, H_Z]
    rw [minorsCheckMatrix_apply_of_succ, polyTranspose_involutive, ← hM,
      minorDet_map_polyQuotMk]
    rfl
  have hrankZ : (blockCirculant N H_Z).rank =
      N - (EuclideanDomain.gcd (gammaMinor M_X J_X) (polyModulus N)).natDegree := by
    rw [← rank_blockCirculant_map_polyTranspose N H_Z, hHZ_tr]
    let eRows : {i : Fin (J_X + 1) // i ∉ S} × Fin N ≃ Fin 1 × Fin N :=
      Equiv.prodCongr e (Equiv.refl (Fin N))
    have hsub : blockCirculant N ((W.map (polyQuotMk N)).submatrix e id) =
        (blockCirculant N (W.map (polyQuotMk N))).submatrix eRows
          (Equiv.refl (Fin (J_X + 1) × Fin N)) := by
      ext r c; rfl
    rw [hsub, Matrix.rank_submatrix, rank_blockCirculant_eq N W, one_mul, Finset.Icc_self,
      Finset.sum_singleton, invariantFactor_def, Nat.sub_self, gammaMinor_zero,
      EuclideanDomain.div_one]
    have hgam : gammaMinor W 1 = gammaMinor M_X J_X := gammaMinor_single_row_minors_eq M_X
    rw [hgam]
  have hboundX : ∑ i ∈ Finset.Icc 1 J_X, (invariantFactor N M_X i).natDegree ≤ J_X * N := by
    calc
      ∑ i ∈ Finset.Icc 1 J_X, (invariantFactor N M_X i).natDegree
          ≤ ∑ _ ∈ Finset.Icc 1 J_X, N :=
        Finset.sum_le_sum fun i _ ↦ natDegree_invariantFactor_le N M_X i
      _ = (Finset.Icc 1 J_X).card * N := by simp
      _ = J_X * N := by simp
  have hboundZ : (EuclideanDomain.gcd (gammaMinor M_X J_X) (polyModulus N)).natDegree ≤ N := by
    have hdvd := EuclideanDomain.gcd_dvd_right (gammaMinor M_X J_X) (polyModulus N)
    exact (Polynomial.natDegree_le_of_dvd hdvd (polyModulus_ne_zero N)).trans_eq
      (natDegree_polyModulus N)
  rw [cssDimension_eq_sub_rank, Fintype.card_fin]
  change (J_X + 1) * N - (blockCirculant N H_X).rank - (blockCirculant N H_Z).rank = _
  rw [hrankX, hrankZ]
  have hmul : (J_X + 1) * N = J_X * N + N := Nat.succ_mul J_X N
  omega

/-- Theorem 2, part 3b for arbitrary `L` satisfying `L = J_X + 1`. -/
theorem minorsCode_dimension_eq {N J_X L : ℕ} [NeZero N] (hL : L = J_X + 1)
    (H_X : Matrix (Fin J_X) (Fin L) (PolyQuotRing N))
    (S : Finset (Fin L)) (hS : S.card = J_X)
    (M_X : Matrix (Fin J_X) (Fin L) (ZMod 2)[X])
    (hM : M_X.map (polyQuotMk N) = H_X) :
    cssDimension N H_X (minorsCheckMatrix H_X S hS) =
      (∑ i ∈ Finset.Icc 1 J_X, (invariantFactor N M_X i).natDegree) +
        (EuclideanDomain.gcd (gammaMinor M_X J_X) (polyModulus N)).natDegree := by
  subst hL
  exact minorsCode_dimension_eq_of_succ H_X S hS M_X hM

/-! ### 4. Remark 3: row-submatrix supercodes and generalized bicycle codes -/

/-- Remark 3, part 1: restricting `H_X` to a smaller set of rows via
`f : Fin J' → Fin J_X` produces a supercode `C_X \le C'_X` containing `C_Z^\perp` and
satisfying `cssDimension N H_X H_Z \le cssDimension N (H_X.submatrix f id) H_Z`. -/
theorem remark3_submatrix_supercode {N J_X J' J_Z L : ℕ} [NeZero N]
    (H_X : Matrix (Fin J_X) (Fin L) (PolyQuotRing N))
    (H_Z : Matrix (Fin J_Z) (Fin L) (PolyQuotRing N))
    (f : Fin J' → Fin J_X) :
    (blockCirculant N H_X).checkedBy ≤
        (blockCirculant N (H_X.submatrix f id)).checkedBy ∧
      (Submodule.euclideanDual (blockCirculant N H_Z).checkedBy ≤
          (blockCirculant N H_X).checkedBy →
        Submodule.euclideanDual (blockCirculant N H_Z).checkedBy ≤
          (blockCirculant N (H_X.submatrix f id)).checkedBy) ∧
      cssDimension N H_X H_Z ≤ cssDimension N (H_X.submatrix f id) H_Z := by
  have hsub : blockCirculant N (H_X.submatrix f id) =
      (blockCirculant N H_X).submatrix (Prod.map f id) id := by
    ext r c; rfl
  have hgen : (blockCirculant N (H_X.submatrix f id)).generatedBy ≤
      (blockCirculant N H_X).generatedBy := by
    rw [hsub]
    exact Matrix.generatedBy_submatrix_rows_le (blockCirculant N H_X) (Prod.map f id)
  have hchk : (blockCirculant N H_X).checkedBy ≤
      (blockCirculant N (H_X.submatrix f id)).checkedBy := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.checkedBy_eq_euclideanDual_generatedBy]
    exact Submodule.euclideanDual_antitone hgen
  refine ⟨hchk, fun hZX ↦ hZX.trans hchk, ?_⟩
  have hfin : Module.finrank (ZMod 2) (blockCirculant N (H_X.submatrix f id)).generatedBy ≤
      Module.finrank (ZMod 2) (blockCirculant N H_X).generatedBy :=
    Submodule.finrank_mono hgen
  rw [cssDimension_def, cssDimension_def]
  omega

/-- Single-row `1 \times 2` polynomial parity-check matrix `[a(x), b(x)]` of a generalized
bicycle code. -/
@[expose] noncomputable def gbCheckX {N : ℕ} (a b : PolyQuotRing N) :
    Matrix (Fin 1) (Fin 2) (PolyQuotRing N) :=
  Matrix.of fun _ j ↦ if j = 0 then a else b

/-- Entry `(0, 0)` of `gbCheckX a b` is `a`. -/
@[simp]
theorem gbCheckX_apply_zero {N : ℕ} (a b : PolyQuotRing N) :
    gbCheckX a b 0 0 = a := rfl

/-- Entry `(0, 1)` of `gbCheckX a b` is `b`. -/
@[simp]
theorem gbCheckX_apply_one {N : ℕ} (a b : PolyQuotRing N) :
    gbCheckX a b 0 1 = b := rfl

/-- Remark 3, part 2: for `H_X = [a(x), b(x)]` (`1 \times 2`) and any
`1`-element column subset `S \subseteq \mathrm{Fin}\,2`, Theorem 2 produces `H_Z` whose unique
row is `[b^\top(x), a^\top(x)]` and satisfies
`(blockCirculant N H_X) * (blockCirculant N H_Z)ᵀ = 0`. -/
theorem remark3_generalized_bicycle {N : ℕ} [NeZero N] (a b : PolyQuotRing N)
    (S : Finset (Fin 2)) (hS : S.card = 1) :
    let H_Z := minorsCheckMatrix (gbCheckX a b) S hS
    (∀ i : {i : Fin 2 // i ∉ S},
        H_Z i 0 = polyTranspose N b ∧ H_Z i 1 = polyTranspose N a) ∧
      blockCirculant N (gbCheckX a b) * (blockCirculant N H_Z)ᵀ = 0 := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, (minorsCode_orthogonal (gbCheckX a b) S hS).1⟩
  · rw [minorsCheckMatrix_apply_of_succ]
    congr 1
    have hc1 : ((Finset.univ : Finset (Fin 1))).card = 1 := Finset.card_fin 1
    have hc2 : ((Finset.univ : Finset (Fin 2)).erase 0).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    change (((gbCheckX a b).submatrix
      ((Finset.univ : Finset (Fin 1)).orderEmbOfFin hc1)
      (((Finset.univ : Finset (Fin 2)).erase 0).orderEmbOfFin hc2)).det) = b
    rw [Matrix.det_fin_one]
    have h0 : (Finset.univ : Finset (Fin 1)).orderEmbOfFin hc1 0 = 0 :=
      Subsingleton.elim _ _
    have h1 : ((Finset.univ : Finset (Fin 2)).erase 0).orderEmbOfFin hc2 0 = 1 := by
      have hmem := Finset.orderEmbOfFin_mem ((Finset.univ : Finset (Fin 2)).erase 0) hc2 0
      generalize hy : ((Finset.univ : Finset (Fin 2)).erase 0).orderEmbOfFin hc2 0 = y
      rw [hy] at hmem
      fin_cases y
      · simp at hmem
      · rfl
    simp only [Matrix.submatrix_apply, h0, h1, gbCheckX_apply_one]
  · rw [minorsCheckMatrix_apply_of_succ]
    congr 1
    have hc1 : ((Finset.univ : Finset (Fin 1))).card = 1 := Finset.card_fin 1
    have hc2 : ((Finset.univ : Finset (Fin 2)).erase 1).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_fin]
    change (((gbCheckX a b).submatrix
      ((Finset.univ : Finset (Fin 1)).orderEmbOfFin hc1)
      (((Finset.univ : Finset (Fin 2)).erase 1).orderEmbOfFin hc2)).det) = a
    rw [Matrix.det_fin_one]
    have h0 : (Finset.univ : Finset (Fin 1)).orderEmbOfFin hc1 0 = 0 :=
      Subsingleton.elim _ _
    have h1 : ((Finset.univ : Finset (Fin 2)).erase 1).orderEmbOfFin hc2 0 = 0 := by
      have hmem := Finset.orderEmbOfFin_mem ((Finset.univ : Finset (Fin 2)).erase 1) hc2 0
      generalize hy : ((Finset.univ : Finset (Fin 2)).erase 1).orderEmbOfFin hc2 0 = y
      rw [hy] at hmem
      fin_cases y
      · rfl
      · simp at hmem
    simp only [Matrix.submatrix_apply, h0, h1, gbCheckX_apply_zero]

end Papers.arxiv_2610_19459

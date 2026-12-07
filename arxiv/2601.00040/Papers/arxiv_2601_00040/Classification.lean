module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader Hamdouni, Imed Basdouri, Mariem
   Jendoubi, Ahmed Zahari Abdou Damdji, "Splitting of operations for Hom-diassociative and
   Hom-triassociative Algebras", arXiv:2601.00040, https://arxiv.org/abs/2601.00040. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00040.HomQuadriDendriform
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Hom-Quadri-Dendriform Algebras (`arXiv:2601.00040v2`, Section 4)

Formalization of the 2-dimensional and 3-dimensional Hom-quadri-dendriform classification
families and averaging-operator infrastructure from Section 4 of A. Hamdouni, I. Basdouri,
M. Jendoubi, and A. Z. A. Damdji, *Splitting of operations for Hom-diassociative and
Hom-triassociative Algebras* (`arXiv:2601.00040v2`,
`Homquadri_six_dendriformVersion2.tex`, lines 845–1195).

## Main declarations

- `RawHomQuadriDendriform`, `HomQuadriDendriform.IsAveragingOp`,
  `HomQuadriDendriform.isAveragingOp_iff`, `HomQuadriDendriform.isAveragingOp_zero`,
  `HomQuadriDendriform.isAveragingOp_smul_id`, `RawHomQuadriDendriform.IsAveragingOp`,
  `basis2`, `mkMat2`, `mkMat3`, `mkBilin`, `mkHomQuadri`
- `twoDimD1`, `twoDimD2`, `twoDimD3Raw`, `twoDimD3Zero`, `twoDimD3Raw_hq1_iff`, `twoDimD4Raw`,
  `twoDimD4Zero`, `twoDimD4Raw_hq5_iff`, `twoDimD5Raw`, `twoDimD5Raw_not_hq1`,
  `twoDim_not_exhaustive`
- `threeDimD1`, `threeDimD2`, `threeDimD3`, `threeDimD4`, `threeDimD5`, `threeDimD6Raw`,
  `threeDimD6Raw_not_hq2`, `threeDimD7Raw`, `threeDimD7Zero`, `threeDimD7Raw_hq3_iff`,
  `threeDimD8Raw`, `threeDimD8Raw_not_hq5`, `threeDimD9`, `threeDimD10`, `threeDimD11`,
  `threeDimD12`, `threeDimD13`, `threeDim_not_exhaustive`

## Source correspondence

- `Homquadri_six_dendriformVersion2.tex` (Section 4):
  - Averaging operators on Hom-quadri-dendriform algebras — `HomQuadriDendriform.IsAveragingOp`,
    `HomQuadriDendriform.isAveragingOp_iff`
  - Theorem 4.1 (lines 850–925) — `twoDimD1`, `twoDimD2`, `twoDimD3Zero`, `twoDimD4Zero`,
    `twoDimD3Raw`, `twoDimD4Raw`, `twoDimD5Raw`, `twoDim_not_exhaustive`
  - Theorem 4.2 (lines 929–1195) — `threeDimD1`–`threeDimD5`, `threeDimD7Zero`,
    `threeDimD9`–`threeDimD13`, `threeDimD6Raw`–`threeDimD8Raw`, `threeDim_not_exhaustive`

## Formalization Notes

- **Theorem 4.1 (lines 850–925)**: `D₃(b)` satisfies `(Hq1)` iff `b = 0` (`twoDimD3Raw_hq1_iff`;
  line 884 repeats `e₁ ≻_⊢ e₁ = e₁`), `D₄(γ)` satisfies `(Hq5)` iff `γ = 0`
  (`twoDimD4Raw_hq5_iff`), `D₅(η)` fails `(Hq1)` for all `η` (`twoDimD5Raw_not_hq1`), and the
  list omits e.g. `HomQuadriDendriform.zero ℂ (Fin 2 → ℂ)` (`twoDim_not_exhaustive`).
- **Theorem 4.2 (lines 929–1195)**: `D₄` lists unused `σ, η`, `D₆` fails `(Hq2)`
  (`threeDimD6Raw_not_hq2`), `D₇(a)` satisfies `(Hq3)` iff `a = 0` (`threeDimD7Raw_hq3_iff`),
  `D₈` fails `(Hq5)` (`threeDimD8Raw_not_hq5`), `D₁₃(a, b, c)` omits `a`, repeats
  `e₂ ≻_⊢ e₁ = e₃` on lines 1178–1179, and prints `\prec_\vdash` twice on lines 1181–1184
  (`precDashv = 0`), and the list omits e.g. `HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)`
  (`threeDim_not_exhaustive`).
- **Characteristic zero**: `twoDimD1`, `threeDimD10`, and `threeDimD12` contain `(1 / 2 : K)` and
  therefore require `[CharZero K]` alongside `twoDimD3Raw_hq1_iff` and `threeDimD7Raw_hq3_iff`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2601_00040

/-! ### 1. Averaging Operators, Raw Tables, and Coordinate Builders -/

section AveragingAndBuilders

/-- An unverified Hom-quadri-dendriform table: a Hom-module `(D, α)` equipped with four bilinear
operations without imposing the defining identities `(Hq1)`–`(Hq11)`. -/
@[ext]
structure RawHomQuadriDendriform (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D]
    [Module R D] extends HomModule R D where
  /-- Operation `x ≺_⊢ y`. -/
  precVdash : D →ₗ[R] D →ₗ[R] D
  /-- Operation `x ≺_⊣ y`. -/
  precDashv : D →ₗ[R] D →ₗ[R] D
  /-- Operation `x ≻_⊢ y`. -/
  succVdash : D →ₗ[R] D →ₗ[R] D
  /-- Operation `x ≻_⊣ y`. -/
  succDashv : D →ₗ[R] D →ₗ[R] D

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- A linear map `T : D →ₗ[R] D` is an *averaging operator* on a Hom-quadri-dendriform algebra `A`
if it commutes with `A.twist` and satisfies the left and right averaging identities for all four
binary operations `precVdash`, `precDashv`, `succVdash`, and `succDashv`. -/
class HomQuadriDendriform.IsAveragingOp (A : HomQuadriDendriform R D) (T : D →ₗ[R] D) : Prop where
  /-- Commutation with the twisting map: `T (α x) = α (T x)`. -/
  comm_twist : ∀ x : D, T (A.twist x) = A.twist (T x)
  /-- Left averaging identity for `precVdash`. -/
  precVdash_left : ∀ x y : D, A.precVdash (T x) (T y) = T (A.precVdash (T x) y)
  /-- Right averaging identity for `precVdash`. -/
  precVdash_right : ∀ x y : D, A.precVdash (T x) (T y) = T (A.precVdash x (T y))
  /-- Left averaging identity for `precDashv`. -/
  precDashv_left : ∀ x y : D, A.precDashv (T x) (T y) = T (A.precDashv (T x) y)
  /-- Right averaging identity for `precDashv`. -/
  precDashv_right : ∀ x y : D, A.precDashv (T x) (T y) = T (A.precDashv x (T y))
  /-- Left averaging identity for `succVdash`. -/
  succVdash_left : ∀ x y : D, A.succVdash (T x) (T y) = T (A.succVdash (T x) y)
  /-- Right averaging identity for `succVdash`. -/
  succVdash_right : ∀ x y : D, A.succVdash (T x) (T y) = T (A.succVdash x (T y))
  /-- Left averaging identity for `succDashv`. -/
  succDashv_left : ∀ x y : D, A.succDashv (T x) (T y) = T (A.succDashv (T x) y)
  /-- Right averaging identity for `succDashv`. -/
  succDashv_right : ∀ x y : D, A.succDashv (T x) (T y) = T (A.succDashv x (T y))

/-- Characterization of `HomQuadriDendriform.IsAveragingOp`. -/
@[simp, grind =]
theorem HomQuadriDendriform.isAveragingOp_iff (A : HomQuadriDendriform R D) (T : D →ₗ[R] D) :
    A.IsAveragingOp T ↔
      (∀ x : D, T (A.twist x) = A.twist (T x)) ∧
      (∀ x y : D, A.precVdash (T x) (T y) = T (A.precVdash (T x) y)) ∧
      (∀ x y : D, A.precVdash (T x) (T y) = T (A.precVdash x (T y))) ∧
      (∀ x y : D, A.precDashv (T x) (T y) = T (A.precDashv (T x) y)) ∧
      (∀ x y : D, A.precDashv (T x) (T y) = T (A.precDashv x (T y))) ∧
      (∀ x y : D, A.succVdash (T x) (T y) = T (A.succVdash (T x) y)) ∧
      (∀ x y : D, A.succVdash (T x) (T y) = T (A.succVdash x (T y))) ∧
      (∀ x y : D, A.succDashv (T x) (T y) = T (A.succDashv (T x) y)) ∧
      (∀ x y : D, A.succDashv (T x) (T y) = T (A.succDashv x (T y))) :=
  ⟨fun h ↦ ⟨h.comm_twist, h.precVdash_left, h.precVdash_right, h.precDashv_left,
      h.precDashv_right, h.succVdash_left, h.succVdash_right, h.succDashv_left, h.succDashv_right⟩,
    fun ⟨hc, h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨hc, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- The zero operator is an averaging operator on any Hom-quadri-dendriform algebra. -/
theorem HomQuadriDendriform.isAveragingOp_zero (A : HomQuadriDendriform R D) :
    A.IsAveragingOp 0 :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Every scalar multiple of the identity map is an averaging operator on any Hom-quadri-dendriform
algebra. -/
theorem HomQuadriDendriform.isAveragingOp_smul_id (A : HomQuadriDendriform R D) (c : R) :
    A.IsAveragingOp (c • LinearMap.id) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul],
    fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul],
    fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul]⟩

namespace RawHomQuadriDendriform

/-- Axiom `(Hq1)` on a raw Hom-quadri-dendriform table. -/
def Hq1 (A : RawHomQuadriDendriform R D) : Prop :=
  (∀ x y z : D, A.precVdash (A.precVdash x y) (A.twist z) =
    A.precVdash (A.twist x) (A.precVdash y z + A.succVdash y z)) ∧
  (∀ x y z : D, A.precVdash (A.precDashv x y) (A.twist z) =
    A.precVdash (A.twist x) (A.precVdash y z + A.succVdash y z))

/-- Axiom `(Hq2)` on a raw Hom-quadri-dendriform table. -/
def Hq2 (A : RawHomQuadriDendriform R D) : Prop :=
  (∀ x y z : D,
    A.precVdash (A.succVdash x y) (A.twist z) = A.succVdash (A.twist x) (A.precVdash y z)) ∧
  (∀ x y z : D,
    A.precVdash (A.succDashv x y) (A.twist z) = A.succVdash (A.twist x) (A.precVdash y z))

/-- Axiom `(Hq3)` on a raw Hom-quadri-dendriform table. -/
def Hq3 (A : RawHomQuadriDendriform R D) : Prop :=
  (∀ x y z : D, A.succVdash (A.twist x) (A.succVdash y z) =
    A.succVdash (A.precVdash x y + A.succVdash x y) (A.twist z)) ∧
  (∀ x y z : D, A.succVdash (A.twist x) (A.succVdash y z) =
    A.succVdash (A.precDashv x y + A.succDashv x y) (A.twist z))

/-- Axiom `(Hq5)` on a raw Hom-quadri-dendriform table. -/
def Hq5 (A : RawHomQuadriDendriform R D) : Prop :=
  ∀ x y z : D, A.precDashv (A.precVdash x y) (A.twist z) =
    A.precVdash (A.twist x) (A.precDashv y z + A.succDashv y z)

/-- Averaging operator predicate on a raw Hom-quadri-dendriform table. -/
def IsAveragingOp (A : RawHomQuadriDendriform R D) (T : D →ₗ[R] D) : Prop :=
  (∀ x : D, T (A.twist x) = A.twist (T x)) ∧
  (∀ x y : D, A.precVdash (T x) (T y) = T (A.precVdash (T x) y)) ∧
  (∀ x y : D, A.precVdash (T x) (T y) = T (A.precVdash x (T y))) ∧
  (∀ x y : D, A.precDashv (T x) (T y) = T (A.precDashv (T x) y)) ∧
  (∀ x y : D, A.precDashv (T x) (T y) = T (A.precDashv x (T y))) ∧
  (∀ x y : D, A.succVdash (T x) (T y) = T (A.succVdash (T x) y)) ∧
  (∀ x y : D, A.succVdash (T x) (T y) = T (A.succVdash x (T y))) ∧
  (∀ x y : D, A.succDashv (T x) (T y) = T (A.succDashv (T x) y)) ∧
  (∀ x y : D, A.succDashv (T x) (T y) = T (A.succDashv x (T y)))

/-- Every scalar multiple of the identity map satisfies `RawHomQuadriDendriform.IsAveragingOp`. -/
theorem isAveragingOp_smul_id (A : RawHomQuadriDendriform R D) (c : R) :
    A.IsAveragingOp (c • LinearMap.id) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul],
    fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul],
    fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul], fun _ _ ↦ by simp [smul_smul]⟩

end RawHomQuadriDendriform

/-- If `A` has a nonzero `precVdash` product, it is not isomorphic to `HomQuadriDendriform.zero`. -/
theorem isEmpty_homQuadriDendriformEquiv_zero {D' : Type*} [AddCommGroup D'] [Module R D']
    (A : HomQuadriDendriform R D) {x y : D} (hxy : A.precVdash x y ≠ 0) :
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero R D') A) :=
  ⟨fun e ↦ by
    have hx := e.apply_symm_apply x
    have hy := e.apply_symm_apply y
    have hp := e.map_precVdash (e.symm x) (e.symm y)
    rw [HomQuadriDendriform.zero_precVdash] at hp
    change e.toLinearEquiv 0 = A.precVdash (e (e.symm x)) (e (e.symm y)) at hp
    rw [e.toLinearEquiv.map_zero, hx, hy] at hp
    exact hxy hp.symm⟩

/-- Standard basis vector `e_i` of `Fin 2 → K`. -/
def basis2 (K : Type*) [Semiring K] (i : Fin 2) : Fin 2 → K := Pi.single i 1

@[simp, grind =] theorem basis2_apply {K : Type*} [Semiring K] (i j : Fin 2) :
    basis2 K i j = if j = i then 1 else 0 := by simp [basis2, Pi.single_apply]

/-- Linear endomorphism of `Fin 2 → K` from 2-by-2 matrix entries in standard column action. -/
def mkMat2 {K : Type*} [CommRing K] (m00 m01 m10 m11 : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  (Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => m00 | 0, 1 => m01 | 1, 0 => m10 | 1, 1 => m11).toLin'

@[simp] theorem mkMat2_apply {K : Type*} [CommRing K] (m00 m01 m10 m11 : K) (x : Fin 2 → K)
    (i : Fin 2) : mkMat2 m00 m01 m10 m11 x i = match i with
      | 0 => m00 * x 0 + m01 * x 1 | 1 => m10 * x 0 + m11 * x 1 := by
  simp only [mkMat2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply]
  fin_cases i <;> simp

/-- Linear endomorphism of `Fin 3 → K` from 3-by-3 matrix entries in standard column action. -/
def mkMat3 {K : Type*} [CommRing K] (m00 m01 m02 m10 m11 m12 m20 m21 m22 : K) :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  (Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => m00 | 0, 1 => m01 | 0, 2 => m02
    | 1, 0 => m10 | 1, 1 => m11 | 1, 2 => m12
    | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => m22).toLin'

@[simp] theorem mkMat3_apply {K : Type*} [CommRing K] (m00 m01 m02 m10 m11 m12 m20 m21 m22 : K)
    (x : Fin 3 → K) (i : Fin 3) :
    mkMat3 m00 m01 m02 m10 m11 m12 m20 m21 m22 x i = match i with
      | 0 => m00 * x 0 + m01 * x 1 + m02 * x 2
      | 1 => m10 * x 0 + m11 * x 1 + m12 * x 2
      | 2 => m20 * x 0 + m21 * x 1 + m22 * x 2 := by
  simp only [mkMat3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply]
  fin_cases i <;> simp [add_assoc]

/-- Construct a bilinear map on `Fin n → K` from a coordinate formula. -/
def mkBilin {K : Type*} [CommRing K] {n : ℕ}
    (f : (Fin n → K) → (Fin n → K) → Fin n → K)
    (ha₁ : ∀ x₁ x₂ y i, f (x₁ + x₂) y i = f x₁ y i + f x₂ y i := by
      intro x₁ x₂ y i; fin_cases i <;> simp <;> ring)
    (hs₁ : ∀ r x y i, f (r • x) y i = r * f x y i := by
      intro r x y i; fin_cases i <;> simp <;> ring)
    (ha₂ : ∀ x y₁ y₂ i, f x (y₁ + y₂) i = f x y₁ i + f x y₂ i := by
      intro x y₁ y₂ i; fin_cases i <;> simp <;> ring)
    (hs₂ : ∀ r x y i, f x (r • y) i = r * f x y i := by
      intro r x y i; fin_cases i <;> simp <;> ring) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.mk₂ K f (fun _ _ _ ↦ funext (ha₁ _ _ _)) (fun _ _ _ ↦ funext (hs₁ _ _ _))
    (fun _ _ _ ↦ funext (ha₂ _ _ _)) (fun _ _ _ ↦ funext (hs₂ _ _ _))

@[simp] theorem mkBilin_apply {K : Type*} [CommRing K] {n : ℕ}
    (f : (Fin n → K) → (Fin n → K) → Fin n → K) (ha₁ hs₁ ha₂ hs₂) (x y : Fin n → K)
    (i : Fin n) : mkBilin f ha₁ hs₁ ha₂ hs₂ x y i = f x y i := rfl

/-- Construct a `HomQuadriDendriform` algebra on `Fin n → K` from its linear twist and four
bilinear operations, checking `(Hq1)`–`(Hq11)` coordinatewise. -/
abbrev mkHomQuadri {K : Type*} [CommRing K] {n : ℕ}
    (α : (Fin n → K) →ₗ[K] (Fin n → K))
    (pV pD sV sD : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (h1l : ∀ x y z : Fin n → K, pV (pV x y) (α z) = pV (α x) (pV y z + sV y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h1r : ∀ x y z : Fin n → K, pV (pD x y) (α z) = pV (α x) (pV y z + sV y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h2l : ∀ x y z : Fin n → K, pV (sV x y) (α z) = sV (α x) (pV y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h2r : ∀ x y z : Fin n → K, pV (sD x y) (α z) = sV (α x) (pV y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h3l : ∀ x y z : Fin n → K, sV (α x) (sV y z) = sV (pV x y + sV x y) (α z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h3r : ∀ x y z : Fin n → K, sV (α x) (sV y z) = sV (pD x y + sD x y) (α z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h4l : ∀ x y z : Fin n → K, sV (α x) (sV y z) = sV (pD x y + sV x y) (α z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h4r : ∀ x y z : Fin n → K, sV (α x) (sV y z) = sV (pV x y + sD x y) (α z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h5 : ∀ x y z : Fin n → K, pD (pV x y) (α z) = pV (α x) (pD y z + sD y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h6 : ∀ x y z : Fin n → K, pD (sV x y) (α z) = sV (α x) (pD y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h7 : ∀ x y z : Fin n → K, sV (α x) (sD y z) = sD (pV x y + sV x y) (α z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h8l : ∀ x y z : Fin n → K, pD (pD x y) (α z) = pD (α x) (pV y z + sV y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h8r : ∀ x y z : Fin n → K, pD (pD x y) (α z) = pD (α x) (pD y z + sD y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h9l : ∀ x y z : Fin n → K, pD (pD x y) (α z) = pD (α x) (pV y z + sD y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h9r : ∀ x y z : Fin n → K, pD (pD x y) (α z) = pD (α x) (pD y z + sV y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h10l : ∀ x y z : Fin n → K, pD (sD x y) (α z) = sD (α x) (pV y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h10r : ∀ x y z : Fin n → K, pD (sD x y) (α z) = sD (α x) (pD y z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h11l : ∀ x y z : Fin n → K, sD (α x) (sV y z) = sD (pD x y + sD x y) (α z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring)
    (h11r : ∀ x y z : Fin n → K, sD (α x) (sD y z) = sD (pD x y + sD x y) (α z) := by
      intro x y z; ext i; fin_cases i <;> simp +zetaDelta <;> ring) :
    HomQuadriDendriform K (Fin n → K) :=
  { twist := α, precVdash := pV, precDashv := pD, succVdash := sV, succDashv := sD
    hq1_left' := h1l, hq1_right' := h1r, hq2_left' := h2l, hq2_right' := h2r
    hq3_left' := h3l, hq3_right' := h3r, hq4_left' := h4l, hq4_right' := h4r
    hq5' := h5, hq6' := h6, hq7' := h7, hq8_left' := h8l, hq8_right' := h8r
    hq9_left' := h9l, hq9_right' := h9r, hq10_left' := h10l, hq10_right' := h10r
    hq11_left' := h11l, hq11_right' := h11r }

end AveragingAndBuilders

/-! ### 2. 2-Dimensional Classification -/

section TwoDim

variable {K : Type*} [Field K]

section TwoDimD1

variable [CharZero K]

/-- First 2-dimensional Hom-quadri-dendriform algebra `D₁(a)` on `Fin 2 → K` (in characteristic
zero, where `1 / 2` is invertible). -/
def twoDimD1 (a : K) : HomQuadriDendriform K (Fin 2 → K) :=
  let op := mkBilin (K := K) (n := 2) fun x y i ↦ if i = 1 then x 0 * y 0 else 0
  mkHomQuadri (mkMat2 a 1 0 a) op op op
    (mkBilin fun x y i ↦ if i = 1 then (1 / 2 : K) * x 0 * y 0 else 0)

@[simp, grind =] theorem twoDimD1_twist_apply (a : K) (x : Fin 2 → K) (i : Fin 2) :
    (twoDimD1 a).twist x i = if i = 0 then a * x 0 + x 1 else a * x 1 := by
  fin_cases i <;> simp [twoDimD1]
@[simp, grind =] theorem twoDimD1_precVdash_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD1 a).precVdash x y i = if i = 1 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD1]
@[simp, grind =] theorem twoDimD1_precDashv_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD1 a).precDashv x y i = if i = 1 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD1]
@[simp, grind =] theorem twoDimD1_succVdash_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD1 a).succVdash x y i = if i = 1 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD1]
@[simp, grind =] theorem twoDimD1_succDashv_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD1 a).succDashv x y i = if i = 1 then (1 / 2 : K) * x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD1]

/-- Basis table verification for `twoDimD1 a`. -/
theorem twoDimD1_basis_table (a : K) :
    (twoDimD1 a).precVdash (basis2 K 0) (basis2 K 0) = basis2 K 1 ∧
    (twoDimD1 a).succVdash (basis2 K 0) (basis2 K 0) = basis2 K 1 ∧
    (twoDimD1 a).precDashv (basis2 K 0) (basis2 K 0) = basis2 K 1 ∧
    (twoDimD1 a).succDashv (basis2 K 0) (basis2 K 0) = (1 / 2 : K) • basis2 K 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

end TwoDimD1

/-- Second 2-dimensional Hom-quadri-dendriform algebra `D₂(a)` on `Fin 2 → K`. -/
def twoDimD2 (a : K) : HomQuadriDendriform K (Fin 2 → K) :=
  let op := mkBilin (K := K) (n := 2) fun x y i ↦ if i = 1 then x 0 * y 0 else 0
  mkHomQuadri (mkMat2 a 0 0 0) op op
    (mkBilin fun x y i ↦ if i = 1 then -(x 0 * y 0) else 0) op

@[simp, grind =] theorem twoDimD2_twist_apply (a : K) (x : Fin 2 → K) (i : Fin 2) :
    (twoDimD2 a).twist x i = if i = 0 then a * x 0 else 0 := by fin_cases i <;> simp [twoDimD2]
@[simp, grind =] theorem twoDimD2_precVdash_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD2 a).precVdash x y i = if i = 1 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD2]
@[simp, grind =] theorem twoDimD2_precDashv_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD2 a).precDashv x y i = if i = 1 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD2]
@[simp, grind =] theorem twoDimD2_succVdash_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD2 a).succVdash x y i = if i = 1 then -(x 0 * y 0) else 0 := by
  fin_cases i <;> simp [twoDimD2]
@[simp, grind =] theorem twoDimD2_succDashv_apply (a : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD2 a).succDashv x y i = if i = 1 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD2]

/-- Basis table verification for `twoDimD2 a`. -/
theorem twoDimD2_basis_table (a : K) :
    (twoDimD2 a).precVdash (basis2 K 0) (basis2 K 0) = basis2 K 1 ∧
    (twoDimD2 a).succVdash (basis2 K 0) (basis2 K 0) = -(basis2 K 1) ∧
    (twoDimD2 a).precDashv (basis2 K 0) (basis2 K 0) = basis2 K 1 ∧
    (twoDimD2 a).succDashv (basis2 K 0) (basis2 K 0) = basis2 K 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Raw 2-dimensional table `D₃(b)` on `Fin 2 → K`. -/
def twoDimD3Raw (b : K) : RawHomQuadriDendriform K (Fin 2 → K) where
  twist := mkMat2 0 0 0 b
  precVdash := mkBilin fun x y i ↦ if i = 0 then (x 0 + x 1) * y 0 else 0
  precDashv := mkBilin fun x y i ↦ if i = 0 then x 0 * y 0 + x 1 * y 1 else 0
  succVdash := mkBilin fun x y i ↦ if i = 0 then x 0 * y 0 else 0
  succDashv := mkBilin fun x y i ↦ if i = 0 then x 0 * y 0 + x 1 * y 1 else 0

@[simp, grind =] theorem twoDimD3Raw_twist_apply (b : K) (x : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Raw b).twist x i = if i = 1 then b * x 1 else 0 := by
  fin_cases i <;> simp [twoDimD3Raw]
@[simp, grind =] theorem twoDimD3Raw_precVdash_apply (b : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Raw b).precVdash x y i = if i = 0 then (x 0 + x 1) * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD3Raw]
@[simp, grind =] theorem twoDimD3Raw_precDashv_apply (b : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Raw b).precDashv x y i = if i = 0 then x 0 * y 0 + x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD3Raw]
@[simp, grind =] theorem twoDimD3Raw_succVdash_apply (b : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Raw b).succVdash x y i = if i = 0 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD3Raw]
@[simp, grind =] theorem twoDimD3Raw_succDashv_apply (b : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Raw b).succDashv x y i = if i = 0 then x 0 * y 0 + x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD3Raw]

/-- Valid 2-dimensional Hom-quadri-dendriform algebra `D₃(0)` on `Fin 2 → K`. -/
def twoDimD3Zero : HomQuadriDendriform K (Fin 2 → K) :=
  mkHomQuadri (mkMat2 0 0 0 0)
    (twoDimD3Raw (K := K) 0).precVdash (twoDimD3Raw (K := K) 0).precDashv
    (twoDimD3Raw (K := K) 0).succVdash (twoDimD3Raw (K := K) 0).succDashv

@[simp, grind =] theorem twoDimD3Zero_twist_apply (x : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Zero (K := K)).twist x i = 0 := by fin_cases i <;> simp [twoDimD3Zero]
@[simp, grind =] theorem twoDimD3Zero_precVdash_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Zero (K := K)).precVdash x y i = if i = 0 then (x 0 + x 1) * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD3Zero]
@[simp, grind =] theorem twoDimD3Zero_precDashv_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Zero (K := K)).precDashv x y i = if i = 0 then x 0 * y 0 + x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD3Zero]
@[simp, grind =] theorem twoDimD3Zero_succVdash_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Zero (K := K)).succVdash x y i = if i = 0 then x 0 * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD3Zero]
@[simp, grind =] theorem twoDimD3Zero_succDashv_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD3Zero (K := K)).succDashv x y i = if i = 0 then x 0 * y 0 + x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD3Zero]

/-- Basis table verification for `twoDimD3Zero`. -/
theorem twoDimD3Zero_basis_table :
    (twoDimD3Zero (K := K)).precVdash (basis2 K 0) (basis2 K 0) = basis2 K 0 ∧
    (twoDimD3Zero (K := K)).precVdash (basis2 K 1) (basis2 K 0) = basis2 K 0 ∧
    (twoDimD3Zero (K := K)).succVdash (basis2 K 0) (basis2 K 0) = basis2 K 0 ∧
    (twoDimD3Zero (K := K)).precDashv (basis2 K 0) (basis2 K 0) = basis2 K 0 ∧
    (twoDimD3Zero (K := K)).precDashv (basis2 K 1) (basis2 K 1) = basis2 K 0 ∧
    (twoDimD3Zero (K := K)).succDashv (basis2 K 0) (basis2 K 0) = basis2 K 0 ∧
    (twoDimD3Zero (K := K)).succDashv (basis2 K 1) (basis2 K 1) = basis2 K 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `twoDimD3Raw b` satisfies `(Hq1)` if and only if `b = 0`. -/
theorem twoDimD3Raw_hq1_iff [CharZero K] (b : K) : (twoDimD3Raw b).Hq1 ↔ b = 0 := by
  constructor
  · intro ⟨h1, _⟩
    have h0 := congrFun (h1 (basis2 K 1) (basis2 K 0) (basis2 K 0)) 0
    simp only [twoDimD3Raw_precVdash_apply, twoDimD3Raw_twist_apply, twoDimD3Raw_succVdash_apply,
      basis2_apply, Pi.add_apply] at h0
    norm_num at h0; exact h0
  · rintro rfl; refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Raw 2-dimensional table `D₄(γ)` on `Fin 2 → K`. -/
def twoDimD4Raw (γ : K) : RawHomQuadriDendriform K (Fin 2 → K) where
  twist := mkMat2 0 1 0 0
  precVdash := mkBilin fun x y i ↦ if i = 0 then (x 0 + x 1) * y 1 else 0
  precDashv := mkBilin fun x y i ↦ if i = 1 then γ * x 1 * y 1 else 0
  succVdash := mkBilin fun x y i ↦ if i = 0 then (x 0 + x 1) * y 1 else 0
  succDashv := 0

@[simp, grind =] theorem twoDimD4Raw_twist_apply (γ : K) (x : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Raw γ).twist x i = if i = 0 then x 1 else 0 := by fin_cases i <;> simp [twoDimD4Raw]
@[simp, grind =] theorem twoDimD4Raw_precVdash_apply (γ : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Raw γ).precVdash x y i = if i = 0 then (x 0 + x 1) * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD4Raw]
@[simp, grind =] theorem twoDimD4Raw_precDashv_apply (γ : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Raw γ).precDashv x y i = if i = 1 then γ * x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD4Raw]
@[simp, grind =] theorem twoDimD4Raw_succVdash_apply (γ : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Raw γ).succVdash x y i = if i = 0 then (x 0 + x 1) * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD4Raw]
@[simp, grind =] theorem twoDimD4Raw_succDashv_apply (γ : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Raw γ).succDashv x y i = 0 := by simp [twoDimD4Raw]

/-- Valid 2-dimensional Hom-quadri-dendriform algebra `D₄(0)` on `Fin 2 → K`. -/
def twoDimD4Zero : HomQuadriDendriform K (Fin 2 → K) :=
  mkHomQuadri (mkMat2 0 1 0 0)
    (twoDimD4Raw (K := K) 0).precVdash 0 (twoDimD4Raw (K := K) 0).succVdash 0

@[simp, grind =] theorem twoDimD4Zero_twist_apply (x : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Zero (K := K)).twist x i = if i = 0 then x 1 else 0 := by
  fin_cases i <;> simp [twoDimD4Zero]
@[simp, grind =] theorem twoDimD4Zero_precVdash_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Zero (K := K)).precVdash x y i = if i = 0 then (x 0 + x 1) * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD4Zero]
@[simp, grind =] theorem twoDimD4Zero_precDashv_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Zero (K := K)).precDashv x y i = 0 := by simp [twoDimD4Zero]
@[simp, grind =] theorem twoDimD4Zero_succVdash_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Zero (K := K)).succVdash x y i = if i = 0 then (x 0 + x 1) * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD4Zero]
@[simp, grind =] theorem twoDimD4Zero_succDashv_apply (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD4Zero (K := K)).succDashv x y i = 0 := by simp [twoDimD4Zero]

/-- Basis table verification for `twoDimD4Zero`. -/
theorem twoDimD4Zero_basis_table :
    (twoDimD4Zero (K := K)).precVdash (basis2 K 0) (basis2 K 1) = basis2 K 0 ∧
    (twoDimD4Zero (K := K)).precVdash (basis2 K 1) (basis2 K 1) = basis2 K 0 ∧
    (twoDimD4Zero (K := K)).succVdash (basis2 K 0) (basis2 K 1) = basis2 K 0 ∧
    (twoDimD4Zero (K := K)).succVdash (basis2 K 1) (basis2 K 1) = basis2 K 0 ∧
    (twoDimD4Zero (K := K)).precDashv (basis2 K 1) (basis2 K 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `twoDimD4Raw γ` satisfies `(Hq5)` if and only if `γ = 0`. -/
theorem twoDimD4Raw_hq5_iff (γ : K) : (twoDimD4Raw γ).Hq5 ↔ γ = 0 := by
  constructor
  · intro h5
    have h0 := congrFun (h5 (basis2 K 1) (basis2 K 1) (basis2 K 1)) 0
    simp only [twoDimD4Raw_precDashv_apply, twoDimD4Raw_precVdash_apply, twoDimD4Raw_twist_apply,
      twoDimD4Raw_succDashv_apply, basis2_apply, Pi.add_apply] at h0
    norm_num at h0; exact h0.symm
  · rintro rfl x y z; ext i; fin_cases i <;> simp

/-- Raw 2-dimensional table `D₅(η)` on `Fin 2 → K`. -/
def twoDimD5Raw (η : K) : RawHomQuadriDendriform K (Fin 2 → K) where
  twist := mkMat2 0 1 0 0
  precVdash := mkBilin fun x y i ↦ if i = 0 then (x 0 + x 1) * y 0 else 0
  precDashv := mkBilin fun x y i ↦ if i = 0 then x 0 * y 0 + x 1 * y 1 else 0
  succVdash := mkBilin fun x y i ↦ if i = 0 then x 0 * y 0 + x 1 * y 1 else 0
  succDashv := mkBilin fun x y i ↦ if i = 0 then x 0 * y 0 + η * x 1 * y 1 else 0

@[simp, grind =] theorem twoDimD5Raw_twist_apply (η : K) (x : Fin 2 → K) (i : Fin 2) :
    (twoDimD5Raw η).twist x i = if i = 0 then x 1 else 0 := by fin_cases i <;> simp [twoDimD5Raw]
@[simp, grind =] theorem twoDimD5Raw_precVdash_apply (η : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD5Raw η).precVdash x y i = if i = 0 then (x 0 + x 1) * y 0 else 0 := by
  fin_cases i <;> simp [twoDimD5Raw]
@[simp, grind =] theorem twoDimD5Raw_precDashv_apply (η : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD5Raw η).precDashv x y i = if i = 0 then x 0 * y 0 + x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD5Raw]
@[simp, grind =] theorem twoDimD5Raw_succVdash_apply (η : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD5Raw η).succVdash x y i = if i = 0 then x 0 * y 0 + x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD5Raw]
@[simp, grind =] theorem twoDimD5Raw_succDashv_apply (η : K) (x y : Fin 2 → K) (i : Fin 2) :
    (twoDimD5Raw η).succDashv x y i = if i = 0 then x 0 * y 0 + η * x 1 * y 1 else 0 := by
  fin_cases i <;> simp [twoDimD5Raw]

/-- `twoDimD5Raw η` fails `(Hq1)` at `(e₀, e₀, e₁)` for every `η : K`. -/
theorem twoDimD5Raw_not_hq1 (η : K) : ¬ (twoDimD5Raw η).Hq1 := by
  intro ⟨h1, _⟩; have h0 := congrFun (h1 (basis2 K 0) (basis2 K 0) (basis2 K 1)) 0; simp at h0

/-- Non-exhaustiveness of the 2-dimensional classification over `ℂ`: `HomQuadriDendriform.zero`
is not isomorphic to `twoDimD1 a`, `twoDimD2 a`, `twoDimD3Zero`, or `twoDimD4Zero`. -/
theorem twoDim_not_exhaustive (a : ℂ) :
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 2 → ℂ)) (twoDimD1 a)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 2 → ℂ)) (twoDimD2 a)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 2 → ℂ)) twoDimD3Zero) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 2 → ℂ)) twoDimD4Zero) := by
  refine ⟨isEmpty_homQuadriDendriformEquiv_zero _ (x := basis2 ℂ 0) (y := basis2 ℂ 0) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis2 ℂ 0) (y := basis2 ℂ 0) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis2 ℂ 0) (y := basis2 ℂ 0) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis2 ℂ 0) (y := basis2 ℂ 1) ?_⟩ <;>
    intro h <;> have h0 := congrFun h 0 <;> have h1 := congrFun h 1 <;> simp at h0 h1

end TwoDim

/-! ### 3. 3-Dimensional Classification -/

section ThreeDim

variable {K : Type*} [Field K]

/-- First 3-dimensional Hom-quadri-dendriform algebra `D₁(a)` on `Fin 3 → K`. -/
def threeDimD1 (a : K) : HomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦
    if i = 1 then x 0 * y 0 + x 0 * y 2 + x 2 * y 2 else 0
  mkHomQuadri (mkMat3 a 1 0 0 a 0 0 0 a) op op op
    (mkBilin fun x y i ↦ if i = 1 then x 0 * y 2 + x 2 * y 0 + x 2 * y 2 else 0)

@[simp, grind =] theorem threeDimD1_twist_apply (a : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD1 a).twist x i = match i with
      | 0 => a * x 0 + x 1 | 1 => a * x 1 | 2 => a * x 2 := by fin_cases i <;> simp [threeDimD1]
@[simp, grind =] theorem threeDimD1_precVdash_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD1 a).precVdash x y i = if i = 1 then x 0 * y 0 + x 0 * y 2 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD1]
@[simp, grind =] theorem threeDimD1_precDashv_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD1 a).precDashv x y i = if i = 1 then x 0 * y 0 + x 0 * y 2 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD1]
@[simp, grind =] theorem threeDimD1_succVdash_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD1 a).succVdash x y i = if i = 1 then x 0 * y 0 + x 0 * y 2 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD1]
@[simp, grind =] theorem threeDimD1_succDashv_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD1 a).succDashv x y i = if i = 1 then x 0 * y 2 + x 2 * y 0 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD1]

/-- Second 3-dimensional Hom-quadri-dendriform algebra `D₂(a)` on `Fin 3 → K`. -/
def threeDimD2 (a : K) : HomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦ if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0
  mkHomQuadri (mkMat3 a 1 0 0 a 0 0 0 a) op op op op

@[simp, grind =] theorem threeDimD2_twist_apply (a : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD2 a).twist x i = match i with
      | 0 => a * x 0 + x 1 | 1 => a * x 1 | 2 => a * x 2 := by fin_cases i <;> simp [threeDimD2]
@[simp, grind =] theorem threeDimD2_precVdash_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD2 a).precVdash x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD2]
@[simp, grind =] theorem threeDimD2_precDashv_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD2 a).precDashv x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD2]
@[simp, grind =] theorem threeDimD2_succVdash_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD2 a).succVdash x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD2]
@[simp, grind =] theorem threeDimD2_succDashv_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD2 a).succDashv x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD2]

/-- Third 3-dimensional Hom-quadri-dendriform algebra `D₃(σ, η)` on `Fin 3 → K`. -/
def threeDimD3 (σ η : K) : HomQuadriDendriform K (Fin 3 → K) :=
  mkHomQuadri (mkMat3 0 1 0 0 0 0 0 0 0)
    (mkBilin fun x y i ↦
      if i = 1 then 0 else x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 2)
    (mkBilin fun x y i ↦
      if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 1 + x 2 * y 2 else 0)
    (mkBilin fun x y i ↦ match i with
      | 0 => x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 1 | 1 => 0
      | 2 => x 0 * y 1 + x 1 * y 0 + σ * x 1 * y 1 + x 1 * y 2 + x 2 * y 1 + x 2 * y 2)
    (mkBilin fun x y i ↦
      if i = 2 then x 1 * y 0 + x 1 * y 1 + x 1 * y 2 - η * x 2 * y 1 else 0)

@[simp, grind =] theorem threeDimD3_twist_apply (σ η : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD3 σ η).twist x i = if i = 0 then x 1 else 0 := by fin_cases i <;> simp [threeDimD3]
@[simp, grind =] theorem threeDimD3_precVdash_apply (σ η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD3 σ η).precVdash x y i =
      if i = 1 then 0 else x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD3]
@[simp, grind =] theorem threeDimD3_precDashv_apply (σ η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD3 σ η).precDashv x y i =
      if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD3]
@[simp, grind =] theorem threeDimD3_succVdash_apply (σ η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD3 σ η).succVdash x y i = match i with
      | 0 => x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 1 | 1 => 0
      | 2 => x 0 * y 1 + x 1 * y 0 + σ * x 1 * y 1 + x 1 * y 2 + x 2 * y 1 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD3]
@[simp, grind =] theorem threeDimD3_succDashv_apply (σ η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD3 σ η).succDashv x y i =
      if i = 2 then x 1 * y 0 + x 1 * y 1 + x 1 * y 2 - η * x 2 * y 1 else 0 := by
  fin_cases i <;> simp [threeDimD3]

/-- Fourth 3-dimensional Hom-quadri-dendriform algebra `D₄` on `Fin 3 → K`. -/
def threeDimD4 : HomQuadriDendriform K (Fin 3 → K) :=
  mkHomQuadri (mkMat3 0 1 0 0 0 0 0 0 0)
    (mkBilin fun x y i ↦
      if i = 2 then 0 else x 0 * y 2 + x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 2)
    (mkBilin fun x y i ↦
      if i = 1 then x 0 * y 2 + x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + x 2 * y 2 else 0)
    (mkBilin fun x y i ↦
      if i = 2 then 0 else x 0 * y 2 + x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + x 2 * y 2)
    (mkBilin fun x y i ↦
      if i = 1 then x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + x 2 * y 2 else 0)

@[simp, grind =] theorem threeDimD4_twist_apply (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD4 (K := K)).twist x i = if i = 0 then x 1 else 0 := by
  fin_cases i <;> simp [threeDimD4]
@[simp, grind =] theorem threeDimD4_precVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD4 (K := K)).precVdash x y i =
      if i = 2 then 0 else x 0 * y 2 + x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD4]
@[simp, grind =] theorem threeDimD4_precDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD4 (K := K)).precDashv x y i = if i = 1 then
      x 0 * y 2 + x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD4]
@[simp, grind =] theorem threeDimD4_succVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD4 (K := K)).succVdash x y i = if i = 2 then 0 else
      x 0 * y 2 + x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD4]
@[simp, grind =] theorem threeDimD4_succDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD4 (K := K)).succDashv x y i =
      if i = 1 then x 1 * y 1 + x 1 * y 2 + x 2 * y 0 + x 2 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD4]

/-- Fifth 3-dimensional Hom-quadri-dendriform algebra `D₅(b)` on `Fin 3 → K`. -/
def threeDimD5 (b : K) : HomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦
    if i = 1 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2 else 0
  mkHomQuadri (mkMat3 0 1 0 0 0 0 0 0 b) op op op op

@[simp, grind =] theorem threeDimD5_twist_apply (b : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD5 b).twist x i = match i with | 0 => x 1 | 1 => 0 | 2 => b * x 2 := by
  fin_cases i <;> simp [threeDimD5]
@[simp, grind =] theorem threeDimD5_precVdash_apply (b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD5 b).precVdash x y i =
      if i = 1 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD5]
@[simp, grind =] theorem threeDimD5_precDashv_apply (b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD5 b).precDashv x y i =
      if i = 1 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD5]
@[simp, grind =] theorem threeDimD5_succVdash_apply (b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD5 b).succVdash x y i =
      if i = 1 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD5]
@[simp, grind =] theorem threeDimD5_succDashv_apply (b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD5 b).succDashv x y i =
      if i = 1 then x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD5]

/-- Raw 3-dimensional table `D₆` on `Fin 3 → K`. -/
def threeDimD6Raw : RawHomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦
    if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0
  { twist := mkMat3 0 1 0 0 0 1 0 0 0, precVdash := op, precDashv := op, succVdash := op
    succDashv := mkBilin fun x y i ↦ match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 1 * y 0 + x 1 * y 1 + x 2 * y 2 }

@[simp, grind =] theorem threeDimD6Raw_twist_apply (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD6Raw (K := K)).twist x i = match i with | 0 => x 1 | 1 => x 2 | 2 => 0 := by
  fin_cases i <;> simp [threeDimD6Raw]
@[simp, grind =] theorem threeDimD6Raw_precVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD6Raw (K := K)).precVdash x y i =
      if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD6Raw]
@[simp, grind =] theorem threeDimD6Raw_precDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD6Raw (K := K)).precDashv x y i =
      if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD6Raw]
@[simp, grind =] theorem threeDimD6Raw_succVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD6Raw (K := K)).succVdash x y i =
      if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD6Raw]
@[simp, grind =] theorem threeDimD6Raw_succDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD6Raw (K := K)).succDashv x y i = match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 1 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD6Raw]

/-- `threeDimD6Raw` fails `(Hq2)` at `(e₀, e₀, e₁)`. -/
theorem threeDimD6Raw_not_hq2 : ¬ (threeDimD6Raw (K := K)).Hq2 := by
  intro ⟨_, h2⟩; have h := congrFun (h2 (basis3 K 0) (basis3 K 0) (basis3 K 1)) 2; simp at h

/-- Raw 3-dimensional table `D₇(a)` on `Fin 3 → K`. -/
def threeDimD7Raw (a : K) : RawHomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦ if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0
  { twist := mkMat3 a 1 0 0 a 1 0 0 a, precVdash := op, precDashv := op
    succVdash := mkBilin fun x y i ↦
      if i = 2 then x 0 * y 0 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0
    succDashv := op }

@[simp, grind =] theorem threeDimD7Raw_twist_apply (a : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Raw a).twist x i = match i with
      | 0 => a * x 0 + x 1 | 1 => a * x 1 + x 2 | 2 => a * x 2 := by
  fin_cases i <;> simp [threeDimD7Raw]
@[simp, grind =] theorem threeDimD7Raw_precVdash_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Raw a).precVdash x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD7Raw]
@[simp, grind =] theorem threeDimD7Raw_precDashv_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Raw a).precDashv x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD7Raw]
@[simp, grind =] theorem threeDimD7Raw_succVdash_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Raw a).succVdash x y i =
      if i = 2 then x 0 * y 0 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD7Raw]
@[simp, grind =] theorem threeDimD7Raw_succDashv_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Raw a).succDashv x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD7Raw]

/-- Valid 3-dimensional Hom-quadri-dendriform algebra `D₇(0)` on `Fin 3 → K`. -/
def threeDimD7Zero : HomQuadriDendriform K (Fin 3 → K) :=
  mkHomQuadri (mkMat3 0 1 0 0 0 1 0 0 0)
    (threeDimD7Raw (K := K) 0).precVdash (threeDimD7Raw (K := K) 0).precDashv
    (threeDimD7Raw (K := K) 0).succVdash (threeDimD7Raw (K := K) 0).succDashv

@[simp, grind =] theorem threeDimD7Zero_twist_apply (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Zero (K := K)).twist x i = match i with | 0 => x 1 | 1 => x 2 | 2 => 0 := by
  fin_cases i <;> simp [threeDimD7Zero]
@[simp, grind =] theorem threeDimD7Zero_precVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Zero (K := K)).precVdash x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD7Zero]
@[simp, grind =] theorem threeDimD7Zero_precDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Zero (K := K)).precDashv x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD7Zero]
@[simp, grind =] theorem threeDimD7Zero_succVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Zero (K := K)).succVdash x y i =
      if i = 2 then x 0 * y 0 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD7Zero]
@[simp, grind =] theorem threeDimD7Zero_succDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD7Zero (K := K)).succDashv x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD7Zero]

/-- `threeDimD7Raw a` satisfies `(Hq3)` if and only if `a = 0`. -/
theorem threeDimD7Raw_hq3_iff [CharZero K] (a : K) : (threeDimD7Raw a).Hq3 ↔ a = 0 := by
  constructor
  · intro ⟨h3, _⟩
    have h := congrFun (h3 (basis3 K 0) (basis3 K 0) (basis3 K 2)) 2
    simp only [threeDimD7Raw_succVdash_apply, threeDimD7Raw_twist_apply,
      threeDimD7Raw_precVdash_apply, basis3_apply, Pi.add_apply] at h
    norm_num at h; exact h
  · rintro rfl; refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- Raw 3-dimensional table `D₈` on `Fin 3 → K`. -/
def threeDimD8Raw : RawHomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦ if i = 1 then (x 0 + x 2) * (y 0 + y 2) else 0
  { twist := mkMat3 1 1 0 0 1 1 0 0 1, precVdash := op, succVdash := op, succDashv := op
    precDashv := mkBilin fun x y i ↦ match i with
      | 0 => 0 | 1 => x 0 * y 0 + x 0 * y 2 + x 2 * y 0 | 2 => x 2 * y 2 }

@[simp, grind =] theorem threeDimD8Raw_twist_apply (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD8Raw (K := K)).twist x i = match i with
      | 0 => x 0 + x 1 | 1 => x 1 + x 2 | 2 => x 2 := by fin_cases i <;> simp [threeDimD8Raw]
@[simp, grind =] theorem threeDimD8Raw_precVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD8Raw (K := K)).precVdash x y i = if i = 1 then (x 0 + x 2) * (y 0 + y 2) else 0 := by
  fin_cases i <;> simp [threeDimD8Raw]
@[simp, grind =] theorem threeDimD8Raw_precDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD8Raw (K := K)).precDashv x y i = match i with
      | 0 => 0 | 1 => x 0 * y 0 + x 0 * y 2 + x 2 * y 0 | 2 => x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD8Raw]
@[simp, grind =] theorem threeDimD8Raw_succVdash_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD8Raw (K := K)).succVdash x y i = if i = 1 then (x 0 + x 2) * (y 0 + y 2) else 0 := by
  fin_cases i <;> simp [threeDimD8Raw]
@[simp, grind =] theorem threeDimD8Raw_succDashv_apply (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD8Raw (K := K)).succDashv x y i = if i = 1 then (x 0 + x 2) * (y 0 + y 2) else 0 := by
  fin_cases i <;> simp [threeDimD8Raw]

/-- `threeDimD8Raw` fails `(Hq5)` at `(e₀, e₂, e₂)`. -/
theorem threeDimD8Raw_not_hq5 : ¬ (threeDimD8Raw (K := K)).Hq5 := by
  intro h5; have h := congrFun (h5 (basis3 K 0) (basis3 K 2) (basis3 K 2)) 1; simp at h

/-- Ninth 3-dimensional Hom-quadri-dendriform algebra `D₉(a, b)` on `Fin 3 → K`. -/
def threeDimD9 (a b : K) : HomQuadriDendriform K (Fin 3 → K) :=
  mkHomQuadri (mkMat3 a 0 0 0 b 0 0 0 0)
    (mkBilin fun x y i ↦ if i = 2 then x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + x 2 * y 2 else 0)
    (mkBilin fun x y i ↦ if i = 2 then x 0 * y 0 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0)
    (mkBilin fun x y i ↦ if i = 2 then x 0 * y 0 + x 0 * y 1 + x 1 * y 1 + x 2 * y 2 else 0)
    (mkBilin fun x y i ↦ if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0)

@[simp, grind =] theorem threeDimD9_twist_apply (a b : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD9 a b).twist x i = match i with | 0 => a * x 0 | 1 => b * x 1 | 2 => 0 := by
  fin_cases i <;> simp [threeDimD9]
@[simp, grind =] theorem threeDimD9_precVdash_apply (a b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD9 a b).precVdash x y i =
      if i = 2 then x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD9]
@[simp, grind =] theorem threeDimD9_precDashv_apply (a b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD9 a b).precDashv x y i =
      if i = 2 then x 0 * y 0 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD9]
@[simp, grind =] theorem threeDimD9_succVdash_apply (a b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD9 a b).succVdash x y i =
      if i = 2 then x 0 * y 0 + x 0 * y 1 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD9]
@[simp, grind =] theorem threeDimD9_succDashv_apply (a b : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD9 a b).succDashv x y i =
      if i = 2 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD9]

section ThreeDimD10

variable [CharZero K]

/-- Tenth 3-dimensional Hom-quadri-dendriform algebra `D₁₀(a, b, λ)` on `Fin 3 → K` (in
characteristic zero, where `1 / 2` is invertible). -/
def threeDimD10 (a b lam : K) : HomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦
    if i = 2 then 0 else x 0 * y 2 + x 2 * y 0 + x 2 * y 2
  mkHomQuadri (mkMat3 a 0 0 0 b 0 0 0 0)
    (mkBilin fun x y i ↦ match i with
      | 0 => x 0 * y 2 + x 2 * y 0 + x 2 * y 2
      | 1 => x 0 * y 2 + lam * x 2 * y 0 + (1 / 2 : K) * x 2 * y 2 | 2 => 0)
    op op op

@[simp, grind =] theorem threeDimD10_twist_apply (a b lam : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD10 a b lam).twist x i = match i with | 0 => a * x 0 | 1 => b * x 1 | 2 => 0 := by
  fin_cases i <;> simp [threeDimD10]
@[simp, grind =] theorem threeDimD10_precVdash_apply (a b lam : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD10 a b lam).precVdash x y i = match i with
      | 0 => x 0 * y 2 + x 2 * y 0 + x 2 * y 2
      | 1 => x 0 * y 2 + lam * x 2 * y 0 + (1 / 2 : K) * x 2 * y 2 | 2 => 0 := by
  fin_cases i <;> simp [threeDimD10]
@[simp, grind =] theorem threeDimD10_precDashv_apply (a b lam : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD10 a b lam).precDashv x y i =
      if i = 2 then 0 else x 0 * y 2 + x 2 * y 0 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD10]
@[simp, grind =] theorem threeDimD10_succVdash_apply (a b lam : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD10 a b lam).succVdash x y i =
      if i = 2 then 0 else x 0 * y 2 + x 2 * y 0 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD10]
@[simp, grind =] theorem threeDimD10_succDashv_apply (a b lam : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD10 a b lam).succDashv x y i =
      if i = 2 then 0 else x 0 * y 2 + x 2 * y 0 + x 2 * y 2 := by
  fin_cases i <;> simp [threeDimD10]

end ThreeDimD10

/-- Eleventh 3-dimensional Hom-quadri-dendriform algebra `D₁₁(a, c, η)` on `Fin 3 → K`. -/
def threeDimD11 (a c η : K) : HomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦
    if i = 1 then 0 else (x 0 + x 1 + x 2) * y 1 + x 1 * y 0
  mkHomQuadri (mkMat3 a 0 0 0 0 0 0 0 c) op 0 op
    (mkBilin fun x y i ↦ match i with
      | 0 => x 1 * y 0 + η * x 1 * y 1 | 1 => 0 | 2 => x 1 * y 0 + x 1 * y 1)

@[simp, grind =] theorem threeDimD11_twist_apply (a c η : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD11 a c η).twist x i = match i with | 0 => a * x 0 | 1 => 0 | 2 => c * x 2 := by
  fin_cases i <;> simp [threeDimD11]
@[simp, grind =] theorem threeDimD11_precVdash_apply (a c η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD11 a c η).precVdash x y i =
      if i = 1 then 0 else (x 0 + x 1 + x 2) * y 1 + x 1 * y 0 := by
  fin_cases i <;> simp [threeDimD11]
@[simp, grind =] theorem threeDimD11_precDashv_apply (a c η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD11 a c η).precDashv x y i = 0 := by simp [threeDimD11]
@[simp, grind =] theorem threeDimD11_succVdash_apply (a c η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD11 a c η).succVdash x y i =
      if i = 1 then 0 else (x 0 + x 1 + x 2) * y 1 + x 1 * y 0 := by
  fin_cases i <;> simp [threeDimD11]
@[simp, grind =] theorem threeDimD11_succDashv_apply (a c η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD11 a c η).succDashv x y i = match i with
      | 0 => x 1 * y 0 + η * x 1 * y 1 | 1 => 0 | 2 => x 1 * y 0 + x 1 * y 1 := by
  fin_cases i <;> simp [threeDimD11]

section ThreeDimD12

variable [CharZero K]

/-- Twelfth 3-dimensional Hom-quadri-dendriform algebra `D₁₂(η)` on `Fin 3 → K` (in characteristic
zero, where `1 / 2` is invertible). -/
def threeDimD12 (η : K) : HomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦
    if i = 0 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 2 else 0
  mkHomQuadri (mkMat3 1 0 0 0 0 0 0 0 1) op 0 op
    (mkBilin fun x y i ↦ if i = 0 then x 1 * y 1 + (1 / 2 : K) * η * x 1 * y 2 else 0)

@[simp, grind =] theorem threeDimD12_twist_apply (η : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD12 η).twist x i = match i with | 0 => x 0 | 1 => 0 | 2 => x 2 := by
  fin_cases i <;> simp [threeDimD12]
@[simp, grind =] theorem threeDimD12_precVdash_apply (η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD12 η).precVdash x y i =
      if i = 0 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD12]
@[simp, grind =] theorem threeDimD12_precDashv_apply (η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD12 η).precDashv x y i = 0 := by simp [threeDimD12]
@[simp, grind =] theorem threeDimD12_succVdash_apply (η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD12 η).succVdash x y i =
      if i = 0 then x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD12]
@[simp, grind =] theorem threeDimD12_succDashv_apply (η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD12 η).succDashv x y i =
      if i = 0 then x 1 * y 1 + (1 / 2 : K) * η * x 1 * y 2 else 0 := by
  fin_cases i <;> simp [threeDimD12]

end ThreeDimD12

/-- Thirteenth 3-dimensional Hom-quadri-dendriform algebra `D₁₃(a, b, c)` on `Fin 3 → K`
(with `precDashv = 0`). -/
def threeDimD13 (a b c : K) : HomQuadriDendriform K (Fin 3 → K) :=
  let op := mkBilin (K := K) (n := 3) fun x y i ↦ if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0
  mkHomQuadri (mkMat3 a 0 0 0 b 0 0 0 c) op 0
    (mkBilin fun x y i ↦ if i = 2 then x 0 * y 0 + x 1 * y 0 + x 1 * y 1 else 0) op

@[simp, grind =] theorem threeDimD13_twist_apply (a b c : K) (x : Fin 3 → K) (i : Fin 3) :
    (threeDimD13 a b c).twist x i = match i with
      | 0 => a * x 0 | 1 => b * x 1 | 2 => c * x 2 := by fin_cases i <;> simp [threeDimD13]
@[simp, grind =] theorem threeDimD13_precVdash_apply (a b c : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD13 a b c).precVdash x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD13]
@[simp, grind =] theorem threeDimD13_precDashv_apply (a b c : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD13 a b c).precDashv x y i = 0 := by simp [threeDimD13]
@[simp, grind =] theorem threeDimD13_succVdash_apply (a b c : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD13 a b c).succVdash x y i =
      if i = 2 then x 0 * y 0 + x 1 * y 0 + x 1 * y 1 else 0 := by
  fin_cases i <;> simp [threeDimD13]
@[simp, grind =] theorem threeDimD13_succDashv_apply (a b c : K) (x y : Fin 3 → K) (i : Fin 3) :
    (threeDimD13 a b c).succDashv x y i = if i = 2 then (x 0 + x 1) * (y 0 + y 1) else 0 := by
  fin_cases i <;> simp [threeDimD13]

/-- Non-exhaustiveness of the 3-dimensional classification over `ℂ`: `HomQuadriDendriform.zero`
is not isomorphic to any of the valid 3-dimensional representatives. -/
theorem threeDim_not_exhaustive (a b c σ η lam : ℂ) :
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) (threeDimD1 a)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) (threeDimD2 a)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) (threeDimD3 σ η)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) threeDimD4) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) (threeDimD5 b)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) threeDimD7Zero) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) (threeDimD9 a b)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ))
      (threeDimD10 a b lam)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ))
      (threeDimD11 a c η)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ)) (threeDimD12 η)) ∧
    IsEmpty (HomQuadriDendriformEquiv (HomQuadriDendriform.zero ℂ (Fin 3 → ℂ))
      (threeDimD13 a b c)) := by
  refine ⟨isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 0) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 0) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 1) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 2) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 2) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 0) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 0) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 2) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 1) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 1) ?_,
    isEmpty_homQuadriDendriformEquiv_zero _ (x := basis3 ℂ 0) (y := basis3 ℂ 0) ?_⟩ <;>
    intro h <;> have h0 := congrFun h 0 <;> have h1 := congrFun h 1 <;>
      have h2 := congrFun h 2 <;> simp at h0 h1 h2

end ThreeDim

end Papers.arxiv_2601_00040

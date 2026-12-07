module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "Permutation Polynomials over
   Z_n and T-quaternion Rings", arXiv:2608.09136 (v2), https://arxiv.org/abs/2608.09136.
   Original paper copyright (c) 2026 A. Telveenus, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic

/-!
# T-Quaternion Rings over Commutative Rings

This module constructs the foundational T-quaternion carrier and structural equivalences for
A. Telveenus, *"Permutation Polynomials over $\mathbb{Z}_n$ and T-quaternion Rings"*
(`arXiv:2608.09136v2`):

1. **The diagonal imaginary quaternion and T-quaternion subalgebra**: over any commutative unital
   ring $R$, `TQuaternion.diagImag` denotes the diagonal imaginary element $i + j + k \in
   \mathbb{H}[R]$ satisfying $\|i + j + k\|^2 = 3$ and $(i + j + k)^2 = -3$, and
   `TQuaternion.tQuaternionSubalgebra R` (underlying subring `TQuaternion.tQuaternionSubring R`)
   is the $R$-subalgebra $\mathcal{S}_R = \{w + a(i + j + k) \mid w, a \in R\} \subseteq
   \mathbb{H}[R]$ cut out by $q_i = q_j = q_k$.
2. **The T-quaternion commutative ring `TQuaternion R`**: equipped with its commutative ring
   structure, scalar and diagonal-imaginary coordinates (`re`, `imDiag`), constructor `mk`,
   conjugation `conj`, norm-square `normSq` ($w^2 + 3a^2$), unit characterization
   $q \in U(\mathcal{S}_R) \iff w^2 + 3a^2 \in U(R)$, the $R$-algebra isomorphism
   $\mathcal{S}_R \simeq_R R[\omega]/(\omega^2 + 3)$ (`algEquivQuadraticAlgebra`), functoriality
   (`map`, `ringEquivCongr`, `prodRingEquiv`), Chinese remainder decomposition over
   $\mathbb{Z}_{mn}$ (`zmodMulRingEquiv`), and cardinality formulas.

## Main declarations

- `TQuaternion.diagImag`, `TQuaternion.normSq_diagImag`, `TQuaternion.diagImag_sq`: the diagonal
  imaginary quaternion $i + j + k \in \mathbb{H}[R]$ with norm-square $3$ and square $-3$.
- `TQuaternion.tQuaternionSubalgebra`, `TQuaternion.tQuaternionSubring`, `TQuaternion`: the
  T-quaternion subalgebra, subring, and commutative ring $\mathcal{S}_R \subseteq \mathbb{H}[R]$.
- `TQuaternion.mk`, `TQuaternion.re`, `TQuaternion.imDiag`, `TQuaternion.conj`,
  `TQuaternion.normSq`: coordinate API, conjugation, and norm-square $w^2 + 3a^2$ on
  $\mathcal{S}_R$.
- `TQuaternion.isUnit_iff_isUnit_normSq`, `TQuaternion.isUnit_iff`, `TQuaternion.isUnit_mk_iff`:
  invertibility characterization $w + a(i + j + k) \in U(\mathcal{S}_R) \iff w^2 + 3a^2 \in U(R)$.
- `TQuaternion.equivProd`, `TQuaternion.algEquivQuadraticAlgebra`, `TQuaternion.map`,
  `TQuaternion.ringEquivCongr`, `TQuaternion.prodRingEquiv`, `TQuaternion.zmodMulRingEquiv`,
  `TQuaternion.natCard_eq`, `TQuaternion.natCard_zmod`, `TQuaternion.natCard_units_zmod_mul`:
  structural isomorphisms and cardinalities.

## Source correspondence

- Section 2 (`T-quaternions.tex`, lines 67–135) and Section 4
  ordered-pair notation (line 250):
  `TQuaternion.diagImag`, `TQuaternion.tQuaternionSubalgebra`, `TQuaternion.tQuaternionSubring`,
  `TQuaternion`, `TQuaternion.conj`, `TQuaternion.normSq`,
  `TQuaternion.isUnit_iff_isUnit_normSq`, `TQuaternion.isUnit_iff`, `TQuaternion.equivProd`,
  `TQuaternion.algEquivQuadraticAlgebra`, `TQuaternion.zmodMulRingEquiv`,
  `TQuaternion.natCard_eq`, `TQuaternion.natCard_zmod`, `TQuaternion.natCard_units_zmod_mul`.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.«arxiv_2608_09136»

namespace TQuaternion

section DiagImagCoords

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The diagonal pure imaginary quaternion
$i + j + k = \langle 0, 1, 1, 1 \rangle \in \mathbb{H}[R]$. -/
def diagImag : ℍ[R] :=
  ⟨0, 1, 1, 1⟩

/-- Definitional unfolding of `TQuaternion.diagImag`. -/
theorem diagImag_def : (diagImag : ℍ[R]) = ⟨0, 1, 1, 1⟩ := rfl

/-- Real part of `TQuaternion.diagImag`. -/
@[simp] theorem re_diagImag : (diagImag : ℍ[R]).re = 0 := rfl

/-- First imaginary coordinate of `TQuaternion.diagImag`. -/
@[simp] theorem imI_diagImag : (diagImag : ℍ[R]).imI = 1 := rfl

/-- Second imaginary coordinate of `TQuaternion.diagImag`. -/
@[simp] theorem imJ_diagImag : (diagImag : ℍ[R]).imJ = 1 := rfl

/-- Third imaginary coordinate of `TQuaternion.diagImag`. -/
@[simp] theorem imK_diagImag : (diagImag : ℍ[R]).imK = 1 := rfl

end DiagImagCoords

section SubringAndCarrier

variable {R : Type*} [CommRing R]

/-- `TQuaternion.diagImag` is purely imaginary. -/
@[simp] theorem im_diagImag : (diagImag : ℍ[R]).im = diagImag := rfl

/-- Quaternion conjugation negates `TQuaternion.diagImag`. -/
@[simp]
theorem star_diagImag : star (diagImag : ℍ[R]) = -diagImag := by
  ext <;> simp

/-- Over any commutative ring $R$, the norm-square of $i + j + k \in \mathbb{H}[R]$ is $3$. -/
@[simp]
theorem normSq_diagImag : Quaternion.normSq (diagImag : ℍ[R]) = 3 := by
  rw [Quaternion.normSq_def']
  simp
  ring

/-- Over any commutative ring $R$, $(i + j + k)^2 = -3$ in $\mathbb{H}[R]$. -/
@[simp]
theorem diagImag_sq : (diagImag : ℍ[R]) ^ 2 = (-3 : ℍ[R]) := by
  rw [sq]
  ext <;>
    simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]
  ring

variable (R) in
/-- The T-quaternion $R$-subalgebra $\mathcal{S}_R = \{q \in \mathbb{H}[R] \mid q_i = q_j = q_k\}$
consisting of quaternions of the form $w + a(i + j + k)$ with $w, a \in R$. -/
def tQuaternionSubalgebra : Subalgebra R ℍ[R] where
  carrier := {q : ℍ[R] | q.imI = q.imJ ∧ q.imJ = q.imK}
  mul_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · simp only [Quaternion.imI_mul, Quaternion.imJ_mul, hp.1, hp.2, hq.1, hq.2]
      ring
    · simp only [Quaternion.imJ_mul, Quaternion.imK_mul, hp.1, hp.2, hq.1, hq.2]
      ring
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {p q} hp hq :=
    ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  algebraMap_mem' _ := ⟨rfl, rfl⟩

/-- Membership criterion for `TQuaternion.tQuaternionSubalgebra`. -/
@[simp, grind =]
theorem mem_tQuaternionSubalgebra_iff {q : ℍ[R]} :
    q ∈ tQuaternionSubalgebra R ↔ q.imI = q.imJ ∧ q.imJ = q.imK :=
  Iff.rfl

/-- A quaternion $q \in \mathbb{H}[R]$ lies in `tQuaternionSubalgebra R` if and only if
$q = w + a(i + j + k)$ for some $w, a \in R$. -/
theorem mem_tQuaternionSubalgebra_iff_exists {q : ℍ[R]} :
    q ∈ tQuaternionSubalgebra R ↔ ∃ w a : R, q = (w : ℍ[R]) + a • diagImag := by
  rw [mem_tQuaternionSubalgebra_iff]
  refine ⟨fun ⟨hIJ, hJK⟩ ↦ ⟨q.re, q.imI, ?_⟩, ?_⟩
  · ext <;> simp [hIJ, hJK]
  · rintro ⟨w, a, rfl⟩
    simp

/-- Every scalar quaternion $w \in \mathbb{H}[R]$ belongs to `tQuaternionSubalgebra R`. -/
theorem coe_mem_tQuaternionSubalgebra (w : R) : (w : ℍ[R]) ∈ tQuaternionSubalgebra R :=
  ⟨rfl, rfl⟩

/-- The diagonal imaginary unit $i + j + k$ belongs to `tQuaternionSubalgebra R`. -/
theorem diagImag_mem_tQuaternionSubalgebra : (diagImag : ℍ[R]) ∈ tQuaternionSubalgebra R :=
  ⟨rfl, rfl⟩

/-- Computable decidability of membership in `tQuaternionSubalgebra R` from `DecidableEq R`. -/
instance instDecidablePredMemTQuaternionSubalgebra [DecidableEq R] :
    DecidablePred (· ∈ tQuaternionSubalgebra R) :=
  fun q ↦ decidable_of_iff (q.imI = q.imJ ∧ q.imJ = q.imK) mem_tQuaternionSubalgebra_iff.symm

variable (R) in
/-- The T-quaternion subring $\mathcal{S}_R \subseteq \mathbb{H}[R]$ underlying
`tQuaternionSubalgebra R`. -/
def tQuaternionSubring : Subring ℍ[R] :=
  (tQuaternionSubalgebra R).toSubring

variable (R) in
/-- Definitional unfolding of `TQuaternion.tQuaternionSubring`. -/
theorem tQuaternionSubring_def :
    tQuaternionSubring R = (tQuaternionSubalgebra R).toSubring :=
  rfl

/-- Membership criterion for `TQuaternion.tQuaternionSubring`. -/
@[simp, grind =]
theorem mem_tQuaternionSubring_iff {q : ℍ[R]} :
    q ∈ tQuaternionSubring R ↔ q.imI = q.imJ ∧ q.imJ = q.imK :=
  Iff.rfl

/-- A quaternion $q \in \mathbb{H}[R]$ lies in `tQuaternionSubring R` if and only if
$q = w + a(i + j + k)$ for some $w, a \in R$. -/
theorem mem_tQuaternionSubring_iff_exists {q : ℍ[R]} :
    q ∈ tQuaternionSubring R ↔ ∃ w a : R, q = (w : ℍ[R]) + a • diagImag :=
  mem_tQuaternionSubalgebra_iff_exists

/-- The T-quaternion subring $\mathcal{S}_R$ is closed under quaternion conjugation `star`. -/
theorem star_mem_tQuaternionSubring {q : ℍ[R]} (hq : q ∈ tQuaternionSubring R) :
    star q ∈ tQuaternionSubring R := by
  rw [mem_tQuaternionSubring_iff] at hq ⊢
  simp [hq.1, hq.2]

/-- Computable decidability of membership in `tQuaternionSubring R` from `DecidableEq R`. -/
instance instDecidablePredMemTQuaternionSubring [DecidableEq R] :
    DecidablePred (· ∈ tQuaternionSubring R) :=
  fun q ↦ decidable_of_iff (q.imI = q.imJ ∧ q.imJ = q.imK) mem_tQuaternionSubring_iff.symm

end SubringAndCarrier

end TQuaternion

/-- The **T-quaternion ring** $\mathcal{S}_R = \{w + a(i + j + k) \mid w, a \in R\}$ over a
commutative ring $R$, defined as the subtype of `TQuaternion.tQuaternionSubalgebra R`. -/
abbrev TQuaternion (R : Type*) [CommRing R] : Type _ :=
  ↥(TQuaternion.tQuaternionSubalgebra R)

namespace TQuaternion

/-- Commutative ring structure on `TQuaternion R`, extending the subalgebra `Ring` instance so that
there is no `Ring` or `Algebra` instance diamond. -/
instance instCommRingTQuaternion (R : Type*) [CommRing R] : CommRing (TQuaternion R) :=
  { (inferInstance : Ring (TQuaternion R)) with
    mul_comm := fun p q ↦ by
      apply Subtype.ext
      ext <;> simp [p.2.1, p.2.2, q.2.1, q.2.2] <;> ring }

section Coordinates

variable {R : Type*} [CommRing R]

/-- Construct the T-quaternion $w + a(i + j + k) \in \mathcal{S}_R$ from its scalar part $w \in R$
and common imaginary coordinate $a \in R$. -/
def mk (w a : R) : TQuaternion R :=
  ⟨⟨w, a, a, a⟩, rfl, rfl⟩

/-- The real (scalar) part $w \in R$ of a T-quaternion $q = w + a(i + j + k) \in \mathcal{S}_R$. -/
def re (q : TQuaternion R) : R :=
  (q : ℍ[R]).re

/-- The common imaginary coordinate $a \in R$ of a T-quaternion
$q = w + a(i + j + k) \in \mathcal{S}_R$. -/
def imDiag (q : TQuaternion R) : R :=
  (q : ℍ[R]).imI

/-- Definitional unfolding of `TQuaternion.mk`. -/
theorem mk_def (w a : R) : mk w a = (⟨⟨w, a, a, a⟩, rfl, rfl⟩ : TQuaternion R) :=
  rfl

/-- Definitional unfolding of `TQuaternion.re`. -/
theorem re_def (q : TQuaternion R) : q.re = (q : ℍ[R]).re :=
  rfl

/-- Definitional unfolding of `TQuaternion.imDiag`. -/
theorem imDiag_def (q : TQuaternion R) : q.imDiag = (q : ℍ[R]).imI :=
  rfl

/-- Two T-quaternions are equal if they have the same `re` and `imDiag` coordinates. -/
@[ext]
theorem ext {p q : TQuaternion R} (hre : p.re = q.re) (him : p.imDiag = q.imDiag) : p = q := by
  apply Subtype.ext
  have hpJ : (p : ℍ[R]).imJ = p.imDiag := p.2.1.symm
  have hpK : (p : ℍ[R]).imK = p.imDiag := (p.2.1.trans p.2.2).symm
  have hqJ : (q : ℍ[R]).imJ = q.imDiag := q.2.1.symm
  have hqK : (q : ℍ[R]).imK = q.imDiag := (q.2.1.trans q.2.2).symm
  exact Quaternion.ext _ _ hre him (hpJ.trans (him.trans hqJ.symm)) (hpK.trans (him.trans hqK.symm))

/-- Real coordinate of `mk w a`. -/
@[simp] theorem re_mk (w a : R) : (mk w a).re = w := rfl

/-- Diagonal imaginary coordinate of `mk w a`. -/
@[simp] theorem imDiag_mk (w a : R) : (mk w a).imDiag = a := rfl

/-- Ambient quaternion coercion of `mk w a`. -/
@[simp] theorem coe_mk (w a : R) : ((mk w a : TQuaternion R) : ℍ[R]) = ⟨w, a, a, a⟩ := rfl

/-- Real part of the coerced quaternion `(q : ℍ[R])`. -/
@[simp] theorem re_coe (q : TQuaternion R) : (q : ℍ[R]).re = q.re := rfl

/-- First imaginary coordinate of `(q : ℍ[R])`. -/
@[simp] theorem imI_coe (q : TQuaternion R) : (q : ℍ[R]).imI = q.imDiag := rfl

/-- Second imaginary coordinate of `(q : ℍ[R])`. -/
@[simp] theorem imJ_coe (q : TQuaternion R) : (q : ℍ[R]).imJ = q.imDiag := q.2.1.symm

/-- Third imaginary coordinate of `(q : ℍ[R])`. -/
@[simp] theorem imK_coe (q : TQuaternion R) : (q : ℍ[R]).imK = q.imDiag :=
  (q.2.1.trans q.2.2).symm

/-- Reconstructing a T-quaternion from its `re` and `imDiag` coordinates. -/
@[simp] theorem mk_re_imDiag (q : TQuaternion R) : mk q.re q.imDiag = q := by ext <;> rfl

/-- Basis decomposition of a T-quaternion inside $\mathbb{H}[R]$ as $w + a(i + j + k)$. -/
theorem coe_eq_re_add_imDiag_smul (q : TQuaternion R) :
    (q : ℍ[R]) = (q.re : ℍ[R]) + q.imDiag • diagImag := by
  ext <;> simp

/-- Real coordinate of `0 : TQuaternion R`. -/
@[simp] theorem re_zero : (0 : TQuaternion R).re = 0 := rfl

/-- Diagonal imaginary coordinate of `0 : TQuaternion R`. -/
@[simp] theorem imDiag_zero : (0 : TQuaternion R).imDiag = 0 := rfl

/-- `mk 0 0` is the zero T-quaternion. -/
@[simp] theorem mk_zero_zero : (mk 0 0 : TQuaternion R) = 0 := by ext <;> rfl

/-- Real coordinate of `1 : TQuaternion R`. -/
@[simp] theorem re_one : (1 : TQuaternion R).re = 1 := rfl

/-- Diagonal imaginary coordinate of `1 : TQuaternion R`. -/
@[simp] theorem imDiag_one : (1 : TQuaternion R).imDiag = 0 := rfl

/-- `mk 1 0` is the multiplicative identity in `TQuaternion R`. -/
@[simp] theorem mk_one_zero : (mk 1 0 : TQuaternion R) = 1 := by ext <;> rfl

/-- Real coordinate of a natural-number cast in `TQuaternion R`. -/
@[simp] theorem re_natCast (n : ℕ) : (n : TQuaternion R).re = n := rfl

/-- Diagonal imaginary coordinate of a natural-number cast in `TQuaternion R`. -/
@[simp] theorem imDiag_natCast (n : ℕ) : (n : TQuaternion R).imDiag = 0 := rfl

/-- Real coordinate of an integer cast in `TQuaternion R`. -/
@[simp] theorem re_intCast (z : ℤ) : (z : TQuaternion R).re = z := rfl

/-- Diagonal imaginary coordinate of an integer cast in `TQuaternion R`. -/
@[simp] theorem imDiag_intCast (z : ℤ) : (z : TQuaternion R).imDiag = 0 := rfl

/-- Real coordinate of `algebraMap R (TQuaternion R) r`. -/
@[simp] theorem re_algebraMap (r : R) : (algebraMap R (TQuaternion R) r).re = r := rfl

/-- Diagonal imaginary coordinate of `algebraMap R (TQuaternion R) r`. -/
@[simp] theorem imDiag_algebraMap (r : R) : (algebraMap R (TQuaternion R) r).imDiag = 0 := rfl

/-- `algebraMap R (TQuaternion R) r` equals `mk r 0`. -/
theorem algebraMap_eq_mk (r : R) : algebraMap R (TQuaternion R) r = mk r 0 := by ext <;> rfl

/-- Real coordinate of a sum in `TQuaternion R`. -/
@[simp] theorem re_add (p q : TQuaternion R) : (p + q).re = p.re + q.re := rfl

/-- Diagonal imaginary coordinate of a sum in `TQuaternion R`. -/
@[simp] theorem imDiag_add (p q : TQuaternion R) : (p + q).imDiag = p.imDiag + q.imDiag := rfl

/-- Addition of T-quaternions in `mk` coordinates. -/
@[simp] theorem mk_add_mk (w₁ a₁ w₂ a₂ : R) : mk w₁ a₁ + mk w₂ a₂ = mk (w₁ + w₂) (a₁ + a₂) := by
  ext <;> rfl

/-- Real coordinate of a negation in `TQuaternion R`. -/
@[simp] theorem re_neg (q : TQuaternion R) : (-q).re = -q.re := rfl

/-- Diagonal imaginary coordinate of a negation in `TQuaternion R`. -/
@[simp] theorem imDiag_neg (q : TQuaternion R) : (-q).imDiag = -q.imDiag := rfl

/-- Negation of a T-quaternion in `mk` coordinates. -/
@[simp] theorem neg_mk (w a : R) : -mk w a = mk (-w) (-a) := by ext <;> rfl

/-- Real coordinate of a difference in `TQuaternion R`. -/
@[simp] theorem re_sub (p q : TQuaternion R) : (p - q).re = p.re - q.re := rfl

/-- Diagonal imaginary coordinate of a difference in `TQuaternion R`. -/
@[simp] theorem imDiag_sub (p q : TQuaternion R) : (p - q).imDiag = p.imDiag - q.imDiag := rfl

/-- Subtraction of T-quaternions in `mk` coordinates. -/
@[simp] theorem mk_sub_mk (w₁ a₁ w₂ a₂ : R) : mk w₁ a₁ - mk w₂ a₂ = mk (w₁ - w₂) (a₁ - a₂) := by
  ext <;> rfl

/-- Real coordinate of scalar multiplication on `TQuaternion R`. -/
@[simp] theorem re_smul (r : R) (q : TQuaternion R) : (r • q).re = r * q.re := rfl

/-- Diagonal imaginary coordinate of scalar multiplication on `TQuaternion R`. -/
@[simp] theorem imDiag_smul (r : R) (q : TQuaternion R) : (r • q).imDiag = r * q.imDiag := rfl

/-- Scalar multiplication on `TQuaternion R` in `mk` coordinates. -/
@[simp] theorem smul_mk (r w a : R) : r • mk w a = mk (r * w) (r * a) := by ext <;> rfl

/-- Real coordinate of a product in `TQuaternion R`:
$(w_1 + a_1 \omega)(w_2 + a_2 \omega)$ has scalar part $w_1 w_2 - 3 a_1 a_2$. -/
@[simp]
theorem re_mul (p q : TQuaternion R) :
    (p * q).re = p.re * q.re - 3 * p.imDiag * q.imDiag := by
  change ((p : ℍ[R]) * (q : ℍ[R])).re = p.re * q.re - 3 * p.imDiag * q.imDiag
  simp only [Quaternion.re_mul, re_coe, imI_coe, imJ_coe, imK_coe]
  ring

/-- Diagonal imaginary coordinate of a product in `TQuaternion R`:
$(w_1 + a_1 \omega)(w_2 + a_2 \omega)$ has imaginary coordinate $w_1 a_2 + a_1 w_2$. -/
@[simp]
theorem imDiag_mul (p q : TQuaternion R) :
    (p * q).imDiag = p.re * q.imDiag + p.imDiag * q.re := by
  change ((p : ℍ[R]) * (q : ℍ[R])).imI = p.re * q.imDiag + p.imDiag * q.re
  simp only [Quaternion.imI_mul, re_coe, imI_coe, imJ_coe, imK_coe]
  ring

/-- Multiplication of T-quaternions in `mk` coordinates. -/
@[simp]
theorem mk_mul_mk (w₁ a₁ w₂ a₂ : R) :
    mk w₁ a₁ * mk w₂ a₂ = mk (w₁ * w₂ - 3 * a₁ * a₂) (w₁ * a₂ + a₁ * w₂) := by
  ext <;> simp

/-- Real coordinate of the square of a T-quaternion: $(w + a\omega)^2$ has real part
$w^2 - 3a^2$. -/
@[simp]
theorem re_sq (q : TQuaternion R) : (q ^ 2).re = q.re ^ 2 - 3 * q.imDiag ^ 2 := by
  rw [sq, re_mul]
  ring

/-- Diagonal imaginary coordinate of the square of a T-quaternion: $(w + a\omega)^2$ has imaginary
coordinate $2 w a$. -/
@[simp]
theorem imDiag_sq (q : TQuaternion R) : (q ^ 2).imDiag = 2 * q.re * q.imDiag := by
  rw [sq, imDiag_mul]
  ring

end Coordinates

section ConjAndNorm

variable {R : Type*} [CommRing R]

/-- Quaternion conjugation $w + a(i + j + k) \mapsto w - a(i + j + k)$ restricted to
`TQuaternion R`. -/
def conj (q : TQuaternion R) : TQuaternion R :=
  mk q.re (-q.imDiag)

/-- Definitional unfolding of `TQuaternion.conj`. -/
theorem conj_def (q : TQuaternion R) : q.conj = mk q.re (-q.imDiag) := rfl

/-- Conjugation preserves the real coordinate. -/
@[simp] theorem re_conj (q : TQuaternion R) : q.conj.re = q.re := rfl

/-- Conjugation negates the diagonal imaginary coordinate. -/
@[simp] theorem imDiag_conj (q : TQuaternion R) : q.conj.imDiag = -q.imDiag := rfl

/-- Conjugation in `mk` coordinates. -/
@[simp] theorem conj_mk (w a : R) : (mk w a).conj = mk w (-a) := rfl

/-- Conjugation on `TQuaternion R` is an involution. -/
@[simp] theorem conj_conj (q : TQuaternion R) : q.conj.conj = q := by ext <;> simp

/-- Coercion to `ℍ[R]` intertwines `TQuaternion.conj` with `star`. -/
@[simp]
theorem coe_conj (q : TQuaternion R) : ((q.conj : TQuaternion R) : ℍ[R]) = star (q : ℍ[R]) := by
  ext <;> simp [conj_def]

/-- The norm-square $\|q\|^2 = w^2 + 3a^2 \in R$ of a T-quaternion
$q = w + a(i + j + k) \in \mathcal{S}_R$. -/
def normSq (q : TQuaternion R) : R :=
  q.re ^ 2 + 3 * q.imDiag ^ 2

/-- Definitional unfolding of `TQuaternion.normSq`. -/
theorem normSq_def (q : TQuaternion R) : q.normSq = q.re ^ 2 + 3 * q.imDiag ^ 2 := rfl

/-- Norm-square of `mk w a` equals $w^2 + 3a^2$. -/
@[simp] theorem normSq_mk (w a : R) : (mk w a).normSq = w ^ 2 + 3 * a ^ 2 := rfl

/-- `TQuaternion.normSq` agrees with `Quaternion.normSq` on the ambient quaternion
algebra $\mathbb{H}[R]$. -/
theorem normSq_eq_quaternion_normSq (q : TQuaternion R) :
    q.normSq = Quaternion.normSq (q : ℍ[R]) := by
  rw [normSq_def, Quaternion.normSq_def', re_coe, imI_coe, imJ_coe, imK_coe]
  ring

/-- Multiplying a T-quaternion by its conjugate yields the scalar `mk q.normSq 0`. -/
theorem mul_conj (q : TQuaternion R) : q * q.conj = mk q.normSq 0 := by
  ext <;> simp [normSq_def] <;> ring

/-- Multiplying the conjugate of a T-quaternion by the T-quaternion yields `mk q.normSq 0`. -/
theorem conj_mul (q : TQuaternion R) : q.conj * q = mk q.normSq 0 := by
  rw [mul_comm, mul_conj]

/-- Multiplicativity of `TQuaternion.normSq`. -/
@[simp]
theorem normSq_mul (p q : TQuaternion R) : (p * q).normSq = p.normSq * q.normSq := by
  simp only [normSq_def, re_mul, imDiag_mul]
  ring

/-- Norm-square of `1 : TQuaternion R` is `1`. -/
@[simp] theorem normSq_one : (1 : TQuaternion R).normSq = 1 := by simp [normSq_def]

/-- Norm-square of `0 : TQuaternion R` is `0`. -/
@[simp] theorem normSq_zero : (0 : TQuaternion R).normSq = 0 := by simp [normSq_def]

/-- A T-quaternion $q \in \mathcal{S}_R$ is a unit in $\mathcal{S}_R$ if and only if its
norm-square $q.\mathrm{normSq}$ is a unit in $R$. -/
theorem isUnit_iff_isUnit_normSq {q : TQuaternion R} : IsUnit q ↔ IsUnit q.normSq := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨⟨(u : TQuaternion R).normSq, (↑u⁻¹ : TQuaternion R).normSq, ?_, ?_⟩, rfl⟩
    · rw [← normSq_mul, Units.mul_inv, normSq_one]
    · rw [← normSq_mul, Units.inv_mul, normSq_one]
  · rintro ⟨v, hv⟩
    refine IsUnit.of_mul_eq_one (q.conj * mk (↑v⁻¹ : R) 0) ?_
    rw [← mul_assoc, mul_conj, mk_mul_mk]
    ext
    · simp [← hv]
    · simp

/-- Coordinate characterization of units in $\mathcal{S}_R$: $q = w + a(i + j + k)$ is invertible
in $\mathcal{S}_R$ if and only if $w^2 + 3a^2$ is invertible in $R$. -/
theorem isUnit_iff {q : TQuaternion R} : IsUnit q ↔ IsUnit (q.re ^ 2 + 3 * q.imDiag ^ 2) :=
  isUnit_iff_isUnit_normSq

/-- Invertibility criterion for `mk w a` in `TQuaternion R`. -/
@[simp]
theorem isUnit_mk_iff {w a : R} : IsUnit (mk w a) ↔ IsUnit (w ^ 2 + 3 * a ^ 2) :=
  isUnit_iff

end ConjAndNorm

section EquivalencesAndFunctoriality

/-- Coordinate bijection between `TQuaternion R` and $R \times R$ sending
$w + a(i + j + k) \mapsto (w, a)$. -/
def equivProd (R : Type*) [CommRing R] : TQuaternion R ≃ R × R where
  toFun q := (q.re, q.imDiag)
  invFun p := mk p.1 p.2
  left_inv := mk_re_imDiag
  right_inv p := by simp

/-- Definitional unfolding of `TQuaternion.equivProd`. -/
theorem equivProd_def (R : Type*) [CommRing R] :
    equivProd R = ⟨fun q ↦ (q.re, q.imDiag), fun p ↦ mk p.1 p.2, mk_re_imDiag, fun _ ↦ rfl⟩ :=
  rfl

/-- Forward application of `TQuaternion.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply {R : Type*} [CommRing R] (q : TQuaternion R) :
    equivProd R q = (q.re, q.imDiag) := rfl

/-- Inverse application of `TQuaternion.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply {R : Type*} [CommRing R] (p : R × R) :
    (equivProd R).symm p = mk p.1 p.2 := rfl

/-- Computable decidable equality on `TQuaternion R` induced by `DecidableEq R`. -/
instance instDecidableEq {R : Type*} [CommRing R] [DecidableEq R] : DecidableEq (TQuaternion R) :=
  (equivProd R).decidableEq

/-- Finiteness of `TQuaternion R` over a finite commutative ring $R$. -/
instance instFinite {R : Type*} [CommRing R] [Finite R] : Finite (TQuaternion R) :=
  Finite.of_equiv (R × R) (equivProd R).symm

/-- Computable `Fintype` structure on `TQuaternion R` over a `Fintype` commutative ring $R$. -/
instance instFintype {R : Type*} [CommRing R] [Fintype R] : Fintype (TQuaternion R) :=
  Fintype.ofEquiv (R × R) (equivProd R).symm

/-- Canonical $R$-algebra isomorphism between the T-quaternion ring $\mathcal{S}_R$ and the
quadratic $R$-algebra `QuadraticAlgebra R (-3) 0` ($\omega^2 = -3$). -/
def algEquivQuadraticAlgebra (R : Type*) [CommRing R] :
    TQuaternion R ≃ₐ[R] QuadraticAlgebra R (-3) 0 where
  toFun q := ⟨q.re, q.imDiag⟩
  invFun z := mk z.re z.im
  left_inv := mk_re_imDiag
  right_inv z := by simp
  map_mul' p q := by
    ext <;> simp
    ring
  map_add' _ _ := by rfl
  commutes' r := by simp

/-- Forward application of `TQuaternion.algEquivQuadraticAlgebra`. -/
@[simp, grind =]
theorem algEquivQuadraticAlgebra_apply {R : Type*} [CommRing R] (q : TQuaternion R) :
    algEquivQuadraticAlgebra R q = ⟨q.re, q.imDiag⟩ := rfl

/-- Inverse application of `TQuaternion.algEquivQuadraticAlgebra`. -/
@[simp, grind =]
theorem algEquivQuadraticAlgebra_symm_apply {R : Type*} [CommRing R]
    (z : QuadraticAlgebra R (-3) 0) :
    (algEquivQuadraticAlgebra R).symm z = mk z.re z.im := rfl

/-- Functorial ring homomorphism $\mathcal{S}_R \to \mathcal{S}_S$ induced by a ring homomorphism
$f : R \to S$, acting coordinatewise via $w + a(i + j + k) \mapsto f(w) + f(a)(i + j + k)$. -/
def map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    TQuaternion R →+* TQuaternion S where
  toFun q := mk (f q.re) (f q.imDiag)
  map_one' := by simp
  map_mul' p q := by ext <;> simp [map_ofNat]
  map_zero' := by simp
  map_add' p q := by ext <;> simp

/-- Evaluation formula for `TQuaternion.map`. -/
theorem map_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : TQuaternion R) :
    map f q = mk (f q.re) (f q.imDiag) := rfl

/-- Real coordinate of `TQuaternion.map f q`. -/
@[simp]
theorem re_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : TQuaternion R) :
    (map f q).re = f q.re := rfl

/-- Diagonal imaginary coordinate of `TQuaternion.map f q`. -/
@[simp]
theorem imDiag_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : TQuaternion R) :
    (map f q).imDiag = f q.imDiag := rfl

/-- Action of `TQuaternion.map` on `mk w a`. -/
@[simp]
theorem map_mk {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w a : R) :
    map f (mk w a) = mk (f w) (f a) := rfl

/-- `TQuaternion.map` preserves the identity ring homomorphism. -/
@[simp]
theorem map_id {R : Type*} [CommRing R] :
    map (RingHom.id R) = RingHom.id (TQuaternion R) := by
  ext q <;> rfl

/-- `TQuaternion.map` preserves composition of ring homomorphisms. -/
@[simp]
theorem map_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    map (g.comp f) = (map g).comp (map f) := by
  ext q <;> rfl

/-- Ring isomorphism $\mathcal{S}_R \simeq+* \mathcal{S}_S$ induced by a ring isomorphism
$e : R \simeq+* S$. -/
def ringEquivCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    TQuaternion R ≃+* TQuaternion S where
  toFun := map (e : R →+* S)
  invFun := map (e.symm : S →+* R)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' := (map (e : R →+* S)).map_mul
  map_add' := (map (e : R →+* S)).map_add

/-- Forward application of `TQuaternion.ringEquivCongr`. -/
@[simp]
theorem ringEquivCongr_apply {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (q : TQuaternion R) :
    ringEquivCongr e q = map (e : R →+* S) q := rfl

/-- Inverse application of `TQuaternion.ringEquivCongr`. -/
@[simp]
theorem ringEquivCongr_symm_apply {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (q : TQuaternion S) :
    (ringEquivCongr e).symm q = map (e.symm : S →+* R) q := rfl

/-- Coercing `TQuaternion.ringEquivCongr e` to a `RingHom` gives `map ↑e`. -/
@[simp]
theorem coe_ringEquivCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (ringEquivCongr e : TQuaternion R →+* TQuaternion S) = map (e : R →+* S) := rfl

/-- Canonical ring isomorphism
$\mathcal{S}_{R \times S} \simeq+* \mathcal{S}_R \times \mathcal{S}_S$ over a product of commutative
rings. -/
def prodRingEquiv (R S : Type*) [CommRing R] [CommRing S] :
    TQuaternion (R × S) ≃+* TQuaternion R × TQuaternion S where
  toFun q := (map (RingHom.fst R S) q, map (RingHom.snd R S) q)
  invFun p := mk (p.1.re, p.2.re) (p.1.imDiag, p.2.imDiag)
  left_inv q := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' p q := by ext <;> simp
  map_add' p q := by ext <;> simp

/-- Forward application of `TQuaternion.prodRingEquiv`. -/
@[simp, grind =]
theorem prodRingEquiv_apply {R S : Type*} [CommRing R] [CommRing S] (q : TQuaternion (R × S)) :
    prodRingEquiv R S q = (map (RingHom.fst R S) q, map (RingHom.snd R S) q) := rfl

/-- Inverse application of `TQuaternion.prodRingEquiv`. -/
@[simp, grind =]
theorem prodRingEquiv_symm_apply {R S : Type*} [CommRing R] [CommRing S]
    (p : TQuaternion R × TQuaternion S) :
    (prodRingEquiv R S).symm p = mk (p.1.re, p.2.re) (p.1.imDiag, p.2.imDiag) := rfl

/-- Chinese remainder ring isomorphism $\mathcal{S}_{\mathbb{Z}_{mn}} \simeq+*
\mathcal{S}_{\mathbb{Z}_m} \times \mathcal{S}_{\mathbb{Z}_n}$ for coprime natural numbers $m$ and
$n$. -/
def zmodMulRingEquiv {m n : ℕ} (h : Nat.Coprime m n) :
    TQuaternion (ZMod (m * n)) ≃+* TQuaternion (ZMod m) × TQuaternion (ZMod n) :=
  (ringEquivCongr (ZMod.chineseRemainder h)).trans (prodRingEquiv (ZMod m) (ZMod n))

/-- Definitional unfolding of `TQuaternion.zmodMulRingEquiv`. -/
theorem zmodMulRingEquiv_def {m n : ℕ} (h : Nat.Coprime m n) :
    zmodMulRingEquiv h =
      (ringEquivCongr (ZMod.chineseRemainder h)).trans (prodRingEquiv (ZMod m) (ZMod n)) :=
  rfl

/-- Over any commutative ring $R$, the `Nat.card` of `TQuaternion R` equals `Nat.card R ^ 2`. -/
@[simp]
theorem natCard_eq (R : Type*) [CommRing R] : Nat.card (TQuaternion R) = Nat.card R ^ 2 := by
  rw [Nat.card_congr (equivProd R), Nat.card_prod, sq]

/-- For every natural number $n$, the `Nat.card` of `TQuaternion (ZMod n)` equals $n^2$. -/
theorem natCard_zmod (n : ℕ) : Nat.card (TQuaternion (ZMod n)) = n ^ 2 := by
  simp

/-- Multiplicativity of unit-group cardinalities $|U(\mathcal{S}_{\mathbb{Z}_{mn}})| =
|U(\mathcal{S}_{\mathbb{Z}_m})| \cdot |U(\mathcal{S}_{\mathbb{Z}_n})|$ for coprime $m, n$. -/
theorem natCard_units_zmod_mul {m n : ℕ} (h : Nat.Coprime m n) :
    Nat.card (TQuaternion (ZMod (m * n)))ˣ =
      Nat.card (TQuaternion (ZMod m))ˣ * Nat.card (TQuaternion (ZMod n))ˣ := by
  rw [Nat.card_congr
      ((Units.mapEquiv (zmodMulRingEquiv h).toMulEquiv).trans MulEquiv.prodUnits).toEquiv,
    Nat.card_prod]

end EquivalencesAndFunctoriality

end TQuaternion

end Papers.«arxiv_2608_09136»

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Yue Xin, "The
   $\phi$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization",
   arXiv:2609.22825, https://arxiv.org/abs/2609.22825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Foundational Definitions and Algebraic Identities for $\phi$-Conjugation

This module introduces the core definitions and algebraic identities for $\phi$-conjugation of
quaternions and quaternionic matrices from Section 1 and the opening of Section 3 of Cailing Yao,
Bingzhe Hou, and Yue Xin, *The $\phi$-conjugation of quaternionic matrices and generalized
Autonne-Takagi factorization* (`arXiv:2609.22825`).

## Main declarations

* `unitQuaternions`, `pureUnitQuaternions`, `nonPureUnitQuaternions`: the unit quaternion sphere
  $\mathbb{S}^3$, the pure-imaginary unit sphere $\mathbb{S}$, and the non-pure non-real unit
  locus $\mathbb{S}' = \mathbb{S}^3 \setminus (\mathbb{S} \cup \{\pm 1\})$.
* `quatPhiConj`, `vecPhiConj`, `phiConj`, `phiConjTranspose`: $\phi$-conjugation
  $\overline{A}^{\phi} = \overline{\phi} A \phi$ and $\phi$-conjugate transposition
  $A^{*\phi} = \overline{A^*}^{\phi} = \overline{\phi} A^* \phi$.
* `AreQuatSimilar`, `AreUnitaryEquiv`, `ArePhiSimilar`, `AreUnitaryPhiCongruent`: similarity,
  unitary equivalence, $\phi$-similarity, and unitary $\phi$-congruence on $M_n(\mathbb{H})$.
* `IsRightPhiEigenpair`, `rightPhiEigenvalues`, `IsLeftPhiEigenpair`, `leftPhiEigenvalues`: right
  and left $\phi$-eigenpairs and spectra, together with $\phi$-similarity invariance of right
  $\phi$-eigenvalues, non-invariance of left $\phi$-eigenvalues, and right linear independence of
  right $\phi$-eigenvectors corresponding to non-$\phi$-similar right $\phi$-eigenvalues.
* `IsPhiConjugateNormal`, `IsPhiHermitian`, `IsSkewPhiHermitian`, `phiHermitianPart`,
  `skewPhiHermitianPart`: $\phi$-conjugate normality, ($\phi$- / skew $\phi$-)Hermitian matrices,
  and the $\phi$-HSH decomposition $A = S + K$.
* `areUnitaryPhiCongruent_iff_mul_star_unitaryEquiv`, `phiConj_star`, `phiConj_inv`,
  `phiConj_mulVec`, `phiConj_add`, `phiConj_mul`, `phiConj_transpose`, `phiConjTranspose_transpose`:
  characterization of unitary $\phi$-congruence via unitary equivalence and the seven fundamental
  algebraic identities for $\phi$-conjugation and $\phi$-conjugate transposition.

## Source correspondence

* `The_phi-conjugation_of_quaternionic_matrices.tex`:
  - Section 1: unit quaternion subsets $\mathbb{S}^3, \mathbb{S}, \mathbb{S}'$,
    $\phi$-conjugation and $\phi$-transpose, $\phi$-similarity and unitary $\phi$-congruence,
    Lemma 1.4, right and left $\phi$-eigenvalues and properties (1)–(3), $\phi$-conjugate
    normality, $\phi$-Hermitian and skew $\phi$-Hermitian matrices, and Remark 1.8.
  - Section 3, Lemma 3.1 (seven algebraic identities for $\overline{A}^{\phi}$ and $A^{*\phi}$).
  - Section 4, $\phi$-HSH decomposition $A = S + K$.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2609_22825

/-! ### Unit quaternion subsets -/

section UnitQuaternions

/-- The unit quaternion sphere $\mathbb{S}^3 = \{ \phi \in \mathbb{H} \mid |\phi|^2 = 1 \}$. -/
@[expose, nolint defsWithUnderscore]
def unitQuaternions : Set ℍ[ℝ] :=
  {φ : ℍ[ℝ] | Quaternion.normSq φ = 1}

/-- Defining formula for `unitQuaternions`. -/
theorem unitQuaternions_def :
    unitQuaternions = {φ : ℍ[ℝ] | Quaternion.normSq φ = 1} := by rfl

@[simp, grind =]
theorem mem_unitQuaternions_iff {φ : ℍ[ℝ]} :
    φ ∈ unitQuaternions ↔ Quaternion.normSq φ = 1 := Iff.rfl

/-- Membership in `unitQuaternions` is equivalent to membership in `unitary ℍ[ℝ]`. -/
theorem mem_unitQuaternions_iff_mem_unitary {φ : ℍ[ℝ]} :
    φ ∈ unitQuaternions ↔ φ ∈ unitary ℍ[ℝ] := by
  rw [mem_unitQuaternions_iff, Unitary.mem_iff]
  constructor
  · intro h
    have h1 : star φ * φ = 1 := by
      rw [Quaternion.star_mul_self, h, Quaternion.coe_one]
    have h2 : φ * star φ = 1 := by
      have h' : star (star φ) * star φ = 1 := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_star, h, Quaternion.coe_one]
      simpa using h'
    exact ⟨h1, h2⟩
  · rintro ⟨h1, _⟩
    rw [Quaternion.star_mul_self] at h1
    exact Quaternion.coe_inj.mp h1

/-- Every `φ ∈ unitQuaternions` is nonzero. -/
theorem ne_zero_of_mem_unitQuaternions {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) : φ ≠ 0 := by
  intro h0
  rw [mem_unitQuaternions_iff, h0, map_zero] at hφ
  norm_num at hφ

/-- For `φ ∈ unitQuaternions`, `star φ * φ = 1`. -/
@[simp]
theorem star_mul_self_of_mem_unitQuaternions {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) :
    star φ * φ = 1 :=
  (mem_unitQuaternions_iff_mem_unitary.mp hφ).1

/-- For `φ ∈ unitQuaternions`, `φ * star φ = 1`. -/
@[simp]
theorem mul_star_self_of_mem_unitQuaternions {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) :
    φ * star φ = 1 :=
  (mem_unitQuaternions_iff_mem_unitary.mp hφ).2

/-- For `φ ∈ unitQuaternions`, `φ⁻¹ = star φ`. -/
theorem inv_eq_star_of_mem_unitQuaternions {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) :
    φ⁻¹ = star φ := by
  have hne : φ ≠ 0 := ne_zero_of_mem_unitQuaternions hφ
  calc
    φ⁻¹ = φ⁻¹ * (φ * star φ) := by rw [mul_star_self_of_mem_unitQuaternions hφ, mul_one]
    _ = (φ⁻¹ * φ) * star φ := by rw [mul_assoc]
    _ = star φ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- The pure-imaginary unit quaternion sphere
$\mathbb{S} = \{ \phi \in \mathbb{H} \mid |\phi|^2 = 1,\, \mathrm{Re}(\phi) = 0 \}$. -/
@[expose, nolint defsWithUnderscore]
def pureUnitQuaternions : Set ℍ[ℝ] :=
  {φ : ℍ[ℝ] | Quaternion.normSq φ = 1 ∧ φ.re = 0}

/-- Defining formula for `pureUnitQuaternions`. -/
theorem pureUnitQuaternions_def :
    pureUnitQuaternions = {φ : ℍ[ℝ] | Quaternion.normSq φ = 1 ∧ φ.re = 0} := by rfl

@[simp, grind =]
theorem mem_pureUnitQuaternions_iff {φ : ℍ[ℝ]} :
    φ ∈ pureUnitQuaternions ↔ Quaternion.normSq φ = 1 ∧ φ.re = 0 := Iff.rfl

/-- Every pure-imaginary unit quaternion lies in `unitQuaternions`. -/
theorem mem_unitQuaternions_of_mem_pureUnitQuaternions {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) : φ ∈ unitQuaternions := hφ.1

/-- For `φ ∈ pureUnitQuaternions`, `star φ = -φ`. -/
theorem star_eq_neg_of_mem_pureUnitQuaternions {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) : star φ = -φ := by
  ext <;> simp [hφ.2]

/-- For `φ ∈ pureUnitQuaternions`, `φ ^ 2 = -1`. -/
theorem sq_eq_neg_one_of_mem_pureUnitQuaternions {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) : φ ^ 2 = -1 := by
  have h1 : star φ * φ = 1 := star_mul_self_of_mem_unitQuaternions hφ.1
  rw [star_eq_neg_of_mem_pureUnitQuaternions hφ, neg_mul] at h1
  rw [sq]
  exact neg_eq_iff_eq_neg.mp h1

/-- The set $\mathbb{S}' = \mathbb{S}^3 \setminus (\mathbb{S} \cup \{\pm 1\})$ of unit
quaternions with nonzero real part and nonzero imaginary part. -/
@[expose, nolint defsWithUnderscore]
def nonPureUnitQuaternions : Set ℍ[ℝ] :=
  {φ : ℍ[ℝ] | Quaternion.normSq φ = 1 ∧ φ.re ≠ 0 ∧ φ ≠ 1 ∧ φ ≠ -1}

/-- Defining formula for `nonPureUnitQuaternions`. -/
theorem nonPureUnitQuaternions_def :
    nonPureUnitQuaternions =
      {φ : ℍ[ℝ] | Quaternion.normSq φ = 1 ∧ φ.re ≠ 0 ∧ φ ≠ 1 ∧ φ ≠ -1} := by rfl

@[simp, grind =]
theorem mem_nonPureUnitQuaternions_iff {φ : ℍ[ℝ]} :
    φ ∈ nonPureUnitQuaternions ↔
      Quaternion.normSq φ = 1 ∧ φ.re ≠ 0 ∧ φ ≠ 1 ∧ φ ≠ -1 := Iff.rfl

/-- Every element of `nonPureUnitQuaternions` lies in `unitQuaternions`. -/
theorem mem_unitQuaternions_of_mem_nonPureUnitQuaternions {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) : φ ∈ unitQuaternions := hφ.1

/-- An element of `nonPureUnitQuaternions` is not real (`φ ∉ Set.range Quaternion.coe`). -/
theorem notMem_range_coe_of_mem_nonPureUnitQuaternions {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) : φ ∉ Set.range (Quaternion.coe : ℝ → ℍ[ℝ]) := by
  rintro ⟨r, rfl⟩
  have hnorm : r * r = 1 := by simpa [Quaternion.normSq_def] using hφ.1
  rcases mul_self_eq_one_iff.mp hnorm with rfl | rfl
  · exact hφ.2.2.1 (by simp)
  · exact hφ.2.2.2 (by simp)

end UnitQuaternions

/-! ### $\phi$-conjugation and $\phi$-conjugate transpose -/

section PhiConjugation

/-- The $\phi$-conjugation $\overline{a}^{\phi} = \overline{\phi} a \phi$ of a quaternion. -/
@[expose, nolint defsWithUnderscore]
def quatPhiConj (φ a : ℍ[ℝ]) : ℍ[ℝ] :=
  star φ * a * φ

/-- Defining formula for `quatPhiConj`. -/
theorem quatPhiConj_def (φ a : ℍ[ℝ]) : quatPhiConj φ a = star φ * a * φ := by rfl

/-- Real scalars are fixed by `quatPhiConj` when `φ ∈ unitQuaternions`. -/
@[simp]
theorem quatPhiConj_coe {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) (r : ℝ) :
    quatPhiConj φ (r : ℍ[ℝ]) = (r : ℍ[ℝ]) := by
  have hcomm : (r : ℍ[ℝ]) * φ = φ * (r : ℍ[ℝ]) := by ext <;> simp <;> ring
  rw [quatPhiConj_def, mul_assoc, hcomm, ← mul_assoc,
    star_mul_self_of_mem_unitQuaternions hφ, one_mul]

/-- `quatPhiConj φ` is involutive when `φ ∈ pureUnitQuaternions`. -/
@[simp]
theorem quatPhiConj_quatPhiConj_of_mem_pure {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (a : ℍ[ℝ]) :
    quatPhiConj φ (quatPhiConj φ a) = a := by
  have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hφ
  have hsq : φ * φ = -1 := by simpa [sq] using sq_eq_neg_one_of_mem_pureUnitQuaternions hφ
  calc
    quatPhiConj φ (quatPhiConj φ a) = (-φ) * ((-φ) * a * φ) * φ := by
      simp [quatPhiConj_def, hstar]
    _ = (φ * φ) * a * (φ * φ) := by noncomm_ring
    _ = (-1) * a * (-1) := by rw [hsq]
    _ = a := by noncomm_ring

/-- Entrywise $\phi$-conjugation $\overline{\boldsymbol{v}}^{\phi}$ of a quaternionic vector. -/
@[expose, nolint defsWithUnderscore]
def vecPhiConj {n : Type*} (φ : ℍ[ℝ]) (v : n → ℍ[ℝ]) : n → ℍ[ℝ] :=
  fun i ↦ quatPhiConj φ (v i)

/-- Defining formula for `vecPhiConj`. -/
theorem vecPhiConj_def {n : Type*} (φ : ℍ[ℝ]) (v : n → ℍ[ℝ]) :
    vecPhiConj φ v = fun i ↦ quatPhiConj φ (v i) := by rfl

@[simp, grind =]
theorem vecPhiConj_apply {n : Type*} (φ : ℍ[ℝ]) (v : n → ℍ[ℝ]) (i : n) :
    vecPhiConj φ v i = quatPhiConj φ (v i) := by rfl

/-- The $\phi$-conjugation $\overline{A}^{\phi} = \overline{\phi} A \phi$ of a quaternionic
matrix $A \in M_{m \times n}(\mathbb{H})$. -/
@[expose, nolint defsWithUnderscore]
def phiConj {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) : Matrix m n ℍ[ℝ] :=
  A.map (quatPhiConj φ)

/-- Defining formula for `phiConj`. -/
theorem phiConj_def {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    phiConj φ A = A.map (quatPhiConj φ) := by rfl

@[simp, grind =]
theorem phiConj_apply {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    phiConj φ A i j = star φ * A i j * φ := by rfl

/-- The $\phi$-transpose (or $\phi$-conjugate transpose) $A^{*\phi} = \overline{A^*}^{\phi}$ of a
quaternionic matrix $A \in M_{m \times n}(\mathbb{H})$. -/
@[expose, nolint defsWithUnderscore]
def phiConjTranspose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) : Matrix n m ℍ[ℝ] :=
  phiConj φ Aᴴ

/-- Defining formula for `phiConjTranspose`. -/
theorem phiConjTranspose_def {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    phiConjTranspose φ A = phiConj φ Aᴴ := by rfl

@[simp, grind =]
theorem phiConjTranspose_apply {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) (i : n) (j : m) :
    phiConjTranspose φ A i j = star φ * star (A j i) * φ := by rfl

/-- Right-scaling a matrix entrywise by a quaternion `q`: `(A * q) i j = A i j * q`. -/
@[expose, nolint defsWithUnderscore]
def rightScalarMul {m n : Type*} (A : Matrix m n ℍ[ℝ]) (q : ℍ[ℝ]) : Matrix m n ℍ[ℝ] :=
  A.map (· * q)

/-- Left-scaling a matrix entrywise by a quaternion `q`: `(q * A) i j = q * A i j`. -/
@[expose, nolint defsWithUnderscore]
def leftScalarMul {m n : Type*} (q : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) : Matrix m n ℍ[ℝ] :=
  A.map (q * ·)

@[simp, grind =]
theorem rightScalarMul_apply {m n : Type*} (A : Matrix m n ℍ[ℝ]) (q : ℍ[ℝ]) (i : m) (j : n) :
    rightScalarMul A q i j = A i j * q := by rfl

@[simp, grind =]
theorem leftScalarMul_apply {m n : Type*} (q : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    leftScalarMul q A i j = q * A i j := by rfl

/-- `phiConj φ A` agrees with `leftScalarMul (star φ) (rightScalarMul A φ)`. -/
theorem phiConj_eq_left_rightScalarMul {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    phiConj φ A = leftScalarMul (star φ) (rightScalarMul A φ) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [phiConj_apply, leftScalarMul_apply, rightScalarMul_apply, mul_assoc]

/-- `phiConj φ 1 = 1` when `φ ∈ unitQuaternions`. -/
@[simp]
theorem phiConj_one {n : Type*} [DecidableEq n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) : phiConj φ (1 : Matrix n n ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [star_mul_self_of_mem_unitQuaternions hφ]
  · simp [hij]

/-- `phiConjTranspose φ 1 = 1` when `φ ∈ unitQuaternions`. -/
@[simp]
theorem phiConjTranspose_one {n : Type*} [DecidableEq n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) : phiConjTranspose φ (1 : Matrix n n ℍ[ℝ]) = 1 := by
  rw [phiConjTranspose_def, Matrix.conjTranspose_one, phiConj_one hφ]

/-- Double `phiConj` returns `A` when `φ ∈ pureUnitQuaternions`. -/
@[simp]
theorem phiConj_phiConj_of_mem_pure {m n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix m n ℍ[ℝ]) :
    phiConj φ (phiConj φ A) = A := by
  refine Matrix.ext fun i j ↦ ?_
  exact quatPhiConj_quatPhiConj_of_mem_pure hφ (A i j)

/-- Double `phiConjTranspose` returns `A` when `φ ∈ pureUnitQuaternions`. -/
@[simp]
theorem phiConjTranspose_phiConjTranspose_of_mem_pure {m n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix m n ℍ[ℝ]) :
    phiConjTranspose φ (phiConjTranspose φ A) = A := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [phiConjTranspose_apply, star_mul, star_star]
  have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hφ
  have hsq : φ * φ = -1 := by simpa [sq] using sq_eq_neg_one_of_mem_pureUnitQuaternions hφ
  calc
    star φ * (star φ * (A i j * φ)) * φ = (-φ) * ((-φ) * (A i j * φ)) * φ := by simp [hstar]
    _ = (φ * φ) * A i j * (φ * φ) := by noncomm_ring
    _ = (-1) * A i j * (-1) := by rw [hsq]
    _ = A i j := by noncomm_ring

end PhiConjugation

/-! ### Lemma 3.1: Seven algebraic identities for $\overline{A}^{\phi}$ and $A^{*\phi}$ -/

section Lemma31

variable {m n p : Type*}

/-- Lemma 3.1(1a): $(\overline{A}^{\phi})^* = \overline{A^*}^{\phi} = A^{*\phi}$. -/
@[simp]
theorem phiConj_conjTranspose (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    (phiConj φ A)ᴴ = phiConjTranspose φ A := by
  refine Matrix.ext fun i j ↦ ?_
  simp [phiConj_apply, phiConjTranspose_apply, Matrix.conjTranspose_apply, star_mul, mul_assoc]

/-- Lemma 3.1(1b): $(A^{*\phi})^* = (A^*)^{*\phi}$. -/
theorem phiConjTranspose_conjTranspose (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    (phiConjTranspose φ A)ᴴ = phiConjTranspose φ Aᴴ := by
  rw [phiConjTranspose_def, phiConj_conjTranspose]

/-- Lemma 3.1(4a): $\overline{A + B}^{\phi} = \overline{A}^{\phi} + \overline{B}^{\phi}$. -/
@[simp]
theorem phiConj_add (φ : ℍ[ℝ]) (A B : Matrix m n ℍ[ℝ]) :
    phiConj φ (A + B) = phiConj φ A + phiConj φ B := by
  refine Matrix.ext fun i j ↦ ?_
  simp [phiConj_apply, mul_add, add_mul]

/-- Lemma 3.1(4b): $(A + B)^{*\phi} = A^{*\phi} + B^{*\phi}$. -/
@[simp]
theorem phiConjTranspose_add (φ : ℍ[ℝ]) (A B : Matrix m n ℍ[ℝ]) :
    phiConjTranspose φ (A + B) = phiConjTranspose φ A + phiConjTranspose φ B := by
  rw [phiConjTranspose_def, Matrix.conjTranspose_add, phiConj_add]
  rfl

/-- Lemma 3.1(5a): $\overline{A B}^{\phi} = \overline{A}^{\phi} \overline{B}^{\phi}$ for
$\phi \in \mathbb{S}^3$. -/
@[simp]
theorem phiConj_mul [Fintype n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    phiConj φ (A * B) = phiConj φ A * phiConj φ B := by
  refine Matrix.ext fun i k ↦ ?_
  simp only [phiConj_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (j : n) _ ↦ ?_
  calc
    star φ * (A i j * B j k) * φ = star φ * A i j * (1 * B j k) * φ := by
      simp only [one_mul, mul_assoc]
    _ = star φ * A i j * ((φ * star φ) * B j k) * φ := by
      rw [mul_star_self_of_mem_unitQuaternions hφ]
    _ = (star φ * A i j * φ) * (star φ * B j k * φ) := by simp only [mul_assoc]

/-- Lemma 3.1(5b): $(A B)^{*\phi} = B^{*\phi} A^{*\phi}$ for $\phi \in \mathbb{S}^3$. -/
@[simp]
theorem phiConjTranspose_mul [Fintype n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    phiConjTranspose φ (A * B) = phiConjTranspose φ B * phiConjTranspose φ A := by
  rw [phiConjTranspose_def, Matrix.conjTranspose_mul, phiConj_mul hφ]
  rfl

/-- Lemma 3.1(3):
$\overline{A \boldsymbol{x}}^{\phi} = \overline{A}^{\phi} \overline{\boldsymbol{x}}^{\phi}$
for $\phi \in \mathbb{S}^3$. -/
theorem phiConj_mulVec [Fintype n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    vecPhiConj φ (A *ᵥ x) = phiConj φ A *ᵥ vecPhiConj φ x := by
  funext i
  simp only [vecPhiConj_apply, quatPhiConj_def, Matrix.mulVec, dotProduct,
    phiConj_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (j : n) _ ↦ ?_
  calc
    star φ * (A i j * x j) * φ = star φ * A i j * (1 * x j) * φ := by
      simp only [one_mul, mul_assoc]
    _ = star φ * A i j * ((φ * star φ) * x j) * φ := by
      rw [mul_star_self_of_mem_unitQuaternions hφ]
    _ = (star φ * A i j * φ) * (star φ * x j * φ) := by simp only [mul_assoc]

/-- Lemma 3.1(2a): if $P * Q = 1$ and $Q * P = 1$, then
$\overline{P}^{\phi} * \overline{Q}^{\phi} = 1$ and
$\overline{Q}^{\phi} * \overline{P}^{\phi} = 1$. -/
theorem phiConj_inv [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {P Q : Matrix n n ℍ[ℝ]} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    phiConj φ P * phiConj φ Q = 1 ∧ phiConj φ Q * phiConj φ P = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← phiConj_mul hφ, hPQ, phiConj_one hφ]
  · rw [← phiConj_mul hφ, hQP, phiConj_one hφ]

/-- Lemma 3.1(2b): if $P * Q = 1$ and $Q * P = 1$, then
$P^{*\phi} * Q^{*\phi} = 1$ and $Q^{*\phi} * P^{*\phi} = 1$. -/
theorem phiConjTranspose_inv [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {P Q : Matrix n n ℍ[ℝ]} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    phiConjTranspose φ P * phiConjTranspose φ Q = 1 ∧
      phiConjTranspose φ Q * phiConjTranspose φ P = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← phiConjTranspose_mul hφ, hQP, phiConjTranspose_one hφ]
  · rw [← phiConjTranspose_mul hφ, hPQ, phiConjTranspose_one hφ]

/-- Lemma 3.1(6):
$\overline{A^T}^{\phi} = (\overline{A}^{\phi})^T = \overline{A^{*\phi}} =
(\overline{A})^{*\phi}$. -/
theorem phiConj_transpose (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    phiConj φ Aᵀ = (phiConj φ A)ᵀ ∧
      (phiConj φ A)ᵀ = (phiConjTranspose φ A).map star ∧
      (phiConjTranspose φ A).map star = phiConjTranspose φ (A.map star) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.ext fun i j ↦ by simp [phiConj_apply]
  · exact Matrix.ext fun i j ↦ by
      simp [phiConj_apply, phiConjTranspose_apply, star_mul, mul_assoc]
  · exact Matrix.ext fun i j ↦ by
      simp [phiConjTranspose_apply, star_mul, mul_assoc]

/-- Lemma 3.1(7):
$(A^{*\phi})^T = (A^T)^{*\phi} = \overline{\overline{A}^{\phi}} =
\overline{\overline{A}}^{\phi}$. -/
theorem phiConjTranspose_transpose (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    (phiConjTranspose φ A)ᵀ = phiConjTranspose φ Aᵀ ∧
      phiConjTranspose φ Aᵀ = (phiConj φ A).map star ∧
      (phiConj φ A).map star = phiConj φ (A.map star) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.ext fun i j ↦ by simp [phiConjTranspose_apply]
  · exact Matrix.ext fun i j ↦ by
      simp [phiConjTranspose_apply, phiConj_apply, star_mul, mul_assoc]
  · exact Matrix.ext fun i j ↦ by
      simp [phiConj_apply, star_mul, mul_assoc]

/-- Entrywise conjugation of a unitary quaternionic matrix is unitary. -/
theorem phiConj_mem_unitary [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    phiConj φ U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [phiConj_conjTranspose, phiConjTranspose_def]
  exact ⟨by rw [← phiConj_mul hφ, hU.1, phiConj_one hφ],
    by rw [← phiConj_mul hφ, hU.2, phiConj_one hφ]⟩

/-- The $\phi$-conjugate transpose of a unitary quaternionic matrix is unitary. -/
theorem phiConjTranspose_mem_unitary [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) {U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    phiConjTranspose φ U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [phiConjTranspose_def]
  refine phiConj_mem_unitary hφ ?_
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  simpa using ⟨hU.2, hU.1⟩

end Lemma31

/-! ### Similarity, unitary equivalence, $\phi$-similarity, and unitary $\phi$-congruence -/

section EquivalenceRelations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two quaternionic matrices $A, B \in M_n(\mathbb{H})$ are similar ($A \sim B$) if there exist
mutually inverse matrices $P, Q$ with $P A Q = B$. -/
@[expose, nolint defsWithUnderscore]
def AreQuatSimilar (A B : Matrix n n ℍ[ℝ]) : Prop :=
  ∃ P Q : Matrix n n ℍ[ℝ], P * Q = 1 ∧ Q * P = 1 ∧ P * A * Q = B

/-- Two quaternionic matrices $A, B \in M_n(\mathbb{H})$ are unitarily equivalent ($A \sim_u B$) if
there exists a unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ with $U A U^* = B$. -/
@[expose, nolint defsWithUnderscore]
def AreUnitaryEquiv (A B : Matrix n n ℍ[ℝ]) : Prop :=
  ∃ U : Matrix n n ℍ[ℝ], U ∈ unitary (Matrix n n ℍ[ℝ]) ∧ U * A * Uᴴ = B

/-- Two quaternionic matrices $A, B \in M_n(\mathbb{H})$ are $\phi$-similar ($A \sim_{\phi} B$) if
there exist mutually inverse matrices $P, Q$ with $P A \overline{Q}^{\phi} = B$. -/
@[expose, nolint defsWithUnderscore]
def ArePhiSimilar (φ : ℍ[ℝ]) (A B : Matrix n n ℍ[ℝ]) : Prop :=
  ∃ P Q : Matrix n n ℍ[ℝ], P * Q = 1 ∧ Q * P = 1 ∧ P * A * phiConj φ Q = B

/-- Two quaternionic matrices $A, B \in M_n(\mathbb{H})$ are unitarily $\phi$-congruent
($A \sim_{\phi-u} B$) if there exists a unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ with
$U A U^{*\phi} = B$. -/
@[expose, nolint defsWithUnderscore]
def AreUnitaryPhiCongruent (φ : ℍ[ℝ]) (A B : Matrix n n ℍ[ℝ]) : Prop :=
  ∃ U : Matrix n n ℍ[ℝ], U ∈ unitary (Matrix n n ℍ[ℝ]) ∧ U * A * phiConjTranspose φ U = B

/-- `AreUnitaryEquiv` is reflexive. -/
theorem AreUnitaryEquiv.refl (A : Matrix n n ℍ[ℝ]) : AreUnitaryEquiv A A :=
  ⟨1, one_mem _, by simp⟩

/-- `AreUnitaryEquiv` is symmetric. -/
theorem AreUnitaryEquiv.symm {A B : Matrix n n ℍ[ℝ]} (h : AreUnitaryEquiv A B) :
    AreUnitaryEquiv B A := by
  obtain ⟨U, hU, rfl⟩ := h
  have hU' : Uᴴ ∈ unitary (Matrix n n ℍ[ℝ]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
    simpa using ⟨hU.2, hU.1⟩
  have h1 : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have h2 : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  refine ⟨Uᴴ, hU', ?_⟩
  calc
    Uᴴ * (U * A * Uᴴ) * (Uᴴ)ᴴ = (Uᴴ * U) * A * (Uᴴ * U) := by
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = A := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- `AreUnitaryEquiv` is transitive. -/
theorem AreUnitaryEquiv.trans {A B C : Matrix n n ℍ[ℝ]}
    (h1 : AreUnitaryEquiv A B) (h2 : AreUnitaryEquiv B C) : AreUnitaryEquiv A C := by
  obtain ⟨U, hU, rfl⟩ := h1
  obtain ⟨V, hV, rfl⟩ := h2
  refine ⟨V * U, Submonoid.mul_mem _ hV hU, ?_⟩
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Helper identity connecting `U * A * phiConjTranspose φ U` with `rightScalarMul`. -/
theorem mul_phiConjTranspose_eq_rightScalarMul {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (U A : Matrix n n ℍ[ℝ]) :
    rightScalarMul (U * A * phiConjTranspose φ U) (star φ) =
      U * rightScalarMul A (star φ) * Uᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [rightScalarMul_apply, Matrix.mul_apply, phiConjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    U i k * A k l * (star φ * Uᴴ l j * φ) * star φ =
        U i k * (A k l * star φ) * Uᴴ l j * (φ * star φ) := by simp only [mul_assoc]
    _ = U i k * (A k l * star φ) * Uᴴ l j := by
      rw [mul_star_self_of_mem_unitQuaternions hφ, mul_one]

/-- Lemma 1.4: for `φ ∈ unitQuaternions`, $A \sim_{\phi-u} B$ if and only if
$A \overline{\phi} \sim_u B \overline{\phi}$. -/
theorem areUnitaryPhiCongruent_iff_rightScalarMul_star {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    (A B : Matrix n n ℍ[ℝ]) :
    AreUnitaryPhiCongruent φ A B ↔
      AreUnitaryEquiv (rightScalarMul A (star φ)) (rightScalarMul B (star φ)) := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, (mul_phiConjTranspose_eq_rightScalarMul hφ U A).symm⟩
  · rintro ⟨U, hU, hAB⟩
    refine ⟨U, hU, ?_⟩
    have h1 := mul_phiConjTranspose_eq_rightScalarMul hφ U A
    rw [hAB] at h1
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun₂ h1 i j
    simp only [rightScalarMul_apply] at hij
    calc
      (U * A * phiConjTranspose φ U) i j =
          ((U * A * phiConjTranspose φ U) i j * star φ) * φ := by
        rw [mul_assoc, mul_assoc, star_mul_self_of_mem_unitQuaternions hφ, mul_one]
      _ = (B i j * star φ) * φ := by rw [hij]
      _ = B i j := by rw [mul_assoc, star_mul_self_of_mem_unitQuaternions hφ, mul_one]

/-- Special case of Lemma 1.4 (`line 111`): if `φ ∈ pureUnitQuaternions`, then $A \sim_{\phi-u} B$
if and only if $\phi A \sim_u \phi B$. -/
theorem areUnitaryPhiCongruent_iff_leftScalarMul_of_mem_pure {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A B : Matrix n n ℍ[ℝ]) :
    AreUnitaryPhiCongruent φ A B ↔
      AreUnitaryEquiv (leftScalarMul φ A) (leftScalarMul φ B) := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hφ
  have hsq : φ * φ = -1 := by simpa [sq] using sq_eq_neg_one_of_mem_pureUnitQuaternions hφ
  have hphi_r : ∀ M : Matrix n n ℍ[ℝ],
      phiConj φ (rightScalarMul M (star φ)) = leftScalarMul (-φ) M := fun M ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [phiConj_apply, rightScalarMul_apply, leftScalarMul_apply, hstar]
    calc
      (-φ) * (M i j * (-φ)) * φ = φ * M i j * (φ * φ) := by noncomm_ring
      _ = φ * M i j * (-1) := by rw [hsq]
      _ = (-φ) * M i j := by noncomm_ring
  have hphi_l : ∀ M : Matrix n n ℍ[ℝ],
      phiConj φ (leftScalarMul (-φ) M) = rightScalarMul M (star φ) := fun M ↦ by
    rw [← hphi_r M, phiConj_phiConj_of_mem_pure hφ]
  have hneg : ∀ M : Matrix n n ℍ[ℝ], leftScalarMul (-φ) M = -leftScalarMul φ M := fun M ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp [leftScalarMul_apply, neg_mul]
  rw [areUnitaryPhiCongruent_iff_rightScalarMul_star hunit]
  constructor
  · rintro ⟨U, hU, hAB⟩
    refine ⟨phiConj φ U, phiConj_mem_unitary hunit hU, ?_⟩
    have h1 : phiConj φ (U * rightScalarMul A (star φ) * Uᴴ) =
        phiConj φ (rightScalarMul B (star φ)) := congrArg (phiConj φ) hAB
    rw [phiConj_mul hunit, phiConj_mul hunit, ← phiConjTranspose_def,
      ← phiConj_conjTranspose, hphi_r A, hphi_r B, hneg A, hneg B] at h1
    calc
      phiConj φ U * leftScalarMul φ A * (phiConj φ U)ᴴ =
          -(phiConj φ U * (-leftScalarMul φ A) * (phiConj φ U)ᴴ) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      _ = -(-leftScalarMul φ B) := by rw [h1]
      _ = leftScalarMul φ B := neg_neg _
  · rintro ⟨W, hW, hAB⟩
    refine ⟨phiConj φ W, phiConj_mem_unitary hunit hW, ?_⟩
    have hAB' : W * leftScalarMul (-φ) A * Wᴴ = leftScalarMul (-φ) B := by
      rw [hneg A, hneg B, Matrix.mul_neg, Matrix.neg_mul, hAB]
    have h1 := congrArg (phiConj φ) hAB'
    rw [phiConj_mul hunit, phiConj_mul hunit, ← phiConjTranspose_def,
      ← phiConj_conjTranspose, hphi_l A, hphi_l B] at h1
    exact h1

end EquivalenceRelations

/-! ### Right and left $\phi$-eigenvalues and $\phi$-eigenvectors -/

section PhiEigenvalues

/-- Right $\phi$-eigenpair predicate: `v ≠ 0` and
$A \overline{\boldsymbol{v}}^{\phi} = \boldsymbol{v} \lambda$. -/
@[expose, nolint defsWithUnderscore]
def IsRightPhiEigenpair {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ])
    (v : n → ℍ[ℝ]) (lam : ℍ[ℝ]) : Prop :=
  v ≠ 0 ∧ A *ᵥ vecPhiConj φ v = fun i ↦ v i * lam

/-- Defining formula for `IsRightPhiEigenpair`. -/
theorem isRightPhiEigenpair_def {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ])
    (v : n → ℍ[ℝ]) (lam : ℍ[ℝ]) :
    IsRightPhiEigenpair φ A v lam = (v ≠ 0 ∧ A *ᵥ vecPhiConj φ v = fun i ↦ v i * lam) := by rfl

@[simp, grind =]
theorem isRightPhiEigenpair_iff {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ])
    (v : n → ℍ[ℝ]) (lam : ℍ[ℝ]) :
    IsRightPhiEigenpair φ A v lam ↔ v ≠ 0 ∧ A *ᵥ vecPhiConj φ v = fun i ↦ v i * lam := Iff.rfl

/-- The set of right $\phi$-eigenvalues of $A \in M_n(\mathbb{H})$. -/
@[expose, nolint defsWithUnderscore]
def rightPhiEigenvalues {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    Set ℍ[ℝ] :=
  {lam : ℍ[ℝ] | ∃ v : n → ℍ[ℝ], IsRightPhiEigenpair φ A v lam}

/-- Defining formula for `rightPhiEigenvalues`. -/
theorem rightPhiEigenvalues_def {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    rightPhiEigenvalues φ A = {lam : ℍ[ℝ] | ∃ v : n → ℍ[ℝ], IsRightPhiEigenpair φ A v lam} := by rfl

@[simp, grind =]
theorem mem_rightPhiEigenvalues_iff {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ])
    (lam : ℍ[ℝ]) :
    lam ∈ rightPhiEigenvalues φ A ↔ ∃ v : n → ℍ[ℝ], IsRightPhiEigenpair φ A v lam := Iff.rfl

/-- Left $\phi$-eigenpair predicate: `v ≠ 0` and
$A \overline{\boldsymbol{v}}^{\phi} = \lambda \boldsymbol{v}$. -/
@[expose, nolint defsWithUnderscore]
def IsLeftPhiEigenpair {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ])
    (v : n → ℍ[ℝ]) (lam : ℍ[ℝ]) : Prop :=
  v ≠ 0 ∧ A *ᵥ vecPhiConj φ v = fun i ↦ lam * v i

/-- The set of left $\phi$-eigenvalues of $A \in M_n(\mathbb{H})$. -/
@[expose, nolint defsWithUnderscore]
def leftPhiEigenvalues {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    Set ℍ[ℝ] :=
  {lam : ℍ[ℝ] | ∃ v : n → ℍ[ℝ], IsLeftPhiEigenpair φ A v lam}

/-- Section 1, Property (1)–(2): right $\phi$-eigenvalues are $\phi$-similarity invariants. -/
theorem rightPhiEigenvalues_eq_of_arePhiSimilar {n : Type*} [Fintype n] [DecidableEq n]
    {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) {A B : Matrix n n ℍ[ℝ]}
    (hAB : ArePhiSimilar φ A B) :
    rightPhiEigenvalues φ A = rightPhiEigenvalues φ B := by
  have hsub : ∀ {M N P Q : Matrix n n ℍ[ℝ]},
      P * Q = 1 → Q * P = 1 → P * M * phiConj φ Q = N →
      rightPhiEigenvalues φ M ⊆ rightPhiEigenvalues φ N := by
    intro M N P Q hPQ hQP hPMQ lam hlam
    obtain ⟨v, hv0, hv⟩ := hlam
    refine ⟨P *ᵥ v, ?_, ?_⟩
    · intro h0
      apply hv0
      calc
        v = (1 : Matrix n n ℍ[ℝ]) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (Q * P) *ᵥ v := by rw [hQP]
        _ = Q *ᵥ (P *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · calc
        N *ᵥ vecPhiConj φ (P *ᵥ v)
            = (P * M * phiConj φ Q) *ᵥ (phiConj φ P *ᵥ vecPhiConj φ v) := by
          rw [← hPMQ, phiConj_mulVec hφ]
        _ = (P * M * (phiConj φ Q * phiConj φ P)) *ᵥ vecPhiConj φ v := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = P *ᵥ (M *ᵥ vecPhiConj φ v) := by
          rw [← phiConj_mul hφ, hQP, phiConj_one hφ, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = P *ᵥ (fun i ↦ v i * lam) := by rw [hv]
        _ = fun i ↦ (P *ᵥ v) i * lam := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  obtain ⟨P, Q, hPQ, hQP, hPAQ⟩ := hAB
  refine Set.Subset.antisymm (hsub hPQ hQP hPAQ) (hsub hQP hPQ ?_)
  calc
    Q * B * phiConj φ P = Q * (P * A * phiConj φ Q) * phiConj φ P := by rw [hPAQ]
    _ = (Q * P) * A * (phiConj φ Q * phiConj φ P) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hQP, Matrix.one_mul, ← phiConj_mul hφ, hQP, phiConj_one hφ, Matrix.mul_one]

/-- Section 1, Property (1): left $\phi$-eigenvalues are not $\phi$-similarity invariants even for
$1 \times 1$ matrices. -/
theorem exists_arePhiSimilar_leftPhiEigenvalues_ne :
    ∃ (φ : ℍ[ℝ]) (A B : Matrix (Fin 1) (Fin 1) ℍ[ℝ]),
      φ ∈ pureUnitQuaternions ∧ ArePhiSimilar φ A B ∧
        leftPhiEigenvalues φ A ≠ leftPhiEigenvalues φ B := by
  let φ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let A : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ ⟨0, 0, 1, 0⟩
  let P : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ ⟨1, 1, 0, 0⟩
  let Q : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ ⟨(2 : ℝ)⁻¹, -(2 : ℝ)⁻¹, 0, 0⟩
  let B : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := P * A * phiConj φ Q
  have hφ : φ ∈ pureUnitQuaternions := by
    rw [mem_pureUnitQuaternions_iff, Quaternion.normSq_def]
    norm_num [φ]
  have hPQ : P * Q = 1 := Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    suffices ({ re := (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹, imI := 0, imJ := 0, imK := 0 } : ℍ[ℝ]) = 1 by
      simpa [P, Q, Matrix.mul_apply] using this
    ext <;> norm_num
  have hQP : Q * P = 1 := Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    suffices ({ re := (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹, imI := 0, imJ := 0, imK := 0 } : ℍ[ℝ]) = 1 by
      simpa [P, Q, Matrix.mul_apply] using this
    ext <;> norm_num
  refine ⟨φ, A, B, hφ, ⟨P, Q, hPQ, hQP, rfl⟩, ?_⟩
  intro heq
  have hmemA : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ∈ leftPhiEigenvalues φ A := by
    refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp at this
    · funext i
      fin_cases i
      ext <;> simp [A, φ, Matrix.mulVec, dotProduct, vecPhiConj_apply, quatPhiConj_def]
  rw [heq] at hmemA
  obtain ⟨v, hv0, hv⟩ := hmemA
  have hv0' : v 0 ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by fin_cases i; exact h)
  have hB00 : B 0 0 = ⟨0, 0, 0, 1⟩ := by
    simp [B, P, A, Q, φ, Matrix.mul_apply, phiConj_apply]
    norm_num
  have h0 := congr_fun hv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hB00, vecPhiConj_apply,
    quatPhiConj_def, φ] at h0
  have hcompRe := congrArg QuaternionAlgebra.re h0
  have hcompI := congrArg QuaternionAlgebra.imI h0
  have hcompJ := congrArg QuaternionAlgebra.imJ h0
  have hcompK := congrArg QuaternionAlgebra.imK h0
  simp at hcompRe hcompI hcompJ hcompK
  apply hv0'
  ext <;> simp <;> linarith

/-- Section 1, Property (3): if $\lambda$ and $\mu$ are right $\phi$-eigenvalues of $A$ with
respect to $\boldsymbol{v}$ and $\boldsymbol{w}$ and $\lambda \nsim_{\phi} \mu$, then
$\boldsymbol{v}$ and $\boldsymbol{w}$ are right linearly independent over $\mathbb{H}$
($\boldsymbol{v} a + \boldsymbol{w} b = 0 \implies a = 0 \land b = 0$). -/
theorem right_linearIndependent_of_not_quatPhiSimilar {n : Type*} [Fintype n]
    {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) {A : Matrix n n ℍ[ℝ]}
    {v w : n → ℍ[ℝ]} {lam mu : ℍ[ℝ]}
    (hv : IsRightPhiEigenpair φ A v lam) (hw : IsRightPhiEigenpair φ A w mu)
    (hnot : ¬ ∃ p : ℍ[ℝ], p ≠ 0 ∧ p * lam * (quatPhiConj φ p)⁻¹ = mu)
    {a b : ℍ[ℝ]} (hab : ∀ i, v i * a + w i * b = 0) :
    a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    by_contra hb
    apply hw.1
    funext i
    have hi := hab i
    rw [ha, mul_zero, zero_add] at hi
    exact mul_right_cancel₀ hb (by simpa using hi)
  · exfalso
    apply hnot
    have hb : b ≠ 0 := by
      intro hb0
      apply hv.1
      funext i
      have hi := hab i
      rw [hb0, mul_zero, add_zero] at hi
      exact mul_right_cancel₀ ha (by simpa using hi)
    have hvi : ∀ i, v i = w i * (-b * a⁻¹) := fun i ↦ by
      have hi := hab i
      have h1 : v i * a = w i * (-b) := by
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_left hi
      calc
        v i = (v i * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
        _ = (w i * (-b)) * a⁻¹ := by rw [h1]
        _ = w i * (-b * a⁻¹) := by rw [mul_assoc]
    set q : ℍ[ℝ] := -b * a⁻¹
    have hq : q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb) (inv_ne_zero ha)
    have hqconj : quatPhiConj φ q ≠ 0 := by
      simp only [quatPhiConj_def]
      exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (ne_zero_of_mem_unitQuaternions hφ)) hq)
        (ne_zero_of_mem_unitQuaternions hφ)
    have hrel : ∀ i, w i * (mu * quatPhiConj φ q) = w i * (q * lam) := fun i ↦ by
      have hvi_phi : vecPhiConj φ v = fun j ↦ vecPhiConj φ w j * quatPhiConj φ q := by
        funext j
        simp only [vecPhiConj_apply, quatPhiConj_def, hvi j]
        calc
          star φ * (w j * q) * φ = star φ * w j * (1 * q) * φ := by simp only [one_mul, mul_assoc]
          _ = star φ * w j * ((φ * star φ) * q) * φ := by
            rw [mul_star_self_of_mem_unitQuaternions hφ]
          _ = (star φ * w j * φ) * (star φ * q * φ) := by simp only [mul_assoc]
      have h1 := congr_fun hv.2 i
      have h2 := congr_fun hw.2 i
      rw [hvi_phi] at h1
      have hmul : (A *ᵥ fun j ↦ vecPhiConj φ w j * quatPhiConj φ q) i =
          (A *ᵥ vecPhiConj φ w) i * quatPhiConj φ q := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      rw [hmul, h2, hvi i] at h1
      calc
        w i * (mu * quatPhiConj φ q) = (w i * mu) * quatPhiConj φ q := by rw [mul_assoc]
        _ = (w i * q) * lam := h1
        _ = w i * (q * lam) := by rw [mul_assoc]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, w i₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hw.1 (funext h0)
    have heq_scal : mu * quatPhiConj φ q = q * lam := mul_left_cancel₀ hi₀ (hrel i₀)
    refine ⟨q, hq, ?_⟩
    calc
      q * lam * (quatPhiConj φ q)⁻¹ = (mu * quatPhiConj φ q) * (quatPhiConj φ q)⁻¹ := by
        rw [heq_scal]
      _ = mu := by rw [mul_assoc, mul_inv_cancel₀ hqconj, mul_one]

end PhiEigenvalues

/-! ### $\phi$-conjugate normality, $\phi$-Hermitian matrices, and $\phi$-HSH decomposition -/

section PhiHermitianAndNormal

/-- A square quaternionic matrix $A \in M_n(\mathbb{H})$ is $\phi$-conjugate normal if
$\overline{A^* A}^{\phi} = A A^*$. -/
@[expose, nolint defsWithUnderscore]
def IsPhiConjugateNormal {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    Prop :=
  phiConj φ (Aᴴ * A) = A * Aᴴ

/-- Defining formula for `IsPhiConjugateNormal`. -/
theorem isPhiConjugateNormal_def {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    IsPhiConjugateNormal φ A = (phiConj φ (Aᴴ * A) = A * Aᴴ) := by rfl

@[simp, grind =]
theorem isPhiConjugateNormal_iff {n : Type*} [Fintype n] (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    IsPhiConjugateNormal φ A ↔ phiConj φ (Aᴴ * A) = A * Aᴴ := Iff.rfl

/-- A square quaternionic matrix $A \in M_n(\mathbb{H})$ is $\phi$-Hermitian if $A = A^{*\phi}$. -/
@[expose, nolint defsWithUnderscore]
def IsPhiHermitian {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) : Prop :=
  A = phiConjTranspose φ A

/-- Defining formula for `IsPhiHermitian`. -/
theorem isPhiHermitian_def {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    IsPhiHermitian φ A = (A = phiConjTranspose φ A) := by rfl

@[simp, grind =]
theorem isPhiHermitian_iff {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    IsPhiHermitian φ A ↔ A = phiConjTranspose φ A := Iff.rfl

/-- A square quaternionic matrix $A \in M_n(\mathbb{H})$ is skew $\phi$-Hermitian if
$A = -A^{*\phi}$. -/
@[expose, nolint defsWithUnderscore]
def IsSkewPhiHermitian {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) : Prop :=
  A = -phiConjTranspose φ A

/-- Defining formula for `IsSkewPhiHermitian`. -/
theorem isSkewPhiHermitian_def {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    IsSkewPhiHermitian φ A = (A = -phiConjTranspose φ A) := by rfl

@[simp, grind =]
theorem isSkewPhiHermitian_iff {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    IsSkewPhiHermitian φ A ↔ A = -phiConjTranspose φ A := Iff.rfl

/-- Remark 1.8(a): for every $\phi \in \mathbb{H}$, $A$ is $\phi$-Hermitian if and only if
$\overline{A}^{\phi} = A^*$. -/
theorem isPhiHermitian_iff_phiConj_eq_conjTranspose {n : Type*} (φ : ℍ[ℝ])
    (A : Matrix n n ℍ[ℝ]) :
    IsPhiHermitian φ A ↔ phiConj φ A = Aᴴ := by
  rw [isPhiHermitian_iff]
  constructor
  · intro h
    calc
      phiConj φ A = ((phiConj φ A)ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose _).symm
      _ = (phiConjTranspose φ A)ᴴ := by rw [phiConj_conjTranspose]
      _ = Aᴴ := by rw [← h]
  · intro h
    calc
      A = (Aᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose A).symm
      _ = (phiConj φ A)ᴴ := by rw [← h]
      _ = phiConjTranspose φ A := phiConj_conjTranspose φ A

/-- Remark 1.8(b): for every $\phi \in \mathbb{H}$, $A$ is skew $\phi$-Hermitian if and only if
$\overline{A}^{\phi} = -A^*$. -/
theorem isSkewPhiHermitian_iff_phiConj_eq_neg_conjTranspose {n : Type*} (φ : ℍ[ℝ])
    (A : Matrix n n ℍ[ℝ]) :
    IsSkewPhiHermitian φ A ↔ phiConj φ A = -Aᴴ := by
  rw [isSkewPhiHermitian_iff]
  constructor
  · intro h
    calc
      phiConj φ A = ((phiConj φ A)ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose _).symm
      _ = (phiConjTranspose φ A)ᴴ := by rw [phiConj_conjTranspose]
      _ = (-A)ᴴ := by
        have h' : phiConjTranspose φ A = -A := neg_eq_iff_eq_neg.mp h.symm
        rw [h']
      _ = -Aᴴ := Matrix.conjTranspose_neg A
  · intro h
    calc
      A = -(-Aᴴ)ᴴ := by rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]
      _ = -(phiConj φ A)ᴴ := by rw [← h]
      _ = -phiConjTranspose φ A := by rw [phiConj_conjTranspose]

/-- Remark 1.8(c): when $\phi \in \mathbb{S}$, every $\phi$-Hermitian matrix is $\phi$-conjugate
normal. -/
theorem IsPhiHermitian.isPhiConjugateNormal {n : Type*} [Fintype n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix n n ℍ[ℝ]} (hA : IsPhiHermitian φ A) :
    IsPhiConjugateNormal φ A := by
  rw [isPhiConjugateNormal_iff, phiConj_mul hφ.1, ← phiConjTranspose_def, ← hA]
  have hconj : phiConj φ A = Aᴴ := (isPhiHermitian_iff_phiConj_eq_conjTranspose φ A).mp hA
  rw [hconj]

/-- When $\phi \in \mathbb{S}$, every skew $\phi$-Hermitian matrix is $\phi$-conjugate normal. -/
theorem IsSkewPhiHermitian.isPhiConjugateNormal {n : Type*} [Fintype n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix n n ℍ[ℝ]} (hA : IsSkewPhiHermitian φ A) :
    IsPhiConjugateNormal φ A := by
  rw [isPhiConjugateNormal_iff, phiConj_mul hφ.1, ← phiConjTranspose_def]
  have h1 : phiConjTranspose φ A = -A := neg_eq_iff_eq_neg.mp hA.symm
  have h2 : phiConj φ A = -Aᴴ := (isSkewPhiHermitian_iff_phiConj_eq_neg_conjTranspose φ A).mp hA
  rw [h1, h2, neg_mul_neg]

/-- The $\phi$-Hermitian part $S = \frac{1}{2}(A + A^{*\phi})$ in the $\phi$-HSH decomposition. -/
@[expose, nolint defsWithUnderscore]
noncomputable def phiHermitianPart {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    Matrix n n ℍ[ℝ] :=
  ((2 : ℝ)⁻¹ : ℝ) • (A + phiConjTranspose φ A)

/-- Defining formula for `phiHermitianPart`. -/
theorem phiHermitianPart_def {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    phiHermitianPart φ A = ((2 : ℝ)⁻¹ : ℝ) • (A + phiConjTranspose φ A) := by rfl

/-- The skew $\phi$-Hermitian part $K = \frac{1}{2}(A - A^{*\phi})$ in the $\phi$-HSH
decomposition. -/
@[expose, nolint defsWithUnderscore]
noncomputable def skewPhiHermitianPart {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    Matrix n n ℍ[ℝ] :=
  ((2 : ℝ)⁻¹ : ℝ) • (A - phiConjTranspose φ A)

/-- Defining formula for `skewPhiHermitianPart`. -/
theorem skewPhiHermitianPart_def {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    skewPhiHermitianPart φ A = ((2 : ℝ)⁻¹ : ℝ) • (A - phiConjTranspose φ A) := by rfl

/-- Real scalar multiplication commutes with `phiConjTranspose`. -/
theorem phiConjTranspose_smul {m n : Type*} (φ : ℍ[ℝ]) (r : ℝ) (A : Matrix m n ℍ[ℝ]) :
    phiConjTranspose φ (r • A) = r • phiConjTranspose φ A := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [phiConjTranspose_apply, Matrix.smul_apply, Algebra.smul_def, star_mul]
  ext <;> simp <;> ring

/-- $\phi$-HSH decomposition: $A = S + K$. -/
theorem phiHermitianPart_add_skewPhiHermitianPart {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) :
    phiHermitianPart φ A + skewPhiHermitianPart φ A = A := by
  rw [phiHermitianPart, skewPhiHermitianPart, ← smul_add, add_add_sub_cancel,
    ← two_smul ℝ A, smul_smul]
  norm_num

/-- When $\phi \in \mathbb{S}$, `phiHermitianPart φ A` is $\phi$-Hermitian. -/
theorem isPhiHermitian_phiHermitianPart {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix n n ℍ[ℝ]) :
    IsPhiHermitian φ (phiHermitianPart φ A) := by
  rw [isPhiHermitian_iff, phiHermitianPart, phiConjTranspose_smul, phiConjTranspose_add,
    phiConjTranspose_phiConjTranspose_of_mem_pure hφ, add_comm]

/-- When $\phi \in \mathbb{S}$, `skewPhiHermitianPart φ A` is skew $\phi$-Hermitian. -/
theorem isSkewPhiHermitian_skewPhiHermitianPart {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix n n ℍ[ℝ]) :
    IsSkewPhiHermitian φ (skewPhiHermitianPart φ A) := by
  have hsub : phiConjTranspose φ (A - phiConjTranspose φ A) =
      phiConjTranspose φ A - phiConjTranspose φ (phiConjTranspose φ A) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [phiConjTranspose_apply, Matrix.sub_apply, mul_sub, sub_mul]
  rw [isSkewPhiHermitian_iff, skewPhiHermitianPart, phiConjTranspose_smul, hsub,
    phiConjTranspose_phiConjTranspose_of_mem_pure hφ, ← smul_neg, neg_sub]

end PhiHermitianAndNormal

end Papers.arxiv_2609_22825


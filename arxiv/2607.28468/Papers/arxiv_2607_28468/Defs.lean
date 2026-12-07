module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Memory compression
   and physical state augmentation favor different AMOC prediction tasks", arXiv:2607.28468
   (v1), https://arxiv.org/abs/2607.28468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block State-Space Reduction and Resolvent Definitions

Core definitions for the coupled resolved--hidden linear state-space models, Mori--Zwanzig
memory lag kernels, Schur--resolvent operator, resolvent moments, slow-mode perturbation
operators, and continuous-time integrated memory feedback.

## Main declarations

* `Papers.arxiv_2607_28468.blockJacobian`: coupled block Jacobian `J = [[A, B], [C, D]]`.
* `Papers.arxiv_2607_28468.IsCoupledDiscreteTrajectory`: coupled discrete-time recurrence
  `q_{n+1} = A q_n + B z_n`, `z_{n+1} = C q_n + D z_n`.
* `Papers.arxiv_2607_28468.lagKernel`: discrete matrix lag kernel `K_k = B D^{k-1} C`.
* `Papers.arxiv_2607_28468.schurResolvent`: Schur--resolvent matrix
  `Φ(ζ) = ζ I - A - B (ζ I - D)⁻¹ C`.
* `Papers.arxiv_2607_28468.resolventMoment`: `j`-th discrete resolvent moment
  `𝒩_j = B (I - D)^{-(j + 1)} C`.
* `Papers.arxiv_2607_28468.slowModeResolventOperator`,
  `Papers.arxiv_2607_28468.slowModeComplementProj`, `Papers.arxiv_2607_28468.slowModeGamma`:
  slow-mode slope `H = I + 𝒩_1`, oblique projection `Q = I - r ℓᵀ`, and factor `γ = ℓᵀ H r`.
* `Papers.arxiv_2607_28468.continuousIntegratedFeedback`: continuous-time integrated feedback
  `𝒳_0 = -B_c D_c⁻¹ C_c`.

## Source correspondence

* `manuscript_AMOC_MZ_npjCAS.tex`, Eqs. `(2)`--`(6)` and Methods
  (`Continuous and sampled hidden-variable elimination`).
-/

public section

namespace Papers.arxiv_2607_28468

open Matrix

section BlockSystem

variable {ι₁ ι₂ R : Type*}

/-- Coupled block Jacobian `J = [[A, B], [C, D]]` acting on resolved coordinates `ι₁` and hidden
memory coordinates `ι₂`. -/
def blockJacobian (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks A B C D

/-- Definitional unfolding of `blockJacobian`. -/
theorem blockJacobian_def (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    blockJacobian A B C D = Matrix.fromBlocks A B C D := by rfl

@[simp]
theorem blockJacobian_apply_inl_inl (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (i j : ι₁) :
    blockJacobian A B C D (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp]
theorem blockJacobian_apply_inl_inr (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (i : ι₁) (j : ι₂) :
    blockJacobian A B C D (Sum.inl i) (Sum.inr j) = B i j := by rfl

@[simp]
theorem blockJacobian_apply_inr_inl (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (i : ι₂) (j : ι₁) :
    blockJacobian A B C D (Sum.inr i) (Sum.inl j) = C i j := by rfl

@[simp]
theorem blockJacobian_apply_inr_inr (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (i j : ι₂) :
    blockJacobian A B C D (Sum.inr i) (Sum.inr j) = D i j := by rfl

@[simp]
theorem blockJacobian_map {S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    (blockJacobian A B C D).map f =
      blockJacobian (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext i j
  cases i <;> cases j <;> rfl

@[simp]
theorem blockJacobian_mulVec_inl [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (q : ι₁ → R) (z : ι₂ → R) (i : ι₁) :
    (blockJacobian A B C D *ᵥ Sum.elim q z) (Sum.inl i) = (A *ᵥ q + B *ᵥ z) i := by
  simp [blockJacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
theorem blockJacobian_mulVec_inr [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (q : ι₁ → R) (z : ι₂ → R) (j : ι₂) :
    (blockJacobian A B C D *ᵥ Sum.elim q z) (Sum.inr j) = (C *ᵥ q + D *ᵥ z) j := by
  simp [blockJacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of `blockJacobian A B C D` on a concatenated resolved--hidden state `Sum.elim q z`. -/
theorem blockJacobian_mulVec_elim [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (q : ι₁ → R) (z : ι₂ → R) :
    blockJacobian A B C D *ᵥ Sum.elim q z = Sum.elim (A *ᵥ q + B *ᵥ z) (C *ᵥ q + D *ᵥ z) := by
  ext x
  cases x <;> simp

/-- Coupled discrete-time linear state-space recurrence `q_{n+1} = A q_n + B z_n`,
`z_{n+1} = C q_n + D z_n`. -/
def IsCoupledDiscreteTrajectory [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (q : ℕ → ι₁ → R) (z : ℕ → ι₂ → R) : Prop :=
  ∀ n : ℕ, q (n + 1) = A *ᵥ q n + B *ᵥ z n ∧ z (n + 1) = C *ᵥ q n + D *ᵥ z n

/-- Definitional unfolding of `IsCoupledDiscreteTrajectory`. -/
theorem isCoupledDiscreteTrajectory_def [Fintype ι₁] [Fintype ι₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (q : ℕ → ι₁ → R) (z : ℕ → ι₂ → R) :
    IsCoupledDiscreteTrajectory A B C D q z =
      ∀ n : ℕ, q (n + 1) = A *ᵥ q n + B *ᵥ z n ∧ z (n + 1) = C *ᵥ q n + D *ᵥ z n := by rfl

/-- Equivalence between `IsCoupledDiscreteTrajectory` and evolution under `blockJacobian`. -/
theorem isCoupledDiscreteTrajectory_iff_blockJacobian [Fintype ι₁] [Fintype ι₂]
    [NonUnitalNonAssocSemiring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (q : ℕ → ι₁ → R) (z : ℕ → ι₂ → R) :
    IsCoupledDiscreteTrajectory A B C D q z ↔
      ∀ n : ℕ, Sum.elim (q (n + 1)) (z (n + 1)) =
        blockJacobian A B C D *ᵥ Sum.elim (q n) (z n) := by
  constructor
  · intro h n
    rcases h n with ⟨hq, hz⟩
    rw [blockJacobian_mulVec_elim, hq, hz]
  · intro h n
    have hn := h n
    rw [blockJacobian_mulVec_elim] at hn
    exact ⟨congrArg (fun f ↦ f ∘ Sum.inl) hn, congrArg (fun f ↦ f ∘ Sum.inr) hn⟩

/-- Discrete-time matrix lag kernel `K_k = B D^{k - 1} C` obtained by eliminating the hidden
memory state from the coupled block linear dynamics. -/
def lagKernel [Fintype ι₂] [DecidableEq ι₂] [Semiring R]
    (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (k : ℕ) : Matrix ι₁ ι₁ R :=
  B * D ^ (k - 1) * C

/-- Definitional unfolding of `lagKernel`. -/
theorem lagKernel_def [Fintype ι₂] [DecidableEq ι₂] [Semiring R]
    (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (k : ℕ) :
    lagKernel B C D k = B * D ^ (k - 1) * C := by rfl

theorem lagKernel_one [Fintype ι₂] [DecidableEq ι₂] [Semiring R]
    (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    lagKernel B C D 1 = B * C := by
  simp [lagKernel]

@[simp]
theorem lagKernel_succ [Fintype ι₂] [DecidableEq ι₂] [Semiring R]
    (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (k : ℕ) :
    lagKernel B C D (k + 1) = B * D ^ k * C := by
  simp [lagKernel]

end BlockSystem

section Resolvent

private theorem matrix_map_inv_of_isUnit {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (f : R →+* S) {M : Matrix n n R} (hM : IsUnit M) :
    (M⁻¹).map f = (M.map f)⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have h2 : (M⁻¹).map f * M.map f = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one f (map_zero f) (map_one f)]
  exact (Matrix.inv_eq_left_inv h2).symm

/-- Schur--resolvent operator `Φ(ζ) = ζ I_d - A - B (ζ I_m - D)⁻¹ C` for spectral parameter `ζ`. -/
noncomputable def schurResolvent {ι₁ ι₂ R : Type*} [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (ζ : R) : Matrix ι₁ ι₁ R :=
  ζ • (1 : Matrix ι₁ ι₁ R) - A - B * (ζ • (1 : Matrix ι₂ ι₂ R) - D)⁻¹ * C

/-- Definitional unfolding of `schurResolvent`. -/
theorem schurResolvent_def {ι₁ ι₂ R : Type*} [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) (ζ : R) :
    schurResolvent A B C D ζ =
      ζ • (1 : Matrix ι₁ ι₁ R) - A - B * (ζ • (1 : Matrix ι₂ ι₂ R) - D)⁻¹ * C := by rfl

/-- `j`-th discrete resolvent moment `𝒩_j = B (I_m - D)^{-(j + 1)} C`. -/
noncomputable def resolventMoment {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R)
    (D : Matrix ι₂ ι₂ R) (j : ℕ) : Matrix ι₁ ι₁ R :=
  B * ((1 - D)⁻¹ ^ (j + 1)) * C

/-- Definitional unfolding of `resolventMoment`. -/
theorem resolventMoment_def {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R)
    (D : Matrix ι₂ ι₂ R) (j : ℕ) :
    resolventMoment B C D j = B * ((1 - D)⁻¹ ^ (j + 1)) * C := by rfl

@[simp]
theorem resolventMoment_zero {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    resolventMoment B C D 0 = B * (1 - D)⁻¹ * C := by
  simp [resolventMoment]

@[simp]
theorem resolventMoment_succ {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R)
    (D : Matrix ι₂ ι₂ R) (j : ℕ) :
    resolventMoment B C D (j + 1) = B * ((1 - D)⁻¹ ^ (j + 2)) * C := by rfl

/-- Expressing `resolventMoment` via the inverse of `(1 - D) ^ (j + 1)` when `1 - D` is a unit. -/
theorem resolventMoment_eq_inv_pow {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R)
    {D : Matrix ι₂ ι₂ R} (hD : IsUnit ((1 : Matrix ι₂ ι₂ R) - D)) (j : ℕ) :
    resolventMoment B C D j = B * ((1 - D) ^ (j + 1))⁻¹ * C := by
  have hdet : IsUnit ((1 - D).det) := (Matrix.isUnit_iff_isUnit_det (1 - D)).mp hD
  have hpow : (1 - D)⁻¹ ^ (j + 1) = ((1 - D) ^ (j + 1))⁻¹ := by
    apply (Matrix.inv_eq_left_inv _).symm
    clear B C
    induction j with
    | zero => simpa using Matrix.nonsing_inv_mul (1 - D) hdet
    | succ j ih =>
      calc
        (1 - D)⁻¹ ^ (j + 2) * (1 - D) ^ (j + 2)
            = (1 - D)⁻¹ ^ (j + 1) * ((1 - D)⁻¹ * (1 - D)) * (1 - D) ^ (j + 1) := by
              rw [pow_succ, pow_succ' (1 - D)]
              simp [Matrix.mul_assoc]
        _ = (1 - D)⁻¹ ^ (j + 1) * (1 - D) ^ (j + 1) := by
              rw [Matrix.nonsing_inv_mul (1 - D) hdet, Matrix.mul_one]
        _ = 1 := ih
  rw [resolventMoment, hpow]

@[simp]
theorem schurResolvent_one {ι₁ ι₂ R : Type*} [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R)
    (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    schurResolvent A B C D 1 = 1 - A - resolventMoment B C D 0 := by
  simp [schurResolvent, resolventMoment]

/-- Ring-homomorphism functoriality of `schurResolvent` when `ζ I - D` is invertible. -/
theorem schurResolvent_map_of_isUnit {ι₁ ι₂ R S : Type*} [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    {ζ : R} (hζ : IsUnit (ζ • (1 : Matrix ι₂ ι₂ R) - D)) :
    (schurResolvent A B C D ζ).map f =
      schurResolvent (A.map f) (B.map f) (C.map f) (D.map f) (f ζ) := by
  have h1 : (ζ • (1 : Matrix ι₁ ι₁ R)).map f = f ζ • (1 : Matrix ι₁ ι₁ S) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have h2 : (ζ • (1 : Matrix ι₂ ι₂ R) - D).map f = f ζ • (1 : Matrix ι₂ ι₂ S) - D.map f := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [schurResolvent, schurResolvent, Matrix.map_sub f (map_sub f), Matrix.map_sub f (map_sub f),
    h1, Matrix.map_mul, Matrix.map_mul, matrix_map_inv_of_isUnit f hζ, h2]

/-- Ring-homomorphism functoriality of `resolventMoment` when `I - D` is invertible. -/
theorem resolventMoment_map_of_isUnit {ι₁ ι₂ R S : Type*}
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] [CommRing S] (f : R →+* S)
    (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R)
    (hD : IsUnit ((1 : Matrix ι₂ ι₂ R) - D)) (j : ℕ) :
    (resolventMoment B C D j).map f =
      resolventMoment (B.map f) (C.map f) (D.map f) j := by
  have h1 : ((1 : Matrix ι₂ ι₂ R) - D).map f = (1 : Matrix ι₂ ι₂ S) - D.map f := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [resolventMoment, resolventMoment, Matrix.map_mul, Matrix.map_mul,
    Matrix.map_pow, matrix_map_inv_of_isUnit f hD, h1]

/-- First-order resolvent slope operator `H = I_d + 𝒩_1` governing slow-mode group delay. -/
noncomputable def slowModeResolventOperator {ι₁ ι₂ R : Type*} [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R]
    (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) : Matrix ι₁ ι₁ R :=
  1 + resolventMoment B C D 1

/-- Definitional unfolding of `slowModeResolventOperator`. -/
theorem slowModeResolventOperator_def {ι₁ ι₂ R : Type*} [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R]
    (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    slowModeResolventOperator B C D = 1 + resolventMoment B C D 1 := by rfl

/-- Oblique spectral projection `Q = I_d - r ℓᵀ` onto the complement of a simple slow mode with
right null-vector `r` and left null-vector `ℓ`. -/
def slowModeComplementProj {ι₁ R : Type*} [DecidableEq ι₁] [CommRing R]
    (r l : ι₁ → R) : Matrix ι₁ ι₁ R :=
  1 - Matrix.vecMulVec r l

/-- Definitional unfolding of `slowModeComplementProj`. -/
theorem slowModeComplementProj_def {ι₁ R : Type*} [DecidableEq ι₁] [CommRing R]
    (r l : ι₁ → R) :
    slowModeComplementProj r l = 1 - Matrix.vecMulVec r l := by rfl

@[simp]
theorem slowModeComplementProj_mulVec {ι₁ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [CommRing R]
    (r l v : ι₁ → R) :
    slowModeComplementProj r l *ᵥ v = v - (l ⬝ᵥ v) • r := by
  ext i
  simp [slowModeComplementProj, Matrix.mulVec, Matrix.vecMulVec, dotProduct, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Matrix.one_apply, mul_comm, mul_left_comm]

@[simp]
theorem vecMul_slowModeComplementProj {ι₁ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [CommRing R]
    (v r l : ι₁ → R) :
    v ᵥ* slowModeComplementProj r l = v - (v ⬝ᵥ r) • l := by
  ext j
  simp [slowModeComplementProj, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, smul_eq_mul]

/-- The right null-vector `r` lies in the kernel of `Q = I - r ℓᵀ` when `ℓ · r = 1`. -/
theorem slowModeComplementProj_mulVec_right_of_dotProduct_eq_one {ι₁ R : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [CommRing R] {r l : ι₁ → R} (hlr : l ⬝ᵥ r = 1) :
    slowModeComplementProj r l *ᵥ r = 0 := by
  simp [hlr]

/-- The left null-vector `ℓ` lies in the left kernel of `Q = I - r ℓᵀ` when `ℓ · r = 1`. -/
theorem left_vecMul_slowModeComplementProj_of_dotProduct_eq_one {ι₁ R : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [CommRing R] {r l : ι₁ → R} (hlr : l ⬝ᵥ r = 1) :
    l ᵥ* slowModeComplementProj r l = 0 := by
  simp [hlr]

/-- Every vector in the image of `Q = I - r ℓᵀ` is orthogonal to `ℓ` when `ℓ · r = 1`. -/
theorem dotProduct_left_slowModeComplementProj_mulVec_of_dotProduct_eq_one {ι₁ R : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [CommRing R] {r l : ι₁ → R} (hlr : l ⬝ᵥ r = 1) (v : ι₁ → R) :
    l ⬝ᵥ (slowModeComplementProj r l *ᵥ v) = 0 := by
  rw [Matrix.dotProduct_mulVec, left_vecMul_slowModeComplementProj_of_dotProduct_eq_one hlr,
    zero_dotProduct]

/-- Idempotence `Q² = Q` of the oblique slow-mode complement projection when `ℓ · r = 1`. -/
theorem slowModeComplementProj_mul_self_of_dotProduct_eq_one {ι₁ R : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [CommRing R] {r l : ι₁ → R} (hlr : l ⬝ᵥ r = 1) :
    slowModeComplementProj r l * slowModeComplementProj r l = slowModeComplementProj r l := by
  rw [← Matrix.ext_iff]
  intro i j
  have h1 : ((slowModeComplementProj r l * slowModeComplementProj r l) *ᵥ Pi.single j 1) i =
      (slowModeComplementProj r l *ᵥ (slowModeComplementProj r l *ᵥ Pi.single j 1)) i := by
    rw [Matrix.mulVec_mulVec]
  rw [slowModeComplementProj_mulVec r l (slowModeComplementProj r l *ᵥ Pi.single j 1),
    dotProduct_left_slowModeComplementProj_mulVec_of_dotProduct_eq_one hlr,
    zero_smul, sub_zero] at h1
  simpa [Matrix.mulVec_single] using h1

/-- Slow-mode normalization factor `γ = ℓᵀ H r = ℓᵀ (I_d + 𝒩_1) r`. -/
noncomputable def slowModeGamma {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R)
    (D : Matrix ι₂ ι₂ R) (r l : ι₁ → R) : R :=
  l ⬝ᵥ (slowModeResolventOperator B C D *ᵥ r)

/-- Definitional unfolding of `slowModeGamma`. -/
theorem slowModeGamma_def {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R)
    (D : Matrix ι₂ ι₂ R) (r l : ι₁ → R) :
    slowModeGamma B C D r l = l ⬝ᵥ (slowModeResolventOperator B C D *ᵥ r) := by rfl

/-- Integrated continuous-time memory feedback `𝒳_0 = -B_c D_c⁻¹ C_c` generated by eliminating a
Hurwitz-stable hidden state `s` in `dq/dt = A_c q + B_c s`, `ds/dt = C_c q + D_c s`. -/
noncomputable def continuousIntegratedFeedback {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B_c : Matrix ι₁ ι₂ R) (C_c : Matrix ι₂ ι₁ R) (D_c : Matrix ι₂ ι₂ R) :
    Matrix ι₁ ι₁ R :=
  -(B_c * D_c⁻¹ * C_c)

/-- Definitional unfolding of `continuousIntegratedFeedback`. -/
theorem continuousIntegratedFeedback_def {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [CommRing R] (B_c : Matrix ι₁ ι₂ R) (C_c : Matrix ι₂ ι₁ R) (D_c : Matrix ι₂ ι₂ R) :
    continuousIntegratedFeedback B_c C_c D_c = -(B_c * D_c⁻¹ * C_c) := by rfl

end Resolvent

end Papers.arxiv_2607_28468

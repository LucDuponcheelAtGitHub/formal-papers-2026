module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "Positivity-preserving dynamical low-rank methods for the Vlasov equation",
   arXiv:2606.31662 (v1), https://arxiv.org/abs/2606.31662. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2606_31662.LowRankVlasov

/-!
# Mass- and Momentum-Conservative Positivity-Preserving Low-Rank Correction (`MMC-PP-S`)

Formalizes Section 4 of Kormann, Nazarov, and Wen (`arXiv:2606.31662v1`):

1. **Discrete mass and momentum functionals**: discrete total mass
   $\mathcal{M}_h(\mathbf{F}) = \mathbf{1}_{1\times N_x}\mathbf{F}\mathbf{1}_{N_v\times 1} =
   \sum_{i,j} F_{ij}$ and discrete total momentum
   $\mathcal{J}_h(\mathbf{F}, \mathbf{v}) = \mathbf{1}_{1\times N_x}\mathbf{F}\mathbf{v} =
   \sum_{i,j} F_{ij} v_j$, together with their mesh-scaled counterparts $(\Delta x)^d (\Delta v)^d
   \mathcal{M}_h(\mathbf{F})$ and $(\Delta x)^d (\Delta v)^d \mathcal{J}_h(\mathbf{F}, \mathbf{v})$.
2. **Matrix optimization problem (Eq. (4.4))**: minimizing $\|\delta\mathbf{S}\|_F$
   subject to entrywise positivity $\mathbf{X}\delta\mathbf{S}\mathbf{V}^\top \succeq
   -\mathbf{X}\widetilde{\mathbf{S}}\mathbf{V}^\top$ (Eq. (4.1)), discrete mass
   conservation (Eq. (4.2)), and discrete momentum conservation (Eq. (4.3)).
3. **Proposition 4.1 (Kronecker-product vectorization identity)**:
   $\mathrm{vec}(\mathbf{A}\mathbf{B}\mathbf{C}) = (\mathbf{C}^\top \otimes \mathbf{A})
   \mathrm{vec}(\mathbf{B})$, proved via `Mathlib.LinearAlgebra.Matrix.Vec.kronecker_mulVec_vec`.
4. **Vectorized quadratic program equivalence (Eq. (4.5))**: exact identity between the
   matrix constraints/objective of Eq. (4.4) and the vectorized Kronecker-product QP
   over $\mathrm{vec}(\delta\mathbf{S}) \in \mathbb{R}^{r \times r}$ with operators
   $\mathbf{M}_1 = \mathbf{V}\otimes\mathbf{X}$,
   $\mathbf{M}_2 = (\mathbf{1}_{1\times N_v}\mathbf{V})\otimes(\mathbf{1}_{1\times N_x}\mathbf{X})$,
   and $\mathbf{M}_3 = (\mathbf{v}^\top\mathbf{V})\otimes(\mathbf{1}_{1\times N_x}\mathbf{X})$,
   as well as reduction to `Optimization.IsQPPrimalOpt`.
5. **Algorithm 3 structure-preserving invariant**: any feasible
   step at rank $r_1$ preserves column orthonormality, entrywise nonnegativity
   $\mathbf{F}^{m+1} \succeq \mathbf{0}$, discrete total mass $\mathcal{M}_h = \mathcal{M}_{h,0}$,
   and discrete total momentum $\mathcal{J}_h = \mathcal{J}_{h,0}$.

## Main declarations

- `Papers.arxiv_2606_31662.discreteMass`, `Papers.arxiv_2606_31662.discreteMomentum`,
  `Papers.arxiv_2606_31662.scaledDiscreteMass`,
  `Papers.arxiv_2606_31662.scaledDiscreteMomentum`,
  `Papers.arxiv_2606_31662.discreteMass_add`, `Papers.arxiv_2606_31662.discreteMomentum_add`.
- `Papers.arxiv_2606_31662.IsMMCPPSFeasible`,
  `Papers.arxiv_2606_31662.isMMCPPSFeasible_iff`,
  `Papers.arxiv_2606_31662.IsMMCPPSOpt`.
- `Papers.arxiv_2606_31662.vec_mul_mul_eq_kronecker_mulVec`.
- `Papers.arxiv_2606_31662.kroneckerPositivityMat`,
  `Papers.arxiv_2606_31662.kroneckerMassMat`,
  `Papers.arxiv_2606_31662.kroneckerMomentumMat`,
  `Papers.arxiv_2606_31662.kroneckerPositivityMat_mulVec_vec`,
  `Papers.arxiv_2606_31662.kroneckerMassMat_mulVec_vec`,
  `Papers.arxiv_2606_31662.kroneckerMomentumMat_mulVec_vec`,
  `Papers.arxiv_2606_31662.IsVectorizedMMCPPSFeasible`,
  `Papers.arxiv_2606_31662.IsVectorizedMMCPPSOpt`,
  `Papers.arxiv_2606_31662.mmcpps_equiv_vectorizedQP`,
  `Papers.arxiv_2606_31662.mmcppsIneqMat`,
  `Papers.arxiv_2606_31662.mmcppsIneqRhs`,
  `Papers.arxiv_2606_31662.isMMCPPSOpt_iff_isQPPrimalOpt`.
- `Papers.arxiv_2606_31662.IsMMCPPSStep`,
  `Papers.arxiv_2606_31662.mmcppsStep_preserves_positivity_mass_momentum`.

## Source correspondence

- `vlasov.tex` (`arXiv:2606.31662v1`):
  - Section 4 (Eqs. (4.1)–(4.5), Proposition 4.1, Algorithm 3).
-/

public section

namespace Papers.arxiv_2606_31662

open Matrix Set Optimization
open scoped BigOperators Kronecker Matrix.Norms.Frobenius

/-! ### Discrete Total Mass and Momentum Functionals -/

section DiscreteMoments

/-- Unscaled discrete total mass $\mathcal{M}_h(\mathbf{F}) = \mathbf{1}_{1 \times N_x}
\mathbf{F} \mathbf{1}_{N_v \times 1} = \sum_{i,j} F_{ij}$ (Section 4). -/
@[nolint defsWithUnderscore]
def discreteMass {nx nv R : Type*} [Fintype nx] [Fintype nv] [AddCommMonoid R]
    (F : Matrix nx nv R) : R :=
  ∑ i : nx, ∑ j : nv, F i j

lemma discreteMass_def {nx nv R : Type*} [Fintype nx] [Fintype nv] [AddCommMonoid R]
    (F : Matrix nx nv R) :
    discreteMass F = ∑ i : nx, ∑ j : nv, F i j := by rfl

/-- Unscaled discrete total momentum $\mathcal{J}_h(\mathbf{F}, \mathbf{v}) =
\mathbf{1}_{1 \times N_x} \mathbf{F} \mathbf{v} = \sum_{i,j} F_{ij} v_j$ (Section 4). -/
@[nolint defsWithUnderscore]
def discreteMomentum {nx nv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (v : nv → R) (F : Matrix nx nv R) : R :=
  ∑ i : nx, ∑ j : nv, F i j * v j

lemma discreteMomentum_def {nx nv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (v : nv → R) (F : Matrix nx nv R) :
    discreteMomentum v F = ∑ i : nx, ∑ j : nv, F i j * v j := by rfl

/-- Mesh-scaled discrete total mass $\sum_{i,j} F_{ij} (\Delta x)^d (\Delta v)^d$ (Section 4). -/
@[nolint defsWithUnderscore]
def scaledDiscreteMass {nx nv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (d : ℕ) (dx dv : R) (F : Matrix nx nv R) : R :=
  discreteMass F * (dx ^ d * dv ^ d)

lemma scaledDiscreteMass_def {nx nv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (d : ℕ) (dx dv : R) (F : Matrix nx nv R) :
    scaledDiscreteMass d dx dv F = discreteMass F * (dx ^ d * dv ^ d) := by rfl

/-- Mesh-scaled discrete total momentum $\sum_{i,j} F_{ij} v_j (\Delta x)^d (\Delta v)^d$
(Section 4). -/
@[nolint defsWithUnderscore]
def scaledDiscreteMomentum {nx nv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (d : ℕ) (dx dv : R) (v : nv → R) (F : Matrix nx nv R) : R :=
  discreteMomentum v F * (dx ^ d * dv ^ d)

lemma scaledDiscreteMomentum_def {nx nv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (d : ℕ) (dx dv : R) (v : nv → R) (F : Matrix nx nv R) :
    scaledDiscreteMomentum d dx dv v F = discreteMomentum v F * (dx ^ d * dv ^ d) := by rfl

/-- Additivity of `discreteMass`. -/
theorem discreteMass_add {nx nv R : Type*} [Fintype nx] [Fintype nv] [AddCommMonoid R]
    (F₁ F₂ : Matrix nx nv R) :
    discreteMass (F₁ + F₂) = discreteMass F₁ + discreteMass F₂ := by
  simp only [discreteMass, Matrix.add_apply, Finset.sum_add_distrib]

/-- Vanishing of `discreteMass` on the zero matrix. -/
@[simp] theorem discreteMass_zero {nx nv R : Type*} [Fintype nx] [Fintype nv] [AddCommMonoid R] :
    discreteMass (0 : Matrix nx nv R) = 0 := by
  simp only [discreteMass, Matrix.zero_apply, Finset.sum_const_zero]

/-- Additivity of `discreteMomentum`. -/
theorem discreteMomentum_add {nx nv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (v : nv → R) (F₁ F₂ : Matrix nx nv R) :
    discreteMomentum v (F₁ + F₂) = discreteMomentum v F₁ + discreteMomentum v F₂ := by
  simp only [discreteMomentum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Equivalence between mesh-scaled and unscaled discrete mass conservation when
$(\Delta x)^d (\Delta v)^d \ne 0$. -/
theorem scaledDiscreteMass_eq_iff {nx nv : Type*} [Fintype nx] [Fintype nv]
    {d : ℕ} {dx dv : ℝ} (hdx : dx ≠ 0) (hdv : dv ≠ 0) (F₁ F₂ : Matrix nx nv ℝ) :
    scaledDiscreteMass d dx dv F₁ = scaledDiscreteMass d dx dv F₂ ↔
      discreteMass F₁ = discreteMass F₂ := by
  have hvol : dx ^ d * dv ^ d ≠ 0 := mul_ne_zero (pow_ne_zero d hdx) (pow_ne_zero d hdv)
  simp only [scaledDiscreteMass, mul_eq_mul_right_iff, hvol, or_false]

/-- Equivalence between mesh-scaled and unscaled discrete momentum conservation when
$(\Delta x)^d (\Delta v)^d \ne 0$. -/
theorem scaledDiscreteMomentum_eq_iff {nx nv : Type*} [Fintype nx] [Fintype nv]
    {d : ℕ} {dx dv : ℝ} (hdx : dx ≠ 0) (hdv : dv ≠ 0) (v : nv → ℝ) (F₁ F₂ : Matrix nx nv ℝ) :
    scaledDiscreteMomentum d dx dv v F₁ = scaledDiscreteMomentum d dx dv v F₂ ↔
      discreteMomentum v F₁ = discreteMomentum v F₂ := by
  have hvol : dx ^ d * dv ^ d ≠ 0 := mul_ne_zero (pow_ne_zero d hdx) (pow_ne_zero d hdv)
  simp only [scaledDiscreteMomentum, mul_eq_mul_right_iff, hvol, or_false]

end DiscreteMoments

/-! ### Matrix Optimization Problem (Eq. (4.4)) -/

section MMCPPSMatrixProblem

/-- Feasibility predicate for the `MMC-PP-S` matrix problem (Eq. (4.4)):
positivity (Eq. (4.1)), discrete mass conservation (Eq. (4.2)), and discrete momentum conservation
(Eq. (4.3)). -/
@[nolint defsWithUnderscore]
def IsMMCPPSFeasible {nx nv rx rv : Type*} [Fintype nx] [Fintype nv] [Fintype rx] [Fintype rv]
    (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ) (V : Matrix nv rv ℝ)
    (v : nv → ℝ) (M₀ J₀ : ℝ) (δS : Matrix rx rv ℝ) : Prop :=
  EntrywiseLe (-(X * δS * Vᵀ)) (X * S_tilde * Vᵀ) ∧
    discreteMass (X * δS * Vᵀ) = M₀ - discreteMass (X * S_tilde * Vᵀ) ∧
    discreteMomentum v (X * δS * Vᵀ) = J₀ - discreteMomentum v (X * S_tilde * Vᵀ)

/-- Equivalence between `IsMMCPPSFeasible` and direct positivity, mass conservation, and momentum
conservation of the corrected low-rank distribution
$\mathbf{F} = \mathbf{X}(\widetilde{\mathbf{S}} + \delta\mathbf{S})\mathbf{V}^\top$. -/
theorem isMMCPPSFeasible_iff {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ)
    (V : Matrix nv rv ℝ) (v : nv → ℝ) (M₀ J₀ : ℝ) (δS : Matrix rx rv ℝ) :
    IsMMCPPSFeasible X S_tilde V v M₀ J₀ δS ↔
      EntrywiseNonneg (lowRankMatrix X (S_tilde + δS) V) ∧
      discreteMass (lowRankMatrix X (S_tilde + δS) V) = M₀ ∧
      discreteMomentum v (lowRankMatrix X (S_tilde + δS) V) = J₀ := by
  have hdecomp : lowRankMatrix X (S_tilde + δS) V = X * S_tilde * Vᵀ + X * δS * Vᵀ := by
    simp only [lowRankMatrix_def, Matrix.mul_add, Matrix.add_mul]
  rw [IsMMCPPSFeasible, hdecomp, entrywiseNonneg_add_iff_neg_le, discreteMass_add,
    discreteMomentum_add]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

/-- Global optimality predicate for the `MMC-PP-S` matrix problem (Eq. (4.4)):
$\delta\mathbf{S}$ is feasible and minimizes $\|\delta\mathbf{S}\|_F$. -/
@[nolint defsWithUnderscore]
def IsMMCPPSOpt {nx nv rx rv : Type*} [Fintype nx] [Fintype nv] [Fintype rx] [Fintype rv]
    (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ) (V : Matrix nv rv ℝ)
    (v : nv → ℝ) (M₀ J₀ : ℝ) (δS : Matrix rx rv ℝ) : Prop :=
  IsMMCPPSFeasible X S_tilde V v M₀ J₀ δS ∧
    ∀ δS' : Matrix rx rv ℝ, IsMMCPPSFeasible X S_tilde V v M₀ J₀ δS' → ‖δS‖ ≤ ‖δS'‖

/-- Explicit unfolding of `IsMMCPPSOpt`. -/
theorem isMMCPPSOpt_iff {nx nv rx rv : Type*} [Fintype nx] [Fintype nv] [Fintype rx] [Fintype rv]
    {X : Matrix nx rx ℝ} {S_tilde : Matrix rx rv ℝ} {V : Matrix nv rv ℝ}
    {v : nv → ℝ} {M₀ J₀ : ℝ} {δS : Matrix rx rv ℝ} :
    IsMMCPPSOpt X S_tilde V v M₀ J₀ δS ↔
      IsMMCPPSFeasible X S_tilde V v M₀ J₀ δS ∧
        ∀ δS' : Matrix rx rv ℝ, IsMMCPPSFeasible X S_tilde V v M₀ J₀ δS' → ‖δS‖ ≤ ‖δS'‖ := by
  exact Iff.rfl

end MMCPPSMatrixProblem

/-! ### Proposition 4.1 and Kronecker-Product QP Reformulation (Eq. (4.5)) -/

section KroneckerVectorization

/-- **Proposition 4.1 (Section 4)**: for conformable matrices $\mathbf{A}, \mathbf{B}, \mathbf{C}$
over a commutative semiring,
$\mathrm{vec}(\mathbf{A}\mathbf{B}\mathbf{C}) = (\mathbf{C}^\top \otimes \mathbf{A})
\mathrm{vec}(\mathbf{B})$. -/
theorem vec_mul_mul_eq_kronecker_mulVec {l m n p R : Type*} [Fintype m] [Fintype n]
    [NonUnitalCommSemiring R] (A : Matrix l m R) (B : Matrix m n R) (C : Matrix n p R) :
    Matrix.vec (A * B * C) = (Cᵀ ⊗ₖ A) *ᵥ Matrix.vec B := by
  simpa [transpose_transpose] using (Matrix.kronecker_mulVec_vec A B Cᵀ).symm

/-- Kronecker inequality constraint matrix $\mathbf{M}_1 = \mathbf{V} \otimes \mathbf{X}$
(Eq. (4.5)). -/
@[nolint defsWithUnderscore]
def kroneckerPositivityMat {nx nv rx rv R : Type*} [Mul R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) : Matrix (nv × nx) (rv × rx) R :=
  V ⊗ₖ X

lemma kroneckerPositivityMat_def {nx nv rx rv R : Type*} [Mul R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) :
    kroneckerPositivityMat X V = V ⊗ₖ X := by rfl

/-- Kronecker mass conservation row matrix
$\mathbf{M}_2 = (\mathbf{1}_{1 \times N_v}\mathbf{V}) \otimes (\mathbf{1}_{1 \times N_x}\mathbf{X})$
(Eq. (4.5)). -/
@[nolint defsWithUnderscore]
def kroneckerMassMat {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) : Matrix (Unit × Unit) (rv × rx) R :=
  Matrix.replicateRow Unit ((fun _ : nv ↦ (1 : R)) ᵥ* V) ⊗ₖ
    Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X)

lemma kroneckerMassMat_def {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) :
    kroneckerMassMat X V =
      Matrix.replicateRow Unit ((fun _ : nv ↦ (1 : R)) ᵥ* V) ⊗ₖ
        Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X) := by rfl

/-- Kronecker momentum conservation row matrix
$\mathbf{M}_3 = (\mathbf{v}^\top \mathbf{V}) \otimes (\mathbf{1}_{1 \times N_x}\mathbf{X})$
(Eq. (4.5)). -/
@[nolint defsWithUnderscore]
def kroneckerMomentumMat {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) (v : nv → R) : Matrix (Unit × Unit) (rv × rx) R :=
  Matrix.replicateRow Unit (v ᵥ* V) ⊗ₖ
    Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X)

lemma kroneckerMomentumMat_def {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Semiring R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) (v : nv → R) :
    kroneckerMomentumMat X V v =
      Matrix.replicateRow Unit (v ᵥ* V) ⊗ₖ
        Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X) := by rfl

/-- Action of $\mathbf{M}_1 = \mathbf{V} \otimes \mathbf{X}$ on $\mathrm{vec}(\mathbf{B})$:
$\mathbf{M}_1 \mathrm{vec}(\mathbf{B}) = \mathrm{vec}(\mathbf{X}\mathbf{B}\mathbf{V}^\top)$. -/
theorem kroneckerPositivityMat_mulVec_vec {nx nv rx rv R : Type*} [Fintype rx] [Fintype rv]
    [NonUnitalCommSemiring R] (X : Matrix nx rx R) (V : Matrix nv rv R) (B : Matrix rx rv R) :
    kroneckerPositivityMat X V *ᵥ Matrix.vec B = Matrix.vec (X * B * Vᵀ) :=
  Matrix.kronecker_mulVec_vec X B V

/-- Action of $\mathbf{M}_2$ on $\mathrm{vec}(\mathbf{B})$ equals the discrete total mass
$\mathcal{M}_h(\mathbf{X}\mathbf{B}\mathbf{V}^\top)$. -/
theorem kroneckerMassMat_mulVec_vec {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] [CommSemiring R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) (B : Matrix rx rv R) :
    (kroneckerMassMat X V *ᵥ Matrix.vec B) ((), ()) = discreteMass (X * B * Vᵀ) := by
  have hmul : (Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X) * B *
      (Matrix.replicateRow Unit ((fun _ : nv ↦ (1 : R)) ᵥ* V))ᵀ) () () =
      discreteMass (X * B * Vᵀ) := by
    simp only [discreteMass, Matrix.mul_apply, Matrix.replicateRow_apply, transpose_apply,
      vecMul, dotProduct, one_mul, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ (k : rv) (l : nv),
        (∑ i : rx, ∑ j : nx, X j i * B i k * V l k) =
          ∑ j : nx, ∑ i : rx, X j i * B i k * V l k :=
      fun _ _ ↦ Finset.sum_comm
    simp_rw [h1]
    have h2 : ∀ (k : rv),
        (∑ l : nv, ∑ j : nx, ∑ i : rx, X j i * B i k * V l k) =
          ∑ j : nx, ∑ l : nv, ∑ i : rx, X j i * B i k * V l k :=
      fun _ ↦ Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  have hkron := congr_fun
    (Matrix.kronecker_mulVec_vec (Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X)) B
      (Matrix.replicateRow Unit ((fun _ : nv ↦ (1 : R)) ᵥ* V))) ((), ())
  simpa [kroneckerMassMat, Matrix.vec] using hkron.trans hmul

/-- Action of $\mathbf{M}_3$ on $\mathrm{vec}(\mathbf{B})$ equals the discrete total momentum
$\mathcal{J}_h(\mathbf{X}\mathbf{B}\mathbf{V}^\top, \mathbf{v})$. -/
theorem kroneckerMomentumMat_mulVec_vec {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] [CommSemiring R]
    (X : Matrix nx rx R) (V : Matrix nv rv R) (v : nv → R) (B : Matrix rx rv R) :
    (kroneckerMomentumMat X V v *ᵥ Matrix.vec B) ((), ()) = discreteMomentum v (X * B * Vᵀ) := by
  have hmul : (Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X) * B *
      (Matrix.replicateRow Unit (v ᵥ* V))ᵀ) () () =
      discreteMomentum v (X * B * Vᵀ) := by
    simp only [discreteMomentum, Matrix.mul_apply, Matrix.replicateRow_apply, transpose_apply,
      vecMul, dotProduct, one_mul, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ (k : rv) (l : nv),
        (∑ i : rx, ∑ j : nx, X j i * B i k * (v l * V l k)) =
          ∑ j : nx, ∑ i : rx, X j i * B i k * (v l * V l k) :=
      fun _ _ ↦ Finset.sum_comm
    simp_rw [h1]
    have h2 : ∀ (k : rv),
        (∑ l : nv, ∑ j : nx, ∑ i : rx, X j i * B i k * (v l * V l k)) =
          ∑ j : nx, ∑ l : nv, ∑ i : rx, X j i * B i k * (v l * V l k) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hkron := congr_fun
    (Matrix.kronecker_mulVec_vec (Matrix.replicateRow Unit ((fun _ : nx ↦ (1 : R)) ᵥ* X)) B
      (Matrix.replicateRow Unit (v ᵥ* V))) ((), ())
  simpa [kroneckerMomentumMat, Matrix.vec] using hkron.trans hmul

/-- Euclidean norm squared of $\mathrm{vec}(\mathbf{B})$ equals the squared Frobenius norm
$\|\mathbf{B}\|_F^2$. -/
theorem sum_sq_vec_eq_frobeniusNorm_sq {rx rv : Type*} [Fintype rx] [Fintype rv]
    (B : Matrix rx rv ℝ) :
    ∑ ij : rv × rx, Matrix.vec B ij ^ 2 = ‖B‖ ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Vectorized feasibility predicate for the Kronecker-product QP (Eq. (4.5)) on
$\mathbf{z} \in \mathbb{R}^{r \times r}$. -/
@[nolint defsWithUnderscore]
def IsVectorizedMMCPPSFeasible {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ)
    (V : Matrix nv rv ℝ) (v : nv → ℝ) (M₀ J₀ : ℝ) (z : rv × rx → ℝ) : Prop :=
  (∀ ij : nv × nx, -(kroneckerPositivityMat X V *ᵥ Matrix.vec S_tilde) ij ≤
    (kroneckerPositivityMat X V *ᵥ z) ij) ∧
  (kroneckerMassMat X V *ᵥ z) ((), ()) =
    M₀ - (kroneckerMassMat X V *ᵥ Matrix.vec S_tilde) ((), ()) ∧
  (kroneckerMomentumMat X V v *ᵥ z) ((), ()) =
    J₀ - (kroneckerMomentumMat X V v *ᵥ Matrix.vec S_tilde) ((), ())

theorem isVectorizedMMCPPSFeasible_iff {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] {X : Matrix nx rx ℝ} {S_tilde : Matrix rx rv ℝ}
    {V : Matrix nv rv ℝ} {v : nv → ℝ} {M₀ J₀ : ℝ} {z : rv × rx → ℝ} :
    IsVectorizedMMCPPSFeasible X S_tilde V v M₀ J₀ z ↔
      (∀ ij : nv × nx, -(kroneckerPositivityMat X V *ᵥ Matrix.vec S_tilde) ij ≤
        (kroneckerPositivityMat X V *ᵥ z) ij) ∧
      (kroneckerMassMat X V *ᵥ z) ((), ()) =
        M₀ - (kroneckerMassMat X V *ᵥ Matrix.vec S_tilde) ((), ()) ∧
      (kroneckerMomentumMat X V v *ᵥ z) ((), ()) =
        J₀ - (kroneckerMomentumMat X V v *ᵥ Matrix.vec S_tilde) ((), ()) := by
  exact Iff.rfl

/-- Vectorized global optimality predicate for Eq. (4.5). -/
@[nolint defsWithUnderscore]
def IsVectorizedMMCPPSOpt {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ)
    (V : Matrix nv rv ℝ) (v : nv → ℝ) (M₀ J₀ : ℝ) (z : rv × rx → ℝ) : Prop :=
  IsVectorizedMMCPPSFeasible X S_tilde V v M₀ J₀ z ∧
    ∀ z' : rv × rx → ℝ, IsVectorizedMMCPPSFeasible X S_tilde V v M₀ J₀ z' →
      ∑ ij : rv × rx, z ij ^ 2 ≤ ∑ ij : rv × rx, z' ij ^ 2

theorem isVectorizedMMCPPSOpt_iff {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] {X : Matrix nx rx ℝ} {S_tilde : Matrix rx rv ℝ}
    {V : Matrix nv rv ℝ} {v : nv → ℝ} {M₀ J₀ : ℝ} {z : rv × rx → ℝ} :
    IsVectorizedMMCPPSOpt X S_tilde V v M₀ J₀ z ↔
      IsVectorizedMMCPPSFeasible X S_tilde V v M₀ J₀ z ∧
        ∀ z' : rv × rx → ℝ, IsVectorizedMMCPPSFeasible X S_tilde V v M₀ J₀ z' →
          ∑ ij : rv × rx, z ij ^ 2 ≤ ∑ ij : rv × rx, z' ij ^ 2 := by
  exact Iff.rfl

/-- **Vectorized QP Equivalence (Eq. (4.4) $\leftrightarrow$ Eq. (4.5))**:
solving the matrix optimization problem Eq. (4.4) for $\delta\mathbf{S}$ is equivalent to solving
the Kronecker-product QP Eq. (4.5) for $\mathbf{z} = \mathrm{vec}(\delta\mathbf{S})$. -/
theorem mmcpps_equiv_vectorizedQP {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ)
    (V : Matrix nv rv ℝ) (v : nv → ℝ) (M₀ J₀ : ℝ) (δS : Matrix rx rv ℝ) :
    IsMMCPPSOpt X S_tilde V v M₀ J₀ δS ↔
      IsVectorizedMMCPPSOpt X S_tilde V v M₀ J₀ (Matrix.vec δS) := by
  have hfeas_iff : ∀ B : Matrix rx rv ℝ,
      IsMMCPPSFeasible X S_tilde V v M₀ J₀ B ↔
        IsVectorizedMMCPPSFeasible X S_tilde V v M₀ J₀ (Matrix.vec B) := by
    intro B
    simp only [IsMMCPPSFeasible, IsVectorizedMMCPPSFeasible, entrywiseLe_iff, Matrix.neg_apply,
      kroneckerPositivityMat_mulVec_vec, kroneckerMassMat_mulVec_vec,
      kroneckerMomentumMat_mulVec_vec, Matrix.vec]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h ⟨j, i⟩
      linarith [h i j]
    · intro h i j
      linarith [h (j, i)]
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨(hfeas_iff δS).mp hfeas, fun z' hz' ↦ ?_⟩
    obtain ⟨B', rfl⟩ := Matrix.vec_bijective.surjective z'
    have hB' := (hfeas_iff B').mpr hz'
    rw [sum_sq_vec_eq_frobeniusNorm_sq, sum_sq_vec_eq_frobeniusNorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hopt B' hB') 2
  · rintro ⟨hfeas, hopt⟩
    refine ⟨(hfeas_iff δS).mpr hfeas, fun B' hB' ↦ ?_⟩
    have hsq : ‖δS‖ ^ 2 ≤ ‖B'‖ ^ 2 := by
      rw [← sum_sq_vec_eq_frobeniusNorm_sq, ← sum_sq_vec_eq_frobeniusNorm_sq]
      exact hopt (Matrix.vec B') ((hfeas_iff B').mp hB')
    nlinarith [norm_nonneg δS, norm_nonneg B']

/-- Stacked inequality constraint matrix encoding Eq. (4.5) (positivity
$-\mathbf{M}_1 \mathbf{z} \le \mathbf{M}_1\mathrm{vec}(\widetilde{\mathbf{S}})$, mass
$\pm \mathbf{M}_2 \mathbf{z} \le
  \pm (\mathcal{M}_{h,0} - \mathbf{M}_2\mathrm{vec}(\widetilde{\mathbf{S}}))$, and momentum
$\pm \mathbf{M}_3 \mathbf{z} \le
  \pm (\mathcal{J}_{h,0} - \mathbf{M}_3\mathrm{vec}(\widetilde{\mathbf{S}}))$). -/
@[nolint defsWithUnderscore]
def mmcppsIneqMat {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    (X : Matrix nx rx ℝ) (V : Matrix nv rv ℝ) (v : nv → ℝ) :
    Matrix ((nv × nx) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) (rv × rx) ℝ
  | Sum.inl ij => -kroneckerPositivityMat X V ij
  | Sum.inr (Sum.inl ()) => kroneckerMassMat X V ((), ())
  | Sum.inr (Sum.inr (Sum.inl ())) => -kroneckerMassMat X V ((), ())
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => kroneckerMomentumMat X V v ((), ())
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => -kroneckerMomentumMat X V v ((), ())

lemma mmcppsIneqMat_def {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    (X : Matrix nx rx ℝ) (V : Matrix nv rv ℝ) (v : nv → ℝ) :
    mmcppsIneqMat X V v = fun
      | Sum.inl ij => -kroneckerPositivityMat X V ij
      | Sum.inr (Sum.inl ()) => kroneckerMassMat X V ((), ())
      | Sum.inr (Sum.inr (Sum.inl ())) => -kroneckerMassMat X V ((), ())
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => kroneckerMomentumMat X V v ((), ())
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => -kroneckerMomentumMat X V v ((), ()) := by rfl

/-- Stacked inequality right-hand side vector for `mmcppsIneqMat`. -/
@[nolint defsWithUnderscore]
def mmcppsIneqRhs {nx nv rx rv : Type*} [Fintype nx] [Fintype nv] [Fintype rx] [Fintype rv]
    (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ) (V : Matrix nv rv ℝ)
    (v : nv → ℝ) (M₀ J₀ : ℝ) : ((nv × nx) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) → ℝ
  | Sum.inl ij => (kroneckerPositivityMat X V *ᵥ Matrix.vec S_tilde) ij
  | Sum.inr (Sum.inl ()) => M₀ - (kroneckerMassMat X V *ᵥ Matrix.vec S_tilde) ((), ())
  | Sum.inr (Sum.inr (Sum.inl ())) => -(M₀ - (kroneckerMassMat X V *ᵥ Matrix.vec S_tilde) ((), ()))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) =>
      J₀ - (kroneckerMomentumMat X V v *ᵥ Matrix.vec S_tilde) ((), ())
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
      -(J₀ - (kroneckerMomentumMat X V v *ᵥ Matrix.vec S_tilde) ((), ()))

lemma mmcppsIneqRhs_def {nx nv rx rv : Type*} [Fintype nx] [Fintype nv] [Fintype rx] [Fintype rv]
    (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ) (V : Matrix nv rv ℝ)
    (v : nv → ℝ) (M₀ J₀ : ℝ) :
    mmcppsIneqRhs X S_tilde V v M₀ J₀ = fun
      | Sum.inl ij => (kroneckerPositivityMat X V *ᵥ Matrix.vec S_tilde) ij
      | Sum.inr (Sum.inl ()) => M₀ - (kroneckerMassMat X V *ᵥ Matrix.vec S_tilde) ((), ())
      | Sum.inr (Sum.inr (Sum.inl ())) =>
          -(M₀ - (kroneckerMassMat X V *ᵥ Matrix.vec S_tilde) ((), ()))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) =>
          J₀ - (kroneckerMomentumMat X V v *ᵥ Matrix.vec S_tilde) ((), ())
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
          -(J₀ - (kroneckerMomentumMat X V v *ᵥ Matrix.vec S_tilde) ((), ())) := by rfl

/-- Full reduction of the `MMC-PP-S` matrix optimization problem (Eq. (4.4)) to the
canonical quadratic programming predicate `Optimization.IsQPPrimalOpt` with Hessian
$2\mathbf{I}_{r \times r}$. -/
theorem isMMCPPSOpt_iff_isQPPrimalOpt {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] [DecidableEq rx] [DecidableEq rv]
    (X : Matrix nx rx ℝ) (S_tilde : Matrix rx rv ℝ) (V : Matrix nv rv ℝ)
    (v : nv → ℝ) (M₀ J₀ : ℝ) (δS : Matrix rx rv ℝ) :
    IsMMCPPSOpt X S_tilde V v M₀ J₀ δS ↔
      IsQPPrimalOpt (2 • (1 : Matrix (rv × rx) (rv × rx) ℝ)) 0
        (mmcppsIneqMat X V v) (mmcppsIneqRhs X S_tilde V v M₀ J₀) (Matrix.vec δS) := by
  have hobj : ∀ z : rv × rx → ℝ,
      qpObj (2 • (1 : Matrix (rv × rx) (rv × rx) ℝ)) 0 z = ∑ ij : rv × rx, z ij ^ 2 := by
    intro z
    rw [qpObj_zero_grad, smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
    simp only [sq]; ring
  have hfeas_qp : ∀ z : rv × rx → ℝ,
      IsVectorizedMMCPPSFeasible X S_tilde V v M₀ J₀ z ↔
        IsQPFeasible (mmcppsIneqMat X V v) (mmcppsIneqRhs X S_tilde V v M₀ J₀) z := by
    intro z
    rw [IsVectorizedMMCPPSFeasible, isQPFeasible_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩ idx
      rcases idx with ij | u | u | u | u
      · have := neg_le_neg (h1 ij)
        simpa [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct, Finset.sum_neg_distrib] using this
      · cases u
        simpa [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct] using h2.le
      · cases u
        have h2' : -(kroneckerMassMat X V *ᵥ z) ((), ()) ≤
            -(M₀ - (kroneckerMassMat X V *ᵥ Matrix.vec S_tilde) ((), ())) :=
          neg_le_neg h2.ge
        simpa [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct, Finset.sum_neg_distrib] using h2'
      · cases u
        simpa [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct] using h3.le
      · cases u
        have h3' : -(kroneckerMomentumMat X V v *ᵥ z) ((), ()) ≤
            -(J₀ - (kroneckerMomentumMat X V v *ᵥ Matrix.vec S_tilde) ((), ())) :=
          neg_le_neg h3.ge
        simpa [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct, Finset.sum_neg_distrib] using h3'
    · intro h
      refine ⟨fun ij ↦ ?_, ?_, ?_⟩
      · have hij := h (Sum.inl ij)
        simp only [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib] at hij ⊢
        linarith
      · have hle := h (Sum.inr (Sum.inl ()))
        have hge := h (Sum.inr (Sum.inr (Sum.inl ())))
        simp only [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib] at hle hge ⊢
        linarith
      · have hle := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        have hge := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
        simp only [mmcppsIneqMat, mmcppsIneqRhs, mulVec, dotProduct, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib] at hle hge ⊢
        linarith
  rw [mmcpps_equiv_vectorizedQP, IsVectorizedMMCPPSOpt, isQPPrimalOpt_iff, hfeas_qp]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h z' hz'
    rw [hobj, hobj]
    exact h z' ((hfeas_qp z').mpr hz')
  · intro h z' hz'
    rw [← hobj, ← hobj]
    exact h z' ((hfeas_qp z').mp hz')

end KroneckerVectorization

/-! ### Algorithm 3 (`MMC-PP-S`) Structure-Preserving Invariant -/

section AlgorithmMMCPPS

/-- Step relation of Algorithm 3 (Section 4): at accepted rank $r_1$, given orthonormal factors
$\widetilde{\mathbf{X}}, \widetilde{\mathbf{V}}$ and feasible correction $\delta\mathbf{S}^{m+1}$
for Eq. (4.5), the updated state satisfies $\mathbf{X}^{m+1} = \widetilde{\mathbf{X}}$,
$\mathbf{V}^{m+1} = \widetilde{\mathbf{V}}$, and
$\mathbf{S}^{m+1} = \widetilde{\mathbf{S}}^{m+1} + \delta\mathbf{S}^{m+1}$. -/
@[nolint defsWithUnderscore]
def IsMMCPPSStep {nx nv r : Type*} [Fintype nx] [Fintype nv] [Fintype r]
    (X_tilde : Matrix nx r ℝ) (S_tilde : Matrix r r ℝ) (V_tilde : Matrix nv r ℝ)
    (v : nv → ℝ) (M₀ J₀ : ℝ)
    (X_next : Matrix nx r ℝ) (S_next : Matrix r r ℝ) (V_next : Matrix nv r ℝ) : Prop :=
  ∃ δS : Matrix r r ℝ,
    IsVectorizedMMCPPSFeasible X_tilde S_tilde V_tilde v M₀ J₀ (Matrix.vec δS) ∧
    X_next = X_tilde ∧
    V_next = V_tilde ∧
    S_next = S_tilde + δS

theorem isMMCPPSStep_iff {nx nv r : Type*} [Fintype nx] [Fintype nv] [Fintype r]
    {X_tilde : Matrix nx r ℝ} {S_tilde : Matrix r r ℝ} {V_tilde : Matrix nv r ℝ}
    {v : nv → ℝ} {M₀ J₀ : ℝ}
    {X_next : Matrix nx r ℝ} {S_next : Matrix r r ℝ} {V_next : Matrix nv r ℝ} :
    IsMMCPPSStep X_tilde S_tilde V_tilde v M₀ J₀ X_next S_next V_next ↔
      ∃ δS : Matrix r r ℝ,
        IsVectorizedMMCPPSFeasible X_tilde S_tilde V_tilde v M₀ J₀ (Matrix.vec δS) ∧
        X_next = X_tilde ∧
        V_next = V_tilde ∧
        S_next = S_tilde + δS := by
  exact Iff.rfl

/-- **Structure preservation of Algorithm 3 (Section 4)**: whenever Algorithm 3 succeeds at rank
$r_1$ from orthonormal factors $\widetilde{\mathbf{X}}, \widetilde{\mathbf{V}}$, the updated
low-rank state $(\mathbf{X}^{m+1}, \mathbf{S}^{m+1}, \mathbf{V}^{m+1})$ simultaneously preserves
column orthonormality, entrywise nonnegativity $\mathbf{F}^{m+1} \succeq \mathbf{0}$, discrete total
mass $\mathcal{M}_h = \mathcal{M}_{h,0}$, and discrete total momentum
$\mathcal{J}_h = \mathcal{J}_{h,0}$. -/
theorem mmcppsStep_preserves_positivity_mass_momentum {nx nv r : Type*}
    [Fintype nx] [Fintype nv] [Fintype r] [DecidableEq r]
    {X_tilde : Matrix nx r ℝ} {S_tilde : Matrix r r ℝ} {V_tilde : Matrix nv r ℝ}
    (hX_tilde : HasOrthonormalCols X_tilde) (hV_tilde : HasOrthonormalCols V_tilde)
    {v : nv → ℝ} {M₀ J₀ : ℝ}
    {X_next : Matrix nx r ℝ} {S_next : Matrix r r ℝ} {V_next : Matrix nv r ℝ}
    (hstep : IsMMCPPSStep X_tilde S_tilde V_tilde v M₀ J₀ X_next S_next V_next) :
    HasOrthonormalCols X_next ∧
      HasOrthonormalCols V_next ∧
      EntrywiseNonneg (lowRankMatrix X_next S_next V_next) ∧
      discreteMass (lowRankMatrix X_next S_next V_next) = M₀ ∧
      discreteMomentum v (lowRankMatrix X_next S_next V_next) = J₀ := by
  rcases hstep with ⟨δS, hvec, rfl, rfl, rfl⟩
  have hfeas : IsMMCPPSFeasible X_next S_tilde V_next v M₀ J₀ δS := by
    simp only [IsMMCPPSFeasible, IsVectorizedMMCPPSFeasible, entrywiseLe_iff, Matrix.neg_apply,
      kroneckerPositivityMat_mulVec_vec, kroneckerMassMat_mulVec_vec,
      kroneckerMomentumMat_mulVec_vec, Matrix.vec] at hvec ⊢
    refine ⟨fun i j ↦ ?_, hvec.2.1, hvec.2.2⟩
    linarith [hvec.1 (j, i)]
  obtain ⟨hpos, hmass, hmom⟩ := (isMMCPPSFeasible_iff X_next S_tilde V_next v M₀ J₀ δS).mp hfeas
  exact ⟨hX_tilde, hV_tilde, hpos, hmass, hmom⟩

end AlgorithmMMCPPS

end Papers.arxiv_2606_31662

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Csillag, Rodrigo Schuller, Pedro
   Dall'Antonia, Leonidas Guibas, Luiz Velho, Tiago Novello, "Functional Gradient Descent with
   Adaptive Representations", arXiv:2606.16926, https://arxiv.org/abs/2606.16926v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2606_16926.RKHSRegression

/-!
# Spectral Kernel Bounds and $L^\infty$ Functional Gradient Bridging

This module formalizes the spectral properties of the empirical kernel matrix, functional-gradient
bridging from a reproducing kernel Hilbert space $\mathcal{H}_K$ to the Banach space $L^\infty(X)$,
exact RKHS data interpolation, and the quantitative supremum-norm Polyak–Łojasiewicz suboptimality
bound from Daniel Csillag, Rodrigo Schuller, Pedro Dall'Antonia, Leonidas Guibas, Luiz Velho, and
Tiago Novello, *Functional Gradient Descent with Adaptive Representations* (`arXiv:2606.16926v1`),
under standard Lean axioms.

## Main declarations

* `empiricalKernelMatrix`, `isHermitian_empiricalKernelMatrix`,
  `quadraticForm_empiricalKernelMatrix_eq_norm_sq`, `posSemidef_empiricalKernelMatrix`: empirical
  kernel matrix $K_{ij} = K(X_i, X_j)$, symmetry, RKHS norm identity, and positive
  semidefiniteness.
* `minKernelEigenvalue`, `empiricalKernelMatrix_posDef_iff_minKernelEigenvalue_pos`,
  `rayleigh_le_empiricalKernelMatrix`, `minKernelEigenvalue_mul_norm_le_mulVec`: spectral bounds
  in terms of $\lambda_{\min}(K)$.
* `isExtendedFunctionalGradient_boundedRegLoss`, `isGradientCompatible_boundedRegLoss`,
  `descendsInBanach_boundedRegLoss`: verification of the extended gradient, gradient compatibility
  ($\beta = n \lambda_{\min}(K)^{-1}$), and Banach descent
  ($\alpha = \lambda_{\min}(K) / (n\kappa^2)$) conditions over $L^\infty(X)$.
* `exists_rkhs_eq_on_data_of_posDef`, `sInf_rkhs_boundedRegLoss_le_of_posDef`,
  `sInf_rkhs_boundedRegLoss_le_of_stronglyConvex`,
  `suboptimality_le_sq_norm_extendedRKHSRegGrad`: RKHS sample interpolation, global lower bound
  $L^\star \le L_{\mathrm{REG}}(f)$ on $L^\infty(X)$, and supremum-norm suboptimality inequality.

## Source correspondence

* Appendix A.1.2 (`main.tex:734–846`) of `main.tex` (`arXiv:2606.16926v1`):
  * Proposition 4.1 (`main.tex:430–436` and `main.tex:755–766`, supremum-norm suboptimality
    bound): `suboptimality_le_sq_norm_extendedRKHSRegGrad`.
  * Proposition A.2 (`main.tex:788–846`):
    `isExtendedFunctionalGradient_boundedRegLoss`, `isGradientCompatible_boundedRegLoss`,
    `descendsInBanach_boundedRegLoss`, `exists_rkhs_eq_on_data_of_posDef`,
    `sInf_rkhs_boundedRegLoss_le_of_posDef`, `sInf_rkhs_boundedRegLoss_le_of_stronglyConvex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace Matrix Set
open scoped Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_2606_16926

/-! ### Empirical kernel matrix, spectral bounds, and $L^\infty$ gradient bridging -/

section KernelBridging

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Empirical kernel matrix $K_{ij} = K(X_i, X_j)$ associated with samples `X_data : Fin n → X`. -/
def empiricalKernelMatrix {n : ℕ} (X_data : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ rkhsScalarKernel H (X_data i) (X_data j)

/-- Definitional unfolding of `empiricalKernelMatrix`. -/
theorem empiricalKernelMatrix_def {n : ℕ} (X_data : Fin n → X) :
    empiricalKernelMatrix H X_data =
      Matrix.of fun i j ↦ rkhsScalarKernel H (X_data i) (X_data j) := by rfl

@[simp, grind =]
theorem empiricalKernelMatrix_apply {n : ℕ} (X_data : Fin n → X) (i j : Fin n) :
    empiricalKernelMatrix H X_data i j = rkhsScalarKernel H (X_data i) (X_data j) := by rfl

/-- Symmetry (`IsHermitian`) of `empiricalKernelMatrix H X_data`. -/
theorem isHermitian_empiricalKernelMatrix {n : ℕ} (X_data : Fin n → X) :
    (empiricalKernelMatrix H X_data).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, empiricalKernelMatrix_apply]
  exact rkhsScalarKernel_symm (X_data j) (X_data i)

/-- Quadratic form identity connecting `empiricalKernelMatrix` to the RKHS norm of a linear
combination of kernel functions. -/
theorem quadraticForm_empiricalKernelMatrix_eq_norm_sq {n : ℕ} (X_data : Fin n → X)
    (c : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, c i * empiricalKernelMatrix H X_data i j * c j =
      ‖∑ i : Fin n, c i • RKHS.kerFun H (X_data i) 1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_kerFun_one, kerFun_one_apply,
    empiricalKernelMatrix_apply]
  ring

/-- Positive semidefiniteness of `empiricalKernelMatrix H X_data`. -/
theorem posSemidef_empiricalKernelMatrix {n : ℕ} (X_data : Fin n → X) :
    (empiricalKernelMatrix H X_data).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_empiricalKernelMatrix H X_data) fun c ↦ ?_
  have hQuad :
      star c ⬝ᵥ (empiricalKernelMatrix H X_data *ᵥ c) =
        ∑ i : Fin n, ∑ j : Fin n, c i * empiricalKernelMatrix H X_data i j * c j := by
    simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hQuad, quadraticForm_empiricalKernelMatrix_eq_norm_sq]
  exact sq_nonneg _

/-- Minimum eigenvalue $\lambda_{\min}(K)$ of the empirical kernel matrix for `0 < n`. -/
def minKernelEigenvalue {n : ℕ} (hn : 0 < n) (X_data : Fin n → X) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (isHermitian_empiricalKernelMatrix H X_data).eigenvalues

/-- Definitional unfolding of `minKernelEigenvalue`. -/
theorem minKernelEigenvalue_def {n : ℕ} (hn : 0 < n) (X_data : Fin n → X) :
    minKernelEigenvalue H hn X_data =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (isHermitian_empiricalKernelMatrix H X_data).eigenvalues := by rfl

/-- `minKernelEigenvalue` is bounded above by every eigenvalue of `empiricalKernelMatrix`. -/
theorem minKernelEigenvalue_le_eigenvalues {n : ℕ} (hn : 0 < n) (X_data : Fin n → X)
    (i : Fin n) :
    minKernelEigenvalue H hn X_data ≤
      (isHermitian_empiricalKernelMatrix H X_data).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Nonnegativity $0 \le \lambda_{\min}(K)$ from positive semidefiniteness. -/
theorem minKernelEigenvalue_nonneg {n : ℕ} (hn : 0 < n) (X_data : Fin n → X) :
    0 ≤ minKernelEigenvalue H hn X_data := by
  rw [minKernelEigenvalue_def]
  exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦
    (posSemidef_empiricalKernelMatrix H X_data).eigenvalues_nonneg i

/-- Positive definiteness of `empiricalKernelMatrix` holds iff `0 < minKernelEigenvalue`. -/
theorem empiricalKernelMatrix_posDef_iff_minKernelEigenvalue_pos {n : ℕ} (hn : 0 < n)
    (X_data : Fin n → X) :
    (empiricalKernelMatrix H X_data).PosDef ↔ 0 < minKernelEigenvalue H hn X_data := by
  rw [(isHermitian_empiricalKernelMatrix H X_data).posDef_iff_eigenvalues_pos,
    minKernelEigenvalue_def, Finset.lt_inf'_iff]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩

private theorem spectral_mulVec_eigendecomp {n : ℕ} (X_data : Fin n → X) (c : Fin n → ℝ) :
    let hHerm := isHermitian_empiricalKernelMatrix H X_data
    let b := hHerm.eigenvectorBasis
    let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm c
    v = ∑ j : Fin n, b.repr v j • b j ∧
      (WithLp.equiv 2 (Fin n → ℝ)).symm (empiricalKernelMatrix H X_data *ᵥ c) =
        ∑ j : Fin n, (b.repr v j * hHerm.eigenvalues j) • b j ∧
      ∑ i : Fin n, c i ^ 2 = ∑ j : Fin n, (b.repr v j) ^ 2 := by
  intro hHerm b v
  have hv_sum : v = ∑ j : Fin n, b.repr v j • b j := (b.sum_repr v).symm
  have hKv : (WithLp.equiv 2 (Fin n → ℝ)).symm (empiricalKernelMatrix H X_data *ᵥ c) =
      ∑ j : Fin n, (b.repr v j * hHerm.eigenvalues j) • b j := by
    have hMul : empiricalKernelMatrix H X_data *ᵥ c =
        ∑ j : Fin n, b.repr v j • (empiricalKernelMatrix H X_data *ᵥ ⇑(b j)) := by
      have hc : c = ∑ j : Fin n, b.repr v j • ⇑(b j) := by
        simpa [v] using congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ ⇑w) hv_sum
      conv_lhs => rw [hc]
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_smul]
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    simp only [Equiv.apply_symm_apply]
    rw [hMul]
    simp only [b, hHerm.mulVec_eigenvectorBasis]
    ext i
    simp [smul_smul, mul_comm]
  have hNorm_v : ∑ i : Fin n, c i ^ 2 = ∑ j : Fin n, (b.repr v j) ^ 2 := by
    have h1 : ‖v‖ ^ 2 = ∑ i : Fin n, c i ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have h2 : ‖v‖ ^ 2 = ∑ j : Fin n, (b.repr v j) ^ 2 := by
      rw [← (b.repr).norm_map v, EuclideanSpace.real_norm_sq_eq]
    exact h1.symm.trans h2
  exact ⟨hv_sum, hKv, hNorm_v⟩

/-- Rayleigh-quotient lower bound $\lambda_{\min}(K) \lVert c \rVert_2^2 \le c^\top K c$. -/
theorem rayleigh_le_empiricalKernelMatrix {n : ℕ} (hn : 0 < n) (X_data : Fin n → X)
    (c : Fin n → ℝ) :
    minKernelEigenvalue H hn X_data * ∑ i : Fin n, c i ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, c i * empiricalKernelMatrix H X_data i j * c j := by
  obtain ⟨hv_sum, hKv, hNorm_v⟩ := spectral_mulVec_eigendecomp H X_data c
  let hHerm := isHermitian_empiricalKernelMatrix H X_data
  let b := hHerm.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm c
  let d : Fin n → ℝ := fun j ↦ b.repr v j
  have hv : v = ∑ j : Fin n, d j • b j := hv_sum
  have hKv' : (WithLp.equiv 2 (Fin n → ℝ)).symm (empiricalKernelMatrix H X_data *ᵥ c) =
      ∑ j : Fin n, (d j * hHerm.eigenvalues j) • b j := hKv
  have hQuad_eq :
      ∑ i : Fin n, ∑ j : Fin n, c i * empiricalKernelMatrix H X_data i j * c j =
        ∑ j : Fin n, hHerm.eigenvalues j * d j ^ 2 := by
    have hDot : ∑ i : Fin n, ∑ j : Fin n, c i * empiricalKernelMatrix H X_data i j * c j =
        ⟪v, (WithLp.equiv 2 (Fin n → ℝ)).symm (empiricalKernelMatrix H X_data *ᵥ c)⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v, RCLike.inner_apply, conj_trivial, mulVec, dotProduct,
        WithLp.equiv_symm_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hDot, hv, hKv', sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]; ring
    · intro k _ hkj
      rw [real_inner_smul_left, real_inner_smul_right,
        b.orthonormal.2 hkj.symm, mul_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hNorm_d : ∑ i : Fin n, c i ^ 2 = ∑ j : Fin n, d j ^ 2 := hNorm_v
  rw [hQuad_eq, hNorm_d, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minKernelEigenvalue_le_eigenvalues H hn X_data j) (sq_nonneg _)

/-- Inverse-norm spectral inequality
$\lambda_{\min}(K) \lVert c \rVert_2 \le \lVert K c \rVert_2$. -/
theorem minKernelEigenvalue_mul_norm_le_mulVec {n : ℕ} (hn : 0 < n) (X_data : Fin n → X)
    (c : Fin n → ℝ) :
    minKernelEigenvalue H hn X_data * √(∑ i : Fin n, c i ^ 2) ≤
      √(∑ i : Fin n, (∑ j : Fin n, empiricalKernelMatrix H X_data i j * c j) ^ 2) := by
  obtain ⟨_, hKv, hNorm_v⟩ := spectral_mulVec_eigendecomp H X_data c
  set hHerm := isHermitian_empiricalKernelMatrix H X_data
  set b := hHerm.eigenvectorBasis
  set v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm c
  have hNorm_Kv :
      ∑ i : Fin n, (∑ j : Fin n, empiricalKernelMatrix H X_data i j * c j) ^ 2 =
        ∑ j : Fin n, (b.repr v j * hHerm.eigenvalues j) ^ 2 := by
    have h1 :
        ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (empiricalKernelMatrix H X_data *ᵥ c)‖ ^ 2 =
          ∑ i : Fin n, (∑ j : Fin n, empiricalKernelMatrix H X_data i j * c j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have h2 :
        ‖∑ j : Fin n, (b.repr v j * hHerm.eigenvalues j) • b j‖ ^ 2 =
          ∑ j : Fin n, (b.repr v j * hHerm.eigenvalues j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 j, one_pow, mul_one, sq]
      · intro k _ hkj
        rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hkj.symm,
          mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← h1, hKv, h2]
  have hlamNonneg : 0 ≤ minKernelEigenvalue H hn X_data :=
    minKernelEigenvalue_nonneg H hn X_data
  have hSq : (minKernelEigenvalue H hn X_data) ^ 2 * ∑ i : Fin n, c i ^ 2 ≤
      ∑ i : Fin n, (∑ j : Fin n, empiricalKernelMatrix H X_data i j * c j) ^ 2 := by
    rw [hNorm_v, hNorm_Kv, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_pow]
    have hE : (minKernelEigenvalue H hn X_data) ^ 2 ≤ (hHerm.eigenvalues j) ^ 2 :=
      pow_le_pow_left₀ hlamNonneg (minKernelEigenvalue_le_eigenvalues H hn X_data j) 2
    linarith [mul_le_mul_of_nonneg_right hE (sq_nonneg (b.repr v j))]
  have hSqrt := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlamNonneg] at hSqrt

variable {H}

/-- Automatic positivity $0 < \kappa$ of a uniform kernel bound whenever `0 < n` and
`empiricalKernelMatrix` is positive definite. -/
theorem kernel_bound_pos_of_posDef {n : ℕ} (hn : 0 < n) {X_data : Fin n → X}
    (hPD : (empiricalKernelMatrix H X_data).PosDef) {κ : ℝ}
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    0 < κ := by
  have hDiag : 0 < empiricalKernelMatrix H X_data ⟨0, hn⟩ ⟨0, hn⟩ := hPD.diag_pos
  rw [empiricalKernelMatrix_apply] at hDiag
  exact lt_of_lt_of_le hDiag ((le_abs_self _).trans (hκ (X_data ⟨0, hn⟩) (X_data ⟨0, hn⟩)))

/-- Extended functional gradient condition for empirical RKHS regression along
`rkhsToBoundedFun H hκ`. -/
theorem isExtendedFunctionalGradient_boundedRegLoss {n : ℕ} (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    IsExtendedFunctionalGradient (rkhsToBoundedFun H hκ)
      (rkhsRegLoss X_data Y_data ℓ) (boundedRegLoss X_data Y_data ℓ)
      (extendedRKHSRegGrad H X_data Y_data ℓ hκ) := by
  rw [isExtendedFunctionalGradient_iff]
  refine ⟨differentiable_boundedRegLoss X_data Y_data ℓ hDiff,
    fun f ↦ boundedRegLoss_rkhsToBoundedFun X_data Y_data ℓ hκ f, fun f ↦ ?_⟩
  refine lp.ext (funext fun x ↦ ?_)
  change extendedRKHSRegGrad H X_data Y_data ℓ hκ (rkhsToBoundedFun H hκ f) x =
      rkhsToBoundedFun H hκ (gradient (rkhsRegLoss X_data Y_data ℓ) f) x
  rw [extendedRKHSRegGrad_apply, rkhsToBoundedFun_apply]
  simp only [rkhsToBoundedFun_apply]
  rw [gradient_rkhsRegLoss_apply X_data Y_data ℓ hDiff f x]

private theorem norm_derivVec_le_norm_extendedGrad {n : ℕ} (hn : 0 < n) (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {κ : ℝ}
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) (f : BoundedFun X) :
    minKernelEigenvalue H hn X_data *
        √(∑ i : Fin n, (deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))) ^ 2) ≤
      √(n : ℝ) * (n : ℝ) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : Fin n → ℝ := fun i ↦ deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))
  have hSpec := minKernelEigenvalue_mul_norm_le_mulVec H hn X_data c
  have hEntry : ∀ i : Fin n,
      ∑ j : Fin n, empiricalKernelMatrix H X_data i j * c j =
        (n : ℝ) * extendedRKHSRegGrad H X_data Y_data ℓ hκ f (X_data i) := by
    intro i
    rw [extendedRKHSRegGrad_apply]
    have hMul : (n : ℝ) * ((1 / (n : ℝ)) * ∑ j : Fin n,
        c j * rkhsScalarKernel H (X_data j) (X_data i)) =
        ∑ j : Fin n, c j * rkhsScalarKernel H (X_data j) (X_data i) := by
      field_simp [hn_pos.ne']
    rw [hMul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [empiricalKernelMatrix_apply, rkhsScalarKernel_symm (X_data i), mul_comm]
  have hSumSq :
      ∑ i : Fin n, (∑ j : Fin n, empiricalKernelMatrix H X_data i j * c j) ^ 2 ≤
        (n : ℝ) * ((n : ℝ) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖) ^ 2 := by
    calc
      ∑ i : Fin n, (∑ j : Fin n, empiricalKernelMatrix H X_data i j * c j) ^ 2
        = ∑ i : Fin n,
            ((n : ℝ) * extendedRKHSRegGrad H X_data Y_data ℓ hκ f (X_data i)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hEntry i]
      _ ≤ ∑ i : Fin n, ((n : ℝ) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs]
            have hAbs : |extendedRKHSRegGrad H X_data Y_data ℓ hκ f (X_data i)| ≤
                ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ := by
              simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero
                (extendedRKHSRegGrad H X_data Y_data ℓ hκ f) (X_data i)
            exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      _ = (n : ℝ) * ((n : ℝ) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hSqrt := Real.sqrt_le_sqrt hSumSq
  rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq (by positivity)] at hSqrt
  exact hSpec.trans (hSqrt.trans_eq (by ring))

/-- Gradient compatibility over $L^\infty(X)$ with constant $\beta = n \lambda_{\min}(K)^{-1}$
whenever the empirical kernel matrix is positive definite and $n > 0$. -/
theorem isGradientCompatible_boundedRegLoss {n : ℕ} (hn : 0 < n) {X_data : Fin n → X}
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) (hPD : (empiricalKernelMatrix H X_data).PosDef)
    (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    IsGradientCompatible (boundedRegLoss X_data Y_data ℓ)
      (extendedRKHSRegGrad H X_data Y_data ℓ hκ)
      ((n : ℝ) * (minKernelEigenvalue H hn X_data)⁻¹) := by
  set lamMin := minKernelEigenvalue H hn X_data
  have hlamPos : 0 < lamMin :=
    (empiricalKernelMatrix_posDef_iff_minKernelEigenvalue_pos H hn X_data).mp hPD
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [isGradientCompatible_iff]
  refine ⟨differentiable_boundedRegLoss X_data Y_data ℓ hDiff, mul_pos hn_pos (inv_pos.mpr hlamPos),
    fun f ↦ ?_⟩
  let c : Fin n → ℝ := fun i ↦ deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))
  have hOp : ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, |c i| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [fderiv_boundedRegLoss_apply X_data Y_data ℓ hDiff f h, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity)]
    calc
      (1 / (n : ℝ)) * |∑ i : Fin n, c i * h (X_data i)|
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |c i * h (X_data i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |c i| * ‖h‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using
              lp.norm_apply_le_norm ENNReal.top_ne_zero h (X_data i))
            (abs_nonneg _)
      _ = ((1 / (n : ℝ)) * ∑ i : Fin n, |c i|) * ‖h‖ := by
          rw [← Finset.sum_mul]; ring
  have hCS : ∑ i : Fin n, |c i| ≤ √(n : ℝ) * √(∑ i : Fin n, c i ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |c i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sq_abs] at h1
    rw [← Real.sqrt_mul hn_pos.le]
    exact Real.le_sqrt_of_sq_le h1
  have hSpec := norm_derivVec_le_norm_extendedGrad hn X_data Y_data ℓ hκ f
  have hNorm_c : √(∑ i : Fin n, c i ^ 2) ≤
      lamMin⁻¹ * (√(n : ℝ) * (n : ℝ) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖) :=
    (le_inv_mul_iff₀ hlamPos).mpr hSpec
  calc
    ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |c i| := hOp
    _ ≤ (1 / (n : ℝ)) * (√(n : ℝ) * √(∑ i : Fin n, c i ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ (1 / (n : ℝ)) * (√(n : ℝ) *
          (lamMin⁻¹ * (√(n : ℝ) * (n : ℝ) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖))) := by
        gcongr
    _ = ((n : ℝ) * lamMin⁻¹) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ := by
        have hSqN : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          (1 / (n : ℝ)) * (√(n : ℝ) * (lamMin⁻¹ * (√(n : ℝ) * (n : ℝ) *
              ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖)))
            = (1 / (n : ℝ)) * ((√(n : ℝ) * √(n : ℝ)) * (n : ℝ) * lamMin⁻¹ *
                ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖) := by ring
          _ = ((n : ℝ) * lamMin⁻¹) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ := by
              rw [hSqN]; field_simp [hn_pos.ne']

/-- Banach descent over $L^\infty(X)$ with constant
$\alpha = \lambda_{\min}(K) / (n \kappa^2)$ whenever the empirical kernel matrix is positive
definite, the kernel is bounded by $\kappa$, and $n > 0$. -/
theorem descendsInBanach_boundedRegLoss {n : ℕ} (hn : 0 < n) {X_data : Fin n → X}
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) (hPD : (empiricalKernelMatrix H X_data).PosDef)
    (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    DescendsInBanach (boundedRegLoss X_data Y_data ℓ)
      (extendedRKHSRegGrad H X_data Y_data ℓ hκ)
      (minKernelEigenvalue H hn X_data / ((n : ℝ) * κ ^ 2)) := by
  set lamMin := minKernelEigenvalue H hn X_data
  have hlamPos : 0 < lamMin :=
    (empiricalKernelMatrix_posDef_iff_minKernelEigenvalue_pos H hn X_data).mp hPD
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hκ_pos : 0 < κ := kernel_bound_pos_of_posDef hn hPD hκ
  rw [descendsInBanach_iff]
  refine ⟨differentiable_boundedRegLoss X_data Y_data ℓ hDiff, div_pos hlamPos (by positivity),
    fun f ↦ ?_⟩
  let g := extendedRKHSRegGrad H X_data Y_data ℓ hκ f
  let c : Fin n → ℝ := fun i ↦ deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))
  have hNorm_g : ‖g‖ ≤ (κ / (n : ℝ)) * ∑ i : Fin n, |c i| := by
    refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
    rw [Real.norm_eq_abs]
    change |extendedRKHSRegGrad H X_data Y_data ℓ hκ f x| ≤ _
    rw [extendedRKHSRegGrad_apply, abs_mul, abs_of_nonneg (by positivity)]
    calc
      (1 / (n : ℝ)) * |∑ i : Fin n, c i * rkhsScalarKernel H (X_data i) x|
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |c i * rkhsScalarKernel H (X_data i) x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |c i| * κ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hκ (X_data i) x) (abs_nonneg _)
      _ = (κ / (n : ℝ)) * ∑ i : Fin n, |c i| := by
          rw [← Finset.sum_mul]; ring
  have hSum_abs_sq : (∑ i : Fin n, |c i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, c i ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |c i|)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sq_abs] using h1
  have hNorm_g_sq : ‖g‖ ^ 2 ≤ (κ ^ 2 / (n : ℝ)) * ∑ i : Fin n, c i ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg g) hNorm_g 2
    rw [mul_pow, div_pow] at h1
    have h2 : (κ ^ 2 / (n : ℝ) ^ 2) * (∑ i : Fin n, |c i|) ^ 2 ≤
        (κ ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) * ∑ i : Fin n, c i ^ 2) :=
      mul_le_mul_of_nonneg_left hSum_abs_sq (by positivity)
    exact h1.trans (h2.trans_eq (by field_simp [hn_pos.ne']))
  have hFderiv_eq : fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f g =
      (1 / (n : ℝ) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n, c i * empiricalKernelMatrix H X_data i j * c j := by
    rw [fderiv_boundedRegLoss_apply X_data Y_data ℓ hDiff f g, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg_i : g (X_data i) = (1 / (n : ℝ)) * ∑ j : Fin n,
        c j * rkhsScalarKernel H (X_data j) (X_data i) :=
      extendedRKHSRegGrad_apply X_data Y_data ℓ hκ f (X_data i)
    rw [hg_i, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [empiricalKernelMatrix_apply, rkhsScalarKernel_symm (X_data i)]
    dsimp only [c]
    ring
  have hRay := rayleigh_le_empiricalKernelMatrix H hn X_data c
  calc
    (lamMin / ((n : ℝ) * κ ^ 2)) * ‖g‖ ^ 2
      ≤ (lamMin / ((n : ℝ) * κ ^ 2)) * ((κ ^ 2 / (n : ℝ)) * ∑ i : Fin n, c i ^ 2) :=
        mul_le_mul_of_nonneg_left hNorm_g_sq (by positivity)
    _ = (1 / (n : ℝ) ^ 2) * (lamMin * ∑ i : Fin n, c i ^ 2) := by
        field_simp [hn_pos.ne', hκ_pos.ne']
    _ ≤ (1 / (n : ℝ) ^ 2) *
          ∑ i : Fin n, ∑ j : Fin n, c i * empiricalKernelMatrix H X_data i j * c j :=
        mul_le_mul_of_nonneg_left hRay (by positivity)
    _ = fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f g := hFderiv_eq.symm

/-- Exact data-interpolation property: when `empiricalKernelMatrix H X_data` is positive definite,
every finite target vector `y : Fin n → ℝ` is matched on `X_data` by some `g : H`. -/
theorem exists_rkhs_eq_on_data_of_posDef {n : ℕ} {X_data : Fin n → X}
    (hPD : (empiricalKernelMatrix H X_data).PosDef) (y : Fin n → ℝ) :
    ∃ g : H, ∀ i : Fin n, g (X_data i) = y i := by
  have _ := hPD.isUnit.invertible
  let c : Fin n → ℝ := (empiricalKernelMatrix H X_data)⁻¹ *ᵥ y
  refine ⟨∑ j : Fin n, c j • RKHS.kerFun H (X_data j) 1, fun i ↦ ?_⟩
  have hEv :
      RKHS.eval H (X_data i) (∑ j : Fin n, c j • RKHS.kerFun H (X_data j) 1) =
        (empiricalKernelMatrix H X_data *ᵥ c) i := by
    simp only [map_sum, map_smul, smul_eq_mul, RKHS.eval_apply, kerFun_one_apply, mulVec,
      dotProduct, empiricalKernelMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rkhsScalarKernel_symm (X_data j), mul_comm]
  have hMul : empiricalKernelMatrix H X_data *ᵥ c = y := by
    dsimp only [c]
    rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
  simpa only [RKHS.eval_apply, hMul] using hEv

/-- Lower bound $L^\star \le L_{\mathrm{REG}}(f)$ for every $f \in L^\infty(X)$ when the empirical
kernel matrix is positive definite and the RKHS objective is bounded below. -/
theorem sInf_rkhs_boundedRegLoss_le_of_posDef {n : ℕ} {X_data : Fin n → X}
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) (hPD : (empiricalKernelMatrix H X_data).PosDef)
    {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ)
    (hBdd : BddBelow (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)))
    (f : BoundedFun X) :
    sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) ≤
      boundedRegLoss X_data Y_data ℓ f := by
  obtain ⟨g, hg⟩ := exists_rkhs_eq_on_data_of_posDef hPD (fun i ↦ f (X_data i))
  have hEq : boundedRegLoss X_data Y_data ℓ (rkhsToBoundedFun H hκ g) =
      boundedRegLoss X_data Y_data ℓ f := by
    simp only [boundedRegLoss_apply, rkhsToBoundedFun_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg i]
  rw [← hEq]
  exact csInf_le hBdd ⟨g, rfl⟩

/-- Lower bound $L^\star \le L_{\mathrm{REG}}(f)$ for every $f \in L^\infty(X)$ under positive
definiteness of `empiricalKernelMatrix` and strong convexity of the pointwise loss. -/
theorem sInf_rkhs_boundedRegLoss_le_of_stronglyConvex {n : ℕ} (hn : 0 < n) {X_data : Fin n → X}
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {μ κ : ℝ}
    (hPD : (empiricalKernelMatrix H X_data).PosDef)
    (hSC : ∀ i : Fin n, IsStronglyConvex1D (fun u ↦ ℓ u (Y_data i)) μ)
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) (f : BoundedFun X) :
    sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) ≤
      boundedRegLoss X_data Y_data ℓ f :=
  sInf_rkhs_boundedRegLoss_le_of_posDef Y_data ℓ hPD hκ
    (isPolyakLojasiewicz_iff.mp
      (isPolyakLojasiewicz_boundedRegLoss hn X_data Y_data ℓ hSC hκ)).2.2.2.1 f

/-- Quantitative supremum-norm Polyak–Łojasiewicz suboptimality bound
$L_{\mathrm{REG}}(f) - L^\star \le \frac{n^2}{2 \mu \lambda_{\min}(K)^2}
\lVert \overline{\nabla L_{\mathrm{REG}}}(f) \rVert_{L^\infty}^2$. -/
theorem suboptimality_le_sq_norm_extendedRKHSRegGrad {n : ℕ} (hn : 0 < n) {X_data : Fin n → X}
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {μ κ : ℝ}
    (hPD : (empiricalKernelMatrix H X_data).PosDef)
    (hSC : ∀ i : Fin n, IsStronglyConvex1D (fun u ↦ ℓ u (Y_data i)) μ)
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) (f : BoundedFun X) :
    boundedRegLoss X_data Y_data ℓ f -
        sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) ≤
      ((n : ℝ) ^ 2 / (2 * μ * (minKernelEigenvalue H hn X_data) ^ 2)) *
        ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ ^ 2 := by
  set lamMin := minKernelEigenvalue H hn X_data
  have hlamPos : 0 < lamMin :=
    (empiricalKernelMatrix_posDef_iff_minKernelEigenvalue_pos H hn X_data).mp hPD
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμ_pos : 0 < μ := (isStronglyConvex1D_iff.mp (hSC ⟨0, hn⟩)).1
  let c : Fin n → ℝ := fun i ↦ deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))
  have hSub_g : ∀ g : H,
      boundedRegLoss X_data Y_data ℓ f -
          boundedRegLoss X_data Y_data ℓ (rkhsToBoundedFun H hκ g) ≤
        (1 / (2 * μ * (n : ℝ))) * ∑ i : Fin n, c i ^ 2 := by
    intro g
    rw [boundedRegLoss_apply, boundedRegLoss_apply]
    simp_rw [rkhsToBoundedFun_apply]
    have hTerm : ∀ i : Fin n,
        ℓ (f (X_data i)) (Y_data i) - ℓ (g (X_data i)) (Y_data i) ≤
          (1 / (2 * μ)) * c i ^ 2 := fun i ↦
      strongConvex1D_sub_le (hSC i) (g (X_data i)) (f (X_data i))
    have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hTerm i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hSum
    have hMul := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 1 / (n : ℝ))
    calc
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) -
          (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (g (X_data i)) (Y_data i)
        = (1 / (n : ℝ)) * (∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) -
            ∑ i : Fin n, ℓ (g (X_data i)) (Y_data i)) := by ring
      _ ≤ (1 / (n : ℝ)) * ((1 / (2 * μ)) * ∑ i : Fin n, c i ^ 2) := hMul
      _ = (1 / (2 * μ * (n : ℝ))) * ∑ i : Fin n, c i ^ 2 := by ring
  have hSub_inf :
      boundedRegLoss X_data Y_data ℓ f -
          sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) ≤
        (1 / (2 * μ * (n : ℝ))) * ∑ i : Fin n, c i ^ 2 := by
    have hLe : boundedRegLoss X_data Y_data ℓ f - (1 / (2 * μ * (n : ℝ))) * ∑ i : Fin n, c i ^ 2 ≤
        sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) := by
      refine le_csInf ⟨_, ⟨(0 : H), rfl⟩⟩ ?_
      rintro _ ⟨g, rfl⟩
      simp only [Function.comp_apply]
      linarith [hSub_g g]
    linarith
  have hSpec := norm_derivVec_le_norm_extendedGrad hn X_data Y_data ℓ hκ f
  have hSpecSq := pow_le_pow_left₀
    (mul_nonneg hlamPos.le (Real.sqrt_nonneg _)) hSpec 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt hn_pos.le] at hSpecSq
  have hC_sq : ∑ i : Fin n, c i ^ 2 ≤
      ((n : ℝ) ^ 3 / lamMin ^ 2) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hSpecSq (by positivity : 0 ≤ (lamMin ^ 2)⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hlamPos).ne', one_mul] at h1
    exact h1.trans_eq (by ring)
  calc
    boundedRegLoss X_data Y_data ℓ f -
        sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ))
      ≤ (1 / (2 * μ * (n : ℝ))) * ∑ i : Fin n, c i ^ 2 := hSub_inf
    _ ≤ (1 / (2 * μ * (n : ℝ))) *
          (((n : ℝ) ^ 3 / lamMin ^ 2) * ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hC_sq (by positivity)
    _ = ((n : ℝ) ^ 2 / (2 * μ * lamMin ^ 2)) *
          ‖extendedRKHSRegGrad H X_data Y_data ℓ hκ f‖ ^ 2 := by
        field_simp [hn_pos.ne', hμ_pos.ne', hlamPos.ne']

end KernelBridging

end Papers.arxiv_2606_16926

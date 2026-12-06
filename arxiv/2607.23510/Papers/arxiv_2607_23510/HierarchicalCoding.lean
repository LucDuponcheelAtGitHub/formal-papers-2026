module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dick Maryopi, "Lossless Address Coding for
Quantum Networks", arXiv:2607.23510 (v1), https://arxiv.org/abs/2607.23510. Original paper
copyright (c) 2026 Dick Maryopi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
import Mathlib.Analysis.InnerProductSpace.Trace
/-!
# Hierarchical Quantum Address Encoders, Adjoint Decoders, and Spectral Source Coding

This module formalizes the hierarchical quantum address coding theory, coherent adjoint decoding,
unique decodability without classical side channels, spectral source-ensemble probability extraction
for prefix-free address coding, zero-extended form (ZEF) encoder factorization, recovery fidelity,
and operator-norm isometry error from Sections IV-B, IV-C, V, and VI of Dick Maryopi,
*Lossless Address Coding for Quantum Networks* (`arXiv:2607.23510v1`).

## Main declarations

- `Papers.arxiv_2607_23510.ketBraProj`, `Papers.arxiv_2607_23510.PrefixSuffixSpace`,
  `Papers.arxiv_2607_23510.tensorState`, `Papers.arxiv_2607_23510.tensorLinearMap`:
  rank-one ket-bra projector $|\kappa\rangle\langle\kappa|$, prefix-suffix product Hilbert space
  $\mathcal{A}_{\mathrm{e}} \otimes \mathcal{A}_{\mathrm{s}}$, pure tensor states
  $|\kappa\rangle \otimes |\sigma\rangle$ with multiplicative inner product and norm, and
  tensor-product linear operators $A \otimes B$ with adjoint and composition functoriality.
- `Papers.arxiv_2607_23510.localClusterEncoder`, `Papers.arxiv_2607_23510.localClusterDecoder`,
  `Papers.arxiv_2607_23510.localProjEncoder`, `Papers.arxiv_2607_23510.localProjDecoder`:
  cluster-level hierarchical state-embedding encoder
  $\widehat{C}_j(|v\rangle) = |\kappa_j\rangle \otimes S_j|v\rangle$, its adjoint decoder
  $\widehat{D}_j = \widehat{C}_j^\dagger$, and the prefix-projector tensor operators
  $\widehat{C}_j^{\mathrm{proj}} = |\kappa_j\rangle\langle\kappa_j| \otimes S_j$ and
  $\widehat{D}_j^{\mathrm{proj}} = |\kappa_j\rangle\langle\kappa_j| \otimes S_j^\dagger$ satisfying
  $\widehat{D}_j^{\mathrm{proj}} \circ \widehat{C}_j^{\mathrm{proj}} =
  |\kappa_j\rangle\langle\kappa_j| \otimes I_{\mathcal{V}_j}$ and
  $\widehat{D}_j \circ \widehat{C}_j = I_{\mathcal{V}_j}$.
- `Papers.arxiv_2607_23510.directSumOp`, `Papers.arxiv_2607_23510.hierarchicalDirectSumEncoder`,
  `Papers.arxiv_2607_23510.hierarchicalDirectSumDecoder`,
  `Papers.arxiv_2607_23510.hierarchicalCombinedEncoder`,
  `Papers.arxiv_2607_23510.hierarchicalCombinedDecoder`:
  orthogonal direct-sum operator $\bigoplus_j T_j$ on `PiLp 2`, the block-diagonal global
  hierarchical encoder $\widehat{C} = \bigoplus_j \widehat{C}_j$ and adjoint decoder
  $\widehat{D} = \bigoplus_j \widehat{D}_j = \widehat{C}^\dagger$ satisfying
  $\widehat{D} \circ \widehat{C} = I_{\mathcal{V}}$, and the combined-space hierarchical encoder
  $\sum_j \widehat{C}_j$ into a shared prefix-suffix space whose images lie in mutually orthogonal
  cluster address subspaces $\widehat{\mathcal{A}}_j \perp \widehat{\mathcal{A}}_{j'}$ for
  orthonormal cluster prefixes $\{\kappa_j\}$.
- `Papers.arxiv_2607_23510.sourceEnsembleDensity`, `Papers.arxiv_2607_23510.canonicalEigenProb`,
  `Papers.arxiv_2607_23510.canonicalEigenPMF`, `Papers.arxiv_2607_23510.basisCodeIsometry`,
  `Papers.arxiv_2607_23510.exists_prefixFree_spectralAddressCode`:
  local and ESP source ensemble density matrices $\rho = \sum_v p(v)|v\rangle\langle v|$,
  canonical spectral probabilities $p(\omega_k) = \langle \omega_k, \rho\omega_k \rangle = \mu_k$
  forming a probability distribution over any orthonormal eigenbasis of $\rho$, the induced
  basis-to-codeword encoding isometries $K = \sum_k |h(\omega_k)\rangle\langle\omega_k|$ and
  $S_j = \sum_k |h_j(\varphi_{j,k})\rangle\langle\varphi_{j,k}|$, and existence of Shannon-bounded
  prefix-free spectral address codes.
- `Papers.arxiv_2607_23510.zefEncoder`, `Papers.arxiv_2607_23510.recoveryFidelity`,
  `Papers.arxiv_2607_23510.isometryErrorOp`, `Papers.arxiv_2607_23510.isometryError`:
  zero-extended form (ZEF) factorization $S_1 = P\Gamma_1\Phi_1^\dagger$, state recovery fidelity
  $F(v) = |\langle v, \widehat{C}^\dagger\widehat{C}v \rangle|^2$, and operator-norm isometry error
  $\epsilon_{\mathrm{iso}}(X) = \|X^\dagger X - I\|_2$.

## Source correspondence

In `mainDoc.tex`:
- Section IV-B (Equations (20), (22), (26), Proposition 1):
  `ketBraProj`, `ketBraProj_def`, `ketBraProj_apply`, `ketBraProj_eq_rankOne`,
  `ketBraProj_apply_self`, `isSymmetric_ketBraProj`, `isPositive_ketBraProj`,
  `ketBraProj_comp_ketBraProj`, `ketBraProj_comp_ketBraProj_self`,
  `ketBraProj_comp_ketBraProj_of_inner_eq_zero`, `isStarProjection_ketBraProj`,
  `PrefixSuffixSpace`, `tensorState`, `tensorState_def`, `tensorState_apply`,
  `inner_tensorState`, `norm_tensorState`, `isNormalizedState_tensorState`,
  `tensorLinearMap`, `tensorLinearMap_def`, `tensorLinearMap_apply`,
  `tensorLinearMap_tensorState`, `tensorLinearMap_id`, `tensorLinearMap_comp`,
  `adjoint_tensorLinearMap`, `localClusterEncoder`, `localClusterEncoder_def`,
  `localClusterEncoder_apply`, `localProjEncoder`, `localProjEncoder_def`,
  `localProjEncoder_tensorState`, `inner_localClusterEncoder`,
  `norm_localClusterEncoder`, `inner_localClusterEncoder_of_inner_eq_zero`,
  `directSumOp`, `directSumOp_def`, `directSumOp_apply`, `directSumOp_id`,
  `directSumOp_comp`, `inner_directSumOp`, `adjoint_directSumOp`,
  `hierarchicalDirectSumEncoder`, `hierarchicalDirectSumEncoder_def`,
  `hierarchicalDirectSumEncoder_apply`, `inner_hierarchicalDirectSumEncoder`,
  `norm_hierarchicalDirectSumEncoder`, `hierarchicalCombinedEncoder`,
  `hierarchicalCombinedEncoder_def`, `hierarchicalCombinedEncoder_apply`,
  `inner_hierarchicalCombinedEncoder`, `norm_hierarchicalCombinedEncoder`.
- Section IV-C (Proposition 2, Figure 2):
  `localClusterDecoder`, `localClusterDecoder_def`, `localClusterDecoder_apply_tensorState`,
  `localClusterDecoder_comp_localClusterEncoder`, `localClusterDecoder_localClusterEncoder`,
  `injective_localClusterEncoder`, `localClusterDecoder_localClusterEncoder_of_inner_eq_zero`,
  `localProjDecoder`, `localProjDecoder_def`, `adjoint_localProjEncoder`,
  `localProjDecoder_comp_localProjEncoder`, `localProjDecoder_localProjEncoder_tensorState`,
  `hierarchicalDirectSumDecoder`, `hierarchicalDirectSumDecoder_def`,
  `hierarchicalDirectSumDecoder_apply`, `hierarchicalDirectSumDecoder_eq_adjoint`,
  `hierarchicalDirectSumDecoder_comp_hierarchicalDirectSumEncoder`,
  `hierarchicalDirectSumDecoder_encode`, `injective_hierarchicalDirectSumEncoder`,
  `hierarchicalCombinedDecoder`, `hierarchicalCombinedDecoder_def`,
  `hierarchicalCombinedDecoder_apply`,
  `hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder`,
  `hierarchicalCombinedDecoder_encode`, `injective_hierarchicalCombinedEncoder`.
- Section V (Procedure 1):
  `sourceEnsembleDensity`, `sourceEnsembleDensity_def`, `sourceEnsembleDensity_apply`,
  `isSymmetric_sourceEnsembleDensity`, `isPositive_sourceEnsembleDensity`,
  `trace_ketBraProj`, `trace_sourceEnsembleDensity`, `isDensityOperator_sourceEnsembleDensity`,
  `canonicalEigenProb`, `canonicalEigenProb_def`, `canonicalEigenProb_apply`,
  `canonicalEigenProb_nonneg_of_isPositive`, `canonicalEigenProb_nonneg`,
  `sum_canonicalEigenProb_eq_one`, `canonicalEigenProb_of_eigenvector`,
  `canonicalEigenProb_orthonormalBasis_of_eigenvector`, `canonicalEigenPMF`,
  `canonicalEigenPMF_apply`, `basisCodeIsometry`, `basisCodeIsometry_def`,
  `basisCodeIsometry_apply`, `basisCodeIsometry_apply_basis`, `inner_basisCodeIsometry`,
  `adjoint_basisCodeIsometry`, `adjoint_comp_basisCodeIsometry`,
  `exists_prefixFree_spectralAddressCode`.
- Section VI (Tables I and II):
  `zefEncoder`, `zefEncoder_def`, `zefEncoder_apply`, `adjoint_comp_zefEncoder`,
  `recoveryFidelity`, `recoveryFidelity_def`, `recoveryFidelity_apply`,
  `recoveryFidelity_nonneg`, `recoveryFidelity_eq_one`,
  `recoveryFidelity_localClusterEncoder_eq_one`,
  `recoveryFidelity_hierarchicalDirectSumEncoder_eq_one`,
  `recoveryFidelity_hierarchicalCombinedEncoder_eq_one`,
  `recoveryFidelity_zefEncoder_eq_one`, `isometryErrorOp`, `isometryErrorOp_def`,
  `isometryErrorOp_apply`, `isometryError`, `isometryError_def`, `isometryError_nonneg`,
  `isometryError_eq_zero_iff`, `isometryError_localClusterEncoder_eq_zero`,
  `isometryError_hierarchicalDirectSumEncoder_eq_zero`,
  `isometryError_hierarchicalCombinedEncoder_eq_zero`,
  `isometryError_zefEncoder_eq_zero`.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2607_23510

open QuantumInformation

/-! ### Rank-one ket-bra projector $|\kappa\rangle\langle\kappa|$ -/

section KetBraProjector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The rank-one ket-bra operator $|\kappa\rangle\langle\kappa| : H \to_{\mathbb{C}} H$ sending
$x \mapsto \langle \kappa, x \rangle_{\mathbb{C}} \bullet \kappa$. -/
@[expose] def ketBraProj (κ : H) : H →ₗ[ℂ] H where
  toFun x := ⟪κ, x⟫_ℂ • κ
  map_add' x y := by simp [inner_add_right, add_smul]
  map_smul' c x := by simp [inner_smul_right, mul_smul]

/-- Definitional action of `ketBraProj κ` on a vector $x \in H$. -/
lemma ketBraProj_def (κ x : H) : ketBraProj κ x = ⟪κ, x⟫_ℂ • κ := rfl

/-- Evaluating `ketBraProj κ` at $x \in H$ returns
$\langle \kappa, x \rangle_{\mathbb{C}} \bullet \kappa$. -/
@[simp, grind =]
lemma ketBraProj_apply (κ x : H) : ketBraProj κ x = ⟪κ, x⟫_ℂ • κ := rfl

/-- `ketBraProj κ` coincides with the continuous rank-one operator
`InnerProductSpace.rankOne ℂ κ κ` coerced to a linear map. -/
lemma ketBraProj_eq_rankOne (κ : H) :
    ketBraProj κ = (InnerProductSpace.rankOne ℂ κ κ : H →ₗ[ℂ] H) := by
  ext x; simp [InnerProductSpace.rankOne_apply]

/-- At the zero vector, `ketBraProj 0` is the zero operator. -/
@[simp]
lemma ketBraProj_zero : ketBraProj (0 : H) = 0 := by ext x; simp

/-- When $\kappa \in H$ is a normalized state ($\|\kappa\| = 1$), $|\kappa\rangle\langle\kappa|$
fixes $\kappa$. -/
lemma ketBraProj_apply_self {κ : H} (hκ : IsNormalizedState κ) :
    ketBraProj κ κ = κ := by
  rw [ketBraProj_apply, inner_self_eq_norm_sq_to_K, (isNormalizedState_iff κ).mp hκ]; simp

/-- For any $\kappa \in H$, the rank-one ket-bra operator $|\kappa\rangle\langle\kappa|$ is
symmetric (`LinearMap.IsSymmetric`). -/
theorem isSymmetric_ketBraProj (κ : H) : (ketBraProj κ).IsSymmetric := by
  intro x y
  simp only [ketBraProj_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- For any $\kappa \in H$, the rank-one ket-bra operator $|\kappa\rangle\langle\kappa|$ is
positive semidefinite (`LinearMap.IsPositive`). -/
theorem isPositive_ketBraProj (κ : H) : (ketBraProj κ).IsPositive := by
  refine ⟨isSymmetric_ketBraProj κ, fun x ↦ ?_⟩
  rw [ketBraProj_apply, inner_smul_left, ← Complex.normSq_eq_conj_mul_self]
  simp [Complex.normSq_nonneg]

/-- Composition of two rank-one ket-bra operators satisfies
$(|\kappa_1\rangle\langle\kappa_1| \circ |\kappa_2\rangle\langle\kappa_2|)(x) =
(\langle \kappa_1, \kappa_2 \rangle_{\mathbb{C}} \langle \kappa_2, x \rangle_{\mathbb{C}})
\bullet \kappa_1$. -/
lemma ketBraProj_comp_ketBraProj (κ₁ κ₂ : H) :
    ketBraProj κ₁ ∘ₗ ketBraProj κ₂ =
      ⟪κ₁, κ₂⟫_ℂ •
        { toFun := fun x ↦ ⟪κ₂, x⟫_ℂ • κ₁
          map_add' := fun x y ↦ by simp [inner_add_right, add_smul]
          map_smul' := fun c x ↦ by simp [inner_smul_right, mul_smul] } := by
  ext x; simp [ketBraProj_apply, smul_smul, mul_comm]

/-- When $\kappa \in H$ is a normalized state, $|\kappa\rangle\langle\kappa|$ is idempotent under
linear map composition. -/
theorem ketBraProj_comp_ketBraProj_self {κ : H} (hκ : IsNormalizedState κ) :
    ketBraProj κ ∘ₗ ketBraProj κ = ketBraProj κ := by
  ext x
  calc
    (ketBraProj κ ∘ₗ ketBraProj κ) x = ketBraProj κ (⟪κ, x⟫_ℂ • κ) := rfl
    _ = ⟪κ, x⟫_ℂ • ketBraProj κ κ := map_smul (ketBraProj κ) ⟪κ, x⟫_ℂ κ
    _ = ketBraProj κ x := by rw [ketBraProj_apply_self hκ, ketBraProj_apply]

/-- When $\langle \kappa_1, \kappa_2 \rangle_{\mathbb{C}} = 0$, the rank-one ket-bra operators
$|\kappa_1\rangle\langle\kappa_1|$ and $|\kappa_2\rangle\langle\kappa_2|$ have zero composition. -/
theorem ketBraProj_comp_ketBraProj_of_inner_eq_zero {κ₁ κ₂ : H} (horth : ⟪κ₁, κ₂⟫_ℂ = 0) :
    ketBraProj κ₁ ∘ₗ ketBraProj κ₂ = 0 := by
  ext x; simp [ketBraProj_apply, horth]

/-- On a finite-dimensional complex inner product space $H$, the adjoint of `ketBraProj κ` is
`ketBraProj κ`. -/
@[simp]
lemma adjoint_ketBraProj [FiniteDimensional ℂ H] (κ : H) :
    (ketBraProj κ).adjoint = ketBraProj κ :=
  (isSymmetric_ketBraProj κ).adjoint_eq

/-- On a finite-dimensional complex inner product space $H$, the algebraic trace of
`ketBraProj κ` equals $(\|\kappa\| : \mathbb{C})^2$. -/
theorem trace_ketBraProj [FiniteDimensional ℂ H] (κ : H) :
    LinearMap.trace ℂ H (ketBraProj κ) = (‖κ‖ : ℂ) ^ 2 := by
  rw [ketBraProj_eq_rankOne, trace_rankOne_self_eq_norm_sq]

/-- On a finite-dimensional complex inner product space $H$, if $\kappa$ is a normalized state,
then `ketBraProj κ` is a self-adjoint projection (`IsStarProjection`). -/
theorem isStarProjection_ketBraProj [FiniteDimensional ℂ H] {κ : H} (hκ : IsNormalizedState κ) :
    IsStarProjection (ketBraProj κ) :=
  ⟨ketBraProj_comp_ketBraProj_self hκ,
    (LinearMap.isSymmetric_iff_isSelfAdjoint (ketBraProj κ)).mp (isSymmetric_ketBraProj κ)⟩

end KetBraProjector

/-! ### Prefix-suffix product Hilbert space, pure tensor states, and tensor-product operators -/

section PrefixSuffixTensor

/-- Product basis Hilbert space $\mathcal{A}_{\mathrm{e}} \otimes \mathcal{A}_{\mathrm{s}}$ for
prefix-suffix address codewords, modeled as `EuclideanSpace ℂ (I_p × I_s)`. -/
abbrev PrefixSuffixSpace (I_p I_s : Type*) : Type _ :=
  EuclideanSpace ℂ (I_p × I_s)

variable {I_p I_s J_p J_s K_p K_s : Type*}

/-- Pure tensor product state $|\kappa\rangle \otimes |\sigma\rangle$ in
`EuclideanSpace ℂ (I_p × I_s)` with coordinates $(\kappa_p\,\sigma_s)_{(p, s)}$. -/
@[expose] def tensorState (κ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) :
    EuclideanSpace ℂ (I_p × I_s) :=
  WithLp.toLp 2 fun p ↦ κ.ofLp p.1 * σ.ofLp p.2

/-- Definitional expansion of `tensorState`. -/
lemma tensorState_def (κ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) :
    tensorState κ σ = WithLp.toLp 2 fun p ↦ κ.ofLp p.1 * σ.ofLp p.2 := rfl

/-- Coordinate evaluation of `tensorState κ σ` at
$(p, s) \in I_{\mathrm{p}} \times I_{\mathrm{s}}$. -/
@[simp, grind =]
lemma tensorState_apply (κ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) (p : I_p × I_s) :
    (tensorState κ σ).ofLp p = κ.ofLp p.1 * σ.ofLp p.2 := rfl

@[simp] lemma tensorState_add_left (κ₁ κ₂ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) :
    tensorState (κ₁ + κ₂) σ = tensorState κ₁ σ + tensorState κ₂ σ := by ext p; simp [add_mul]

@[simp] lemma tensorState_add_right (κ : EuclideanSpace ℂ I_p) (σ₁ σ₂ : EuclideanSpace ℂ I_s) :
    tensorState κ (σ₁ + σ₂) = tensorState κ σ₁ + tensorState κ σ₂ := by ext p; simp [mul_add]

@[simp] lemma tensorState_smul_left (c : ℂ) (κ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) :
    tensorState (c • κ) σ = c • tensorState κ σ := by ext p; simp [mul_assoc]

@[simp] lemma tensorState_smul_right (c : ℂ) (κ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) :
    tensorState κ (c • σ) = c • tensorState κ σ := by ext p; simp [mul_left_comm]

@[simp] lemma tensorState_zero_left (σ : EuclideanSpace ℂ I_s) :
    tensorState (0 : EuclideanSpace ℂ I_p) σ = 0 := by ext p; simp

@[simp] lemma tensorState_zero_right (κ : EuclideanSpace ℂ I_p) :
    tensorState κ (0 : EuclideanSpace ℂ I_s) = 0 := by ext p; simp

/-- The inner product of two pure tensor states in `EuclideanSpace ℂ (I_p × I_s)` factors as the
product of the inner products on `EuclideanSpace ℂ I_p` and `EuclideanSpace ℂ I_s`:
$\langle \kappa_1 \otimes \sigma_1, \kappa_2 \otimes \sigma_2 \rangle_{\mathbb{C}} =
\langle \kappa_1, \kappa_2 \rangle_{\mathbb{C}} \langle \sigma_1, \sigma_2 \rangle_{\mathbb{C}}$. -/
theorem inner_tensorState [Fintype I_p] [Fintype I_s]
    (κ₁ κ₂ : EuclideanSpace ℂ I_p) (σ₁ σ₂ : EuclideanSpace ℂ I_s) :
    ⟪tensorState κ₁ σ₁, tensorState κ₂ σ₂⟫_ℂ = ⟪κ₁, κ₂⟫_ℂ * ⟪σ₁, σ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensorState_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- The Euclidean norm of a pure tensor state factors as $\|\kappa \otimes \sigma\| =
\|\kappa\|\,\|\sigma\|$. -/
theorem norm_tensorState [Fintype I_p] [Fintype I_s]
    (κ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) :
    ‖tensorState κ σ‖ = ‖κ‖ * ‖σ‖ := by
  have h1 : ((‖κ‖ : ℂ) ^ 2 * (‖σ‖ : ℂ) ^ 2) = (((‖κ‖ * ‖σ‖) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hsq : ‖tensorState κ σ‖ ^ 2 = (‖κ‖ * ‖σ‖) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_tensorState, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    change (((‖κ‖ : ℂ) ^ 2 * (‖σ‖ : ℂ) ^ 2)).re = (‖κ‖ * ‖σ‖) ^ 2
    rw [h1, Complex.ofReal_re]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- If $\kappa$ and $\sigma$ are normalized states, their pure tensor product
`tensorState κ σ` is a normalized state. -/
theorem isNormalizedState_tensorState [Fintype I_p] [Fintype I_s]
    {κ : EuclideanSpace ℂ I_p} {σ : EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ) (hσ : IsNormalizedState σ) :
    IsNormalizedState (tensorState κ σ) := by
  rw [isNormalizedState_iff, norm_tensorState, (isNormalizedState_iff κ).mp hκ,
    (isNormalizedState_iff σ).mp hσ, mul_one]

/-- Tensor product $A \otimes B$ of two linear operators
$A : \mathrm{EuclideanSpace}\,\mathbb{C}\,I_{\mathrm{p}} \to_{\mathbb{C}}
\mathrm{EuclideanSpace}\,\mathbb{C}\,J_{\mathrm{p}}$ and
$B : \mathrm{EuclideanSpace}\,\mathbb{C}\,I_{\mathrm{s}} \to_{\mathbb{C}}
\mathrm{EuclideanSpace}\,\mathbb{C}\,J_{\mathrm{s}}$, acting on
`EuclideanSpace ℂ (I_p × I_s)` by applying $A$ along the prefix coordinate and $B$ along the
suffix coordinate. -/
@[expose] def tensorLinearMap
    (A : EuclideanSpace ℂ I_p →ₗ[ℂ] EuclideanSpace ℂ J_p)
    (B : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ J_s) :
    EuclideanSpace ℂ (I_p × I_s) →ₗ[ℂ] EuclideanSpace ℂ (J_p × J_s) where
  toFun ψ := WithLp.toLp 2 fun q ↦
    (B (WithLp.toLp 2 fun i_s ↦
      (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp q.1)).ofLp q.2
  map_add' ψ φ := by
    ext q
    have hA : (WithLp.toLp 2 fun i_s ↦
        (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s) + φ.ofLp (i_p, i_s))).ofLp q.1) =
        (WithLp.toLp 2 fun i_s ↦
          (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp q.1) +
        (WithLp.toLp 2 fun i_s ↦
          (A (WithLp.toLp 2 fun i_p ↦ φ.ofLp (i_p, i_s))).ofLp q.1) := by
      ext i_s
      change (A ((WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s)) +
        (WithLp.toLp 2 fun i_p ↦ φ.ofLp (i_p, i_s)))).ofLp q.1 = _
      rw [map_add]; rfl
    change (B (WithLp.toLp 2 fun i_s ↦
      (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s) + φ.ofLp (i_p, i_s))).ofLp q.1)).ofLp q.2 = _
    rw [hA, map_add]; rfl
  map_smul' c ψ := by
    ext q
    have hA : (WithLp.toLp 2 fun i_s ↦
        (A (WithLp.toLp 2 fun i_p ↦ c • ψ.ofLp (i_p, i_s))).ofLp q.1) =
        c • (WithLp.toLp 2 fun i_s ↦
          (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp q.1) := by
      ext i_s
      change (A (c • WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp q.1 = _
      rw [map_smul]; rfl
    change (B (WithLp.toLp 2 fun i_s ↦
      (A (WithLp.toLp 2 fun i_p ↦ c • ψ.ofLp (i_p, i_s))).ofLp q.1)).ofLp q.2 = _
    rw [hA, map_smul]; rfl

/-- Definitional expansion of `tensorLinearMap A B` applied to a vector $\psi$. -/
lemma tensorLinearMap_def
    (A : EuclideanSpace ℂ I_p →ₗ[ℂ] EuclideanSpace ℂ J_p)
    (B : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ J_s)
    (ψ : EuclideanSpace ℂ (I_p × I_s)) :
    tensorLinearMap A B ψ = WithLp.toLp 2 fun q ↦
      (B (WithLp.toLp 2 fun i_s ↦
        (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp q.1)).ofLp q.2 := rfl

/-- Coordinate evaluation of `tensorLinearMap A B ψ` at
$q \in J_{\mathrm{p}} \times J_{\mathrm{s}}$. -/
@[simp, grind =]
lemma tensorLinearMap_apply
    (A : EuclideanSpace ℂ I_p →ₗ[ℂ] EuclideanSpace ℂ J_p)
    (B : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ J_s)
    (ψ : EuclideanSpace ℂ (I_p × I_s)) (q : J_p × J_s) :
    (tensorLinearMap A B ψ).ofLp q =
      (B (WithLp.toLp 2 fun i_s ↦
        (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp q.1)).ofLp q.2 := rfl

/-- On pure tensor states, $(A \otimes B)(|\kappa\rangle \otimes |\sigma\rangle) =
(A|\kappa\rangle) \otimes (B|\sigma\rangle)$. -/
@[simp, grind =]
theorem tensorLinearMap_tensorState
    (A : EuclideanSpace ℂ I_p →ₗ[ℂ] EuclideanSpace ℂ J_p)
    (B : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ J_s)
    (κ : EuclideanSpace ℂ I_p) (σ : EuclideanSpace ℂ I_s) :
    tensorLinearMap A B (tensorState κ σ) = tensorState (A κ) (B σ) := by
  ext q
  have h1 : ∀ i_s : I_s,
      (WithLp.toLp 2 fun i_p ↦ κ.ofLp i_p * σ.ofLp i_s) = σ.ofLp i_s • κ := by
    intro i_s; ext i_p; simp [mul_comm]
  have h2 : (WithLp.toLp 2 fun i_s ↦
      (A (WithLp.toLp 2 fun i_p ↦ κ.ofLp i_p * σ.ofLp i_s)).ofLp q.1) =
      (A κ).ofLp q.1 • σ := by
    ext i_s
    change (A (WithLp.toLp 2 fun i_p ↦ κ.ofLp i_p * σ.ofLp i_s)).ofLp q.1 = _
    rw [h1 i_s, map_smul]; simp [mul_comm]
  change (B (WithLp.toLp 2 fun i_s ↦
    (A (WithLp.toLp 2 fun i_p ↦ κ.ofLp i_p * σ.ofLp i_s)).ofLp q.1)).ofLp q.2 = _
  rw [h2, map_smul]; rfl

/-- The tensor product of identity operators is the identity operator on
`EuclideanSpace ℂ (I_p × I_s)`. -/
@[simp]
theorem tensorLinearMap_id :
    tensorLinearMap (LinearMap.id : EuclideanSpace ℂ I_p →ₗ[ℂ] EuclideanSpace ℂ I_p)
      (LinearMap.id : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ I_s) = LinearMap.id := by
  ext ψ q; rfl

private lemma euclideanSpace_sum_single [Fintype I_s] [DecidableEq I_s]
    (w : EuclideanSpace ℂ I_s) :
    (∑ i_s : I_s, w.ofLp i_s • EuclideanSpace.single i_s (1 : ℂ)) = w := by
  ext i_s; simp [Pi.single_apply]

private lemma tensorLinearMap_comm_slices [Finite I_s]
    (A : EuclideanSpace ℂ J_p →ₗ[ℂ] EuclideanSpace ℂ K_p)
    (B : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ J_s)
    (Φ : J_p → I_s → ℂ) (k_p : K_p) (j_s : J_s) :
    (A (WithLp.toLp 2 fun j_p ↦ (B (WithLp.toLp 2 fun i_s ↦ Φ j_p i_s)).ofLp j_s)).ofLp k_p =
      (B (WithLp.toLp 2 fun i_s ↦ (A (WithLp.toLp 2 fun j_p ↦ Φ j_p i_s)).ofLp k_p)).ofLp j_s := by
  classical
  cases nonempty_fintype I_s
  have hB : ∀ j_p : J_p,
      (B (WithLp.toLp 2 fun i_s ↦ Φ j_p i_s)).ofLp j_s =
        ∑ i_s : I_s, Φ j_p i_s * (B (EuclideanSpace.single i_s (1 : ℂ))).ofLp j_s := fun j_p ↦ by
    conv_lhs =>
      rw [← euclideanSpace_sum_single (WithLp.toLp 2 fun i_s ↦ Φ j_p i_s), map_sum]
    simp [Finset.sum_apply]
  have hslice :
      (WithLp.toLp 2 fun j_p ↦ (B (WithLp.toLp 2 fun i_s ↦ Φ j_p i_s)).ofLp j_s) =
        ∑ i_s : I_s, (B (EuclideanSpace.single i_s (1 : ℂ))).ofLp j_s •
          (WithLp.toLp 2 fun j_p ↦ Φ j_p i_s) := by
    ext j_p; rw [hB j_p]; simp [Finset.sum_apply, mul_comm]
  have hB2 :
      (B (WithLp.toLp 2 fun i_s ↦ (A (WithLp.toLp 2 fun j_p ↦ Φ j_p i_s)).ofLp k_p)).ofLp j_s =
        ∑ i_s : I_s, (A (WithLp.toLp 2 fun j_p ↦ Φ j_p i_s)).ofLp k_p *
          (B (EuclideanSpace.single i_s (1 : ℂ))).ofLp j_s := by
    conv_lhs =>
      rw [← euclideanSpace_sum_single
        (WithLp.toLp 2 fun i_s ↦ (A (WithLp.toLp 2 fun j_p ↦ Φ j_p i_s)).ofLp k_p), map_sum]
    simp [Finset.sum_apply]
  rw [hslice, map_sum, hB2]
  simp [Finset.sum_apply, mul_comm]

/-- Functoriality of `tensorLinearMap` under operator composition:
$(A_1 \otimes B_1) \circ (A_2 \otimes B_2) = (A_1 \circ A_2) \otimes (B_1 \circ B_2)$. -/
theorem tensorLinearMap_comp [Finite I_s]
    (A₁ : EuclideanSpace ℂ J_p →ₗ[ℂ] EuclideanSpace ℂ K_p)
    (B₁ : EuclideanSpace ℂ J_s →ₗ[ℂ] EuclideanSpace ℂ K_s)
    (A₂ : EuclideanSpace ℂ I_p →ₗ[ℂ] EuclideanSpace ℂ J_p)
    (B₂ : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ J_s) :
    tensorLinearMap A₁ B₁ ∘ₗ tensorLinearMap A₂ B₂ =
      tensorLinearMap (A₁ ∘ₗ A₂) (B₁ ∘ₗ B₂) := by
  ext ψ r
  simp only [LinearMap.comp_apply, tensorLinearMap_apply]
  have hslice :
      (WithLp.toLp 2 fun j_s ↦
        (A₁ (WithLp.toLp 2 fun j_p ↦
          (B₂ (WithLp.toLp 2 fun i_s ↦
            (A₂ (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp j_p)).ofLp j_s)).ofLp r.1) =
      (WithLp.toLp 2 fun j_s ↦
        (B₂ (WithLp.toLp 2 fun i_s ↦
          (A₁ (A₂ (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s)))).ofLp r.1)).ofLp j_s) := by
    ext j_s
    exact tensorLinearMap_comm_slices A₁ B₂
      (fun j_p i_s ↦ (A₂ (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp j_p) r.1 j_s
  rw [hslice]

/-- The Hilbert-space adjoint of a tensor-product linear operator factors as the tensor product
of the adjoints: $(A \otimes B)^\dagger = A^\dagger \otimes B^\dagger$. -/
theorem adjoint_tensorLinearMap [Fintype I_p] [Fintype I_s] [Fintype J_p] [Fintype J_s]
    (A : EuclideanSpace ℂ I_p →ₗ[ℂ] EuclideanSpace ℂ J_p)
    (B : EuclideanSpace ℂ I_s →ₗ[ℂ] EuclideanSpace ℂ J_s) :
    (tensorLinearMap A B).adjoint = tensorLinearMap A.adjoint B.adjoint := by
  refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  have h1 :
      ⟪tensorLinearMap A B ψ, φ⟫_ℂ =
        ∑ j_p : J_p,
          ⟪B (WithLp.toLp 2 fun i_s ↦ (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp j_p),
            WithLp.toLp 2 fun j_s ↦ φ.ofLp (j_p, j_s)⟫_ℂ := by
    simp only [PiLp.inner_apply, tensorLinearMap_apply]
    exact Fintype.sum_prod_type _
  have h2 :
      ∑ j_p : J_p,
          ⟪B (WithLp.toLp 2 fun i_s ↦ (A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s))).ofLp j_p),
            WithLp.toLp 2 fun j_s ↦ φ.ofLp (j_p, j_s)⟫_ℂ =
        ∑ i_s : I_s,
          ⟪A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s)),
            WithLp.toLp 2 fun j_p ↦
              (B.adjoint (WithLp.toLp 2 fun j_s ↦ φ.ofLp (j_p, j_s))).ofLp i_s⟫_ℂ := by
    simp_rw [← LinearMap.adjoint_inner_right B]
    simp only [PiLp.inner_apply]
    rw [Finset.sum_comm]
  have h3 :
      ∑ i_s : I_s,
          ⟪A (WithLp.toLp 2 fun i_p ↦ ψ.ofLp (i_p, i_s)),
            WithLp.toLp 2 fun j_p ↦
              (B.adjoint (WithLp.toLp 2 fun j_s ↦ φ.ofLp (j_p, j_s))).ofLp i_s⟫_ℂ =
        ⟪ψ, tensorLinearMap A.adjoint B.adjoint φ⟫_ℂ := by
    simp_rw [← LinearMap.adjoint_inner_right A]
    simp only [PiLp.inner_apply, tensorLinearMap_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i_p _ ↦ Finset.sum_congr rfl fun i_s _ ↦ ?_
    rw [tensorLinearMap_comm_slices A.adjoint B.adjoint (fun j_p j_s ↦ φ.ofLp (j_p, j_s)) i_p i_s]
  exact h1.trans (h2.trans h3)

end PrefixSuffixTensor

/-! ### Local cluster hierarchical encoders and adjoint decoders -/

section LocalClusterCoding

variable {I_p I_s I_v V_j V₁ V₂ : Type*}
  [NormedAddCommGroup V_j] [InnerProductSpace ℂ V_j]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

/-- Local cluster hierarchical encoder
$\widehat{C}_j : \mathcal{V}_j \to_{\mathbb{C}} \mathcal{A}_{\mathrm{e}} \otimes \mathcal{A}_j$
sending a source state $|v\rangle \in \mathcal{V}_j$ to the prefix-suffix tensor codeword
$|\hat{c}(v)\rangle = |\kappa_j\rangle \otimes S_j|v\rangle$. -/
@[expose]
def localClusterEncoder (κ_j : EuclideanSpace ℂ I_p) (S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    V_j →ₗ[ℂ] EuclideanSpace ℂ (I_p × I_s) where
  toFun v := tensorState κ_j (S_j v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Definitional action of `localClusterEncoder κ_j S_j`. -/
lemma localClusterEncoder_def (κ_j : EuclideanSpace ℂ I_p)
    (S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s) (v : V_j) :
    localClusterEncoder κ_j S_j v = tensorState κ_j (S_j v) := rfl

/-- Evaluating `localClusterEncoder κ_j S_j` on $v \in V_j$ produces `tensorState κ_j (S_j v)`. -/
@[simp, grind =]
lemma localClusterEncoder_apply (κ_j : EuclideanSpace ℂ I_p)
    (S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s) (v : V_j) :
    localClusterEncoder κ_j S_j v = tensorState κ_j (S_j v) := rfl

/-- Local cluster hierarchical decoder
$\widehat{D}_j : \mathcal{A}_{\mathrm{e}} \otimes \mathcal{A}_j \to_{\mathbb{C}} \mathcal{V}_j$
defined as the Hilbert-space adjoint $\widehat{C}_j^\dagger$ of `localClusterEncoder κ_j S_j`. -/
@[expose] def localClusterDecoder [FiniteDimensional ℂ V_j] [Fintype I_p] [Fintype I_s]
    (κ_j : EuclideanSpace ℂ I_p) (S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    EuclideanSpace ℂ (I_p × I_s) →ₗ[ℂ] V_j :=
  (localClusterEncoder κ_j S_j).adjoint

/-- Definitional unfolding of `localClusterDecoder` as `(localClusterEncoder κ_j S_j).adjoint`. -/
lemma localClusterDecoder_def [FiniteDimensional ℂ V_j] [Fintype I_p] [Fintype I_s]
    (κ_j : EuclideanSpace ℂ I_p) (S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    localClusterDecoder κ_j S_j = (localClusterEncoder κ_j S_j).adjoint := rfl

/-- Local prefix-projector tensor encoder
$\widehat{C}_j^{\mathrm{proj}} := |\kappa_j\rangle\langle\kappa_j| \otimes S_j$ acting on
`EuclideanSpace ℂ (I_p × I_v) →ₗ[ℂ] EuclideanSpace ℂ (I_p × I_s)`. -/
@[expose] def localProjEncoder [Fintype I_p] (κ_j : EuclideanSpace ℂ I_p)
    (S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    EuclideanSpace ℂ (I_p × I_v) →ₗ[ℂ] EuclideanSpace ℂ (I_p × I_s) :=
  tensorLinearMap (ketBraProj κ_j) S_j

/-- Definitional unfolding of `localProjEncoder`. -/
lemma localProjEncoder_def [Fintype I_p] (κ_j : EuclideanSpace ℂ I_p)
    (S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    localProjEncoder κ_j S_j = tensorLinearMap (ketBraProj κ_j) S_j := rfl

/-- Local prefix-projector tensor decoder
$\widehat{D}_j^{\mathrm{proj}} := |\kappa_j\rangle\langle\kappa_j| \otimes S_j^\dagger$ acting on
`EuclideanSpace ℂ (I_p × I_s) →ₗ[ℂ] EuclideanSpace ℂ (I_p × I_v)`. -/
@[expose]
def localProjDecoder [Fintype I_p] [Fintype I_v] [Fintype I_s] (κ_j : EuclideanSpace ℂ I_p)
    (S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    EuclideanSpace ℂ (I_p × I_s) →ₗ[ℂ] EuclideanSpace ℂ (I_p × I_v) :=
  tensorLinearMap (ketBraProj κ_j) S_j.adjoint

/-- Definitional unfolding of `localProjDecoder`. -/
lemma localProjDecoder_def [Fintype I_p] [Fintype I_v] [Fintype I_s] (κ_j : EuclideanSpace ℂ I_p)
    (S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    localProjDecoder κ_j S_j = tensorLinearMap (ketBraProj κ_j) S_j.adjoint := rfl

/-- When $\kappa_j$ is a normalized prefix state, applying the prefix-projector tensor encoder
$|\kappa_j\rangle\langle\kappa_j| \otimes S_j$ to the prefix-tagged source state
$|\kappa_j\rangle \otimes |v\rangle$ agrees with `localClusterEncoder κ_j S_j v`. -/
theorem localProjEncoder_tensorState [Fintype I_p] [Fintype I_v] {κ_j : EuclideanSpace ℂ I_p}
    (hκ : IsNormalizedState κ_j)
    (S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s)
    (v : EuclideanSpace ℂ I_v) :
    localProjEncoder κ_j S_j (tensorState κ_j v) = localClusterEncoder κ_j S_j v := by
  rw [localProjEncoder_def, tensorLinearMap_tensorState, ketBraProj_apply_self hκ,
    localClusterEncoder_apply]

/-- The Hilbert-space adjoint of `localProjEncoder κ_j S_j` is `localProjDecoder κ_j S_j`. -/
@[simp]
theorem adjoint_localProjEncoder [Fintype I_p] [Fintype I_v] [Fintype I_s]
    (κ_j : EuclideanSpace ℂ I_p)
    (S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    (localProjEncoder κ_j S_j).adjoint = localProjDecoder κ_j S_j := by
  rw [localProjEncoder_def, localProjDecoder_def, adjoint_tensorLinearMap, adjoint_ketBraProj]

/-- When $\kappa_j$ is a normalized prefix state and $S_j$ is an isometry
($S_j^\dagger S_j = I_{\mathcal{V}_j}$), `localClusterEncoder κ_j S_j` preserves inner products on
$\mathcal{V}_j$. -/
theorem inner_localClusterEncoder [FiniteDimensional ℂ V_j] [Fintype I_p] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p} {S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id) (u v : V_j) :
    ⟪localClusterEncoder κ_j S_j u, localClusterEncoder κ_j S_j v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [localClusterEncoder_apply, localClusterEncoder_apply, inner_tensorState,
    inner_self_eq_norm_sq_to_K, (isNormalizedState_iff κ_j).mp hκ, ← LinearMap.adjoint_inner_right,
    ← LinearMap.comp_apply, hS, LinearMap.id_apply]
  simp

/-- When $\kappa_j$ is a normalized prefix state and $S_j$ is an isometry
($S_j^\dagger S_j = I_{\mathcal{V}_j}$), `localClusterEncoder κ_j S_j` preserves norms on
$\mathcal{V}_j$. -/
theorem norm_localClusterEncoder [FiniteDimensional ℂ V_j] [Fintype I_p] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p} {S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id) (v : V_j) :
    ‖localClusterEncoder κ_j S_j v‖ = ‖v‖ := by
  have hsq : ‖localClusterEncoder κ_j S_j v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_localClusterEncoder hκ hS,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Codewords originating from two clusters with orthogonal prefix states
($\langle \kappa_1, \kappa_2 \rangle_{\mathbb{C}} = 0$) are orthogonal regardless of whether their
intra-cluster suffixes coincide. -/
theorem inner_localClusterEncoder_of_inner_eq_zero [Fintype I_p] [Fintype I_s]
    {κ₁ κ₂ : EuclideanSpace ℂ I_p} (horth : ⟪κ₁, κ₂⟫_ℂ = 0)
    (S₁ : V₁ →ₗ[ℂ] EuclideanSpace ℂ I_s) (S₂ : V₂ →ₗ[ℂ] EuclideanSpace ℂ I_s)
    (u : V₁) (w : V₂) :
    ⟪localClusterEncoder κ₁ S₁ u, localClusterEncoder κ₂ S₂ w⟫_ℂ = 0 := by
  rw [localClusterEncoder_apply, localClusterEncoder_apply, inner_tensorState, horth, zero_mul]

/-- Action of `localClusterDecoder κ_j S_j` on a pure tensor state $|x\rangle \otimes |y\rangle$:
$\widehat{D}_j(|x\rangle \otimes |y\rangle) =
\langle \kappa_j, x \rangle_{\mathbb{C}} \bullet S_j^\dagger|y\rangle$. -/
@[simp, grind =]
theorem localClusterDecoder_apply_tensorState [FiniteDimensional ℂ V_j] [Fintype I_p] [Fintype I_s]
    (κ_j : EuclideanSpace ℂ I_p) (S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s)
    (x : EuclideanSpace ℂ I_p) (y : EuclideanSpace ℂ I_s) :
    localClusterDecoder κ_j S_j (tensorState x y) = ⟪κ_j, x⟫_ℂ • S_j.adjoint y := by
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [localClusterDecoder_def, LinearMap.adjoint_inner_right, localClusterEncoder_apply,
    inner_tensorState, ← LinearMap.adjoint_inner_right, inner_smul_right]

/-- Local cluster decodability: when $\kappa_j$ is normalized and
$S_j^\dagger S_j = I_{\mathcal{V}_j}$, $\widehat{D}_j \circ \widehat{C}_j = I_{\mathcal{V}_j}$. -/
theorem localClusterDecoder_comp_localClusterEncoder [FiniteDimensional ℂ V_j]
    [Fintype I_p] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p} {S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id) :
    localClusterDecoder κ_j S_j ∘ₗ localClusterEncoder κ_j S_j = LinearMap.id := by
  ext v
  rw [LinearMap.comp_apply, localClusterEncoder_apply, localClusterDecoder_apply_tensorState,
    inner_self_eq_norm_sq_to_K, (isNormalizedState_iff κ_j).mp hκ, ← LinearMap.comp_apply, hS]
  simp

/-- Pointwise local cluster recovery: $\widehat{D}_j(\widehat{C}_j(v)) = v$ for all
$v \in \mathcal{V}_j$. -/
theorem localClusterDecoder_localClusterEncoder [FiniteDimensional ℂ V_j]
    [Fintype I_p] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p} {S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id) (v : V_j) :
    localClusterDecoder κ_j S_j (localClusterEncoder κ_j S_j v) = v :=
  DFunLike.congr_fun (localClusterDecoder_comp_localClusterEncoder hκ hS) v

/-- Local unique decodability: when $\kappa_j$ is normalized and
$S_j^\dagger S_j = I_{\mathcal{V}_j}$, `localClusterEncoder κ_j S_j` is injective on
$\mathcal{V}_j$. -/
theorem injective_localClusterEncoder [FiniteDimensional ℂ V_j] [Fintype I_p] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p} {S_j : V_j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id) :
    Function.Injective (localClusterEncoder κ_j S_j) :=
  Function.LeftInverse.injective (localClusterDecoder_localClusterEncoder hκ hS)

/-- Cross-cluster rejection: applying cluster $j_1$'s local decoder to a codeword from cluster $j_2$
with orthogonal prefix ($\langle \kappa_1, \kappa_2 \rangle_{\mathbb{C}} = 0$) yields $0$. -/
theorem localClusterDecoder_localClusterEncoder_of_inner_eq_zero [FiniteDimensional ℂ V₁]
    [Fintype I_p] [Fintype I_s]
    {κ₁ κ₂ : EuclideanSpace ℂ I_p} (horth : ⟪κ₁, κ₂⟫_ℂ = 0)
    (S₁ : V₁ →ₗ[ℂ] EuclideanSpace ℂ I_s) (S₂ : V₂ →ₗ[ℂ] EuclideanSpace ℂ I_s) (w : V₂) :
    localClusterDecoder κ₁ S₁ (localClusterEncoder κ₂ S₂ w) = 0 := by
  rw [localClusterEncoder_apply, localClusterDecoder_apply_tensorState, horth, zero_smul]

/-- Prefix-projector tensor composition identity: when $\kappa_j$ is normalized and
$S_j^\dagger S_j = I$,
$(|\kappa_j\rangle\langle\kappa_j| \otimes S_j^\dagger) \circ
(|\kappa_j\rangle\langle\kappa_j| \otimes S_j) = |\kappa_j\rangle\langle\kappa_j| \otimes I$. -/
theorem localProjDecoder_comp_localProjEncoder [Fintype I_p] [Fintype I_v] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p}
    {S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id) :
    localProjDecoder κ_j S_j ∘ₗ localProjEncoder κ_j S_j =
      tensorLinearMap (ketBraProj κ_j) LinearMap.id := by
  rw [localProjDecoder_def, localProjEncoder_def, tensorLinearMap_comp,
    ketBraProj_comp_ketBraProj_self hκ, hS]

/-- On the prefix-tagged copy $|\kappa_j\rangle \otimes |v\rangle$, the prefix-projector decoder
and encoder compose to the identity:
$\widehat{D}_j^{\mathrm{proj}}(\widehat{C}_j^{\mathrm{proj}}(|\kappa_j\rangle \otimes |v\rangle)) =
|\kappa_j\rangle \otimes |v\rangle$. -/
theorem localProjDecoder_localProjEncoder_tensorState [Fintype I_p] [Fintype I_v] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p}
    {S_j : EuclideanSpace ℂ I_v →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id)
    (v : EuclideanSpace ℂ I_v) :
    localProjDecoder κ_j S_j (localProjEncoder κ_j S_j (tensorState κ_j v)) =
      tensorState κ_j v := by
  have h := DFunLike.congr_fun (localProjDecoder_comp_localProjEncoder hκ hS) (tensorState κ_j v)
  simpa [LinearMap.comp_apply, ketBraProj_apply_self hκ] using h

end LocalClusterCoding

/-! ### Global direct-sum and combined-space hierarchical encoders and decoders -/

section GlobalHierarchicalCoding

variable {J I_p I_s : Type*} {V_j A_j B_j : J → Type*} {I_sj : J → Type*}
  [∀ j, NormedAddCommGroup (V_j j)] [∀ j, InnerProductSpace ℂ (V_j j)]
  [∀ j, NormedAddCommGroup (A_j j)] [∀ j, InnerProductSpace ℂ (A_j j)]
  [∀ j, NormedAddCommGroup (B_j j)] [∀ j, InnerProductSpace ℂ (B_j j)]

/-- Orthogonal direct-sum linear operator $\bigoplus_{j \in J} T_j$ acting componentwise on the
$\ell^2$ direct sum `PiLp 2 V_j →ₗ[ℂ] PiLp 2 A_j`. -/
@[expose] def directSumOp (T : ∀ j : J, V_j j →ₗ[ℂ] A_j j) : PiLp 2 V_j →ₗ[ℂ] PiLp 2 A_j where
  toFun v := WithLp.toLp 2 fun j ↦ T j (v.ofLp j)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

/-- Definitional action of `directSumOp T` on $v \in \bigoplus_{j \in J} \mathcal{V}_j$. -/
lemma directSumOp_def (T : ∀ j : J, V_j j →ₗ[ℂ] A_j j) (v : PiLp 2 V_j) :
    directSumOp T v = WithLp.toLp 2 fun j ↦ T j (v.ofLp j) := rfl

/-- Componentwise evaluation of `directSumOp T v` at cluster index $j \in J$. -/
@[simp, grind =]
lemma directSumOp_apply (T : ∀ j : J, V_j j →ₗ[ℂ] A_j j) (v : PiLp 2 V_j) (j : J) :
    (directSumOp T v).ofLp j = T j (v.ofLp j) := rfl

/-- The direct sum of identity operators is the identity operator on `PiLp 2 V_j`. -/
@[simp]
theorem directSumOp_id :
    directSumOp (fun j : J ↦ (LinearMap.id : V_j j →ₗ[ℂ] V_j j)) = LinearMap.id := by
  ext v j; rfl

/-- Functoriality of `directSumOp` under composition:
$(\bigoplus_j D_j) \circ (\bigoplus_j C_j) = \bigoplus_j (D_j \circ C_j)$. -/
theorem directSumOp_comp (D : ∀ j : J, A_j j →ₗ[ℂ] B_j j) (C : ∀ j : J, V_j j →ₗ[ℂ] A_j j) :
    directSumOp D ∘ₗ directSumOp C = directSumOp (fun j ↦ D j ∘ₗ C j) := by
  ext v j; rfl

/-- Inner product of two vectors under `directSumOp T` on a finite cluster index type $J$. -/
theorem inner_directSumOp [Fintype J] (T : ∀ j : J, V_j j →ₗ[ℂ] A_j j) (u v : PiLp 2 V_j) :
    ⟪directSumOp T u, directSumOp T v⟫_ℂ = ∑ j : J, ⟪T j (u.ofLp j), T j (v.ofLp j)⟫_ℂ :=
  rfl

/-- The Hilbert-space adjoint of an orthogonal direct-sum operator is the direct sum of the
componentwise adjoints: $(\bigoplus_j T_j)^\dagger = \bigoplus_j T_j^\dagger$. -/
theorem adjoint_directSumOp [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [∀ j, FiniteDimensional ℂ (A_j j)] (T : ∀ j : J, V_j j →ₗ[ℂ] A_j j) :
    (directSumOp T).adjoint = directSumOp (fun j ↦ (T j).adjoint) := by
  refine LinearMap.ext fun w ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, directSumOp_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    (LinearMap.adjoint_inner_right (T j) (u.ofLp j) (w.ofLp j)).symm

/-- Global block-diagonal hierarchical encoder
$\widehat{C} = \bigoplus_{j \in J} \widehat{C}_j$ mapping
$\mathcal{V} = \bigoplus_{j \in J} \mathcal{V}_j$ into
$\widehat{\mathcal{A}} = \bigoplus_{j \in J} (\mathcal{A}_{\mathrm{e}} \otimes \mathcal{A}_j)$. -/
@[expose] def hierarchicalDirectSumEncoder [Fintype I_p] [∀ j, Fintype (I_sj j)]
    (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)) :
    PiLp 2 V_j →ₗ[ℂ] PiLp 2 (fun j ↦ EuclideanSpace ℂ (I_p × I_sj j)) :=
  directSumOp (fun j ↦ localClusterEncoder (κ j) (S j))

/-- Definitional expansion of `hierarchicalDirectSumEncoder`. -/
lemma hierarchicalDirectSumEncoder_def [Fintype I_p] [∀ j, Fintype (I_sj j)]
    (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)) :
    hierarchicalDirectSumEncoder κ S =
      directSumOp (fun j ↦ localClusterEncoder (κ j) (S j)) := rfl

/-- Componentwise evaluation of `hierarchicalDirectSumEncoder κ S` at cluster $j \in J$:
$(\widehat{C}v)_j = |\kappa_j\rangle \otimes S_j(v_j)$. -/
@[simp, grind =]
lemma hierarchicalDirectSumEncoder_apply [Fintype I_p] [∀ j, Fintype (I_sj j)]
    (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)) (v : PiLp 2 V_j) (j : J) :
    (hierarchicalDirectSumEncoder κ S v).ofLp j = tensorState (κ j) (S j (v.ofLp j)) := rfl

/-- Global block-diagonal hierarchical decoder
$\widehat{D} = \bigoplus_{j \in J} \widehat{D}_j$ mapping
$\widehat{\mathcal{A}} = \bigoplus_{j \in J} (\mathcal{A}_{\mathrm{e}} \otimes \mathcal{A}_j)$
back to $\mathcal{V} = \bigoplus_{j \in J} \mathcal{V}_j$. -/
@[expose] def hierarchicalDirectSumDecoder [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [∀ j, Fintype (I_sj j)] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)) :
    PiLp 2 (fun j ↦ EuclideanSpace ℂ (I_p × I_sj j)) →ₗ[ℂ] PiLp 2 V_j :=
  directSumOp (fun j ↦ localClusterDecoder (κ j) (S j))

/-- Definitional expansion of `hierarchicalDirectSumDecoder`. -/
lemma hierarchicalDirectSumDecoder_def [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [∀ j, Fintype (I_sj j)] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)) :
    hierarchicalDirectSumDecoder κ S = directSumOp (fun j ↦ localClusterDecoder (κ j) (S j)) := rfl

/-- Componentwise evaluation of `hierarchicalDirectSumDecoder κ S` at cluster $j \in J$. -/
@[simp, grind =]
lemma hierarchicalDirectSumDecoder_apply [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [∀ j, Fintype (I_sj j)] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j))
    (w : PiLp 2 (fun j ↦ EuclideanSpace ℂ (I_p × I_sj j))) (j : J) :
    (hierarchicalDirectSumDecoder κ S w).ofLp j = localClusterDecoder (κ j) (S j) (w.ofLp j) := rfl

/-- **Global isometry of the direct-sum hierarchical encoder**: when each cluster prefix $\kappa_j$
is normalized and each cluster suffix encoder $S_j$ satisfies $S_j^\dagger S_j = I_{\mathcal{V}_j}$,
the global hierarchical encoder $\widehat{C} = \bigoplus_{j \in J} \widehat{C}_j$ preserves inner
products on $\mathcal{V} = \bigoplus_{j \in J} \mathcal{V}_j$. -/
theorem inner_hierarchicalDirectSumEncoder [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [∀ j, Fintype (I_sj j)] {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)}
    (hκ : ∀ j, IsNormalizedState (κ j)) (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    (u v : PiLp 2 V_j) :
    ⟪hierarchicalDirectSumEncoder κ S u, hierarchicalDirectSumEncoder κ S v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [hierarchicalDirectSumEncoder_def, inner_directSumOp, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact inner_localClusterEncoder (hκ j) (hS j) (u.ofLp j) (v.ofLp j)

/-- Under the hypotheses of `inner_hierarchicalDirectSumEncoder`, the global direct-sum
hierarchical encoder $\widehat{C}$ preserves norms on $\bigoplus_{j \in J} \mathcal{V}_j$. -/
theorem norm_hierarchicalDirectSumEncoder [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [∀ j, Fintype (I_sj j)] {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)}
    (hκ : ∀ j, IsNormalizedState (κ j)) (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    (v : PiLp 2 V_j) : ‖hierarchicalDirectSumEncoder κ S v‖ = ‖v‖ := by
  have hsq : ‖hierarchicalDirectSumEncoder κ S v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_hierarchicalDirectSumEncoder hκ hS,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The global block-diagonal hierarchical decoder $\widehat{D} = \bigoplus_{j \in J} \widehat{D}_j$
is the Hilbert-space adjoint $\widehat{C}^\dagger$ of `hierarchicalDirectSumEncoder κ S`. -/
theorem hierarchicalDirectSumDecoder_eq_adjoint [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [∀ j, Fintype (I_sj j)] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)) :
    hierarchicalDirectSumDecoder κ S = (hierarchicalDirectSumEncoder κ S).adjoint := by
  rw [hierarchicalDirectSumDecoder_def, hierarchicalDirectSumEncoder_def, adjoint_directSumOp]; rfl

/-- **Global left-inverse decodability**: when each cluster prefix $\kappa_j$ is normalized and
each cluster suffix encoder $S_j$ satisfies $S_j^\dagger S_j = I_{\mathcal{V}_j}$, the global
hierarchical decoder and encoder satisfy $\widehat{D} \circ \widehat{C} = I_{\mathcal{V}}$. -/
theorem hierarchicalDirectSumDecoder_comp_hierarchicalDirectSumEncoder
    [∀ j, FiniteDimensional ℂ (V_j j)] [Fintype I_p] [∀ j, Fintype (I_sj j)]
    {κ : J → EuclideanSpace ℂ I_p} {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)}
    (hκ : ∀ j, IsNormalizedState (κ j)) (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id) :
    hierarchicalDirectSumDecoder κ S ∘ₗ hierarchicalDirectSumEncoder κ S = LinearMap.id := by
  rw [hierarchicalDirectSumDecoder_def, hierarchicalDirectSumEncoder_def, directSumOp_comp]
  have hcomp :
      (fun j ↦ localClusterDecoder (κ j) (S j) ∘ₗ localClusterEncoder (κ j) (S j)) =
        fun j ↦ (LinearMap.id : V_j j →ₗ[ℂ] V_j j) :=
    funext fun j ↦ localClusterDecoder_comp_localClusterEncoder (hκ j) (hS j)
  rw [hcomp, directSumOp_id]

/-- Pointwise global state reconstruction: $\widehat{D}(\widehat{C}(v)) = v$ for every
$v \in \bigoplus_{j \in J} \mathcal{V}_j$. -/
theorem hierarchicalDirectSumDecoder_encode
    [∀ j, FiniteDimensional ℂ (V_j j)] [Fintype I_p] [∀ j, Fintype (I_sj j)]
    {κ : J → EuclideanSpace ℂ I_p} {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)}
    (hκ : ∀ j, IsNormalizedState (κ j)) (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    (v : PiLp 2 V_j) :
    hierarchicalDirectSumDecoder κ S (hierarchicalDirectSumEncoder κ S v) = v :=
  DFunLike.congr_fun (hierarchicalDirectSumDecoder_comp_hierarchicalDirectSumEncoder hκ hS) v

/-- **Global unique decodability**: when each cluster prefix $\kappa_j$ is normalized and each
cluster suffix encoder $S_j$ satisfies $S_j^\dagger S_j = I_{\mathcal{V}_j}$, the global
hierarchical encoder $\widehat{C}$ is injective ($\widehat{C}v = \widehat{C}v' \implies v = v'$). -/
theorem injective_hierarchicalDirectSumEncoder
    [∀ j, FiniteDimensional ℂ (V_j j)] [Fintype I_p] [∀ j, Fintype (I_sj j)]
    {κ : J → EuclideanSpace ℂ I_p} {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)}
    (hκ : ∀ j, IsNormalizedState (κ j)) (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id) :
    Function.Injective (hierarchicalDirectSumEncoder κ S) :=
  Function.LeftInverse.injective (hierarchicalDirectSumDecoder_encode hκ hS)

/-- Combined-space hierarchical encoder mapping
$\mathcal{V} = \bigoplus_{j \in J} \mathcal{V}_j$ into a single shared product address Hilbert
space `EuclideanSpace ℂ (I_p × I_s)` via $v \mapsto \sum_{j \in J} \widehat{C}_j(v_j)$. -/
@[expose] def hierarchicalCombinedEncoder [Fintype J] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    PiLp 2 V_j →ₗ[ℂ] EuclideanSpace ℂ (I_p × I_s) where
  toFun v := ∑ j : J, localClusterEncoder (κ j) (S j) (v.ofLp j)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

/-- Definitional action of `hierarchicalCombinedEncoder`. -/
lemma hierarchicalCombinedEncoder_def [Fintype J] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s) (v : PiLp 2 V_j) :
    hierarchicalCombinedEncoder κ S v = ∑ j : J, localClusterEncoder (κ j) (S j) (v.ofLp j) := rfl

/-- Evaluating `hierarchicalCombinedEncoder κ S` on $v \in \bigoplus_{j \in J} \mathcal{V}_j$. -/
@[simp, grind =]
lemma hierarchicalCombinedEncoder_apply [Fintype J] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s) (v : PiLp 2 V_j) :
    hierarchicalCombinedEncoder κ S v = ∑ j : J, tensorState (κ j) (S j (v.ofLp j)) := rfl

/-- Combined-space hierarchical decoder defined as the Hilbert-space adjoint
$(\mathrm{hierarchicalCombinedEncoder}\,\kappa\,S)^\dagger$, recovering all cluster components
from the shared prefix-suffix address space without classical side-channel communication of the
cluster index $j$. -/
@[expose] def hierarchicalCombinedDecoder [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [Fintype I_s] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    EuclideanSpace ℂ (I_p × I_s) →ₗ[ℂ] PiLp 2 V_j :=
  (hierarchicalCombinedEncoder κ S).adjoint

/-- Definitional unfolding of `hierarchicalCombinedDecoder`. -/
lemma hierarchicalCombinedDecoder_def [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [Fintype I_s] (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s) :
    hierarchicalCombinedDecoder κ S = (hierarchicalCombinedEncoder κ S).adjoint := rfl

/-- The $j$-th cluster component of `hierarchicalCombinedDecoder κ S w` is obtained by applying the
local cluster decoder `localClusterDecoder (κ j) (S j)` to $w$. -/
@[simp, grind =]
theorem hierarchicalCombinedDecoder_apply [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [Fintype I_s]
    (κ : J → EuclideanSpace ℂ I_p)
    (S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s)
    (w : EuclideanSpace ℂ (I_p × I_s)) (j : J) :
    (hierarchicalCombinedDecoder κ S w).ofLp j = localClusterDecoder (κ j) (S j) w := by
  have heq : hierarchicalCombinedDecoder κ S w =
      WithLp.toLp 2 (fun j ↦ localClusterDecoder (κ j) (S j) w) := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [hierarchicalCombinedDecoder_def, LinearMap.adjoint_inner_right,
      hierarchicalCombinedEncoder_def, sum_inner]
    simp only [PiLp.inner_apply, localClusterDecoder_def, LinearMap.adjoint_inner_right]
  exact congr_fun (congr_arg WithLp.ofLp heq) j

/-- **Global isometry of the combined-space hierarchical encoder**: when the cluster prefix states
$\{\kappa_j\}_{j \in J}$ form an orthonormal family (`Orthonormal ℂ κ`) and each cluster suffix
encoder satisfies $S_j^\dagger S_j = I_{\mathcal{V}_j}$, the combined-space hierarchical encoder
maps distinct cluster subspaces into mutually orthogonal address subspaces and preserves inner
products globally on $\bigoplus_{j \in J} \mathcal{V}_j$. -/
theorem inner_hierarchicalCombinedEncoder [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [Fintype I_s]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : Orthonormal ℂ κ)
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    (u v : PiLp 2 V_j) :
    ⟪hierarchicalCombinedEncoder κ S u, hierarchicalCombinedEncoder κ S v⟫_ℂ = ⟪u, v⟫_ℂ := by
  classical
  rw [hierarchicalCombinedEncoder_def, hierarchicalCombinedEncoder_def, sum_inner]
  simp_rw [inner_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · exact inner_localClusterEncoder ((isNormalizedState_iff (κ j)).mpr (hκ.1 j)) (hS j)
      (u.ofLp j) (v.ofLp j)
  · intro j' _ hjj'
    exact inner_localClusterEncoder_of_inner_eq_zero (hκ.2 (Ne.symm hjj'))
      (S j) (S j') (u.ofLp j) (v.ofLp j')
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Under the hypotheses of `inner_hierarchicalCombinedEncoder`, `hierarchicalCombinedEncoder κ S`
preserves norms on $\bigoplus_{j \in J} \mathcal{V}_j$. -/
theorem norm_hierarchicalCombinedEncoder [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)]
    [Fintype I_p] [Fintype I_s]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : Orthonormal ℂ κ)
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    (v : PiLp 2 V_j) :
    ‖hierarchicalCombinedEncoder κ S v‖ = ‖v‖ := by
  have hsq : ‖hierarchicalCombinedEncoder κ S v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_hierarchicalCombinedEncoder hκ hS,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Side-channel-free global decoding in the shared prefix-suffix address space**: when the
cluster prefix states $\{\kappa_j\}_{j \in J}$ are orthonormal and each $S_j$ satisfies
$S_j^\dagger S_j = I_{\mathcal{V}_j}$, the adjoint decoder `hierarchicalCombinedDecoder κ S`
satisfies $\widehat{D}_{\mathrm{comb}} \circ \widehat{C}_{\mathrm{comb}} = I_{\mathcal{V}}$. -/
theorem hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder
    [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)] [Fintype I_p] [Fintype I_s]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : Orthonormal ℂ κ)
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id) :
    hierarchicalCombinedDecoder κ S ∘ₗ hierarchicalCombinedEncoder κ S = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [LinearMap.comp_apply, hierarchicalCombinedDecoder_def, LinearMap.adjoint_inner_right,
    inner_hierarchicalCombinedEncoder hκ hS, LinearMap.id_apply]

/-- Pointwise side-channel-free state recovery in the shared prefix-suffix address space. -/
theorem hierarchicalCombinedDecoder_encode
    [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)] [Fintype I_p] [Fintype I_s]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : Orthonormal ℂ κ)
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    (v : PiLp 2 V_j) :
    hierarchicalCombinedDecoder κ S (hierarchicalCombinedEncoder κ S v) = v :=
  DFunLike.congr_fun (hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder hκ hS) v

/-- Unique decodability of `hierarchicalCombinedEncoder` in the shared prefix-suffix address
space when the cluster prefixes $\{\kappa_j\}_{j \in J}$ are orthonormal. -/
theorem injective_hierarchicalCombinedEncoder
    [Fintype J] [∀ j, FiniteDimensional ℂ (V_j j)] [Fintype I_p] [Fintype I_s]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : Orthonormal ℂ κ)
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id) :
    Function.Injective (hierarchicalCombinedEncoder κ S) :=
  Function.LeftInverse.injective (hierarchicalCombinedDecoder_encode hκ hS)

end GlobalHierarchicalCoding

/-! ### Source ensemble density operators, spectral canonical probabilities, and prefix-free
codes -/

section SpectralSourceCoding

variable {I ι H V_H A_H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H]
  [NormedAddCommGroup A_H] [InnerProductSpace ℂ A_H]

/-- Source message ensemble operator $\rho = \sum_{i \in I} p(i)\,|v_i\rangle\langle v_i|$
associated with a discrete quantum source ensemble $\{(p(i), |v_i\rangle)\}_{i \in I}$. -/
@[expose] def sourceEnsembleDensity [Fintype I] (p : I → ℝ) (v : I → H) : H →ₗ[ℂ] H :=
  ∑ i : I, (p i : ℂ) • ketBraProj (v i)

/-- Definitional expansion of `sourceEnsembleDensity`. -/
lemma sourceEnsembleDensity_def [Fintype I] (p : I → ℝ) (v : I → H) :
    sourceEnsembleDensity p v = ∑ i : I, (p i : ℂ) • ketBraProj (v i) := rfl

/-- Pointwise evaluation of `sourceEnsembleDensity p v` on a vector $x \in H$. -/
@[simp, grind =]
lemma sourceEnsembleDensity_apply [Fintype I] (p : I → ℝ) (v : I → H) (x : H) :
    sourceEnsembleDensity p v x = ∑ i : I, (p i : ℂ) • (⟪v i, x⟫_ℂ • v i) := by
  simp [sourceEnsembleDensity_def, LinearMap.sum_apply]

/-- For any real weights $p : I \to \mathbb{R}$ and states $v : I \to H$,
`sourceEnsembleDensity p v` is symmetric (`LinearMap.IsSymmetric`). -/
theorem isSymmetric_sourceEnsembleDensity [Fintype I] (p : I → ℝ) (v : I → H) :
    (sourceEnsembleDensity p v).IsSymmetric := by
  intro x y
  simp only [sourceEnsembleDensity_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_conj_symm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- When all source probabilities satisfy $p(i) \ge 0$, `sourceEnsembleDensity p v` is positive
semidefinite (`LinearMap.IsPositive`). -/
theorem isPositive_sourceEnsembleDensity [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (v : I → H) :
    (sourceEnsembleDensity p v).IsPositive := by
  refine ⟨isSymmetric_sourceEnsembleDensity p v, fun x ↦ ?_⟩
  simp only [sourceEnsembleDensity_apply, sum_inner, inner_smul_left, Complex.conj_ofReal,
    ← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, map_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (Complex.normSq_nonneg _)

/-- On a finite-dimensional complex inner product space $H$, the algebraic trace of
`sourceEnsembleDensity p v` equals $\sum_{i \in I} p(i)\,\|v_i\|^2$. -/
theorem trace_sourceEnsembleDensity [Fintype I] [FiniteDimensional ℂ H]
    (p : I → ℝ) (v : I → H) :
    LinearMap.trace ℂ H (sourceEnsembleDensity p v) =
      ∑ i : I, (p i : ℂ) * (‖v i‖ : ℂ) ^ 2 := by
  rw [sourceEnsembleDensity_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, trace_ketBraProj, smul_eq_mul]

/-- If $p : I \to \mathbb{R}$ is a probability distribution ($p(i) \ge 0$ and $\sum_i p(i) = 1$)
and each source state $v_i \in H$ is normalized ($\|v_i\| = 1$), then `sourceEnsembleDensity p v`
is a density operator (`IsDensityOperator`). -/
theorem isDensityOperator_sourceEnsembleDensity [Fintype I] [FiniteDimensional ℂ H]
    {p : I → ℝ} {v : I → H}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1)
    (hv : ∀ i, IsNormalizedState (v i)) :
    IsDensityOperator (sourceEnsembleDensity p v) := by
  rw [isDensityOperator_iff]
  refine ⟨isPositive_sourceEnsembleDensity hp_nonneg v, ?_⟩
  rw [trace_sourceEnsembleDensity]
  have hnorm : ∀ i : I, (p i : ℂ) * (‖v i‖ : ℂ) ^ 2 = (p i : ℂ) := fun i ↦ by
    rw [(isNormalizedState_iff (v i)).mp (hv i)]; simp
  simp_rw [hnorm, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]

/-- Canonical spectral coding probability
$p(\omega) := \mathrm{Re}\langle \omega, \rho\omega \rangle_{\mathbb{C}}$ assigned by a source
density operator $\rho : H \to_{\mathbb{C}} H$ to a basis vector $\omega \in H$. -/
@[expose] def canonicalEigenProb (ρ : H →ₗ[ℂ] H) (ω : H) : ℝ :=
  (⟪ω, ρ ω⟫_ℂ).re

/-- Definitional expansion of `canonicalEigenProb`. -/
lemma canonicalEigenProb_def (ρ : H →ₗ[ℂ] H) (ω : H) :
    canonicalEigenProb ρ ω = (⟪ω, ρ ω⟫_ℂ).re := rfl

/-- Evaluating `canonicalEigenProb ρ ω` returns
$\mathrm{Re}\langle \omega, \rho\omega \rangle_{\mathbb{C}}$. -/
@[simp, grind =]
lemma canonicalEigenProb_apply (ρ : H →ₗ[ℂ] H) (ω : H) :
    canonicalEigenProb ρ ω = (⟪ω, ρ ω⟫_ℂ).re := rfl

/-- For any positive operator $\rho : H \to_{\mathbb{C}} H$ and vector $\omega \in H$,
`canonicalEigenProb ρ ω` is nonnegative. -/
theorem canonicalEigenProb_nonneg_of_isPositive {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (ω : H) :
    0 ≤ canonicalEigenProb ρ ω :=
  (Complex.nonneg_iff.mp (hρ.inner_nonneg_right ω)).1

/-- For any density operator $\rho$ and any vector $b_k$ of an orthonormal basis $b$, the canonical
spectral probability `canonicalEigenProb ρ (b k)` is nonnegative. -/
theorem canonicalEigenProb_nonneg [Fintype ι]
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (b : OrthonormalBasis ι ℂ H) (k : ι) :
    0 ≤ canonicalEigenProb ρ (b k) :=
  canonicalEigenProb_nonneg_of_isPositive hρ.isPositive (b k)

/-- For any density operator $\rho$ on a finite-dimensional complex inner product space $H$ and any
orthonormal basis $b : \mathrm{OrthonormalBasis}\,\iota\,\mathbb{C}\,H$, the canonical spectral
probabilities sum to unity: $\sum_{k \in \iota} p(b_k) = 1$. -/
theorem sum_canonicalEigenProb_eq_one [Fintype ι]
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (b : OrthonormalBasis ι ℂ H) :
    ∑ k : ι, canonicalEigenProb ρ (b k) = 1 := by
  classical
  have htr := LinearMap.trace_eq_sum_inner ρ b
  have hre := congr_arg Complex.re htr
  rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at hre
  exact hre.symm

/-- When $\omega \in H$ is a normalized eigenvector of $\rho$ with real eigenvalue $\mu$
($\rho\omega = \mu \omega$), the canonical spectral probability equals the eigenvalue:
$p(\omega) = \langle \omega, \rho\omega \rangle = \mu$. -/
theorem canonicalEigenProb_of_eigenvector {ρ : H →ₗ[ℂ] H} {ω : H} {μ : ℝ}
    (hω : IsNormalizedState ω) (heig : ρ ω = (μ : ℂ) • ω) :
    canonicalEigenProb ρ ω = μ := by
  rw [canonicalEigenProb_apply, heig, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (isNormalizedState_iff ω).mp hω]
  simp

/-- When an orthonormal basis vector $b_k$ is an eigenvector of $\rho$ with real eigenvalue
$\mu$ ($\rho(b_k) = \mu b_k$), `canonicalEigenProb ρ (b k) = μ`. -/
theorem canonicalEigenProb_orthonormalBasis_of_eigenvector [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (k : ι) {ρ : H →ₗ[ℂ] H} {μ : ℝ}
    (heig : ρ (b k) = (μ : ℂ) • b k) :
    canonicalEigenProb ρ (b k) = μ :=
  canonicalEigenProb_of_eigenvector ((isNormalizedState_iff (b k)).mpr (b.orthonormal.1 k)) heig

/-- Discrete probability mass function `PMF ι` of canonical spectral coding probabilities
$k \mapsto \mathrm{ENNReal.ofReal}(\langle b_k, \rho b_k \rangle)$ induced by a density operator
$\rho$ and an orthonormal basis $b : \mathrm{OrthonormalBasis}\,\iota\,\mathbb{C}\,H$. -/
@[expose] def canonicalEigenPMF [Fintype ι]
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (b : OrthonormalBasis ι ℂ H) : PMF ι :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (canonicalEigenProb ρ (b k))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ canonicalEigenProb_nonneg hρ b k),
      sum_canonicalEigenProb_eq_one hρ b, ENNReal.ofReal_one])

/-- Pointwise evaluation of `canonicalEigenPMF hρ b` at basis index $k \in \iota$. -/
@[simp, grind =]
lemma canonicalEigenPMF_apply [Fintype ι]
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (b : OrthonormalBasis ι ℂ H) (k : ι) :
    canonicalEigenPMF hρ b k = ENNReal.ofReal (canonicalEigenProb ρ (b k)) := rfl

/-- Basis-to-codeword linear operator $\sum_{k \in \iota} |c_k\rangle\langle\omega_k|$ sending
$v \in V_H$ to $\sum_{k \in \iota} \langle \omega_k, v \rangle_{\mathbb{C}} \bullet c_k \in A_H$,
modeling both the prefix encoding operator $K = \sum_k |\kappa(\omega_k)\rangle\langle\omega_k|$
and the intra-cluster suffix encoding operators
$S_j = \sum_k |\sigma_j(\varphi_{j,k})\rangle\langle\varphi_{j,k}|$. -/
@[expose] def basisCodeIsometry [Fintype ι] (ω : ι → V_H) (c : ι → A_H) : V_H →ₗ[ℂ] A_H where
  toFun v := ∑ k : ι, ⟪ω k, v⟫_ℂ • c k
  map_add' _ _ := by simp [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [inner_smul_right, mul_smul, Finset.smul_sum]

/-- Definitional action of `basisCodeIsometry`. -/
lemma basisCodeIsometry_def [Fintype ι] (ω : ι → V_H) (c : ι → A_H) (v : V_H) :
    basisCodeIsometry ω c v = ∑ k : ι, ⟪ω k, v⟫_ℂ • c k := rfl

/-- Evaluating `basisCodeIsometry ω c` on $v \in V_H$. -/
@[simp, grind =]
lemma basisCodeIsometry_apply [Fintype ι] (ω : ι → V_H) (c : ι → A_H) (v : V_H) :
    basisCodeIsometry ω c v = ∑ k : ι, ⟪ω k, v⟫_ℂ • c k := rfl

/-- When the source states $\{\omega_k\}_{k \in \iota}$ are orthonormal, `basisCodeIsometry ω c`
maps each basis state $\omega_k$ to its assigned codeword state $c_k$. -/
theorem basisCodeIsometry_apply_basis [Fintype ι] {ω : ι → V_H} (hω : Orthonormal ℂ ω)
    (c : ι → A_H) (k : ι) :
    basisCodeIsometry ω c (ω k) = c k := by
  classical
  rw [basisCodeIsometry_apply, Finset.sum_eq_single k]
  · rw [inner_self_eq_norm_sq_to_K, hω.1 k]; simp
  · intro m _ hmk; rw [hω.2 hmk, zero_smul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- When $b : \mathrm{OrthonormalBasis}\,\iota\,\mathbb{C}\,V_H$ is an orthonormal basis of $V_H$
and the target codeword states $\{c_k\}_{k \in \iota}$ form an orthonormal family in $A_H$,
`basisCodeIsometry b c` preserves inner products on $V_H$. -/
theorem inner_basisCodeIsometry [Fintype ι]
    (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H} (hc : Orthonormal ℂ c) (u v : V_H) :
    ⟪basisCodeIsometry b c u, basisCodeIsometry b c v⟫_ℂ = ⟪u, v⟫_ℂ := by
  classical
  rw [basisCodeIsometry_apply, basisCodeIsometry_apply, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  have hsum :
      (∑ k : ι, ∑ m : ι, conj ⟪b k, u⟫_ℂ * (⟪b m, v⟫_ℂ * ⟪c k, c m⟫_ℂ)) =
        ∑ k : ι, ⟪u, b k⟫_ℂ * ⟪b k, v⟫_ℂ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, hc.1 k, inner_conj_symm]; simp
    · intro m _ hmk; rw [hc.2 (Ne.symm hmk), mul_zero, mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hsum, b.sum_inner_mul_inner u v]

/-- On finite-dimensional spaces $V_H$ and $A_H$, the Hilbert-space adjoint of
`basisCodeIsometry ω c` is `basisCodeIsometry c ω`. -/
theorem adjoint_basisCodeIsometry [Fintype ι] [FiniteDimensional ℂ V_H] [FiniteDimensional ℂ A_H]
    (ω : ι → V_H) (c : ι → A_H) :
    (basisCodeIsometry ω c).adjoint = basisCodeIsometry c ω := by
  refine LinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [LinearMap.adjoint_inner_right, basisCodeIsometry_apply, basisCodeIsometry_apply,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- When $b : \mathrm{OrthonormalBasis}\,\iota\,\mathbb{C}\,V_H$ is an orthonormal basis of $V_H$
and the target codeword states $\{c_k\}_{k \in \iota}$ are orthonormal in $A_H$,
`basisCodeIsometry b c` satisfies $(K^\dagger \circ K) = I_{V_H}$. -/
theorem adjoint_comp_basisCodeIsometry [Fintype ι]
    [FiniteDimensional ℂ V_H] [FiniteDimensional ℂ A_H]
    (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H} (hc : Orthonormal ℂ c) :
    (basisCodeIsometry b c).adjoint ∘ₗ basisCodeIsometry b c = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_basisCodeIsometry b hc,
    LinearMap.id_apply]

/-- For a density operator $\rho$ on a finite-dimensional Hilbert space $H$, an orthonormal basis
$b : \mathrm{OrthonormalBasis}\,\iota\,\mathbb{C}\,H$ with strictly positive spectral probabilities
$p(b_k) > 0$, and any finite code alphabet $A$ with $|A| \ge 2$, there exists an injective
prefix-free classical address code $h : \iota \to \mathrm{List}\,A$ whose expected codeword length
under `canonicalEigenPMF hρ b` lies within the Shannon bounds $[H_{|A|}, H_{|A|} + 1)$ and whose
quantum codeword basis kets induce an isometric encoding operator
$K : H \to_{\mathbb{C}} \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Set.range}\,h)$ satisfying
$K^\dagger \circ K = I_H$. -/
theorem exists_prefixFree_spectralAddressCode [FiniteDimensional ℂ H] [Fintype ι]
    {A : Type*} [Fintype A] (hA : 2 ≤ Fintype.card A)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (b : OrthonormalBasis ι ℂ H)
    (hpos : ∀ k : ι, 0 < canonicalEigenProb ρ (b k)) :
    ∃ (h : ι → List A) (_ : Fintype (Set.range h))
      (c : ι → EuclideanSpace ℂ (Set.range h)),
      InformationTheory.IsPrefixFreeCode h ∧
      InformationTheory.pmfEntropyBase (Fintype.card A) (canonicalEigenPMF hρ b) ≤
        InformationTheory.expectedCodeLength (canonicalEigenPMF hρ b) (fun k ↦ (h k).length) ∧
      InformationTheory.expectedCodeLength (canonicalEigenPMF hρ b) (fun k ↦ (h k).length) <
        InformationTheory.pmfEntropyBase (Fintype.card A) (canonicalEigenPMF hρ b) + 1 ∧
      Orthonormal ℂ c ∧
      (basisCodeIsometry b c).adjoint ∘ₗ basisCodeIsometry b c = LinearMap.id := by
  classical
  have hne : ∀ k : ι, canonicalEigenPMF hρ b k ≠ 0 := fun k ↦ by
    rw [canonicalEigenPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hpos k
  obtain ⟨h, hpf, _, hlo, hhi⟩ :=
    InformationTheory.exists_isPrefixFreeCode_shannon_bounds hA hne
  let c : ι → EuclideanSpace ℂ (Set.range h) := fun k ↦
    EuclideanSpace.single (⟨h k, ⟨k, rfl⟩⟩ : Set.range h) (1 : ℂ)
  have hc : Orthonormal ℂ c := by
    refine EuclideanSpace.orthonormal_single.comp _ fun k₁ k₂ heq ↦ ?_
    exact hpf.injective (congr_arg Subtype.val heq)
  exact ⟨h, inferInstance, c, hpf, hlo, hhi, hc, adjoint_comp_basisCodeIsometry b hc⟩

end SpectralSourceCoding

/-! ### Zero-extended form (ZEF) factorization, recovery fidelity, and isometry error -/

section EvaluationMetrics

variable {V_H A_H A₁ A₂ A₃ J I_p I_s : Type*} {V_j : J → Type*} {I_sj : J → Type*}
  [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H] [FiniteDimensional ℂ V_H]
  [NormedAddCommGroup A_H] [InnerProductSpace ℂ A_H] [FiniteDimensional ℂ A_H]
  [NormedAddCommGroup A₁] [InnerProductSpace ℂ A₁] [FiniteDimensional ℂ A₁]
  [NormedAddCommGroup A₂] [InnerProductSpace ℂ A₂]
  [NormedAddCommGroup A₃] [InnerProductSpace ℂ A₃]
  [∀ j, NormedAddCommGroup (V_j j)] [∀ j, InnerProductSpace ℂ (V_j j)]
  [∀ j, FiniteDimensional ℂ (V_j j)]

/-- Zero-extended form (ZEF) suffix encoder factorization $S = P \circ \Gamma \circ \Phi^\dagger$,
where $\Phi : A_1 \to_{\mathbb{C}} V_H$ stacks the orthonormal eigenvectors of the cluster source
matrix as columns, $\Gamma : A_1 \to_{\mathbb{C}} A_2$ embeds basis codewords into zero-padded
fixed-length registers, and $P : A_2 \to_{\mathbb{C}} A_3$ is a row-selection/permutation
isometry. -/
@[expose] def zefEncoder (P : A₂ →ₗ[ℂ] A₃) (Γ : A₁ →ₗ[ℂ] A₂) (Φ : A₁ →ₗ[ℂ] V_H) : V_H →ₗ[ℂ] A₃ :=
  P ∘ₗ Γ ∘ₗ Φ.adjoint

/-- Definitional expansion of `zefEncoder`. -/
lemma zefEncoder_def (P : A₂ →ₗ[ℂ] A₃) (Γ : A₁ →ₗ[ℂ] A₂) (Φ : A₁ →ₗ[ℂ] V_H) :
    zefEncoder P Γ Φ = P ∘ₗ Γ ∘ₗ Φ.adjoint := rfl

/-- Pointwise evaluation of `zefEncoder P Γ Φ` on $v \in V_H$. -/
@[simp, grind =]
lemma zefEncoder_apply (P : A₂ →ₗ[ℂ] A₃) (Γ : A₁ →ₗ[ℂ] A₂) (Φ : A₁ →ₗ[ℂ] V_H) (v : V_H) :
    zefEncoder P Γ Φ v = P (Γ (Φ.adjoint v)) := rfl

/-- When $P^\dagger P = I_{A_2}$, $\Gamma^\dagger \Gamma = I_{A_1}$, and
$\Phi \Phi^\dagger = I_{V_H}$, the ZEF encoder $S = P\Gamma\Phi^\dagger$ is an isometry
($S^\dagger S = I_{V_H}$). -/
theorem adjoint_comp_zefEncoder [FiniteDimensional ℂ A₂] [FiniteDimensional ℂ A₃]
    {P : A₂ →ₗ[ℂ] A₃} {Γ : A₁ →ₗ[ℂ] A₂} {Φ : A₁ →ₗ[ℂ] V_H}
    (hP : P.adjoint ∘ₗ P = LinearMap.id)
    (hΓ : Γ.adjoint ∘ₗ Γ = LinearMap.id)
    (hΦ : Φ ∘ₗ Φ.adjoint = LinearMap.id) :
    (zefEncoder P Γ Φ).adjoint ∘ₗ zefEncoder P Γ Φ = LinearMap.id := by
  have hadj : (zefEncoder P Γ Φ).adjoint = Φ ∘ₗ Γ.adjoint ∘ₗ P.adjoint := by
    rw [zefEncoder_def, LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      LinearMap.comp_assoc]
  have hstep1 :
      (Φ ∘ₗ Γ.adjoint ∘ₗ P.adjoint) ∘ₗ (P ∘ₗ Γ ∘ₗ Φ.adjoint) =
        Φ ∘ₗ (Γ.adjoint ∘ₗ ((P.adjoint ∘ₗ P) ∘ₗ (Γ ∘ₗ Φ.adjoint))) := by ext v; simp
  have hstep2 :
      Φ ∘ₗ (Γ.adjoint ∘ₗ (LinearMap.id ∘ₗ (Γ ∘ₗ Φ.adjoint))) =
        Φ ∘ₗ ((Γ.adjoint ∘ₗ Γ) ∘ₗ Φ.adjoint) := by ext v; simp
  rw [hadj]
  nth_rw 1 [zefEncoder_def]
  rw [hstep1, hP, hstep2, hΓ, LinearMap.id_comp, hΦ]

/-- State recovery fidelity $F(v) := |\langle v, C^\dagger(C v) \rangle_{\mathbb{C}}|^2$ measuring
the accuracy of reconstructing a source state $v \in V_H$ via an encoder
$C : V_H \to_{\mathbb{C}} A_H$ and its adjoint decoder $C^\dagger$. -/
@[expose] def recoveryFidelity (C : V_H →ₗ[ℂ] A_H) (v : V_H) : ℝ :=
  ‖⟪v, C.adjoint (C v)⟫_ℂ‖ ^ 2

/-- Definitional expansion of `recoveryFidelity`. -/
lemma recoveryFidelity_def (C : V_H →ₗ[ℂ] A_H) (v : V_H) :
    recoveryFidelity C v = ‖⟪v, C.adjoint (C v)⟫_ℂ‖ ^ 2 := rfl

/-- Evaluating `recoveryFidelity C v` returns
$\|\langle v, C^\dagger(C v) \rangle_{\mathbb{C}}\|^2$. -/
@[simp, grind =]
lemma recoveryFidelity_apply (C : V_H →ₗ[ℂ] A_H) (v : V_H) :
    recoveryFidelity C v = ‖⟪v, C.adjoint (C v)⟫_ℂ‖ ^ 2 := rfl

/-- The state recovery fidelity $F(v)$ is always nonnegative. -/
theorem recoveryFidelity_nonneg (C : V_H →ₗ[ℂ] A_H) (v : V_H) :
    0 ≤ recoveryFidelity C v :=
  sq_nonneg _

/-- For any isometric encoder $C$ ($C^\dagger C = I_{V_H}$) and any normalized source state
$v \in V_H$ ($\|v\| = 1$), the recovery fidelity equals $1$ ($F(v) = 1$). -/
theorem recoveryFidelity_eq_one {C : V_H →ₗ[ℂ] A_H}
    (hC : C.adjoint ∘ₗ C = LinearMap.id) {v : V_H} (hv : IsNormalizedState v) :
    recoveryFidelity C v = 1 := by
  rw [recoveryFidelity_apply, ← LinearMap.comp_apply, hC, LinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, (isNormalizedState_iff v).mp hv]
  simp

/-- A normalized source state $v \in V_H$ encoded by `localClusterEncoder κ_j S_j` with normalized
prefix $\kappa_j$ and isometric suffix encoder $S_j$ achieves unit recovery fidelity $F(v) = 1$. -/
theorem recoveryFidelity_localClusterEncoder_eq_one [Fintype I_p] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p} {S_j : V_H →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id)
    {v : V_H} (hv : IsNormalizedState v) :
    recoveryFidelity (localClusterEncoder κ_j S_j) v = 1 :=
  recoveryFidelity_eq_one (localClusterDecoder_comp_localClusterEncoder hκ hS) hv

/-- A normalized global source state $v \in \bigoplus_{j \in J} \mathcal{V}_j$ encoded by
`hierarchicalDirectSumEncoder κ S` achieves unit recovery fidelity $F(v) = 1$. -/
theorem recoveryFidelity_hierarchicalDirectSumEncoder_eq_one
    [Fintype J] [Fintype I_p] [∀ j, Fintype (I_sj j)]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)}
    (hκ : ∀ j, IsNormalizedState (κ j))
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    {v : PiLp 2 V_j} (hv : IsNormalizedState v) :
    recoveryFidelity (hierarchicalDirectSumEncoder κ S) v = 1 := by
  refine recoveryFidelity_eq_one ?_ hv
  rw [← hierarchicalDirectSumDecoder_eq_adjoint,
    hierarchicalDirectSumDecoder_comp_hierarchicalDirectSumEncoder hκ hS]

/-- A normalized global source state $v \in \bigoplus_{j \in J} \mathcal{V}_j$ encoded by
`hierarchicalCombinedEncoder κ S` with orthonormal cluster prefixes $\{\kappa_j\}_{j \in J}$
achieves unit recovery fidelity $F(v) = 1$. -/
theorem recoveryFidelity_hierarchicalCombinedEncoder_eq_one
    [Fintype J] [Fintype I_p] [Fintype I_s]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : Orthonormal ℂ κ)
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id)
    {v : PiLp 2 V_j} (hv : IsNormalizedState v) :
    recoveryFidelity (hierarchicalCombinedEncoder κ S) v = 1 :=
  recoveryFidelity_eq_one (hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder hκ hS) hv

/-- A normalized source state $v \in V_H$ encoded by `zefEncoder P Γ Φ` achieves unit recovery
fidelity $F(v) = 1$. -/
theorem recoveryFidelity_zefEncoder_eq_one [FiniteDimensional ℂ A₂] [FiniteDimensional ℂ A₃]
    {P : A₂ →ₗ[ℂ] A₃} {Γ : A₁ →ₗ[ℂ] A₂} {Φ : A₁ →ₗ[ℂ] V_H}
    (hP : P.adjoint ∘ₗ P = LinearMap.id)
    (hΓ : Γ.adjoint ∘ₗ Γ = LinearMap.id)
    (hΦ : Φ ∘ₗ Φ.adjoint = LinearMap.id)
    {v : V_H} (hv : IsNormalizedState v) :
    recoveryFidelity (zefEncoder P Γ Φ) v = 1 :=
  recoveryFidelity_eq_one (adjoint_comp_zefEncoder hP hΓ hΦ) hv

/-- Isometry defect operator $X^\dagger X - I_{V_H} : V_H \to_{\mathbb{C}} V_H$ of a linear
encoder $X : V_H \to_{\mathbb{C}} A_H$. -/
@[expose] def isometryErrorOp (X : V_H →ₗ[ℂ] A_H) : V_H →ₗ[ℂ] V_H :=
  X.adjoint ∘ₗ X - LinearMap.id

/-- Definitional expansion of `isometryErrorOp`. -/
lemma isometryErrorOp_def (X : V_H →ₗ[ℂ] A_H) :
    isometryErrorOp X = X.adjoint ∘ₗ X - LinearMap.id := rfl

/-- Pointwise evaluation of `isometryErrorOp X` on $v \in V_H$. -/
@[simp, grind =]
lemma isometryErrorOp_apply (X : V_H →ₗ[ℂ] A_H) (v : V_H) :
    isometryErrorOp X v = X.adjoint (X v) - v := rfl

/-- Operator-norm isometry error $\epsilon_{\mathrm{iso}}(X) := \|X^\dagger X - I_{V_H}\|_2$ of a
linear encoder $X : V_H \to_{\mathbb{C}} A_H$. -/
@[expose] def isometryError (X : V_H →ₗ[ℂ] A_H) : ℝ :=
  ‖(isometryErrorOp X).toContinuousLinearMap‖

/-- Definitional expansion of `isometryError`. -/
lemma isometryError_def (X : V_H →ₗ[ℂ] A_H) :
    isometryError X = ‖(isometryErrorOp X).toContinuousLinearMap‖ := rfl

/-- The operator-norm isometry error $\epsilon_{\mathrm{iso}}(X)$ is always nonnegative. -/
theorem isometryError_nonneg (X : V_H →ₗ[ℂ] A_H) :
    0 ≤ isometryError X :=
  norm_nonneg _

/-- The operator-norm isometry error $\epsilon_{\mathrm{iso}}(X) = \|X^\dagger X - I\|_2$ vanishes
if and only if $X$ is an isometry ($X^\dagger X = I_{V_H}$). -/
@[simp, grind =]
theorem isometryError_eq_zero_iff (X : V_H →ₗ[ℂ] A_H) :
    isometryError X = 0 ↔ X.adjoint ∘ₗ X = LinearMap.id := by
  rw [isometryError_def, norm_eq_zero, LinearEquiv.map_eq_zero_iff, isometryErrorOp_def,
    sub_eq_zero]

/-- When $\kappa_j$ is normalized and $S_j^\dagger S_j = I$, the local cluster hierarchical encoder
`localClusterEncoder κ_j S_j` has zero isometry error. -/
theorem isometryError_localClusterEncoder_eq_zero [Fintype I_p] [Fintype I_s]
    {κ_j : EuclideanSpace ℂ I_p} {S_j : V_H →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : IsNormalizedState κ_j) (hS : S_j.adjoint ∘ₗ S_j = LinearMap.id) :
    isometryError (localClusterEncoder κ_j S_j) = 0 :=
  (isometryError_eq_zero_iff _).mpr (localClusterDecoder_comp_localClusterEncoder hκ hS)

/-- When every cluster prefix $\kappa_j$ is normalized and every cluster suffix encoder $S_j$
satisfies $S_j^\dagger S_j = I_{\mathcal{V}_j}$, the global direct-sum hierarchical encoder
`hierarchicalDirectSumEncoder κ S` has zero isometry error. -/
theorem isometryError_hierarchicalDirectSumEncoder_eq_zero
    [Fintype J] [Fintype I_p] [∀ j, Fintype (I_sj j)]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ (I_sj j)}
    (hκ : ∀ j, IsNormalizedState (κ j))
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id) :
    isometryError (hierarchicalDirectSumEncoder κ S) = 0 := by
  rw [isometryError_eq_zero_iff, ← hierarchicalDirectSumDecoder_eq_adjoint]
  exact hierarchicalDirectSumDecoder_comp_hierarchicalDirectSumEncoder hκ hS

/-- When the cluster prefixes $\{\kappa_j\}_{j \in J}$ form an orthonormal family and every cluster
suffix encoder satisfies $S_j^\dagger S_j = I_{\mathcal{V}_j}$, the combined-space hierarchical
encoder `hierarchicalCombinedEncoder κ S` has zero isometry error. -/
theorem isometryError_hierarchicalCombinedEncoder_eq_zero
    [Fintype J] [Fintype I_p] [Fintype I_s]
    {κ : J → EuclideanSpace ℂ I_p}
    {S : ∀ j : J, V_j j →ₗ[ℂ] EuclideanSpace ℂ I_s}
    (hκ : Orthonormal ℂ κ)
    (hS : ∀ j, (S j).adjoint ∘ₗ S j = LinearMap.id) :
    isometryError (hierarchicalCombinedEncoder κ S) = 0 :=
  (isometryError_eq_zero_iff _).mpr
    (hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder hκ hS)

/-- When $P^\dagger P = I_{A_2}$, $\Gamma^\dagger \Gamma = I_{A_1}$, and
$\Phi \Phi^\dagger = I_{V_H}$, the zero-extended form encoder `zefEncoder P Γ Φ` has zero isometry
error. -/
theorem isometryError_zefEncoder_eq_zero [FiniteDimensional ℂ A₂] [FiniteDimensional ℂ A₃]
    {P : A₂ →ₗ[ℂ] A₃} {Γ : A₁ →ₗ[ℂ] A₂} {Φ : A₁ →ₗ[ℂ] V_H}
    (hP : P.adjoint ∘ₗ P = LinearMap.id) (hΓ : Γ.adjoint ∘ₗ Γ = LinearMap.id)
    (hΦ : Φ ∘ₗ Φ.adjoint = LinearMap.id) : isometryError (zefEncoder P Γ Φ) = 0 :=
  (isometryError_eq_zero_iff _).mpr (adjoint_comp_zefEncoder hP hΓ hΦ)

end EvaluationMetrics

attribute [nolint defsWithUnderscore]
  ketBraProj PrefixSuffixSpace tensorState tensorLinearMap localClusterEncoder
  localClusterDecoder localProjEncoder localProjDecoder directSumOp hierarchicalDirectSumEncoder
  hierarchicalDirectSumDecoder hierarchicalCombinedEncoder hierarchicalCombinedDecoder
  sourceEnsembleDensity canonicalEigenProb canonicalEigenPMF basisCodeIsometry zefEncoder
  recoveryFidelity isometryErrorOp isometryError

end Papers.arxiv_2607_23510

end

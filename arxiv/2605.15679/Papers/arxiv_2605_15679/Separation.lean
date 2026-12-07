module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2605_15679.Equivalence
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Separability of Equivalent Quadratic Lagrangian Systems

This module formalizes Section 3 of Mattia Scomparin, *Spectral separation of variables from
equivalent Lagrangian systems* (`arXiv:2605.15679v1`): eigenspace bases and orthogonal splitting for
`SpectralFramework`, spectral equivalence conditions, weak (block-wise) spectral separation, full
(coordinatewise) spectral separation when all eigenspaces are one-dimensional, conservation of block
and coordinate energies, and characterization of simple spectrum via orthogonal symmetries commuting
with `A`. All results are proved under standard Lean axioms.

## Main declarations

* `SpectralFramework.eigenspace`, `SpectralFramework.mulVec_blockEmbed`,
  `SpectralFramework.mem_eigenspace_iff_blockCoord_eq_zero`,
  `SpectralFramework.mem_eigenspace_iff_exists_blockEmbed`, `SpectralFramework.eigenspaceEquiv`,
  `SpectralFramework.orthonormal_blockColumns`, `SpectralFramework.finrank_eigenspace`,
  `SpectralFramework.inner_eq_zero_of_mem_eigenspace`,
  `SpectralFramework.sum_eigenspaceEquiv_blockCoord`.
* `SpectralFramework.grad_eq_iff_spectral_partialDeriv`,
  `SpectralFramework.spectral_partialDeriv_of_sameEulerLagrangeEqs`,
  `SpectralFramework.sameEulerLagrangeEqs_iff_spectral_partialDeriv`.
* `hessianMatrix_spectralPotential_eq_zero_of_block_ne`,
  `partialDeriv_spectralPotential_eq_blockEmbed`, `weak_spectral_separation`,
  `weak_spectral_separation_of_sameEulerLagrangeEqs`.
* `SpectralFramework.forall_finrank_eigenspace_eq_one_iff_card`,
  `SpectralFramework.forall_card_blockIdx_eq_one_iff_bijective`,
  `SpectralFramework.injective_eigenvalue_of_bijective_block`,
  `SpectralFramework.injective_eigenvalue_iff_forall_finrank_eq_one`,
  `full_spectral_separation_with_const`, `full_spectral_separation`,
  `injective_eigenvalue_iff_orthogonal_commutant_diagonal`.

## Source correspondence

* Section 3 (`sec:sep`), Definition 3.1 (`def:spectral`), Proposition 3.2 (`theo:eq_statmnt`),
  Theorem 3.3 (`th:weak`, `eq:weak-potentials`, `eq:weak-eom`, `eq:weak-energies`), Theorem 3.4
  (`th:strong`, `eq:strong-potentials`, `eq:strong-eom`, `eq:strong-energies`), Remark 3.5 on
  orthogonal symmetries, and Figure 1 (`fig:block-separation`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2605_15679/Errata.lean`.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

namespace SpectralFramework

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

private lemma diag_eq_eigenvalue (F : SpectralFramework A) :
    F.Qᵀ * A * F.Q = Matrix.diagonal F.eigenvalue := by
  rw [F.diag_eq,
    show F.eigval ∘ F.block = F.eigenvalue from funext fun i ↦ (F.eigenvalue_def i).symm]

private lemma mul_Q_eq_Q_mul_diagonal (F : SpectralFramework A) :
    A * F.Q = F.Q * Matrix.diagonal F.eigenvalue := by
  have hQ : F.Q * F.Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp F.Q_mem_orthogonal
  calc
    A * F.Q = (F.Q * F.Qᵀ) * (A * F.Q) := by rw [hQ, Matrix.one_mul]
    _ = F.Q * (F.Qᵀ * A * F.Q) := by simp only [Matrix.mul_assoc]
    _ = F.Q * Matrix.diagonal F.eigenvalue := by rw [F.diag_eq_eigenvalue]

private lemma transpose_Q_mul_eq_diagonal_mul_transpose_Q (F : SpectralFramework A) :
    F.Qᵀ * A = Matrix.diagonal F.eigenvalue * F.Qᵀ := by
  have hQ : F.Q * F.Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp F.Q_mem_orthogonal
  calc
    F.Qᵀ * A = (F.Qᵀ * A) * (F.Q * F.Qᵀ) := by rw [hQ, Matrix.mul_one]
    _ = (F.Qᵀ * A * F.Q) * F.Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal F.eigenvalue * F.Qᵀ := by rw [F.diag_eq_eigenvalue]

/-- The `k`-th eigenspace `{q ∈ ℝ^n | A q = λ_k q}` associated with `F.eigval k`. -/
noncomputable def eigenspace (F : SpectralFramework A) (k : Fin F.numBlocks) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {q | A *ᵥ q.ofLp = F.eigval k • q.ofLp}
  add_mem' {u v} hu hv := by
    change A *ᵥ (u + v).ofLp = F.eigval k • (u + v).ofLp
    rw [WithLp.ofLp_add, Matrix.mulVec_add, hu, hv, smul_add]
  zero_mem' := by
    change A *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp =
      F.eigval k • (0 : EuclideanSpace ℝ (Fin n)).ofLp; simp
  smul_mem' c {u} hu := by
    change A *ᵥ (c • u).ofLp = F.eigval k • (c • u).ofLp
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hu, smul_comm]

/-- Definitional carrier of `SpectralFramework.eigenspace`. -/
theorem eigenspace_def (F : SpectralFramework A) (k : Fin F.numBlocks) :
    (F.eigenspace k : Set (EuclideanSpace ℝ (Fin n))) =
      {q | A *ᵥ q.ofLp = F.eigval k • q.ofLp} := by rfl

/-- Membership in `F.eigenspace k` is equivalent to `A *ᵥ q.ofLp = F.eigval k • q.ofLp`. -/
@[simp] theorem mem_eigenspace_iff (F : SpectralFramework A) (k : Fin F.numBlocks)
    (q : EuclideanSpace ℝ (Fin n)) :
    q ∈ F.eigenspace k ↔ A *ᵥ q.ofLp = F.eigval k • q.ofLp := by rfl

/-- Mapping `k`-th block coordinates via `F.Q` lands in `F.eigenspace k`. -/
theorem mulVec_blockEmbed (F : SpectralFramework A) (k : Fin F.numBlocks)
    (y : EuclideanSpace ℝ (F.BlockIdx k)) :
    mulVecCLM F.Q (F.blockEmbed k y) ∈ F.eigenspace k := by
  rw [mem_eigenspace_iff, mulVecCLM_apply_ofLp, Matrix.mulVec_mulVec, F.mul_Q_eq_Q_mul_diagonal,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1; ext i; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, F.eigenvalue_apply,
    F.blockEmbed_apply_coord]; split_ifs with hi <;> [rw [hi]; ring]

private lemma eq_blockEmbed_of_blockCoord_eq_zero (F : SpectralFramework A) (k : Fin F.numBlocks)
    {x : EuclideanSpace ℝ (Fin n)} (hzero : ∀ l ≠ k, F.blockCoord l x = 0) :
    F.blockEmbed k (F.blockCoord k x) = x := by
  conv_rhs => rw [← F.sum_blockEmbed_blockCoord x]
  symm; refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
  rw [hzero l hlk, map_zero]

/-- A vector `q` lies in `F.eigenspace k` iff all spectral block coordinates `l ≠ k` vanish. -/
theorem mem_eigenspace_iff_blockCoord_eq_zero (F : SpectralFramework A) (k : Fin F.numBlocks)
    (q : EuclideanSpace ℝ (Fin n)) :
    q ∈ F.eigenspace k ↔ ∀ l ≠ k, F.blockCoord l (spectralCoord F.Q q) = 0 := by
  refine ⟨fun hq l hlk ↦ ?_, fun hzero ↦ ?_⟩
  · have hmul := congrArg (fun v ↦ F.Qᵀ *ᵥ v) ((F.mem_eigenspace_iff k q).mp hq)
    rw [Matrix.mulVec_mulVec, F.transpose_Q_mul_eq_diagonal_mul_transpose_Q,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hmul
    ext ⟨i, hi⟩; rw [F.blockCoord_apply_coord, WithLp.ofLp_zero, Pi.zero_apply,
      spectralCoord_apply_ofLp]
    have hi_eq := congrFun hmul i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, F.eigenvalue_apply, hi] at hi_eq
    exact (mul_eq_zero.mp (show (F.eigval l - F.eigval k) * (F.Qᵀ *ᵥ q.ofLp) i = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr (F.eigval_injective.ne hlk))
  · have hq : mulVecCLM F.Q (F.blockEmbed k (F.blockCoord k (spectralCoord F.Q q))) = q := by
      rw [F.eq_blockEmbed_of_blockCoord_eq_zero k hzero, mulVecCLM_spectralCoord F.Q_mem_orthogonal]
    exact hq ▸ F.mulVec_blockEmbed k _

/-- `q ∈ F.eigenspace k` iff `q` is the image under `F.Q` of a vector supported on block `k`. -/
theorem mem_eigenspace_iff_exists_blockEmbed (F : SpectralFramework A) (k : Fin F.numBlocks)
    (q : EuclideanSpace ℝ (Fin n)) :
    q ∈ F.eigenspace k ↔
      ∃ y : EuclideanSpace ℝ (F.BlockIdx k), mulVecCLM F.Q (F.blockEmbed k y) = q := by
  refine ⟨fun hq ↦ ⟨F.blockCoord k (spectralCoord F.Q q), ?_⟩,
    fun ⟨y, hy⟩ ↦ hy ▸ F.mulVec_blockEmbed k y⟩
  rw [F.eq_blockEmbed_of_blockCoord_eq_zero k
    ((F.mem_eigenspace_iff_blockCoord_eq_zero k q).mp hq),
    mulVecCLM_spectralCoord F.Q_mem_orthogonal]

/-- Linear isometric equivalence between `EuclideanSpace ℝ (F.BlockIdx k)` and `F.eigenspace k`. -/
noncomputable def eigenspaceEquiv (F : SpectralFramework A) (k : Fin F.numBlocks) :
    EuclideanSpace ℝ (F.BlockIdx k) ≃ₗᵢ[ℝ] F.eigenspace k where
  toFun y := ⟨mulVecCLM F.Q (F.blockEmbed k y), F.mulVec_blockEmbed k y⟩
  map_add' y z := by ext1; simp only [Submodule.coe_add, map_add]
  map_smul' c y := by ext1; simp only [SetLike.val_smul, map_smul, RingHom.id_apply]
  invFun q := F.blockCoord k (spectralCoord F.Q q.1)
  left_inv y := by
    dsimp only; rw [spectralCoord_mulVecCLM F.Q_mem_orthogonal, F.blockCoord_blockEmbed_same]
  right_inv q := by
    ext1; dsimp only; rw [F.eq_blockEmbed_of_blockCoord_eq_zero k
      ((F.mem_eigenspace_iff_blockCoord_eq_zero k q.1).mp q.2),
      mulVecCLM_spectralCoord F.Q_mem_orthogonal]
  norm_map' y := by
    change ‖mulVecCLM F.Q (F.blockEmbed k y)‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_mulVecCLM_orthogonal F.Q_mem_orthogonal,
      F.norm_sq_eq_sum_blockCoord (F.blockEmbed k y), Finset.sum_eq_single k]
    · rw [F.blockCoord_blockEmbed_same]
    · intro l _ hlk; rw [F.blockCoord_blockEmbed_ne hlk, norm_zero]; ring
    · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Underlying vector of `F.eigenspaceEquiv k y` in `EuclideanSpace ℝ (Fin n)`. -/
@[simp] theorem eigenspaceEquiv_apply_coe (F : SpectralFramework A) (k : Fin F.numBlocks)
    (y : EuclideanSpace ℝ (F.BlockIdx k)) :
    ((F.eigenspaceEquiv k y : F.eigenspace k) : EuclideanSpace ℝ (Fin n)) =
      mulVecCLM F.Q (F.blockEmbed k y) := by rfl

/-- Inverse of `F.eigenspaceEquiv k` extracts the `k`-th block spectral coordinates. -/
@[simp] theorem eigenspaceEquiv_symm_apply (F : SpectralFramework A) (k : Fin F.numBlocks)
    (q : F.eigenspace k) :
    (F.eigenspaceEquiv k).symm q = F.blockCoord k (spectralCoord F.Q q.1) := by rfl

/-- The columns of `F.Q` indexed by `F.BlockIdx k` form an orthonormal family. -/
theorem orthonormal_blockColumns (F : SpectralFramework A) (k : Fin F.numBlocks) :
    Orthonormal ℝ (fun i : F.BlockIdx k ↦ mulVecCLM F.Q (EuclideanSpace.single i.1 (1 : ℝ))) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_mulVecCLM_orthogonal F.Q_mem_orthogonal, EuclideanSpace.inner_single_right]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]

/-- The dimension of `F.eigenspace k` equals `Fintype.card (F.BlockIdx k)`. -/
theorem finrank_eigenspace (F : SpectralFramework A) (k : Fin F.numBlocks) :
    Module.finrank ℝ (F.eigenspace k) = Fintype.card (F.BlockIdx k) := by
  rw [← (F.eigenspaceEquiv k).toLinearEquiv.finrank_eq, finrank_euclideanSpace]

/-- Vectors belonging to distinct eigenspaces `F.eigenspace k` and `F.eigenspace l`
are orthogonal. -/
theorem inner_eq_zero_of_mem_eigenspace (F : SpectralFramework A) {k l : Fin F.numBlocks}
    (hkl : k ≠ l) {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ F.eigenspace k)
    (hr : r ∈ F.eigenspace l) : inner ℝ q r = 0 := by
  rcases (F.mem_eigenspace_iff_exists_blockEmbed k q).mp hq with ⟨y, rfl⟩
  rcases (F.mem_eigenspace_iff_exists_blockEmbed l r).mp hr with ⟨z, rfl⟩
  rw [inner_mulVecCLM_orthogonal F.Q_mem_orthogonal, EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [star_trivial, F.blockEmbed_apply_coord]
  split_ifs with hik hil
  · exact (hkl (hil.symm.trans hik)).elim
  · ring
  · ring
  · ring

/-- Orthogonal eigenspace decomposition `q = ∑_k eigenspaceEquiv k (blockCoord k (Qᵀ q))`. -/
theorem sum_eigenspaceEquiv_blockCoord (F : SpectralFramework A) (q : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin F.numBlocks,
      ((F.eigenspaceEquiv k (F.blockCoord k (spectralCoord F.Q q)) : F.eigenspace k) :
        EuclideanSpace ℝ (Fin n)) = q := by
  simp only [eigenspaceEquiv_apply_coe, ← map_sum, F.sum_blockEmbed_blockCoord,
    mulVecCLM_spectralCoord F.Q_mem_orthogonal]

/-- `∇Ũ = A ∇U` holds iff `∂_{x_i} Ũ(Q x) = λ_i ∂_{x_i} U(Q x)` for all `x` and `i`. -/
theorem grad_eq_iff_spectral_partialDeriv (F : SpectralFramework A)
    {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U)
    (hUtilde : Differentiable ℝ Utilde) :
    (∀ q, (gradient Utilde q).ofLp = A *ᵥ (gradient U q).ofLp) ↔
      ∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
        F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x :=
  Papers.arxiv_2605_15679.grad_eq_iff_spectral_partialDeriv F.Q_mem_orthogonal
    F.diag_eq_eigenvalue hU hUtilde

/-- `SameEulerLagrangeEqs A U Utilde` implies `∂_{x_i} Ũ(Q x) = λ_i ∂_{x_i} U(Q x)` everywhere. -/
theorem spectral_partialDeriv_of_sameEulerLagrangeEqs (F : SpectralFramework A)
    {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U)
    (hUtilde : Differentiable ℝ Utilde) (hEq : SameEulerLagrangeEqs A U Utilde) :
    ∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
      F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x := by
  refine (F.grad_eq_iff_spectral_partialDeriv hU hUtilde).mp fun q ↦ ?_
  have hq := ((sameEulerLagrangeEqs_iff A U Utilde).mp hEq q (-gradient U q)).mp (by simp)
  rw [WithLp.ofLp_neg, Matrix.mulVec_neg] at hq
  ext i; have hi := congrFun hq i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi; linarith

/-- For invertible `A` and differentiable `U`, `Ũ`, `SameEulerLagrangeEqs A U Utilde` holds iff
`∂_{x_i} Ũ(Q x) = λ_i ∂_{x_i} U(Q x)` for all `x` and `i`. -/
theorem sameEulerLagrangeEqs_iff_spectral_partialDeriv (F : SpectralFramework A)
    (hA : IsUnit A.det) {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Differentiable ℝ U) (hUtilde : Differentiable ℝ Utilde) :
    SameEulerLagrangeEqs A U Utilde ↔
      ∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
        F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x :=
  Papers.arxiv_2605_15679.sameEulerLagrangeEqs_iff_spectral_partialDeriv F.Q_mem_orthogonal
    F.diag_eq_eigenvalue hA hU hUtilde

/-- Every eigenspace of `F` is one-dimensional iff every `F.BlockIdx k` has cardinality one. -/
theorem forall_finrank_eigenspace_eq_one_iff_card (F : SpectralFramework A) :
    (∀ k, Module.finrank ℝ (F.eigenspace k) = 1) ↔ ∀ k, Fintype.card (F.BlockIdx k) = 1 :=
  forall_congr' fun k ↦ by rw [F.finrank_eigenspace k]

/-- Every `F.BlockIdx k` has cardinality one if and only if `F.block` is bijective. -/
theorem forall_card_blockIdx_eq_one_iff_bijective (F : SpectralFramework A) :
    (∀ k, Fintype.card (F.BlockIdx k) = 1) ↔ Function.Bijective F.block := by
  refine ⟨fun hcard ↦ ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩, fun ⟨hinj, hsurj⟩ k ↦ ?_⟩
  · rcases Fintype.card_eq_one_iff.mp (hcard (F.block j)) with ⟨x, hx⟩
    exact congrArg Subtype.val ((hx ⟨i, hij⟩).trans (hx ⟨j, rfl⟩).symm)
  · rcases Fintype.card_eq_one_iff.mp (hcard k) with ⟨⟨i, hi⟩, _⟩; exact ⟨i, hi⟩
  · rcases hsurj k with ⟨i, hi⟩
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨i, hi⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (hinj (hj.trans hi.symm))⟩

/-- Injectivity of `F.eigenvalue` is equivalent to injectivity of `F.block`. -/
theorem injective_eigenvalue_iff_injective_block (F : SpectralFramework A) :
    Function.Injective F.eigenvalue ↔ Function.Injective F.block := by
  refine ⟨fun hinj i j hij ↦ hinj ?_, fun hinj i j hij ↦ ?_⟩
  · rw [F.eigenvalue_apply, F.eigenvalue_apply, hij]
  · rw [F.eigenvalue_apply, F.eigenvalue_apply] at hij; exact hinj (F.eigval_injective hij)

/-- Bijectivity of `F.block` implies that `F.eigenvalue` is injective. -/
theorem injective_eigenvalue_of_bijective_block (F : SpectralFramework A)
    (hb : Function.Bijective F.block) : Function.Injective F.eigenvalue :=
  F.injective_eigenvalue_iff_injective_block.mpr hb.injective

/-- One-dimensionality of every eigenspace block implies injectivity of `F.eigenvalue`. -/
theorem injective_eigenvalue_of_forall_finrank_eq_one (F : SpectralFramework A)
    (hdim : ∀ k, Module.finrank ℝ (F.eigenspace k) = 1) : Function.Injective F.eigenvalue :=
  F.injective_eigenvalue_of_bijective_block (F.forall_card_blockIdx_eq_one_iff_bijective.mp
    (F.forall_finrank_eigenspace_eq_one_iff_card.mp hdim))

/-- When every eigenspace block is nontrivial, `F.eigenvalue` is injective iff every eigenspace
has dimension one. -/
theorem injective_eigenvalue_iff_forall_finrank_eq_one (F : SpectralFramework A)
    (hpos : ∀ k, 0 < Module.finrank ℝ (F.eigenspace k)) :
    Function.Injective F.eigenvalue ↔ ∀ k, Module.finrank ℝ (F.eigenspace k) = 1 := by
  refine ⟨fun hinj ↦ F.forall_finrank_eigenspace_eq_one_iff_card.mpr
    (F.forall_card_blockIdx_eq_one_iff_bijective.mpr
      ⟨F.injective_eigenvalue_iff_injective_block.mp hinj, fun k ↦ ?_⟩),
    F.injective_eigenvalue_of_forall_finrank_eq_one⟩
  have hcard : 0 < Fintype.card (F.BlockIdx k) := by rw [← F.finrank_eigenspace]; exact hpos k
  rcases Fintype.card_pos_iff.mp hcard with ⟨⟨i, hi⟩⟩; exact ⟨i, hi⟩

end SpectralFramework

section SeparationTheorems

variable {n : ℕ}

private lemma euclid_eq_sum_single (w : EuclideanSpace ℝ (Fin n)) :
    w = ∑ j : Fin n, w.ofLp j • EuclideanSpace.single j (1 : ℝ) := by ext m; simp [Pi.single_apply]

private lemma block_energy_conserved {ι : Type*} [Fintype ι] {Φ : EuclideanSpace ℝ ι → ℝ}
    (hΦ : Differentiable ℝ Φ) {x v a : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (ha : ∀ t, a t + gradient Φ (x t) = 0) (s t : ℝ) :
    (1 / 2 : ℝ) * ‖v s‖ ^ 2 + Φ (x s) = (1 / 2 : ℝ) * ‖v t‖ ^ 2 + Φ (x t) := by
  have hd : ∀ r, HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖v u‖ ^ 2 + Φ (x u)) 0 r := fun r ↦ by
    have h1 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖v u‖ ^ 2) (inner ℝ (v r) (a r)) r := by
      simp_rw [← real_inner_self_eq_norm_sq]
      refine (((hv r).inner ℝ (hv r)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      change (1 / 2 : ℝ) * (inner ℝ (v r) (a r) + inner ℝ (a r) (v r)) = inner ℝ (v r) (a r)
      rw [real_inner_comm (a r) (v r)]; ring
    have h2 : HasDerivAt (fun u ↦ Φ (x u)) (inner ℝ (v r) (gradient Φ (x r))) r :=
      ((hΦ (x r)).hasFDerivAt.comp_hasDerivAt r (hx r)).congr_deriv
        (by rw [← inner_gradient_left, real_inner_comm])
    exact (h1.add h2).congr_deriv (by rw [← inner_add_right, ha r, inner_zero_right])
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s t

private lemma coord_energy_conserved {f : ℝ → ℝ} (hf : Differentiable ℝ f) {x v a : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (ha : ∀ t, a t + deriv f (x t) = 0) (s t : ℝ) :
    (1 / 2 : ℝ) * (v s) ^ 2 + f (x s) = (1 / 2 : ℝ) * (v t) ^ 2 + f (x t) := by
  have hd : ∀ r, HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (v u) ^ 2 + f (x u)) 0 r := fun r ↦ by
    have h1 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (v u) ^ 2)
        ((1 / 2 : ℝ) * (a r * v r + v r * a r)) r := by
      simp_rw [sq]; exact ((hv r).mul (hv r)).const_mul (1 / 2 : ℝ)
    refine (h1.add ((hf (x r)).hasDerivAt.comp r (hx r))).congr_deriv ?_
    have har := ha r; linear_combination v r * har
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s t

/-- Mixed second partial derivatives of both spectral potentials vanish between distinct blocks. -/
theorem hessianMatrix_spectralPotential_eq_zero_of_block_ne {A : Matrix (Fin n) (Fin n) ℝ}
    (F : SpectralFramework A) {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 2 U) (hUtilde : ContDiff ℝ 2 Utilde)
    (hcompat : ∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
      F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x)
    (x : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : F.block i ≠ F.block j) :
    Optimization.hessianMatrix (spectralPotential F.Q U) x i j = 0 ∧
      Optimization.hessianMatrix (spectralPotential F.Q Utilde) x i j = 0 := by
  let V := spectralPotential F.Q U
  let Vtilde := spectralPotential F.Q Utilde
  have hV : ContDiff ℝ 2 V := contDiff_spectralPotential F.Q hU
  have hVt : ContDiff ℝ 2 Vtilde := contDiff_spectralPotential F.Q hUtilde
  have hdiffV := (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hdiffVt := (hVt.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hscale : ∀ k a : Fin n, Optimization.hessianMatrix Vtilde x a k =
      F.eigenvalue k * Optimization.hessianMatrix V x a k := fun k a ↦ by
    have hpd := (contDiff_partialDeriv_of_contDiff_two hV k).differentiable (by norm_num) x
    rw [hessianMatrix_eq_fderiv_partialDeriv hdiffVt a k,
      hessianMatrix_eq_fderiv_partialDeriv hdiffV a k,
      show partialDeriv Vtilde k = fun y ↦ F.eigenvalue k * partialDeriv V k y from
        funext fun y ↦ hcompat y k,
      (hpd.hasFDerivAt.const_mul (F.eigenvalue k)).fderiv, smul_apply, smul_eq_mul]
  have hsymV : Optimization.hessianMatrix V x j i = Optimization.hessianMatrix V x i j :=
    (Optimization.hessianMatrix_isSymm hV.contDiffAt).apply i j
  have hsymVt : Optimization.hessianMatrix Vtilde x j i =
      Optimization.hessianMatrix Vtilde x i j :=
    (Optimization.hessianMatrix_isSymm hVt.contDiffAt).apply i j
  have hij_eq : F.eigenvalue i * Optimization.hessianMatrix V x i j =
      F.eigenvalue j * Optimization.hessianMatrix V x i j := by
    calc F.eigenvalue i * Optimization.hessianMatrix V x i j
        = Optimization.hessianMatrix Vtilde x j i := by rw [hscale i j, hsymV]
      _ = Optimization.hessianMatrix Vtilde x i j := hsymVt
      _ = F.eigenvalue j * Optimization.hessianMatrix V x i j := hscale j i
  have hlam_ne : F.eigenvalue i - F.eigenvalue j ≠ 0 := by
    rw [F.eigenvalue_apply, F.eigenvalue_apply]; exact sub_ne_zero.mpr (F.eigval_injective.ne hij)
  have hV0 : Optimization.hessianMatrix V x i j = 0 :=
    (mul_eq_zero.mp (show (F.eigenvalue i - F.eigenvalue j) *
      Optimization.hessianMatrix V x i j = 0 by linarith)).resolve_left hlam_ne
  exact ⟨hV0, by rw [hscale j i, hV0, mul_zero]⟩

/-- Each spectral partial derivative `∂_{x_j} U(Q x)` depends only on block `F.block j`. -/
theorem partialDeriv_spectralPotential_eq_blockEmbed {A : Matrix (Fin n) (Fin n) ℝ}
    (F : SpectralFramework A) {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 2 U) (hUtilde : ContDiff ℝ 2 Utilde)
    (hcompat : ∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
      F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    partialDeriv (spectralPotential F.Q U) j x =
      partialDeriv (spectralPotential F.Q U) j
        (F.blockEmbed (F.block j) (F.blockCoord (F.block j) x)) := by
  let V := spectralPotential F.Q U
  let k := F.block j
  let xk := F.blockEmbed k (F.blockCoord k x)
  let w := x - xk
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xk + t • w
  have hV : ContDiff ℝ 2 V := contDiff_spectralPotential F.Q hU
  have hpdDiff := (contDiff_partialDeriv_of_contDiff_two hV j).differentiable (by norm_num)
  have hw : w = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ F.block i ≠ k),
      w.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext m; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.single]; by_cases hm : F.block m = k <;> simp [w, xk, hm]
  have hγ : ∀ t : ℝ, HasDerivAt (fun s ↦ partialDeriv V j (γ s)) 0 t := fun t ↦ by
    have hγ_d : HasDerivAt γ w t := by
      simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const w).const_add xk
    refine ((hpdDiff (γ t)).hasFDerivAt.comp_hasDerivAt t hγ_d).congr_deriv ?_
    have hdiffV := (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (γ t)
    conv_lhs => rw [hw]
    rw [map_sum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, smul_eq_mul, ← hessianMatrix_eq_fderiv_partialDeriv hdiffV i j,
      (hessianMatrix_spectralPotential_eq_zero_of_block_ne F hU hUtilde hcompat (γ t)
        (Finset.mem_filter.mp hi).2).1, mul_zero]
  simpa only [show γ 1 = x by simp [γ, w], show γ 0 = xk by simp [γ]] using
    is_const_of_deriv_eq_zero (fun t ↦ (hγ t).differentiableAt) (fun t ↦ (hγ t).deriv) 1 0

/-- Weak spectral separation and block first integrals under `1 ≤ n` and spectral compatibility. -/
theorem weak_spectral_separation (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (F : SpectralFramework A) {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 2 U) (hUtilde : ContDiff ℝ 2 Utilde)
    (hcompat : ∀ x i, partialDeriv (spectralPotential F.Q Utilde) i x =
      F.eigenvalue i * partialDeriv (spectralPotential F.Q U) i x) :
    ∃ (H : (k : Fin F.numBlocks) → EuclideanSpace ℝ (F.BlockIdx k) → ℝ) (C : ℝ),
      (∀ k, ContDiff ℝ 2 (H k)) ∧
      (∀ x, spectralPotential F.Q U x = ∑ k, H k (F.blockCoord k x)) ∧
      (∀ q, U q = ∑ k, H k (F.blockCoord k (spectralCoord F.Q q))) ∧
      (∀ x, spectralPotential F.Q Utilde x = (∑ k, F.eigval k * H k (F.blockCoord k x)) + C) ∧
      (∀ q, Utilde q = (∑ k, F.eigval k * H k (F.blockCoord k (spectralCoord F.Q q))) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
        (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ q)
          (F.blockCoord k (spectralCoord F.Q (v t))) t) ∧
        (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ v)
          (F.blockCoord k (spectralCoord F.Q (a t))) t) ∧
        (∀ t, F.blockCoord k (spectralCoord F.Q (a t)) +
          gradient (H k) (F.blockCoord k (spectralCoord F.Q (q t))) = 0)) ∧
      (∀ q v a, IsCanonicalEL U q v a → ∀ k t,
        F.eigval k • F.blockCoord k (spectralCoord F.Q (a t)) +
          gradient (fun y ↦ F.eigval k * H k y) (F.blockCoord k (spectralCoord F.Q (q t))) = 0) ∧
      (∀ q v, canonicalEnergy U (q, v) = ∑ k, ((1 / 2 : ℝ) *
        ‖F.blockCoord k (spectralCoord F.Q v)‖ ^ 2 + H k (F.blockCoord k (spectralCoord F.Q q)))) ∧
      (∀ q v, quadraticEnergy A Utilde (q, v) = (∑ k, F.eigval k * ((1 / 2 : ℝ) *
        ‖F.blockCoord k (spectralCoord F.Q v)‖ ^ 2 +
          H k (F.blockCoord k (spectralCoord F.Q q)))) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a →
        (∀ k s t, (1 / 2 : ℝ) * ‖F.blockCoord k (spectralCoord F.Q (v s))‖ ^ 2 +
            H k (F.blockCoord k (spectralCoord F.Q (q s))) =
          (1 / 2 : ℝ) * ‖F.blockCoord k (spectralCoord F.Q (v t))‖ ^ 2 +
            H k (F.blockCoord k (spectralCoord F.Q (q t)))) ∧
        (∀ s t, canonicalEnergy U (q s, v s) = canonicalEnergy U (q t, v t) ∧
          quadraticEnergy A Utilde (q s, v s) = quadraticEnergy A Utilde (q t, v t))) := by
  have hV : ContDiff ℝ 2 (spectralPotential F.Q U) := contDiff_spectralPotential F.Q hU
  have hVDiff : Differentiable ℝ (spectralPotential F.Q U) := hV.differentiable (by norm_num)
  have hVtDiff : Differentiable ℝ (spectralPotential F.Q Utilde) :=
    (contDiff_spectralPotential F.Q hUtilde).differentiable (by norm_num)
  let k₀ : Fin F.numBlocks := F.block ⟨0, by omega⟩
  let cBlock (k : Fin F.numBlocks) : ℝ :=
    -spectralPotential F.Q U 0 + if k = k₀ then spectralPotential F.Q U 0 else 0
  let H (k : Fin F.numBlocks) (y : EuclideanSpace ℝ (F.BlockIdx k)) : ℝ :=
    spectralPotential F.Q U (F.blockEmbed k y) + cBlock k
  have hHC2 : ∀ k, ContDiff ℝ 2 (H k) := fun k ↦
    (hV.comp (F.blockEmbed k).contDiff).add contDiff_const
  have hHDiff : ∀ k, Differentiable ℝ (H k) := fun k ↦ (hHC2 k).differentiable (by norm_num)
  have hfderivH : ∀ k y, fderiv ℝ (H k) y =
      (fderiv ℝ (spectralPotential F.Q U) (F.blockEmbed k y)).comp (F.blockEmbed k) := fun k y ↦
    (((hVDiff (F.blockEmbed k y)).hasFDerivAt.comp y
      (F.blockEmbed k).hasFDerivAt).add_const (cBlock k)).fderiv
  have hgradH : ∀ k x, gradient (H k) (F.blockCoord k x) =
      F.blockCoord k (gradient (spectralPotential F.Q U) x) := by
    intro k x; ext ⟨i, hi⟩; subst hi
    rw [show (gradient (H (F.block i)) (F.blockCoord (F.block i) x)).ofLp ⟨i, rfl⟩ =
        fderiv ℝ (H (F.block i)) (F.blockCoord (F.block i) x)
          (EuclideanSpace.single ⟨i, rfl⟩ (1 : ℝ)) by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp]
    rw [hfderivH, ContinuousLinearMap.comp_apply, F.blockEmbed_single,
      ← partialDeriv_eq_fderiv (spectralPotential F.Q U) i, F.blockCoord_apply_coord,
      ← partialDeriv_apply]
    exact (partialDeriv_spectralPotential_eq_blockEmbed F hU hUtilde hcompat x i).symm
  have hsplit : ∀ {W : EuclideanSpace ℝ (Fin n) → ℝ} (hWDiff : Differentiable ℝ W)
      (wt : Fin F.numBlocks → ℝ),
      (∀ y j, partialDeriv W j y = wt (F.block j) * partialDeriv (spectralPotential F.Q U) j y) →
      ∀ x, W x = (∑ k, wt k * H k (F.blockCoord k x)) +
        (W 0 - ∑ k, wt k * H k (F.blockCoord k 0)) := by
    intro W hWDiff wt hWpd x
    let S (z : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ k, wt k * H k (F.blockCoord k z)
    have hSDiff : Differentiable ℝ S := Differentiable.fun_sum fun k _ ↦
      ((hHDiff k).comp (F.blockCoord k).differentiable).const_mul (wt k)
    have hf0 : ∀ y, fderiv ℝ (fun z ↦ W z - S z) y = 0 := fun y ↦ by
      have hhas : HasFDerivAt S
          (∑ k, wt k • ((fderiv ℝ (H k) (F.blockCoord k y)).comp (F.blockCoord k))) y :=
        HasFDerivAt.fun_sum fun k _ ↦ ((hHDiff k (F.blockCoord k y)).hasFDerivAt.comp y
          (F.blockCoord k).hasFDerivAt).const_mul (wt k)
      ext w; rw [fderiv_fun_sub (hWDiff y) (hSDiff y), sub_apply, zero_apply,
        euclid_eq_sum_single w, map_sum, map_sum]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_smul, map_smul, hhas.fderiv, sum_apply, Finset.sum_eq_single (F.block j)]
      · rw [smul_apply, ContinuousLinearMap.comp_apply, F.blockCoord_single_eq (F.block j) rfl,
          hfderivH, ContinuousLinearMap.comp_apply, F.blockEmbed_single (F.block j) ⟨j, rfl⟩]
        dsimp only; rw [← partialDeriv_eq_fderiv (spectralPotential F.Q U) j,
          ← partialDeriv_spectralPotential_eq_blockEmbed F hU hUtilde hcompat y j,
          ← partialDeriv_eq_fderiv W j, hWpd y j]; simp only [smul_eq_mul]
      · intro k _ hkj; rw [smul_apply, ContinuousLinearMap.comp_apply,
          F.blockCoord_single_ne (Ne.symm hkj), map_zero, smul_zero]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    have hconst := is_const_of_fderiv_eq_zero (hWDiff.sub hSDiff) hf0 x 0
    simp only [Pi.sub_apply, S] at hconst; linarith
  have hVU : ∀ x, spectralPotential F.Q U x = ∑ k, H k (F.blockCoord k x) := fun x ↦ by
    have hterm : ∀ k, spectralPotential F.Q U 0 + cBlock k =
        if k = k₀ then spectralPotential F.Q U 0 else 0 := fun _ ↦ by dsimp [cBlock]; ring
    simpa only [one_mul, map_zero, H, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self, add_zero] using hsplit hVDiff (fun _ ↦ 1) (fun _ _ ↦ (one_mul _).symm) x
  let C : ℝ := spectralPotential F.Q Utilde 0 - ∑ k, F.eigval k * H k (F.blockCoord k 0)
  have hVUt : ∀ x, spectralPotential F.Q Utilde x =
      (∑ k, F.eigval k * H k (F.blockCoord k x)) + C :=
    hsplit hVtDiff F.eigval fun y j ↦ by rw [hcompat y j, F.eigenvalue_apply]
  have hUq : ∀ q, U q = ∑ k, H k (F.blockCoord k (spectralCoord F.Q q)) :=
    fun q ↦ by rw [← spectralPotential_spectralCoord F.Q_mem_orthogonal U q, hVU]
  have hUtq : ∀ q, Utilde q = (∑ k, F.eigval k * H k (F.blockCoord k (spectralCoord F.Q q))) + C :=
    fun q ↦ by rw [← spectralPotential_spectralCoord F.Q_mem_orthogonal Utilde q, hVUt]
  let bq (k : Fin F.numBlocks) (z : EuclideanSpace ℝ (Fin n)) :=
    F.blockCoord k (spectralCoord F.Q z)
  have hEL : ∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
      (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ q) (bq k (v t)) t) ∧
      (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ v) (bq k (a t)) t) ∧
      (∀ t, bq k (a t) + gradient (H k) (bq k (q t)) = 0) := by
    intro q v a
    rw [isCanonicalEL_iff_spectral F.Q_mem_orthogonal (hU.differentiable (by norm_num)),
      isCanonicalEL_iff]
    refine ⟨fun ⟨hx, hw, heq⟩ k ↦ ⟨fun t ↦ (F.blockCoord k).hasFDerivAt.comp_hasDerivAt t (hx t),
      fun t ↦ (F.blockCoord k).hasFDerivAt.comp_hasDerivAt t (hw t), fun t ↦ ?_⟩, fun hblk ↦ ?_⟩
    · dsimp only [bq]; rw [hgradH k (spectralCoord F.Q (q t)), ← map_add]
      exact (congrArg (F.blockCoord k) (heq t)).trans (map_zero _)
    · have hrec : ∀ {f g : ℝ → EuclideanSpace ℝ (Fin n)},
          (∀ k t, HasDerivAt (F.blockCoord k ∘ f) (F.blockCoord k (g t)) t) →
          ∀ t, HasDerivAt f (g t) t := fun {f g} hfg t ↦ by
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
          (F.blockEmbed k).hasFDerivAt.comp_hasDerivAt t (hfg k t)
        dsimp only [Function.comp_apply] at hsum
        rwa [show (fun s ↦ ∑ k, F.blockEmbed k (F.blockCoord k (f s))) = f from
          funext fun s ↦ F.sum_blockEmbed_blockCoord (f s), F.sum_blockEmbed_blockCoord] at hsum
      refine ⟨hrec fun k ↦ (hblk k).1, hrec fun k ↦ (hblk k).2.1, fun t ↦ ?_⟩
      rw [← F.sum_blockEmbed_blockCoord ((spectralCoord F.Q ∘ a) t +
        gradient (spectralPotential F.Q U) ((spectralCoord F.Q ∘ q) t))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Function.comp_apply]
      rw [map_add, ← hgradH k (spectralCoord F.Q (q t)), (hblk k).2.2 t, map_zero]
  have hE : ∀ q v, canonicalEnergy U (q, v) =
      ∑ k, ((1 / 2 : ℝ) * ‖bq k v‖ ^ 2 + H k (bq k q)) := fun q v ↦ by
    rw [canonicalEnergy_apply, hUq q, show ‖v‖ ^ 2 = ∑ k, ‖bq k v‖ ^ 2 by
      conv_lhs => rw [← mulVecCLM_spectralCoord F.Q_mem_orthogonal v]
      rw [norm_sq_mulVecCLM_orthogonal F.Q_mem_orthogonal, F.norm_sq_eq_sum_blockCoord],
      Finset.mul_sum, ← Finset.sum_add_distrib]
  have hEt : ∀ q v, quadraticEnergy A Utilde (q, v) =
      (∑ k, F.eigval k * ((1 / 2 : ℝ) * ‖bq k v‖ ^ 2 + H k (bq k q))) + C := fun q v ↦ by
    rw [quadraticEnergy_spectral F.Q_mem_orthogonal F.diag_eq_eigenvalue Utilde q v,
      F.weighted_norm_sq_eq_sum_blockCoord (spectralCoord F.Q v), hVUt (spectralCoord F.Q q),
      Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg (· + C) (Finset.sum_congr rfl fun k _ ↦ by dsimp only [bq]; ring)
  refine ⟨H, C, hHC2, hVU, hUq, hVUt, hUtq, hEL, fun q v a hcan k t ↦ ?_, hE, hEt,
    fun q v a hcan ↦ ?_⟩
  · have hgs : gradient (fun y ↦ F.eigval k * H k y) (bq k (q t)) =
        F.eigval k • gradient (H k) (bq k (q t)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (F.BlockIdx k))).injective <| by
        rw [toDual_gradient, map_smul, toDual_gradient]
        exact ((hHDiff k _).hasFDerivAt.const_mul (F.eigval k)).fderiv
    rw [hgs, ← smul_add, ((hEL q v a).mp hcan k).2.2 t, smul_zero]
  · have hblk_cons : ∀ k s t, (1 / 2 : ℝ) * ‖bq k (v s)‖ ^ 2 + H k (bq k (q s)) =
        (1 / 2 : ℝ) * ‖bq k (v t)‖ ^ 2 + H k (bq k (q t)) := fun k s t ↦ by
      rcases (hEL q v a).mp hcan k with ⟨hxk, hvk, hak⟩
      exact block_energy_conserved (hHDiff k) hxk hvk hak s t
    refine ⟨hblk_cons, fun s t ↦ ⟨?_, ?_⟩⟩
    · rw [hE (q s) (v s), hE (q t) (v t)]; exact Finset.sum_congr rfl fun k _ ↦ hblk_cons k s t
    · rw [hEt (q s) (v s), hEt (q t) (v t)]
      exact congrArg (· + C) (Finset.sum_congr rfl fun k _ ↦
        congrArg (F.eigval k * ·) (hblk_cons k s t))

/-- Weak spectral separation directly from `SameEulerLagrangeEqs A U Utilde` for `1 ≤ n`. -/
theorem weak_spectral_separation_of_sameEulerLagrangeEqs (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (F : SpectralFramework A)
    {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : ContDiff ℝ 2 U) (hUtilde : ContDiff ℝ 2 Utilde)
    (hEq : SameEulerLagrangeEqs A U Utilde) :
    ∃ (H : (k : Fin F.numBlocks) → EuclideanSpace ℝ (F.BlockIdx k) → ℝ) (C : ℝ),
      (∀ k, ContDiff ℝ 2 (H k)) ∧
      (∀ x, spectralPotential F.Q U x = ∑ k, H k (F.blockCoord k x)) ∧
      (∀ q, U q = ∑ k, H k (F.blockCoord k (spectralCoord F.Q q))) ∧
      (∀ x, spectralPotential F.Q Utilde x = (∑ k, F.eigval k * H k (F.blockCoord k x)) + C) ∧
      (∀ q, Utilde q = (∑ k, F.eigval k * H k (F.blockCoord k (spectralCoord F.Q q))) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
        (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ q)
          (F.blockCoord k (spectralCoord F.Q (v t))) t) ∧
        (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ v)
          (F.blockCoord k (spectralCoord F.Q (a t))) t) ∧
        (∀ t, F.blockCoord k (spectralCoord F.Q (a t)) +
          gradient (H k) (F.blockCoord k (spectralCoord F.Q (q t))) = 0)) ∧
      (∀ q v a, IsCanonicalEL U q v a → ∀ k t,
        F.eigval k • F.blockCoord k (spectralCoord F.Q (a t)) +
          gradient (fun y ↦ F.eigval k * H k y) (F.blockCoord k (spectralCoord F.Q (q t))) = 0) ∧
      (∀ q v, canonicalEnergy U (q, v) = ∑ k, ((1 / 2 : ℝ) *
        ‖F.blockCoord k (spectralCoord F.Q v)‖ ^ 2 + H k (F.blockCoord k (spectralCoord F.Q q)))) ∧
      (∀ q v, quadraticEnergy A Utilde (q, v) = (∑ k, F.eigval k * ((1 / 2 : ℝ) *
        ‖F.blockCoord k (spectralCoord F.Q v)‖ ^ 2 +
          H k (F.blockCoord k (spectralCoord F.Q q)))) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a →
        (∀ k s t, (1 / 2 : ℝ) * ‖F.blockCoord k (spectralCoord F.Q (v s))‖ ^ 2 +
            H k (F.blockCoord k (spectralCoord F.Q (q s))) =
          (1 / 2 : ℝ) * ‖F.blockCoord k (spectralCoord F.Q (v t))‖ ^ 2 +
            H k (F.blockCoord k (spectralCoord F.Q (q t)))) ∧
        (∀ s t, canonicalEnergy U (q s, v s) = canonicalEnergy U (q t, v t) ∧
          quadraticEnergy A Utilde (q s, v s) = quadraticEnergy A Utilde (q t, v t))) :=
  weak_spectral_separation hn F hU hUtilde
    (F.spectral_partialDeriv_of_sameEulerLagrangeEqs (hU.differentiable (by norm_num))
      (hUtilde.differentiable (by norm_num)) hEq)

private lemma partialDeriv_of_sum_coord {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : ∀ k, Differentiable ℝ (f k))
    (hV : ∀ x, V x = ∑ k : Fin n, f k (x.ofLp k)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    partialDeriv V i x = deriv (f i) (x.ofLp i) := by
  let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj
  have hhas : HasFDerivAt V (∑ k : Fin n, deriv (f k) (proj k x) • proj k) x := by
    rw [show V = fun y ↦ ∑ k : Fin n, f k (proj k y) from funext fun y ↦ hV y]
    exact HasFDerivAt.fun_sum fun k _ ↦
      (hf k (proj k x)).hasDerivAt.comp_hasFDerivAt x (proj k).hasFDerivAt
  rw [partialDeriv_eq_fderiv, hhas.fderiv, sum_apply, Finset.sum_eq_single i]
  · simp [proj, EuclideanSpace.proj]
  · intro k _ hki; simp [proj, EuclideanSpace.proj, Ne.symm hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma separator_consequences_of_potentials {A : Matrix (Fin n) (Fin n) ℝ}
    (F : SpectralFramework A) {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 2 U) {f : Fin n → ℝ → ℝ} {C : ℝ} (hfC2 : ∀ k, ContDiff ℝ 2 (f k))
    (hVU : ∀ x, spectralPotential F.Q U x = ∑ k, f k (x.ofLp k))
    (hVUt : ∀ x, spectralPotential F.Q Utilde x = (∑ k, F.eigenvalue k * f k (x.ofLp k)) + C) :
    (∀ q, U q = ∑ k, f k ((spectralCoord F.Q q).ofLp k)) ∧
      (∀ q, Utilde q = (∑ k, F.eigenvalue k * f k ((spectralCoord F.Q q).ofLp k)) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
        (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (q s)).ofLp k)
          ((spectralCoord F.Q (v t)).ofLp k) t) ∧
        (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (v s)).ofLp k)
          ((spectralCoord F.Q (a t)).ofLp k) t) ∧
        (∀ t, (spectralCoord F.Q (a t)).ofLp k +
          deriv (f k) ((spectralCoord F.Q (q t)).ofLp k) = 0)) ∧
      (∀ q v, canonicalEnergy U (q, v) = ∑ k, ((1 / 2 : ℝ) * ((spectralCoord F.Q v).ofLp k) ^ 2 +
        f k ((spectralCoord F.Q q).ofLp k))) ∧
      (∀ q v, quadraticEnergy A Utilde (q, v) = (∑ k, F.eigenvalue k * ((1 / 2 : ℝ) *
        ((spectralCoord F.Q v).ofLp k) ^ 2 + f k ((spectralCoord F.Q q).ofLp k))) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a →
        (∀ k s t, (1 / 2 : ℝ) * ((spectralCoord F.Q (v s)).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q (q s)).ofLp k) =
          (1 / 2 : ℝ) * ((spectralCoord F.Q (v t)).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q (q t)).ofLp k)) ∧
        (∀ s t, canonicalEnergy U (q s, v s) = canonicalEnergy U (q t, v t) ∧
          quadraticEnergy A Utilde (q s, v s) = quadraticEnergy A Utilde (q t, v t))) := by
  have hfDiff : ∀ k, Differentiable ℝ (f k) := fun k ↦ (hfC2 k).differentiable (by norm_num)
  let sc (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℝ := (spectralCoord F.Q z).ofLp k
  have hEL : ∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
      (∀ t, HasDerivAt (fun s ↦ sc (q s) k) (sc (v t) k) t) ∧
      (∀ t, HasDerivAt (fun s ↦ sc (v s) k) (sc (a t) k) t) ∧
      (∀ t, sc (a t) k + deriv (f k) (sc (q t) k) = 0) := by
    intro q v a
    rw [isCanonicalEL_iff_spectral F.Q_mem_orthogonal (hU.differentiable (by norm_num)),
      isCanonicalEL_iff]
    have hcd : ∀ {g h : ℝ → EuclideanSpace ℝ (Fin n)}, (∀ t, HasDerivAt g (h t) t) ↔
        ∀ k : Fin n, ∀ t, HasDerivAt (fun s ↦ (g s).ofLp k) ((h t).ofLp k) t :=
      fun {g h} ↦ ⟨fun hgh k t ↦
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          t (hgh t), fun hgh t ↦ by
        have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
          (hgh k t).smul_const (EuclideanSpace.single k (1 : ℝ))
        rwa [show (fun s ↦ ∑ k, (g s).ofLp k • EuclideanSpace.single k (1 : ℝ)) = g from
          funext fun s ↦ (euclid_eq_sum_single (g s)).symm, ← euclid_eq_sum_single (h t)] at hs⟩
    refine ⟨fun ⟨hx, hw, heq⟩ k ↦ ⟨(hcd.mp hx) k, (hcd.mp hw) k, fun t ↦ ?_⟩, fun hcoord ↦
      ⟨hcd.mpr fun k ↦ (hcoord k).1, hcd.mpr fun k ↦ (hcoord k).2.1, fun t ↦ ?_⟩⟩
    · have ht := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp k) (heq t)
      simp only [Function.comp_apply, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply,
        Pi.zero_apply] at ht
      rwa [← partialDeriv_apply, partialDeriv_of_sum_coord hfDiff hVU] at ht
    · ext k; simp only [Function.comp_apply, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply,
        Pi.zero_apply]
      rw [← partialDeriv_apply, partialDeriv_of_sum_coord hfDiff hVU]; exact (hcoord k).2.2 t
  have hE : ∀ q v, canonicalEnergy U (q, v) =
      ∑ k, ((1 / 2 : ℝ) * (sc v k) ^ 2 + f k (sc q k)) := fun q v ↦ by
    rw [canonicalEnergy_spectral F.Q_mem_orthogonal U q v, hVU, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  have hEt : ∀ q v, quadraticEnergy A Utilde (q, v) =
      (∑ k, F.eigenvalue k * ((1 / 2 : ℝ) * (sc v k) ^ 2 + f k (sc q k))) + C := fun q v ↦ by
    rw [quadraticEnergy_spectral F.Q_mem_orthogonal F.diag_eq_eigenvalue Utilde q v, hVUt,
      Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg (· + C) (Finset.sum_congr rfl fun k _ ↦ by dsimp only [sc]; ring)
  refine ⟨fun q ↦ by rw [← spectralPotential_spectralCoord F.Q_mem_orthogonal U q, hVU],
    fun q ↦ by rw [← spectralPotential_spectralCoord F.Q_mem_orthogonal Utilde q, hVUt],
    hEL, hE, hEt, fun q v a hcan ↦ ?_⟩
  have hcons_k : ∀ k s t, (1 / 2 : ℝ) * (sc (v s) k) ^ 2 + f k (sc (q s) k) =
      (1 / 2 : ℝ) * (sc (v t) k) ^ 2 + f k (sc (q t) k) := fun k s t ↦ by
    rcases (hEL q v a).mp hcan k with ⟨hxk, hvk, hak⟩
    exact coord_energy_conserved (hfDiff k) hxk hvk hak s t
  refine ⟨hcons_k, fun s t ↦ ⟨?_, ?_⟩⟩
  · rw [hE (q s) (v s), hE (q t) (v t)]; exact Finset.sum_congr rfl fun k _ ↦ hcons_k k s t
  · rw [hEt (q s) (v s), hEt (q t) (v t)]
    exact congrArg (· + C) (Finset.sum_congr rfl fun k _ ↦
      congrArg (F.eigenvalue k * ·) (hcons_k k s t))

/-- Full spectral separation with an additive constant for `1 ≤ n` when `F.eigenvalue` is
injective. -/
theorem full_spectral_separation_with_const (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (F : SpectralFramework A) (hInj : Function.Injective F.eigenvalue)
    {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : ContDiff ℝ 2 U) (hUtilde : ContDiff ℝ 2 Utilde)
    (hEq : SameEulerLagrangeEqs A U Utilde) :
    ∃ (f : Fin n → ℝ → ℝ) (C : ℝ),
      (∀ k, ContDiff ℝ 2 (f k)) ∧
      (∀ x, spectralPotential F.Q U x = ∑ k, f k (x.ofLp k)) ∧
      (∀ q, U q = ∑ k, f k ((spectralCoord F.Q q).ofLp k)) ∧
      (∀ x, spectralPotential F.Q Utilde x = (∑ k, F.eigenvalue k * f k (x.ofLp k)) + C) ∧
      (∀ q, Utilde q = (∑ k, F.eigenvalue k * f k ((spectralCoord F.Q q).ofLp k)) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
        (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (q s)).ofLp k)
          ((spectralCoord F.Q (v t)).ofLp k) t) ∧
        (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (v s)).ofLp k)
          ((spectralCoord F.Q (a t)).ofLp k) t) ∧
        (∀ t, (spectralCoord F.Q (a t)).ofLp k +
          deriv (f k) ((spectralCoord F.Q (q t)).ofLp k) = 0)) ∧
      (∀ q v, canonicalEnergy U (q, v) = ∑ k, ((1 / 2 : ℝ) * ((spectralCoord F.Q v).ofLp k) ^ 2 +
        f k ((spectralCoord F.Q q).ofLp k))) ∧
      (∀ q v, quadraticEnergy A Utilde (q, v) = (∑ k, F.eigenvalue k * ((1 / 2 : ℝ) *
        ((spectralCoord F.Q v).ofLp k) ^ 2 + f k ((spectralCoord F.Q q).ofLp k))) + C) ∧
      (∀ q v a, IsCanonicalEL U q v a →
        (∀ k s t, (1 / 2 : ℝ) * ((spectralCoord F.Q (v s)).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q (q s)).ofLp k) =
          (1 / 2 : ℝ) * ((spectralCoord F.Q (v t)).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q (q t)).ofLp k)) ∧
        (∀ s t, canonicalEnergy U (q s, v s) = canonicalEnergy U (q t, v t) ∧
          quadraticEnergy A Utilde (q s, v s) = quadraticEnergy A Utilde (q t, v t))) := by
  classical
  have hblk : Function.Injective F.block := F.injective_eigenvalue_iff_injective_block.mp hInj
  rcases weak_spectral_separation_of_sameEulerLagrangeEqs hn F hU hUtilde hEq with
    ⟨H, C₀, hHC2, hVU_blk, _, hVUt_blk, _, _, _, _, _, _⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let eBlk (i : Fin n) : EuclideanSpace ℝ (F.BlockIdx (F.block i)) :=
    EuclideanSpace.single ⟨i, rfl⟩ (1 : ℝ)
  let restSet := Finset.univ.filter (fun k : Fin F.numBlocks ↦ k ∉ Finset.univ.image F.block)
  let restU : ℝ := ∑ k ∈ restSet, H k 0
  let f (i : Fin n) (s : ℝ) : ℝ := H (F.block i) (s • eBlk i) + if i = i₀ then restU else 0
  let C : ℝ := C₀ + (∑ k ∈ restSet, F.eigval k * H k 0) - F.eigenvalue i₀ * restU
  have hfC2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ ((hHC2 (F.block i)).comp
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (eBlk i)).contDiff)).add contDiff_const
  have hsum_blk : ∀ (wt : Fin F.numBlocks → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ∑ k, wt k * H k (F.blockCoord k x) =
        (∑ i, wt (F.block i) * H (F.block i) (x.ofLp i • eBlk i)) +
          ∑ k ∈ restSet, wt k * H k 0 := fun wt x ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin F.numBlocks ↦ k ∈ Finset.univ.image F.block),
      show Finset.univ.filter (fun k : Fin F.numBlocks ↦ k ∈ Finset.univ.image F.block) =
        Finset.univ.image F.block by ext k; simp,
      Finset.sum_image fun i _ j _ hij ↦ hblk hij]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [show F.blockCoord (F.block i) x = x.ofLp i • eBlk i by
        ext ⟨j, hj⟩; cases hblk hj; simp [eBlk]]
    · rw [show F.blockCoord k x = 0 by ext ⟨j, hj⟩; exact
        ((Finset.mem_filter.mp hk).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)).elim]
  have hVU : ∀ x, spectralPotential F.Q U x = ∑ i, f i (x.ofLp i) := fun x ↦ by
    have h1 := hsum_blk (fun _ ↦ 1) x; simp only [one_mul] at h1
    rw [hVU_blk x, h1]; simp [f, restU, Finset.sum_add_distrib]
  have hVUt : ∀ x, spectralPotential F.Q Utilde x =
      (∑ i, F.eigenvalue i * f i (x.ofLp i)) + C := fun x ↦ by
    rw [hVUt_blk x, hsum_blk F.eigval x]
    have hterm : ∀ i : Fin n, F.eigenvalue i * f i (x.ofLp i) =
        F.eigval (F.block i) * H (F.block i) (x.ofLp i • eBlk i) +
          if i = i₀ then F.eigenvalue i₀ * restU else 0 := fun i ↦ by
      dsimp only [f]; rw [← F.eigenvalue_apply i]; split_ifs with hi <;> [subst hi; skip] <;> ring
    have hsumf : ∑ i : Fin n, F.eigenvalue i * f i (x.ofLp i) =
        (∑ i : Fin n, F.eigval (F.block i) * H (F.block i) (x.ofLp i • eBlk i)) +
          F.eigenvalue i₀ * restU := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [C]; linarith
  rcases separator_consequences_of_potentials F hU hfC2 hVU hVUt with
    ⟨hUq, hUtq, hEL, hE, hEt, hcons⟩
  exact ⟨f, C, hfC2, hVU, hUq, hVUt, hUtq, hEL, hE, hEt, hcons⟩

/-- Full spectral separation and coordinate first integrals when `2 ≤ n` and every eigenspace of
`A` is one-dimensional: `U = ∑ f_k(x_k)` and `Ũ = ∑ λ_k f_k(x_k)` hold with zero residual
constant, the Euler--Lagrange equations decouple into `ẍ_k + f_k'(x_k) = 0`, and each coordinate
energy `(1/2) ẋ_k² + f_k(x_k)` is conserved. -/
theorem full_spectral_separation (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (F : SpectralFramework A)
    (hdim : ∀ k : Fin F.numBlocks, Module.finrank ℝ (F.eigenspace k) = 1)
    {U Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : ContDiff ℝ 2 U) (hUtilde : ContDiff ℝ 2 Utilde)
    (hEq : SameEulerLagrangeEqs A U Utilde) :
    ∃ f : Fin n → ℝ → ℝ,
      (∀ k, ContDiff ℝ 2 (f k)) ∧
      (∀ x, spectralPotential F.Q U x = ∑ k, f k (x.ofLp k)) ∧
      (∀ q, U q = ∑ k, f k ((spectralCoord F.Q q).ofLp k)) ∧
      (∀ x, spectralPotential F.Q Utilde x = ∑ k, F.eigenvalue k * f k (x.ofLp k)) ∧
      (∀ q, Utilde q = ∑ k, F.eigenvalue k * f k ((spectralCoord F.Q q).ofLp k)) ∧
      (∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
        (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (q s)).ofLp k)
          ((spectralCoord F.Q (v t)).ofLp k) t) ∧
        (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (v s)).ofLp k)
          ((spectralCoord F.Q (a t)).ofLp k) t) ∧
        (∀ t, (spectralCoord F.Q (a t)).ofLp k +
          deriv (f k) ((spectralCoord F.Q (q t)).ofLp k) = 0)) ∧
      (∀ q v, canonicalEnergy U (q, v) = ∑ k, ((1 / 2 : ℝ) * ((spectralCoord F.Q v).ofLp k) ^ 2 +
        f k ((spectralCoord F.Q q).ofLp k))) ∧
      (∀ q v, quadraticEnergy A Utilde (q, v) = ∑ k, F.eigenvalue k * ((1 / 2 : ℝ) *
        ((spectralCoord F.Q v).ofLp k) ^ 2 + f k ((spectralCoord F.Q q).ofLp k))) ∧
      (∀ q v a, IsCanonicalEL U q v a →
        (∀ k s t, (1 / 2 : ℝ) * ((spectralCoord F.Q (v s)).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q (q s)).ofLp k) =
          (1 / 2 : ℝ) * ((spectralCoord F.Q (v t)).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q (q t)).ofLp k)) ∧
        (∀ s t, canonicalEnergy U (q s, v s) = canonicalEnergy U (q t, v t) ∧
          quadraticEnergy A Utilde (q s, v s) = quadraticEnergy A Utilde (q t, v t))) := by
  have hInj := F.injective_eigenvalue_of_forall_finrank_eq_one hdim
  rcases full_spectral_separation_with_const (by omega) F hInj hU hUtilde hEq with
    ⟨f₀, C, hf₀C2, hVU₀, _, hVUt₀, _, _, _, _, _⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by norm_num [i₀, i₁])
  have hlam_diff : F.eigenvalue i₀ - F.eigenvalue i₁ ≠ 0 := sub_ne_zero.mpr (hInj.ne hi01)
  let δ : ℝ := C / (F.eigenvalue i₀ - F.eigenvalue i₁)
  let shift (i : Fin n) : ℝ := (if i = i₀ then δ else 0) + (if i = i₁ then -δ else 0)
  let f (i : Fin n) (s : ℝ) : ℝ := f₀ i s + shift i
  have hfC2 : ∀ k, ContDiff ℝ 2 (f k) := fun k ↦ (hf₀C2 k).add contDiff_const
  have hVU : ∀ x, spectralPotential F.Q U x = ∑ k, f k (x.ofLp k) := fun x ↦ by
    have hshift0 : ∑ k : Fin n, shift k = 0 := by simp [shift, Finset.sum_add_distrib]
    simp only [f, Finset.sum_add_distrib, hshift0, add_zero]; exact hVU₀ x
  have hVUt : ∀ x, spectralPotential F.Q Utilde x =
      (∑ k, F.eigenvalue k * f k (x.ofLp k)) + 0 := fun x ↦ by
    rw [add_zero, hVUt₀ x]
    have hterm : ∀ k : Fin n, F.eigenvalue k * shift k =
        (if k = i₀ then F.eigenvalue i₀ * δ else 0) +
          (if k = i₁ then F.eigenvalue i₁ * (-δ) else 0) := fun k ↦ by
      dsimp only [shift]; rw [mul_add]; congr 1 <;> split_ifs with hk <;>
        [subst hk; skip; subst hk; skip] <;> ring
    have hshiftC : ∑ k : Fin n, F.eigenvalue k * shift k = C := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc F.eigenvalue i₀ * δ + F.eigenvalue i₁ * (-δ)
          = (F.eigenvalue i₀ - F.eigenvalue i₁) * δ := by ring
        _ = C := mul_div_cancel₀ C hlam_diff
    rw [show ∑ k : Fin n, F.eigenvalue k * f k (x.ofLp k) =
      (∑ k : Fin n, F.eigenvalue k * f₀ k (x.ofLp k)) + ∑ k : Fin n, F.eigenvalue k * shift k by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring,
      hshiftC]
  rcases separator_consequences_of_potentials F hU hfC2 hVU hVUt with
    ⟨hUq, hUtq, hEL, hE, hEt, hcons⟩
  exact ⟨f, hfC2, hVU, hUq, fun x ↦ by simpa using hVUt x,
    fun q ↦ by simpa using hUtq q, hEL, hE, fun q v ↦ by simpa using hEt q v, hcons⟩

/-- The coordinate eigenvalues of `A` are pairwise distinct iff every orthogonal matrix commuting
with `A` is diagonal (with entries `±1`) in the spectral basis `F.Q`. -/
theorem injective_eigenvalue_iff_orthogonal_commutant_diagonal {A : Matrix (Fin n) (Fin n) ℝ}
    (F : SpectralFramework A) :
    Function.Injective F.eigenvalue ↔
      ∀ R ∈ Matrix.orthogonalGroup (Fin n) ℝ, R * A = A * R →
        ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ F.Qᵀ * R * F.Q = Matrix.diagonal s := by
  have hQ1 : F.Q * F.Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp F.Q_mem_orthogonal
  have hQ2 : F.Qᵀ * F.Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp F.Q_mem_orthogonal
  refine ⟨fun hInj R hR hcomm ↦ ?_, fun hcomm_diag i j hij ↦ ?_⟩
  · let M : Matrix (Fin n) (Fin n) ℝ := F.Qᵀ * R * F.Q
    have hMcomm : M * Matrix.diagonal F.eigenvalue = Matrix.diagonal F.eigenvalue * M := by
      calc M * Matrix.diagonal F.eigenvalue = F.Qᵀ * R * (F.Q * Matrix.diagonal F.eigenvalue) := by
            simp [M, Matrix.mul_assoc]
        _ = F.Qᵀ * (R * A) * F.Q := by rw [← F.mul_Q_eq_Q_mul_diagonal]; simp [Matrix.mul_assoc]
        _ = (F.Qᵀ * A) * R * F.Q := by rw [hcomm]; simp [Matrix.mul_assoc]
        _ = Matrix.diagonal F.eigenvalue * M := by
            rw [F.transpose_Q_mul_eq_diagonal_mul_transpose_Q]; simp [M, Matrix.mul_assoc]
    have hMdiag : M = Matrix.diagonal (fun i ↦ M i i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · have hentry := congrArg (fun N ↦ N i j) hMcomm
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
        rw [(mul_eq_zero.mp (show (F.eigenvalue i - F.eigenvalue j) * M i j = 0 by
          linarith)).resolve_left (sub_ne_zero.mpr (hInj.ne hij)), Matrix.diagonal_apply_ne _ hij]
    have hMorth : Mᵀ * M = 1 := by
      calc Mᵀ * M = F.Qᵀ * Rᵀ * (F.Q * F.Qᵀ) * R * F.Q := by
            simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = F.Qᵀ * (Rᵀ * R) * F.Q := by rw [hQ1]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR, Matrix.mul_one, hQ2]
    refine ⟨fun i ↦ M i i, fun i ↦ ?_, hMdiag⟩
    have hii := congrArg (fun N ↦ N i i) hMorth
    rw [hMdiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hii
    exact mul_self_eq_one_iff.mp hii
  · by_contra hne; classical
    let σ : Equiv.Perm (Fin n) := Equiv.swap i j
    let S : Matrix (Fin n) (Fin n) ℝ := fun a b ↦ if σ a = b then 1 else 0
    have hS_symm : Sᵀ = S := by
      ext a b; change (if σ b = a then (1 : ℝ) else 0) = if σ a = b then 1 else 0
      simp [show (σ b = a) ↔ (σ a = b) from ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self],
        fun h ↦ by rw [← h, Equiv.swap_apply_self]⟩]
    have hS_sq : S * S = 1 := by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ a)]
      · simp [S, show (σ (σ a) = b) ↔ a = b by rw [Equiv.swap_apply_self]]
      · intro c _ hca; simp [S, Ne.symm hca]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hS_comm : S * Matrix.diagonal F.eigenvalue = Matrix.diagonal F.eigenvalue * S := by
      ext a b; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; dsimp only [S]
      split_ifs with hab
      · subst hab; by_cases ha : a = i
        · subst ha; simpa [σ] using hij.symm
        · by_cases hb : a = j
          · subst hb; simpa [σ] using hij
          · simp [σ, Equiv.swap_apply_of_ne_of_ne ha hb]
      · ring
    let R : Matrix (Fin n) (Fin n) ℝ := F.Q * S * F.Qᵀ
    have hR_orth : R ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      calc R * Rᵀ = F.Q * S * (F.Qᵀ * F.Q) * Sᵀ * F.Qᵀ := by
            simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = F.Q * (S * S) * F.Qᵀ := by rw [hQ2, hS_symm]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hS_sq, Matrix.mul_one, hQ1]
    have hR_comm : R * A = A * R := by
      calc R * A = F.Q * (S * Matrix.diagonal F.eigenvalue) * F.Qᵀ := by
            simp [R, Matrix.mul_assoc, F.transpose_Q_mul_eq_diagonal_mul_transpose_Q]
        _ = (A * F.Q) * S * F.Qᵀ := by
            rw [hS_comm, F.mul_Q_eq_Q_mul_diagonal]; simp [Matrix.mul_assoc]
        _ = A * R := by simp [R, Matrix.mul_assoc]
    rcases hcomm_diag R hR_orth hR_comm with ⟨s, _, hdiag⟩
    have hQRS : F.Qᵀ * R * F.Q = S := by
      calc F.Qᵀ * R * F.Q = (F.Qᵀ * F.Q) * S * (F.Qᵀ * F.Q) := by simp [R, Matrix.mul_assoc]
        _ = S := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    have hij_entry := congrArg (fun N ↦ N i j) (hQRS.symm.trans hdiag)
    rw [show S i j = 1 by simp [S, σ], Matrix.diagonal_apply_ne _ hne] at hij_entry
    norm_num at hij_entry

end SeparationTheorems

end Papers.arxiv_2605_15679

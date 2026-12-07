module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Lavi, "The Marcus-Minc Transform
   Inequality", arXiv:2609.29262, https://arxiv.org/abs/2609.29262v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2609_29262.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Subpermanent Estimate for Zero-Margin Matrices

This module proves the subpermanent bound for zero-margin contractions via tensor powers,
one-factor marginal isotropy, and singular value decomposition on the zero-sum hyperplane:

- `Papers.arxiv_2609_29262.TensorPow`, `Papers.arxiv_2609_29262.pureTensor`,
  `Papers.arxiv_2609_29262.tensorPowMatrix`:
  the $k$-th tensor power $(\mathbb{R}^n)^{\otimes k}$ and Kronecker power operator $A^{\otimes k}$.
- `Papers.arxiv_2609_29262.subpermVec`, `Papers.arxiv_2609_29262.isotropicTensor`,
  `Papers.arxiv_2609_29262.projIsotropicTensor`:
  normalized $k$-subset tensors $v_S$, the isotropic sum $u_k = \sum_{|S|=k} v_S$, and its
  projection $w = Q^{\otimes k} u_k$, giving $\sigma_k(X) = \langle w, X^{\otimes k} w \rangle$
  for zero-margin matrices $X$ and $\sigma_k(Q) = \|w\|^2 \ge 0$.
- `Papers.arxiv_2609_29262.zeroSumSubspace`, `Papers.arxiv_2609_29262.contractTensor`,
  `Papers.arxiv_2609_29262.norm_sq_contractTensor_projIsotropicTensor`:
  one-factor marginal isotropy of $w$ on $H = \mathbf{1}^\perp$.
- `Papers.arxiv_2609_29262.abs_subpermanentSum_le`:
  for $2 \le k \le n$, zero-margin $X$, and $\|X\|_{2\to 2} \le 1$,
  $|\sigma_k(X)| \le \frac{\sigma_k(Q)}{n - 1} \|X\|_F^2$.
- `Papers.arxiv_2609_29262.l2_opNorm_le_one_of_mem_doublyStochastic`,
  `Papers.arxiv_2609_29262.l2_opNorm_sub_uniformMatrix_le_one`,
  `Papers.arxiv_2609_29262.l2_opNorm_eq_sSup_div`:
  Euclidean operator norm contraction bounds for doubly stochastic matrices and centered matrices.

## Source correspondence

Corresponds to `marcus-minc-transform-inequality.tex`,
Section 3 (Lemma 3.1, equations `(3.2)`–`(3.9)`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2609_29262

/-! ### Private Helpers -/

private lemma piLp_sum_apply {ι α : Type*} (s : Finset α)
    (g : α → EuclideanSpace ℝ ι) (i : ι) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma euclidean_inner_eq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[simps]
private def finFunSuccEquiv (n k : ℕ) (ℓ : Fin (k + 1)) :
    (Fin n × (Fin k → Fin n)) ≃ (Fin (k + 1) → Fin n) where
  toFun p := Fin.insertNth ℓ p.1 p.2
  invFun f := ⟨f ℓ, fun j ↦ f (ℓ.succAbove j)⟩
  left_inv p := by
    ext
    · simp
    · simp
  right_inv f := by
    ext m
    rcases eq_or_ne m ℓ with rfl | hm
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
      simp

private def insertNthSliceEquiv (m k : ℕ) (ℓ : Fin (k + 1)) (a : Fin m) :
    (Fin k → Fin m) ≃ {α : Fin (k + 1) → Fin m // α ℓ = a} where
  toFun β := ⟨Fin.insertNth (α := fun _ ↦ Fin m) ℓ a β,
    Fin.insertNth_apply_same (α := fun _ ↦ Fin m) ℓ a β⟩
  invFun α := fun j ↦ α.1 (ℓ.succAbove j)
  left_inv β := funext fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin m) ℓ a β j
  right_inv α := by
    ext q
    rcases eq_or_ne q ℓ with rfl | hq
    · simp [α.2]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hq
      simp

/-! ### 1. Tensor Power Space and Kronecker Power Operator -/

/-- The $k$-th tensor power $(\mathbb{R}^n)^{\otimes k}$, realized as
$\ell^2(\mathrm{Fin}\,k \to \mathrm{Fin}\,n)$. -/
abbrev TensorPow (n k : ℕ) : Type :=
  EuclideanSpace ℝ (Fin k → Fin n)

/-- Elementary (pure) tensor $x_1 \otimes \cdots \otimes x_k$ in `TensorPow n k`. -/
noncomputable def pureTensor {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) : TensorPow n k :=
  WithLp.toLp 2 fun f : Fin k → Fin n ↦ ∏ ℓ : Fin k, x ℓ (f ℓ)

/-- Definitional expansion of `pureTensor`. -/
theorem pureTensor_def {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    pureTensor x = WithLp.toLp 2 fun f : Fin k → Fin n ↦ ∏ ℓ : Fin k, x ℓ (f ℓ) :=
  rfl

@[simp, grind =]
theorem pureTensor_apply {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) (f : Fin k → Fin n) :
    pureTensor x f = ∏ ℓ : Fin k, x ℓ (f ℓ) :=
  rfl

/-- Product inner product formula on pure tensors. -/
theorem inner_pureTensor {n k : ℕ} (x y : Fin k → EuclideanSpace ℝ (Fin n)) :
    ⟪pureTensor x, pureTensor y⟫_ℝ = ∏ ℓ : Fin k, ⟪x ℓ, y ℓ⟫_ℝ := by
  simp only [euclidean_inner_eq, pureTensor_apply]
  rw [Fintype.prod_sum (fun (ℓ : Fin k) (i : Fin n) ↦ x ℓ i * y ℓ i)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Factorwise scalar multiplication on a pure tensor pulls out the product of scalars. -/
theorem pureTensor_smul_pi {n k : ℕ} (c : Fin k → ℝ) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    pureTensor (fun ℓ ↦ c ℓ • x ℓ) = (∏ ℓ : Fin k, c ℓ) • pureTensor x := by
  ext f
  simp [Finset.prod_mul_distrib]

/-- Multilinear expansion of a pure tensor whose factors are finite linear combinations. -/
theorem pureTensor_sum_pi {n k m : ℕ} (c : Fin k → Fin m → ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n)) :
    pureTensor (fun ℓ ↦ ∑ a : Fin m, c ℓ a • h a) =
      ∑ α : Fin k → Fin m, (∏ ℓ : Fin k, c ℓ (α ℓ)) • pureTensor (h ∘ α) := by
  ext f
  simp only [pureTensor_apply, piLp_sum_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [Fintype.prod_sum (fun (ℓ : Fin k) (a : Fin m) ↦ c ℓ a * h a (f ℓ))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- The $k$-th Kronecker power matrix $A^{\otimes k}$ indexed by
$\mathrm{Fin}\,k \to \mathrm{Fin}\,n$. -/
def tensorPowMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ :=
  Matrix.of fun f g ↦ ∏ ℓ : Fin k, A (f ℓ) (g ℓ)

/-- Definitional expansion of `tensorPowMatrix`. -/
theorem tensorPowMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    tensorPowMatrix A k = Matrix.of fun f g ↦ ∏ ℓ : Fin k, A (f ℓ) (g ℓ) :=
  rfl

@[simp, grind =]
theorem tensorPowMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (f g : Fin k → Fin n) :
    tensorPowMatrix A k f g = ∏ ℓ : Fin k, A (f ℓ) (g ℓ) :=
  rfl

/-- Multiplicativity of the Kronecker power matrix:
$(A B)^{\otimes k} = A^{\otimes k} B^{\otimes k}$. -/
theorem tensorPowMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    tensorPowMatrix (A * B) k = tensorPowMatrix A k * tensorPowMatrix B k := by
  ext f g
  simp only [tensorPowMatrix_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun (ℓ : Fin k) (m : Fin n) ↦ A (f ℓ) m * B m (g ℓ))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Transposition commutes with taking the $k$-th Kronecker power. -/
@[simp]
theorem tensorPowMatrix_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (tensorPowMatrix A k)ᵀ = tensorPowMatrix Aᵀ k := by
  ext f g
  simp [tensorPowMatrix_apply]

/-- Action of $A^{\otimes k}$ on a pure tensor is factorwise action of $A$. -/
theorem toEuclideanCLM_tensorPowMatrix_pureTensor {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix A k)) (pureTensor x) =
      pureTensor (fun ℓ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (x ℓ)) := by
  ext f
  have hfactor : ∀ ℓ : Fin k,
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (x ℓ)) (f ℓ) =
        ∑ j : Fin n, A (f ℓ) j * x ℓ j := fun ℓ ↦ by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix A k)) (pureTensor x)) f =
    ∏ ℓ : Fin k, ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (x ℓ)) (f ℓ)
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp_rw [tensorPowMatrix_apply, pureTensor_apply, hfactor]
  symm
  rw [Fintype.prod_sum (fun (ℓ : Fin k) (j : Fin n) ↦ A (f ℓ) j * x ℓ j)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib

private lemma inner_toEuclideanCLM_eq_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) A) v⟫_ℝ =
      ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ) u, v⟫_ℝ := by
  simp_rw [euclidean_inner_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### 2. Subpermanent Vectors, Isotropic Tensor, and Trace Formula -/

/-- Normalized symmetric basis tensor $v_S \in (\mathbb{R}^n)^{\otimes k}$ associated with a
$k$-element subset $S \subseteq \mathrm{Fin}\,n$. -/
noncomputable def subpermVec {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    TensorPow n k :=
  WithLp.toLp 2 fun f : Fin k → Fin n ↦
    if Function.Injective f ∧ Finset.univ.image f = S then (Real.sqrt (k.factorial : ℝ))⁻¹
    else 0

/-- Definitional expansion of `subpermVec`. -/
theorem subpermVec_def {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    subpermVec k S =
      WithLp.toLp 2 fun f : Fin k → Fin n ↦
        if Function.Injective f ∧ Finset.univ.image f = S then (Real.sqrt (k.factorial : ℝ))⁻¹
        else 0 :=
  rfl

@[simp, grind =]
theorem subpermVec_apply {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (f : Fin k → Fin n) :
    subpermVec k S f =
      if Function.Injective f ∧ Finset.univ.image f = S then (Real.sqrt (k.factorial : ℝ))⁻¹
      else 0 :=
  rfl

private noncomputable def subpermIndexEquiv {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    Equiv.Perm (Fin k) ≃ {f : Fin k → Fin n // Function.Injective f ∧ Finset.univ.image f = S} where
  toFun π :=
    ⟨fun ℓ ↦ (S.orderIsoOfFin hS (π ℓ) : Fin n),
      ⟨Subtype.coe_injective.comp ((S.orderIsoOfFin hS).injective.comp π.injective),
        Finset.ext fun x ↦
          ⟨fun hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨ℓ, _, rfl⟩
            exact (S.orderIsoOfFin hS (π ℓ)).2,
           fun hx ↦
            Finset.mem_image.mpr
              ⟨π.symm ((S.orderIsoOfFin hS).symm ⟨x, hx⟩), Finset.mem_univ _, by simp⟩⟩⟩⟩
  invFun f :=
    let g : Fin k → Fin k := fun ℓ ↦
      (S.orderIsoOfFin hS).symm
        ⟨f.1 ℓ, by simp [← f.2.2]⟩
    have hg : Function.Injective g := fun ℓ₁ ℓ₂ h ↦ by
      have h' := congrArg (fun x ↦ (S.orderIsoOfFin hS x : Fin n)) h
      simp only [g, OrderIso.apply_symm_apply] at h'
      exact f.2.1 h'
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩)
  left_inv π := by
    refine Equiv.Perm.ext fun ℓ ↦ ?_
    change Equiv.ofBijective _ _ ℓ = π ℓ
    rw [Equiv.ofBijective_apply]
    exact OrderIso.symm_apply_apply (S.orderIsoOfFin hS) (π ℓ)
  right_inv f := by
    refine Subtype.ext (funext fun ℓ ↦ ?_)
    change ((S.orderIsoOfFin hS) (Equiv.ofBijective _ _ ℓ) : Fin n) = f.1 ℓ
    rw [Equiv.ofBijective_apply, OrderIso.apply_symm_apply]

private lemma subpermIndexEquiv_apply {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (π : Equiv.Perm (Fin k)) (ℓ : Fin k) :
    (subpermIndexEquiv S hS π).1 ℓ = (S.orderIsoOfFin hS (π ℓ) : Fin n) :=
  rfl

/-- Orthonormality of the subpermanent basis tensors `subpermVec k S`. -/
theorem inner_subpermVec {n k : ℕ} {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = k) :
    ⟪subpermVec k S, subpermVec k T⟫_ℝ = if S = T then 1 else 0 := by
  classical
  rw [euclidean_inner_eq]
  split_ifs with hST
  · subst hST
    have hterm : ∀ f : Fin k → Fin n,
        subpermVec k S f * subpermVec k S f =
          if Function.Injective f ∧ Finset.univ.image f = S then (k.factorial : ℝ)⁻¹ else 0 := by
      intro f
      simp only [subpermVec_apply]
      split_ifs
      · rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      · simp
    simp_rw [hterm, ← Finset.sum_filter]
    have hsub :
        (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n ↦
            Function.Injective f ∧ Finset.univ.image f = S), (k.factorial : ℝ)⁻¹) =
          ∑ _ : {f : Fin k → Fin n // Function.Injective f ∧ Finset.univ.image f = S},
            (k.factorial : ℝ)⁻¹ :=
      Finset.sum_subtype
        (Finset.univ.filter (fun f : Fin k → Fin n ↦
          Function.Injective f ∧ Finset.univ.image f = S))
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun _ ↦ (k.factorial : ℝ)⁻¹)
    rw [hsub]
    rw [← Fintype.sum_equiv (subpermIndexEquiv S hS) (fun _ ↦ (k.factorial : ℝ)⁻¹)
      (fun _ ↦ (k.factorial : ℝ)⁻¹) (fun _ ↦ rfl)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp only [subpermVec_apply]
    split_ifs with h1 h2
    · exact (hST (h1.2.symm.trans h2.2)).elim
    · simp
    · simp
    · simp

/-- Bilinear matrix element $\langle v_S, X^{\otimes k} v_T \rangle = \mathrm{per}\,X[S, T]$. -/
theorem inner_subpermVec_tensorPowMatrix {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = k) :
    ⟪subpermVec k S,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X k)) (subpermVec k T)⟫_ℝ =
      (submatrixOfFinset X S T hS hT).permanent := by
  rw [euclidean_inner_eq]
  simp_rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, tensorPowMatrix_apply,
    mul_comm (subpermVec k S _)]
  let pS : (Fin k → Fin n) → Prop := fun f ↦ Function.Injective f ∧ Finset.univ.image f = S
  let pT : (Fin k → Fin n) → Prop := fun g ↦ Function.Injective g ∧ Finset.univ.image g = T
  have houter :
      (∑ f : Fin k → Fin n,
          (∑ g : Fin k → Fin n, (∏ ℓ : Fin k, X (f ℓ) (g ℓ)) * subpermVec k T g) *
            subpermVec k S f) =
        ∑ f : {f : Fin k → Fin n // pS f},
          (∑ g : {g : Fin k → Fin n // pT g},
            (∏ ℓ : Fin k, X (f.1 ℓ) (g.1 ℓ)) * (Real.sqrt (k.factorial : ℝ))⁻¹) *
            (Real.sqrt (k.factorial : ℝ))⁻¹ := by
    have hf_filt :
        (∑ f : Fin k → Fin n,
            (∑ g : Fin k → Fin n, (∏ ℓ : Fin k, X (f ℓ) (g ℓ)) * subpermVec k T g) *
              subpermVec k S f) =
          ∑ f ∈ Finset.univ.filter pS,
            (∑ g : Fin k → Fin n, (∏ ℓ : Fin k, X (f ℓ) (g ℓ)) * subpermVec k T g) *
              (Real.sqrt (k.factorial : ℝ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hp : pS f
      · dsimp [pS] at hp
        simp [subpermVec_apply, hp]
      · dsimp [pS] at hp
        simp [subpermVec_apply, hp]
    rw [hf_filt, Finset.sum_subtype (Finset.univ.filter pS)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    congr 1
    have hg_filt :
        (∑ g : Fin k → Fin n, (∏ ℓ : Fin k, X (f.1 ℓ) (g ℓ)) * subpermVec k T g) =
          ∑ g ∈ Finset.univ.filter pT,
            (∏ ℓ : Fin k, X (f.1 ℓ) (g ℓ)) * (Real.sqrt (k.factorial : ℝ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hp : pT g
      · dsimp [pT] at hp
        simp [subpermVec_apply, hp]
      · dsimp [pT] at hp
        simp [subpermVec_apply, hp]
    rw [hg_filt, Finset.sum_subtype (Finset.univ.filter pT)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
  rw [houter]
  have hperm_sum :
      (∑ f : {f : Fin k → Fin n // pS f},
          (∑ g : {g : Fin k → Fin n // pT g},
            (∏ ℓ : Fin k, X (f.1 ℓ) (g.1 ℓ)) * (Real.sqrt (k.factorial : ℝ))⁻¹) *
            (Real.sqrt (k.factorial : ℝ))⁻¹) =
        ∑ σ : Equiv.Perm (Fin k),
          (∑ τ : Equiv.Perm (Fin k),
            (∏ ℓ : Fin k,
              X ((S.orderIsoOfFin hS (σ ℓ) : Fin n)) ((T.orderIsoOfFin hT (τ ℓ) : Fin n))) *
              (Real.sqrt (k.factorial : ℝ))⁻¹) *
            (Real.sqrt (k.factorial : ℝ))⁻¹ := by
    let eS : Equiv.Perm (Fin k) ≃ {f : Fin k → Fin n // pS f} := subpermIndexEquiv S hS
    let eT : Equiv.Perm (Fin k) ≃ {g : Fin k → Fin n // pT g} := subpermIndexEquiv T hT
    refine (Fintype.sum_equiv eS
      (fun σ : Equiv.Perm (Fin k) ↦
        (∑ τ : Equiv.Perm (Fin k),
          (∏ ℓ : Fin k,
            X ((S.orderIsoOfFin hS (σ ℓ) : Fin n)) ((T.orderIsoOfFin hT (τ ℓ) : Fin n))) *
            (Real.sqrt (k.factorial : ℝ))⁻¹) *
          (Real.sqrt (k.factorial : ℝ))⁻¹)
      (fun f : {f : Fin k → Fin n // pS f} ↦
        (∑ g : {g : Fin k → Fin n // pT g},
          (∏ ℓ : Fin k, X (f.1 ℓ) (g.1 ℓ)) * (Real.sqrt (k.factorial : ℝ))⁻¹) *
          (Real.sqrt (k.factorial : ℝ))⁻¹)
      fun σ ↦ ?_).symm
    congr 1
    exact Fintype.sum_equiv eT
      (fun τ : Equiv.Perm (Fin k) ↦
        (∏ ℓ : Fin k,
          X ((S.orderIsoOfFin hS (σ ℓ) : Fin n)) ((T.orderIsoOfFin hT (τ ℓ) : Fin n))) *
          (Real.sqrt (k.factorial : ℝ))⁻¹)
      (fun g : {g : Fin k → Fin n // pT g} ↦
        (∏ ℓ : Fin k, X ((eS σ).1 ℓ) (g.1 ℓ)) * (Real.sqrt (k.factorial : ℝ))⁻¹)
      fun _ ↦ rfl
  rw [hperm_sum]
  have hinner_perm : ∀ σ : Equiv.Perm (Fin k),
      (∑ τ : Equiv.Perm (Fin k),
        ∏ ℓ : Fin k,
          X ((S.orderIsoOfFin hS (σ ℓ) : Fin n)) ((T.orderIsoOfFin hT (τ ℓ) : Fin n))) =
        (submatrixOfFinset X S T hS hT).permanent := by
    intro σ
    rw [Matrix.permanent]
    let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
      (Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulLeft σ)
    have he : ∀ τ : Equiv.Perm (Fin k), e τ = σ * τ⁻¹ := fun _ ↦ rfl
    have hprod_eq : ∀ τ : Equiv.Perm (Fin k),
        (∏ ℓ : Fin k,
          X ((S.orderIsoOfFin hS (σ ℓ) : Fin n)) ((T.orderIsoOfFin hT (τ ℓ) : Fin n))) =
          ∏ ℓ' : Fin k, submatrixOfFinset X S T hS hT (e τ ℓ') ℓ' := fun τ ↦ by
      rw [← Equiv.prod_comp τ
        (fun ℓ' ↦ submatrixOfFinset X S T hS hT (e τ ℓ') ℓ')]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      rw [submatrixOfFinset_apply, he τ, Equiv.Perm.mul_apply]
      simp
    simp_rw [hprod_eq]
    exact Equiv.sum_comp e
      (fun ρ : Equiv.Perm (Fin k) ↦ ∏ ℓ' : Fin k, submatrixOfFinset X S T hS hT (ρ ℓ') ℓ')
  calc
    (∑ σ : Equiv.Perm (Fin k),
        (∑ τ : Equiv.Perm (Fin k),
          (∏ ℓ : Fin k,
            X ((S.orderIsoOfFin hS (σ ℓ) : Fin n)) ((T.orderIsoOfFin hT (τ ℓ) : Fin n))) *
            (Real.sqrt (k.factorial : ℝ))⁻¹) *
          (Real.sqrt (k.factorial : ℝ))⁻¹)
        = ∑ σ : Equiv.Perm (Fin k),
            ((∑ τ : Equiv.Perm (Fin k),
              ∏ ℓ : Fin k,
                X ((S.orderIsoOfFin hS (σ ℓ) : Fin n)) ((T.orderIsoOfFin hT (τ ℓ) : Fin n))) *
              (k.factorial : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← Finset.sum_mul, mul_assoc, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ = ∑ _ : Equiv.Perm (Fin k),
          (submatrixOfFinset X S T hS hT).permanent * (k.factorial : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [hinner_perm σ]
    _ = (submatrixOfFinset X S T hS hT).permanent := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          rw [mul_comm _ ((k.factorial : ℝ)⁻¹), ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- The uniform sum $u_k = \sum_{|S|=k} v_S$ of all $k$-subset subpermanent vectors. -/
noncomputable def isotropicTensor (n k : ℕ) : TensorPow n k :=
  ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
    subpermVec k S.1

/-- Definitional expansion of `isotropicTensor`. -/
theorem isotropicTensor_def (n k : ℕ) :
    isotropicTensor n k =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
        subpermVec k S.1 :=
  rfl

@[simp, grind =]
theorem isotropicTensor_apply (n k : ℕ) (f : Fin k → Fin n) :
    isotropicTensor n k f =
      if Function.Injective f then (Real.sqrt (k.factorial : ℝ))⁻¹ else 0 := by
  classical
  rw [isotropicTensor_def, piLp_sum_apply]
  split_ifs with hf
  · let S₀ : Finset (Fin n) := Finset.univ.image f
    have hS₀_card : S₀.card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let x₀ : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} :=
      ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩⟩
    rw [Finset.sum_eq_single x₀]
    · simp [x₀, S₀, hf]
    · intro S _ hne
      have hS_ne : Finset.univ.image f ≠ S.1 := fun h ↦
        hne (Subtype.ext (by simp [x₀, S₀, h]))
      simp [hS_ne]
    · intro h
      exact (h (Finset.mem_attach _ _)).elim
  · refine Finset.sum_eq_zero fun S _ ↦ ?_
    simp [hf]

/-- The projected isotropic tensor $w = Q^{\otimes k} u_k$ in the zero-sum tensor subspace. -/
noncomputable def projIsotropicTensor (n k : ℕ) : TensorPow n k :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k)) (isotropicTensor n k)

/-- Definitional expansion of `projIsotropicTensor`. -/
theorem projIsotropicTensor_def (n k : ℕ) :
    projIsotropicTensor n k =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k))
        (isotropicTensor n k) :=
  rfl

/-- Quadratic form representation $\sigma_k(X) = \langle u_k, X^{\otimes k} u_k \rangle$ for any
square matrix $X$. -/
theorem subpermanentSum_eq_inner_isotropicTensor {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    subpermanentSum X k =
      ⟪isotropicTensor n k,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X k)) (isotropicTensor n k)⟫_ℝ := by
  rw [isotropicTensor_def, map_sum, inner_sum]
  simp_rw [sum_inner]
  rw [Finset.sum_comm, subpermanentSum_def]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  exact (inner_subpermVec_tensorPowMatrix X
    (Finset.mem_powersetCard.mp S.2).2 (Finset.mem_powersetCard.mp T.2).2).symm

/-- Quadratic form representation $\sigma_k(X) = \langle w, X^{\otimes k} w \rangle$ for any
zero-margin matrix $X$. -/
theorem subpermanentSum_eq_inner_projIsotropicTensor {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasZeroMargins X) (k : ℕ) :
    subpermanentSum X k =
      ⟪projIsotropicTensor n k,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X k)) (projIsotropicTensor n k)⟫_ℝ := by
  rw [projIsotropicTensor_def]
  nth_rw 1 [← zeroSumProj_transpose n, ← tensorPowMatrix_transpose]
  rw [← inner_toEuclideanCLM_eq_transpose]
  have hmul :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k))
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X k))
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k))
              (isotropicTensor n k))) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X k)) (isotropicTensor n k) := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k)) *
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X k)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k))))
        (isotropicTensor n k) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X k)) (isotropicTensor n k)
    rw [← map_mul, ← map_mul, ← tensorPowMatrix_mul, ← tensorPowMatrix_mul,
      mul_zeroSumProj_of_hasZeroMargins hX, zeroSumProj_mul_of_hasZeroMargins hX]
  rw [hmul, subpermanentSum_eq_inner_isotropicTensor]

/-- Identity $\sigma_k(Q) = \|w\|^2$ for the orthogonal projection $Q = I_n - J_n$. -/
theorem subpermanentSum_zeroSumProj_eq_norm_sq {n k : ℕ} (hn : 1 ≤ n) :
    subpermanentSum (zeroSumProj n) k = ‖projIsotropicTensor n k‖ ^ 2 := by
  rw [subpermanentSum_eq_inner_projIsotropicTensor (hasZeroMargins_zeroSumProj hn) k,
    projIsotropicTensor_def]
  have hidem :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k))
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k))
            (isotropicTensor n k)) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k))
          (isotropicTensor n k) := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k)) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k)))
        (isotropicTensor n k) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k)) (isotropicTensor n k)
    rw [← map_mul, ← tensorPowMatrix_mul, zeroSumProj_mul_self hn]
  rw [hidem, real_inner_self_eq_norm_sq]

/-- Nonnegativity $\sigma_k(Q) \ge 0$ for `1 ≤ n`. -/
theorem subpermanentSum_zeroSumProj_nonneg {n k : ℕ} (hn : 1 ≤ n) :
    0 ≤ subpermanentSum (zeroSumProj n) k := by
  rw [subpermanentSum_zeroSumProj_eq_norm_sq hn]
  positivity

/-! ### 3. Zero-Sum Subspace and One-Factor Marginal Isotropy -/

/-- The zero-sum hyperplane $H = \mathbf{1}^\perp = \{v \in \mathbb{R}^n : \sum_i v_i = 0\}$. -/
noncomputable def zeroSumSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))})ᗮ

/-- Definitional expansion of `zeroSumSubspace`. -/
theorem zeroSumSubspace_def (n : ℕ) :
    zeroSumSubspace n = (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))})ᗮ :=
  rfl

@[simp, grind =]
theorem mem_zeroSumSubspace_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ zeroSumSubspace n ↔ ∑ i : Fin n, v i = 0 := by
  rw [zeroSumSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right, euclidean_inner_eq]
  simp

/-- Dimension of the zero-sum hyperplane: $\dim H = n - 1$ for `1 ≤ n`. -/
theorem finrank_zeroSumSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (zeroSumSubspace n) = n - 1 := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp [ones] at h0
  have hspan : Module.finrank ℝ (Submodule.span ℝ {ones}) = 1 :=
    finrank_span_singleton hones_ne
  have hsum := (Submodule.span ℝ {ones}).finrank_add_finrank_orthogonal
  rw [hspan, finrank_euclideanSpace_fin] at hsum
  change 1 + Module.finrank ℝ (zeroSumSubspace n) = n at hsum
  omega

/-- For `1 ≤ n`, `zeroSumProj n` maps every vector into `zeroSumSubspace n`. -/
theorem zeroSumProj_toEuclideanCLM_mem {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) x ∈ zeroSumSubspace n := by
  rw [mem_zeroSumSubspace_iff]
  simp_rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul, (hasZeroMargins_zeroSumProj hn).2 j, zero_mul]

/-- On `zeroSumSubspace n`, `zeroSumProj n` acts as the identity. -/
theorem zeroSumProj_toEuclideanCLM_eq_self {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ zeroSumSubspace n) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) v = v := by
  rw [mem_zeroSumSubspace_iff] at hv
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [zeroSumProj_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hv, mul_zero, sub_zero]

/-- If `HasZeroMargins X`, then `Matrix.toEuclideanCLM (𝕜 := ℝ) X` maps every vector into
`zeroSumSubspace n`. -/
theorem toEuclideanCLM_mem_zeroSumSubspace_of_hasZeroMargins {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : HasZeroMargins X)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) X) x ∈ zeroSumSubspace n := by
  rw [mem_zeroSumSubspace_iff]
  simp_rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul, hX.2 j, zero_mul]

/-- Contraction of a $(k+1)$-tensor $z$ against a vector $v \in \mathbb{R}^n$ in slot $\ell$. -/
noncomputable def contractTensor {n k : ℕ} (ℓ : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin n)) (z : TensorPow n (k + 1)) : TensorPow n k :=
  WithLp.toLp 2 fun g : Fin k → Fin n ↦ ∑ i : Fin n, v i * z (Fin.insertNth ℓ i g)

/-- Definitional expansion of `contractTensor`. -/
theorem contractTensor_def {n k : ℕ} (ℓ : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin n)) (z : TensorPow n (k + 1)) :
    contractTensor ℓ v z =
      WithLp.toLp 2 fun g : Fin k → Fin n ↦ ∑ i : Fin n, v i * z (Fin.insertNth ℓ i g) :=
  rfl

@[simp, grind =]
theorem contractTensor_apply {n k : ℕ} (ℓ : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin n)) (z : TensorPow n (k + 1)) (g : Fin k → Fin n) :
    contractTensor ℓ v z g = ∑ i : Fin n, v i * z (Fin.insertNth ℓ i g) :=
  rfl

/-- Additivity of `contractTensor` in the tensor argument. -/
theorem contractTensor_add_right {n k : ℕ} (ℓ : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin n)) (z₁ z₂ : TensorPow n (k + 1)) :
    contractTensor ℓ v (z₁ + z₂) = contractTensor ℓ v z₁ + contractTensor ℓ v z₂ := by
  ext g
  simp [mul_add, Finset.sum_add_distrib]

/-- Homogeneity of `contractTensor` in the tensor argument. -/
theorem contractTensor_smul_right {n k : ℕ} (ℓ : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (z : TensorPow n (k + 1)) :
    contractTensor ℓ v (c • z) = c • contractTensor ℓ v z := by
  ext g
  simp only [contractTensor_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Contraction of a pure tensor factors out the inner product in the contracted slot. -/
theorem contractTensor_pureTensor {n k : ℕ} (ℓ : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin n)) (x : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :
    contractTensor ℓ v (pureTensor x) =
      ⟪v, x ℓ⟫_ℝ • pureTensor (fun j ↦ x (ℓ.succAbove j)) := by
  ext g
  have hprod : ∀ i : Fin n,
      (∏ m : Fin (k + 1), x m (Fin.insertNth (α := fun _ ↦ Fin n) ℓ i g m)) =
        x ℓ i * ∏ j : Fin k, x (ℓ.succAbove j) (g j) := fun i ↦ by
    rw [Fin.prod_univ_succAbove
      (fun m : Fin (k + 1) ↦ x m (Fin.insertNth (α := fun _ ↦ Fin n) ℓ i g m)) ℓ]
    simp
  simp only [contractTensor_apply, pureTensor_apply, PiLp.smul_apply, smul_eq_mul,
    euclidean_inner_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hprod i]
  ring

/-- Simultaneous coordinate permutations fix `projIsotropicTensor n k`. -/
theorem projIsotropicTensor_perm {n k : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin k → Fin n) :
    projIsotropicTensor n k (π ∘ f) = projIsotropicTensor n k f := by
  rw [projIsotropicTensor_def]
  simp_rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, tensorPowMatrix_apply,
    isotropicTensor_apply]
  refine (Equiv.sum_comp (Equiv.piCongrRight fun _ ↦ π)
    (fun h : Fin k → Fin n ↦
      (∏ ℓ : Fin k, zeroSumProj n (π (f ℓ)) (h ℓ)) *
        if Function.Injective h then (Real.sqrt (k.factorial : ℝ))⁻¹ else 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hpi : ⇑(Equiv.piCongrRight fun _ : Fin k ↦ π) h = fun ℓ ↦ π (h ℓ) :=
    funext fun ℓ ↦ Equiv.piCongrRight_apply _ h ℓ
  have hinj : Function.Injective (fun ℓ ↦ π (h ℓ)) ↔ Function.Injective h :=
    π.injective.of_comp_iff h
  have hproj :
      (∏ ℓ : Fin k, zeroSumProj n (π (f ℓ)) (π (h ℓ))) =
        ∏ ℓ : Fin k, zeroSumProj n (f ℓ) (h ℓ) := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp [zeroSumProj_apply, π.injective.eq_iff]
  rw [hpi]
  simp [hinj]

/-- One-factor marginal isotropy of $w = Q^{\otimes(k+1)} u_{k+1}$: for $2 \le n$ and every
$v \in H$, contracting $w$ with $v$ in any slot $\ell$ has squared norm
$\frac{\|w\|^2}{n - 1} \|v\|^2$. -/
theorem norm_sq_contractTensor_projIsotropicTensor {n k : ℕ} (hn : 2 ≤ n)
    (ℓ : Fin (k + 1)) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ zeroSumSubspace n) :
    ‖contractTensor ℓ v (projIsotropicTensor n (k + 1))‖ ^ 2 =
      (‖projIsotropicTensor n (k + 1)‖ ^ 2 / ((n : ℝ) - 1)) * ‖v‖ ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  let w : TensorPow n (k + 1) := projIsotropicTensor n (k + 1)
  let M : Fin n → Fin n → ℝ := fun i j ↦
    ∑ g : Fin k → Fin n, w (Fin.insertNth ℓ i g) * w (Fin.insertNth ℓ j g)
  have hM_perm : ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), M (π i) (π j) = M i j := by
    intro π i j
    refine (Equiv.sum_comp (Equiv.piCongrRight fun _ ↦ π)
      (fun g : Fin k → Fin n ↦
        w (Fin.insertNth ℓ (π i) g) * w (Fin.insertNth ℓ (π j) g))).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hins : ∀ a : Fin n,
        Fin.insertNth ℓ (π a) ((Equiv.piCongrRight fun _ ↦ π) g) =
          π ∘ Fin.insertNth ℓ a g := fun a ↦ by
      ext q
      rcases eq_or_ne q ℓ with rfl | hq
      · simp
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hq
        simp [Equiv.piCongrRight_apply]
    rw [hins i, hins j, projIsotropicTensor_perm, projIsotropicTensor_perm]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let d : ℝ := M i₀ i₀
  let c : ℝ := M i₀ i₁
  have hM_diag : ∀ i : Fin n, M i i = d := fun i ↦ by
    have h := hM_perm (Equiv.swap i₀ i) i₀ i₀
    simpa [d] using h
  have hM_off : ∀ i j : Fin n, i ≠ j → M i j = c := fun i j hij ↦ by
    let π₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
    have hπ1_0 : π₁ i₀ = i := Equiv.swap_apply_left i₀ i
    have hπ1_1_ne : π₁ i₁ ≠ i := by
      intro heq
      exact hi01 (π₁.injective (hπ1_0.trans heq.symm))
    let π₂ : Equiv.Perm (Fin n) := Equiv.swap (π₁ i₁) j
    let π : Equiv.Perm (Fin n) := π₁.trans π₂
    have hπ0 : π i₀ = i := by
      simp [π, π₂, hπ1_0, Equiv.swap_apply_of_ne_of_ne hπ1_1_ne.symm hij]
    have hπ1 : π i₁ = j := by
      simp [π, π₂]
    have h := hM_perm π i₀ i₁
    simpa [c, hπ0, hπ1] using h
  have hM_entry : ∀ i j : Fin n, M i j = (d - c) * (if i = j then 1 else 0) + c := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp [hM_diag i]
    · simp [hij, hM_off i j hij]
  have hw_col_zero : ∀ g : Fin k → Fin n, ∑ j : Fin n, w (Fin.insertNth ℓ j g) = 0 := by
    intro g
    dsimp [w]
    rw [projIsotropicTensor_def]
    simp_rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, tensorPowMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hprod : ∀ j : Fin n,
        (∏ m : Fin (k + 1), zeroSumProj n (Fin.insertNth (α := fun _ ↦ Fin n) ℓ j g m) (h m)) =
          zeroSumProj n j (h ℓ) *
            ∏ m : Fin k, zeroSumProj n (g m) (h (ℓ.succAbove m)) := fun j ↦ by
      rw [Fin.prod_univ_succAbove
        (fun m : Fin (k + 1) ↦
          zeroSumProj n (Fin.insertNth (α := fun _ ↦ Fin n) ℓ j g m) (h m)) ℓ]
      simp
    simp_rw [hprod, ← Finset.sum_mul]
    rw [(hasZeroMargins_zeroSumProj hn1).2 (h ℓ), zero_mul, zero_mul]
  have hrow_sum : ∑ j : Fin n, M i₀ j = 0 := by
    simp_rw [M]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [← Finset.mul_sum, hw_col_zero g, mul_zero]
  have hdc_rel : (d - c) + (n : ℝ) * c = 0 := by
    have h := hrow_sum
    simp_rw [hM_entry] at h
    simpa [Finset.sum_add_distrib, Finset.sum_ite_eq'] using h
  have htrace : (n : ℝ) * d = ‖w‖ ^ 2 := by
    have h1 : ∑ i : Fin n, M i i = (n : ℝ) * d := by
      simp [hM_diag]
    have h2 : ∑ i : Fin n, M i i = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [M, ← sq]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (finFunSuccEquiv n k ℓ)
        (fun p : Fin n × (Fin k → Fin n) ↦ w (Fin.insertNth ℓ p.1 p.2) ^ 2)
        (fun f : Fin (k + 1) → Fin n ↦ w f ^ 2) (fun _ ↦ rfl)
    exact h1.symm.trans h2
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdc_val : d - c = ‖w‖ ^ 2 / ((n : ℝ) - 1) := by
    have hmul : ((n : ℝ) - 1) * (d - c) = ‖w‖ ^ 2 := by
      calc ((n : ℝ) - 1) * (d - c)
          = (n : ℝ) * d - ((d - c) + (n : ℝ) * c) := by ring
        _ = ‖w‖ ^ 2 - 0 := by rw [htrace, hdc_rel]
        _ = ‖w‖ ^ 2 := sub_zero _
    exact (eq_div_iff hn1_ne).mpr (by rw [mul_comm]; exact hmul)
  rw [mem_zeroSumSubspace_iff] at hv
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [contractTensor_apply]
  have hquad :
      (∑ g : Fin k → Fin n,
          (∑ i : Fin n, v i * w (Fin.insertNth ℓ i g)) ^ 2) =
        (‖w‖ ^ 2 / ((n : ℝ) - 1)) * ‖v‖ ^ 2 := by
    simp_rw [sq]
    calc
      (∑ g : Fin k → Fin n,
          (∑ i : Fin n, v i * w (Fin.insertNth ℓ i g)) *
            (∑ j : Fin n, v j * w (Fin.insertNth ℓ j g)))
          = ∑ i : Fin n, ∑ j : Fin n, v i * v j * M i j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [M, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((d - c) * (if i = j then v i * v j else 0) + c * (v i * v j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hM_entry i j]
            split_ifs <;> ring
      _ = (d - c) * (∑ i : Fin n, v i * v i) +
            c * ((∑ i : Fin n, v i) * (∑ j : Fin n, v j)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
      _ = (‖w‖ ^ 2 / ((n : ℝ) - 1)) * ‖v‖ ^ 2 := by
            simp_rw [← sq]
            rw [hdc_val, ← EuclideanSpace.real_norm_sq_eq, hv]
            ring
    rw [sq, sq]
  exact hquad

private lemma eq_sum_inner_of_mem_span_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ι → E} (he : Orthonormal ℝ e) {z : E} (hz : z ∈ Submodule.span ℝ (Set.range e)) :
    z = ∑ α : ι, ⟪e α, z⟫_ℝ • e α := by
  classical
  let z' : E := ∑ α : ι, ⟪e α, z⟫_ℝ • e α
  have hz'_mem : z' ∈ Submodule.span ℝ (Set.range e) :=
    Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have horth : ∀ β : ι, ⟪e β, z - z'⟫_ℝ = 0 := fun β ↦ by
    rw [inner_sub_right, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp he β]
    simp
  have hmem_orth : z - z' ∈ (Submodule.span ℝ (Set.range e))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨β, rfl⟩
      exact horth β
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]
  have hinner : ⟪z - z', z - z'⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      ((Submodule.span ℝ (Set.range e)).sub_mem hz hz'_mem) hmem_orth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

private lemma norm_sq_sum_smul_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ι → E} (he : Orthonormal ℝ e) (c : ι → ℝ) :
    ‖∑ α : ι, c α • e α‖ ^ 2 = ∑ α : ι, c α ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [inner_smul_left, conj_trivial, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp he α]
  simp [sq]

/-- Orthonormal product family from an orthonormal family in `EuclideanSpace ℝ (Fin n)`. -/
theorem orthonormal_pureTensor {n k m : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n)}
    (hh : Orthonormal ℝ h) :
    Orthonormal ℝ (fun α : Fin k → Fin m ↦ pureTensor (h ∘ α)) := by
  classical
  refine orthonormal_iff_ite.mpr fun α β ↦ ?_
  rw [inner_pureTensor]
  split_ifs with hαβ
  · subst hαβ
    refine Finset.prod_eq_one fun ℓ _ ↦ ?_
    have h1 := orthonormal_iff_ite.mp hh (α ℓ) (α ℓ)
    simp only [↓reduceIte] at h1
    exact h1
  · have hne : ∃ ℓ : Fin k, α ℓ ≠ β ℓ := by
      by_contra hall
      push Not at hall
      exact hαβ (funext hall)
    obtain ⟨ℓ, hℓ⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (hh.2 hℓ)

/-- Parseval identity for a single-slot contraction against an orthonormal family. -/
theorem sum_inner_pureTensor_sq_eq_norm_sq_contractTensor {n k m : ℕ}
    {h : Fin m → EuclideanSpace ℝ (Fin n)} (hh : Orthonormal ℝ h)
    (ℓ : Fin (k + 1)) (a : Fin m) {z : TensorPow n (k + 1)}
    (hz : z ∈ Submodule.span ℝ (Set.range fun α : Fin (k + 1) → Fin m ↦ pureTensor (h ∘ α))) :
    ∑ α : {α : Fin (k + 1) → Fin m // α ℓ = a}, ⟪pureTensor (h ∘ α.1), z⟫_ℝ ^ 2 =
      ‖contractTensor ℓ (h a) z‖ ^ 2 := by
  classical
  have hz_exp : z = ∑ α : Fin (k + 1) → Fin m, ⟪pureTensor (h ∘ α), z⟫_ℝ • pureTensor (h ∘ α) :=
    eq_sum_inner_of_mem_span_orthonormal (orthonormal_pureTensor hh) hz
  have hcon :
      contractTensor ℓ (h a) z =
        ∑ β : Fin k → Fin m,
          ⟪pureTensor (h ∘ Fin.insertNth ℓ a β), z⟫_ℝ • pureTensor (h ∘ β) := by
    conv_lhs => rw [hz_exp]
    have hmap : ∀ s : Finset (Fin (k + 1) → Fin m),
        contractTensor ℓ (h a) (∑ α ∈ s, ⟪pureTensor (h ∘ α), z⟫_ℝ • pureTensor (h ∘ α)) =
          ∑ α ∈ s, ⟪pureTensor (h ∘ α), z⟫_ℝ • contractTensor ℓ (h a) (pureTensor (h ∘ α)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        ext g
        simp
      | insert α t hα ih =>
        rw [Finset.sum_insert hα, contractTensor_add_right, contractTensor_smul_right, ih,
          Finset.sum_insert hα]
    rw [hmap]
    simp_rw [contractTensor_pureTensor, Function.comp_apply, orthonormal_iff_ite.mp hh a]
    have hsplit :
        (∑ α : Fin (k + 1) → Fin m,
            ⟪pureTensor (h ∘ α), z⟫_ℝ •
              ((if a = α ℓ then (1 : ℝ) else 0) •
                pureTensor (fun j : Fin k ↦ h (α (ℓ.succAbove j))))) =
          ∑ p : Fin m × (Fin k → Fin m),
            ⟪pureTensor (h ∘ Fin.insertNth ℓ p.1 p.2), z⟫_ℝ •
              ((if a = p.1 then (1 : ℝ) else 0) • pureTensor (h ∘ p.2)) := by
      refine (Fintype.sum_equiv (finFunSuccEquiv m k ℓ)
        (fun p : Fin m × (Fin k → Fin m) ↦
          ⟪pureTensor (h ∘ Fin.insertNth ℓ p.1 p.2), z⟫_ℝ •
            ((if a = p.1 then (1 : ℝ) else 0) • pureTensor (h ∘ p.2)))
        (fun α : Fin (k + 1) → Fin m ↦
          ⟪pureTensor (h ∘ α), z⟫_ℝ •
            ((if a = α ℓ then (1 : ℝ) else 0) •
              pureTensor (fun j : Fin k ↦ h (α (ℓ.succAbove j)))))
        fun p ↦ by
          dsimp [finFunSuccEquiv]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rfl).symm
    rw [hsplit, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
      (fun hmem ↦ (hmem (Finset.mem_univ a)).elim)]
    simp
  rw [hcon, norm_sq_sum_smul_orthonormal (orthonormal_pureTensor hh)]
  exact (Fintype.sum_equiv (insertNthSliceEquiv m k ℓ a)
    (fun β : Fin k → Fin m ↦ ⟪pureTensor (h ∘ Fin.insertNth ℓ a β), z⟫_ℝ ^ 2)
    (fun α : {α : Fin (k + 1) → Fin m // α ℓ = a} ↦ ⟪pureTensor (h ∘ α.1), z⟫_ℝ ^ 2)
    fun _ ↦ by dsimp [insertNthSliceEquiv]).symm

/-- For `1 ≤ n`, `projIsotropicTensor n k` lies in the span of product tensors formed from any
orthonormal basis of `zeroSumSubspace n`. -/
theorem projIsotropicTensor_mem_span_pureTensor {n k m : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin m) ℝ (zeroSumSubspace n)) :
    projIsotropicTensor n k ∈
      Submodule.span ℝ
        (Set.range fun α : Fin k → Fin m ↦
          pureTensor (fun ℓ ↦ (b (α ℓ) : EuclideanSpace ℝ (Fin n)))) := by
  let h : Fin m → EuclideanSpace ℝ (Fin n) := fun a ↦ (b a : EuclideanSpace ℝ (Fin n))
  have hpure_mem : ∀ y : Fin k → EuclideanSpace ℝ (Fin n),
      (∀ ℓ, y ℓ ∈ zeroSumSubspace n) →
      pureTensor y ∈ Submodule.span ℝ (Set.range fun α : Fin k → Fin m ↦ pureTensor (h ∘ α)) := by
    intro y hy
    have hy_eq : y = fun ℓ ↦ ∑ a : Fin m, b.repr ⟨y ℓ, hy ℓ⟩ a • h a := by
      ext ℓ i
      have hrepr : (⟨y ℓ, hy ℓ⟩ : zeroSumSubspace n) = ∑ a : Fin m, b.repr ⟨y ℓ, hy ℓ⟩ a • b a :=
        (b.sum_repr ⟨y ℓ, hy ℓ⟩).symm
      have hcoe := congrArg (fun u : zeroSumSubspace n ↦ (u : EuclideanSpace ℝ (Fin n)) i) hrepr
      simpa [h, piLp_sum_apply] using hcoe
    rw [hy_eq, pureTensor_sum_pi]
    exact Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  let stdVec : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ WithLp.toLp 2 (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0)
  have hu_span :
      isotropicTensor n k ∈
        Submodule.span ℝ
          (Set.range fun f : Fin k → Fin n ↦ pureTensor (fun ℓ ↦ stdVec (f ℓ))) := by
    have hu_eq :
        isotropicTensor n k =
          ∑ f : Fin k → Fin n,
            isotropicTensor n k f • pureTensor (fun ℓ ↦ stdVec (f ℓ)) := by
      ext g
      rw [piLp_sum_apply, Finset.sum_eq_single g]
      · simp only [PiLp.smul_apply, smul_eq_mul, pureTensor_apply, stdVec]
        split_ifs <;> simp
      · intro f _ hfg
        have hne : ∃ ℓ : Fin k, f ℓ ≠ g ℓ := by
          by_contra hall
          push Not at hall
          exact hfg (funext hall)
        obtain ⟨ℓ, hℓ⟩ := hne
        simp only [PiLp.smul_apply, smul_eq_mul, pureTensor_apply]
        have hzero : (∏ m : Fin k, stdVec (f m) (g m)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [stdVec, hℓ.symm])
        rw [hzero, mul_zero]
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    rw [hu_eq]
    exact Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  rw [projIsotropicTensor_def]
  refine Submodule.span_induction (p := fun z _ ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix (zeroSumProj n) k)) z ∈
        Submodule.span ℝ (Set.range fun α : Fin k → Fin m ↦ pureTensor (h ∘ α)))
    ?_ ?_ ?_ ?_ hu_span
  · rintro _ ⟨f, rfl⟩
    rw [toEuclideanCLM_tensorPowMatrix_pureTensor]
    exact hpure_mem _ fun ℓ ↦ zeroSumProj_toEuclideanCLM_mem hn _
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

/-! ### 4. SVD on the Zero-Sum Subspace and Lemma 3.1 -/

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

private lemma prod_le_inv_card_sum_sq {k : ℕ} (hk : 2 ≤ k) {s : Fin k → ℝ}
    (hs0 : ∀ ℓ, 0 ≤ s ℓ) (hs1 : ∀ ℓ, s ℓ ≤ 1) :
    (∏ ℓ : Fin k, s ℓ) ≤ (1 / (k : ℝ)) * ∑ ℓ : Fin k, s ℓ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hexp_le : (2 : ℝ) * (k : ℝ)⁻¹ ≤ 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [mul_inv_le_iff₀ hk_pos, one_mul]
    exact hk2
  have hfactor : ∀ ℓ : Fin k, s ℓ ≤ (s ℓ ^ 2) ^ ((k : ℝ)⁻¹) := fun ℓ ↦ by
    rcases eq_or_lt_of_le (hs0 ℓ) with hzero | hpos
    · rw [← hzero]
      simp [hk_pos.ne']
    · rw [← Real.rpow_natCast (s ℓ) 2, ← Real.rpow_mul hpos.le, Nat.cast_ofNat]
      conv_lhs => rw [← Real.rpow_one (s ℓ)]
      exact Real.rpow_le_rpow_of_exponent_ge hpos (hs1 ℓ) hexp_le
  calc
    (∏ ℓ : Fin k, s ℓ)
        ≤ ∏ ℓ : Fin k, (s ℓ ^ 2) ^ ((k : ℝ)⁻¹) :=
          finset_prod_le_prod Finset.univ s (fun ℓ ↦ (s ℓ ^ 2) ^ ((k : ℝ)⁻¹))
            (fun ℓ _ ↦ hs0 ℓ) (fun ℓ _ ↦ hfactor ℓ)
    _ ≤ ∑ ℓ : Fin k, (k : ℝ)⁻¹ * s ℓ ^ 2 :=
          Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin k ↦ (k : ℝ)⁻¹)
            (fun ℓ : Fin k ↦ s ℓ ^ 2) (fun _ _ ↦ by positivity) (by simp [hk_pos.ne'])
            (fun ℓ _ ↦ sq_nonneg (s ℓ))
    _ = (1 / (k : ℝ)) * ∑ ℓ : Fin k, s ℓ ^ 2 := by
          rw [← Finset.mul_sum, one_div]

private lemma sum_sq_singularValues_zeroSumSubspace {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hmargin : HasZeroMargins X)
    (T : zeroSumSubspace n →ₗ[ℝ] zeroSumSubspace n)
    (hT : ∀ v : zeroSumSubspace n,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) X) v.1 = (T v : EuclideanSpace ℝ (Fin n))) :
    ∑ i : Fin (Module.finrank ℝ (zeroSumSubspace n)), T.singularValues i ^ 2 = X.frobNormSq := by
  let H := zeroSumSubspace n
  let m := Module.finrank ℝ H
  let vBasis : OrthonormalBasis (Fin m) ℝ H := T.rightSingularBasis
  let fam : Fin m ⊕ Unit → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun i : Fin m ↦ (vBasis i : EuclideanSpace ℝ (Fin n))) (fun _ ↦ 0)
  have hfam_orth : Orthonormal ℝ ((Set.range Sum.inl).domRestrict fam) := by
    refine orthonormal_iff_ite.mpr ?_
    rintro ⟨x, i, rfl⟩ ⟨y, j, rfl⟩
    simp only [Set.domRestrict_apply, fam, Sum.elim_inl]
    by_cases hij : i = j
    · subst hij
      have h1 := orthonormal_iff_ite.mp vBasis.orthonormal i i
      simp only [↓reduceIte] at h1 ⊢
      exact h1
    · have h0 := orthonormal_iff_ite.mp vBasis.orthonormal i j
      simp only [hij, ↓reduceIte] at h0
      split_ifs with h
      · exact (hij (Sum.inl.inj (Subtype.mk.inj h))).elim
      · exact h0
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin m ⊕ Unit) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
    have hm : m = n - 1 := finrank_zeroSumSubspace hn
    omega
  obtain ⟨B, hB⟩ := hfam_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hB_inl : ∀ i : Fin m, B (Sum.inl i) = (vBasis i : EuclideanSpace ℝ (Fin n)) := fun i ↦ by
    simpa [fam] using hB (Sum.inl i) ⟨i, rfl⟩
  have hB_inr_zero : (Matrix.toEuclideanCLM (𝕜 := ℝ) X) (B (Sum.inr ())) = 0 := by
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    have horth_H : B (Sum.inr ()) ∈ (zeroSumSubspace n)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_exp : (⟨u, hu⟩ : H) = ∑ i : Fin m, vBasis.repr ⟨u, hu⟩ i • vBasis i :=
        (vBasis.sum_repr ⟨u, hu⟩).symm
      have hu_coe : u = ∑ i : Fin m, vBasis.repr ⟨u, hu⟩ i • B (Sum.inl i) := by
        have h1 := congrArg (fun x : H ↦ (x : EuclideanSpace ℝ (Fin n))) hu_exp
        simpa [hB_inl, piLp_sum_apply] using h1
      rw [hu_coe, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, conj_trivial,
        orthonormal_iff_ite.mp B.orthonormal (Sum.inl i) (Sum.inr ())]
      simp
    have hspan_mem : B (Sum.inr ()) ∈ Submodule.span ℝ {ones} := by
      have h := horth_H
      rw [zeroSumSubspace_def, Submodule.orthogonal_orthogonal] at h
      exact h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan_mem
    rw [← hc, map_smul]
    have hones_zero : (Matrix.toEuclideanCLM (𝕜 := ℝ) X) ones = 0 := by
      ext r
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      simpa [ones] using hmargin.1 r
    rw [hones_zero, smul_zero]
  have hparseval :
      (∑ x : Fin m ⊕ Unit, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) X) (B x)‖ ^ 2) = X.frobNormSq := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [Finset.sum_comm]
    have hrow : ∀ r : Fin n,
        (∑ x : Fin m ⊕ Unit, (((Matrix.toEuclideanCLM (𝕜 := ℝ) X) (B x)) r) ^ 2) =
          ∑ c : Fin n, (X r c) ^ 2 := by
      intro r
      let er : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ r
      have hcoord : ∀ y : EuclideanSpace ℝ (Fin n), y r = ⟪er, y⟫_ℝ := fun y ↦
        (EuclideanSpace.basisFun_inner (Fin n) ℝ y r).symm
      have hterm : ∀ x : Fin m ⊕ Unit,
          (((Matrix.toEuclideanCLM (𝕜 := ℝ) X) (B x)) r) ^ 2 =
            ⟪B x, (Matrix.toEuclideanCLM (𝕜 := ℝ) Xᵀ) er⟫_ℝ ^ 2 := fun x ↦ by
        rw [hcoord, inner_toEuclideanCLM_eq_transpose, real_inner_comm]
      simp_rw [hterm]
      have hpars :
          (∑ x : Fin m ⊕ Unit, ⟪B x, (Matrix.toEuclideanCLM (𝕜 := ℝ) Xᵀ) er⟫_ℝ ^ 2) =
            ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Xᵀ) er‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          B.sum_sq_norm_inner_right ((Matrix.toEuclideanCLM (𝕜 := ℝ) Xᵀ) er)
      rw [hpars, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      simp [er]
    have hfrob : X.frobNormSq = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 :=
      PaperLib.Matrix.frobNormSq_def X
    simp_rw [hrow, hfrob]
  rw [← hparseval, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hB_inr_zero,
    norm_zero, sq, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB_inl i, hT (vBasis i)]
  change T.singularValues i * T.singularValues i = ‖T (vBasis i)‖ * ‖T (vBasis i)‖
  rw [T.norm_apply_rightSingularBasis i]

private lemma abs_sum_prod_mul_le_sq_marginal {ι : Type*} (s : Finset ι)
    (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    |∑ i ∈ s, p i * (a i * b i)| ^ 2 ≤
      (∑ i ∈ s, p i * a i ^ 2) * (∑ i ∈ s, p i * b i ^ 2) := by
  have habs :
      |∑ i ∈ s, p i * (a i * b i)| ≤
        ∑ i ∈ s, (Real.sqrt (p i) * |a i|) * (Real.sqrt (p i) * |b i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hp i), abs_mul]
    exact le_of_eq (by
      calc p i * (|a i| * |b i|)
          = (Real.sqrt (p i) * Real.sqrt (p i)) * (|a i| * |b i|) := by
            rw [Real.mul_self_sqrt (hp i)]
        _ = (Real.sqrt (p i) * |a i|) * (Real.sqrt (p i) * |b i|) := by ring)
  have hsq1 :
      |∑ i ∈ s, p i * (a i * b i)| ^ 2 ≤
        (∑ i ∈ s, (Real.sqrt (p i) * |a i|) * (Real.sqrt (p i) * |b i|)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (p i) * |a i|) (fun i ↦ Real.sqrt (p i) * |b i|)
  have hsimp_sq : ∀ c : ι → ℝ,
      (∑ i ∈ s, (Real.sqrt (p i) * |c i|) ^ 2) = ∑ i ∈ s, p i * c i ^ 2 := fun c ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp i), sq_abs]
  rw [hsimp_sq a, hsimp_sq b] at hsq2
  exact hsq1.trans hsq2

private lemma sum_prod_singularValues_inner_sq_le {n m k' : ℕ}
    (hn2 : 2 ≤ n) (hk : 2 ≤ k' + 1) (s : Fin m → ℝ)
    (hs0 : ∀ a, 0 ≤ s a) (hs1 : ∀ a, s a ≤ 1)
    (frob : ℝ) (hfrob : ∑ a : Fin m, s a ^ 2 = frob)
    (e : Fin m → EuclideanSpace ℝ (Fin n)) (he : Orthonormal ℝ e)
    (hw_span : projIsotropicTensor n (k' + 1) ∈
      Submodule.span ℝ (Set.range fun α : Fin (k' + 1) → Fin m ↦ pureTensor (e ∘ α)))
    (he_mem : ∀ a : Fin m, e a ∈ zeroSumSubspace n) :
    (∑ α : Fin (k' + 1) → Fin m,
        (∏ ℓ : Fin (k' + 1), s (α ℓ)) *
          ⟪pureTensor (e ∘ α), projIsotropicTensor n (k' + 1)⟫_ℝ ^ 2) ≤
      (‖projIsotropicTensor n (k' + 1)‖ ^ 2 / ((n : ℝ) - 1)) * frob := by
  let w : TensorPow n (k' + 1) := projIsotropicTensor n (k' + 1)
  let p : (Fin (k' + 1) → Fin m) → ℝ := fun α ↦ ∏ ℓ : Fin (k' + 1), s (α ℓ)
  have hp_le : ∀ α : Fin (k' + 1) → Fin m,
      p α ≤ (1 / ((k' : ℝ) + 1)) * ∑ ℓ : Fin (k' + 1), s (α ℓ) ^ 2 := fun α ↦ by
    simpa [p] using prod_le_inv_card_sum_sq hk (fun ℓ ↦ hs0 (α ℓ)) (fun ℓ ↦ hs1 (α ℓ))
  have hstep1 :
      (∑ α : Fin (k' + 1) → Fin m, p α * ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2) ≤
        (1 / ((k' : ℝ) + 1)) *
          ∑ ℓ : Fin (k' + 1), ∑ α : Fin (k' + 1) → Fin m,
            s (α ℓ) ^ 2 * ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2 := by
    calc (∑ α : Fin (k' + 1) → Fin m, p α * ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2)
        ≤ ∑ α : Fin (k' + 1) → Fin m,
            ((1 / ((k' : ℝ) + 1)) * ∑ ℓ : Fin (k' + 1), s (α ℓ) ^ 2) *
              ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun α _ ↦
            mul_le_mul_of_nonneg_right (hp_le α) (sq_nonneg _)
      _ = (1 / ((k' : ℝ) + 1)) *
            ∑ ℓ : Fin (k' + 1), ∑ α : Fin (k' + 1) → Fin m,
              s (α ℓ) ^ 2 * ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
  have hslot : ∀ ℓ : Fin (k' + 1),
      (∑ α : Fin (k' + 1) → Fin m, s (α ℓ) ^ 2 * ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2) =
        (‖w‖ ^ 2 / ((n : ℝ) - 1)) * frob := by
    intro ℓ
    have hsplit :
        (∑ α : Fin (k' + 1) → Fin m, s (α ℓ) ^ 2 * ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2) =
          ∑ a : Fin m, ∑ β : Fin k' → Fin m,
            s a ^ 2 * ⟪pureTensor (e ∘ Fin.insertNth ℓ a β), w⟫_ℝ ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (finFunSuccEquiv m k' ℓ)
        (fun q : Fin m × (Fin k' → Fin m) ↦
          s q.1 ^ 2 * ⟪pureTensor (e ∘ Fin.insertNth ℓ q.1 q.2), w⟫_ℝ ^ 2)
        (fun α : Fin (k' + 1) → Fin m ↦
          s (α ℓ) ^ 2 * ⟪pureTensor (e ∘ α), w⟫_ℝ ^ 2)
        fun q ↦ by dsimp [finFunSuccEquiv]; rw [Fin.insertNth_apply_same]).symm
    rw [hsplit]
    have ha_eq : ∀ a : Fin m,
        (∑ β : Fin k' → Fin m, s a ^ 2 * ⟪pureTensor (e ∘ Fin.insertNth ℓ a β), w⟫_ℝ ^ 2) =
          s a ^ 2 * (‖w‖ ^ 2 / ((n : ℝ) - 1)) := fun a ↦ by
      rw [← Finset.mul_sum]
      have hslice :
          (∑ β : Fin k' → Fin m, ⟪pureTensor (e ∘ Fin.insertNth ℓ a β), w⟫_ℝ ^ 2) =
            ∑ α : {α : Fin (k' + 1) → Fin m // α ℓ = a},
              ⟪pureTensor (e ∘ α.1), w⟫_ℝ ^ 2 :=
        Fintype.sum_equiv (insertNthSliceEquiv m k' ℓ a)
          (fun β : Fin k' → Fin m ↦ ⟪pureTensor (e ∘ Fin.insertNth ℓ a β), w⟫_ℝ ^ 2)
          (fun α : {α : Fin (k' + 1) → Fin m // α ℓ = a} ↦ ⟪pureTensor (e ∘ α.1), w⟫_ℝ ^ 2)
          (fun _ ↦ by dsimp [insertNthSliceEquiv])
      rw [hslice, sum_inner_pureTensor_sq_eq_norm_sq_contractTensor he ℓ a hw_span,
        norm_sq_contractTensor_projIsotropicTensor hn2 ℓ (he_mem a), he.1 a, one_pow, mul_one]
    simp_rw [ha_eq, ← Finset.sum_mul, hfrob, mul_comm]
  simp_rw [hslot] at hstep1
  have hk'_ne : (k' : ℝ) + 1 ≠ 0 := by positivity
  refine hstep1.trans_eq ?_
  simp [w, hk'_ne]

/-- Subpermanent bound for zero-margin contractions: for $2 \le k \le n$, if $X$ has zero
margins and $\|X\|_{2\to 2} \le 1$, then
$|\sigma_k(X)| \le \frac{\sigma_k(Q)}{n - 1} \|X\|_F^2$. -/
theorem abs_subpermanentSum_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hmargin : HasZeroMargins X) (hnorm : ‖X‖ ≤ 1) :
    |subpermanentSum X k| ≤ (subpermanentSum (zeroSumProj n) k / ((n : ℝ) - 1)) * X.frobNormSq := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  rcases k with _ | k'
  · omega
  let H := zeroSumSubspace n
  let m := Module.finrank ℝ H
  let T : H →ₗ[ℝ] H :=
    { toFun := fun v ↦
        ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) X) v.1,
          toEuclideanCLM_mem_zeroSumSubspace_of_hasZeroMargins hmargin v.1⟩
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun c v ↦ by ext; simp }
  have hT_coe : ∀ v : H,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) X) v.1 = (T v : EuclideanSpace ℝ (Fin n)) := fun _ ↦ rfl
  let vBasis : OrthonormalBasis (Fin m) ℝ H := T.rightSingularBasis
  obtain ⟨uBasis, huBasis⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let s : Fin m → ℝ := fun i ↦ T.singularValues i
  have hs0 : ∀ i : Fin m, 0 ≤ s i := fun i ↦ T.singularValues_nonneg i
  have hs1 : ∀ i : Fin m, s i ≤ 1 := fun i ↦ by
    refine T.singularValues_le_of_norm_apply_le zero_le_one (fun v ↦ ?_) i
    rw [one_mul]
    change ‖(T v : EuclideanSpace ℝ (Fin n))‖ ≤ ‖v.1‖
    rw [← hT_coe v]
    calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) X) v.1‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ * ‖v.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖X‖ * ‖v.1‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ 1 * ‖v.1‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖v.1‖ := one_mul _
  have hT_svd : ∀ i : Fin m, T (vBasis i) = s i • uBasis i := fun i ↦ by
    rw [T.apply_rightSingularBasis i]
    rcases eq_or_ne (s i) 0 with h0 | hne
    · simp [s, h0]
    · rw [huBasis i i rfl hne]
      simp [s]
  let vVec : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (vBasis i : EuclideanSpace ℝ (Fin n))
  let uVec : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (uBasis i : EuclideanSpace ℝ (Fin n))
  have hv_orth : Orthonormal ℝ vVec := orthonormal_iff_ite.mpr fun i j ↦
    orthonormal_iff_ite.mp vBasis.orthonormal i j
  have hu_orth : Orthonormal ℝ uVec := orthonormal_iff_ite.mpr fun i j ↦
    orthonormal_iff_ite.mp uBasis.orthonormal i j
  have hX_svd : ∀ i : Fin m, (Matrix.toEuclideanCLM (𝕜 := ℝ) X) (vVec i) = s i • uVec i :=
    fun i ↦ by
      have h := congrArg (fun u : H ↦ (u : EuclideanSpace ℝ (Fin n))) (hT_svd i)
      simpa [vVec, uVec, hT_coe] using h
  let w : TensorPow n (k' + 1) := projIsotropicTensor n (k' + 1)
  have hw_v_span :
      w ∈ Submodule.span ℝ (Set.range fun α : Fin (k' + 1) → Fin m ↦ pureTensor (vVec ∘ α)) :=
    projIsotropicTensor_mem_span_pureTensor hn1 vBasis
  have hw_u_span :
      w ∈ Submodule.span ℝ (Set.range fun α : Fin (k' + 1) → Fin m ↦ pureTensor (uVec ∘ α)) :=
    projIsotropicTensor_mem_span_pureTensor hn1 uBasis
  let bCoeff : (Fin (k' + 1) → Fin m) → ℝ := fun α ↦ ⟪pureTensor (vVec ∘ α), w⟫_ℝ
  let aCoeff : (Fin (k' + 1) → Fin m) → ℝ := fun α ↦ ⟪pureTensor (uVec ∘ α), w⟫_ℝ
  have hw_v_exp : w = ∑ α : Fin (k' + 1) → Fin m, bCoeff α • pureTensor (vVec ∘ α) :=
    eq_sum_inner_of_mem_span_orthonormal (orthonormal_pureTensor hv_orth) hw_v_span
  have hXw_exp :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X (k' + 1))) w =
        ∑ α : Fin (k' + 1) → Fin m,
          (bCoeff α * ∏ ℓ : Fin (k' + 1), s (α ℓ)) • pureTensor (uVec ∘ α) := by
    conv_lhs => rw [hw_v_exp, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, toEuclideanCLM_tensorPowMatrix_pureTensor]
    have hfun : (fun ℓ : Fin (k' + 1) ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) X) ((vVec ∘ α) ℓ)) =
        fun ℓ ↦ s (α ℓ) • uVec (α ℓ) := funext fun ℓ ↦ hX_svd (α ℓ)
    rw [hfun, pureTensor_smul_pi, smul_smul]
    rfl
  have hsigma_eq :
      subpermanentSum X (k' + 1) =
        ∑ α : Fin (k' + 1) → Fin m,
          (∏ ℓ : Fin (k' + 1), s (α ℓ)) * (aCoeff α * bCoeff α) := by
    rw [subpermanentSum_eq_inner_projIsotropicTensor hmargin (k' + 1)]
    change ⟪w, (Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorPowMatrix X (k' + 1))) w⟫_ℝ = _
    rw [hXw_exp, inner_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [inner_smul_right, real_inner_comm]
    simp only [aCoeff, bCoeff]
    ring
  let p : (Fin (k' + 1) → Fin m) → ℝ := fun α ↦ ∏ ℓ : Fin (k' + 1), s (α ℓ)
  have hp_nonneg : ∀ α, 0 ≤ p α := fun α ↦ Finset.prod_nonneg fun ℓ _ ↦ hs0 (α ℓ)
  have hcs :
      |subpermanentSum X (k' + 1)| ^ 2 ≤
        (∑ α : Fin (k' + 1) → Fin m, p α * aCoeff α ^ 2) *
          (∑ α : Fin (k' + 1) → Fin m, p α * bCoeff α ^ 2) := by
    rw [hsigma_eq]
    exact abs_sum_prod_mul_le_sq_marginal Finset.univ p aCoeff bCoeff hp_nonneg
  have hfrob : ∑ a : Fin m, s a ^ 2 = X.frobNormSq :=
    sum_sq_singularValues_zeroSumSubspace hn1 hmargin T hT_coe
  have ha_bd :
      (∑ α : Fin (k' + 1) → Fin m, p α * aCoeff α ^ 2) ≤
        (‖w‖ ^ 2 / ((n : ℝ) - 1)) * X.frobNormSq :=
    sum_prod_singularValues_inner_sq_le hn2 hk s hs0 hs1 X.frobNormSq hfrob uVec hu_orth
      hw_u_span (fun a ↦ (uBasis a).2)
  have hb_bd :
      (∑ α : Fin (k' + 1) → Fin m, p α * bCoeff α ^ 2) ≤
        (‖w‖ ^ 2 / ((n : ℝ) - 1)) * X.frobNormSq :=
    sum_prod_singularValues_inner_sq_le hn2 hk s hs0 hs1 X.frobNormSq hfrob vVec hv_orth
      hw_v_span (fun a ↦ (vBasis a).2)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  let M : ℝ := (‖w‖ ^ 2 / ((n : ℝ) - 1)) * X.frobNormSq
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (div_nonneg (sq_nonneg _) hn1_pos.le) (PaperLib.Matrix.frobNormSq_nonneg X)
  have hsq_le : |subpermanentSum X (k' + 1)| ^ 2 ≤ M ^ 2 := by
    calc |subpermanentSum X (k' + 1)| ^ 2
        ≤ (∑ α : Fin (k' + 1) → Fin m, p α * aCoeff α ^ 2) *
            (∑ α : Fin (k' + 1) → Fin m, p α * bCoeff α ^ 2) := hcs
      _ ≤ M * M := mul_le_mul ha_bd hb_bd (Finset.sum_nonneg fun α _ ↦
          mul_nonneg (hp_nonneg α) (sq_nonneg _)) hM_nonneg
      _ = M ^ 2 := (sq M).symm
  have hnorm_le : |subpermanentSum X (k' + 1)| ≤ M :=
    le_of_pow_le_pow_left₀ two_ne_zero hM_nonneg hsq_le
  simpa only [M, subpermanentSum_zeroSumProj_eq_norm_sq hn1] using hnorm_le

/-! ### 5. Contraction Bounds and Operator Norm Characterization -/

/-- Doubly stochastic matrices are contractions with respect to the Euclidean operator norm. -/
theorem l2_opNorm_le_one_of_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    ‖A‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hrow_sq : ∀ i : Fin n,
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x) i) ^ 2 ≤ ∑ j : Fin n, A i j * (x j) ^ 2 :=
    fun i ↦ by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin n ↦ Real.sqrt (A i j)) (fun j : Fin n ↦ Real.sqrt (A i j) * x j)
      have hL :
          (∑ j : Fin n, Real.sqrt (A i j) * (Real.sqrt (A i j) * x j)) =
            ∑ j : Fin n, A i j * x j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (nonneg_of_mem_doublyStochastic hA)]
      have hR1 : (∑ j : Fin n, Real.sqrt (A i j) ^ 2) = 1 := by
        simp_rw [Real.sq_sqrt (nonneg_of_mem_doublyStochastic hA)]
        exact sum_row_of_mem_doublyStochastic hA i
      have hR2 :
          (∑ j : Fin n, (Real.sqrt (A i j) * x j) ^ 2) = ∑ j : Fin n, A i j * x j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (nonneg_of_mem_doublyStochastic hA)]
      rw [hL, hR1, one_mul, hR2] at hcs
      exact hcs
  calc (∑ i : Fin n, (((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x) i) ^ 2)
      ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * x j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow_sq i
    _ = ∑ j : Fin n, (∑ i : Fin n, A i j) * x j ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin n, x j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_col_of_mem_doublyStochastic hA j, one_mul]

/-- Centering a doubly stochastic matrix by subtracting `uniformMatrix n` yields a contraction
with respect to the Euclidean operator norm. -/
theorem l2_opNorm_sub_uniformMatrix_le_one {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    ‖A - uniformMatrix n‖ ≤ 1 := by
  have hQ_norm : ‖zeroSumProj n‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    rcases eq_or_lt_of_le (norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) x)) with
      hzero | hpos
    · rw [← hzero]
      exact norm_nonneg x
    · have hsq :
          ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) x‖ ^ 2 ≤
            ‖x‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) x‖ := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanCLM_eq_transpose, zeroSumProj_transpose]
        have hidem :
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n))
                ((Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) x) =
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) x := by
          change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n))) x =
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroSumProj n)) x
          rw [← map_mul, zeroSumProj_mul_self hn]
        rw [hidem]
        exact (real_inner_le_norm _ x).trans_eq (mul_comm _ _)
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  rw [sub_uniformMatrix_eq_mul_zeroSumProj hA]
  have hmul_le : ‖A * zeroSumProj n‖ ≤ ‖A‖ * ‖zeroSumProj n‖ :=
    Matrix.l2_opNorm_mul A (zeroSumProj n)
  calc ‖A * zeroSumProj n‖
      ≤ ‖A‖ * ‖zeroSumProj n‖ := hmul_le
    _ ≤ 1 * 1 := mul_le_mul (l2_opNorm_le_one_of_mem_doublyStochastic hA) hQ_norm
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Characterization of the Euclidean operator norm of an $n \times n$ real matrix as the
supremum of Rayleigh norm ratios over nonzero vectors. -/
theorem l2_opNorm_eq_sSup_div {n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖X‖ =
      sSup {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        v ≠ 0 ∧ r = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) X) v‖ / ‖v‖} := by
  let S : Set ℝ :=
    {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
      v ≠ 0 ∧ r = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) X) v‖ / ‖v‖}
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp [v₀] at h0
  have hS_nonempty : S.Nonempty :=
    ⟨‖(Matrix.toEuclideanCLM (𝕜 := ℝ) X) v₀‖ / ‖v₀‖, v₀, hv₀_ne, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖X‖, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [div_le_iff₀ hv_pos, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) X) v
  refine le_antisymm ?_ (csSup_le hS_nonempty fun r ⟨v, hv, hr⟩ ↦ by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [hr, div_le_iff₀ hv_pos, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) X) v)
  have hsSup_nonneg : 0 ≤ sSup S :=
    le_trans (by positivity) (le_csSup hS_bdd ⟨v₀, hv₀_ne, rfl⟩)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanCLM (𝕜 := ℝ) X) hsSup_nonneg
    fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    exact (div_le_iff₀ hv_pos).mp (le_csSup hS_bdd ⟨v, hv, rfl⟩)

end Papers.arxiv_2609_29262

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Matrix Norms on `C(α, ℂ)` via Faithful `ℓ²` Multiplication Representation

This module constructs the faithful non-unital `⋆`-representation of `C(α, ℂ)` by pointwise
multiplication operators on `ℓ²(α, ℂ)` and identifies the canonical C⋆-algebra operator-space
`(m, p)` matrix norm on `C(α, ℂ)` (`Riccati_final.tex`, line 380):

- `Papers.arxiv_2609_06275.continuousMap_matrixNorm_eq`:
  for any nonempty compact topological space `α`,
  `OperatorSpace.matrixNorm ℂ m p M = sup_{x : α} l2OpNorm (M.map fun f ↦ f x)`.

## Source correspondence & errata

`arXiv:2609.06275v2`, Section 5 (`Riccati_final.tex`:380). Source discrepancies: none.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_06275

section ContinuousMapMatrixNorm

private abbrev L2PointSpace (α : Type*) := lp (fun _ : α ↦ ℂ) 2

private lemma mulPoint_memℓp {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (f : C(α, ℂ)) (ξ : L2PointSpace α) : Memℓp (fun x : α ↦ f x * ξ x) 2 := by
  refine ((lp.memℓp ξ).const_smul ‖f‖).mono' fun x ↦ ?_
  change ‖f x * ξ x‖ ≤ ‖‖f‖ • ξ x‖
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (norm_nonneg f)]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg (ξ x))

private lemma norm_mulPoint_le {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (f : C(α, ℂ)) (ξ : L2PointSpace α) :
    ‖(⟨fun x ↦ f x * ξ x, mulPoint_memℓp f ξ⟩ : L2PointSpace α)‖ ≤ ‖f‖ * ‖ξ‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg (norm_nonneg f) (norm_nonneg ξ))
    fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hcoe : ∀ i : α,
      ‖(⟨fun x ↦ f x * ξ x, mulPoint_memℓp f ξ⟩ : L2PointSpace α) i‖ ^ 2 =
        ‖f i‖ ^ 2 * ‖ξ i‖ ^ 2 := fun i ↦ by
    change ‖f i * ξ i‖ ^ 2 = _
    rw [norm_mul, mul_pow]
  have h1 : ∑ i ∈ s, ‖(⟨fun x ↦ f x * ξ x, mulPoint_memℓp f ξ⟩ : L2PointSpace α) i‖ ^ 2 ≤
      ∑ i ∈ s, ‖f‖ ^ 2 * ‖ξ i‖ ^ 2 := by
    simp_rw [hcoe]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f i) 2) (sq_nonneg _)
  have h2 : ∑ i ∈ s, ‖ξ i‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (by norm_num) ξ s
  calc ∑ i ∈ s, ‖(⟨fun x ↦ f x * ξ x, mulPoint_memℓp f ξ⟩ : L2PointSpace α) i‖ ^ 2
      ≤ ∑ i ∈ s, ‖f‖ ^ 2 * ‖ξ i‖ ^ 2 := h1
    _ = ‖f‖ ^ 2 * ∑ i ∈ s, ‖ξ i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖f‖ ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (‖f‖ * ‖ξ‖) ^ 2 := (mul_pow _ _ _).symm

private def mulPointCLM {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (f : C(α, ℂ)) : L2PointSpace α →L[ℂ] L2PointSpace α :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun x ↦ f x * ξ x, mulPoint_memℓp f ξ⟩
      map_add' := fun ξ η ↦ lp.ext <| funext fun x ↦ by
        change f x * (ξ x + η x) = f x * ξ x + f x * η x
        exact mul_add _ _ _
      map_smul' := fun c ξ ↦ lp.ext <| funext fun x ↦ by
        change f x * (c * ξ x) = c * (f x * ξ x)
        exact mul_left_comm _ _ _ }
    ‖f‖ (norm_mulPoint_le f)

private lemma mulPointCLM_apply {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (f : C(α, ℂ)) (ξ : L2PointSpace α) (x : α) :
    mulPointCLM f ξ x = f x * ξ x := rfl

private def mulPointStarAlgHom {α : Type*} [TopologicalSpace α] [CompactSpace α] :
    C(α, ℂ) →⋆ₙₐ[ℂ] (L2PointSpace α →L[ℂ] L2PointSpace α) where
  toFun := mulPointCLM
  map_smul' c f := by ext ξ x; simp [mulPointCLM_apply, mul_assoc]
  map_zero' := by ext ξ x; simp [mulPointCLM_apply]
  map_add' f g := by ext ξ x; simp [mulPointCLM_apply, add_mul]
  map_mul' f g := by ext ξ x; simp [mulPointCLM_apply, mul_assoc]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro η ξ
    simp only [lp.inner_eq_tsum, mulPointCLM_apply]
    refine tsum_congr fun x ↦ ?_
    simp only [ContinuousMap.star_apply, RCLike.inner_apply, map_mul, ← Complex.star_def,
      star_star]
    ring

private lemma isometry_mulPointStarAlgHom {α : Type*} [TopologicalSpace α] [CompactSpace α] :
    Isometry (mulPointStarAlgHom (α := α)) := by
  classical
  refine AddMonoidHomClass.isometry_of_norm mulPointStarAlgHom fun f ↦ le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (norm_mulPoint_le f)
  · refine (ContinuousMap.norm_le f (norm_nonneg _)).mpr fun x ↦ ?_
    let ξ : L2PointSpace α := lp.single 2 x (1 : ℂ)
    have hξ : ‖ξ‖ = 1 := by simp [ξ, lp.norm_single]
    have hval : ‖f x‖ = ‖mulPointCLM f ξ x‖ := by
      simp [ξ, mulPointCLM_apply]
    calc ‖f x‖ = ‖mulPointCLM f ξ x‖ := hval
      _ ≤ ‖mulPointCLM f ξ‖ := lp.norm_apply_le_norm (by norm_num) _ x
      _ ≤ ‖mulPointCLM f‖ * ‖ξ‖ := (mulPointCLM f).le_opNorm ξ
      _ = ‖mulPointCLM f‖ := by rw [hξ, mul_one]

private lemma l2OpNorm_eval_le_blockCLM {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {m p : ℕ} (M : Matrix (Fin m) (Fin p) C(α, ℂ)) (x : α) :
    Matrix.l2OpNorm (M.map fun f ↦ f x) ≤
      ‖ContinuousLinearMap.blockCLM (M.map mulPointStarAlgHom)‖ := by
  classical
  set B := ContinuousLinearMap.blockCLM (M.map mulPointStarAlgHom)
  set Mx : Matrix (Fin m) (Fin p) ℂ := M.map fun f ↦ f x
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  let ξ : PiLp 2 (fun _ : Fin p ↦ L2PointSpace α) :=
    WithLp.toLp 2 fun j ↦ lp.single 2 x (v j)
  have hξ_sq : ‖ξ‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ξ, lp.norm_single]
  have hξ_norm : ‖ξ‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hξ_sq
  have hcoord : ∀ i : Fin m, (B ξ i) x = (Matrix.toEuclideanRectCLM Mx v) i := fun i ↦ by
    simp only [B, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply, lp.coeFn_sum,
      Finset.sum_apply]
    change ∑ j : Fin p, M i j x * (ξ j) x = ∑ j : Fin p, Mx i j * v j
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ξ, Mx]
  have hB_sq : ‖Matrix.toEuclideanRectCLM Mx v‖ ^ 2 ≤ ‖B ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← hcoord i]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (lp.norm_apply_le_norm (by norm_num) (B ξ i) x) 2
  have hBv : ‖Matrix.toEuclideanRectCLM Mx v‖ ≤ ‖B ξ‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hB_sq
  exact hBv.trans ((B.le_opNorm ξ).trans_eq (by rw [hξ_norm]))

private lemma blockCLM_le_of_forall_l2OpNorm_eval_le {α : Type*} [TopologicalSpace α]
    [CompactSpace α] {m p : ℕ} (M : Matrix (Fin m) (Fin p) C(α, ℂ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hle : ∀ x : α, Matrix.l2OpNorm (M.map fun f ↦ f x) ≤ γ) :
    ‖ContinuousLinearMap.blockCLM (M.map mulPointStarAlgHom)‖ ≤ γ := by
  set B := ContinuousLinearMap.blockCLM (M.map mulPointStarAlgHom)
  refine B.opNorm_le_bound hγ fun ξ ↦ ?_
  let vx : α → EuclideanSpace ℂ (Fin p) := fun x ↦ WithLp.toLp 2 fun j ↦ (ξ j) x
  have hcoord : ∀ (i : Fin m) (x : α),
      (B ξ i) x = (Matrix.toEuclideanRectCLM (M.map fun f ↦ f x) (vx x)) i := fun i x ↦ by
    simp only [B, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply, lp.coeFn_sum,
      Finset.sum_apply]
    rfl
  have hsum_in_x : ∀ j : Fin p, Summable fun x : α ↦ ‖(ξ j) x‖ ^ 2 := fun j ↦ by
    simpa [Real.rpow_two] using (lp.memℓp (ξ j)).summable (by norm_num)
  have hsum_in : Summable fun x : α ↦ ‖vx x‖ ^ 2 := by
    have heq : (fun x : α ↦ ‖vx x‖ ^ 2) = fun x ↦ ∑ j : Fin p, ‖(ξ j) x‖ ^ 2 := by
      funext x; simp [vx, EuclideanSpace.norm_sq_eq]
    rw [heq]
    exact summable_sum fun j _ ↦ hsum_in_x j
  have hsum_out_i : ∀ i : Fin m, Summable fun x : α ↦ ‖(B ξ i) x‖ ^ 2 := fun i ↦ by
    simpa [Real.rpow_two] using (lp.memℓp (B ξ i)).summable (by norm_num)
  have hsum_out : Summable fun x : α ↦ ∑ i : Fin m, ‖(B ξ i) x‖ ^ 2 :=
    summable_sum fun i _ ↦ hsum_out_i i
  have hB_sq : ‖B ξ‖ ^ 2 = ∑' x : α, ∑ i : Fin m, ‖(B ξ i) x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin m, ‖B ξ i‖ ^ 2 = ∑' x : α, ‖(B ξ i) x‖ ^ 2 := fun i ↦ by
      simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num) (B ξ i)
    simp_rw [hterm]
    exact (Summable.tsum_finsetSum fun i _ ↦ hsum_out_i i).symm
  have hξ_sq : ‖ξ‖ ^ 2 = ∑' x : α, ‖vx x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin p, ‖ξ j‖ ^ 2 = ∑' x : α, ‖(ξ j) x‖ ^ 2 := fun j ↦ by
      simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num) (ξ j)
    simp_rw [hterm, ← Summable.tsum_finsetSum fun j _ ↦ hsum_in_x j]
    exact tsum_congr fun x ↦ by simp [vx, EuclideanSpace.norm_sq_eq]
  have hpt : ∀ x : α, ∑ i : Fin m, ‖(B ξ i) x‖ ^ 2 ≤ γ ^ 2 * ‖vx x‖ ^ 2 := fun x ↦ by
    set Mx := M.map fun f ↦ f x
    have hMx : ‖Matrix.toEuclideanRectCLM Mx (vx x)‖ ≤ γ * ‖vx x‖ :=
      ((Matrix.toEuclideanRectCLM Mx).le_opNorm (vx x)).trans
        (mul_le_mul_of_nonneg_right (by simpa [Matrix.l2OpNorm_def] using hle x) (norm_nonneg _))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))).mpr hMx
    have hlhs : ‖Matrix.toEuclideanRectCLM Mx (vx x)‖ ^ 2 = ∑ i : Fin m, ‖(B ξ i) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hcoord i x]
    linarith [mul_pow γ ‖vx x‖ 2]
  have hsq : ‖B ξ‖ ^ 2 ≤ (γ * ‖ξ‖) ^ 2 := by
    calc ‖B ξ‖ ^ 2 = ∑' x : α, ∑ i : Fin m, ‖(B ξ i) x‖ ^ 2 := hB_sq
      _ ≤ ∑' x : α, γ ^ 2 * ‖vx x‖ ^ 2 := hsum_out.tsum_le_tsum hpt (hsum_in.mul_left _)
      _ = γ ^ 2 * ∑' x : α, ‖vx x‖ ^ 2 := tsum_mul_left
      _ = (γ * ‖ξ‖) ^ 2 := by rw [← hξ_sq, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))).mp hsq

/-- On `C(α, ℂ)` for a nonempty compact space `α`, the canonical C⋆-algebra operator-space
`(m, p)` matrix norm equals `sup_{x : α} l2OpNorm (M.map fun f ↦ f x)`. -/
theorem continuousMap_matrixNorm_eq {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [Nonempty α] (m p : ℕ) (M : Matrix (Fin m) (Fin p) C(α, ℂ)) :
    OperatorSpace.matrixNorm ℂ m p M =
      sSup (Set.range fun x : α ↦ Matrix.l2OpNorm (M.map fun f ↦ f x)) := by
  have hrep := CStarAlgebra.matrixNorm_map_representation_of_isometry
    (mulPointStarAlgHom (α := α)) (isometry_mulPointStarAlgHom (α := α)) m p M
  rw [ContinuousLinearMap.matrixNorm_apply] at hrep
  have hbdd : BddAbove (Set.range fun x : α ↦ Matrix.l2OpNorm (M.map fun f ↦ f x)) :=
    ⟨‖ContinuousLinearMap.blockCLM (M.map mulPointStarAlgHom)‖,
      by rintro _ ⟨x, rfl⟩; exact l2OpNorm_eval_le_blockCLM M x⟩
  refine hrep.symm.trans (le_antisymm ?_ ?_)
  · exact blockCLM_le_of_forall_l2OpNorm_eval_le M
      ((Matrix.l2OpNorm_nonneg _).trans
        (le_csSup hbdd ⟨Classical.arbitrary α, rfl⟩))
      fun x ↦ le_csSup hbdd ⟨x, rfl⟩
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
      hx ▸ l2OpNorm_eval_le_blockCLM M x

end ContinuousMapMatrixNorm

end Papers.arxiv_2609_06275

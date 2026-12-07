module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinshi Fu, Li Gao, Sang-Jun Park, "A
   solution to 2-copy distillability of Werner states", arXiv:2607.21367 (v3),
   https://arxiv.org/abs/2607.21367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2607_21367.EndpointReduction
public import Papers.arxiv_2607_21367.SymmetricSubspace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basis

/-!
# Variational Projection Identities and 2-Copy Distillability Threshold of Werner States

This module formalizes Sections 3.2 and 3.3 together with the main classification theorem of
*A solution to 2-copy distillability of Werner states* (`arXiv:2607.21367v3`) by Jinshi Fu,
Li Gao, and Sang-Jun Park:
* Operators `uOp`, Gram matrix `uGram`, orthonormal basis `symmTwoOrthonormalBasis` of
  $\mathbb{C}^2 \vee \mathbb{C}^2$, restricted projection `qOp`, directional variation `dqOp`, and
  Hilbert–Schmidt inner product `hsInnerSymm2` / squared norm `hsNormSqSymm2`.
* Projection kernel, first-variation pairing, and sharp second-variation bound (`hsInnerSymm2_qOp`,
  `hsNormSqSymm2_qOp`, `hsInnerSymm2_qOp_dqOp_of_ortho`, `hsNormSqSymm2_dqOp_le`).
* Endpoint 2-copy undistillability of `wernerState d (-1 / 2)` and the complete 1-copy and 2-copy
  distillability thresholds (`wernerState_isTwoCopyUndistillable_iff`,
  `wernerState_isTwoCopyDistillable_iff_isOneCopyDistillable`).

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2607_21367

open scoped ComplexOrder InnerProductSpace Kronecker Matrix TensorProduct

private lemma trace_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) : M.trace = M 0 0 + M 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-! ### 1. Operators $U_V, \mathcal{Q}_V, D\mathcal{Q}_V[W]$ and Hilbert–Schmidt Inner Product -/

/-- The $\mathbb{C}$-linear operator $U_V : \mathbb{C}^2 \to \mathbb{C}^d \otimes \mathbb{C}^d$
sending $|0\rangle \mapsto |\mathrm{vec}\, V_1\rangle$,
$|1\rangle \mapsto |\mathrm{vec}\, V_2\rangle$. -/
noncomputable def uOp {d : ℕ} (V : MatPair d) : LocalH 2 →ₗ[ℂ] (LocalH d ⊗[ℂ] LocalH d) where
  toFun x := x.ofLp 0 • vecKet V.1 + x.ofLp 1 • vecKet V.2
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
theorem uOp_def {d : ℕ} (V : MatPair d) (x : LocalH 2) :
    uOp V x = x.ofLp 0 • vecKet V.1 + x.ofLp 1 • vecKet V.2 := rfl
@[simp] theorem uOp_basisKet_zero {d : ℕ} (V : MatPair d) :
    uOp V (basisKet 0) = vecKet V.1 := by
  change (basisKet (d := 2) 0) 0 • vecKet V.1 + (basisKet (d := 2) 0) 1 • vecKet V.2 = _; simp
@[simp] theorem uOp_basisKet_one {d : ℕ} (V : MatPair d) :
    uOp V (basisKet 1) = vecKet V.2 := by
  change (basisKet (d := 2) 1) 0 • vecKet V.1 + (basisKet (d := 2) 1) 1 • vecKet V.2 = _; simp
theorem uOp_add {d : ℕ} (V W : MatPair d) : uOp (V + W) = uOp V + uOp W := by
  ext x; simp only [LinearMap.add_apply, uOp_def, Prod.fst_add, Prod.snd_add, vecKet_add, smul_add]
  abel
theorem uOp_smul {d : ℕ} (c : ℂ) (V : MatPair d) : uOp (c • V) = c • uOp V := by
  ext x; rw [LinearMap.smul_apply, uOp_def, uOp_def, Prod.smul_fst, Prod.smul_snd, vecKet_smul,
    vecKet_smul, smul_add, smul_comm c, smul_comm c]

/-- The $2 \times 2$ Gram matrix representing $U_V^* U_{V'}$ in the standard basis of
$\mathbb{C}^2$. -/
def uGram {d : ℕ} (V V' : MatPair d) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (V.1ᴴ * V'.1).trace | 0, 1 => (V.1ᴴ * V'.2).trace
    | 1, 0 => (V.2ᴴ * V'.1).trace | 1, 1 => (V.2ᴴ * V'.2).trace
theorem uGram_def {d : ℕ} (V V' : MatPair d) :
    uGram V V' = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (V.1ᴴ * V'.1).trace | 0, 1 => (V.1ᴴ * V'.2).trace
      | 1, 0 => (V.2ᴴ * V'.1).trace | 1, 1 => (V.2ᴴ * V'.2).trace := rfl
@[simp, grind =] theorem uGram_zero_zero {d : ℕ} (V V' : MatPair d) :
    uGram V V' 0 0 = (V.1ᴴ * V'.1).trace := rfl
@[simp, grind =] theorem uGram_zero_one {d : ℕ} (V V' : MatPair d) :
    uGram V V' 0 1 = (V.1ᴴ * V'.2).trace := rfl
@[simp, grind =] theorem uGram_one_zero {d : ℕ} (V V' : MatPair d) :
    uGram V V' 1 0 = (V.2ᴴ * V'.1).trace := rfl
@[simp, grind =] theorem uGram_one_one {d : ℕ} (V V' : MatPair d) :
    uGram V V' 1 1 = (V.2ᴴ * V'.2).trace := rfl

/-- Inner product identity $\langle U_V x, U_{V'} y \rangle = \langle x, (U_V^* U_{V'}) y \rangle$
via `uGram V V'`. -/
theorem inner_uOp_eq_dotProduct_uGram {d : ℕ} (V V' : MatPair d) (x y : LocalH 2) :
    ⟪uOp V x, uOp V' y⟫_ℂ = ⟪x, (uGram V V').toEuclideanLin y⟫_ℂ := by
  rw [uOp_def, uOp_def, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, inner_vecKet_eq_trace, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    uGram_zero_zero, uGram_zero_one, uGram_one_zero, uGram_one_one]; ring
/-- Operator identity $U_V^* U_{V'} = \mathrm{toEuclideanLin}(\mathrm{uGram}\, V\, V')$. -/
theorem adjoint_uOp_comp_uOp {d : ℕ} (V V' : MatPair d) :
    LinearMap.adjoint (uOp V) ∘ₗ uOp V' = (uGram V V').toEuclideanLin := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_uOp_eq_dotProduct_uGram]
/-- Trace identity $\mathrm{Tr}(U_V^* U_{V'}) = \langle V, V' \rangle_{\mathcal{K}}$. -/
theorem trace_uGram_eq_innerK {d : ℕ} (V V' : MatPair d) :
    (uGram V V').trace = innerK V V' := by
  rw [trace_fin_two, uGram_zero_zero, uGram_one_one, innerK_def]
@[simp] theorem conjTranspose_uGram {d : ℕ} (V V' : MatPair d) :
    (uGram V V')ᴴ = uGram V' V := by
  have hstar : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, star (Xᴴ * Y).trace = (Yᴴ * X).trace :=
    fun X Y ↦ by rw [← inner_vecKet_eq_trace, ← inner_vecKet_eq_trace]; exact inner_conj_symm _ _
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hstar]
theorem uGram_add_right {d : ℕ} (V V' W : MatPair d) :
    uGram V (V' + W) = uGram V V' + uGram V W := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add, Matrix.trace_add]
theorem uGram_smul_right {d : ℕ} (c : ℂ) (V W : MatPair d) :
    uGram V (c • W) = c • uGram V W := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.trace_smul]
theorem uGram_sub_right {d : ℕ} (V V' W : MatPair d) :
    uGram V (V' - W) = uGram V V' - uGram V W := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_sub, Matrix.trace_sub]
theorem uGram_add_left {d : ℕ} (V₁ V₂ W : MatPair d) :
    uGram (V₁ + V₂) W = uGram V₁ W + uGram V₂ W := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_mul, Matrix.trace_add]
theorem uGram_sub_left {d : ℕ} (V₁ V₂ W : MatPair d) :
    uGram (V₁ - V₂) W = uGram V₁ W - uGram V₂ W := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_mul, Matrix.trace_sub]
/-- If $V = (V_1, V_2)$ is Hilbert–Schmidt orthonormal, then $U_V^* U_V = I_2$. -/
theorem IsOrthonormalMatPair.uGram_self {d : ℕ} {V : MatPair d} (hV : IsOrthonormalMatPair V) :
    uGram V V = 1 := by
  rcases isOrthonormalMatPair_iff.mp hV with ⟨h11, h12, h21, h22⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h12, h21, h22]
/-- If $V = (V_1, V_2)$ is Hilbert–Schmidt orthonormal, then $U_V$ is an isometry. -/
theorem IsOrthonormalMatPair.isometry_uOp {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) (x : LocalH 2) : ‖uOp V x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_uOp_eq_dotProduct_uGram, hV.uGram_self, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Standard orthonormal basis vectors $|\xi_{11}\rangle, |\xi_{12}\rangle, |\xi_{22}\rangle$ of
$\mathbb{C}^2 \vee \mathbb{C}^2$ inside $\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
noncomputable def symmTwoVec : Fin 3 → LocalH 2 ⊗[ℂ] LocalH 2
  | 0 => basisKet 0 ⊗ₜ[ℂ] basisKet 0
  | 1 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (basisKet 0 ⊗ₜ[ℂ] basisKet 1 + basisKet 1 ⊗ₜ[ℂ] basisKet 0)
  | 2 => basisKet 1 ⊗ₜ[ℂ] basisKet 1
@[simp] theorem symmTwoVec_zero : symmTwoVec 0 = basisKet 0 ⊗ₜ[ℂ] basisKet 0 := rfl
@[simp] theorem symmTwoVec_one : symmTwoVec 1 =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (basisKet 0 ⊗ₜ[ℂ] basisKet 1 + basisKet 1 ⊗ₜ[ℂ] basisKet 0) := rfl
@[simp] theorem symmTwoVec_two : symmTwoVec 2 = basisKet 1 ⊗ₜ[ℂ] basisKet 1 := rfl
theorem symmTwoVec_mem_symmSubspace (k : Fin 3) : symmTwoVec k ∈ symmSubspace (LocalH 2) := by
  fin_cases k <;> dsimp only [symmTwoVec]
  · simp [mem_symmSubspace_iff]
  · exact Submodule.smul_mem _ _ (by rw [mem_symmSubspace_iff, map_add]; exact add_comm _ _)
  · simp [mem_symmSubspace_iff]
/-- Standard basis vectors of $\mathbb{C}^2 \vee \mathbb{C}^2$ bundled in
`↥(symmSubspace (LocalH 2))`. -/
noncomputable def symmTwoKet (k : Fin 3) : ↥(symmSubspace (LocalH 2)) :=
  ⟨symmTwoVec k, symmTwoVec_mem_symmSubspace k⟩
@[simp] theorem coe_symmTwoKet (k : Fin 3) :
    (symmTwoKet k : LocalH 2 ⊗[ℂ] LocalH 2) = symmTwoVec k := rfl
private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma inner_symmTwoVec (i j : Fin 3) :
    ⟪symmTwoVec i, symmTwoVec j⟫_ℂ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [symmTwoVec, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      TensorProduct.inner_tmul, inner_basisKet, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  all_goals norm_num
  rw [mul_add, inv_sqrt_two_mul_self_complex]; norm_num
theorem orthonormal_symmTwoVec : Orthonormal ℂ symmTwoVec :=
  orthonormal_iff_ite.mpr inner_symmTwoVec
theorem orthonormal_symmTwoKet : Orthonormal ℂ symmTwoKet :=
  orthonormal_iff_ite.mpr fun i j ↦ inner_symmTwoVec i j

/-- Resolution of the symmetric projection $\Pi_{\mathcal{S}}^{(2)}$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$ over `symmTwoVec`. -/
theorem sum_rankOne_symmTwoVec (ψ : LocalH 2 ⊗[ℂ] LocalH 2) :
    ∑ k : Fin 3, ⟪symmTwoVec k, ψ⟫_ℂ • symmTwoVec k = symmProjOp (LocalH 2) ψ := by
  let lhsOp : (LocalH 2 ⊗[ℂ] LocalH 2) →ₗ[ℂ] (LocalH 2 ⊗[ℂ] LocalH 2) :=
    { toFun := fun z ↦ ∑ k : Fin 3, ⟪symmTwoVec k, z⟫_ℂ • symmTwoVec k
      map_add' := fun u v ↦ by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [inner_smul_right, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  suffices hEq : lhsOp = symmProjOp (LocalH 2) from congr_arg (fun L ↦ L ψ) hEq
  have hterm (a b : Fin 2) : lhsOp (basisKet a ⊗ₜ[ℂ] basisKet b) =
      symmProjOp (LocalH 2) (basisKet a ⊗ₜ[ℂ] basisKet b) := by
    dsimp only [lhsOp, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.sum_univ_three, symmTwoVec, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        symmProjOp_apply, flipOp_tmul, inner_add_left, inner_smul_left, TensorProduct.inner_tmul,
        inner_basisKet, Complex.conj_ofReal, smul_smul]
    · norm_num; rw [← add_smul]; norm_num
    · norm_num [inv_sqrt_two_mul_self_complex]
    · rw [add_comm (basisKet 1 ⊗ₜ[ℂ] basisKet 0)]; norm_num [inv_sqrt_two_mul_self_complex]
    · norm_num; rw [← add_smul]; norm_num
  refine TensorProduct.ext' fun x y ↦ ?_
  rw [← sum_smul_basisKet x, ← sum_smul_basisKet y, TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul, map_smul,
    hterm a b]
/-- Orthonormal basis of $\mathbb{C}^2 \vee \mathbb{C}^2 = \mathrm{symmSubspace}(\mathbb{C}^2)$
given by `symmTwoKet`. -/
noncomputable def symmTwoOrthonormalBasis :
    OrthonormalBasis (Fin 3) ℂ ↥(symmSubspace (LocalH 2)) :=
  Module.Basis.toOrthonormalBasis
    (Module.Basis.mk orthonormal_symmTwoKet.linearIndependent fun ⟨ψ, hψ⟩ _ ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k ↦ ⟪symmTwoVec k, ψ⟫_ℂ, Subtype.ext ?_⟩
      change ∑ k : Fin 3, ⟪symmTwoVec k, ψ⟫_ℂ • symmTwoVec k = ψ
      rw [sum_rankOne_symmTwoVec, mem_symmSubspace_iff_symmProjOp.mp hψ])
    (by rw [Module.Basis.coe_mk]; exact orthonormal_symmTwoKet)
@[simp] theorem symmTwoOrthonormalBasis_apply (k : Fin 3) :
    symmTwoOrthonormalBasis k = symmTwoKet k := by
  rw [symmTwoOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk]

/-- Restricted projection $\mathcal{Q}_V = Q (U_V \otimes U_V)|_{\mathbb{C}^2 \vee \mathbb{C}^2}$.
-/
noncomputable def qOp {d : ℕ} (V : MatPair d) : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d :=
  projA13_A24 d ∘ₗ TensorProduct.map (uOp V) (uOp V) ∘ₗ (symmSubspace (LocalH 2)).subtype
theorem qOp_def {d : ℕ} (V : MatPair d) :
    qOp V = projA13_A24 d ∘ₗ TensorProduct.map (uOp V) (uOp V) ∘ₗ
      (symmSubspace (LocalH 2)).subtype := rfl
@[simp] theorem qOp_apply {d : ℕ} (V : MatPair d) (ξ : ↥(symmSubspace (LocalH 2))) :
    qOp V ξ = projA13_A24 d (TensorProduct.map (uOp V) (uOp V) (ξ : LocalH 2 ⊗[ℂ] LocalH 2)) := rfl
/-- Directional variation
$D\mathcal{Q}_V[W] = Q (U_W \otimes U_V + U_V \otimes U_W)|_{\mathbb{C}^2 \vee \mathbb{C}^2}$. -/
noncomputable def dqOp {d : ℕ} (V W : MatPair d) : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d :=
  projA13_A24 d ∘ₗ (TensorProduct.map (uOp W) (uOp V) + TensorProduct.map (uOp V) (uOp W)) ∘ₗ
    (symmSubspace (LocalH 2)).subtype
theorem dqOp_def {d : ℕ} (V W : MatPair d) :
    dqOp V W =
      projA13_A24 d ∘ₗ (TensorProduct.map (uOp W) (uOp V) + TensorProduct.map (uOp V) (uOp W)) ∘ₗ
        (symmSubspace (LocalH 2)).subtype := rfl
@[simp] theorem dqOp_apply {d : ℕ} (V W : MatPair d) (ξ : ↥(symmSubspace (LocalH 2))) :
    dqOp V W ξ = projA13_A24 d
      (TensorProduct.map (uOp W) (uOp V) (ξ : LocalH 2 ⊗[ℂ] LocalH 2) +
        TensorProduct.map (uOp V) (uOp W) (ξ : LocalH 2 ⊗[ℂ] LocalH 2)) := rfl
/-- Exact quadratic expansion
$\mathcal{Q}_{V + t W} = \mathcal{Q}_V + t\, D\mathcal{Q}_V[W] + t^2 \mathcal{Q}_W$. -/
theorem qOp_add_real_smul {d : ℕ} (V W : MatPair d) (t : ℝ) :
    qOp (V + (t : ℂ) • W) = qOp V + (t : ℂ) • dqOp V W + ((t ^ 2 : ℝ) : ℂ) • qOp W := by
  have hmap : TensorProduct.map (uOp (V + (t : ℂ) • W)) (uOp (V + (t : ℂ) • W)) =
      TensorProduct.map (uOp V) (uOp V) +
        (t : ℂ) • (TensorProduct.map (uOp W) (uOp V) + TensorProduct.map (uOp V) (uOp W)) +
        ((t ^ 2 : ℝ) : ℂ) • TensorProduct.map (uOp W) (uOp W) := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [TensorProduct.map_tmul, uOp_add, uOp_smul, LinearMap.add_apply, LinearMap.smul_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, smul_add, smul_smul]
    rw [Complex.ofReal_pow, sq]; abel
  ext ξ; simp only [qOp_apply, dqOp_apply, hmap, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul]
/-- Pointwise directional derivative $\frac{d}{dt}\big|_{t=0} \mathcal{Q}_{V + t W}(\xi) =
D\mathcal{Q}_V[W](\xi)$ under `twoCopyToEuclidean`. -/
theorem hasDerivAt_twoCopyToEuclidean_qOp_apply {d : ℕ} (V W : MatPair d)
    (ξ : ↥(symmSubspace (LocalH 2))) :
    HasDerivAt (fun t : ℝ ↦ twoCopyToEuclidean d (qOp (V + (t : ℂ) • W) ξ))
      (twoCopyToEuclidean d (dqOp V W ξ)) 0 := by
  have hfun : (fun t : ℝ ↦ twoCopyToEuclidean d (qOp (V + (t : ℂ) • W) ξ)) =
      fun t : ℝ ↦ twoCopyToEuclidean d (qOp V ξ) + t • twoCopyToEuclidean d (dqOp V W ξ) +
        (t ^ 2) • twoCopyToEuclidean d (qOp W ξ) := by
    ext t p
    have hq := congr_arg (fun L ↦ twoCopyToEuclidean d (L ξ) p) (qOp_add_real_smul V W t)
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, PiLp.add_apply,
      PiLp.smul_apply, Complex.real_smul, smul_eq_mul] using hq
  rw [hfun]
  have h1 := hasDerivAt_const (0 : ℝ) (twoCopyToEuclidean d (qOp V ξ))
  have h2 := (hasDerivAt_id' (0 : ℝ)).smul_const (twoCopyToEuclidean d (dqOp V W ξ))
  have h3 := (hasDerivAt_pow 2 (0 : ℝ)).smul_const (twoCopyToEuclidean d (qOp W ξ))
  convert (h1.fun_add h2).fun_add h3 using 2; norm_num
/-- Polarization identity $D\mathcal{Q}_{V'}[W] = \frac{1}{2}(\mathcal{Q}_{V' + W} -
\mathcal{Q}_{V' - W})$. -/
theorem dqOp_eq_half_qOp_sub {d : ℕ} (V' W : MatPair d) :
    dqOp V' W = ((1 : ℂ) / 2) • (qOp (V' + W) - qOp (V' - W)) := by
  have hp := qOp_add_real_smul V' W 1; have hm := qOp_add_real_smul V' W (-1)
  simp only [Complex.ofReal_one, one_smul, one_pow, Complex.ofReal_neg, neg_one_smul,
    even_two.neg_pow] at hp hm
  rw [← sub_eq_add_neg] at hm
  ext ξ; simp only [LinearMap.smul_apply, LinearMap.sub_apply, hp, hm, LinearMap.add_apply,
    LinearMap.neg_apply]
  rw [show qOp V' ξ + dqOp V' W ξ + qOp W ξ - (qOp V' ξ + -dqOp V' W ξ + qOp W ξ) =
    (2 : ℂ) • dqOp V' W ξ by rw [two_smul]; abel, smul_smul]; norm_num

/-- Hilbert–Schmidt inner product $\langle A, B \rangle_{\mathrm{HS}}$ on linear maps from
$\mathbb{C}^2 \vee \mathbb{C}^2$ to `TwoCopyH d`. -/
noncomputable def hsInnerSymm2 {d : ℕ} (A B : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) : ℂ :=
  ∑ k : Fin 3, ⟪A (symmTwoKet k), B (symmTwoKet k)⟫_ℂ
theorem hsInnerSymm2_def {d : ℕ} (A B : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsInnerSymm2 A B = ∑ k : Fin 3, ⟪A (symmTwoKet k), B (symmTwoKet k)⟫_ℂ := rfl
theorem hsInnerSymm2_add_right {d : ℕ} (A B₁ B₂ : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsInnerSymm2 A (B₁ + B₂) = hsInnerSymm2 A B₁ + hsInnerSymm2 A B₂ := by
  simp only [hsInnerSymm2_def, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]
theorem hsInnerSymm2_sub_right {d : ℕ} (A B₁ B₂ : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsInnerSymm2 A (B₁ - B₂) = hsInnerSymm2 A B₁ - hsInnerSymm2 A B₂ := by
  simp only [hsInnerSymm2_def, LinearMap.sub_apply, inner_sub_right, Finset.sum_sub_distrib]
theorem hsInnerSymm2_smul_right {d : ℕ} (c : ℂ)
    (A B : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsInnerSymm2 A (c • B) = c * hsInnerSymm2 A B := by
  simp only [hsInnerSymm2_def, LinearMap.smul_apply, inner_smul_right, ← Finset.mul_sum]
theorem hsInnerSymm2_sub_left {d : ℕ} (A₁ A₂ B : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsInnerSymm2 (A₁ - A₂) B = hsInnerSymm2 A₁ B - hsInnerSymm2 A₂ B := by
  simp only [hsInnerSymm2_def, LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
theorem hsInnerSymm2_smul_left {d : ℕ} (c : ℂ)
    (A B : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsInnerSymm2 (c • A) B = star c * hsInnerSymm2 A B := by
  simp only [hsInnerSymm2_def, LinearMap.smul_apply, inner_smul_left, ← Finset.mul_sum,
    RCLike.star_def]
/-- Squared Hilbert–Schmidt norm $\|A\|_{\mathrm{HS}}^2 = \mathrm{Re}\langle A, A
\rangle_{\mathrm{HS}}$. -/
noncomputable def hsNormSqSymm2 {d : ℕ} (A : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) : ℝ :=
  (hsInnerSymm2 A A).re
theorem hsNormSqSymm2_def {d : ℕ} (A : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsNormSqSymm2 A = (hsInnerSymm2 A A).re := rfl
theorem hsNormSqSymm2_eq_sum_norm_sq {d : ℕ} (A : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsNormSqSymm2 A = ∑ k : Fin 3, ‖A (symmTwoKet k)‖ ^ 2 := by
  rw [hsNormSqSymm2_def, hsInnerSymm2_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (A (symmTwoKet k))
theorem hsNormSqSymm2_nonneg {d : ℕ} (A : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    0 ≤ hsNormSqSymm2 A := by
  rw [hsNormSqSymm2_eq_sum_norm_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Basis-independence: $\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(A^* B)$ on
$\mathbb{C}^2 \vee \mathbb{C}^2$. -/
theorem hsInnerSymm2_eq_trace_adjoint_comp {d : ℕ}
    (A B : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    hsInnerSymm2 A B =
      LinearMap.trace ℂ ↥(symmSubspace (LocalH 2)) (LinearMap.adjoint A ∘ₗ B) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ symmTwoOrthonormalBasis.toBasis (LinearMap.adjoint A ∘ₗ B),
    Matrix.trace, hsInnerSymm2_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    symmTwoOrthonormalBasis_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
/-- Hilbert–Schmidt Cauchy–Schwarz inequality
$|\langle A, B \rangle_{\mathrm{HS}}|^2 \le \|A\|_{\mathrm{HS}}^2 \|B\|_{\mathrm{HS}}^2$. -/
theorem complex_normSq_hsInnerSymm2_le {d : ℕ}
    (A B : ↥(symmSubspace (LocalH 2)) →ₗ[ℂ] TwoCopyH d) :
    Complex.normSq (hsInnerSymm2 A B) ≤ hsNormSqSymm2 A * hsNormSqSymm2 B := by
  rw [Complex.normSq_eq_norm_sq, hsInnerSymm2_def, hsNormSqSymm2_eq_sum_norm_sq,
    hsNormSqSymm2_eq_sum_norm_sq]
  calc ‖∑ k : Fin 3, ⟪A (symmTwoKet k), B (symmTwoKet k)⟫_ℂ‖ ^ 2
      ≤ (∑ k : Fin 3, ‖⟪A (symmTwoKet k), B (symmTwoKet k)⟫_ℂ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ k : Fin 3, ‖A (symmTwoKet k)‖ * ‖B (symmTwoKet k)‖) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.sum_le_sum fun k _ ↦ norm_inner_le_norm _ _) 2
    _ ≤ (∑ k : Fin 3, ‖A (symmTwoKet k)‖ ^ 2) * (∑ k : Fin 3, ‖B (symmTwoKet k)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-! ### 2. Projection Kernel and Zeroth-Order Identity -/

private lemma flipOp_map_diag {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F) (z : E ⊗[ℂ] E) :
    flipOp F (TensorProduct.map f f z) = TensorProduct.map f f (flipOp E z) :=
  z.inductionOn (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
private lemma map_uOp_symmTwoVec_mem_symmSubspace {d : ℕ} (V : MatPair d) (k : Fin 3) :
    TensorProduct.map (uOp V) (uOp V) (symmTwoVec k) ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d) := by
  rw [mem_symmSubspace_iff, flipOp_map_diag,
    mem_symmSubspace_iff.mp (symmTwoVec_mem_symmSubspace k)]
private lemma projA13_A24_eq_half_sub_flip24Op_of_mem_symmSubspace {d : ℕ} {φ : TwoCopyH d}
    (hφ : φ ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d)) :
    projA13_A24 d φ = ((1 : ℂ) / 2) • (φ - flip24Op d φ) := by
  have h1234 : flip13Op d (flip24Op d φ) = φ := by
    simpa [flipOp_twoCopyH_eq_flip13Op_comp_flip24Op] using mem_symmSubspace_iff.mp hφ
  have h13_24 : flip13Op d φ = flip24Op d φ := flip13Op_eq_flip24Op_of_mem_symmSubspace hφ
  rw [projA13_A24_eq_quarter]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply, h13_24, h1234]
  rw [show φ - flip24Op d φ - flip24Op d φ + φ = (2 : ℂ) • (φ - flip24Op d φ) by
    rw [two_smul]; abel, smul_smul]; norm_num
private lemma trace_four_cycle1 {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℂ) :
    (A * B * C * D).trace = (B * C * D * A).trace := by
  rw [Matrix.mul_assoc (A * B) C D, Matrix.mul_assoc A B (C * D),
    Matrix.trace_mul_comm A (B * (C * D)), ← Matrix.mul_assoc B C D]
private lemma trace_four_cycle2 {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℂ) :
    (A * B * C * D).trace = (C * D * A * B).trace := by rw [trace_four_cycle1, trace_four_cycle1]
private lemma trace_four_cycle3 {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℂ) :
    (A * B * C * D).trace = (D * A * B * C).trace := by rw [trace_four_cycle2, trace_four_cycle1]

/-- **Projection kernel identity**: for any $V, V' \in \mathcal{K}$,
$\langle \mathcal{Q}_V, \mathcal{Q}_{V'} \rangle_{\mathrm{HS}} = \frac{1}{4}\bigl(
(\mathrm{Tr}(U_V^* U_{V'}))^2 + \mathrm{Tr}((U_V^* U_{V'})^2) -
\langle S_{V'} V, S_V V' \rangle_{\mathcal{K}}\bigr)$. -/
theorem hsInnerSymm2_qOp {d : ℕ} (V V' : MatPair d) :
    hsInnerSymm2 (qOp V) (qOp V') =
      ((1 : ℂ) / 4) * ((uGram V V').trace ^ 2 + (uGram V V' * uGram V V').trace -
        innerK (sOp V' V) (sOp V V')) := by
  let ψ : Fin 3 → TwoCopyH d := fun k ↦ TensorProduct.map (uOp V) (uOp V) (symmTwoVec k)
  let φ : Fin 3 → TwoCopyH d := fun k ↦ TensorProduct.map (uOp V') (uOp V') (symmTwoVec k)
  have hterm (k : Fin 3) : ⟪qOp V (symmTwoKet k), qOp V' (symmTwoKet k)⟫_ℂ =
      ((1 : ℂ) / 2) * (⟪ψ k, φ k⟫_ℂ - ⟪ψ k, flip24Op d (φ k)⟫_ℂ) := by
    change ⟪projA13_A24 d (ψ k), projA13_A24 d (φ k)⟫_ℂ = _
    rw [isSymmetric_projA13_A24 d (ψ k) (projA13_A24 d (φ k)), projA13_A24_apply_self,
      projA13_A24_eq_half_sub_flip24Op_of_mem_symmSubspace
        (map_uOp_symmTwoVec_mem_symmSubspace V' k), inner_smul_right, inner_sub_right]
  rw [hsInnerSymm2_def]; simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hψ0 : ψ 0 = vecKet V.1 ⊗ₜ[ℂ] vecKet V.1 := by simp [ψ]
  have hψ1 : ψ 1 = ((Real.sqrt 2 : ℂ)⁻¹) •
      (vecKet V.1 ⊗ₜ[ℂ] vecKet V.2 + vecKet V.2 ⊗ₜ[ℂ] vecKet V.1) := by simp [ψ, map_add]
  have hψ2 : ψ 2 = vecKet V.2 ⊗ₜ[ℂ] vecKet V.2 := by simp [ψ]
  have hφ0 : φ 0 = vecKet V'.1 ⊗ₜ[ℂ] vecKet V'.1 := by simp [φ]
  have hφ1 : φ 1 = ((Real.sqrt 2 : ℂ)⁻¹) •
      (vecKet V'.1 ⊗ₜ[ℂ] vecKet V'.2 + vecKet V'.2 ⊗ₜ[ℂ] vecKet V'.1) := by simp [φ, map_add]
  have hφ2 : φ 2 = vecKet V'.2 ⊗ₜ[ℂ] vecKet V'.2 := by simp [φ]
  have hT0 : ∑ k : Fin 3, ⟪ψ k, φ k⟫_ℂ =
      ((1 : ℂ) / 2) * ((uGram V V').trace ^ 2 + (uGram V V' * uGram V V').trace) := by
    rw [Fin.sum_univ_three, hψ0, hψ1, hψ2, hφ0, hφ1, hφ2,
      trace_fin_two (uGram V V'), trace_fin_two (uGram V V' * uGram V V')]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      TensorProduct.inner_tmul, inner_vecKet_eq_trace, map_inv₀, Complex.conj_ofReal,
      Matrix.mul_apply, Fin.sum_univ_two, uGram_zero_zero, uGram_zero_one, uGram_one_zero,
      uGram_one_one]
    have hmul (z : ℂ) : ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * z) = (1 / 2 : ℂ) * z := by
      rw [← mul_assoc, inv_sqrt_two_mul_self_complex]; ring
    rw [mul_add, hmul, hmul]; ring
  have hT1 : ∑ k : Fin 3, ⟪ψ k, flip24Op d (φ k)⟫_ℂ =
      ((1 : ℂ) / 2) * innerK (sOp V' V) (sOp V V') := by
    rw [Fin.sum_univ_three, hψ0, hψ1, hψ2, hφ0, hφ1, hφ2]
    simp only [map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, inner_flip24_vecKet_tmul, map_inv₀, Complex.conj_ofReal, innerK_def,
      sOp_fst, sOp_snd, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, add_mul, mul_add, Matrix.trace_add, ← mul_assoc]
    rw [inv_sqrt_two_mul_self_complex,
      trace_four_cycle1 V'.1 V.1ᴴ V'.1 V.1ᴴ, trace_four_cycle1 V'.1 V.1ᴴ V'.2 V.2ᴴ,
      trace_four_cycle1 V'.2 V.2ᴴ V'.1 V.1ᴴ, trace_four_cycle1 V'.2 V.2ᴴ V'.2 V.2ᴴ]; ring
  rw [hT0, hT1]; ring

/-- **Zeroth-order identity**: for any Hilbert–Schmidt orthonormal pair $V = (V_1, V_2)$,
$\|\mathcal{Q}_V\|_{\mathrm{HS}}^2 = \frac{3 - h_V}{2}$. -/
theorem hsNormSqSymm2_qOp {d : ℕ} {V : MatPair d} (hV : IsOrthonormalMatPair V) :
    hsNormSqSymm2 (qOp V) = (3 - hVal V) / 2 := by
  rw [hsNormSqSymm2_def, hsInnerSymm2_qOp, hV.uGram_self, mul_one, innerK_self_eq_ofReal_normSqK,
    show (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 by simp [Matrix.trace], hVal_def]
  have hval : ((1 : ℂ) / 4) * ((2 : ℂ) ^ 2 + 2 - (normSqK (sOp V V) : ℂ)) =
      (((3 - 1 / 2 * normSqK (sOp V V)) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hval, Complex.ofReal_re]

/-! ### 3. First Variation Pairing -/

/-- Directional derivative $\frac{d}{dt}\big|_{t=0} \langle \mathcal{Q}_V,
\mathcal{Q}_{V' + t W} \rangle_{\mathrm{HS}} =
\langle \mathcal{Q}_V, D\mathcal{Q}_{V'}[W] \rangle_{\mathrm{HS}}$. -/
theorem hasDerivAt_hsInnerSymm2_qOp_right {d : ℕ} (V V' W : MatPair d) :
    HasDerivAt (fun t : ℝ ↦ hsInnerSymm2 (qOp V) (qOp (V' + (t : ℂ) • W)))
      (hsInnerSymm2 (qOp V) (dqOp V' W)) 0 := by
  have hfun : (fun t : ℝ ↦ hsInnerSymm2 (qOp V) (qOp (V' + (t : ℂ) • W))) =
      fun t : ℝ ↦ hsInnerSymm2 (qOp V) (qOp V') +
        t • hsInnerSymm2 (qOp V) (dqOp V' W) + (t ^ 2) • hsInnerSymm2 (qOp V) (qOp W) := by
    ext t; rw [qOp_add_real_smul, hsInnerSymm2_add_right, hsInnerSymm2_add_right,
      hsInnerSymm2_smul_right, hsInnerSymm2_smul_right, Complex.real_smul, Complex.real_smul]
  rw [hfun]
  have h1 := hasDerivAt_const (0 : ℝ) (hsInnerSymm2 (qOp V) (qOp V'))
  have h2 := (hasDerivAt_id' (0 : ℝ)).smul_const (hsInnerSymm2 (qOp V) (dqOp V' W))
  have h3 := (hasDerivAt_pow 2 (0 : ℝ)).smul_const (hsInnerSymm2 (qOp V) (qOp W))
  convert (h1.fun_add h2).fun_add h3 using 2; norm_num

/-- **First-variation formula**: for all $V, V', W \in \mathcal{K}$,
$\langle \mathcal{Q}_V, D\mathcal{Q}_{V'}[W] \rangle_{\mathrm{HS}} = \frac{1}{2}\bigl(
\mathrm{Tr}(U_V^* U_{V'}) \mathrm{Tr}(U_V^* U_W) + \mathrm{Tr}(U_V^* U_{V'} U_V^* U_W) -
\langle S_{V'} V, S_V W \rangle_{\mathcal{K}}\bigr)$. -/
theorem hsInnerSymm2_qOp_dqOp {d : ℕ} (V V' W : MatPair d) :
    hsInnerSymm2 (qOp V) (dqOp V' W) =
      ((1 : ℂ) / 2) * ((uGram V V').trace * (uGram V W).trace +
        (uGram V V' * uGram V W).trace - innerK (sOp V' V) (sOp V W)) := by
  rw [dqOp_eq_half_qOp_sub, hsInnerSymm2_smul_right, hsInnerSymm2_sub_right, hsInnerSymm2_qOp,
    hsInnerSymm2_qOp, uGram_add_right, uGram_sub_right, Matrix.trace_add, Matrix.trace_sub,
    sOp_add_left, sOp_sub_left, map_add, map_sub]
  simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub,
    innerK_add_left, innerK_sub_left, innerK_add_right, innerK_sub_right]
  rw [Matrix.trace_mul_comm (uGram V W) (uGram V V'), innerK_sOp_swap V W V']; ring

/-- **First-variation transverse pairing**: for orthonormal $V$ and $W \in V^\perp$,
$\langle \mathcal{Q}_V, D\mathcal{Q}_V[W] \rangle_{\mathrm{HS}} =
-\frac{1}{\sqrt{2}} \langle g_V, W \rangle_{\mathcal{K}}$. -/
theorem hsInnerSymm2_qOp_dqOp_of_ortho {d : ℕ} {V W : MatPair d}
    (hV : IsOrthonormalMatPair V) (hVW : innerK V W = 0) :
    hsInnerSymm2 (qOp V) (dqOp V W) = -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * innerK (gVec V) W) := by
  rw [hsInnerSymm2_qOp_dqOp, hV.uGram_self, one_mul, trace_uGram_eq_innerK V W, hVW, mul_zero,
    add_zero, zero_sub, innerK_gVec_of_innerK_eq_zero hVW]
  simp only [Complex.ofReal_inv, ← mul_assoc, inv_sqrt_two_mul_self_complex]; ring

/-! ### 4. Second Variation Identity and Sharp $S(2)$-Norm Bound -/

/-- **Second-variation norm identity**: for Hilbert–Schmidt orthonormal $V = (V_1, V_2)$ and
$W \in V^\perp$, $\|D\mathcal{Q}_V[W]\|_{\mathrm{HS}}^2 = \frac{1}{2}\bigl(3 \|W\|_{\mathcal{K}}^2 +
\|U_V^* U_W\|_2^2 - \|S_V W\|_{\mathcal{K}}^2 -
\mathrm{Re}\langle S_V V, S_W W \rangle_{\mathcal{K}}\bigr)$. -/
theorem hsNormSqSymm2_dqOp {d : ℕ} {V W : MatPair d}
    (hV : IsOrthonormalMatPair V) (hVW : innerK V W = 0) :
    hsNormSqSymm2 (dqOp V W) =
      (1 / 2 : ℝ) * (3 * normSqK W + ((uGram V W)ᴴ * uGram V W).trace.re -
        normSqK (sOp V W) - (innerK (sOp V V) (sOp W W)).re) := by
  have h1 : hsInnerSymm2 (dqOp V W) (dqOp V W) = ((1 : ℂ) / 2) *
      (hsInnerSymm2 (qOp (V + W)) (dqOp V W) - hsInnerSymm2 (qOp (V - W)) (dqOp V W)) := by
    nth_rw 1 [dqOp_eq_half_qOp_sub V W]
    rw [hsInnerSymm2_smul_left, hsInnerSymm2_sub_left]; norm_num
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
  have htrVW : (uGram V W).trace = 0 := by rw [trace_uGram_eq_innerK, hVW]
  have htrVW_adj : ((uGram V W)ᴴ).trace = 0 := by rw [Matrix.trace_conjTranspose, htrVW, star_zero]
  have htrWW : (uGram W W).trace = (normSqK W : ℂ) := by
    rw [trace_uGram_eq_innerK, innerK_self_eq_ofReal_normSqK]
  have hEq : hsInnerSymm2 (dqOp V W) (dqOp V W) =
      ((1 / 2 : ℝ) : ℂ) * ((3 * normSqK W : ℂ) + ((uGram V W)ᴴ * uGram V W).trace -
        (normSqK (sOp V W) : ℂ) - innerK (sOp V V) (sOp W W)) := by
    rw [h1, hsInnerSymm2_qOp_dqOp, hsInnerSymm2_qOp_dqOp, uGram_add_left, uGram_sub_left,
      uGram_add_left, uGram_sub_left, hV.uGram_self, ← conjTranspose_uGram V W]
    simp only [Matrix.trace_add, Matrix.trace_sub, htr1, htrVW, htrVW_adj, htrWW,
      add_mul, sub_mul, mul_add, mul_sub, one_mul, map_add, map_sub, sOp_add_left, sOp_sub_left,
      innerK_add_left, innerK_sub_left, innerK_add_right, innerK_sub_right,
      innerK_self_eq_ofReal_normSqK]; push_cast; ring
  rw [hsNormSqSymm2_def, hEq, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat]

/-- Antisymmetrized Schmidt-rank-$\le 2$ test vector
$|\psi_{V,W}\rangle = |\mathrm{vec}\, V_1\rangle \otimes |\mathrm{vec}\, W_2\rangle -
|\mathrm{vec}\, V_2\rangle \otimes |\mathrm{vec}\, W_1\rangle$. -/
noncomputable def psiVW {d : ℕ} (V W : MatPair d) : TwoCopyH d :=
  vecKet V.1 ⊗ₜ[ℂ] vecKet W.2 - vecKet V.2 ⊗ₜ[ℂ] vecKet W.1
theorem psiVW_def {d : ℕ} (V W : MatPair d) :
    psiVW V W = vecKet V.1 ⊗ₜ[ℂ] vecKet W.2 - vecKet V.2 ⊗ₜ[ℂ] vecKet W.1 := rfl
theorem hasSchmidtRankAtMost_two_psiVW {d : ℕ} (V W : MatPair d) :
    HasSchmidtRankAtMost 2 (psiVW V W) := hasSchmidtRankAtMost_two_sub_tmul _ _ _ _
theorem IsOrthonormalMatPair.norm_psiVW_sq {d : ℕ} {V : MatPair d}
    (hV : IsOrthonormalMatPair V) (W : MatPair d) : ‖psiVW V W‖ ^ 2 = normSqK W := by
  rcases isOrthonormalMatPair_iff.mp hV with ⟨h11, h12, h21, h22⟩
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), psiVW_def, inner_sub_left, inner_sub_right,
    inner_sub_right]
  simp only [TensorProduct.inner_tmul, inner_vecKet_eq_trace, h11, h12, h21, h22, one_mul,
    zero_mul, sub_zero, zero_sub, sub_neg_eq_add]
  rw [add_comm, ← innerK_def, innerK_self_eq_ofReal_normSqK]; exact Complex.ofReal_re (normSqK W)
private lemma inner_flipOp_psiVW_eq_trace_uGram {d : ℕ} {V W : MatPair d} (hVW : innerK V W = 0) :
    ⟪psiVW V W, flipOp (LocalH d ⊗[ℂ] LocalH d) (psiVW V W)⟫_ℂ =
      ((uGram V W)ᴴ * uGram V W).trace := by
  have hstar : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, star (Xᴴ * Y).trace = (Yᴴ * X).trace :=
    fun X Y ↦ by rw [← inner_vecKet_eq_trace, ← inner_vecKet_eq_trace]; exact inner_conj_symm _ _
  have htr22 : (V.2ᴴ * W.2).trace = -(V.1ᴴ * W.1).trace :=
    eq_neg_of_add_eq_zero_right (by simpa [innerK_def] using hVW)
  have htr22_adj : (W.2ᴴ * V.2).trace = -(W.1ᴴ * V.1).trace := by
    rw [← hstar V.2 W.2, htr22, star_neg, hstar]
  rw [psiVW_def, map_sub, flipOp_tmul, flipOp_tmul, inner_sub_left, inner_sub_right,
    inner_sub_right, trace_fin_two ((uGram V W)ᴴ * uGram V W)]
  simp only [TensorProduct.inner_tmul, inner_vecKet_eq_trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, uGram_zero_zero, uGram_zero_one, uGram_one_zero, uGram_one_one,
    hstar, htr22, htr22_adj, star_neg]; ring
private lemma inner_flip13_add_flip24_psiVW {d : ℕ} (V W : MatPair d) :
    ⟪psiVW V W, flip13Op d (psiVW V W)⟫_ℂ + ⟪psiVW V W, flip24Op d (psiVW V W)⟫_ℂ =
      innerK (sOp V V) (sOp W W) - innerK (sOp V W) (sOp V W) := by
  rw [psiVW_def, map_sub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [inner_flip13_vecKet_tmul, inner_flip24_vecKet_tmul, innerK_def, sOp_fst, sOp_snd,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    add_mul, mul_add, Matrix.trace_add, ← mul_assoc]
  rw [trace_four_cycle3 V.1 W.1ᴴ W.1 V.1ᴴ, trace_four_cycle3 V.2 W.2ᴴ W.2 V.2ᴴ,
    trace_four_cycle1 V.1 V.1ᴴ W.1 W.1ᴴ, trace_four_cycle1 V.2 V.2ᴴ W.2 W.2ᴴ,
    trace_four_cycle2 W.1ᴴ V.1 V.1ᴴ W.1, trace_four_cycle2 W.2ᴴ V.2 V.2ᴴ W.2,
    trace_four_cycle1 V.1 V.1ᴴ W.2 W.2ᴴ, trace_four_cycle1 V.2 V.2ᴴ W.1 W.1ᴴ,
    trace_four_cycle2 W.1ᴴ V.1 V.2ᴴ W.2, trace_four_cycle2 W.2ᴴ V.2 V.1ᴴ W.1,
    trace_four_cycle3 V.1 W.1ᴴ W.2 V.2ᴴ, trace_four_cycle3 V.2 W.2ᴴ W.1 V.1ᴴ]; ring
theorem re_inner_projA13_A24_le_half_norm_sq_of_hasSchmidtRankAtMost_two {d : ℕ}
    {ψ : TwoCopyH d} (hsr : HasSchmidtRankAtMost 2 ψ) :
    (⟪ψ, projA13_A24 d ψ⟫_ℂ).re ≤ (1 / 2 : ℝ) * ‖ψ‖ ^ 2 := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    let ψ' : TwoCopyH d := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    have hnorm : ‖ψ'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hbound := re_inner_projA13_A24_le_half_of_hasSchmidtRankAtMost_two hnorm (hsr.smul _)
    have hscale : (⟪ψ', projA13_A24 d ψ'⟫_ℂ).re =
        (‖ψ‖⁻¹ * ‖ψ‖⁻¹) * (⟪ψ, projA13_A24 d ψ⟫_ℂ).re := by
      simp only [ψ', map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [hscale] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (sq_nonneg ‖ψ‖)
    have hcancel : ‖ψ‖ ^ 2 * (‖ψ‖⁻¹ * ‖ψ‖⁻¹ * (⟪ψ, projA13_A24 d ψ⟫_ℂ).re) =
        (⟪ψ, projA13_A24 d ψ⟫_ℂ).re := by field_simp [hpos.ne']
    linarith

/-- Nonnegativity of the second-variation remainder for orthonormal $V$ and $W \in V^\perp$:
$\|W\|_{\mathcal{K}}^2 - \|U_V^* U_W\|_2^2 - \|S_V W\|_{\mathcal{K}}^2 +
\mathrm{Re}\langle S_V V, S_W W \rangle_{\mathcal{K}} \ge 0$. -/
theorem variation_remainder_nonneg {d : ℕ} {V W : MatPair d}
    (hV : IsOrthonormalMatPair V) (hVW : innerK V W = 0) :
    0 ≤ normSqK W - ((uGram V W)ᴴ * uGram V W).trace.re -
      normSqK (sOp V W) + (innerK (sOp V V) (sOp W W)).re := by
  let ψ := psiVW V W
  have hQ_id : (4 : ℂ) • projA13_A24 d ψ =
      ψ - flip13Op d ψ - flip24Op d ψ + flipOp (LocalH d ⊗[ℂ] LocalH d) ψ := by
    rw [projA13_A24_eq_quarter, flipOp_twoCopyH_eq_flip13Op_comp_flip24Op]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, smul_smul]; norm_num
  have hinnerQ : (4 : ℂ) * ⟪ψ, projA13_A24 d ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ -
      (⟪ψ, flip13Op d ψ⟫_ℂ + ⟪ψ, flip24Op d ψ⟫_ℂ) + ⟪ψ, flipOp (LocalH d ⊗[ℂ] LocalH d) ψ⟫_ℂ := by
    rw [← inner_smul_right, hQ_id, inner_add_right, inner_sub_right, inner_sub_right]; ring
  have hreQ := congr_arg Complex.re hinnerQ
  rw [inner_flip13_add_flip24_psiVW, inner_flipOp_psiVW_eq_trace_uGram hVW,
    innerK_self_eq_ofReal_normSqK] at hreQ
  have hself : (⟪ψ, ψ⟫_ℂ).re = normSqK W := by
    change RCLike.re ⟪ψ, ψ⟫_ℂ = normSqK W; rw [inner_self_eq_norm_sq (𝕜 := ℂ), hV.norm_psiVW_sq W]
  have hle := re_inner_projA13_A24_le_half_norm_sq_of_hasSchmidtRankAtMost_two
    (hasSchmidtRankAtMost_two_psiVW V W)
  rw [hV.norm_psiVW_sq W] at hle
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re, hself] at hreQ; linarith
/-- **Second-variation upper bound**: for orthonormal $V$ and $W \in V^\perp$,
$\|D\mathcal{Q}_V[W]\|_{\mathrm{HS}}^2 \le 2 \|W\|_{\mathcal{K}}^2 -
\langle W, K_V W \rangle_{\mathcal{K}}$. -/
theorem hsNormSqSymm2_dqOp_le {d : ℕ} {V W : MatPair d}
    (hV : IsOrthonormalMatPair V) (hVW : innerK V W = 0) :
    hsNormSqSymm2 (dqOp V W) ≤ 2 * normSqK W - kOpApply V W := by
  rw [hsNormSqSymm2_dqOp hV hVW, kOpApply_def]; linarith [variation_remainder_nonneg hV hVW]
theorem two_mul_normSqK_sub_kOpApply_eq_re_innerK {d : ℕ} {V W : MatPair d}
    (hVW : innerK V W = 0) :
    2 * normSqK W - kOpApply V W = (innerK W ((2 : ℂ) • W - kOp V W)).re := by
  rw [innerK_sub_right, innerK_smul_right, innerK_self_eq_ofReal_normSqK]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, re_innerK_kOp_eq_kOpApply hVW]

/-! ### 5. Endpoint Undistillability and Complete 2-Copy Threshold of Werner States -/

/-- **Endpoint 2-copy undistillability**: for every local dimension $d \ge 2$, the endpoint
Werner state $\rho_{-1/2}^{(d)}$ is 2-copy undistillable. -/
theorem isTwoCopyUndistillable_wernerState_neg_half {d : ℕ} (hd : 2 ≤ d) :
    IsRCopyUndistillable 2 (wernerState d (-1 / 2)) := by
  refine isTwoCopyUndistillable_wernerState_neg_half_of_schur hd fun V hV ↦ ?_
  have h0 : 0 ≤ (3 - hVal V) / 2 := hsNormSqSymm2_qOp hV ▸ hsNormSqSymm2_nonneg (qOp V)
  refine ⟨by linarith, fun W hVW ↦ ?_, fun W hVW ↦ ?_⟩
  · linarith [(hsNormSqSymm2_nonneg (dqOp V W)).trans (hsNormSqSymm2_dqOp_le hV hVW)]
  · have hpair := congr_arg Complex.normSq (hsInnerSymm2_qOp_dqOp_of_ortho hV hVW)
    have hsqrt_sq : Complex.normSq (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [Complex.normSq_neg, Complex.normSq_mul, hsqrt_sq] at hpair
    have hcs := complex_normSq_hsInnerSymm2_le (qOp V) (dqOp V W)
    rw [hpair, hsNormSqSymm2_qOp hV] at hcs
    exact (show Complex.normSq (innerK (gVec V) W) ≤ (3 - hVal V) * hsNormSqSymm2 (dqOp V W) by
      linarith).trans (mul_le_mul_of_nonneg_left (hsNormSqSymm2_dqOp_le hV hVW) (by linarith))

private def oneCopyCoordEquiv (d : ℕ) : (Fin 1 → Fin d) × (Fin 1 → Fin d) ≃ Fin d × Fin d :=
  Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin d)) (Equiv.funUnique (Fin 1) (Fin d))
private lemma isOneCopyUndistillable_iff_bipartite {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    IsRCopyUndistillable 1 ρ ↔
      ∀ ψ : LocalH d ⊗[ℂ] LocalH d, ‖ψ‖ = 1 → HasSchmidtRankAtMost 2 ψ →
        0 ≤ (⟪bipartiteEquiv (Fin d) (Fin d) ψ,
          (partialTranspose ρ).toEuclideanLin (bipartiteEquiv (Fin d) (Fin d) ψ)⟫_ℂ).re := by
  have hsub_mat : (partialTranspose ρ).submatrix (oneCopyCoordEquiv d) (oneCopyCoordEquiv d) =
      tensorPowMatrix 1 (partialTranspose ρ) := by ext ⟨_, _⟩ ⟨_, _⟩; simp [oneCopyCoordEquiv]
  rw [isRCopyUndistillable_iff, ← hsub_mat]
  let locEq : EuclideanSpace ℂ (Fin 1 → Fin d) ≃ₗᵢ[ℂ] LocalH d :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique (Fin 1) (Fin d))
  let Ψ : (EuclideanSpace ℂ (Fin 1 → Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin 1 → Fin d)) ≃ₗᵢ[ℂ]
      (LocalH d ⊗[ℂ] LocalH d) := TensorProduct.congrIsometry locEq locEq
  have hcomm (η : EuclideanSpace ℂ (Fin 1 → Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin 1 → Fin d)) :
      bipartiteEquiv (Fin d) (Fin d) (Ψ η) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oneCopyCoordEquiv d)
          (bipartiteEquiv (Fin 1 → Fin d) (Fin 1 → Fin d) η) := by
    refine η.inductionOn (fun x y ↦ ?_) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
    ext ⟨i, j⟩; change bipartiteEquiv (Fin d) (Fin d) (locEq x ⊗ₜ[ℂ] locEq y) (i, j) = _
    simp [locEq, oneCopyCoordEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hsub (N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      (v : EuclideanSpace ℂ ((Fin 1 → Fin d) × (Fin 1 → Fin d))) :
      ⟪v, (N.submatrix (oneCopyCoordEquiv d) (oneCopyCoordEquiv d)).toEuclideanLin v⟫_ℂ =
        ⟪LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oneCopyCoordEquiv d) v,
          N.toEuclideanLin
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oneCopyCoordEquiv d) v)⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.submatrix_apply, ← (oneCopyCoordEquiv d).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp [LinearIsometryEquiv.piLpCongrLeft_apply]
    · simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  refine ⟨fun h ψ hnorm hsr ↦ ?_, fun h η hnorm hsr ↦ ?_⟩
  · have h0 := h (Ψ.symm ψ) (by simpa using hnorm)
      ((hasSchmidtRankAtMost_congrIsometry_iff locEq.symm locEq.symm).mpr hsr)
    rwa [hsub, ← hcomm, Ψ.apply_symm_apply] at h0
  · have h0 := h (Ψ η) (by simpa using hnorm)
      ((hasSchmidtRankAtMost_congrIsometry_iff locEq locEq).mpr hsr)
    rwa [hcomm, ← hsub] at h0
private lemma re_inner_partialTranspose_wernerState {d : ℕ} (α : ℝ)
    {ψ : LocalH d ⊗[ℂ] LocalH d} (hnorm : ‖ψ‖ = 1) :
    (⟪bipartiteEquiv (Fin d) (Fin d) ψ,
      (partialTranspose (wernerState d α)).toEuclideanLin
        (bipartiteEquiv (Fin d) (Fin d) ψ)⟫_ℂ).re =
      ((d : ℝ) ^ 2 + α * d)⁻¹ * (1 + α * Complex.normSq ⟪ψ, omegaKet d⟫_ℂ) := by
  set x := bipartiteEquiv (Fin d) (Fin d) ψ
  have hx : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (bipartiteEquiv (Fin d) (Fin d)).norm_map, hnorm]; norm_num
  have hΩx : ⟪x, (omegaProjMatrix d).toEuclideanLin x⟫_ℂ =
      (Complex.normSq ⟪ψ, omegaKet d⟫_ℂ : ℂ) := by
    rw [inner_omegaProjMatrix_toEuclideanLin, ← inner_conj_symm (omegaKet d) ψ, Complex.mul_conj]
  rw [partialTranspose_wernerState]
  simp only [map_smul, map_add, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, inner_smul_right, inner_add_right, hx, hΩx]
  have hval : (((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹) *
      (1 + (α : ℂ) * (Complex.normSq ⟪ψ, omegaKet d⟫_ℂ : ℂ)) =
      ((((d : ℝ) ^ 2 + α * d)⁻¹ * (1 + α * Complex.normSq ⟪ψ, omegaKet d⟫_ℂ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_re]
private lemma omegaKet_eq_sum (d : ℕ) : omegaKet d = ∑ i : Fin d, basisKet i ⊗ₜ[ℂ] basisKet i := by
  refine (bipartiteEquiv (Fin d) (Fin d)).injective ?_; ext ⟨i, j⟩
  let ev : EuclideanSpace ℂ (Fin d × Fin d) →+ ℂ :=
    AddMonoidHom.mk' (fun v ↦ v (i, j)) fun _ _ ↦ rfl
  rw [bipartiteEquiv_omegaKet_apply, map_sum]
  change _ = ev (∑ k : Fin d, (bipartiteEquiv (Fin d) (Fin d)) (basisKet k ⊗ₜ[ℂ] basisKet k))
  rw [map_sum ev, Finset.sum_eq_single i]
  · change _ = ((bipartiteEquiv (Fin d) (Fin d)) (basisKet i ⊗ₜ[ℂ] basisKet i)) (i, j)
    simp [eq_comm]
  · intro k _ hki
    change ((bipartiteEquiv (Fin d) (Fin d)) (basisKet k ⊗ₜ[ℂ] basisKet k)) (i, j) = 0
    simp [hki.symm]
  · simp
private lemma normSq_inner_omegaKet_le_two {d : ℕ} (hd : 2 ≤ d)
    {ψ : LocalH d ⊗[ℂ] LocalH d} (hnorm : ‖ψ‖ = 1) (hsr : HasSchmidtRankAtMost 2 ψ) :
    Complex.normSq ⟪ψ, omegaKet d⟫_ℂ ≤ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  have hΩ : omegaKet d = ∑ i : Fin d, ((1 : ℝ) : ℂ) • (b i ⊗ₜ[ℂ] b i) := by
    rw [omegaKet_eq_sum]; simp [basisKet_def, b]
  have hsc (i : Fin d) : schmidtCoeff (omegaKet d) i = 1 :=
    schmidtCoeff_eq_of_orthonormalBasis_sum b b (fun _ ↦ zero_le_one) antitone_const hΩ i
  have hjk := norm_inner_sq_le_sum_sq_schmidt_of_hasSchmidtRankAtMost 2 (omegaKet d) hnorm hsr
  have h0 : schmidtCoeff (omegaKet d) (0 : Fin 2) = 1 := hsc ⟨0, by omega⟩
  have h1 : schmidtCoeff (omegaKet d) (1 : Fin 2) = 1 := hsc ⟨1, by omega⟩
  rw [Fin.sum_univ_two, h0, h1] at hjk; rw [Complex.normSq_eq_norm_sq]; linarith

/-- **1-copy undistillability on $[-1/2, 1]$**: for $d \ge 2$ and $-1/2 \le \alpha \le 1$, the
Werner state $\rho_\alpha^{(d)}$ is 1-copy undistillable. -/
theorem isOneCopyUndistillable_wernerState_of_neg_half_le {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα : -(1 / 2 : ℝ) ≤ α) (hα1 : α ≤ 1) : IsRCopyUndistillable 1 (wernerState d α) := by
  rw [isOneCopyUndistillable_iff_bipartite]; intro ψ hnorm hsr
  rw [re_inner_partialTranspose_wernerState α hnorm]
  refine mul_nonneg (inv_pos.mpr (wernerDenom_pos hd ⟨by linarith, hα1⟩)).le ?_
  have hc_nonneg : 0 ≤ Complex.normSq ⟪ψ, omegaKet d⟫_ℂ := Complex.normSq_nonneg _
  have hc_le : Complex.normSq ⟪ψ, omegaKet d⟫_ℂ ≤ 2 := normSq_inner_omegaKet_le_two hd hnorm hsr
  by_cases hα0 : 0 ≤ α <;> nlinarith
/-- **1-copy distillability on $[-1, -1/2)$**: for $d \ge 2$ and $-1 \le \alpha < -1/2$, the
Werner state $\rho_\alpha^{(d)}$ is 1-copy distillable. -/
theorem isOneCopyDistillable_wernerState_of_lt_neg_half {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα_low : -1 ≤ α) (hα_high : α < -(1 / 2 : ℝ)) :
    IsRCopyDistillable 1 (wernerState d α) := by
  by_contra hundist
  have h := (isOneCopyUndistillable_iff_bipartite (wernerState d α)).mp hundist
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun heq ↦ by simpa [i₀, i₁] using congr_arg Fin.val heq
  let u : LocalH d ⊗[ℂ] LocalH d := basisKet i₀ ⊗ₜ[ℂ] basisKet i₀ + basisKet i₁ ⊗ₜ[ℂ] basisKet i₁
  let ψ : LocalH d ⊗[ℂ] LocalH d := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u
  have hu_sq : ‖u‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [u, inner_add_left, inner_add_right, TensorProduct.inner_tmul, inner_basisKet,
      h01, h01.symm, ite_true, ite_false]; norm_num
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hψ_norm : ‖ψ‖ = 1 := by
    have hu_norm : ‖u‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg u), hu_sq]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      hu_norm, inv_mul_cancel₀ hsqrt_pos.ne']
  have hu_Ω : ⟪u, omegaKet d⟫_ℂ = 2 := by
    rw [omegaKet_eq_sum, inner_sum]
    have hsum (j : Fin d) :
        ∑ i : Fin d, ⟪basisKet j ⊗ₜ[ℂ] basisKet j, basisKet i ⊗ₜ[ℂ] basisKet i⟫_ℂ = 1 := by
      rw [Finset.sum_eq_single j]; · simp
      · intro k _ hk; simp [hk.symm]
      · simp
    simp only [u, inner_add_left, Finset.sum_add_distrib, hsum i₀, hsum i₁]; norm_num
  have hψ_Ω_sq : Complex.normSq ⟪ψ, omegaKet d⟫_ℂ = 2 := by
    rw [show ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u from rfl, inner_smul_left, hu_Ω,
      Complex.conj_ofReal, map_mul, Complex.normSq_ofReal,
      show Complex.normSq (2 : ℂ) = 4 by norm_num, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 := h ψ hψ_norm (HasSchmidtRankAtMost.smul _ (hasSchmidtRankAtMost_two_add_tmul _ _ _ _))
  rw [re_inner_partialTranspose_wernerState α hψ_norm, hψ_Ω_sq] at h0
  have hden : 0 < (d : ℝ) ^ 2 + α * d := wernerDenom_pos hd ⟨hα_low, by linarith⟩
  linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hden) (by linarith : 1 + α * 2 < 0)]
/-- Complete 1-copy undistillability characterization for Werner states. -/
theorem wernerState_isOneCopyUndistillable_iff {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsRCopyUndistillable 1 (wernerState d α) ↔ -(1 / 2 : ℝ) ≤ α ∧ α ≤ 1 := by
  refine ⟨fun h ↦ ⟨?_, hα.2⟩,
    fun ⟨h1, h2⟩ ↦ isOneCopyUndistillable_wernerState_of_neg_half_le hd h1 h2⟩
  by_contra hlt; push Not at hlt
  exact h (isOneCopyDistillable_wernerState_of_lt_neg_half hd hα.1 hlt)

private lemma partialTranspose_wernerState_kronecker (d : ℕ) (α : ℝ) :
    let den : ℝ := (d : ℝ) ^ 2 + α * d
    partialTranspose (wernerState d α) ⊗ₖ partialTranspose (wernerState d α) =
      (((den⁻¹ * den⁻¹ : ℝ) : ℂ)) •
        ((1 : Matrix ((Fin d × Fin d) × (Fin d × Fin d))
            ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) +
          (α : ℂ) • (omegaProjMatrix d ⊗ₖ 1 + 1 ⊗ₖ omegaProjMatrix d) +
          ((α ^ 2 : ℝ) : ℂ) • (omegaProjMatrix d ⊗ₖ omegaProjMatrix d)) := by
  rw [partialTranspose_wernerState]; ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, omegaProjMatrix_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;>
    simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false] <;>
    split_ifs <;> push_cast <;> ring
private lemma re_kronecker_wernerState_bipartitePsi {d : ℕ} (α : ℝ) {V : MatPair d}
    (hV : IsOrthonormalMatPair V) (W : MatPair d) :
    let den : ℝ := (d : ℝ) ^ 2 + α * d
    (⟪twoCopyToEuclidean13_24 d (bipartitePsi V W),
      ((partialTranspose (wernerState d α)) ⊗ₖ
        (partialTranspose (wernerState d α))).toEuclideanLin
          (twoCopyToEuclidean13_24 d (bipartitePsi V W))⟫_ℂ).re =
      (den⁻¹ * den⁻¹) *
        (normSqK W + α * normSqK (sOp V W) + α ^ 2 * Complex.normSq (innerK V W)) := by
  intro den; set x := twoCopyToEuclidean13_24 d (bipartitePsi V W)
  have hx_self : ⟪x, x⟫_ℂ = (normSqK W : ℂ) := by
    rw [(twoCopyToEuclidean13_24 d).inner_map_map, hV.inner_bipartitePsi_self]
  rw [partialTranspose_wernerState_kronecker d α]
  simp only [map_smul, map_add, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, inner_smul_right, inner_add_right]
  rw [hx_self, inner_omegaProj_kronecker_one_add_one_kronecker_omegaProj_bipartitePsi,
    inner_omegaProj_kronecker_omegaProj_bipartitePsi]
  have hval : ((den⁻¹ * den⁻¹ : ℝ) : ℂ) *
      ((normSqK W : ℂ) + (α : ℂ) * (normSqK (sOp V W) : ℂ) +
        ((α ^ 2 : ℝ) : ℂ) * (Complex.normSq (innerK V W) : ℂ)) =
      (((den⁻¹ * den⁻¹) * (normSqK W + α * normSqK (sOp V W) +
        α ^ 2 * Complex.normSq (innerK V W)) : ℝ) : ℂ) := by push_cast; ring
  rw [hval, Complex.ofReal_re]

/-- **Extension of 2-copy undistillability to $[-1/2, 1]$**: for every $d \ge 2$ and
$\alpha \in [-1/2, 1]$, the Werner state $\rho_\alpha^{(d)}$ is 2-copy undistillable. -/
theorem isTwoCopyUndistillable_wernerState_of_mem_Icc {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα : α ∈ Set.Icc (-(1 / 2 : ℝ)) 1) : IsRCopyUndistillable 2 (wernerState d α) := by
  rw [isTwoCopyUndistillable_iff_kronecker_forall]
  have hden : 0 < (d : ℝ) ^ 2 + α * d := wernerDenom_pos hd ⟨by linarith [hα.1], hα.2⟩
  have hend := ((endpoint_reduction_tfae hd).out 1 2).mp
    (isTwoCopyUndistillable_wernerState_neg_half hd)
  intro ψ hsr
  obtain ⟨V, W, hV, rfl⟩ := exists_isOrthonormalMatPair_bipartitePsi_eq hd hsr
  rw [re_kronecker_wernerState_bipartitePsi α hV W]
  refine mul_nonneg (mul_nonneg (inv_pos.mpr hden).le (inv_pos.mpr hden).le) ?_
  have hN : 0 ≤ normSqK W := normSqK_nonneg W
  have hS_nonneg : 0 ≤ normSqK (sOp V W) := normSqK_nonneg (sOp V W)
  have hC_nonneg : 0 ≤ Complex.normSq (innerK V W) := Complex.normSq_nonneg _
  have hS_le := hend V hV W
  have hC_le : Complex.normSq (innerK V W) ≤ 2 * normSqK W := by
    have hcs := complex_normSq_innerK_le V W; rwa [hV.normSqK_eq_two] at hcs
  by_cases hα0 : 0 ≤ α
  · nlinarith
  · push Not at hα0
    rw [show normSqK W + α * normSqK (sOp V W) + α ^ 2 * Complex.normSq (innerK V W) =
        (1 + 2 * α) * (1 + α) * normSqK W +
          (-α) * (2 * normSqK W + (1 / 2 : ℝ) * Complex.normSq (innerK V W) - normSqK (sOp V W)) +
          (-α) * (α + 1 / 2) * (2 * normSqK W - Complex.normSq (innerK V W)) by ring]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by linarith [hα.1]) (by linarith [hα.1])) hN)
      (mul_nonneg (by linarith) (by linarith)))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith [hα.1])) (by linarith))

private lemma single_mul_single_eq {d : ℕ} (i j k l : Fin d) (a b : ℂ) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r s; rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk; by_cases hri : i = r <;> by_cases hsl : l = s <;> simp [Matrix.single, hri, hsl]
    · simp [Matrix.single, hjk, Ne.symm hjk]
  · intro m _ hmj; by_cases hjm : j = m
    · exact absurd hjm.symm hmj
    · simp [Matrix.single, hjm]
  · simp
/-- **2-copy distillability on $[-1, -1/2)$**: for every $d \ge 2$ and $-1 \le \alpha < -1/2$,
the Werner state $\rho_\alpha^{(d)}$ is 2-copy distillable. -/
theorem isTwoCopyDistillable_wernerState_of_lt_neg_half {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα_low : -1 ≤ α) (hα_high : α < -(1 / 2 : ℝ)) :
    IsRCopyDistillable 2 (wernerState d α) := by
  by_contra hundist
  have h := (isTwoCopyUndistillable_iff_kronecker (wernerState d α)).mp hundist
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun heq ↦ by simpa [i₀, i₁] using congr_arg Fin.val heq
  let E₀₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.single i₀ i₀ 1
  let E₁₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.single i₁ i₀ 1
  let E₀₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.single i₀ i₁ 1
  let E₁₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.single i₁ i₁ 1
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let V : MatPair d := (E₀₀, E₁₀); let W : MatPair d := (c • E₀₁, c • E₁₁)
  have hE₀₀_adj : E₀₀ᴴ = E₀₀ := by simp [E₀₀]
  have hE₁₀_adj : E₁₀ᴴ = E₀₁ := by simp [E₁₀, E₀₁]
  have hE₀₁_adj : E₀₁ᴴ = E₁₀ := by simp [E₀₁, E₁₀]
  have hE₁₁_adj : E₁₁ᴴ = E₁₁ := by simp [E₁₁]
  have hV : IsOrthonormalMatPair V := isOrthonormalMatPair_iff.mpr
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [V, hE₀₀_adj, hE₁₀_adj, E₀₀, E₁₀, E₀₁, h01, h01.symm])
  have hc_conj : star c = c := by simp [c]
  have hc_mul : c * c = (1 / 2 : ℂ) := by
    simp only [c, Complex.ofReal_inv, inv_sqrt_two_mul_self_complex]; norm_num
  have hN : normSqK W = 1 := by
    rw [normSqK_def, innerK_def]
    simp only [W, Matrix.conjTranspose_smul, hc_conj, hE₀₁_adj, hE₁₁_adj, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hc_mul, E₁₀, E₀₁, E₁₁, single_mul_single_eq, ite_true,
      mul_one, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul]; norm_num
  have hVW : innerK V W = 0 := by
    rw [innerK_def]; simp [V, W, hE₀₀_adj, hE₁₀_adj, E₀₀, E₀₁, E₁₁, h01]
  have hS : normSqK (sOp V W) = 2 := by
    have hs1 : (sOp V W).1 = ((2 : ℂ) * c) • E₀₁ := by
      simp only [sOp_fst, V, W, hE₀₀_adj, hE₁₀_adj, Matrix.mul_smul, E₀₀, E₀₁, E₁₁,
        single_mul_single_eq, ite_true, mul_one]
      rw [← two_smul ℂ (c • E₀₁), smul_smul]
    have hs2 : (sOp V W).2 = 0 := by simp [V, W, hE₀₀_adj, hE₁₀_adj, E₀₀, E₀₁, E₁₁, h01.symm]
    rw [normSqK_def, innerK_def, hs1, hs2]
    simp only [Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero, add_zero,
      Matrix.conjTranspose_smul, star_mul', hc_conj, star_ofNat, hE₀₁_adj, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, E₁₀, E₀₁, single_mul_single_eq, ite_true, mul_one,
      Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul]
    rw [show (2 : ℂ) * c * ((2 : ℂ) * c) = 4 * (c * c) by ring, hc_mul]; norm_num
  have hψ_norm : ‖bipartitePsi V W‖ = 1 := by
    have hsq := hV.norm_bipartitePsi_sq W; rw [hN] at hsq
    nlinarith [norm_nonneg (bipartitePsi V W)]
  have h0 := h (bipartitePsi V W) hψ_norm (hasSchmidtRankAtMost_two_bipartitePsi V W)
  rw [re_kronecker_wernerState_bipartitePsi α hV W, hN, hS, hVW, Complex.normSq_zero,
    mul_zero, add_zero] at h0
  have hden : 0 < (d : ℝ) ^ 2 + α * d := wernerDenom_pos hd ⟨hα_low, by linarith⟩
  have hpos_den : 0 < ((d : ℝ) ^ 2 + α * d)⁻¹ * ((d : ℝ) ^ 2 + α * d)⁻¹ :=
    mul_pos (inv_pos.mpr hden) (inv_pos.mpr hden)
  linarith [mul_neg_of_pos_of_neg hpos_den (by linarith : 1 + α * 2 < 0)]

/-- **Main Theorem (2-copy undistillability threshold of Werner states)**: for every $d \ge 2$ and
$\alpha \in [-1, 1]$, the Werner state $\rho_\alpha^{(d)}$ is 2-copy undistillable if and only if
$-1/2 \le \alpha \le 1$. -/
theorem wernerState_isTwoCopyUndistillable_iff {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsRCopyUndistillable 2 (wernerState d α) ↔ -(1 / 2 : ℝ) ≤ α ∧ α ≤ 1 := by
  refine ⟨fun h ↦ ⟨?_, hα.2⟩,
    fun ⟨h1, h2⟩ ↦ isTwoCopyUndistillable_wernerState_of_mem_Icc hd ⟨h1, h2⟩⟩
  by_contra hlt; push Not at hlt
  exact h (isTwoCopyDistillable_wernerState_of_lt_neg_half hd hα.1 hlt)
/-- **2-copy distillability threshold of Werner states**: for every $d \ge 2$ and
$\alpha \in [-1, 1]$, $\rho_\alpha^{(d)}$ is 2-copy distillable if and only if $\alpha < -1/2$. -/
theorem wernerState_isTwoCopyDistillable_iff_lt_neg_half {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsRCopyDistillable 2 (wernerState d α) ↔ α < -(1 / 2 : ℝ) := by
  refine ⟨fun h ↦ ?_, fun hlt ↦ isTwoCopyDistillable_wernerState_of_lt_neg_half hd hα.1 hlt⟩
  by_contra hge; push Not at hge
  exact (isTwoCopyUndistillable_wernerState_of_mem_Icc hd ⟨hge, hα.2⟩) h
/-- **Equivalence of 2-copy and 1-copy distillability for Werner states**: for every $d \ge 2$
and $\alpha \in [-1, 1]$, $\rho_\alpha^{(d)}$ is 2-copy distillable if and only if it is 1-copy
distillable. -/
theorem wernerState_isTwoCopyDistillable_iff_isOneCopyDistillable {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsRCopyDistillable 2 (wernerState d α) ↔ IsRCopyDistillable 1 (wernerState d α) := by
  classical
  rw [← not_iff_not]
  exact (wernerState_isTwoCopyUndistillable_iff hd hα).trans
    (wernerState_isOneCopyUndistillable_iff hd hα).symm
/-- **NPT and 2-copy undistillability in $[-1/2, -1/d)$**: for every $d \ge 2$ and
$-1/2 \le \alpha < -1/d$, $\rho_\alpha^{(d)}$ is NPT and 2-copy undistillable. -/
theorem wernerState_isNPT_and_isTwoCopyUndistillable {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα_low : -(1 / 2 : ℝ) ≤ α) (hα_high : α < -(1 / (d : ℝ))) :
    IsNPT (wernerState d α) ∧ IsRCopyUndistillable 2 (wernerState d α) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hneg_inv : -(1 / (d : ℝ)) < 0 := neg_neg_of_pos (one_div_pos.mpr hd_pos)
  have hα_mem : α ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨fun hppt ↦ ?_, isTwoCopyUndistillable_wernerState_of_mem_Icc hd ⟨hα_low, hα_mem.2⟩⟩
  linarith [((isPPT_wernerState_iff hd hα_mem).mp hppt).1]
/-- Concrete qutrit ($d = 3$, $\alpha = -5 / 12 \in [-1/2, -1/3)$) density matrix that is
simultaneously NPT and 2-copy undistillable. -/
theorem exists_npt_twoCopyUndistillable_wernerState_dim_three :
    (wernerState 3 (-5 / 12)).IsDensityMatrix ∧
      IsNPT (wernerState 3 (-5 / 12)) ∧ IsRCopyUndistillable 2 (wernerState 3 (-5 / 12)) := by
  have hd : 2 ≤ 3 := by decide
  exact ⟨isDensityMatrix_wernerState hd ⟨by norm_num, by norm_num⟩,
    wernerState_isNPT_and_isTwoCopyUndistillable hd (by norm_num) (by norm_num)⟩

end Papers.arxiv_2607_21367

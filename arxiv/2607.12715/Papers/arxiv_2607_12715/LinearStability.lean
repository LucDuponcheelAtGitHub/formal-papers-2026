module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjing Li, Guanghua Ji, and Zhen Xu,
   "Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
   Applications", arXiv:2607.12715v1 (2026-07-14), https://arxiv.org/abs/2607.12715v1.
   Original paper copyright (c) 2026 Longjing Li, Guanghua Ji, and Zhen Xu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   theorems, and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2607_12715.LinearStabilityJacobian

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linear Stability Analysis of Modified CGiSD (Theorem 4)

Formalization of Section 2.2 (Theorem 4, `cas-sc-template.tex:493-501`) of Longjing Li, Guanghua Ji,
and Zhen Xu, *Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms,
and Applications* (`arXiv:2607.12715v1`, https://arxiv.org/abs/2607.12715v1), building on the
Jacobian block spectral formulas established in `Papers.arxiv_2607_12715.LinearStabilityJacobian`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_12715`:

* Hurwitz stability of Jacobian blocks:
  `isHurwitzStable_mgisdJacobianU`, `isHurwitzStable_mgisdJacobianVDiag`.
* Linear stability equivalence (Theorem 4): `IsLinearlyStableSteadyStateMGISD`,
  `isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint`,
  `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD`,
  `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD_of_orthonormal`,
  `isLinearlyStableSteadyStateMGISD_iff`.
* Repeated-eigenvalue counterexample and non-vacuity witnesses on `Fin 3`:
  `not_isLinearlyStableSteadyStateMGISD_of_repeated_eigenvalue`,
  `finThree_repeated_eigenvalue_counterexample`, `finThree_linearStability_witness`.

## Source correspondence

* Section 2.2, Hurwitz stability of `J_u` and `J_{v,i}` (cas-sc-template.tex:522-544):
  `isHurwitzStable_mgisdJacobianU`, `isHurwitzStable_mgisdJacobianVDiag`.
* Section 2.2, Theorem 4 (`cas-sc-template.tex:493-574`):
  `IsLinearlyStableSteadyStateMGISD`,
  `isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint`,
  `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD`,
  `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD_of_orthonormal`,
  `isLinearlyStableSteadyStateMGISD_iff`.
* Concrete `Fin 3` witnesses verifying joint hypotheses of Theorem 4, failure of Hurwitz
  stability for repeated negative eigenvalues, and the `J_{v,i} 1 = μ_i 1` eigenvalue correction:
  `finThree_linearStability_witness`, `finThree_repeated_eigenvalue_counterexample`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix Finset
open Polynomial

namespace Papers.arxiv_2607_12715

section BlockHurwitzStability

private theorem not_isHurwitzStable_of_exists_nonneg_eigenvalue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} {v : E} {c : ℝ} (hv : v ≠ 0) (hTv : T v = c • v) (hc : 0 ≤ c)
    (hT : T.IsHurwitzStable) : False := by
  have heval : ∀ p : ℝ[X], (Polynomial.aeval (T : E →ₗ[ℝ] E) p) v = Polynomial.eval c p • v := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq, add_smul]
    | monomial n a =>
      have hpow : ∀ m : ℕ, ((T : E →ₗ[ℝ] E) ^ m) v = (c ^ m) • v := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, ihm, map_smul]
          change (c ^ m) • T v = (c ^ (m + 1)) • v
          rw [hTv, smul_smul, pow_succ']; ring_nf
      simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, hpow, smul_smul, mul_comm]
  have h0 : Polynomial.eval c (T : E →ₗ[ℝ] E).charpoly • v = 0 := by
    rw [← heval, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  have hroot : Polynomial.eval c (T : E →ₗ[ℝ] E).charpoly = 0 :=
    (smul_eq_zero.mp h0).resolve_right hv
  have hrootC : Polynomial.aeval (algebraMap ℝ ℂ c) (T : E →ₗ[ℝ] E).charpoly = 0 := by
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) c, hroot, map_zero]
  have hre := (ContinuousLinearMap.isHurwitzStable_iff.mp hT) (algebraMap ℝ ℂ c) hrootC
  change (Complex.ofReal c).re < 0 at hre
  rw [Complex.ofReal_re] at hre
  linarith

private theorem isHurwitzStable_of_charpoly_prod_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α : Type*} [Fintype α] {T : E →L[ℝ] E} {d : α → ℝ}
    (hchar : (T : E →ₗ[ℝ] E).charpoly = ∏ idx : α, (X - C (d idx)))
    (hd : ∀ idx : α, d idx < 0) : T.IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  intro z hz
  rw [hchar, map_prod] at hz
  obtain ⟨idx, _, hidx⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hidx
  rw [hidx]
  change (Complex.ofReal (d idx)).re < 0
  rw [Complex.ofReal_re]
  exact hd idx

private theorem aInner_coe_symm_left {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {u : zeroMeanSubspace w}
    (y : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    aInner w A hw_pos hw_sum hA u.1 ((aMetricIso w A hw_pos hw_sum hA).symm y :
      EuclideanSpace ℝ ι) = ⟪aMetricIso w A hw_pos hw_sum hA u, y⟫_ℝ := by
  rw [← inner_aMetricIso_apply, (aMetricIso w A hw_pos hw_sum hA).apply_symm_apply]

variable {ι : Type*} [Fintype ι]
  {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
  {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)

private def eigenBasisWithOnes [Nonempty ι]
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0) :
    Module.Basis (Fin (Fintype.card ι - 1) ⊕ Unit) ℝ (EuclideanSpace ℝ ι) :=
  let bW := zeroMeanOrthonormalBasis hw_pos hw_sum hA hv_mem hv_orth
  let v1 : Unit → Submodule.span ℝ {onesVec} :=
    fun _ ↦ ⟨onesVec, Submodule.mem_span_singleton_self _⟩
  have hv1_li : LinearIndependent ℝ v1 := by
    rw [linearIndependent_unique_iff]
    intro h
    exact onesVec_ne_zero (congrArg Subtype.val h)
  have hv1_sp : ⊤ ≤ Submodule.span ℝ (Set.range v1) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self ()))
  let b1 : Module.Basis Unit ℝ (Submodule.span ℝ {onesVec}) := Module.Basis.mk hv1_li hv1_sp
  have hcompl : IsCompl (zeroMeanSubspace w) (Submodule.span ℝ {onesVec}) := by
    refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
    · intro x hxW hx1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
      have hm := (mem_zeroMeanSubspace_iff_wMean w (c • onesVec)).mp hxW
      rw [← wMeanCLM_apply, map_smul, wMeanCLM_apply, wMean_onesVec hw_sum, smul_eq_mul,
        mul_one] at hm
      simp [hm]
    · have heq : x = massProj w x + wMean w x • onesVec := by rw [massProj_apply, sub_add_cancel]
      rw [heq]
      exact Submodule.add_mem_sup (massProj_mem_zeroMeanSubspace hw_sum x)
        (Submodule.mem_span_singleton.mpr ⟨wMean w x, rfl⟩)
  (bW.prod b1).map (Submodule.prodEquivOfIsCompl _ _ hcompl)

private theorem eigenBasisWithOnes_inl [Nonempty ι]
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (j : Fin (Fintype.card ι - 1)) :
    eigenBasisWithOnes hw_pos hw_sum hA hv_mem hv_orth (Sum.inl j) = vFull j := by
  simp [eigenBasisWithOnes, Submodule.coe_prodEquivOfIsCompl', zeroMeanOrthonormalBasis_apply]

private theorem eigenBasisWithOnes_inr [Nonempty ι]
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0) :
    eigenBasisWithOnes hw_pos hw_sum hA hv_mem hv_orth (Sum.inr ()) = onesVec := by
  simp [eigenBasisWithOnes, Submodule.coe_prodEquivOfIsCompl']

variable [DecidableEq ι]

/-- Hurwitz stability of `mgisdJacobianU` at an index-`k` saddle configuration. -/
theorem isHurwitzStable_mgisdJacobianU [Nonempty ι] (F : EuclideanSpace ℝ ι → ℝ) {μ : ℝ}
    (hμ : 0 < μ) {k : ℕ} (hk : k ≤ Fintype.card ι - 1) (u₀ : EuclideanSpace ℝ ι)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (hv_eig : ∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j)
    {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv₀_eq : ∀ i : Fin k, v₀ i = vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (hneg : ∀ i : Fin k, lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩ < 0)
    (hpos : ∀ j : Fin (Fintype.card ι - 1), k ≤ j.1 → 0 < lam j) :
    (mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀).IsHurwitzStable := by
  let b := eigenBasisWithOnes hw_pos hw_sum hA hv_mem hv_orth
  let T := (mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀ :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
  let M := LinearMap.toMatrix b b T
  let d : Fin (Fintype.card ι - 1) ⊕ Unit → ℝ :=
    Sum.elim (fun j ↦ if j.1 < k then lam j else -lam j) (fun _ ↦ -μ)
  have hd_neg : ∀ idx, d idx < 0 := fun idx ↦ by
    cases idx with
    | inl j =>
      dsimp only [d, Sum.elim_inl]; split_ifs with hj
      · exact hneg ⟨j.1, hj⟩
      · have hgt := hpos j (not_lt.mp hj); linarith
    | inr _ => dsimp only [d, Sum.elim_inr]; linarith
  have hcol_inl : ∀ j, T (b (Sum.inl j)) = d (Sum.inl j) • b (Sum.inl j) := fun j ↦ by
    rw [eigenBasisWithOnes_inl]; dsimp only [T, d, Sum.elim_inl]; split_ifs with hj
    · exact mgisdJacobianU_apply_of_lt hw_pos hw_sum hA F μ hk u₀ hv_mem hv_orth hv_eig hv₀_eq hj
    · exact mgisdJacobianU_apply_of_ge hw_pos hw_sum hA F μ hk u₀ hv_mem hv_orth hv_eig hv₀_eq
        (not_lt.mp hj)
  have hchar : M.charpoly = ∏ idx, (X - C (d idx)) := by
    let eIdx : (Fin (Fintype.card ι - 1) ⊕ Unit) ≃ Fin (Fintype.card ι - 1 + 1) :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
    let M' := M.reindex eIdx eIdx
    have hupper : M'.IsUpperTriangular := by
      intro a b' hab
      obtain ⟨p, rfl⟩ := eIdx.surjective a
      obtain ⟨q, rfl⟩ := eIdx.surjective b'
      have hpq : eIdx q < eIdx p := hab
      simp only [M', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      cases q with
      | inl j =>
        change (LinearMap.toMatrix b b T) p (Sum.inl j) = 0
        rw [LinearMap.toMatrix_apply, hcol_inl j, map_smul, Finsupp.smul_apply, b.repr_self]
        have hne : p ≠ Sum.inl j := fun h ↦ hpq.ne (congrArg eIdx h.symm)
        simp [hne]
      | inr u =>
        cases p with
        | inl j =>
          exfalso
          have h1 : (eIdx (Sum.inl j)).1 < Fintype.card ι - 1 := j.2
          have h2 : (eIdx (Sum.inr u)).1 = Fintype.card ι - 1 := by
            simp only [eIdx, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          exact not_lt_of_ge (by omega : (eIdx (Sum.inl j)).1 ≤ (eIdx (Sum.inr u)).1) hpq
        | inr u' => exfalso; cases u; cases u'; exact lt_irrefl _ hpq
    rw [← Matrix.charpoly_reindex eIdx, Matrix.charpoly_of_isUpperTriangular M' hupper]
    refine Finset.prod_equiv eIdx.symm (fun _ ↦ by simp) fun a _ ↦ ?_
    obtain ⟨idx, rfl⟩ := eIdx.surjective a
    simp only [Equiv.symm_apply_apply, M, M', Matrix.reindex_apply, Matrix.submatrix_apply,
      LinearMap.toMatrix_apply]
    congr 2
    cases idx with
    | inl j =>
      rw [hcol_inl j, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    | inr u =>
      cases u
      have hv₀_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w := fun i ↦ by
        rw [hv₀_eq i]; exact hv_mem _
      have hwmean0 : wMean w (T (b (Sum.inr ())) + μ • onesVec) = 0 := by
        rw [eigenBasisWithOnes_inr, ← wMeanCLM_apply, map_add]
        change (wMeanCLM w) ((mgisdJacobianU w A hw_pos hw_sum hA F μ v₀ u₀) onesVec) +
          (wMeanCLM w) (μ • onesVec) = 0
        rw [wMeanCLM_mgisdJacobianU_apply hw_pos hw_sum hA F μ hv₀_mem u₀ onesVec,
          map_smul, wMeanCLM_apply, wMean_onesVec hw_sum, smul_eq_mul, mul_one]
        ring
      let bW := zeroMeanOrthonormalBasis hw_pos hw_sum hA hv_mem hv_orth
      let y : zeroMeanSubspace w := ⟨_, (mem_zeroMeanSubspace_iff_wMean w _).mpr hwmean0⟩
      have hrepr := congrArg Subtype.val (bW.sum_repr y).symm
      rw [Submodule.coe_sum] at hrepr
      have hT1 : T (b (Sum.inr ())) =
          ∑ j, bW.repr y j • b (Sum.inl j) + (-μ) • b (Sum.inr ()) := by
        have hsum : (y : EuclideanSpace ℝ ι) = ∑ j, bW.repr y j • b (Sum.inl j) :=
          hrepr.trans <| Finset.sum_congr rfl fun j _ ↦ by
            rw [Submodule.coe_smul_of_tower, zeroMeanOrthonormalBasis_apply,
              eigenBasisWithOnes_inl]
        have hy : (y : EuclideanSpace ℝ ι) = T (b (Sum.inr ())) + μ • b (Sum.inr ()) := by
          dsimp [y]; rw [eigenBasisWithOnes_inr]
        have hsub : T (b (Sum.inr ())) = (y : EuclideanSpace ℝ ι) - μ • b (Sum.inr ()) := by
          rw [hy]; module
        rw [hsub, hsum]; module
      rw [hT1, map_add, Finsupp.add_apply]
      simp [map_sum, map_smul, b.repr_self, d]
  exact isHurwitzStable_of_charpoly_prod_linear
    ((LinearMap.charpoly_toMatrix T b).symm.trans hchar) hd_neg

/-- Hurwitz stability of each diagonal block `mgisdJacobianVDiag ... i` when the tracked
negative eigenvalues are strictly ordered `lam 0 < lam 1 < ... < lam (k-1) < 0`. -/
theorem isHurwitzStable_mgisdJacobianVDiag [Nonempty ι] (F : EuclideanSpace ℝ ι → ℝ)
    {k : ℕ} (hk : k ≤ Fintype.card ι - 1) (u₀ : EuclideanSpace ℝ ι)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (hv_eig : ∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j)
    {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv₀_eq : ∀ i : Fin k, v₀ i = vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (hneg : ∀ i : Fin k, lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩ < 0)
    (hpos : ∀ j : Fin (Fintype.card ι - 1), k ≤ j.1 → 0 < lam j)
    (hmono : ∀ a b : Fin k, a < b →
      lam ⟨a.1, lt_of_lt_of_le a.2 hk⟩ < lam ⟨b.1, lt_of_lt_of_le b.2 hk⟩)
    (i : Fin k) :
    (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i).IsHurwitzStable := by
  let b := eigenBasisWithOnes hw_pos hw_sum hA hv_mem hv_orth
  let T := (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
  let M := LinearMap.toMatrix b b T
  let ik : Fin (Fintype.card ι - 1) := ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  let d : Fin (Fintype.card ι - 1) ⊕ Unit → ℝ :=
    Sum.elim (fun j ↦ if j.1 ≤ i.1 then lam j + lam ik else -lam j + lam ik) (fun _ ↦ lam ik)
  have hd_neg : ∀ idx, d idx < 0 := fun idx ↦ by
    cases idx with
    | inl j =>
      dsimp only [d, Sum.elim_inl]; split_ifs with hj
      · linarith [hneg ⟨j.1, lt_of_le_of_lt hj i.2⟩, hneg i]
      · have hij : i.1 < j.1 := not_le.mp hj
        by_cases hjk : j.1 < k
        · have hlt := hmono i ⟨j.1, hjk⟩ hij; linarith
        · have hgt := hpos j (not_lt.mp hjk); linarith [hneg i]
    | inr _ => dsimp only [d, Sum.elim_inr]; exact hneg i
  have hdiag : M = Matrix.diagonal d := by
    ext p q
    have hcol : T (b q) = d q • b q := by
      cases q with
      | inl j =>
        rw [eigenBasisWithOnes_inl]; dsimp only [T, d, Sum.elim_inl]; split_ifs with hj
        · exact mgisdJacobianVDiag_apply_of_le hw_pos hw_sum hA F u₀ hk hv_mem hv_orth
            hv_eig hv₀_eq i hj
        · exact mgisdJacobianVDiag_apply_of_gt hw_pos hw_sum hA F u₀ hk hv_mem hv_orth
            hv_eig hv₀_eq i (not_le.mp hj)
      | inr u =>
        cases u; rw [eigenBasisWithOnes_inr]
        change (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ i) onesVec = lam ik • onesVec
        rw [mgisdJacobianVDiag_onesVec, hv₀_eq i,
          massProj_apply_of_mem_zeroMeanSubspace (hv_mem ik), hv_eig ik, aInner_smul_right,
          hv_orth ik ik]
        simp only [↓reduceIte, mul_one]
    change (LinearMap.toMatrix b b T) p q = Matrix.diagonal d p q
    rw [LinearMap.toMatrix_apply, hcol, map_smul, Finsupp.smul_apply, b.repr_self,
      Matrix.diagonal_apply]
    by_cases hpq : p = q <;> simp [hpq, mul_comm]
  exact isHurwitzStable_of_charpoly_prod_linear
    (by rw [← LinearMap.charpoly_toMatrix T b]
        change M.charpoly = _; rw [hdiag, Matrix.charpoly_diagonal])
    hd_neg

private theorem exists_extension_aInner_orthonormal_eigenvectors [Nonempty ι]
    {F : EuclideanSpace ℝ ι → ℝ} {u₀ : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F u₀)
    {k : ℕ} {v₀ : Fin k → EuclideanSpace ℝ ι} {mu : Fin k → ℝ}
    (hv_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) = if i = j then 1 else 0)
    (hv_eig : ∀ i : Fin k, aHessian w A F u₀ (v₀ i) = mu i • v₀ i) :
    ∃ (hk : k ≤ Fintype.card ι - 1)
      (vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι)
      (lam : Fin (Fintype.card ι - 1) → ℝ),
      (∀ j, vFull j ∈ zeroMeanSubspace w) ∧
      (∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0) ∧
      (∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j) ∧
      (∀ i : Fin k, vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = v₀ i) ∧
      (∀ i : Fin k, lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = mu i) := by
  let e := aMetricIso w A hw_pos hw_sum hA
  let W₀ := (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ
  let w₀ : Fin k → W₀ := fun i ↦ e ⟨v₀ i, hv_mem i⟩
  have hw₀ : Orthonormal ℝ w₀ := orthonormal_iff_ite.mpr fun i j ↦ by
    dsimp only [w₀]; rw [inner_aMetricIso_apply]; exact hv_orth i j
  have hk : k ≤ Fintype.card ι - 1 := by
    have hle := hw₀.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_orthoWeightSubspace hw_pos] at hle
  let H_W := aHessianModel w A hw_pos hw_sum hA F u₀
  have hH_symm : H_W.IsSymmetric := isSymmetric_aHessianModel w A hw_pos hw_sum hA F u₀ hF
  have hH_w₀ : ∀ i : Fin k, H_W (w₀ i) = mu i • w₀ i := fun i ↦ by
    dsimp only [H_W, w₀]; rw [aHessianModel_apply, e.symm_apply_apply]
    have hsub : aHessianSub w A hA F u₀ ⟨v₀ i, hv_mem i⟩ = mu i • ⟨v₀ i, hv_mem i⟩ := by
      ext r; simpa using congrArg (fun z : EuclideanSpace ℝ ι ↦ z r) (hv_eig i)
    rw [hsub, map_smul]
  let S : Submodule ℝ W₀ := Submodule.span ℝ (Set.range w₀)
  have hS_inv : ∀ x ∈ S, H_W x ∈ S := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h; rw [hH_w₀ i]; exact S.smul_mem (mu i) (Submodule.subset_span ⟨i, rfl⟩)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact S.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact S.smul_mem c ih
  have hSperp_inv : ∀ y ∈ Sᗮ, H_W y ∈ Sᗮ := fun y hy ↦ by
    rw [Submodule.mem_orthogonal] at hy ⊢; intro x hx; rw [← hH_symm x y]; exact hy _ (hS_inv x hx)
  let H_perp : Sᗮ →ₗ[ℝ] Sᗮ := H_W.restrict hSperp_inv
  have hH_perp_symm : H_perp.IsSymmetric := fun x y ↦ hH_symm x.1 y.1
  have hperp_dim : Module.finrank ℝ Sᗮ = Fintype.card ι - 1 - k := by
    have hadd := S.finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card hw₀.linearIndependent, Fintype.card_fin,
      finrank_orthoWeightSubspace hw_pos] at hadd
    omega
  let b_perp := hH_perp_symm.eigenvectorBasis hperp_dim
  let lam_perp := hH_perp_symm.eigenvalues hperp_dim
  let vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι := fun j ↦
    if hj : j.1 < k then v₀ ⟨j.1, hj⟩
    else (e.symm (b_perp ⟨j.1 - k, by omega⟩ : W₀) : EuclideanSpace ℝ ι)
  let lam : Fin (Fintype.card ι - 1) → ℝ := fun j ↦
    if hj : j.1 < k then mu ⟨j.1, hj⟩ else lam_perp ⟨j.1 - k, by omega⟩
  refine ⟨hk, vFull, lam, ?_, ?_, ?_, fun i ↦ by simp [vFull, i.2], fun i ↦ by simp [lam, i.2]⟩
  · intro j; dsimp only [vFull]; split_ifs with hj
    · exact hv_mem ⟨j.1, hj⟩
    · exact (e.symm (b_perp ⟨j.1 - k, by omega⟩ : W₀)).2
  · intro i j; dsimp only [vFull]
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> simp only [hi, hj, ↓reduceDIte]
    · rw [hv_orth]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1, hi⟩ : Fin k) ≠ ⟨j.1, hj⟩ :=
          fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := k)) h))
        simp [hij, hne]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hij, ite_false]
      rw [aInner_coe_symm_left hw_pos hw_sum hA (u := ⟨v₀ ⟨i.1, hi⟩, hv_mem _⟩)]
      exact (Submodule.mem_orthogonal S _).mp (b_perp ⟨j.1 - k, by omega⟩).2 (w₀ ⟨i.1, hi⟩)
        (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
    · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp only [hij, ite_false, aInner_comm]
      rw [aInner_coe_symm_left hw_pos hw_sum hA (u := ⟨v₀ ⟨j.1, hj⟩, hv_mem _⟩)]
      exact (Submodule.mem_orthogonal S _).mp (b_perp ⟨i.1 - k, by omega⟩).2 (w₀ ⟨j.1, hj⟩)
        (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
    · rw [aInner_coe_symm_left hw_pos hw_sum hA
          (u := e.symm (b_perp ⟨i.1 - k, by omega⟩ : W₀)), e.apply_symm_apply]
      change ⟪b_perp ⟨i.1 - k, by omega⟩, b_perp ⟨j.1 - k, by omega⟩⟫_ℝ = if i = j then 1 else 0
      rw [(orthonormal_iff_ite.mp b_perp.orthonormal)
        ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1 - k, by omega⟩ : Fin (Fintype.card ι - 1 - k)) ≠ ⟨j.1 - k, by omega⟩ :=
          fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hij, hne]
  · intro j; dsimp only [vFull, lam]; split_ifs with hj
    · exact hv_eig ⟨j.1, hj⟩
    · have hval : H_W (b_perp ⟨j.1 - k, by omega⟩ : W₀) =
          lam_perp ⟨j.1 - k, by omega⟩ • (b_perp ⟨j.1 - k, by omega⟩ : W₀) :=
        congrArg Subtype.val (hH_perp_symm.apply_eigenvectorBasis hperp_dim ⟨j.1 - k, by omega⟩)
      have h1 := congrArg (fun z ↦ (e.symm z : EuclideanSpace ℝ ι)) hval
      dsimp only [H_W] at h1
      rwa [aHessianModel_apply, e.symm_apply_apply, coe_aHessianSub_apply,
        map_smul, Submodule.coe_smul] at h1

end BlockHurwitzStability

/-! ### Theorem 4: Equivalence between linear stability and index-`k` saddle points -/

section TheoremFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(u*, v*)` is a linearly stable steady state of Modified CGiSD (Eq. (15)) when the vector
field vanishes at `(u*, v*)` and its Fréchet Jacobian `mgisdJacobian` is Hurwitz stable. -/
def IsLinearlyStableSteadyStateMGISD (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (μ m₀ : ℝ) (k : ℕ) (u₀ : EuclideanSpace ℝ ι)
    (v₀ : Fin k → EuclideanSpace ℝ ι) : Prop :=
  mgisdField w A hw_pos hw_sum hA F μ m₀ k (u₀, v₀) = 0 ∧
    (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀).IsHurwitzStable

theorem isLinearlyStableSteadyStateMGISD_iff_and (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (μ m₀ : ℝ) (k : ℕ) (u₀ : EuclideanSpace ℝ ι)
    (v₀ : Fin k → EuclideanSpace ℝ ι) :
    IsLinearlyStableSteadyStateMGISD w A hw_pos hw_sum hA F μ m₀ k u₀ v₀ ↔
      mgisdField w A hw_pos hw_sum hA F μ m₀ k (u₀, v₀) = 0 ∧
        (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀).IsHurwitzStable :=
  @Iff.rfl (IsLinearlyStableSteadyStateMGISD w A hw_pos hw_sum hA F μ m₀ k u₀ v₀)

private theorem wMean_eq_of_mgisdUField_eq_zero {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {F : EuclideanSpace ℝ ι → ℝ} {μ m₀ : ℝ} (hμ : 0 < μ) {k : ℕ}
    {u₀ : EuclideanSpace ℝ ι} {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w)
    (hu_zero : mgisdUField w A hw_pos hw_sum hA F μ m₀ u₀ v₀ = 0) :
    wMean w u₀ = m₀ := by
  have hmean := congrArg (wMeanCLM w) hu_zero
  rw [wMeanCLM_apply, wMean_mgisdUField hw_pos hw_sum hA F μ m₀ u₀ hv_mem, map_zero,
    neg_mul, neg_eq_zero, mul_eq_zero] at hmean
  exact sub_eq_zero.mp (hmean.resolve_left hμ.ne')

/-- **Theorem 4 (`cas-sc-template.tex:493-501`), `(B) → (A)` and Poincaré–Lyapunov nonlinear
local exponential stability**: if `u₀` is an index-`k` saddle point with `wMean w u₀ = m₀`,
`0 < μ`, `F` is `C³` at `u₀`, and `v₀` tracks the `k` strictly ordered negative eigenvectors of
`aHessian w A F u₀`, then `(u₀, v₀)` is a linearly stable steady state of Modified CGiSD and
enjoys uniform local exponential decay for nearby trajectories. -/
theorem isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint [Nonempty ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) {F : EuclideanSpace ℝ ι → ℝ}
    {μ m₀ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : k ≤ Fintype.card ι - 1)
    {u₀ : EuclideanSpace ℝ ι} (hm₀ : wMean w u₀ = m₀) (hF : ContDiffAt ℝ 3 F u₀)
    (hsaddle : IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u₀)
    {vFull : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι}
    {lam : Fin (Fintype.card ι - 1) → ℝ} (hv_mem : ∀ j, vFull j ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j, aInner w A hw_pos hw_sum hA (vFull i) (vFull j) = if i = j then 1 else 0)
    (hv_eig : ∀ j, aHessian w A F u₀ (vFull j) = lam j • vFull j)
    (hneg : ∀ i : Fin k, lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩ < 0)
    (hpos : ∀ j : Fin (Fintype.card ι - 1), k ≤ j.1 → 0 < lam j)
    (hmono : ∀ a b : Fin k, a < b →
      lam ⟨a.1, lt_of_lt_of_le a.2 hk⟩ < lam ⟨b.1, lt_of_lt_of_le b.2 hk⟩)
    {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv₀_eq : ∀ i : Fin k, v₀ i = vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩) :
    IsLinearlyStableSteadyStateMGISD w A hw_pos hw_sum hA F μ m₀ k u₀ v₀ ∧
      ∀ r > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ p : ℝ → EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι),
          ContinuousOn p (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt p (mgisdField w A hw_pos hw_sum hA F μ m₀ k (p t)) (Set.Ici 0) t) →
          ‖p 0 - (u₀, v₀)‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖p t - (u₀, v₀)‖ < r ∧
            ‖p t - (u₀, v₀)‖ ≤ K * Real.exp (-α * t) * ‖p 0 - (u₀, v₀)‖ := by
  have hzero : mgisdField w A hw_pos hw_sum hA F μ m₀ k (u₀, v₀) = 0 := by
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · rw [mgisdField_apply, mgisdUField_apply, cgisdUField_def, hsaddle.aGrad_eq_zero,
        map_zero, neg_zero, hm₀, sub_self, zero_smul, smul_zero, sub_zero]
      rfl
    · let ik : Fin (Fintype.card ι - 1) := ⟨i.1, lt_of_lt_of_le i.2 hk⟩
      have hvi : aHessian w A F u₀ (massProj w (v₀ i)) = lam ik • vFull ik := by
        rw [hv₀_eq i, massProj_apply_of_mem_zeroMeanSubspace (hv_mem ik), hv_eig ik]
      rw [mgisdField_apply]
      change cgisdVField w A hw_pos hw_sum hA F u₀ v₀ i = 0
      rw [cgisdVField_apply, cgisdVecProj_apply, hvi, hv₀_eq i,
        aInner_smul_right, hv_orth ik ik]
      have hsum0 : ∑ j ∈ Finset.Iio i,
          aInner w A hw_pos hw_sum hA (v₀ j) (lam ik • vFull ik) • v₀ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hv₀_eq j, aInner_smul_right, hv_orth]
          have hne : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin (Fintype.card ι - 1)) ≠ ik := fun h ↦ by
            have h1 := congrArg Fin.val h; have h2 := Finset.mem_Iio.mp hj; dsimp [ik] at *; omega
          simp [hne]
      rw [hsum0, smul_zero, sub_zero]
      simp only [↓reduceIte, mul_one]
      dsimp [ik]
      exact neg_eq_zero.mpr
        (sub_self (lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩ • vFull ⟨i.1, lt_of_lt_of_le i.2 hk⟩))
  have hjac : (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀).IsHurwitzStable := by
    rw [isHurwitzStable_mgisdJacobian_iff_of_aGrad_eq_zero hw_pos hw_sum hA F μ k
      hsaddle.aGrad_eq_zero v₀]
    exact ⟨isHurwitzStable_mgisdJacobianU hw_pos hw_sum hA F hμ hk u₀ hv_mem hv_orth hv_eig
        hv₀_eq hneg hpos,
      fun i ↦ isHurwitzStable_mgisdJacobianVDiag hw_pos hw_sum hA F hk u₀ hv_mem hv_orth hv_eig
        hv₀_eq hneg hpos hmono i⟩
  exact ⟨⟨hzero, hjac⟩, fun r hr ↦ ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    hzero (hasFDerivAt_mgisdField hw_pos hw_sum hA μ m₀ k hF v₀) hjac⟩

/-- Quotient-map spectral bound: applying `wMeanCLM w` to the `v`-components of `mgisdJacobian`
projects onto a lower-triangular operator on `Fin k → ℝ` with diagonal entries
`mu i = ⟨v₀ i, ∇²_A F(u₀) v₀ i⟩_A`, so Hurwitz stability of `mgisdJacobian` forces `mu i < 0`
without assuming `aInner`-orthonormality of `v₀` or `aGrad w A F u₀ = 0`. -/
private theorem mu_neg_of_isHurwitzStable_mgisdJacobian {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {F : EuclideanSpace ℝ ι → ℝ} {μ : ℝ} {k : ℕ} {u₀ : EuclideanSpace ℝ ι}
    {v₀ : Fin k → EuclideanSpace ℝ ι} (hv_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w)
    (hjac : (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀).IsHurwitzStable)
    (i : Fin k) :
    aInner w A hw_pos hw_sum hA (v₀ i) (aHessian w A F u₀ (v₀ i)) < 0 := by
  let E := EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)
  let J : E →ₗ[ℝ] E := (mgisdJacobian w A hw_pos hw_sum hA F μ k u₀ v₀ : E →ₗ[ℝ] E)
  let mu : Fin k → ℝ := fun r ↦ aInner w A hw_pos hw_sum hA (v₀ r) (aHessian w A F u₀ (v₀ r))
  let cOff : Fin k → Fin k → ℝ :=
    fun r j ↦ 2 * aInner w A hw_pos hw_sum hA (v₀ j) (aHessian w A F u₀ (v₀ r))
  have hcg_zero : ∀ (r : Fin k) {y : EuclideanSpace ℝ ι}, y ∈ zeroMeanSubspace w →
      wMean w (cgisdVecProj w A hw_pos hw_sum hA v₀ r y) = 0 := by
    intro r y hy
    rw [← mem_zeroMeanSubspace_iff_wMean, cgisdVecProj_apply]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hy (Submodule.smul_mem _ _ (hv_mem r)))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (hv_mem j)))
  let Φ : E →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun p r ↦ wMean w (p.2 r)
      map_add' := fun p q ↦ funext fun r ↦ by
        simp only [Pi.add_apply, ← wMeanCLM_apply]
        exact map_add (wMeanCLM w) (p.2 r) (q.2 r)
      map_smul' := fun c p ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← wMeanCLM_apply]
        exact map_smul (wMeanCLM w) c (p.2 r) }
  let Ψ : (Fin k → ℝ) →ₗ[ℝ] E :=
    { toFun := fun z ↦ (0, fun r ↦ z r • onesVec)
      map_add' := fun x y ↦ Prod.ext (add_zero 0).symm
        (funext fun r ↦ add_smul (x r) (y r) onesVec)
      map_smul' := fun c x ↦ Prod.ext (smul_zero c).symm
        (funext fun r ↦ (smul_smul c (x r) onesVec).symm) }
  have hΦΨ : ∀ z : Fin k → ℝ, Φ (Ψ z) = z := fun z ↦ funext fun r ↦ by
    simp only [Φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk, ← wMeanCLM_apply]
    rw [map_smul, wMeanCLM_apply, wMean_onesVec hw_sum, smul_eq_mul, mul_one]
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun z r ↦ mu r * z r + ∑ j ∈ Finset.Iio r, cOff r j * z j
      map_add' := fun x y ↦ funext fun r ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        rw [show mu r * (c * x r) = c * (mu r * x r) by ring]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hΦJ : ∀ p : E, Φ (J p) = L (Φ p) := by
    rintro ⟨δu, δv⟩
    ext r
    dsimp only [Φ, L, J, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← wMeanCLM_apply, ContinuousLinearMap.coe_coe, mgisdJacobian_apply]
    dsimp only
    rw [map_add, map_add, map_sum]
    have hvu : wMeanCLM w (mgisdJacobianVU w A hw_pos hw_sum hA F v₀ u₀ r δu) = 0 := by
      rw [mgisdJacobianVU_apply, map_neg, wMeanCLM_apply,
        hcg_zero r (hA.apply_mem_zeroMeanSubspace _), neg_zero]
    have hvdiag : wMeanCLM w (mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ r (δv r)) =
        mu r * wMean w (δv r) := by
      rw [mgisdJacobianVDiag_apply, map_add, map_add, map_neg, wMeanCLM_apply,
        hcg_zero r (aHessian_mem_zeroMeanSubspace hA F u₀ _), neg_zero, zero_add,
        map_smul, map_smul, wMeanCLM_apply, wMeanCLM_apply,
        (mem_zeroMeanSubspace_iff_wMean w _).mp (hv_mem r),
        massProj_apply_of_mem_zeroMeanSubspace (hv_mem r)]
      simp only [smul_eq_mul, mul_zero, add_zero]
      rfl
    have hvoff : ∑ j ∈ Finset.Iio r,
        wMeanCLM w (mgisdJacobianVOff w A hw_pos hw_sum hA F u₀ v₀ r j (δv j)) =
        ∑ j ∈ Finset.Iio r, cOff r j * wMean w (δv j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mgisdJacobianVOff_apply_of_lt (hj := Finset.mem_Iio.mp hj),
        map_smul, map_add, map_smul, map_smul, wMeanCLM_apply, wMeanCLM_apply,
        (mem_zeroMeanSubspace_iff_wMean w _).mp (hv_mem j),
        massProj_apply_of_mem_zeroMeanSubspace (hv_mem r)]
      simp only [smul_eq_mul, mul_zero, zero_add]
      dsimp only [cOff]; ring
    rw [hvu, zero_add, hvdiag, hvoff]
  let K := LinearMap.ker Φ
  let e : E ≃ₗ[ℝ] ((Fin k → ℝ) × K) :=
    { toFun := fun x ↦ (Φ x, ⟨x - Ψ (Φ x), by
        rw [LinearMap.mem_ker, map_sub, hΦΨ, sub_self]⟩)
      invFun := fun p ↦ Ψ p.1 + p.2.1
      map_add' := fun x y ↦ Prod.ext (map_add Φ x y) (Subtype.ext (by
        simp only [Prod.snd_add, Submodule.coe_add, map_add]; module))
      map_smul' := fun c x ↦ Prod.ext (map_smul Φ c x) (Subtype.ext (by
        simp only [Prod.smul_snd, SetLike.val_smul, map_smul, RingHom.id_apply]; module))
      left_inv := fun x ↦ by simp
      right_inv := fun ⟨z, y, hy⟩ ↦ Prod.ext
        (by simp [map_add, hΦΨ, LinearMap.mem_ker.mp hy])
        (Subtype.ext (by simp [map_add, hΦΨ, LinearMap.mem_ker.mp hy])) }
  let J_K : K →ₗ[ℝ] K :=
    J.restrict fun x hx ↦ by rw [LinearMap.mem_ker, hΦJ, LinearMap.mem_ker.mp hx, map_zero]
  let B : (Fin k → ℝ) →ₗ[ℝ] K :=
    { toFun := fun z ↦ ⟨J (Ψ z) - Ψ (L z), by
        rw [LinearMap.mem_ker, map_sub, hΦJ, hΦΨ, hΦΨ, sub_self]⟩
      map_add' := fun x y ↦ Subtype.ext (by simp only [map_add, Submodule.coe_add]; module)
      map_smul' := fun c x ↦ Subtype.ext (by
        simp only [map_smul, SetLike.val_smul, RingHom.id_apply]; module) }
  have he_conj : ∀ z y, e.conj J (z, y) = (L z, B z + J_K y) := fun z y ↦ by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change Φ (J (Ψ z + y.1)) = L z
      rw [hΦJ, map_add Φ, hΦΨ, LinearMap.mem_ker.mp y.2, add_zero]
    · change (J (Ψ z + y.1) - Ψ (Φ (J (Ψ z + y.1)))) = (J (Ψ z) - Ψ (L z)) + J y.1
      rw [hΦJ, map_add Φ, hΦΨ, LinearMap.mem_ker.mp y.2, add_zero, map_add J]
      module
  let bV := Pi.basisFun ℝ (Fin k)
  let bK := Module.finBasis ℝ K
  let bVK := bV.prod bK
  let ML := LinearMap.toMatrix bV bV L
  let MK := LinearMap.toMatrix bK bK J_K
  let MB := LinearMap.toMatrix bV bK B
  have hblocks : LinearMap.toMatrix bVK bVK (e.conj J) = Matrix.fromBlocks ML 0 MB MK := by
    ext p q
    cases q with
    | inl s =>
      rw [LinearMap.toMatrix_apply]
      have hcol : e.conj J (bVK (Sum.inl s)) = (L (bV s), B (bV s)) := by
        simpa [bVK] using he_conj (bV s) 0
      rw [hcol]
      cases p <;> simp [bVK, ML, MB, Matrix.fromBlocks, LinearMap.toMatrix_apply]
    | inr s =>
      rw [LinearMap.toMatrix_apply]
      have hcol : e.conj J (bVK (Sum.inr s)) = (0, J_K (bK s)) := by
        simpa [bVK] using he_conj 0 (bK s)
      rw [hcol]
      cases p <;> simp [bVK, MK, Matrix.fromBlocks, LinearMap.toMatrix_apply]
  have hML_upper : MLᵀ.IsUpperTriangular := by
    intro r s hrs
    change ML s r = 0
    dsimp only [ML]
    rw [LinearMap.toMatrix_apply]
    simp only [bV, Pi.basisFun_repr, Pi.basisFun_apply]
    change L (Pi.single (M := fun _ ↦ ℝ) r (1 : ℝ)) s = 0
    have hrs_ne : s ≠ r := hrs.ne
    have hsum0 : ∑ j ∈ Finset.Iio s, cOff s j * (Pi.single (M := fun _ ↦ ℝ) r (1 : ℝ)) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjr : j ≠ r := ((Finset.mem_Iio.mp hj).trans hrs).ne
        rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hjr, mul_zero]
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hrs_ne, mul_zero, zero_add, hsum0]
  have hML_diag : ∀ r : Fin k, MLᵀ r r = mu r := fun r ↦ by
    change ML r r = mu r
    dsimp only [ML]
    rw [LinearMap.toMatrix_apply]
    simp only [bV, Pi.basisFun_repr, Pi.basisFun_apply]
    change L (Pi.single (M := fun _ ↦ ℝ) r (1 : ℝ)) r = mu r
    have hsum0 : ∑ j ∈ Finset.Iio r, cOff r j * (Pi.single (M := fun _ ↦ ℝ) r (1 : ℝ)) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (Finset.mem_Iio.mp hj).ne, mul_zero]
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_same (M := fun _ ↦ ℝ), mul_one, hsum0, add_zero]
  have hJ_charpoly : J.charpoly = (∏ r : Fin k, (X - C (mu r))) * MK.charpoly := by
    rw [← e.charpoly_conj J, ← LinearMap.charpoly_toMatrix (e.conj J) bVK, hblocks,
      Matrix.charpoly_fromBlocks_zero₁₂, ← Matrix.charpoly_transpose ML,
      Matrix.charpoly_of_isUpperTriangular MLᵀ hML_upper]
    congr 1
    exact Finset.prod_congr rfl fun r _ ↦ by rw [hML_diag r]
  have hroot : Polynomial.aeval (Complex.ofReal (mu i)) J.charpoly = 0 := by
    rw [hJ_charpoly, map_mul, map_prod]
    have hprod0 : ∏ r : Fin k,
        Polynomial.aeval (Complex.ofReal (mu i)) (X - C (mu r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hprod0, zero_mul]
  have hre := (ContinuousLinearMap.isHurwitzStable_iff.mp hjac) (Complex.ofReal (mu i)) hroot
  change (Complex.ofReal (mu i)).re < 0 at hre
  rwa [Complex.ofReal_re] at hre

/-- **Theorem 4 (`cas-sc-template.tex:493-501`), `(A) → (B)`**: if `(u₀, v₀)` is a linearly
stable steady state of Modified CGiSD with `0 < μ`, `F` `C³` at `u₀`, and
`v₀ i ∈ zeroMeanSubspace w` of unit `aInner`-norm, then `wMean w u₀ = m₀`, `u₀` is an index-`k`
saddle point of `F`, `v₀` is `aInner`-orthonormal, and the vectors `v₀ i` are eigenvectors of
`aHessian w A F u₀` with strictly ordered negative eigenvalues `mu 0 < ... < mu (k-1) < 0`. -/
theorem isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) {F : EuclideanSpace ℝ ι → ℝ}
    {μ m₀ : ℝ} (hμ : 0 < μ) {k : ℕ} {u₀ : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 3 F u₀) {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w)
    (hv_norm : ∀ i : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (v₀ i) = 1)
    (hstab : IsLinearlyStableSteadyStateMGISD w A hw_pos hw_sum hA F μ m₀ k u₀ v₀) :
    wMean w u₀ = m₀ ∧
      IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u₀ ∧
      (∀ i j : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) = if i = j then 1 else 0) ∧
      ∃ mu : Fin k → ℝ,
        (∀ i : Fin k, aHessian w A F u₀ (v₀ i) = mu i • v₀ i) ∧
        (∀ i : Fin k, mu i < 0) ∧ StrictMono mu := by
  obtain ⟨hzero, hjac⟩ := hstab
  have hF2 : ContDiffAt ℝ 2 F u₀ := hF.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hu_zero : mgisdUField w A hw_pos hw_sum hA F μ m₀ u₀ v₀ = 0 := by
    simpa [mgisdField_apply] using congrArg Prod.fst hzero
  have hm₀ := wMean_eq_of_mgisdUField_eq_zero hw_pos hw_sum hA hμ hv_mem hu_zero
  have hv_zero : ∀ i : Fin k, cgisdVField w A hw_pos hw_sum hA F u₀ v₀ i = 0 := fun i ↦ by
    simpa [mgisdField_apply] using congrFun (congrArg Prod.snd hzero) i
  have hv₀_ne : ∀ i : Fin k, v₀ i ≠ 0 := fun i h0 ↦ by have hn := hv_norm i; simp [h0] at hn
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hk0 : k = 0 := by
      by_contra hkpos
      exact hv₀_ne ⟨0, Nat.pos_of_ne_zero hkpos⟩ (PiLp.ext fun x ↦ hemp.elim x)
    subst hk0
    have hgrad : aGrad w A F u₀ = 0 := by
      have hcg : cgisdUField w A hw_pos hw_sum hA F u₀ v₀ = 0 := by
        rw [mgisdUField_apply, hm₀, sub_self, zero_smul, smul_zero, sub_zero] at hu_zero
        exact hu_zero
      simpa [cgisdUField_apply] using hcg
    have hsaddle : IsIndexKSaddlePoint w A hw_pos hw_sum hA F 0 u₀ := by
      rw [isIndexKSaddlePoint_iff]
      refine ⟨hF2, hgrad,
        ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩, ?_⟩
      have hfr : Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ = 0 :=
        Module.finrank_zero_of_subsingleton
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x _ ↦ by
        have hx2 := x.2; omega)
    exact ⟨hm₀, hsaddle, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun a ↦ Fin.elim0 a⟩
  · let mu : Fin k → ℝ := fun i ↦ aInner w A hw_pos hw_sum hA (v₀ i) (aHessian w A F u₀ (v₀ i))
    have hmu_neg : ∀ i : Fin k, mu i < 0 := fun i ↦
      mu_neg_of_isHurwitzStable_mgisdJacobian hw_pos hw_sum hA hv_mem hjac i
    have hind : ∀ m : ℕ, ∀ (hm : m < k),
        aHessian w A F u₀ (v₀ ⟨m, hm⟩) = mu ⟨m, hm⟩ • v₀ ⟨m, hm⟩ ∧
        (∀ (l : ℕ) (hl : l < m),
          aInner w A hw_pos hw_sum hA (v₀ ⟨l, lt_trans hl hm⟩) (v₀ ⟨m, hm⟩) = 0) := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        let i : Fin k := ⟨m, hm⟩
        have hvi_eq : aHessian w A F u₀ (v₀ i) =
            mu i • v₀ i + (2 : ℝ) • ∑ j ∈ Finset.Iio i,
              aInner w A hw_pos hw_sum hA (v₀ j) (aHessian w A F u₀ (v₀ i)) • v₀ j := by
          have h0 := hv_zero i
          rw [cgisdVField_apply, neg_eq_zero, cgisdVecProj_apply,
            massProj_apply_of_mem_zeroMeanSubspace (hv_mem i), sub_sub, sub_eq_zero] at h0
          exact h0
        have horth_lt : ∀ (l : ℕ) (hl : l < m),
            aInner w A hw_pos hw_sum hA (v₀ ⟨l, lt_trans hl hm⟩) (v₀ i) = 0 := by
          intro l hl
          let r : Fin k := ⟨l, lt_trans hl hm⟩
          obtain ⟨hr_eig, _⟩ := ih l hl (lt_trans hl hm)
          have hlhs : aInner w A hw_pos hw_sum hA (v₀ r) (aHessian w A F u₀ (v₀ i)) =
              mu r * aInner w A hw_pos hw_sum hA (v₀ r) (v₀ i) := by
            rw [← aInner_aHessian_symm hw_pos hw_sum hA hF2 (hv_mem r) (hv_mem i), hr_eig,
              aInner_smul_left]
          have horth_prev : ∀ j : Fin k, j.1 < m → j.1 ≠ l →
              aInner w A hw_pos hw_sum hA (v₀ j) (v₀ r) = 0 := fun j hj hjne ↦ by
            rcases lt_trichotomy j.1 l with hjl | hjl | hlj
            · simpa [Fin.eta] using (ih l hl (lt_trans hl hm)).2 j.1 hjl
            · exact absurd hjl hjne
            · rw [aInner_comm]; simpa [Fin.eta] using (ih j.1 hj (lt_trans hj hm)).2 l hlj
          have hpair : (mu r + mu i) * aInner w A hw_pos hw_sum hA (v₀ r) (v₀ i) = 0 := by
            have haInner_sum_right : ∀ (s : Finset (Fin k)) (x : EuclideanSpace ℝ ι)
                (f : Fin k → EuclideanSpace ℝ ι),
                aInner w A hw_pos hw_sum hA x (∑ a ∈ s, f a) =
                  ∑ a ∈ s, aInner w A hw_pos hw_sum hA x (f a) := by
              intro s x f; classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih => simp [Finset.sum_insert ha, aInner_add_right, ih]
            have h1 := congrArg (aInner w A hw_pos hw_sum hA (v₀ r)) hvi_eq
            have hri : r < i := hl
            have hsum_scal : ∑ j ∈ Finset.Iio i,
                aInner w A hw_pos hw_sum hA (v₀ j) (aHessian w A F u₀ (v₀ i)) *
                  aInner w A hw_pos hw_sum hA (v₀ r) (v₀ j) =
                aInner w A hw_pos hw_sum hA (v₀ r) (aHessian w A F u₀ (v₀ i)) := by
              have hite : ∀ j ∈ Finset.Iio i,
                  aInner w A hw_pos hw_sum hA (v₀ j) (aHessian w A F u₀ (v₀ i)) *
                    aInner w A hw_pos hw_sum hA (v₀ r) (v₀ j) =
                  if j = r then aInner w A hw_pos hw_sum hA (v₀ r) (aHessian w A F u₀ (v₀ i))
                  else 0 := fun j hj ↦ by
                by_cases hjr : j = r
                · subst hjr; simp [hv_norm r]
                · have hj_i : j < i := Finset.mem_Iio.mp hj
                  simp [hjr, aInner_comm, horth_prev j hj_i fun h ↦ hjr (Fin.ext h)]
              rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
              simp only [Finset.mem_Iio, hri, ↓reduceIte]
            rw [hlhs, aInner_add_right, aInner_smul_right, aInner_smul_right,
              haInner_sum_right (Finset.Iio i)] at h1
            simp only [aInner_smul_right] at h1
            rw [hsum_scal, hlhs] at h1
            linarith
          have hsum_ne : mu r + mu i ≠ 0 := (add_neg (hmu_neg r) (hmu_neg i)).ne
          exact (mul_eq_zero.mp hpair).resolve_left hsum_ne
        have heig_i : aHessian w A F u₀ (v₀ i) = mu i • v₀ i := by
          have hsum0 : ∑ j ∈ Finset.Iio i,
              aInner w A hw_pos hw_sum hA (v₀ j) (aHessian w A F u₀ (v₀ i)) • v₀ j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj_i : j < i := Finset.mem_Iio.mp hj
              have hj_lt : j.1 < m := hj_i
              obtain ⟨hj_eig, _⟩ := ih j.1 hj_lt (lt_trans hj_lt hm)
              have h0 := horth_lt j.1 hj_lt
              simp only [Fin.eta] at hj_eig h0
              rw [← aInner_aHessian_symm hw_pos hw_sum hA hF2 (hv_mem j) (hv_mem i), hj_eig,
                aInner_smul_left, h0, mul_zero, zero_smul]
          rwa [hsum0, smul_zero, add_zero] at hvi_eq
        exact ⟨heig_i, horth_lt⟩
    have hv_orth : ∀ i j : Fin k,
        aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) = if i = j then 1 else 0 := by
      intro i j
      rcases lt_trichotomy i.1 j.1 with hij | hij | hji
      · have hne : i ≠ j := fun h ↦ hij.ne (congrArg Fin.val h)
        simp only [hne, ite_false]; simpa [Fin.eta] using (hind j.1 j.2).2 i.1 hij
      · have heq : i = j := Fin.ext hij; subst heq; simp [hv_norm i]
      · have hne : i ≠ j := fun h ↦ hji.ne' (congrArg Fin.val h)
        simp only [hne, ite_false]; rw [aInner_comm]
        simpa [Fin.eta] using (hind i.1 i.2).2 j.1 hji
    have hv_eig : ∀ i : Fin k, aHessian w A F u₀ (v₀ i) = mu i • v₀ i := fun i ↦ by
      simpa [Fin.eta] using (hind i.1 i.2).1
    have hgrad : aGrad w A F u₀ = 0 := by
      have hcg : cgisdUField w A hw_pos hw_sum hA F u₀ v₀ = 0 := by
        rw [mgisdUField_apply, hm₀, sub_self, zero_smul, smul_zero, sub_zero] at hu_zero
        exact hu_zero
      rw [cgisdUField_def, neg_eq_zero] at hcg
      have hsq := congrArg
        (fun T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ T (aGrad w A F u₀))
        (cgisdReflection_sq hw_pos hw_sum hA hv_orth)
      change cgisdReflection w A hw_pos hw_sum hA v₀
        (cgisdReflection w A hw_pos hw_sum hA v₀ (aGrad w A F u₀)) = aGrad w A F u₀ at hsq
      rw [hcg, map_zero] at hsq
      exact hsq.symm
    obtain ⟨hjacU, hjacV⟩ :=
      (isHurwitzStable_mgisdJacobian_iff_of_aGrad_eq_zero hw_pos hw_sum hA F μ k hgrad v₀).mp hjac
    have hmu_mono : StrictMono mu := by
      intro a b hab
      by_contra hge; push Not at hge
      have hsum_zero : ∑ j ∈ Finset.Iio a,
          aInner w A hw_pos hw_sum hA (v₀ j) (mu b • v₀ b) • v₀ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [aInner_smul_right, hv_orth]
          have hne : j ≠ b := ((Finset.mem_Iio.mp hj).trans hab).ne
          simp [hne]
      have hJ_a_vb : mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ a (v₀ b) =
          (-mu b + mu a) • v₀ b := by
        rw [mgisdJacobianVDiag_apply, massProj_apply_of_mem_zeroMeanSubspace (hv_mem b),
          massProj_apply_of_mem_zeroMeanSubspace (hv_mem a), hv_eig b, hv_eig a,
          cgisdVecProj_apply, aInner_smul_right, hv_orth a b, aInner_smul_right, hv_orth a a,
          aInner_smul_right, hv_orth b a, hsum_zero]
        simp [hab.ne, hab.ne']; module
      exact not_isHurwitzStable_of_exists_nonneg_eigenvalue (hv₀_ne b) hJ_a_vb (by linarith)
        (hjacV a)
    obtain ⟨hk, vFull, lam, hFull_mem, hFull_orth, hFull_eig, hv₀_eq, hlam_eq⟩ :=
      exists_extension_aInner_orthonormal_eigenvectors hw_pos hw_sum hA hF2 hv_mem hv_orth hv_eig
    have hpos_ge : ∀ j : Fin (Fintype.card ι - 1), k ≤ j.1 → 0 < lam j := fun j hj ↦ by
      by_contra hle; push Not at hle
      have hFull_ne : vFull j ≠ 0 := fun h0 ↦ by have h1 := hFull_orth j j; simp [h0] at h1
      exact not_isHurwitzStable_of_exists_nonneg_eigenvalue hFull_ne
        (mgisdJacobianU_apply_of_ge hw_pos hw_sum hA F μ hk u₀ hFull_mem hFull_orth hFull_eig
          (fun i ↦ (hv₀_eq i).symm) hj) (by linarith) hjacU
    have hlam_nz : ∀ j : Fin (Fintype.card ι - 1), lam j ≠ 0 := fun j ↦ by
      by_cases hj : j.1 < k
      · rw [show j = ⟨j.1, lt_of_lt_of_le hj hk⟩ from Fin.ext rfl, hlam_eq ⟨j.1, hj⟩]
        exact (hmu_neg ⟨j.1, hj⟩).ne
      · exact (hpos_ge j (not_lt.mp hj)).ne'
    have hfilter : Finset.filter (fun j : Fin (Fintype.card ι - 1) ↦ lam j < 0) Finset.univ =
        Finset.univ.image (fun i : Fin k ↦ (⟨i.1, lt_of_lt_of_le i.2 hk⟩ :
          Fin (Fintype.card ι - 1))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hlt ↦ if hj : j.1 < k then ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
          else by linarith [hpos_ge j (not_lt.mp hj)],
        fun ⟨i, hi⟩ ↦ by subst hi; rw [hlam_eq i]; exact hmu_neg i⟩
    have hcard_neg : #{j : Fin (Fintype.card ι - 1) | lam j < 0} = k := by
      rw [hfilter, Finset.card_image_of_injective Finset.univ
          (f := fun i : Fin k ↦ (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (Fintype.card ι - 1)))
          (fun a b h ↦ Fin.ext (congrArg (Fin.val (n := Fintype.card ι - 1)) h)),
        Finset.card_fin]
    have hsaddle : IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u₀ :=
      (isIndexKSaddlePoint_iff_eigenbasis hw_pos hw_sum hA F k u₀ hFull_mem hFull_orth
        hFull_eig).mpr ⟨hF2, hgrad, hlam_nz, hcard_neg⟩
    exact ⟨hm₀, hsaddle, hv_orth, mu, hv_eig, hmu_neg, hmu_mono⟩

/-- Convenience corollary of `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD` when `v₀` is
already supplied as `aInner`-orthonormal in `zeroMeanSubspace w`. -/
theorem isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD_of_orthonormal {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) {F : EuclideanSpace ℝ ι → ℝ}
    {μ m₀ : ℝ} (hμ : 0 < μ) {k : ℕ} {u₀ : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 3 F u₀) {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) = if i = j then 1 else 0)
    (hstab : IsLinearlyStableSteadyStateMGISD w A hw_pos hw_sum hA F μ m₀ k u₀ v₀) :
    wMean w u₀ = m₀ ∧
      IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u₀ ∧
      ∃ mu : Fin k → ℝ,
        (∀ i : Fin k, aHessian w A F u₀ (v₀ i) = mu i • v₀ i) ∧
        (∀ i : Fin k, mu i < 0) ∧ StrictMono mu := by
  obtain ⟨hm₀, hsaddle, _, mu, hv_eig, hmu_neg, hmu_mono⟩ :=
    isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD hw_pos hw_sum hA hμ hF hv_mem
      (fun i ↦ by simpa using hv_orth i i) hstab
  exact ⟨hm₀, hsaddle, mu, hv_eig, hmu_neg, hmu_mono⟩

/-- **Theorem 4 (`cas-sc-template.tex:493-501`)**: for unit `aInner`-norm vectors
`v₀ i ∈ zeroMeanSubspace w`, a `C³` functional `F` with `0 < μ`, `(u₀, v₀)` is a linearly stable
steady state of Modified CGiSD (Eq. (15)) if and only if `wMean w u₀ = m₀`, `u₀` is an index-`k`
saddle point of `F`, and `v₀` are eigenvectors of `∇²_A F(u₀)` with strictly ordered negative
eigenvalues `mu 0 < ... < mu (k-1) < 0`. -/
theorem isLinearlyStableSteadyStateMGISD_iff {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) {F : EuclideanSpace ℝ ι → ℝ}
    {μ m₀ : ℝ} (hμ : 0 < μ) {k : ℕ} {u₀ : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 3 F u₀) {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w)
    (hv_norm : ∀ i : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (v₀ i) = 1) :
    IsLinearlyStableSteadyStateMGISD w A hw_pos hw_sum hA F μ m₀ k u₀ v₀ ↔
      wMean w u₀ = m₀ ∧
        IsIndexKSaddlePoint w A hw_pos hw_sum hA F k u₀ ∧
        ∃ mu : Fin k → ℝ,
          (∀ i : Fin k, aHessian w A F u₀ (v₀ i) = mu i • v₀ i) ∧
          (∀ i : Fin k, mu i < 0) ∧ StrictMono mu := by
  constructor
  · intro hstab
    obtain ⟨hm₀, hsaddle, _, mu, hv_eig, hmu_neg, hmu_mono⟩ :=
      isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD hw_pos hw_sum hA hμ hF hv_mem
        hv_norm hstab
    exact ⟨hm₀, hsaddle, mu, hv_eig, hmu_neg, hmu_mono⟩
  · rintro ⟨hm₀, hsaddle, mu, hv_eig, hmu_neg, hmu_mono⟩
    have hF2 : ContDiffAt ℝ 2 F u₀ := hF.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
    have hv_orth : ∀ i j : Fin k,
        aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hv_norm i]
      · simp only [hij, ite_false]
        have hmu_ne : mu i - mu j ≠ 0 := sub_ne_zero.mpr (hmu_mono.injective.ne hij)
        have hsymm : mu i * aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) =
            mu j * aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) := by
          calc
            mu i * aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j)
                = aInner w A hw_pos hw_sum hA (mu i • v₀ i) (v₀ j) :=
              (aInner_smul_left w A hw_pos hw_sum hA (mu i) (v₀ i) (v₀ j)).symm
            _ = aInner w A hw_pos hw_sum hA (aHessian w A F u₀ (v₀ i)) (v₀ j) := by
              rw [hv_eig i]
            _ = aInner w A hw_pos hw_sum hA (v₀ i) (aHessian w A F u₀ (v₀ j)) :=
              aInner_aHessian_symm hw_pos hw_sum hA hF2 (hv_mem i) (hv_mem j)
            _ = aInner w A hw_pos hw_sum hA (v₀ i) (mu j • v₀ j) := by
              rw [hv_eig j]
            _ = mu j * aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) :=
              aInner_smul_right w A hw_pos hw_sum hA (mu j) (v₀ i) (v₀ j)
        have hmul0 : (mu i - mu j) * aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) = 0 := by
          linarith
        exact (mul_eq_zero.mp hmul0).resolve_left hmu_ne
    rcases isEmpty_or_nonempty ι with hemp | hne
    · have hk0 : k = 0 := by
        by_contra hkpos
        have h1 := hv_norm ⟨0, Nat.pos_of_ne_zero hkpos⟩
        have h0 : v₀ ⟨0, Nat.pos_of_ne_zero hkpos⟩ = 0 := PiLp.ext fun x ↦ hemp.elim x
        simp [h0] at h1
      subst hk0
      refine ⟨Prod.ext ?_ (funext fun i ↦ Fin.elim0 i), ?_⟩
      · rw [mgisdField_apply, mgisdUField_apply, cgisdUField_def, hsaddle.aGrad_eq_zero,
          map_zero, neg_zero, hm₀, sub_self, zero_smul, smul_zero, sub_zero]
        rfl
      · have : Subsingleton (EuclideanSpace ℝ ι) := ⟨fun x y ↦ PiLp.ext fun i ↦ hemp.elim i⟩
        have : Subsingleton (EuclideanSpace ℝ ι × (Fin 0 → EuclideanSpace ℝ ι)) := inferInstance
        rw [ContinuousLinearMap.isHurwitzStable_iff]
        intro z hz
        let f : (EuclideanSpace ℝ ι × (Fin 0 → EuclideanSpace ℝ ι)) →ₗ[ℝ]
            (EuclideanSpace ℝ ι × (Fin 0 → EuclideanSpace ℝ ι)) :=
          mgisdJacobian w A hw_pos hw_sum hA F μ 0 u₀ v₀
        have hempIdx :
            IsEmpty (Module.Free.ChooseBasisIndex ℝ
              (EuclideanSpace ℝ ι × (Fin 0 → EuclideanSpace ℝ ι))) := by
          rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_chooseBasisIndex]
          exact Module.finrank_zero_of_subsingleton
        have hchar1 : f.charpoly = 1 := by
          rw [LinearMap.charpoly, Matrix.charpoly]
          exact Matrix.det_isEmpty
        rw [hchar1, map_one] at hz
        exact absurd hz one_ne_zero
    · obtain ⟨hk, vFull, lam, hFull_mem, hFull_orth, hFull_eig, hv₀_eq, hlam_eq⟩ :=
        exists_extension_aInner_orthonormal_eigenvectors hw_pos hw_sum hA hF2 hv_mem hv_orth hv_eig
      obtain ⟨_, _, hlam_nz, hcard_neg⟩ :=
        (isIndexKSaddlePoint_iff_eigenbasis hw_pos hw_sum hA F k u₀ hFull_mem hFull_orth
          hFull_eig).mp hsaddle
      have hneg_lt : ∀ i : Fin k, lam ⟨i.1, lt_of_lt_of_le i.2 hk⟩ < 0 := fun i ↦ by
        rw [hlam_eq i]; exact hmu_neg i
      have hsub_eq : Finset.univ.image (fun i : Fin k ↦ (⟨i.1, lt_of_lt_of_le i.2 hk⟩ :
          Fin (Fintype.card ι - 1))) =
          Finset.filter (fun j : Fin (Fintype.card ι - 1) ↦ lam j < 0) Finset.univ :=
        Finset.eq_of_subset_of_card_le
          (fun j hj ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; simp [hneg_lt i])
          (by rw [hcard_neg,
            Finset.card_image_of_injective Finset.univ
              (f := fun i : Fin k ↦ (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (Fintype.card ι - 1)))
              (fun a b h ↦ Fin.ext (congrArg (Fin.val (n := Fintype.card ι - 1)) h)),
            Finset.card_fin])
      have hpos_ge : ∀ j : Fin (Fintype.card ι - 1), k ≤ j.1 → 0 < lam j := fun j hj ↦ by
        have hnot_neg : ¬ lam j < 0 := fun hlt ↦ by
          have hmem : j ∈ Finset.filter (fun r : Fin (Fintype.card ι - 1) ↦ lam r < 0)
              Finset.univ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [← hsub_eq, Finset.mem_image] at hmem
          obtain ⟨i, _, rfl⟩ := hmem
          exact absurd hj (not_le.mpr i.2)
        exact lt_of_le_of_ne (not_lt.mp hnot_neg) (hlam_nz j).symm
      exact (isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint hw_pos hw_sum hA hμ hk
        hm₀ hF hsaddle hFull_mem hFull_orth hFull_eig hneg_lt hpos_ge
        (fun a b hab ↦ by rw [hlam_eq a, hlam_eq b]; exact hmu_mono hab)
        (fun i ↦ (hv₀_eq i).symm)).1

end TheoremFour

/-! ### Concrete non-vacuity and counterexample witnesses on `Fin 3` -/

section Witnesses

private def finThreeCoordCLM' (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ({ toFun := fun u ↦ u i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem contDiff_finThreeIndefiniteQuad3 :
    ContDiff ℝ 3 finThreeIndefiniteQuad := by
  have hfun : finThreeIndefiniteQuad = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ((finThreeCoordCLM' 0 x) ^ 2 - (finThreeCoordCLM' 1 x) ^ 2) :=
    funext fun x ↦ finThreeIndefiniteQuad_def x
  rw [hfun]
  exact contDiff_const.mul
    (((finThreeCoordCLM' 0).contDiff.pow 2).sub ((finThreeCoordCLM' 1).contDiff.pow 2))

/-- **Concrete non-vacuity witness on `Fin 3`**: on `EuclideanSpace ℝ (Fin 3)` with
non-uniform weights `finThreeWeights`, admissible diffusion operator `finThreeDiffOp`, and
indefinite quadratic functional `finThreeIndefiniteQuad`, `0` is an index-`1` saddle point
supporting a linearly stable steady state `(0, v₀)` of Modified CGiSD (`μ = 1`, `m₀ = 0`) with
Poincaré–Lyapunov local exponential decay, and `mgisdJacobianVDiag` acts on `onesVec` with
eigenvalue `mu 0 < 0` (verifying the `Theorem 4` diagonal-block eigenvalue formula). -/
theorem finThree_linearStability_witness :
    ∃ (v₀ : Fin 1 → EuclideanSpace ℝ (Fin 3)) (mu : Fin 1 → ℝ),
      (∀ i, v₀ i ∈ zeroMeanSubspace finThreeWeights) ∧
      (∀ i j, aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp (v₀ i) (v₀ j) = if i = j then 1 else 0) ∧
      (∀ i, aHessian finThreeWeights finThreeDiffOp finThreeIndefiniteQuad 0 (v₀ i) =
        mu i • v₀ i) ∧
      mu 0 < 0 ∧
      IsIndexKSaddlePoint finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp finThreeIndefiniteQuad 1 0 ∧
      IsLinearlyStableSteadyStateMGISD finThreeWeights finThreeDiffOp finThreeWeights_pos
        finThreeWeights_sum isMassConservingOperator_finThreeDiffOp finThreeIndefiniteQuad
        1 0 1 0 v₀ ∧
      mgisdJacobianVDiag finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp finThreeIndefiniteQuad 0 v₀ 0 onesVec =
        mu 0 • onesVec ∧
      ∀ r > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ p : ℝ → EuclideanSpace ℝ (Fin 3) × (Fin 1 → EuclideanSpace ℝ (Fin 3)),
          ContinuousOn p (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt p
              (mgisdField finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
                isMassConservingOperator_finThreeDiffOp finThreeIndefiniteQuad 1 0 1 (p t))
              (Set.Ici 0) t) →
          ‖p 0 - (0, v₀)‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖p t - (0, v₀)‖ < r ∧
            ‖p t - (0, v₀)‖ ≤ K * Real.exp (-α * t) * ‖p 0 - (0, v₀)‖ := by
  classical
  let hA := isMassConservingOperator_finThreeDiffOp
  have hsaddle := isIndexKSaddlePoint_finThreeDiffOp_finThreeIndefiniteQuad
  have hF3 : ContDiffAt ℝ 3 finThreeIndefiniteQuad 0 := contDiff_finThreeIndefiniteQuad3.contDiffAt
  obtain ⟨vRaw, lamRaw, hv_mem, hv_orth, hv_eig⟩ :=
    exists_aInner_orthonormal_eigenvectors_aHessian finThreeWeights_pos finThreeWeights_sum hA
      (hF3.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
  obtain ⟨_, _, hlam_nz, hcard_neg⟩ :=
    (isIndexKSaddlePoint_iff_eigenbasis finThreeWeights_pos finThreeWeights_sum hA
      finThreeIndefiniteQuad 1 0 hv_mem hv_orth hv_eig).mp hsaddle
  let e2 : Fin 2 ≃ Fin (Fintype.card (Fin 3) - 1) := finCongr (by decide)
  let vRaw2 : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j ↦ vRaw (e2 j)
  let lam2 : Fin 2 → ℝ := fun j ↦ lamRaw (e2 j)
  have hcard2 : (Finset.filter (fun j : Fin 2 ↦ lam2 j < 0) Finset.univ).card = 1 := by
    rw [← hcard_neg]
    refine Finset.card_bij (fun j _ ↦ e2 j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ e2.injective h)
      (fun r hr ↦ ⟨e2.symm r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [lam2]; rw [e2.apply_symm_apply]; exact (Finset.mem_filter.mp hr).2⟩,
        e2.apply_symm_apply r⟩)
  obtain ⟨j₀, hj₀_mem⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.filter (fun j : Fin 2 ↦ lam2 j < 0) Finset.univ).card)
  have hj₀_neg : lam2 j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
  let j₁ : Fin 2 := ⟨1 - j₀.1, by omega⟩
  have hj₁_pos : 0 < lam2 j₁ := by
    have hj₁_not_neg : ¬ lam2 j₁ < 0 := fun hlt ↦ by
      have hsub : ({j₀, j₁} : Finset (Fin 2)) ⊆
          Finset.filter (fun j : Fin 2 ↦ lam2 j < 0) Finset.univ := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp [hj₀_neg]
        · rw [Finset.mem_singleton.mp hx']; simp [hlt]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [j₁] at this; omega),
        hcard2] at hle
      omega
    exact lt_of_le_of_ne (not_lt.mp hj₁_not_neg) (hlam_nz (e2 j₁)).symm
  let perm : Fin 2 ≃ Fin 2 := Equiv.swap 0 j₀
  have hperm1 : perm 1 = j₁ := by fin_cases j₀ <;> simp [perm, j₁]
  let vFull : Fin (Fintype.card (Fin 3) - 1) → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ vRaw2 (perm (e2.symm j))
  let lam : Fin (Fintype.card (Fin 3) - 1) → ℝ := fun j ↦ lam2 (perm (e2.symm j))
  have hFull_orth : ∀ i j, aInner finThreeWeights finThreeDiffOp finThreeWeights_pos
      finThreeWeights_sum hA (vFull i) (vFull j) = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [vFull, vRaw2]; rw [hv_orth]
    simp [e2.injective.eq_iff, perm.injective.eq_iff, e2.symm.injective.eq_iff]
  have hm₀ : wMean finThreeWeights (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by simp [wMean_eq_sum]
  obtain ⟨hstab, hdecay⟩ := isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint
    finThreeWeights_pos finThreeWeights_sum hA zero_lt_one
    (by decide : 1 ≤ Fintype.card (Fin 3) - 1) hm₀ hF3 hsaddle
    (fun j ↦ hv_mem (e2 (perm (e2.symm j)))) hFull_orth
    (fun j ↦ hv_eig (e2 (perm (e2.symm j))))
    (fun i ↦ by
      fin_cases i
      have he0 : e2.symm ⟨0, lt_of_lt_of_le (by decide : 0 < 1) (by decide)⟩ = 0 := by
        ext; simp [e2]
      dsimp only [lam]; rw [he0]; dsimp only [perm]; rw [Equiv.swap_apply_left]; exact hj₀_neg)
    (fun j hj ↦ by
      have hj_eq : e2.symm j = 1 := by
        apply Fin.ext; change j.1 = 1
        have hj2 : j.1 < Fintype.card (Fin 3) - 1 := j.2
        have hc : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3; omega
      change 0 < lam2 (perm (e2.symm j)); rw [hj_eq, hperm1]; exact hj₁_pos)
    (fun a b hab ↦ absurd hab (by omega))
    (v₀ := fun _ ↦ vRaw2 (perm 0))
    (fun i ↦ by
      fin_cases i
      have he0 : e2.symm ⟨0, lt_of_lt_of_le (by decide : 0 < 1) (by decide)⟩ = 0 := by
        ext; simp [e2]
      dsimp only [vFull]; rw [he0])
  refine ⟨fun _ ↦ vRaw2 (perm 0), fun _ ↦ lam2 (perm 0),
    fun _ ↦ hv_mem (e2 (perm 0)),
    fun i j ↦ by
      fin_cases i; fin_cases j
      have h00 := hFull_orth (e2 0) (e2 0)
      dsimp only [vFull] at h00; rw [e2.symm_apply_apply] at h00; exact h00,
    fun i ↦ by fin_cases i; exact hv_eig (e2 (perm 0)),
    by dsimp only [lam2, perm]; rw [Equiv.swap_apply_left]; exact hj₀_neg,
    hsaddle, hstab, ?_, hdecay⟩
  rw [mgisdJacobianVDiag_onesVec,
    massProj_apply_of_mem_zeroMeanSubspace (hv_mem (e2 (perm 0))), hv_eig (e2 (perm 0)),
    aInner_smul_right]
  have h00 := hFull_orth (e2 0) (e2 0)
  dsimp only [vFull] at h00; rw [e2.symm_apply_apply] at h00
  rw [h00]; simp; rfl

/-- Repeated eigenvalues `mu a = mu b` (`a < b`) among the tracked eigenvectors `v₀` force the
diagonal Jacobian block `mgisdJacobianVDiag ... a` to have eigenvalue `-mu b + mu a = 0` on
`v₀ b`, contradicting Hurwitz stability of `mgisdJacobian` and hence
`IsLinearlyStableSteadyStateMGISD`. -/
theorem not_isLinearlyStableSteadyStateMGISD_of_repeated_eigenvalue {ι : Type*} [Fintype ι]
    [DecidableEq ι] {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {F : EuclideanSpace ℝ ι → ℝ} (μ m₀ : ℝ) {k : ℕ} {u₀ : EuclideanSpace ℝ ι}
    (hgrad : aGrad w A F u₀ = 0) {v₀ : Fin k → EuclideanSpace ℝ ι}
    (hv_mem : ∀ i : Fin k, v₀ i ∈ zeroMeanSubspace w)
    (hv_orth : ∀ i j : Fin k, aInner w A hw_pos hw_sum hA (v₀ i) (v₀ j) = if i = j then 1 else 0)
    {mu : Fin k → ℝ} (hv_eig : ∀ i : Fin k, aHessian w A F u₀ (v₀ i) = mu i • v₀ i)
    {a b : Fin k} (hab : a < b) (heq : mu a = mu b) :
    ¬ IsLinearlyStableSteadyStateMGISD w A hw_pos hw_sum hA F μ m₀ k u₀ v₀ := by
  intro hstab
  obtain ⟨_, hjac⟩ := hstab
  have hjacV :=
    ((isHurwitzStable_mgisdJacobian_iff_of_aGrad_eq_zero hw_pos hw_sum hA F μ k hgrad v₀).mp
      hjac).2 a
  have hv_ne : v₀ b ≠ 0 := fun h0 ↦ by have h1 := hv_orth b b; simp [h0] at h1
  have hsum_zero : ∑ j ∈ Finset.Iio a,
      aInner w A hw_pos hw_sum hA (v₀ j) (mu b • v₀ b) • v₀ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [aInner_smul_right, hv_orth]
      have hne : j ≠ b := ((Finset.mem_Iio.mp hj).trans hab).ne
      simp [hne]
  have hJ_a_vb : mgisdJacobianVDiag w A hw_pos hw_sum hA F u₀ v₀ a (v₀ b) = (0 : ℝ) • v₀ b := by
    rw [mgisdJacobianVDiag_apply, massProj_apply_of_mem_zeroMeanSubspace (hv_mem b),
      massProj_apply_of_mem_zeroMeanSubspace (hv_mem a), hv_eig b, hv_eig a,
      cgisdVecProj_apply, aInner_smul_right, hv_orth a b, aInner_smul_right, hv_orth a a,
      aInner_smul_right, hv_orth b a, hsum_zero]
    simp only [hab.ne, hab.ne', ↓reduceIte, mul_one, mul_zero, zero_smul, smul_zero, sub_zero]
    rw [heq]
    module
  exact not_isHurwitzStable_of_exists_nonneg_eigenvalue hv_ne hJ_a_vb le_rfl hjacV

private def negHalfFinThreeWNormSq (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin 3, finThreeWeights i * (finThreeCoordCLM' i u) ^ 2

/-- **Concrete repeated-eigenvalue counterexample on `Fin 3`**: for `finThreeWeights`,
`A = massProj finThreeWeights`, and the smooth functional `F(u) = -(1/2) ‖u‖_w^2`, the point
`u₀ = 0` is an index-`2` saddle point (`wMean finThreeWeights 0 = 0`) with `aInner`-orthonormal
eigenvectors `v₀ 0, v₀ 1 ∈ zeroMeanSubspace finThreeWeights` sharing the negative eigenvalue
`-1 ≤ -1 < 0`, yet `(0, v₀)` fails `IsLinearlyStableSteadyStateMGISD` (because `mgisdJacobianVDiag`
at `0` annihilates `v₀ 1`). This proves that non-strict ordering `λ₁* ≤ ⋯ ≤ λₖ* < 0` in
Theorem 4 `(B) → (A)` requires `StrictMono`. -/
theorem finThree_repeated_eigenvalue_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 3) → ℝ) (v₀ : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 3 F ∧
      wMean finThreeWeights (0 : EuclideanSpace ℝ (Fin 3)) = 0 ∧
      IsIndexKSaddlePoint finThreeWeights (massProj finThreeWeights) finThreeWeights_pos
        finThreeWeights_sum (IsMassConservingOperator.massProj finThreeWeights_pos
          finThreeWeights_sum) F 2 0 ∧
      (∀ i, v₀ i ∈ zeroMeanSubspace finThreeWeights) ∧
      (∀ i j, aInner finThreeWeights (massProj finThreeWeights) finThreeWeights_pos
        finThreeWeights_sum (IsMassConservingOperator.massProj finThreeWeights_pos
          finThreeWeights_sum) (v₀ i) (v₀ j) = if i = j then 1 else 0) ∧
      (∀ i, aHessian finThreeWeights (massProj finThreeWeights) F 0 (v₀ i) = (-1 : ℝ) • v₀ i) ∧
      ¬ IsLinearlyStableSteadyStateMGISD finThreeWeights (massProj finThreeWeights)
        finThreeWeights_pos finThreeWeights_sum (IsMassConservingOperator.massProj
          finThreeWeights_pos finThreeWeights_sum) F 1 0 2 0 v₀ := by
  let A := massProj finThreeWeights
  let hA := IsMassConservingOperator.massProj finThreeWeights_pos finThreeWeights_sum
  let F := negHalfFinThreeWNormSq
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 1, -2], WithLp.toLp 2 ![-1, 1, 1]]
  have hF3 : ContDiff ℝ 3 F := by
    have hfun : F = fun u : EuclideanSpace ℝ (Fin 3) ↦
        -(1 / 2 : ℝ) * ∑ i : Fin 3, finThreeWeights i * (finThreeCoordCLM' i u) ^ 2 := rfl
    rw [hfun]
    exact contDiff_const.mul
      (ContDiff.sum fun i _ ↦ contDiff_const.mul ((finThreeCoordCLM' i).contDiff.pow 2))
  have hF2 : ContDiffAt ℝ 2 F 0 :=
    (hF3.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
  have hderiv : ∀ u : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt F (∑ i : Fin 3, (-(finThreeWeights i * u i)) • finThreeCoordCLM' i) u := by
    intro u
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
          finThreeWeights i * (finThreeCoordCLM' i x) ^ 2)
          ((2 * finThreeWeights i * u i) • finThreeCoordCLM' i) u := by
      intro i _
      have hpow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (finThreeCoordCLM' i x) ^ 2)
          ((2 * (finThreeCoordCLM' i u : ℝ)) • finThreeCoordCLM' i) u := by
        simpa [pow_one, mul_comm] using (finThreeCoordCLM' i).hasFDerivAt.pow 2
      have h1 := hpow.const_mul (finThreeWeights i)
      have h1eq : finThreeWeights i • ((2 * (finThreeCoordCLM' i u : ℝ)) • finThreeCoordCLM' i) =
          (2 * finThreeWeights i * u i) • finThreeCoordCLM' i := by
        rw [smul_smul]
        congr 1
        change finThreeWeights i * (2 * u i) = 2 * finThreeWeights i * u i
        ring
      rwa [h1eq] at h1
    have hmul := (HasFDerivAt.fun_sum hterm).const_mul (-(1 / 2 : ℝ))
    have hder_eq :
        -(1 / 2 : ℝ) • ∑ i : Fin 3, (2 * finThreeWeights i * u i) • finThreeCoordCLM' i =
          ∑ i : Fin 3, (-(finThreeWeights i * u i)) • finThreeCoordCLM' i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    rwa [hder_eq] at hmul
  have hwgrad : wGrad finThreeWeights F = fun u ↦ -u := by
    ext u j
    rw [wGrad_apply, (hderiv u).fderiv]
    have hsing : ∀ i : Fin 3,
        finThreeCoordCLM' i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
      intro i
      change (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) i = if i = j then 1 else 0
      rw [PiLp.single_apply, eq_comm]
    rw [sum_apply]
    simp only [smul_apply, smul_eq_mul, hsing, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change -(finThreeWeights j * u j) / finThreeWeights j = -u j
    rw [neg_div, mul_div_cancel_left₀ _ (finThreeWeights_pos j).ne']
  have hgrad0 : aGrad finThreeWeights A F 0 = 0 := by
    rw [aGrad_apply, hwgrad]
    simp
  have hwhess0 : wHessian finThreeWeights F 0 = -ContinuousLinearMap.id ℝ _ := by
    have h1 := hasFDerivAt_wGrad finThreeWeights hF2
    have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ -u)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 :=
      (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).neg
    rw [← hwgrad] at h2
    exact h1.unique h2
  have hw0 : finThreeWeights 0 = 1 / 2 := by rw [finThreeWeights_def]; rfl
  have hw1 : finThreeWeights 1 = 1 / 3 := by rw [finThreeWeights_def]; rfl
  have hw2 : finThreeWeights 2 = 1 / 6 := by rw [finThreeWeights_def]; rfl
  have hv_mem : ∀ i : Fin 2, v₀ i ∈ zeroMeanSubspace finThreeWeights := by
    intro i
    rw [mem_zeroMeanSubspace_iff_wMean, wMean_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> norm_num [v₀, hw0, hw1, hw2]
  have hv_orth : ∀ i j : Fin 2,
      aInner finThreeWeights A finThreeWeights_pos finThreeWeights_sum hA (v₀ i) (v₀ j) =
        if i = j then 1 else 0 := by
    intro i j
    rw [aInner_massProj_eq_wInner_of_mem finThreeWeights_pos finThreeWeights_sum (v₀ i)
      (hv_mem j), wInner_def, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [v₀, hw0, hw1, hw2]
  have hv_eig : ∀ i : Fin 2, aHessian finThreeWeights A F 0 (v₀ i) = (-1 : ℝ) • v₀ i := by
    intro i
    rw [aHessian_apply, hwhess0, neg_apply, ContinuousLinearMap.id_apply,
      map_neg, massProj_apply_of_mem_zeroMeanSubspace (hv_mem i), neg_one_smul]
  have hm₀ : wMean finThreeWeights (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [wMean_eq_sum]
  let e2 : Fin (Fintype.card (Fin 3) - 1) ≃ Fin 2 := finCongr (by decide)
  have hsaddle : IsIndexKSaddlePoint finThreeWeights A finThreeWeights_pos finThreeWeights_sum hA
      F 2 0 := by
    refine (isIndexKSaddlePoint_iff_eigenbasis finThreeWeights_pos finThreeWeights_sum hA F 2 0
      (fun j ↦ hv_mem (e2 j))
      (fun i j ↦ by rw [hv_orth]; simp [e2.injective.eq_iff])
      (fun j ↦ hv_eig (e2 j))).mpr ⟨hF2, hgrad0, fun _ ↦ by norm_num, ?_⟩
    simp
  have hnot := not_isLinearlyStableSteadyStateMGISD_of_repeated_eigenvalue finThreeWeights_pos
    finThreeWeights_sum hA 1 0 hgrad0 hv_mem hv_orth hv_eig (mu := fun _ ↦ (-1 : ℝ))
    (a := 0) (b := 1) (by decide) rfl
  exact ⟨F, v₀, hF3, hm₀, hsaddle, hv_mem, hv_orth, hv_eig, hnot⟩

end Witnesses

end Papers.arxiv_2607_12715

end

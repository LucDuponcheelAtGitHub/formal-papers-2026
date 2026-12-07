module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keith Rush,
   "Global Convergence of Multiplicative Updates for the Matrix Mechanism:
   A Collaborative Proof with Gemini 3", arXiv:2603.19465 (v2),
   https://arxiv.org/abs/2603.19465. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_19465.ConcavityAndCoercivity
public import Papers.arxiv_2603_19465.MonotonicAscent

import PaperLib.Analysis.Matrix.SpectralFunction
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Boundary Exclusion, Unique Global Maximizer, Gradient, and Fixed-Point Stationarity

Interior positivity of maximizers on the nonnegative orthant, existence and uniqueness of the
global maximizer of `potentialJ` on both `ℝ_+^ι` and `ℝ_{++}^ι` (Lemma 3), the Fréchet gradient of
`potentialJ` and gradient matching with the MM surrogate `surrogateG` at `v₀`, and the
first-order stationarity equivalence between fixed points of `phiMap` and the unique global
maximizer from Sections 1, 2.1, and 2.3 of Keith Rush, *"Global
Convergence of Multiplicative Updates for the Matrix Mechanism: A Collaborative Proof with Gemini
3"* (`arXiv:2603.19465v2`).

## Source correspondence

- `main.tex`:
  - Section 2.1 Lemma 3 (Boundary exclusion & unique interior maximizer):
    `not_isMaxOn_potentialJ_of_eq_zero`, `uniqueMaximizer`, `uniqueMaximizer_def`,
    `uniqueMaximizer_pos`, `uniqueMaximizer_isMaxOn`, `uniqueMaximizer_isMaxOn_posOrthant`,
    `eq_uniqueMaximizer_of_isMaxOn`, `eq_uniqueMaximizer_of_isMaxOn_posOrthant`,
    `existsUnique_isMaxOn_nonnegOrthant`, `existsUnique_isMaxOn_posOrthant`.
  - Section 1 & Section 2.3 (`\label{eq:fixed_point}`, Step 1 Property 3):
    `hasFDerivAt_potentialJ`, `fderiv_surrogateG_self_eq_fderiv_potentialJ`,
    `phiMap_eq_self_iff_eq_uniqueMaximizer`, `existsUnique_phiMap_fixedPoint`,
    `fderiv_potentialJ_eq_zero_iff`, `fderiv_potentialJ_eq_zero_iff_eq_uniqueMaximizer`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2603_19465

section BoundaryExclusion

variable {ι : Type*} [Fintype ι]

private lemma vecMulVec_mul_vecMulVec_self {d : ι → ℝ} :
    Matrix.vecMulVec d d * Matrix.vecMulVec d d = (d ⬝ᵥ d) • Matrix.vecMulVec d d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mulVec_vecMulVec_self {d y : ι → ℝ} :
    Matrix.vecMulVec d d *ᵥ y = (d ⬝ᵥ y) • d := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_self_pos_of_ne_zero {d : ι → ℝ} (hd : d ≠ 0) : 0 < d ⬝ᵥ d := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
  simpa only [dotProduct] using
    Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (d k)) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

variable [DecidableEq ι]

private lemma exists_orthogonal_polar_and_entry_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} {i₀ : ι} (hi₀ : v i₀ = 0) :
    ∃ U : Matrix.unitaryGroup ι ℝ,
      ((U : Matrix ι ι ℝ)ᵀ * (CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace =
        (CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))).nuclearNorm ∧
      0 < ((U : Matrix ι ι ℝ)ᵀ * CFC.sqrt M) i₀ i₀ := by
  let S : Matrix ι ι ℝ := CFC.sqrt M
  have hS : S.PosDef := by
    simpa only [S, CFC.sqrt_eq_rpow] using hM.rpow_posDef (1 / 2 : ℝ)
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (v i))
  let A : Matrix ι ι ℝ := S * D
  obtain ⟨U₀, V₀, σ, hU₀, hV₀, hσ, hA⟩ := Matrix.exists_real_svd A
  let e0 : ι → ℝ := Pi.single i₀ 1
  have hDe0 : D *ᵥ e0 = 0 := by ext i; simp [D, e0, hi₀]
  have hAe0 : A *ᵥ e0 = 0 := by
    change (S * D) *ᵥ e0 = 0
    rw [← Matrix.mulVec_mulVec, hDe0, Matrix.mulVec_zero]
  let y : ι → ℝ := V₀ᵀ *ᵥ e0
  have hy_norm : y ⬝ᵥ y = 1 := by
    change (V₀ᵀ *ᵥ e0) ⬝ᵥ y = 1
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp hV₀, Matrix.one_mulVec]
    simp [e0]
  have hy_supp : ∀ j, σ j * y j = 0 := by
    have h1 : U₀ *ᵥ (Matrix.diagonal σ *ᵥ y) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hA, hAe0]
    have hU₀_unit : IsUnit U₀ := (Matrix.isUnit_iff_isUnit_det U₀).mpr <| by
      have hdet : U₀.det * U₀.det = 1 := by
        simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
          congrArg Matrix.det hU₀
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
    have hdiag_y : Matrix.diagonal σ *ᵥ y = 0 :=
      Matrix.mulVec_injective_of_isUnit hU₀_unit (by simpa [Matrix.mulVec_zero] using h1)
    intro j; simpa [Matrix.mulVec_diagonal] using congrFun hdiag_y j
  let x : ι → ℝ := U₀ᵀ *ᵥ (S *ᵥ e0)
  have hx_null : ∃ j₀ : ι, σ j₀ = 0 ∧ x j₀ ≠ 0 := by
    by_contra! hall
    let w : ι → ℝ := fun j ↦ if σ j = 0 then 0 else x j / σ j
    have hdw : Matrix.diagonal σ *ᵥ w = x := by
      ext j; rw [Matrix.mulVec_diagonal]
      by_cases hj : σ j = 0
      · simp [w, hj, hall j hj]
      · simp [w, hj, mul_div_cancel₀ _ hj]
    have hSU : S *ᵥ e0 = U₀ *ᵥ x := by
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU₀, Matrix.one_mulVec]
    have hSD : S *ᵥ e0 = S *ᵥ (D *ᵥ (V₀ *ᵥ w)) := by
      rw [hSU, ← hdw, Matrix.mulVec_mulVec, ← Matrix.mul_one (U₀ * Matrix.diagonal σ), ← hV₀,
        ← Matrix.mul_assoc (U₀ * Matrix.diagonal σ), Matrix.mulVec_mulVec, ← hA,
        Matrix.mulVec_mulVec]
    have h01 : e0 i₀ = (D *ᵥ (V₀ *ᵥ w)) i₀ :=
      congrFun (Matrix.mulVec_injective_of_isUnit hS.isUnit hSD) i₀
    rw [Matrix.mulVec_diagonal] at h01
    simp [e0, hi₀] at h01
  obtain ⟨j₀, hj₀σ, hj₀x⟩ := hx_null
  let e : ι → ℝ := if 0 ≤ x j₀ then Pi.single j₀ 1 else -(Pi.single j₀ 1)
  have he_norm : e ⬝ᵥ e = 1 := by dsimp only [e]; split_ifs <;> simp
  have he_supp : ∀ j, σ j * e j = 0 := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp [hj₀σ]
    · dsimp only [e]; split_ifs <;> simp [hj]
  have he_dot_x : e ⬝ᵥ x = |x j₀| := by
    dsimp only [e]
    split_ifs with hx0
    · simp [abs_of_nonneg hx0]
    · simp [abs_of_neg (lt_of_not_ge hx0)]
  let d : ι → ℝ := y - e
  let K : Matrix ι ι ℝ :=
    if y = e then 1 else 1 - (2 / (d ⬝ᵥ d)) • Matrix.vecMulVec d d
  have hK_symm : Kᵀ = K := by
    dsimp only [K]; split_ifs
    · exact Matrix.transpose_one
    · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_vecMulVec]
  have hK_orth : Kᵀ * K = 1 := by
    rw [hK_symm]; dsimp only [K]; split_ifs with hye
    · simp
    · have hdd := dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hye)
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, vecMulVec_mul_vecMulVec_self]
      have hcoeff : (2 / (d ⬝ᵥ d)) * ((2 / (d ⬝ᵥ d)) * (d ⬝ᵥ d)) = 2 * (2 / (d ⬝ᵥ d)) := by
        field_simp [hdd.ne']
      rw [hcoeff, mul_smul, two_smul]; abel
  have hKy : K *ᵥ y = e := by
    dsimp only [K]; split_ifs with hye
    · rw [Matrix.one_mulVec, hye]
    · have hdd := dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hye)
      have hdd_eq : d ⬝ᵥ d = 2 - 2 * (e ⬝ᵥ y) := by
        simp only [d, dotProduct_sub, sub_dotProduct, hy_norm, he_norm, dotProduct_comm y e]; ring
      have hdy : d ⬝ᵥ y = 1 - e ⬝ᵥ y := by simp only [d, sub_dotProduct, hy_norm]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec_self,
        smul_smul]
      have hcoeff : (2 / (d ⬝ᵥ d)) * (d ⬝ᵥ y) = 1 := by
        rw [hdd_eq, hdy]
        have hdd' : 2 - 2 * (e ⬝ᵥ y) ≠ 0 := hdd_eq ▸ hdd.ne'
        have h1y : 1 - e ⬝ᵥ y ≠ 0 := by linarith
        field_simp [hdd', h1y]
      rw [hcoeff, one_smul]; simp [d]
  have hKd : K * Matrix.diagonal σ = Matrix.diagonal σ := by
    dsimp only [K]; split_ifs
    · rw [Matrix.one_mul]
    · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_self]
      have hzero : Matrix.vecMulVec d d * Matrix.diagonal σ = 0 := by
        ext i j; simp only [Matrix.mul_diagonal, Matrix.vecMulVec_apply, Matrix.zero_apply]
        have hdσ : d j * σ j = 0 := by
          dsimp only [d]
          rw [Pi.sub_apply, sub_mul, mul_comm (y j), mul_comm (e j), hy_supp j, he_supp j,
            sub_zero]
        rw [mul_assoc, hdσ, mul_zero]
      rw [hzero, smul_zero]
  let Umat : Matrix ι ι ℝ := U₀ * K * V₀ᵀ
  have hUmat_orth : Umatᵀ * Umat = 1 := by
    simp only [Umat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ᵀ, hU₀, Matrix.one_mul, ← Matrix.mul_assoc Kᵀ, hK_orth,
      Matrix.one_mul, mul_eq_one_comm.mp hV₀]
  have hU_mem : Umat ∈ Matrix.unitaryGroup ι ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hUmat_orth
  refine ⟨⟨Umat, hU_mem⟩, ?_, ?_⟩
  · have htr : (Umatᵀ * A).trace = (Matrix.diagonal σ).trace := by
      rw [hA]
      simp only [Umat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₀ᵀ, hU₀, Matrix.one_mul, ← Matrix.mul_assoc Kᵀ, hK_symm, hKd,
        Matrix.trace_mul_comm, Matrix.mul_assoc, hV₀, Matrix.mul_one]
    rw [htr, Matrix.trace_diagonal, show S * D = A from rfl, hA,
      Matrix.nuclearNorm_of_svd hU₀ hV₀ hσ]
  · change 0 < (Umatᵀ * S) i₀ i₀
    have hentry : (Umatᵀ * S) i₀ i₀ = (K *ᵥ y) ⬝ᵥ x := by
      calc (Umatᵀ * S) i₀ i₀ = e0 ⬝ᵥ ((Umatᵀ * S) *ᵥ e0) := by simp [e0]
        _ = (e0 ᵥ* V₀) ⬝ᵥ (Kᵀ *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
            simp only [Umat, x, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (K *ᵥ y) ⬝ᵥ x := by
            rw [← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
    rw [hentry, hKy, he_dot_x]
    exact abs_pos.mpr hj₀x

/-- **Boundary exclusion**: if `M ≻ 0` and `v ≥ 0` vanishes at some coordinate `i₀`, then `v`
cannot maximize `potentialJ M` on the nonnegative orthant `ℝ_+^ι`. -/
theorem not_isMaxOn_potentialJ_of_eq_zero {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {i₀ : ι} (hi₀ : v i₀ = 0) :
    ¬ IsMaxOn (potentialJ M) {w | ∀ i, 0 ≤ w i} v := by
  intro hmax
  obtain ⟨U, hU_nuc, hc_pos⟩ := exists_orthogonal_polar_and_entry_pos hM hi₀
  set S : Matrix ι ι ℝ := CFC.sqrt M
  set c : ℝ := ((U : Matrix ι ι ℝ)ᵀ * S) i₀ i₀
  let t : ℝ := c ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos hc_pos
  let w : ι → ℝ := Function.update v i₀ t
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [w, ht_pos.le]
    · simp [w, hi, hv i]
  have hw_sqrt : Matrix.diagonal (fun i ↦ Real.sqrt (w i)) -
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)) = Matrix.single i₀ i₀ (Real.sqrt t) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi; simp [w, hi₀]
      · simp [w, hi, Ne.symm hi]
    · have hne : ¬ (i₀ = i ∧ i₀ = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      simp [hij, hne]
  have htr_diff : ((U : Matrix ι ι ℝ)ᵀ * (S * Matrix.diagonal (fun i ↦ Real.sqrt (w i)))).trace -
      ((U : Matrix ι ι ℝ)ᵀ * (S * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace =
      c * Real.sqrt t := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub, ← Matrix.mul_sub, hw_sqrt,
      ← Matrix.mul_assoc, Matrix.trace_mul_single]
    rfl
  have hsum_diff : ∑ i, w i - ∑ i, v i = t := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · simp [w, hi₀]
    · intro i _ hi; simp [w, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hJw : potentialJ M v < potentialJ M w := by
    have hlow := trace_orthogonal_transpose_mul_le_nuclearNorm
      (S * Matrix.diagonal (fun i ↦ Real.sqrt (w i))) U
    rw [potentialJ_eq_two_mul_nuclearNorm_sub_sum hM.posSemidef w,
      potentialJ_eq_two_mul_nuclearNorm_sub_sum hM.posSemidef v]
    have hc2 : c * Real.sqrt t = t := by dsimp only [t]; rw [Real.sqrt_sq hc_pos.le, sq]
    linarith
  exact not_lt_of_ge (hmax hw_nn) hJw

end BoundaryExclusion

section UniqueMaximizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unique global maximizer of `potentialJ M` over the nonnegative orthant `ℝ_+^ι` (for
`M ≻ 0`), lying strictly in the positive orthant `ℝ_{++}^ι`. -/
def uniqueMaximizer (M : Matrix ι ι ℝ) : ι → ℝ :=
  let _ := Classical.propDecidable (M.PosDef)
  if hM : M.PosDef then Classical.choose (exists_isMaxOn_potentialJ hM.posSemidef) else 0

/-- Definitional expansion of `uniqueMaximizer`. -/
theorem uniqueMaximizer_def (M : Matrix ι ι ℝ) :
    uniqueMaximizer M =
      let _ := Classical.propDecidable (M.PosDef)
      if hM : M.PosDef then Classical.choose (exists_isMaxOn_potentialJ hM.posSemidef) else 0 := by
  rfl

private theorem uniqueMaximizer_spec {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (∀ i, 0 ≤ uniqueMaximizer M i) ∧
      IsMaxOn (potentialJ M) {w | ∀ i, 0 ≤ w i} (uniqueMaximizer M) := by
  have hspec := Classical.choose_spec (exists_isMaxOn_potentialJ hM.posSemidef)
  rw [uniqueMaximizer_def]
  dsimp only
  split_ifs
  exact hspec

/-- For `M ≻ 0`, `uniqueMaximizer M` lies strictly inside the positive orthant `ℝ_{++}^ι`. -/
theorem uniqueMaximizer_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) (i : ι) :
    0 < uniqueMaximizer M i := by
  obtain ⟨hnn, hmax⟩ := uniqueMaximizer_spec hM
  exact lt_of_le_of_ne (hnn i) fun heq ↦ not_isMaxOn_potentialJ_of_eq_zero hM hnn heq.symm hmax

/-- For `M ≻ 0`, `uniqueMaximizer M` maximizes `potentialJ M` globally on `ℝ_+^ι`. -/
theorem uniqueMaximizer_isMaxOn {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsMaxOn (potentialJ M) {w | ∀ i, 0 ≤ w i} (uniqueMaximizer M) :=
  (uniqueMaximizer_spec hM).2

/-- For `M ≻ 0`, `uniqueMaximizer M` maximizes `potentialJ M` globally on the positive orthant
`ℝ_{++}^ι`. -/
theorem uniqueMaximizer_isMaxOn_posOrthant {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsMaxOn (potentialJ M) {w | ∀ i, 0 < w i} (uniqueMaximizer M) :=
  fun _ hw ↦ uniqueMaximizer_isMaxOn hM fun i ↦ (hw i).le

private lemma isMaxOn_nonnegOrthant_of_posOrthant {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {v : ι → ℝ} (hmax : IsMaxOn (potentialJ M) {w | ∀ i, 0 < w i} v) :
    IsMaxOn (potentialJ M) {w | ∀ i, 0 ≤ w i} v := by
  intro w hw
  have hcont : Continuous (fun ε : ℝ ↦ potentialJ M (w + fun _ : ι ↦ ε)) :=
    (continuous_potentialJ hM).comp (continuous_const.add (continuous_pi fun _ ↦ continuous_id))
  have hw0 : w + (fun _ : ι ↦ (0 : ℝ)) = w := by ext i; simp
  have htend : Tendsto (fun ε : ℝ ↦ potentialJ M (w + fun _ : ι ↦ ε)) (𝓝[>] 0)
      (𝓝 (potentialJ M w)) := by
    have h0 := hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hw0] at h0
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hmax fun i ↦ add_pos_of_nonneg_of_pos (hw i) hε

/-- **Uniqueness of the global maximizer on `ℝ_+^ι` (Lemma 3)**: for `M ≻ 0`, any vector `v ≥ 0`
maximizing `potentialJ M` on `ℝ_+^ι` equals `uniqueMaximizer M`. -/
theorem eq_uniqueMaximizer_of_isMaxOn {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hmax : IsMaxOn (potentialJ M) {w | ∀ i, 0 ≤ w i} v) :
    v = uniqueMaximizer M := by
  have hv_pos : ∀ i, 0 < v i := fun i ↦ lt_of_le_of_ne (hv i) fun heq ↦
    not_isMaxOn_potentialJ_of_eq_zero hM hv heq.symm hmax
  exact (strictConcaveOn_potentialJ hM).eq_of_isMaxOn
    (fun _ hw ↦ hmax (fun i ↦ (hw i).le))
    (fun _ hw ↦ uniqueMaximizer_isMaxOn hM (fun i ↦ (hw i).le))
    hv_pos (uniqueMaximizer_pos hM)

/-- **Uniqueness of the global maximizer on `ℝ_{++}^ι` (Lemma 3)**: for `M ≻ 0`, any vector
`v > 0` maximizing `potentialJ M` on `ℝ_{++}^ι` equals `uniqueMaximizer M`. -/
theorem eq_uniqueMaximizer_of_isMaxOn_posOrthant {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hmax : IsMaxOn (potentialJ M) {w | ∀ i, 0 < w i} v) :
    v = uniqueMaximizer M :=
  eq_uniqueMaximizer_of_isMaxOn hM (fun i ↦ (hv i).le)
    (isMaxOn_nonnegOrthant_of_posOrthant hM.posSemidef hmax)

/-- **Existence and uniqueness of the global maximizer on `ℝ_+^ι` (Lemma 3)**: for `M ≻ 0`,
`potentialJ M` admits a unique maximizer on `{w | ∀ i, 0 ≤ w i}`, namely `uniqueMaximizer M`. -/
theorem existsUnique_isMaxOn_nonnegOrthant {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃! v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ IsMaxOn (potentialJ M) {w | ∀ i, 0 ≤ w i} v :=
  ⟨uniqueMaximizer M, ⟨fun i ↦ (uniqueMaximizer_pos hM i).le, uniqueMaximizer_isMaxOn hM⟩,
    fun _ ⟨hv, hmax⟩ ↦ eq_uniqueMaximizer_of_isMaxOn hM hv hmax⟩

/-- **Existence and uniqueness of the global maximizer on `ℝ_{++}^ι` (Lemma 3)**: for `M ≻ 0`,
`potentialJ M` admits a unique maximizer on `{w | ∀ i, 0 < w i}`, namely `uniqueMaximizer M`. -/
theorem existsUnique_isMaxOn_posOrthant {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃! v : ι → ℝ, (∀ i, 0 < v i) ∧ IsMaxOn (potentialJ M) {w | ∀ i, 0 < w i} v :=
  ⟨uniqueMaximizer M, ⟨uniqueMaximizer_pos hM, uniqueMaximizer_isMaxOn_posOrthant hM⟩,
    fun _ ⟨hv, hmax⟩ ↦ eq_uniqueMaximizer_of_isMaxOn_posOrthant hM hv hmax⟩

end UniqueMaximizer

section GradientAndStationarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma cfc_sqrt_eq_cfc_real {A : Matrix ι ι ℝ} (hA : 0 ≤ A) :
    CFC.sqrt A = cfc Real.sqrt A := by
  have hspec : spectrum ℝ A ⊆ {x : ℝ | 0 ≤ x} :=
    (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hA.posSemidef).2
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
  exact cfc_congr fun x hx ↦ by simp [Real.toNNReal_of_nonneg (hspec hx)]

private lemma isSelfAdjoint_conj_diag {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (v : ι → ℝ) :
    IsSelfAdjoint (S * Matrix.diagonal v * S) := by
  rw [← isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, hS.eq,
    Matrix.mul_assoc]

/-- **Gradient of the potential**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι`,
`potentialJ M` is Fréchet differentiable at `v` with derivative
`h ↦ ∑ i, (phiMap M v i / v i - 1) * h i` (i.e. `∇J(v) = φ(v) ⊘ v - 1`). -/
theorem hasFDerivAt_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    HasFDerivAt (potentialJ M)
      (∑ i : ι, (phiMap M v i / v i - 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
  open scoped Matrix.Norms.L2Operator in
  let instNormAlg : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let S : Matrix ι ι ℝ := CFC.sqrt M
  have hS : S.PosDef := by
    simpa only [S, CFC.sqrt_eq_rpow] using hM.rpow_posDef (1 / 2 : ℝ)
  have hS_herm : S.IsHermitian := hS.isHermitian
  have hSt : Sᵀ = S := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_herm.eq]
  let L : (ι → ℝ) →L[ℝ] selfAdjoint (Matrix ι ι ℝ) :=
    ({ toFun := fun w ↦ ⟨S * Matrix.diagonal w * S, isSelfAdjoint_conj_diag hS_herm w⟩
       map_add' := fun x y ↦ Subtype.ext (by
         have hdiag : Matrix.diagonal (x + y) = Matrix.diagonal x + Matrix.diagonal y :=
           (Matrix.diagonal_add x y).symm
         change S * Matrix.diagonal (x + y) * S =
           S * Matrix.diagonal x * S + S * Matrix.diagonal y * S
         rw [hdiag, Matrix.mul_add, Matrix.add_mul])
       map_smul' := fun r x ↦ Subtype.ext (by
         change S * Matrix.diagonal (r • x) * S = r • (S * Matrix.diagonal x * S)
         rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]) } :
      (ι → ℝ) →ₗ[ℝ] selfAdjoint (Matrix ι ι ℝ)).toContinuousLinearMap
  let F : (ι → ℝ) → ℝ := fun w ↦ 2 * Matrix.traceSpectralFun Real.sqrt (L w) - ∑ i, w i
  have hF_eq : ∀ᶠ w in 𝓝 v, potentialJ M w = F w := by
    have hopen : IsOpen {w : ι → ℝ | ∀ i, 0 < w i} := by
      rw [show {w : ι → ℝ | ∀ i, 0 < w i} = ⋂ i : ι, (fun w : ι → ℝ ↦ w i) ⁻¹' Set.Ioi 0 by
        ext; simp]
      exact isOpen_iInter_of_finite fun _ ↦ isOpen_Ioi.preimage (continuous_apply _)
    filter_upwards [hopen.mem_nhds hv] with w hw
    have hL_psd : (L w : Matrix ι ι ℝ).PosSemidef := by
      have hD : (Matrix.diagonal w).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun i ↦ (hw i).le
      simpa only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        hS_herm.eq] using hD.mul_mul_conjTranspose_same S
    dsimp only [F]
    rw [potentialJ_def, trace_sqrt_diag_mul_diag_eq_trace_sqrt_mul_diag_mul hM.posSemidef
      (fun i ↦ (hw i).le), Matrix.traceSpectralFun_def,
      ← cfc_sqrt_eq_cfc_real (A := (L w : Matrix ι ι ℝ)) hL_psd.nonneg]
    rfl
  have hLv_pd : ((L v : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ).PosDef := by
    have hD : (Matrix.diagonal v).PosDef := Matrix.PosDef.diagonal hv
    simpa only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      hS_herm.eq] using hD.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS.isUnit)
  have hspec : spectrum ℝ ((L v : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ) ⊆ Set.Ioi 0 :=
    fun _ hx ↦ hLv_pd.isStrictlyPositive.spectrum_pos hx
  have hsqrt_c1 : ContDiffOn ℝ 1 Real.sqrt (Set.Ioi 0) :=
    fun _ hx ↦ (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have htrace := Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    hsqrt_c1 hspec
  have hsum : HasFDerivAt (fun w : ι → ℝ ↦ ∑ i, w i)
      (∑ i : ι, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v :=
    HasFDerivAt.fun_sum fun i _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
  refine (((htrace.comp v L.hasFDerivAt).const_mul (2 : ℝ)).sub hsum).congr_of_eventuallyEq
    hF_eq |>.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Matrix.traceSpectralGradCLM_apply]
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (v i))
  let A : Matrix ι ι ℝ := (L v : Matrix ι ι ℝ)
  let B : Matrix ι ι ℝ := D * M * D
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have hDD : D * D = Matrix.diagonal v := diagonal_sqrt_mul_diagonal_sqrt (fun i ↦ (hv i).le)
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hA_eq : A = (S * D) * (S * D)ᵀ := by
    change S * Matrix.diagonal v * S = (S * D) * (S * D)ᵀ
    rw [Matrix.transpose_mul, hDt, hSt, Matrix.mul_assoc S D (D * S), ← Matrix.mul_assoc D D S,
      hDD, ← Matrix.mul_assoc]
  have hB_eq : B = (S * D)ᵀ * (S * D) := by
    change D * M * D = (S * D)ᵀ * (S * D)
    rw [Matrix.transpose_mul, hDt, hSt, Matrix.mul_assoc D S (S * D), ← Matrix.mul_assoc S S D,
      hSS, ← Matrix.mul_assoc]
  have hB_pd : B.PosDef := posDef_diagSqrt_mul_mul_diagSqrt hM hv
  have hAB : A * (S * D) = (S * D) * B := by rw [hA_eq, hB_eq, Matrix.mul_assoc]
  have hcfc_int := hLv_pd.isHermitian.cfc_mul_eq_mul_cfc hB_pd.isHermitian hAB (deriv Real.sqrt)
  have hLh_eq :
      (L h : Matrix ι ι ℝ) = (S * D) * Matrix.diagonal (fun i ↦ h i / v i) * (S * D)ᵀ := by
    change S * Matrix.diagonal h * S = _
    have hdiag : Matrix.diagonal h = D * Matrix.diagonal (fun i ↦ h i / v i) * D := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      rw [mul_right_comm, Real.mul_self_sqrt (hv i).le, mul_div_cancel₀ _ (hv i).ne']
    rw [hdiag, Matrix.transpose_mul, hDt, hSt]; simp only [Matrix.mul_assoc]
  have htr_eq : (cfc (deriv Real.sqrt) A * (L h : Matrix ι ι ℝ)).trace =
      (B * cfc (deriv Real.sqrt) B * Matrix.diagonal (fun i ↦ h i / v i)).trace := by
    rw [hLh_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cfc (deriv Real.sqrt) A) S,
      ← Matrix.mul_assoc (cfc (deriv Real.sqrt) A * S) D,
      Matrix.mul_assoc (cfc (deriv Real.sqrt) A) S D, hcfc_int]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, hB_eq]
  have hB_mul_cfc : B * cfc (deriv Real.sqrt) B = (1 / 2 : ℝ) • CFC.sqrt B := by
    rw [hB_pd.isHermitian.mul_cfc (deriv Real.sqrt),
      cfc_sqrt_eq_cfc_real (A := B) hB_pd.posSemidef.nonneg,
      ← cfc_const_mul (1 / 2 : ℝ) Real.sqrt B (B.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x hx ↦ ?_
    have hx_pos : 0 < x := hB_pd.isStrictlyPositive.spectrum_pos hx
    rw [(Real.hasDerivAt_sqrt hx_pos.ne').deriv]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    field_simp [(Real.sqrt_pos.mpr hx_pos).ne']
    nlinarith [hsq]
  have hmain_tr : 2 * (cfc (deriv Real.sqrt) A * (L h : Matrix ι ι ℝ)).trace =
      ∑ i, (phiMap M v i / v i) * h i := by
    rw [htr_eq, hB_mul_cfc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, phiMap_apply, B, D]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmain_tr, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Gradient matching at `v₀` (Step 1 Property 3)**: at `v₀ ∈ ℝ_{++}^ι`, the Fréchet derivative
of the MM surrogate `surrogateG M v₀` coincides with the Fréchet derivative of `potentialJ M`. -/
theorem fderiv_surrogateG_self_eq_fderiv_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v₀ : ι → ℝ} (hv₀ : ∀ i, 0 < v₀ i) :
    fderiv ℝ (surrogateG M v₀) v₀ = fderiv ℝ (potentialJ M) v₀ :=
  (hasFDerivAt_surrogateG_self hM hv₀).fderiv.trans (hasFDerivAt_potentialJ hM hv₀).fderiv.symm

/-- **Stationarity equivalence**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι`, `v` is
a fixed point of `phiMap M` if and only if `v = uniqueMaximizer M`. -/
theorem phiMap_eq_self_iff_eq_uniqueMaximizer {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    phiMap M v = v ↔ v = uniqueMaximizer M := by
  constructor
  · intro hfix
    have hfd := hasFDerivAt_potentialJ hM hv
    have hzero : ∑ i : ι, (phiMap M v i / v i - 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i = 0 := by
      ext h
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [congrFun hfix i, div_self (hv i).ne', sub_self, zero_mul]
    rw [hzero] at hfd
    have hmax_pos : IsMaxOn (potentialJ M) {w | ∀ i, 0 < w i} v := by
      intro w hw
      have hdir : HasDerivAt (fun t : ℝ ↦ potentialJ M (v + t • (w - v))) 0 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ v + t • (w - v)) (w - v) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (w - v)).const_add v
        have hv0 : v + (0 : ℝ) • (w - v) = v := by simp
        have hcomp := (hv0.symm ▸ hfd).comp_hasDerivAt (0 : ℝ) hline
        rw [zero_apply] at hcomp; exact hcomp
      have hsl : Tendsto (fun t : ℝ ↦ (potentialJ M (v + t • (w - v)) - potentialJ M v) / t)
          (𝓝[>] 0) (𝓝 0) := by
        refine ((hasDerivAt_iff_tendsto_slope.mp hdir).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ ht ↦
            Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))).congr fun t ↦ ?_
        simp [slope_def_field]
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          potentialJ M w - potentialJ M v ≤
            (potentialJ M (v + t • (w - v)) - potentialJ M v) / t := by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
        have hconc := (strictConcaveOn_potentialJ hM).concaveOn.2 hv hw
          (sub_nonneg.mpr ht.2) ht.1.le (by ring)
        have hcomb : (1 - t) • v + t • w = v + t • (w - v) := by module
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
        rw [le_div_iff₀ ht.1]; linarith
      exact sub_nonpos.mp (ge_of_tendsto hsl hev)
    exact eq_uniqueMaximizer_of_isMaxOn_posOrthant hM hv hmax_pos
  · rintro rfl
    have hmax : IsLocalMax (potentialJ M) (uniqueMaximizer M) := by
      have hopen : IsOpen {w : ι → ℝ | ∀ i, 0 < w i} := by
        rw [show {w : ι → ℝ | ∀ i, 0 < w i} = ⋂ i : ι, (fun w : ι → ℝ ↦ w i) ⁻¹' Set.Ioi 0 by
          ext; simp]
        exact isOpen_iInter_of_finite fun _ ↦ isOpen_Ioi.preimage (continuous_apply _)
      exact Filter.eventually_of_mem (hopen.mem_nhds (uniqueMaximizer_pos hM)) fun w hw ↦
        uniqueMaximizer_isMaxOn_posOrthant hM hw
    have hzero := hmax.hasFDerivAt_eq_zero (hasFDerivAt_potentialJ hM (uniqueMaximizer_pos hM))
    ext i
    have hi := DFunLike.congr_fun hzero (Pi.single i 1)
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_apply, sub_eq_zero] at hi
    exact (div_eq_one_iff_eq (uniqueMaximizer_pos hM i).ne').mp hi

/-- **Existence and uniqueness of the positive fixed point**:
for `M ≻ 0`, `phiMap M` has a unique fixed point in `ℝ_{++}^ι`, namely `uniqueMaximizer M`. -/
theorem existsUnique_phiMap_fixedPoint {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃! v : ι → ℝ, (∀ i, 0 < v i) ∧ phiMap M v = v :=
  ⟨uniqueMaximizer M,
    ⟨uniqueMaximizer_pos hM,
      (phiMap_eq_self_iff_eq_uniqueMaximizer hM (uniqueMaximizer_pos hM)).mpr rfl⟩,
    fun _ ⟨hv, hfix⟩ ↦ (phiMap_eq_self_iff_eq_uniqueMaximizer hM hv).mp hfix⟩

/-- **Gradient vanishing equivalence**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι`,
the Fréchet derivative of `potentialJ M` at `v` vanishes if and only if `phiMap M v = v`. -/
theorem fderiv_potentialJ_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    fderiv ℝ (potentialJ M) v = 0 ↔ phiMap M v = v := by
  rw [(hasFDerivAt_potentialJ hM hv).fderiv]
  constructor
  · intro h0
    ext i
    have hi := DFunLike.congr_fun h0 (Pi.single i 1)
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_apply, sub_eq_zero] at hi
    exact (div_eq_one_iff_eq (hv i).ne').mp hi
  · intro hfix
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [congrFun hfix i, div_self (hv i).ne', sub_self, zero_smul]

/-- **First-order stationarity characterization**: for `M ≻ 0` and
`v ∈ ℝ_{++}^ι`, the Fréchet derivative of `potentialJ M` at `v` vanishes if and only if
`v = uniqueMaximizer M`. -/
theorem fderiv_potentialJ_eq_zero_iff_eq_uniqueMaximizer {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    fderiv ℝ (potentialJ M) v = 0 ↔ v = uniqueMaximizer M :=
  (fderiv_potentialJ_eq_zero_iff hM hv).trans (phiMap_eq_self_iff_eq_uniqueMaximizer hM hv)

end GradientAndStationarity

end Papers.arxiv_2603_19465

end

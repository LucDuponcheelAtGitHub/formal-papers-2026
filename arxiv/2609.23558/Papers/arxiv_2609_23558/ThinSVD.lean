module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.Defs

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Real Thin Singular Value Decomposition and Nuclear-Norm Factorizations

Self-contained thin SVD for real matrices built directly on
`TauCeti.Analysis.InnerProductSpace.SingularValues` and
`PaperLib.Analysis.Matrix.LowRankTangent`, together with the two nuclear-norm consequences
used in Section 4 (`DualCoverCross.lean` and `DualCover.lean`) of `arXiv:2609.23558v2`:

1. `exists_thinSVD_real`: every `A : Matrix (Fin m) (Fin n) ℝ` factors as
   `A = U * Matrix.diagonal s * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, `0 ≤ s j`,
   `∑ j, s j ^ 2 = Matrix.matrixFrobNorm A ^ 2`, and `∑ j, s j = Matrix.matrixNuclearNorm A`.
2. `exists_mul_transpose_frobNorm_le_one`: every matrix with `Matrix.matrixNuclearNorm X ≤ 1`
   factors as `X = U * Vᵀ` with `Matrix.matrixFrobNorm U ≤ 1` and `Matrix.matrixFrobNorm V ≤ 1`.
3. `exists_polar_factor_trace_eq`: every matrix `M` admits a contraction `G₀` (`‖G₀‖ ≤ 1`)
   attaining `(Mᵀ * G₀).trace = Matrix.matrixNuclearNorm M`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

private lemma transpose_mul_eq_one_of_orthonormal {p q : ℕ}
    {w : Fin q → EuclideanSpace ℝ (Fin p)} (hw : Orthonormal ℝ w) :
    let W : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun i k ↦ (w k).ofLp i
    Wᵀ * W = 1 := by
  intro W
  ext k₁ k₂
  have hinner : ⟪w k₁, w k₂⟫ = if k₁ = k₂ then 1 else 0 := orthonormal_iff_ite.mp hw k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply, ← hinner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [W, Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma l2_opNorm_le_one_of_transpose_mul_eq_one {p q : ℕ}
    {W : Matrix (Fin p) (Fin q) ℝ} (hW : Wᵀ * W = 1) : ‖W‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin W (1 : Matrix (Fin p) (Fin p) ℝ) x
  rw [show (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (W.toEuclideanLin x) =
        W.toEuclideanLin x from by ext i; simp,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hW,
    show (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin x = x from by ext j; simp] at hquad
  exact hquad.le

/-- **Real thin singular value decomposition**: every `m × n` real matrix `A` admits orthonormal
column factors `U : Matrix (Fin m) (Fin (min m n)) ℝ` and `V : Matrix (Fin n) (Fin (min m n)) ℝ`
and nonnegative singular values `s : Fin (min m n) → ℝ` such that `A = U * diagonal s * Vᵀ`,
`∑ j, s j ^ 2 = matrixFrobNorm A ^ 2`, and `∑ j, s j = matrixNuclearNorm A`. -/
theorem exists_thinSVD_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (s : Fin (min m n) → ℝ)
      (V : Matrix (Fin n) (Fin (min m n)) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j, 0 ≤ s j) ∧
      A = U * Matrix.diagonal s * Vᵀ ∧
      ∑ j : Fin (min m n), s j ^ 2 = Matrix.matrixFrobNorm A ^ 2 ∧
      ∑ j : Fin (min m n), s j = Matrix.matrixNuclearNorm A := by
  let T := A.toEuclideanLin
  obtain ⟨v, w, hv, hw, hT⟩ := T.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hmin : min m n =
      min (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, min_comm]
  let e : Fin (min m n) ≃
      Fin (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) := finCongr hmin
  let U : Matrix (Fin m) (Fin (min m n)) ℝ := Matrix.of fun i k ↦ (w (e k)).ofLp i
  let V : Matrix (Fin n) (Fin (min m n)) ℝ := Matrix.of fun j k ↦ (v (e k)).ofLp j
  let s : Fin (min m n) → ℝ := fun k ↦ T.singularValues k
  have hU : Uᵀ * U = 1 := transpose_mul_eq_one_of_orthonormal (hw.comp e e.injective)
  have hV : Vᵀ * V = 1 := transpose_mul_eq_one_of_orthonormal (hv.comp e e.injective)
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ T.singularValues_nonneg k
  have hA_eq : A = U * Matrix.diagonal s * Vᵀ := by
    ext i j
    have hTij : A i j = (T (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
      simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hTij, hT, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hinner_single : ∀ l, ⟪v l, EuclideanSpace.single j (1 : ℝ)⟫ = (v l).ofLp j := fun l ↦ by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp [RCLike.inner_apply]
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      hinner_single, PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
    rw [← Fintype.sum_equiv e (fun k ↦ s k * ((v (e k)).ofLp j * (w (e k)).ofLp i))
        (fun l ↦ T.singularValues l * ((v l).ofLp j * (w l).ofLp i))
        (fun k ↦ by simp [s, e]),
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [U, V, Matrix.of_apply, Matrix.diagonal_apply_eq, Matrix.transpose_apply]; ring
    · intro l _ hlk; simp [Matrix.diagonal_apply_ne _ hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hs_sq : ∑ k : Fin (min m n), s k ^ 2 = Matrix.matrixFrobNorm A ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_real,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA_eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have hmul : V * (Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal s * Vᵀ) =
        V * (Matrix.diagonal s * Matrix.diagonal s) * Vᵀ := by
      calc V * (Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal s * Vᵀ)
          = V * Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal s * Matrix.diagonal s) * Vᵀ := by
              rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ sq (s k)
  have hs_sum : ∑ k : Fin (min m n), s k = Matrix.matrixNuclearNorm A := by
    rw [Matrix.matrixNuclearNorm_def]
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hrhs : (∑ j : Fin (Fintype.card (Fin n)), T.singularValues j) =
        ∑ j ∈ Finset.range n, T.singularValues j := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ T.singularValues j) (Fintype.card (Fin n)), hcard]
    have hlhs : (∑ k : Fin (min m n), s k) = ∑ j ∈ Finset.range (min m n), T.singularValues j :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ T.singularValues j) (min m n)
    rw [hlhs, hrhs]
    refine Finset.sum_subset (Finset.range_mono (min_le_right m n)) fun j hj hnot ↦ ?_
    have hm_le : m ≤ j := by
      have h1 : j < n := Finset.mem_range.mp hj
      have h2 : ¬ j < min m n := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
      omega
    exact T.singularValues_of_finrank_le_right (by rwa [finrank_euclideanSpace_fin])
  exact ⟨U, s, V, hU, hV, hs_nn, hA_eq, hs_sq, hs_sum⟩

/-- Factorization of matrices in the nuclear unit ball into two Frobenius unit-ball factors. -/
theorem exists_mul_transpose_frobNorm_le_one {r n : ℕ}
    {X : Matrix (Fin r) (Fin n) ℝ} (hX : Matrix.matrixNuclearNorm X ≤ 1) :
    ∃ (U : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ),
      U * Vᵀ = X ∧ Matrix.matrixFrobNorm U ≤ 1 ∧ Matrix.matrixFrobNorm V ≤ 1 := by
  obtain ⟨U₀, s, V₀, hU₀, hV₀, hs_nn, hX_eq, _, hs_sum⟩ := exists_thinSVD_real X
  let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i l ↦
    if hl : (l : ℕ) < min r n then U₀ i ⟨l, hl⟩ * Real.sqrt (s ⟨l, hl⟩) else 0
  let V : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j l ↦
    if hl : (l : ℕ) < min r n then V₀ j ⟨l, hl⟩ * Real.sqrt (s ⟨l, hl⟩) else 0
  have hUV : U * Vᵀ = X := by
    rw [hX_eq]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : (∑ l : Fin r, U i l * Vᵀ l j) =
        ∑ k : Fin (min r n), U₀ i k * s k * V₀ j k := by
      have hsplit : (∑ l : Fin r, U i l * Vᵀ l j) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ (l : ℕ) < min r n), U i l * Vᵀ l j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
        have hnot : ¬ (l : ℕ) < min r n := by
          intro hlt; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
        simp only [U, Matrix.of_apply, hnot, ↓reduceDIte, zero_mul]
      rw [hsplit]
      refine Finset.sum_bij (fun (l : Fin r) (hl : l ∈ _) ↦ (⟨l.1, (Finset.mem_filter.mp hl).2⟩ :
          Fin (min r n)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg (fun k : Fin (min r n) ↦ k.1) h))
        (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_left r n)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
        fun l hl ↦ ?_
      have hlt : (l : ℕ) < min r n := (Finset.mem_filter.mp hl).2
      simp only [U, V, Matrix.transpose_apply, Matrix.of_apply, hlt, ↓reduceDIte]
      calc U₀ i ⟨l.1, hlt⟩ * Real.sqrt (s ⟨l.1, hlt⟩) *
            (V₀ j ⟨l.1, hlt⟩ * Real.sqrt (s ⟨l.1, hlt⟩))
          = U₀ i ⟨l.1, hlt⟩ * (Real.sqrt (s ⟨l.1, hlt⟩) ^ 2) * V₀ j ⟨l.1, hlt⟩ := by ring
        _ = U₀ i ⟨l.1, hlt⟩ * s ⟨l.1, hlt⟩ * V₀ j ⟨l.1, hlt⟩ := by
              rw [Real.sq_sqrt (hs_nn _)]
    rw [hlhs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.diagonal_apply_eq, Matrix.transpose_apply]
    · intro l _ hlk; simp [Matrix.diagonal_apply_ne _ hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hfrob_pad : ∀ {p : ℕ} (W₀ : Matrix (Fin p) (Fin (min r n)) ℝ), W₀ᵀ * W₀ = 1 →
      Matrix.matrixFrobNorm (Matrix.of fun (i : Fin p) (l : Fin r) ↦
        if hl : (l : ℕ) < min r n then W₀ i ⟨l, hl⟩ * Real.sqrt (s ⟨l, hl⟩) else 0) ≤ 1 := by
    intro p W₀ hW₀
    refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) zero_le_one).mp ?_
    rw [Matrix.matrixFrobNorm_sq, one_pow, Finset.sum_comm]
    have hsum_l : (∑ l : Fin r, ∑ i : Fin p,
          ‖(if hl : (l : ℕ) < min r n then W₀ i ⟨l, hl⟩ * Real.sqrt (s ⟨l, hl⟩) else 0)‖ ^ 2) =
        ∑ k : Fin (min r n), s k := by
      have hsplit : (∑ l : Fin r, ∑ i : Fin p,
            ‖(if hl : (l : ℕ) < min r n then W₀ i ⟨l, hl⟩ * Real.sqrt (s ⟨l, hl⟩) else 0)‖ ^ 2) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ (l : ℕ) < min r n), ∑ i : Fin p,
            ‖(if hl : (l : ℕ) < min r n then W₀ i ⟨l, hl⟩ * Real.sqrt (s ⟨l, hl⟩) else 0)‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
        have hnot : ¬ (l : ℕ) < min r n := by
          intro hlt; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
        simp [hnot]
      rw [hsplit]
      refine Finset.sum_bij (fun (l : Fin r) (hl : l ∈ _) ↦ (⟨l.1, (Finset.mem_filter.mp hl).2⟩ :
          Fin (min r n)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg (fun k : Fin (min r n) ↦ k.1) h))
        (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_left r n)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
        fun l hl ↦ ?_
      have hlt : (l : ℕ) < min r n := (Finset.mem_filter.mp hl).2
      let k : Fin (min r n) := ⟨l.1, hlt⟩
      have hcol : ∑ i : Fin p, W₀ i k ^ 2 = 1 := by
        have hk := congr_fun (congr_fun hW₀ k) k
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hk
      calc ∑ i : Fin p,
              ‖(if hl' : (l : ℕ) < min r n then W₀ i ⟨l, hl'⟩ * Real.sqrt (s ⟨l, hl'⟩) else 0)‖ ^ 2
          = ∑ i : Fin p, W₀ i k ^ 2 * s k := Finset.sum_congr rfl fun i _ ↦ by
              simp only [hlt, ↓reduceDIte, Real.norm_eq_abs, sq_abs, mul_pow,
                Real.sq_sqrt (hs_nn k), k]
        _ = (∑ i : Fin p, W₀ i k ^ 2) * s k := (Finset.sum_mul ..).symm
        _ = s k := by rw [hcol, one_mul]
    rw [show (∑ l : Fin r, ∑ i : Fin p,
          ‖(Matrix.of fun (i : Fin p) (l : Fin r) ↦
            if hl : (l : ℕ) < min r n then W₀ i ⟨l, hl⟩ * Real.sqrt (s ⟨l, hl⟩) else 0) i l‖ ^ 2) =
        ∑ k : Fin (min r n), s k from hsum_l, hs_sum]
    exact hX
  exact ⟨U, V, hUV, hfrob_pad U₀ hU₀, hfrob_pad V₀ hV₀⟩

/-- **Polar-factor trace attainment**: every real matrix `M` admits a spectral contraction `G₀`
(`‖G₀‖ ≤ 1`) achieving `(Mᵀ * G₀).trace = Matrix.matrixNuclearNorm M`. -/
theorem exists_polar_factor_trace_eq {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ) :
    ∃ G₀ : Matrix (Fin r) (Fin n) ℝ,
      ‖G₀‖ ≤ 1 ∧ (Mᵀ * G₀).trace = Matrix.matrixNuclearNorm M := by
  obtain ⟨U, s, V, hU, hV, _, hM, _, hs_sum⟩ := exists_thinSVD_real M
  refine ⟨U * Vᵀ, ?_, ?_⟩
  · have hU_norm : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_eq_one hU
    have hV_norm : ‖V‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_eq_one hV
    have hVt_norm : ‖Vᵀ‖ ≤ 1 := by
      have hct : ‖Vᴴ‖ = ‖V‖ := by
        rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
        have hadj : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Vᴴ =
            ContinuousLinearMap.adjoint
              ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) V) := by
          ext x i
          exact congrArg (fun v : EuclideanSpace ℝ (Fin (min r n)) ↦ v.ofLp i)
            (DFunLike.congr_fun (Matrix.toEuclideanLin_conjTranspose_eq_adjoint V) x)
        rw [hadj, ContinuousLinearMap.adjoint.norm_map]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hct
      exact hct.le.trans hV_norm
    calc ‖U * Vᵀ‖ ≤ ‖U‖ * ‖Vᵀ‖ := Matrix.l2_opNorm_mul U Vᵀ
      _ ≤ 1 * 1 := mul_le_mul hU_norm hVt_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · conv_lhs =>
      rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
    have hmul : V * (Matrix.diagonal s * Uᵀ) * (U * Vᵀ) = V * Matrix.diagonal s * Vᵀ := by
      calc V * (Matrix.diagonal s * Uᵀ) * (U * Vᵀ)
          = V * Matrix.diagonal s * (Uᵀ * U) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal s * Vᵀ := by rw [hU, Matrix.mul_one]
    rw [hmul, Matrix.trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal, hs_sum]

end Papers.arxiv_2609_23558
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.BlockLindeberg
public import Papers.arxiv_2609_39144.BlockLindebergSetup
public import Papers.arxiv_2609_39144.BlockLinearization
public import Papers.arxiv_2609_39144.GaussianCov
public import Papers.arxiv_2609_39144.JointContraction
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup
public import Papers.arxiv_2609_39144.UniformErgodicity

import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Process.MarkovChain

/-!
# One-Block Gaussian Approximation (`prop:block-defect`, `arxiv-2609.39144`)

Formalization of Section 4 Step 4 (`main.tex` L320--328), Appendix D.6 (`main.tex` L1067--1106),
and Proposition `prop:block-defect` (`main.tex` L198--205) for Junghoon Seo, *Sharp Stationary
Gaussian Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- **Block approximate covariance & telescoping identity (`\eqref{eq:cov-identity}`)**:
  `blockApproxCov`, `blockApproxCov_eq_add_sum`, `blockApproxCov_sub_targetSigma`, and
  `targetSigma_le_blockApproxCov`.
- **Covariance perturbation bound (`\eqref{eq:gauss-cov-bound}`)**:
  `frobNorm_blockApproxCov_sub_targetSigma_le`, `blockCovErrConst`, and
  `wOne_blockApproxCov_targetSigma_le`.
- **Uniform block approximation (`prop:block-defect`)**: `uniformMomentBound`,
  `blockDefectConst`, `wOne_jointSgdKernel_pow_map_fst_le`, and `prop_block_defect`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-! ### 1. Block Covariance Identity and Perturbation Bound -/

section BlockCovariance

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Block Gaussian covariance `Σ_{α,n} := A^n Σ (A^n)ᵀ + ∑_{r=1}^n B_r Σ_M B_rᵀ`. -/
def blockApproxCov (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  blockSmoothCov f P π ξ α n +
    ∑ r ∈ Finset.Icc 1 n, blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ

theorem blockApproxCov_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) :
    blockApproxCov f P π ξ α n =
      blockSmoothCov f P π ξ α n +
        ∑ r ∈ Finset.Icc 1 n, blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ := by
  rfl

/-- Symmetric form `Σ_{α,n} = A^n Σ A^n + α ∑_{j=0}^{n-1} A^j Σ_M A^j`. -/
theorem blockApproxCov_eq_add_sum {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 ≤ α) (n : ℕ) :
    blockApproxCov f P π ξ α n =
      linearStepMatrix f α ^ n * targetSigma f P π ξ * linearStepMatrix f α ^ n +
        α • ∑ j ∈ Finset.range n,
          linearStepMatrix f α ^ j * sigmaM P π ξ * linearStepMatrix f α ^ j := by
  let A := linearStepMatrix f α
  have hA_pow_symm (k : ℕ) : (A ^ k)ᵀ = A ^ k := ((isSymm_linearStepMatrix hf α).pow k).eq
  rw [blockApproxCov_def, blockSmoothCov_def, hA_pow_symm n]
  congr 1
  have hterm : ∀ r ∈ Finset.Icc 1 n,
      blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ =
        α • (A ^ (n - r) * sigmaM P π ξ * A ^ (n - r)) := fun r _ ↦ by
    simp only [blockWeight_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hα0]
    dsimp only [A]
    rw [hA_pow_symm (n - r)]
  rw [Finset.sum_congr rfl hterm, Finset.smul_sum]
  refine Finset.sum_bij (fun r _ ↦ n - r)
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      have h1 := (Finset.mem_Icc.mp hr₁).2
      have h2 := (Finset.mem_Icc.mp hr₂).2
      omega)
    (fun j hj ↦ ⟨n - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun r _ ↦ rfl)

private lemma linearStepMatrix_conj_targetSigma_add {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L M : ℝ} (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    linearStepMatrix f α * targetSigma f P π ξ * linearStepMatrix f α + α • sigmaM P π ξ =
      targetSigma f P π ξ +
        α ^ 2 • (eqHessian f * targetSigma f P π ξ * eqHessian f) := by
  let H := eqHessian f
  let S := targetSigma f P π ξ
  have hlyap : H * S + S * H = sigmaM P π ξ := eqHessian_mul_targetSigma_add hf P π ξ
  have hA : linearStepMatrix f α = 1 - α • H := linearStepMatrix_def f α
  rw [hA, ← hlyap]
  change (1 - α • H) * S * (1 - α • H) + α • (H * S + S * H) = S + α ^ 2 • (H * S * H)
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul, ← sq]
  abel

/-- Exact block covariance difference identity:
`Σ_{α,n} - Σ = α^2 ∑_{j=0}^{n-1} A^j H Σ H A^j`. -/
theorem blockApproxCov_sub_targetSigma {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 ≤ α) (n : ℕ) :
    blockApproxCov f P π ξ α n - targetSigma f P π ξ =
      α ^ 2 • ∑ j ∈ Finset.range n,
        linearStepMatrix f α ^ j * (eqHessian f * targetSigma f P π ξ * eqHessian f) *
          linearStepMatrix f α ^ j := by
  rw [blockApproxCov_eq_add_sum hf P π ξ hα0 n]
  let A := linearStepMatrix f α
  let S := targetSigma f P π ξ
  let SM := sigmaM P π ξ
  let K := eqHessian f * S * eqHessian f
  have hstep := linearStepMatrix_conj_targetSigma_add hf P π ξ α
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow_l : A ^ (k + 1) = A ^ k * A := pow_succ A k
    have hpow_r : A ^ (k + 1) = A * A ^ k := pow_succ' A k
    have hconj : A ^ (k + 1) * S * A ^ (k + 1) + α • (A ^ k * SM * A ^ k) =
        A ^ k * S * A ^ k + α ^ 2 • (A ^ k * K * A ^ k) := by
      calc A ^ (k + 1) * S * A ^ (k + 1) + α • (A ^ k * SM * A ^ k)
          = A ^ k * (A * S * A) * A ^ k + A ^ k * (α • SM) * A ^ k := by
            conv_lhs => arg 1; arg 1; rw [hpow_l]
            conv_lhs => arg 1; arg 2; rw [hpow_r]
            simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
        _ = A ^ k * (A * S * A + α • SM) * A ^ k := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = A ^ k * (S + α ^ 2 • K) * A ^ k := by rw [hstep]
        _ = A ^ k * S * A ^ k + α ^ 2 • (A ^ k * K * A ^ k) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
    rw [Finset.sum_range_succ, smul_add, Finset.sum_range_succ, smul_add]
    have halg : (A ^ (k + 1) * S * A ^ (k + 1) +
          (α • ∑ j ∈ Finset.range k, A ^ j * SM * A ^ j + α • (A ^ k * SM * A ^ k))) - S =
        (A ^ k * S * A ^ k + α • ∑ j ∈ Finset.range k, A ^ j * SM * A ^ j - S) +
          α ^ 2 • (A ^ k * K * A ^ k) := by
      calc (A ^ (k + 1) * S * A ^ (k + 1) +
            (α • ∑ j ∈ Finset.range k, A ^ j * SM * A ^ j + α • (A ^ k * SM * A ^ k))) - S
          = (A ^ (k + 1) * S * A ^ (k + 1) + α • (A ^ k * SM * A ^ k)) +
              (α • ∑ j ∈ Finset.range k, A ^ j * SM * A ^ j - S) := by abel
        _ = (A ^ k * S * A ^ k + α ^ 2 • (A ^ k * K * A ^ k)) +
              (α • ∑ j ∈ Finset.range k, A ^ j * SM * A ^ j - S) := by rw [hconj]
        _ = (A ^ k * S * A ^ k + α • ∑ j ∈ Finset.range k, A ^ j * SM * A ^ j - S) +
              α ^ 2 • (A ^ k * K * A ^ k) := by abel
    rw [halg, ih]

private lemma posSemidef_eqHessian_conj_targetSigma {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L M : ℝ} (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) :
    (eqHessian f * targetSigma f P π ξ * eqHessian f).PosSemidef := by
  have hH_symm : (eqHessian f)ᴴ = eqHessian f := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (isSymm_eqHessian hf).eq
  nth_rw 2 [← hH_symm]
  exact (posDef_targetSigma hf P π ξ hpos).posSemidef.mul_mul_conjTranspose_same (eqHessian f)

/-- Loewner dominance `Σ ⪯ Σ_{α,n}` and positive definiteness of `Σ_{α,n}`. -/
theorem targetSigma_le_blockApproxCov {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) {α : ℝ} (hα0 : 0 ≤ α)
    (n : ℕ) :
    targetSigma f P π ξ ≤ blockApproxCov f P π ξ α n := by
  rw [Matrix.le_iff, blockApproxCov_sub_targetSigma hf P π ξ hα0 n]
  have hK := posSemidef_eqHessian_conj_targetSigma hf P π ξ hpos
  have hterm : ∀ j : ℕ, (linearStepMatrix f α ^ j *
      (eqHessian f * targetSigma f P π ξ * eqHessian f) *
        linearStepMatrix f α ^ j).PosSemidef := fun j ↦ by
    have hA_symm : (linearStepMatrix f α ^ j)ᴴ = linearStepMatrix f α ^ j := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((isSymm_linearStepMatrix hf α).pow j).eq
    nth_rw 2 [← hA_symm]
    exact hK.mul_mul_conjTranspose_same _
  have hsum : (∑ j ∈ Finset.range n, linearStepMatrix f α ^ j *
      (eqHessian f * targetSigma f P π ξ * eqHessian f) *
        linearStepMatrix f α ^ j).PosSemidef := by
    induction Finset.range n using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum.smul (sq_nonneg α)

theorem posDef_blockApproxCov {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) {α : ℝ} (hα0 : 0 ≤ α)
    (n : ℕ) :
    (blockApproxCov f P π ξ α n).PosDef := by
  have hSig := posDef_targetSigma hf P π ξ hpos
  have hsub : (blockApproxCov f P π ξ α n - targetSigma f P π ξ).PosSemidef :=
    Matrix.le_iff.mp (targetSigma_le_blockApproxCov hf P π ξ hpos hα0 n)
  have hadd : (targetSigma f P π ξ + (blockApproxCov f P π ξ α n - targetSigma f P π ξ)
      ).PosSemidef := hSig.posSemidef.add hsub
  rw [add_sub_cancel] at hadd
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hadd.isHermitian, fun x hx ↦ ?_⟩
  have h1 := hSig.dotProduct_mulVec_pos hx
  have h2 := hsub.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1 h2 ⊢
  linarith

private lemma frobNorm_le_sqrt_card_mul_l2_opNorm (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm M ≤ Real.sqrt d * ‖M‖ := by
  have hMMT : frobNorm M ^ 2 = (M * Mᵀ).trace := by
    rw [frobNorm_eq_sqrt_sum_sq, Real.sq_sqrt (by positivity), Matrix.trace]
    simp [Matrix.diag, Matrix.mul_apply, sq]
  have htr : (M * Mᵀ).trace ≤ (d : ℝ) * ‖M‖ ^ 2 := by
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (M * Mᵀ)
    rw [Real.norm_eq_abs, Fintype.card_fin] at h1
    have h2 : ‖M * Mᵀ‖ ≤ ‖M‖ ^ 2 := by
      calc ‖M * Mᵀ‖ ≤ ‖M‖ * ‖Mᵀ‖ := Matrix.l2_opNorm_mul M Mᵀ
        _ = ‖M‖ ^ 2 := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
              sq]
    exact (le_abs_self _).trans
      (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)))
  have hsq : frobNorm M ^ 2 ≤ (Real.sqrt d * ‖M‖) ^ 2 := by
    rw [hMMT, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact htr
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg M)))

private lemma frobNorm_sum_le {ι : Type*} (s : Finset ι)
    (g : ι → Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, frobNorm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm_eq_sqrt_sum_sq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Frobenius norm error bound `‖Σ_{α,n} - Σ‖_F ≤ C_F α`. -/
theorem frobNorm_blockApproxCov_sub_targetSigma_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L M : ℝ} (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef)
    {α T : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {n : ℕ} (hαn : α * (n : ℝ) ≤ T + 1) :
    frobNorm (blockApproxCov f P π ξ α n - targetSigma f P π ξ) ≤
      (T + 1) * Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) * α := by
  have hL0 : 0 ≤ L := hf.hm.le.trans hf.hmL
  have hterm : ∀ j : ℕ,
      frobNorm (linearStepMatrix f α ^ j * (eqHessian f * targetSigma f P π ξ * eqHessian f) *
          linearStepMatrix f α ^ j) ≤
        Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) := fun j ↦ by
    have hop : ‖linearStepMatrix f α ^ j * (eqHessian f * targetSigma f P π ξ * eqHessian f) *
        linearStepMatrix f α ^ j‖ ≤ L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) := by
      have hAj := opNorm_linearStepMatrix_pow_le hf hα0 hαL j
      have hH := opNorm_eqHessian_le hf
      have hSig := opNorm_targetSigma_le hf P π ξ hpos
      have hK : ‖eqHessian f * targetSigma f P π ξ * eqHessian f‖ ≤
          L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) := by
        calc ‖eqHessian f * targetSigma f P π ξ * eqHessian f‖
            ≤ ‖eqHessian f * targetSigma f P π ξ‖ * ‖eqHessian f‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ (‖eqHessian f‖ * ‖targetSigma f P π ξ‖) * ‖eqHessian f‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (L * (‖sigmaM P π ξ‖ / (2 * m))) * L :=
              mul_le_mul (mul_le_mul hH hSig (norm_nonneg _) hL0) hH (norm_nonneg _)
                (mul_nonneg hL0 (div_nonneg (norm_nonneg _) (mul_pos zero_lt_two hf.hm).le))
          _ = L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) := by ring
      calc ‖linearStepMatrix f α ^ j * (eqHessian f * targetSigma f P π ξ * eqHessian f) *
              linearStepMatrix f α ^ j‖
          ≤ ‖linearStepMatrix f α ^ j * (eqHessian f * targetSigma f P π ξ * eqHessian f)‖ *
              ‖linearStepMatrix f α ^ j‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖linearStepMatrix f α ^ j‖ *
              ‖eqHessian f * targetSigma f P π ξ * eqHessian f‖) *
              ‖linearStepMatrix f α ^ j‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * (L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)))) * 1 :=
            mul_le_mul (mul_le_mul hAj hK (norm_nonneg _) zero_le_one) hAj (norm_nonneg _)
              (mul_nonneg zero_le_one
                (mul_nonneg (sq_nonneg L)
                  (div_nonneg (norm_nonneg _) (mul_pos zero_lt_two hf.hm).le)))
        _ = L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) := by ring
    exact (frobNorm_le_sqrt_card_mul_l2_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg d)).trans_eq (by ring))
  rw [blockApproxCov_sub_targetSigma hf P π ξ hα0 n, frobNorm_smul,
    abs_of_nonneg (sq_nonneg α)]
  calc α ^ 2 * frobNorm (∑ j ∈ Finset.range n,
          linearStepMatrix f α ^ j * (eqHessian f * targetSigma f P π ξ * eqHessian f) *
            linearStepMatrix f α ^ j)
      ≤ α ^ 2 * ∑ j ∈ Finset.range n, frobNorm (linearStepMatrix f α ^ j *
            (eqHessian f * targetSigma f P π ξ * eqHessian f) * linearStepMatrix f α ^ j) :=
          mul_le_mul_of_nonneg_left (frobNorm_sum_le _ _) (sq_nonneg α)
    _ ≤ α ^ 2 * ((n : ℝ) * (Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
        calc ∑ j ∈ Finset.range n, _ ≤ ∑ _j ∈ Finset.range n,
              Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (n : ℝ) * (Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m))) := by
              simp [nsmul_eq_mul]
    _ = (α * (n : ℝ)) * (Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m))) * α := by ring
    _ ≤ (T + 1) * Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) * α := by
        have hpos_r : 0 ≤ Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) := by
          have := div_nonneg (norm_nonneg (sigmaM P π ξ)) (mul_pos zero_lt_two hf.hm).le
          positivity
        calc (α * (n : ℝ)) * (Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m))) * α
            ≤ (T + 1) * (Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m))) * α :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hαn hpos_r) hα0
          _ = (T + 1) * Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) * α := by ring

/-- Explicit covariance-perturbation Wasserstein prefactor `C_cov(T)`, depending only on
`d, m, L, T, Σ_M`. -/
def blockCovErrConst {d : ℕ} (m L T : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hd : d = 0 then 0 else
    have : NeZero d := ⟨hd⟩
    by
      classical
      exact if hσ : σM.IsHermitian then
        (T + 1) * Real.sqrt d * L ^ 2 * (‖σM‖ / (2 * m)) /
          (2 * Real.sqrt (hσ.minEigenvalue / (2 * L)))
      else 0

theorem blockCovErrConst_nonneg {d : ℕ} {m L T : ℝ} (hm : 0 < m) (hT : 0 ≤ T)
    (σM : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ blockCovErrConst m L T σM := by
  by_cases hd : d = 0
  · simp [blockCovErrConst, hd]
  · simp only [blockCovErrConst, hd, ↓reduceDIte]
    split_ifs <;> positivity

/-- Gaussian covariance approximation:
`W_1(𝒩(0, Σ_{α,n}), 𝒩(0, Σ)) ≤ blockCovErrConst m L T Σ_M * α`. -/
theorem wOne_blockApproxCov_targetSigma_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef)
    {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (hα1 : α ≤ 1)
    {n : ℕ} (hn : n = Nat.ceil (T / α)) :
    wOne (ProbabilityTheory.multivariateGaussian 0 (blockApproxCov f P π ξ α n))
        (targetGaussian f P π ξ) ≤
      blockCovErrConst m L T (sigmaM P π ξ) * α := by
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  by_cases hd : d = 0
  · subst hd
    have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
      rw [targetGaussian_def]; infer_instance
    have hnn : 0 ≤ blockCovErrConst m L T (sigmaM P π ξ) * α :=
      mul_nonneg (blockCovErrConst_nonneg hf.hm hT _) hα0.le
    rw [wOne_def]
    refine Real.sSup_le ?_ hnn
    rintro r ⟨h, _, rfl⟩
    have hcon : ∀ x : EuclideanSpace ℝ (Fin 0), h x = h 0 := fun x ↦ by
      rw [Subsingleton.elim x 0]
    simp_rw [hcon]
    simp [probReal_univ, hnn]
  · have : NeZero d := ⟨hd⟩
    let lam : ℝ := hpos.isHermitian.minEigenvalue / (2 * L)
    have hlam : 0 < lam := div_pos hpos.minEigenvalue_pos (by positivity)
    have hSig_pd := posDef_targetSigma hf P π ξ hpos
    have hApp_pd := posDef_blockApproxCov hf P π ξ hpos hα0.le n
    have hlo_Sig : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ targetSigma f P π ξ := by
      have h1h : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
          Matrix.transpose_one]
      rw [Matrix.le_iff_forall_inner_toEuclideanLin_le h1h hSig_pd.isHermitian]
      intro x
      have hmin := minEigenvalue_targetSigma_ge hf P π ξ hpos
      have hquad := hSig_pd.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
      have hlam_x : ⟪x, (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x⟫_ℝ =
          lam * ‖x‖ ^ 2 := by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right,
          show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
          real_inner_self_eq_norm_sq]
      rw [hlam_x]
      exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)).trans hquad
    have hlo_App : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ blockApproxCov f P π ξ α n :=
      hlo_Sig.trans (targetSigma_le_blockApproxCov hf P π ξ hpos hα0.le n)
    have hw := wOne_multivariateGaussian_le hlam hApp_pd hSig_pd hlo_App hlo_Sig
    rw [← targetGaussian_def] at hw
    have hfrob := frobNorm_blockApproxCov_sub_targetSigma_le hf P π ξ hpos hα0.le hαL
      (hn ▸ mul_ceil_div_le hT hα0 hα1)
    have hden_pos : 0 < 2 * Real.sqrt lam := by positivity
    have hdiv := div_le_div_of_nonneg_right hfrob hden_pos.le
    have hconst : blockCovErrConst m L T (sigmaM P π ξ) =
        (T + 1) * Real.sqrt d * L ^ 2 * (‖sigmaM P π ξ‖ / (2 * m)) /
          (2 * Real.sqrt lam) := by
      classical
      simp only [blockCovErrConst, hd, ↓reduceDIte, hpos.isHermitian, lam]
    refine hw.trans (hdiv.trans_eq ?_)
    rw [hconst]
    ring

end BlockCovariance

/-! ### 2. Path Law Identification, Uniform Moment Bound, and One-Block Defect -/

section BlockDefect

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

omit [MeasurableSpace Z] in
private lemma scaledPath_eq_scaledIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z)
    (k : ℕ) : scaledPath f ξ α y₀ ω k = scaledIter f ξ α y₀ ω k := by
  induction k with
  | zero => simp [scaledPath_zero, scaledIter_zero]
  | succ k ih => simp [scaledPath_succ, scaledIter_succ, ih]

private lemma map_fst_comp_jointSgdKernel_pow_prod (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hξ : Measurable ξ) (α : ℝ) (n : ℕ)
    (γ : Measure (EuclideanSpace ℝ (Fin d))) :
    (((jointSgdKernel f P ξ α hξ ^ n : Kernel _ _) ∘ₘ (γ.prod π)).map Prod.fst) =
      (γ.prod (TauCeti.Probability.markovChainLaw π P)).map
        (fun q ↦ scaledPath f ξ α q.1 q.2 n) := by
  let K : Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
    jointSgdKernel f P ξ α hξ
  have hpath_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      scaledPath f ξ α q.1 q.2 n) := by
    induction n with
    | zero => simpa [scaledPath_zero] using measurable_fst
    | succ k ih =>
      simp_rw [scaledPath_succ]
      exact ((measurable_scaledStepMap α).comp ih).add
        ((hξ.comp ((measurable_pi_apply k).comp measurable_snd)).const_smul (Real.sqrt α))
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    Measure.bind_apply (hs.preimage measurable_fst) (Kernel.aemeasurable _),
    Measure.map_apply hpath_meas hs,
    Measure.prod_apply (hpath_meas hs),
    MeasureTheory.lintegral_prod _
      (Kernel.measurable_coe (K ^ n) (hs.preimage measurable_fst)).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (measurable_prodMk_left (hpath_meas hs))
      (Kernel.aemeasurable _)]
  refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [K]
  rw [jointSgdKernel_pow_apply, Measure.map_apply
    ((measurable_scaledIter f hξ α y n).prodMk (measurable_pi_apply n))
    (hs.preimage measurable_fst)]
  congr 1
  ext ω
  simp [scaledPath_eq_scaledIter]

private lemma integrable_norm_targetGaussian
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (targetGaussian f P π ξ) := by
  have hprob : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  have hgauss : IsGaussian (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; exact ProbabilityTheory.isGaussian_multivariateGaussian
  have hmom : TauCeti.HasFiniteMoment 1 (targetGaussian f P π ξ) :=
    @hasFiniteMoment_of_isGaussian _ _ _ _ _ _ _ (targetGaussian f P π ξ) hgauss
  exact hmom.integrable_of_lipschitzWith
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      exact abs_norm_sub_norm_le x y)

private lemma norm_toEuclideanLin_le_local (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec M x

private lemma hasFiniteMoment_one_of_integrable_norm {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {φ : Ω → E} (hφ : Measurable φ) (hint : Integrable (fun ω ↦ ‖φ ω‖) μ) :
    TauCeti.HasFiniteMoment 1 (μ.map φ) := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  rw [memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable hφ.aemeasurable]
  refine (memLp_congr_eNorm (measurable_edist_right.comp hφ).aestronglyMeasurable
    hφ.norm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)).2
    (memLp_one_iff_integrable.mpr hint)
  simp [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal (norm_nonneg _)]

private lemma hasFiniteMoment_map_linearPath {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (n : ℕ) :
    TauCeti.HasFiniteMoment 1
      (((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)).map
        (fun q ↦ linearPath f ξ α q.1 q.2 n)) := by
  let ν₀ := (targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)
  have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  have hmeas_lin : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      linearPath f ξ α q.1 q.2 n) := by
    simp_rw [linearPath_eq]
    refine ((LinearMap.continuous_of_finiteDimensional
      (linearStepMatrix f α ^ n).toEuclideanLin).measurable.comp measurable_fst).add ?_
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_smul (Real.sqrt α)
    exact (LinearMap.continuous_of_finiteDimensional _).measurable.comp
      (hnoise.hξ_meas.comp ((measurable_pi_apply i).comp measurable_snd))
  have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖(linearStepMatrix f α ^ n).toEuclideanLin q.1‖) ν₀ :=
    (((integrable_norm_targetGaussian f P π ξ).const_mul ‖linearStepMatrix f α ^ n‖).mono'
      ((LinearMap.continuous_of_finiteDimensional _).measurable.norm.aestronglyMeasurable)
      (ae_of_all _ fun y₀ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_toEuclideanLin_le_local (linearStepMatrix f α ^ n) y₀)).comp_fst _
  have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖Real.sqrt α • ∑ i ∈ Finset.range n,
        (linearStepMatrix f α ^ (n - 1 - i)).toEuclideanLin (ξ (q.2 i))‖) ν₀ := by
    let C₂ : ℝ := Real.sqrt α * ∑ i ∈ Finset.range n,
      ‖linearStepMatrix f α ^ (n - 1 - i)‖ * b
    refine Integrable.of_bound
      ((Finset.measurable_sum _ fun i _ ↦
        (LinearMap.continuous_of_finiteDimensional _).measurable.comp
          (hnoise.hξ_meas.comp ((measurable_pi_apply i).comp measurable_snd))).const_smul
        (Real.sqrt α)).norm.aestronglyMeasurable C₂ (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
    dsimp only [C₂]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (norm_toEuclideanLin_le_local (linearStepMatrix f α ^ (n - 1 - i)) (ξ (q.2 i))).trans
        (mul_le_mul_of_nonneg_left (hnoise.hξ_bdd (q.2 i)) (norm_nonneg _))) (Real.sqrt_nonneg α)
  have hint_norm : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖linearPath f ξ α q.1 q.2 n‖) ν₀ := by
    refine (h1.add h2).mono' hmeas_lin.norm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), linearPath_eq]
    exact norm_add_le _ _
  exact hasFiniteMoment_one_of_integrable_norm hmeas_lin hint_norm

private lemma hasFiniteMoment_map_weightedMartSum {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (n : ℕ) :
    TauCeti.HasFiniteMoment 1
      (((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)).map
        (fun q ↦ (linearStepMatrix f α ^ n).toEuclideanLin q.1 +
          weightedMartSum f P ξ α n q.2)) := by
  let ν₀ := (targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)
  have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  have hmeas_M : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      (linearStepMatrix f α ^ n).toEuclideanLin q.1 + weightedMartSum f P ξ α n q.2) :=
    ((LinearMap.continuous_of_finiteDimensional _).measurable.comp measurable_fst).add
      ((measurable_weightedMartSum f hnoise α n).comp measurable_snd)
  have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖(linearStepMatrix f α ^ n).toEuclideanLin q.1‖) ν₀ :=
    (((integrable_norm_targetGaussian f P π ξ).const_mul ‖linearStepMatrix f α ^ n‖).mono'
      ((LinearMap.continuous_of_finiteDimensional _).measurable.norm.aestronglyMeasurable)
      (ae_of_all _ fun y₀ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_toEuclideanLin_le_local (linearStepMatrix f α ^ n) y₀)).comp_fst _
  have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖weightedMartSum f P ξ α n q.2‖) ν₀ := by
    let vV : ℝ := noiseCorrectorBound b C_Z ρ
    let C₂ : ℝ := ∑ r ∈ Finset.Icc 1 n, ‖blockWeight f α n r‖ * (2 * vV)
    refine Integrable.of_bound
      ((measurable_weightedMartSum f hnoise α n).comp measurable_snd).norm.aestronglyMeasurable
      C₂ (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), weightedMartSum_def]
    dsimp only [C₂, vV]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    exact (norm_toEuclideanLin_le_local (blockWeight f α n r)
        (martingaleDiff P ξ q.2 (r - 1))).trans
      (mul_le_mul_of_nonneg_left (norm_martingaleDiff_le hnoise q.2 (r - 1)) (norm_nonneg _))
  have hint_norm : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖(linearStepMatrix f α ^ n).toEuclideanLin q.1 + weightedMartSum f P ξ α n q.2‖) ν₀ := by
    refine (h1.add h2).mono' hmeas_M.norm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_add_le _ _
  exact hasFiniteMoment_one_of_integrable_norm hmeas_M hint_norm

/-- Uniform upper bound on `blockMomentBound f P π ξ T` depending only on `d, m, b, C_Z, ρ, T`
and `Σ_M`. -/
def uniformMomentBound {d : ℕ} (m b C_Z ρ T : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (d : ℝ) * (‖σM‖ / (2 * m)) + (T + 1) * (b ^ 2 + 4 * b ^ 2 * C_Z * ρ / (1 - ρ))

theorem uniformMomentBound_nonneg {d : ℕ} {m b C_Z ρ T : ℝ} (hm : 0 < m)
    (hCZ : 0 ≤ C_Z) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hT : 0 ≤ T)
    (σM : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ uniformMomentBound m b C_Z ρ T σM := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hρ0 : 0 ≤ ρ := hρ.1.le
  rw [uniformMomentBound]
  positivity

theorem blockMomentBound_le_uniformMomentBound {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {T : ℝ} (hT : 0 ≤ T) :
    blockMomentBound f P π ξ T ≤ uniformMomentBound m b C_Z ρ T (sigmaM P π ξ) := by
  have htr : (targetSigma f P π ξ).trace ≤ (d : ℝ) * (‖sigmaM P π ξ‖ / (2 * m)) := by
    have hnorm := Matrix.norm_trace_le_card_mul_l2_opNorm (targetSigma f P π ξ)
    rw [Real.norm_eq_abs, Fintype.card_fin] at hnorm
    have hop := opNorm_targetSigma_le hf P π ξ hpos
    exact (le_abs_self _).trans (hnorm.trans (mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg d)))
  have hgam : (T + 1) * cGamma P π ξ ≤
      (T + 1) * (b ^ 2 + 4 * b ^ 2 * C_Z * ρ / (1 - ρ)) :=
    mul_le_mul_of_nonneg_left (cGamma_le hnoise) (by linarith)
  rw [blockMomentBound_def, uniformMomentBound]
  exact add_le_add htr hgam

private lemma measurable_prod_scaledPath (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) (α : ℝ) (n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ scaledPath f ξ α q.1 q.2 n) := by
  induction n with
  | zero => simpa [scaledPath_zero] using measurable_fst
  | succ k ih =>
    simp_rw [scaledPath_succ]
    exact ((measurable_scaledStepMap α).comp ih).add
      ((hξ.comp ((measurable_pi_apply k).comp measurable_snd)).const_smul (Real.sqrt α))

private lemma measurable_prod_linearPath (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) (α : ℝ) (n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ linearPath f ξ α q.1 q.2 n) := by
  simp_rw [linearPath_eq]
  refine ((LinearMap.continuous_of_finiteDimensional
    (linearStepMatrix f α ^ n).toEuclideanLin).measurable.comp measurable_fst).add ?_
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_smul (Real.sqrt α)
  exact (LinearMap.continuous_of_finiteDimensional _).measurable.comp
    (hξ.comp ((measurable_pi_apply i).comp measurable_snd))

private lemma integrable_norm_scaledPath_sub_linearPath
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (n : ℕ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        ‖scaledPath f ξ α q.1 q.2 n - linearPath f ξ α q.1 q.2 n‖)
      ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) := by
  let ν₀ := (targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)
  have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  have hy_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ ‖q.1‖) ν₀ :=
    (integrable_norm_targetGaussian f P π ξ).comp_fst _
  have hmeas_s := measurable_prod_scaledPath f hnoise.hξ_meas α n
  have hmeas_l := measurable_prod_linearPath f hnoise.hξ_meas α n
  have hmα0 : 0 ≤ 1 - m * α := by
    have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
    have hmα1 : m * α ≤ 1 :=
      (mul_le_mul_of_nonneg_right hf.hmL hα0).trans
        ((mul_le_mul_of_nonneg_left hαL hL.le).trans_eq (mul_inv_cancel₀ hL.ne'))
    linarith
  have hpow1 : (1 - m * α) ^ n ≤ 1 := pow_le_one₀ hmα0 (by nlinarith [hf.hm, hα0])
  let C_l : ℝ := Real.sqrt α * ∑ i ∈ Finset.range n, ‖linearStepMatrix f α ^ (n - 1 - i)‖ * b
  let C₀ : ℝ := (n : ℝ) * (b * Real.sqrt α) + C_l
  have hdom_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      (1 + ‖linearStepMatrix f α ^ n‖) * ‖q.1‖ + C₀) ν₀ :=
    (hy_int.const_mul (1 + ‖linearStepMatrix f α ^ n‖)).add (integrable_const C₀)
  refine hdom_int.mono' (hmeas_s.sub hmeas_l).norm.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  have hs_le : ‖scaledPath f ξ α q.1 q.2 n‖ ≤ ‖q.1‖ + (n : ℝ) * (b * Real.sqrt α) := by
    rw [scaledPath_eq_scaledIter]
    have h1 := norm_scaledIter_le hf ξ hnoise.hξ_bdd hα0 hαL q.1 q.2 n
    have h2 : (1 - m * α) ^ n * ‖q.1‖ ≤ 1 * ‖q.1‖ :=
      mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _)
    linarith
  have hl_le : ‖linearPath f ξ α q.1 q.2 n‖ ≤ ‖linearStepMatrix f α ^ n‖ * ‖q.1‖ + C_l := by
    rw [linearPath_eq]
    dsimp only [C_l]
    refine (norm_add_le _ _).trans (add_le_add (norm_toEuclideanLin_le_local _ q.1) ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (norm_toEuclideanLin_le_local (linearStepMatrix f α ^ (n - 1 - i)) (ξ (q.2 i))).trans
        (mul_le_mul_of_nonneg_left (hnoise.hξ_bdd (q.2 i)) (norm_nonneg _))) (Real.sqrt_nonneg α)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  dsimp only [Pi.add_apply, C₀, C_l] at hl_le ⊢
  linarith [norm_sub_le (scaledPath f ξ α q.1 q.2 n) (linearPath f ξ α q.1 q.2 n)]

/-- Explicit one-block Wasserstein-1 defect prefactor `C_T`, depending only on
`d, m, L, M, b, C_Z, ρ, T`, and `Σ_M`. -/
def blockDefectConst {d : ℕ} (m L M b C_Z ρ T : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  M * uniformMomentBound m b C_Z ρ T σM / (2 * m) +
    noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) +
    blockLindebergConst L b C_Z ρ T σM +
    blockCovErrConst m L T σM

theorem blockDefectConst_def {d : ℕ} (m L M b C_Z ρ T : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) :
    blockDefectConst m L M b C_Z ρ T σM =
      M * uniformMomentBound m b C_Z ρ T σM / (2 * m) +
        noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) +
        blockLindebergConst L b C_Z ρ T σM +
        blockCovErrConst m L T σM := by rfl

theorem blockDefectConst_nonneg {d : ℕ} {m L M b C_Z ρ T : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hM : 0 ≤ M) (_hb : 0 ≤ b) (hCZ : 0 ≤ C_Z) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hT : 0 ≤ T)
    {σM : Matrix (Fin d) (Fin d) ℝ} (hpos : σM.PosDef) :
    0 ≤ blockDefectConst m L M b C_Z ρ T σM := by
  have hL : 0 < L := lt_of_lt_of_le hm hmL
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1 : 0 ≤ uniformMomentBound m b C_Z ρ T σM :=
    uniformMomentBound_nonneg hm hCZ hρ hT σM
  have h2 : 0 ≤ noiseCorrectorBound b C_Z ρ := by rw [noiseCorrectorBound_def]; positivity
  have h3 : 0 ≤ blockLindebergConst L b C_Z ρ T σM :=
    blockLindebergConst_nonneg hL _hb hCZ hρ hT hpos
  have h4 : 0 ≤ blockCovErrConst m L T σM := blockCovErrConst_nonneg hm hT σM
  rw [blockDefectConst_def]
  positivity

/-- Explicit one-block Gaussian approximation: for `T > 0`, `0 < α ≤ min (2 L)⁻¹ 1`, and
`n = ⌈T / α⌉`, starting from `γ ⊗ π` gives
`W_1(Law(Y_n), γ) ≤ blockDefectConst m L M b C_Z ρ T Σ_M * √α`. -/
theorem wOne_jointSgdKernel_pow_map_fst_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {T α : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα2L : α ≤ (2 * L)⁻¹) (hα1 : α ≤ 1)
    {n : ℕ} (hn : n = Nat.ceil (T / α)) :
    wOne ((((jointSgdKernel f P ξ α hnoise.hξ_meas ^ n : Kernel _ _) ∘ₘ
          ((targetGaussian f P π ξ).prod π)).map Prod.fst))
        (targetGaussian f P π ξ) ≤
      blockDefectConst m L M b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α := by
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  have hαL : α ≤ L⁻¹ := hα2L.trans ((inv_le_inv₀ (by positivity) hL).mpr (by linarith))
  have hn_pos : 1 ≤ n := hn ▸ Nat.ceil_pos.mpr (div_pos hT hα0)
  let γ := targetGaussian f P π ξ
  let μZ := TauCeti.Probability.markovChainLaw π P
  let ν₀ := γ.prod μZ
  have : IsProbabilityMeasure γ := by dsimp only [γ]; rw [targetGaussian_def]; infer_instance
  have hγ_gauss : IsGaussian γ := by
    dsimp only [γ]; rw [targetGaussian_def]; exact ProbabilityTheory.isGaussian_multivariateGaussian
  let φ₁ : EuclideanSpace ℝ (Fin d) × (ℕ → Z) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ scaledPath f ξ α q.1 q.2 n
  let φ₂ : EuclideanSpace ℝ (Fin d) × (ℕ → Z) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ linearPath f ξ α q.1 q.2 n
  let φ₃ : EuclideanSpace ℝ (Fin d) × (ℕ → Z) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (linearStepMatrix f α ^ n).toEuclideanLin q.1 + weightedMartSum f P ξ α n q.2
  let μ₁ := ν₀.map φ₁
  let μ₂ := ν₀.map φ₂
  let μ₃ := ν₀.map φ₃
  let μ₄ := ProbabilityTheory.multivariateGaussian 0 (blockApproxCov f P π ξ α n)
  let μ₅ := γ
  have hφ₁ : Measurable φ₁ := measurable_prod_scaledPath f hnoise.hξ_meas α n
  have hφ₂ : Measurable φ₂ := measurable_prod_linearPath f hnoise.hξ_meas α n
  have hφ₃ : Measurable φ₃ :=
    ((LinearMap.continuous_of_finiteDimensional _).measurable.comp measurable_fst).add
      ((measurable_weightedMartSum f hnoise α n).comp measurable_snd)
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hφ₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hφ₂.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ₃ :=
    (Measure.isProbabilityMeasure_map_iff hφ₃.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ₄ := by dsimp only [μ₄]; infer_instance
  have hlaw_eq :
      ((((jointSgdKernel f P ξ α hnoise.hξ_meas ^ n : Kernel _ _) ∘ₘ
          (γ.prod π)).map Prod.fst)) = μ₁ :=
    map_fst_comp_jointSgdKernel_pow_prod f P π ξ hnoise.hξ_meas α n γ
  have hmom₁ : TauCeti.HasFiniteMoment 1 μ₁ := by
    rw [← hlaw_eq]
    exact hasFiniteMoment_map_fst_of_hasFiniteFirstYMoment
      (hasFiniteFirstYMoment_comp_jointSgdKernel_pow hf hnoise hα0.le hαL n
        (hasFiniteFirstYMoment_prod (@hasFiniteMoment_of_isGaussian _ _ _ _ _ _ _ γ hγ_gauss)))
  have hmom₂ : TauCeti.HasFiniteMoment 1 μ₂ := hasFiniteMoment_map_linearPath hnoise α n
  have hmom₃ : TauCeti.HasFiniteMoment 1 μ₃ := hasFiniteMoment_map_weightedMartSum hnoise α n
  have hmom₄ : TauCeti.HasFiniteMoment 1 μ₄ := hasFiniteMoment_of_isGaussian μ₄
  have hmom₅ : TauCeti.HasFiniteMoment 1 μ₅ :=
    @hasFiniteMoment_of_isGaussian _ _ _ _ _ _ _ μ₅ hγ_gauss
  have hw₁₂ : wOne μ₁ μ₂ ≤
      M * uniformMomentBound m b C_Z ρ T (sigmaM P π ξ) / (2 * m) * Real.sqrt α := by
    have hint := integrable_norm_scaledPath_sub_linearPath hf hnoise hα0.le hαL n
    have hwd := wOne_le_integral_norm_sub hφ₁.aemeasurable hφ₂.aemeasurable hmom₁ hmom₂ hint
    have hnl := integral_norm_scaledPath_sub_linearPath_le_of_ceil hf hnoise hpos hT.le hα0 hαL
      hα1 hn
    have hmb := blockMomentBound_le_uniformMomentBound hf hnoise hpos hT.le
    refine hwd.trans (hnl.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmb hf.hM)
        (mul_pos zero_lt_two hf.hm).le) (Real.sqrt_nonneg α)
  have hw₂₃ : wOne μ₂ μ₃ ≤
      noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) * Real.sqrt α := by
    have hsub : ∀ q : EuclideanSpace ℝ (Fin d) × (ℕ → Z),
        φ₂ q - φ₃ q = coboundaryRem f P ξ α n q.2 := fun q ↦ by
      dsimp only [φ₂, φ₃]
      rw [linearPath_eq_martingaleSum_add_coboundaryRem f hnoise α q.1 q.2 hn_pos,
        weightedMartSum_def]
      abel
    have hcob_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        ‖φ₂ q - φ₃ q‖) := by
      simp_rw [hsub]
      exact ((measurable_coboundaryRem f hnoise α n).comp measurable_snd).norm
    have hcob_bdd : ∀ q : EuclideanSpace ℝ (Fin d) × (ℕ → Z),
        ‖φ₂ q - φ₃ q‖ ≤ noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) * Real.sqrt α :=
      fun q ↦ by
        rw [hsub q]
        exact norm_coboundaryRem_le_of_ceil hf hnoise hT hα0 hαL hα1 hn q.2
    have hcob_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ ‖φ₂ q - φ₃ q‖) ν₀ :=
      Integrable.of_bound hcob_meas.aestronglyMeasurable
        (noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) * Real.sqrt α)
        (ae_of_all _ fun q ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hcob_bdd q)
    refine (wOne_le_integral_norm_sub hφ₂.aemeasurable hφ₃.aemeasurable hmom₂ hmom₃
      hcob_int).trans ?_
    exact (integral_mono hcob_int (integrable_const _) hcob_bdd).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hw₃₄ : wOne μ₃ μ₄ ≤ blockLindebergConst L b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α := by
    simpa only [μ₃, μ₄, φ₃, blockApproxCov_def] using
      wOne_martingaleSum_multivariateGaussian_le hf hnoise hpos hT.le hα0 hα2L hα1 hn
  have hw₄₅ : wOne μ₄ μ₅ ≤ blockCovErrConst m L T (sigmaM P π ξ) * Real.sqrt α := by
    have hw := wOne_blockApproxCov_targetSigma_le hf P π ξ hpos hT.le hα0 hαL hα1 hn
    have hsqrt_le : Real.sqrt α ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα1
    have hα_sqrt : α ≤ Real.sqrt α := by
      calc α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα0.le).symm
        _ ≤ 1 * Real.sqrt α := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg α)
        _ = Real.sqrt α := one_mul _
    exact hw.trans (mul_le_mul_of_nonneg_left hα_sqrt
      (blockCovErrConst_nonneg hf.hm hT.le _))
  rw [hlaw_eq]
  calc wOne μ₁ μ₅ ≤ wOne μ₁ μ₂ + wOne μ₂ μ₅ := wOne_triangle μ₁ μ₂ μ₅ hmom₁ hmom₂ hmom₅
    _ ≤ wOne μ₁ μ₂ + (wOne μ₂ μ₃ + wOne μ₃ μ₅) :=
        add_le_add le_rfl (wOne_triangle μ₂ μ₃ μ₅ hmom₂ hmom₃ hmom₅)
    _ ≤ wOne μ₁ μ₂ + (wOne μ₂ μ₃ + (wOne μ₃ μ₄ + wOne μ₄ μ₅)) :=
        add_le_add le_rfl (add_le_add le_rfl (wOne_triangle μ₃ μ₄ μ₅ hmom₃ hmom₄ hmom₅))
    _ ≤ M * uniformMomentBound m b C_Z ρ T (sigmaM P π ξ) / (2 * m) * Real.sqrt α +
          (noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) * Real.sqrt α +
            (blockLindebergConst L b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α +
              blockCovErrConst m L T (sigmaM P π ξ) * Real.sqrt α)) :=
        add_le_add hw₁₂ (add_le_add hw₂₃ (add_le_add hw₃₄ hw₄₅))
    _ = blockDefectConst m L M b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α := by
        rw [blockDefectConst_def]; ring

/-- One-block Gaussian approximation: for every fixed `T > 0`, there exist `C_T ≥ 0` and
`α_T > 0` such that starting `(Y_0, Z_0) ~ γ ⊗ π` and running `n = ⌈T / α⌉` steps of
`jointSgdKernel` satisfies `W_1(Law(Y_n), γ) ≤ C_T √α` for all `0 < α ≤ α_T`. -/
theorem prop_block_defect {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {T : ℝ} (hT : 0 < T) :
    ∃ C_T ≥ 0, ∃ α_T > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α_T,
      wOne ((((jointSgdKernel f P ξ α hnoise.hξ_meas ^ Nat.ceil (T / α) : Kernel _ _) ∘ₘ
            ((targetGaussian f P π ξ).prod π)).map Prod.fst))
          (targetGaussian f P π ξ) ≤
        C_T * Real.sqrt α := by
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  refine ⟨blockDefectConst m L M b C_Z ρ T (sigmaM P π ξ),
    blockDefectConst_nonneg hf.hm hf.hmL hf.hM (b_nonneg hnoise) (C_Z_nonneg hnoise)
      hnoise.hρ hT.le hpos,
    min (2 * L)⁻¹ 1, by positivity, fun α hα ↦ ?_⟩
  exact wOne_jointSgdKernel_pow_map_fst_le hf hnoise hpos hT hα.1
    (hα.2.trans (min_le_left _ _)) (hα.2.trans (min_le_right _ _)) rfl

end BlockDefect

end Papers.arxiv_2609_39144

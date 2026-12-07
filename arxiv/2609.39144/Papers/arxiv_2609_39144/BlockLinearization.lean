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

public import Papers.arxiv_2609_39144.Setup
public import Papers.arxiv_2609_39144.UniformErgodicity

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Linearization, Finite-Block Moment Bounds, and Weighted Coboundary Decomposition

Formalization of Section 4 Steps 1--2 (`main.tex` L258--298), Appendix D.1--D.2
(`\label{app:block-proof}`, `main.tex` L791--904), and the lower Loewner bound in Appendix D.3
(`main.tex` L913--915) of Junghoon Seo, *Sharp Stationary Gaussian Approximation for
Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- **Linearized drift matrix & block weights (`\eqref{eq:B-def}`, `main.tex` L798, L869--884,
  L913)**: `linearStepMatrix`, `blockWeight`, `blockWeight_sub`, spectral and
  `ℓ²`-operator-norm bounds, and lower Loewner bounds `(1 - α L)^j I_d ⪯ A^j` and
  `exp(-2 L α j) I_d ⪯ A^j`.
- **Scaled nonlinear & linearized paths (`\eqref{eq:scaled-rec}`,
  `\eqref{eq:linearization-local}`)**: `scaledPath`, `linearPath`, `linearPath_eq`, and
  `norm_scaledStepMap_sub_linearStepMatrix_le`.
- **Block second-moment & nonlinear-to-linear bounds (`\eqref{eq:linear-second}`,
  `\eqref{eq:nonlin-linear}`)**: `blockMomentBound`, `mul_ceil_div_le`,
  `integral_norm_linearPath_sq_le`, `integral_norm_scaledPath_sub_linearPath_le`, and `_of_ceil`
  specializations.
- **Weighted martingale--coboundary decomposition (`\eqref{eq:weighted-summation-parts}`,
  `\eqref{eq:L-decomp}`, `\eqref{eq:cob-bound}`)**: `coboundaryRem`,
  `linearPath_eq_martingaleSum_add_coboundaryRem`, and `norm_coboundaryRem_le`.

## Source correspondence

- Section 4 Steps 1--2 (`main.tex` L258--298): `\eqref{eq:main-linearization}` (`L271`),
  `\eqref{eq:main-nonlinear}` (`L281`), and `\eqref{eq:main-coboundary}` (`L298`).
- Appendix D.1--D.3 (`app:block-proof`, `main.tex` L791--915): `\eqref{eq:linearization-local}`
  (`L820`), `\eqref{eq:linear-second}` (`L844`), `\eqref{eq:nonlin-linear}` (`L860`),
  `\eqref{eq:B-def}` (`L871`), `\eqref{eq:weighted-summation-parts}` (`L878`),
  `\eqref{eq:L-decomp}` (`L888`), `\eqref{eq:cob-bound}` (`L901`), and the exponential Loewner
  bound (`L913--915`), together with `\eqref{eq:scaled-rec}` (`L186`).

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Gradient InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-! ### 1. Linearized Matrix, Block Weights, and Spectral / Loewner Bounds -/

section LinearizedMatrix

variable {d : ℕ}

/-- Linearized Euler update matrix `A := I_d - α H` around `x⋆`. -/
def linearStepMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - α • eqHessian f

theorem linearStepMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    linearStepMatrix f α = 1 - α • eqHessian f := by rfl

theorem isSymm_linearStepMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (α : ℝ) : (linearStepMatrix f α).IsSymm := by
  rw [linearStepMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, (isSymm_eqHessian hf).eq]

theorem isHermitian_linearStepMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (α : ℝ) : (linearStepMatrix f α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_linearStepMatrix hf α)

/-- Matrix weight `B_r := √α A^{n - r}` appearing in the martingale--coboundary sum. -/
def blockWeight (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (n r : ℕ) :
    Matrix (Fin d) (Fin d) ℝ := Real.sqrt α • linearStepMatrix f α ^ (n - r)

theorem blockWeight_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (n r : ℕ) :
    blockWeight f α n r = Real.sqrt α • linearStepMatrix f α ^ (n - r) := by rfl

theorem blockWeight_self (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (n : ℕ) :
    blockWeight f α n n = Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [blockWeight_def]

theorem blockWeight_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (n : ℕ) :
    blockWeight f α n 1 = Real.sqrt α • linearStepMatrix f α ^ (n - 1) := by rfl

/-- Successive block-weight difference `B_{r+1} - B_r = α^{3/2} A^{n - r - 1} H`. -/
theorem blockWeight_sub (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) {n r : ℕ} (hrn : r < n) :
    blockWeight f α n (r + 1) - blockWeight f α n r =
      (α * Real.sqrt α) • (linearStepMatrix f α ^ (n - r - 1) * eqHessian f) := by
  let P := linearStepMatrix f α ^ (n - r - 1)
  have hpow : linearStepMatrix f α ^ (n - r) = P * linearStepMatrix f α := by
    rw [← pow_succ, show n - r - 1 + 1 = n - r by omega]
  have hfac : P - P * linearStepMatrix f α = P * (α • eqHessian f) := by
    rw [show P - P * linearStepMatrix f α = P * (1 - linearStepMatrix f α) by
      rw [Matrix.mul_sub, Matrix.mul_one], linearStepMatrix_def, sub_sub_cancel]
  rw [blockWeight_def, blockWeight_def, show n - (r + 1) = n - r - 1 by omega, hpow, ← smul_sub,
    hfac, Matrix.mul_smul, smul_smul, mul_comm (Real.sqrt α) α]

private lemma toEuclideanLin_linearStepMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (linearStepMatrix f α).toEuclideanLin v = v - α • (eqHessian f).toEuclideanLin v := by
  rw [linearStepMatrix_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma eigenvalues_linearStepMatrix_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (i : Fin d) :
    1 - α * L ≤ (isHermitian_linearStepMatrix hf α).eigenvalues i ∧
      (isHermitian_linearStepMatrix hf α).eigenvalues i ≤ 1 - m * α := by
  let hA := isHermitian_linearStepMatrix hf α; let v := hA.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have h1 : ⟪v, (linearStepMatrix f α).toEuclideanLin v⟫_ℝ = hA.eigenvalues i := by
    rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hA i, inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one]; rfl
  have heig : hA.eigenvalues i = 1 - α * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
    rw [← h1, toEuclideanLin_linearStepMatrix_apply, inner_sub_right,
      real_inner_self_eq_norm_sq, hv, one_pow, inner_smul_right]
  have hb := inner_hessianOperator_bounds hf (minimizer f) v
  rw [show TauCeti.hessianOperator f (minimizer f) v = (eqHessian f).toEuclideanLin v by
    rw [eqHessian_def]; exact (congrArg (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) ↦ T v) (toEuclideanLin_hessianMatrix f (minimizer f))).symm,
    hv, one_pow, mul_one, mul_one] at hb
  rw [heig]; exact ⟨by nlinarith, by nlinarith⟩

private lemma mul_L_le_one {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hαL : α ≤ L⁻¹) : α * L ≤ 1 :=
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  (mul_le_mul_of_nonneg_right hαL hL.le).trans_eq (inv_mul_cancel₀ hL.ne')

private lemma mul_m_le_one {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) : m * α ≤ 1 :=
  (mul_le_mul_of_nonneg_right hf.hmL hα0).trans <| by rw [mul_comm L α]; exact mul_L_le_one hf hαL

private lemma opNorm_mul_le_of_le_one {A B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ c) : ‖A * B‖ ≤ c :=
  (Matrix.l2_opNorm_mul A B).trans <| by
    simpa only [one_mul] using mul_le_mul hA hB (norm_nonneg B) zero_le_one

theorem one_sub_mul_L_le_eigenvalues_linearStepMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L M : ℝ} (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (i : Fin d) :
    1 - α * L ≤ (isHermitian_linearStepMatrix hf α).eigenvalues i :=
  (eigenvalues_linearStepMatrix_bounds hf hα0 i).1

theorem eigenvalues_linearStepMatrix_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (i : Fin d) :
    (isHermitian_linearStepMatrix hf α).eigenvalues i ≤ 1 - m * α :=
  (eigenvalues_linearStepMatrix_bounds hf hα0 i).2

theorem eigenvalues_linearStepMatrix_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (i : Fin d) :
    0 ≤ (isHermitian_linearStepMatrix hf α).eigenvalues i := by
  have := mul_L_le_one hf hαL; linarith [one_sub_mul_L_le_eigenvalues_linearStepMatrix hf hα0 i]

theorem smul_one_le_linearStepMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) :
    (1 - α * L) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ linearStepMatrix f α := by
  rw [Matrix.le_iff, linearStepMatrix_def, show (1 - α • eqHessian f) -
    (1 - α * L) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      α • (L • (1 : Matrix (Fin d) (Fin d) ℝ) - eqHessian f) by ext i j; simp [sub_smul]; ring]
  exact (Matrix.le_iff.mp (eqHessian_le_L hf)).smul hα0

theorem posSemidef_linearStepMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) :
    (linearStepMatrix f α).PosSemidef := by
  simpa only [add_sub_cancel] using (Matrix.PosSemidef.one.smul
    (sub_nonneg.mpr (mul_L_le_one hf hαL))).add
    (Matrix.le_iff.mp (smul_one_le_linearStepMatrix hf hα0))

theorem posSemidef_linearStepMatrix_pow {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (j : ℕ) :
    (linearStepMatrix f α ^ j).PosSemidef := (posSemidef_linearStepMatrix hf hα0 hαL).pow j

theorem opNorm_linearStepMatrix_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) :
    ‖linearStepMatrix f α‖ ≤ 1 - m * α := by
  have hmα1 := mul_m_le_one hf hα0 hαL; by_cases hd : d = 0
  · subst hd; rw [show linearStepMatrix f α = 0 from Subsingleton.elim _ _, norm_zero]; linarith
  · have : NeZero d := ⟨hd⟩
    rw [(posSemidef_linearStepMatrix hf hα0 hαL).l2_opNorm_eq_maxEigenvalue,
      (isHermitian_linearStepMatrix hf α).maxEigenvalue_eq_sSup_range]
    exact csSup_le (Set.range_nonempty _)
      (fun _ ⟨i, h⟩ ↦ h ▸ eigenvalues_linearStepMatrix_le hf hα0 i)

theorem opNorm_linearStepMatrix_pow_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (j : ℕ) :
    ‖linearStepMatrix f α ^ j‖ ≤ 1 := by
  have h1 : ‖linearStepMatrix f α‖ ≤ 1 :=
    (opNorm_linearStepMatrix_le hf hα0 hαL).trans (by linarith [mul_nonneg hf.hm.le hα0])
  induction j with
  | zero => rw [pow_zero]; exact Matrix.l2_opNorm_one_le
  | succ k ih => rw [pow_succ]; exact opNorm_mul_le_of_le_one ih h1

theorem norm_blockWeight_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (n r : ℕ) :
    ‖blockWeight f α n r‖ ≤ Real.sqrt α := by
  rw [blockWeight_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (opNorm_linearStepMatrix_pow_le hf hα0 hαL (n - r)) (Real.sqrt_nonneg α)

private lemma mul_sqrt_eq_rpow_three_halves {α : ℝ} (hα0 : 0 ≤ α) :
    α * Real.sqrt α = α ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hα_pos,
      Real.rpow_one]

theorem norm_blockWeight_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {n r : ℕ}
    (hrn : r < n) : ‖blockWeight f α n (r + 1) - blockWeight f α n r‖ ≤ L * α ^ (3 / 2 : ℝ) := by
  rw [blockWeight_sub f α hrn, norm_smul, Real.norm_of_nonneg (mul_nonneg hα0 (Real.sqrt_nonneg α)),
    mul_sqrt_eq_rpow_three_halves hα0]
  exact (mul_le_mul_of_nonneg_left (opNorm_mul_le_of_le_one
    (opNorm_linearStepMatrix_pow_le hf hα0 hαL _) (opNorm_eqHessian_le hf))
    (Real.rpow_nonneg hα0 _)).trans_eq (mul_comm _ _)

theorem pow_smul_one_le_linearStepMatrix_pow {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (j : ℕ) :
    (1 - α * L) ^ j • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ linearStepMatrix f α ^ j := by
  have hc0 : 0 ≤ 1 - α * L := sub_nonneg.mpr (mul_L_le_one hf hαL)
  let hA := isHermitian_linearStepMatrix hf α
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hA.eigenvectorUnitary
  have hpow : linearStepMatrix f α ^ j = e (Matrix.diagonal fun i ↦ hA.eigenvalues i ^ j) := by
    have hspec : linearStepMatrix f α = e (Matrix.diagonal hA.eigenvalues) := by
      simpa only [e, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hA.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← map_pow, Matrix.diagonal_pow]; rfl
  have hsmul : (1 - α * L) ^ j • (1 : Matrix (Fin d) (Fin d) ℝ) =
      e (Matrix.diagonal fun _ ↦ (1 - α * L) ^ j) := by
    rw [← map_one e, ← map_smul]; congr 1; ext a b; by_cases hab : a = b <;> simp [hab]
  rw [Matrix.le_iff, hpow, hsmul, ← map_sub, show Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ j) -
      Matrix.diagonal (fun _ ↦ (1 - α * L) ^ j) = Matrix.diagonal (fun i ↦
        hA.eigenvalues i ^ j - (1 - α * L) ^ j) by ext a b; by_cases hab : a = b <;> simp [hab],
    Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr
    (pow_le_pow_left₀ hc0 (one_sub_mul_L_le_eigenvalues_linearStepMatrix hf hα0 i) j)
    ).mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  let t : ℝ := 2 * x; have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]; simpa only [one_div] using inv_anti₀ zero_lt_two
      (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  calc Real.exp (-2 * x) = Real.exp (-t) := by congr 1; dsimp [t]; ring
    _ ≤ 1 - t + t * Real.exp (-1 : ℝ) := hconv
    _ ≤ 1 - t + t * (1 / 2) := by gcongr
    _ = 1 - x := by dsimp [t]; ring

/-- Exponential lower Loewner bound `exp(-2 L α j) I_d ⪯ A^j` for `0 ≤ α ≤ (2L)⁻¹`. -/
theorem exp_neg_smul_one_le_linearStepMatrix_pow {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hα2L : α ≤ (2 * L)⁻¹) (j : ℕ) :
    Real.exp (-2 * L * (α * (j : ℝ))) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      linearStepMatrix f α ^ j := by
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  have hαL : α ≤ L⁻¹ := hα2L.trans ((inv_le_inv₀ (by positivity) hL).mpr (by linarith))
  have hx1 : α * L ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hα2L hL.le).trans_eq (by field_simp [hL.ne'])
  have hexp_le : Real.exp (-2 * L * (α * (j : ℝ))) ≤ (1 - α * L) ^ j := by
    rw [show -2 * L * (α * (j : ℝ)) = (j : ℝ) * (-2 * (α * L)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_neg_two_mul_le_one_sub (mul_nonneg hα0 hL.le) hx1) j
  have hsmul : Real.exp (-2 * L * (α * (j : ℝ))) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      (1 - α * L) ^ j • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hexp_le)
  exact hsmul.trans (pow_smul_one_le_linearStepMatrix_pow hf hα0 hαL j)

end LinearizedMatrix

/-! ### 2. Scaled Nonlinear and Linearized Paths & Local Taylor Linearization -/

section TaylorLinearization

variable {d : ℕ}

/-- Local Taylor linearization: `‖𝒯_α(y) - A y‖ ≤ (M / 2) α^{3/2} ‖y‖^2`. -/
theorem norm_scaledStepMap_sub_linearStepMatrix_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (y : EuclideanSpace ℝ (Fin d)) :
    ‖scaledStepMap f α y - (linearStepMatrix f α).toEuclideanLin y‖ ≤
      (M / 2) * α ^ (3 / 2 : ℝ) * ‖y‖ ^ 2 := by
  let xStar := minimizer f; let v := Real.sqrt α • y
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ xStar + t • v
  have hcont : Continuous fun t : ℝ ↦ TauCeti.hessianOperator f (γ t) v :=
    ((hf.hf_c2.contDiff_hessianOperator (m := 0) (by simp)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc : ∇ f (xStar + v) = ∫ t in (0 : ℝ)..1, TauCeti.hessianOperator f (γ t) v := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ hf.hf_c2.contDiffAt.hasDerivAt_gradient_comp
        (by simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add xStar))
      (hcont.intervalIntegrable 0 1)
    simpa [γ, xStar, gradient_minimizer hf] using h.symm
  have hhess0 : (eqHessian f).toEuclideanLin v =
      ∫ _ in (0 : ℝ)..1, TauCeti.hessianOperator f xStar v := by
    have hlin : TauCeti.hessianOperator f xStar v = (eqHessian f).toEuclideanLin v := by
      rw [eqHessian_def]; exact (congrArg (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) ↦ T v) (toEuclideanLin_hessianMatrix f (minimizer f))).symm
    simp [hlin]
  have hvec_bound : ‖∇ f (xStar + v) - (eqHessian f).toEuclideanLin v‖ ≤ (M / 2) * ‖v‖ ^ 2 := by
    rw [show ∇ f (xStar + v) - (eqHessian f).toEuclideanLin v =
        ∫ t in (0 : ℝ)..1, (TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f xStar) v
      by rw [hftc, hhess0, ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
        intervalIntegrable_const]; rfl]
    calc _ ≤ ∫ t in (0 : ℝ)..1, ‖(TauCeti.hessianOperator f (γ t) -
            TauCeti.hessianOperator f xStar) v‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (M * ‖v‖ ^ 2) * t := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hcont.sub continuous_const).norm.intervalIntegrable 0 1)
            (continuous_const.mul continuous_id |>.intervalIntegrable 0 1) fun t ht ↦ ?_
          have h2 := opNorm_hessianMatrix_sub_le hf (γ t) xStar
          rw [show ‖γ t - xStar‖ = t * ‖v‖ by simp [γ, norm_smul, Real.norm_of_nonneg ht.1]] at h2
          exact ((TauCeti.hessianOperator f (γ t) - TauCeti.hessianOperator f xStar).le_opNorm
            v).trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring))
      _ = (M / 2) * ‖v‖ ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [show scaledStepMap f α y - (linearStepMatrix f α).toEuclideanLin y =
      -(Real.sqrt α • (∇ f (xStar + v) - (eqHessian f).toEuclideanLin v)) by
    rw [scaledStepMap_def, toEuclideanLin_linearStepMatrix_apply,
      show α • (eqHessian f).toEuclideanLin y = Real.sqrt α • (eqHessian f).toEuclideanLin v by
        simp only [v, map_smul, smul_smul, Real.mul_self_sqrt hα0]]; module,
    norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
  calc Real.sqrt α * ‖∇ f (xStar + v) - (eqHessian f).toEuclideanLin v‖
      ≤ Real.sqrt α * ((M / 2) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hvec_bound (Real.sqrt_nonneg α)
    _ = (M / 2) * (α * Real.sqrt α) * ‖y‖ ^ 2 := by
        rw [show ‖v‖ ^ 2 = α * ‖y‖ ^ 2 by
          rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg α), Real.sq_sqrt hα0]]; ring
    _ = (M / 2) * α ^ (3 / 2 : ℝ) * ‖y‖ ^ 2 := by rw [mul_sqrt_eq_rpow_three_halves hα0]

end TaylorLinearization

section Paths

variable {d : ℕ} {Z : Type*}

private lemma measurable_toEuclideanLin (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin x) :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

/-- Scaled nonlinear SGD trajectory `Y_{k+1} = 𝒯_α(Y_k) + √α ξ(Z_k)`. -/
def scaledPath (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => y₀
  | k + 1 => scaledStepMap f α (scaledPath f ξ α y₀ ω k) + Real.sqrt α • ξ (ω k)

@[simp] theorem scaledPath_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) :
    scaledPath f ξ α y₀ ω 0 = y₀ := by rfl

@[simp] theorem scaledPath_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z)
    (k : ℕ) : scaledPath f ξ α y₀ ω (k + 1) =
      scaledStepMap f α (scaledPath f ξ α y₀ ω k) + Real.sqrt α • ξ (ω k) := by rfl

@[fun_prop] theorem measurable_scaledPath [MeasurableSpace Z] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) (α : ℝ) (k : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ scaledPath f ξ α p.1 p.2 k := by
  induction k with | zero => exact measurable_fst | succ k ih =>
    simp only [scaledPath_succ]
    exact ((measurable_scaledStepMap α).comp ih).add
      ((hξ.comp ((measurable_pi_apply k).comp measurable_snd)).const_smul (Real.sqrt α))

/-- Linearized trajectory `Ȳ_{k+1} = A Ȳ_k + √α ξ(Z_k)`. -/
def linearPath (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => y₀
  | k + 1 => (linearStepMatrix f α).toEuclideanLin (linearPath f ξ α y₀ ω k) + Real.sqrt α • ξ (ω k)

@[simp] theorem linearPath_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) :
    linearPath f ξ α y₀ ω 0 = y₀ := by rfl

@[simp] theorem linearPath_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z)
    (k : ℕ) : linearPath f ξ α y₀ ω (k + 1) =
      (linearStepMatrix f α).toEuclideanLin (linearPath f ξ α y₀ ω k) +
        Real.sqrt α • ξ (ω k) := by rfl

@[fun_prop] theorem measurable_linearPath [MeasurableSpace Z] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) (α : ℝ) (k : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ linearPath f ξ α p.1 p.2 k := by
  induction k with | zero => exact measurable_fst | succ k ih =>
    simp only [linearPath_succ]
    exact ((measurable_toEuclideanLin _).comp ih).add
      ((hξ.comp ((measurable_pi_apply k).comp measurable_snd)).const_smul (Real.sqrt α))

/-- Explicit Duhamel representation `Ȳ_k = A^k Y_0 + √α ∑_{i < k} A^{k - 1 - i} ξ(Z_i)`. -/
theorem linearPath_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) (k : ℕ) :
    linearPath f ξ α y₀ ω k = (linearStepMatrix f α ^ k).toEuclideanLin y₀ +
      Real.sqrt α • ∑ i ∈ Finset.range k,
        (linearStepMatrix f α ^ (k - 1 - i)).toEuclideanLin (ξ (ω i)) := by
  induction k with
  | zero => simp only [linearPath_zero, pow_zero, Finset.range_zero, Finset.sum_empty, smul_zero,
      add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  | succ k ih =>
    rw [linearPath_succ, ih, map_add, map_smul, map_sum]
    have hmul : (linearStepMatrix f α).toEuclideanLin ((linearStepMatrix f α ^ k).toEuclideanLin y₀)
        = (linearStepMatrix f α ^ (k + 1)).toEuclideanLin y₀ := by
      rw [pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hterms : ∑ i ∈ Finset.range k, (linearStepMatrix f α).toEuclideanLin
          ((linearStepMatrix f α ^ (k - 1 - i)).toEuclideanLin (ξ (ω i))) =
        ∑ i ∈ Finset.range k, (linearStepMatrix f α ^ (k + 1 - 1 - i)).toEuclideanLin (ξ (ω i)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hik : i < k := Finset.mem_range.mp hi
        rw [show k + 1 - 1 - i = k - 1 - i + 1 by omega, pow_succ', Matrix.toEuclideanLin,
          Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hlast : ξ (ω k) = (linearStepMatrix f α ^ (k + 1 - 1 - k)).toEuclideanLin (ξ (ω k)) := by
      rw [show k + 1 - 1 - k = 0 by omega, pow_zero]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hmul, hterms, Finset.sum_range_succ, ← hlast]; module

end Paths

/-! ### 3. Block Second-Moment Bound and Nonlinear-to-Linear Comparison -/

section BlockMoments

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Block second-moment constant `C_mom(T) := tr(Σ) + (T + 1) C_Γ`. -/
def blockMomentBound (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  (targetSigma f P π ξ).trace + (T + 1) * cGamma P π ξ

theorem blockMomentBound_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    blockMomentBound f P π ξ T = (targetSigma f P π ξ).trace + (T + 1) * cGamma P π ξ := by rfl

/-- Step-count budget `α ⌈T / α⌉ ≤ T + 1` for `0 ≤ T` and `0 < α ≤ 1`. -/
theorem mul_ceil_div_le {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α * (Nat.ceil (T / α) : ℝ) ≤ T + 1 := by
  have hmul := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg hT hα0.le)) hα0
  have hαT : α * (T / α + 1) = T + α := by field_simp [hα0.ne']
  linarith

private lemma norm_toEuclideanLin_le (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec M x

private lemma norm_linearStepMatrix_pow_mulVec_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) (j : ℕ)
    {v : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hv : ‖v‖ ≤ c) :
    ‖(linearStepMatrix f α ^ j).toEuclideanLin v‖ ≤ c :=
  (norm_toEuclideanLin_le _ v).trans <| by
    simpa only [one_mul] using mul_le_mul (opNorm_linearStepMatrix_pow_le hf hα0 hαL j) hv
      (norm_nonneg v) zero_le_one

private lemma inner_toEuclideanLin_mul_toEuclideanLin (B₁ B₂ : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪B₁.toEuclideanLin x, B₂.toEuclideanLin y⟫_ℝ = ((B₁ᵀ * B₂)ᵀ * Matrix.vecMulVec x y).trace := by
  have hadj : ⟪B₁.toEuclideanLin x, B₂.toEuclideanLin y⟫_ℝ =
      ⟪x, (B₁ᵀ * B₂).toEuclideanLin y⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
      Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [hadj]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def traceMulMatrixCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (Mᵀ * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl }

private lemma integrable_of_meas_bdd_local {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : α → E} (hg : Measurable g) {C : ℝ}
    (hb : ∀ a, ‖g a‖ ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall hb)

private lemma isGaussian_targetGaussian (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    [IsMarkovKernel P] (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    IsGaussian (targetGaussian f P π ξ) := by
  rw [targetGaussian_def]; exact ProbabilityTheory.isGaussian_multivariateGaussian

private lemma measurable_vecMulVec_eval {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ)
    (a b : ℕ) : Measurable fun ω : ℕ → Z ↦ Matrix.vecMulVec (ξ (ω a)) (ξ (ω b)) :=
  measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun q ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.measurable.comp
      (hξ.comp (measurable_pi_apply a))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.measurable.comp
        (hξ.comp (measurable_pi_apply b)))

private lemma integrable_vecMulVec_eval {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (i j : ℕ) :
    Integrable (fun ω : ℕ → Z ↦ Matrix.vecMulVec (ξ (ω i)) (ξ (ω j)))
      (TauCeti.Probability.markovChainLaw π P) :=
  integrable_of_meas_bdd_local (E := Matrix (Fin d) (Fin d) ℝ)
    (measurable_vecMulVec_eval hnoise.hξ_meas i j) fun ω ↦
    (Matrix.l2_opNorm_le_nuclearNorm _).trans <| by
      rw [Matrix.nuclearNorm_vecMulVec]
      exact mul_le_mul (hnoise.hξ_bdd _) (hnoise.hξ_bdd _) (norm_nonneg _) (b_nonneg hnoise)

private lemma integral_vecMulVec_markovChainLaw {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (i j : ℕ) :
    ∫ ω : ℕ → Z, Matrix.vecMulVec (ξ (ω i)) (ξ (ω j))
      ∂(TauCeti.Probability.markovChainLaw π P) = GammaLag P π ξ ((j : ℤ) - (i : ℤ)) := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  have hstat : ∀ s ℓ : ℕ, ∫ ω : ℕ → Z, Matrix.vecMulVec (ξ (ω s)) (ξ (ω (s + ℓ))) ∂μZ =
      GammaLag P π ξ (ℓ : ℤ) := fun s ℓ ↦ by
    have hshift_eq : Measure.map (TauCeti.Probability.shift Z)^[s] μZ = μZ := by
      rw [MeasureTheory.Measure.markovChainLaw_map_shift_iterate π P s, hnoise.hinv.pow_comp s]
    have hshift_m : Measurable (TauCeti.Probability.shift Z)^[s] := measurable_pi_iff.mpr fun k ↦ by
      simpa [TauCeti.Probability.shift_iterate_apply] using measurable_pi_apply (k + s)
    have hmap := integral_map hshift_m.aemeasurable
      (measurable_vecMulVec_eval hnoise.hξ_meas 0 ℓ).stronglyMeasurable.aestronglyMeasurable
      (μ := μZ)
    rw [GammaLag_nonneg]; simpa only [Function.comp_def, TauCeti.Probability.shift_iterate_apply,
      Nat.zero_add, Nat.add_comm ℓ s, hshift_eq] using hmap.symm
  rcases le_total i j with hij | hji
  · obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [show ((i + ℓ : ℕ) : ℤ) - (i : ℤ) = (ℓ : ℤ) by omega]; exact hstat i ℓ
  · obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [show (j : ℤ) - ((j + ℓ : ℕ) : ℤ) = -(ℓ : ℤ) by omega,
      GammaLag_neg P π ξ hnoise (ℓ : ℤ), ← hstat j ℓ]
    let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toContinuousLinearEquiv
    change _ = trCLM _; rw [← trCLM.integral_comp_comm (integrable_vecMulVec_eval hnoise j _)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      ext p q; simp [trCLM, Matrix.vecMulVec_apply, mul_comm])

private lemma integrable_linearPath_Ak_sq {f : EuclideanSpace ℝ (Fin d) → ℝ} {P : Kernel Z Z}
    [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (α : ℝ) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖(linearStepMatrix f α ^ k).toEuclideanLin p.1‖ ^ 2)
      ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) := by
  have : IsGaussian (targetGaussian f P π ξ) := isGaussian_targetGaussian f P π ξ
  refine Integrable.mono' ((((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      ProbabilityTheory.IsGaussian.memLp_two_id).comp_fst
      (TauCeti.Probability.markovChainLaw π P)).const_mul (‖linearStepMatrix f α ^ k‖ ^ 2))
    (((measurable_toEuclideanLin _).comp measurable_fst).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le _ p.1) 2

private lemma measurable_linearSum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : Z → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) (α : ℝ) (k : ℕ) :
    Measurable fun ω : ℕ → Z ↦
      ∑ i ∈ Finset.range k, (linearStepMatrix f α ^ (k - 1 - i)).toEuclideanLin (ξ (ω i)) :=
  Finset.measurable_sum _ fun i _ ↦
    (measurable_toEuclideanLin _).comp (hξ.comp (measurable_pi_apply i))

private lemma integrable_linearSum_sq {f : EuclideanSpace ℝ (Fin d) → ℝ} {P : Kernel Z Z}
    [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖Real.sqrt α • ∑ i ∈ Finset.range k,
        (linearStepMatrix f α ^ (k - 1 - i)).toEuclideanLin (ξ (p.2 i))‖ ^ 2)
      ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) := by
  have : IsGaussian (targetGaussian f P π ξ) := isGaussian_targetGaussian f P π ξ
  let C_S : ℝ := ∑ i ∈ Finset.range k, ‖linearStepMatrix f α ^ (k - 1 - i)‖ * b
  exact (integrable_of_meas_bdd_local (C := (Real.sqrt α * C_S) ^ 2)
    (((measurable_linearSum f hnoise.hξ_meas α k).const_smul (Real.sqrt α)).norm.pow_const 2)
    fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
        (norm_toEuclideanLin_le _ _).trans
          (mul_le_mul_of_nonneg_left (hnoise.hξ_bdd (ω i)) (norm_nonneg _)))
        (Real.sqrt_nonneg α)).comp_snd (targetGaussian f P π ξ)

private lemma integrable_linearPath_sq {f : EuclideanSpace ℝ (Fin d) → ℝ} {P : Kernel Z Z}
    [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ ‖linearPath f ξ α p.1 p.2 k‖ ^ 2)
      ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) := by
  refine Integrable.mono' (((integrable_linearPath_Ak_sq (f := f) (P := P) (π := π) (ξ := ξ)
      α k).add (integrable_linearSum_sq (f := f) hnoise α k)).const_mul 2)
    ((measurable_linearPath f hnoise.hξ_meas α k).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), linearPath_eq]
  have htri : ‖(linearStepMatrix f α ^ k).toEuclideanLin p.1 + Real.sqrt α • ∑ i ∈ Finset.range k,
        (linearStepMatrix f α ^ (k - 1 - i)).toEuclideanLin (ξ (p.2 i))‖ ^ 2 ≤
      (‖(linearStepMatrix f α ^ k).toEuclideanLin p.1‖ + ‖Real.sqrt α • ∑ i ∈ Finset.range k,
        (linearStepMatrix f α ^ (k - 1 - i)).toEuclideanLin (ξ (p.2 i))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  dsimp only [Pi.add_apply]
  nlinarith [htri, sq_nonneg (‖(linearStepMatrix f α ^ k).toEuclideanLin p.1‖ -
    ‖Real.sqrt α • ∑ i ∈ Finset.range k,
      (linearStepMatrix f α ^ (k - 1 - i)).toEuclideanLin (ξ (p.2 i))‖)]

/-- Block second-moment bound: `𝔼[‖Ȳ_k‖^2] ≤ C_mom(T)` whenever `0 ≤ α ≤ L⁻¹` and
`α * k ≤ T + 1`. -/
theorem integral_norm_linearPath_sq_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α T : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {k : ℕ} (hαk : α * (k : ℝ) ≤ T + 1) :
    ∫ p : EuclideanSpace ℝ (Fin d) × (ℕ → Z), ‖linearPath f ξ α p.1 p.2 k‖ ^ 2
        ∂((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) ≤
      blockMomentBound f P π ξ T := by
  let μγ := targetGaussian f P π ξ; let μZ := TauCeti.Probability.markovChainLaw π P
  let μ₀ := μγ.prod μZ; have : IsGaussian μγ := isGaussian_targetGaussian f P π ξ
  let A := linearStepMatrix f α; let S : (ℕ → Z) → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ∑ i ∈ Finset.range k, (A ^ (k - 1 - i)).toEuclideanLin (ξ (ω i))
  have hint_id : Integrable (fun y₀ : EuclideanSpace ℝ (Fin d) ↦ y₀) μγ :=
    ProbabilityTheory.IsGaussian.integrable_id
  have hAk_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖(A ^ k).toEuclideanLin p.1‖ ^ 2) μ₀ :=
    integrable_linearPath_Ak_sq (f := f) (P := P) (π := π) (ξ := ξ) α k
  have hS_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      ‖Real.sqrt α • S p.2‖ ^ 2) μ₀ := integrable_linearSum_sq (f := f) hnoise α k
  have hb0 : 0 ≤ b := b_nonneg hnoise
  have hcross_0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      2 * ⟪(A ^ k).toEuclideanLin p.1, Real.sqrt α • S p.2⟫_ℝ) μ₀ := by
    refine Integrable.mono' ((hint_id.norm.comp_fst μZ).const_mul
        (2 * ‖A ^ k‖ * (Real.sqrt α * ((k : ℝ) * b))))
      (measurable_const.mul <| continuous_inner.measurable.comp (((measurable_toEuclideanLin
        (A ^ k)).comp measurable_fst).prodMk (((measurable_linearSum f hnoise.hξ_meas α
        k).const_smul (Real.sqrt α)).comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have hSns : ‖Real.sqrt α • S p.2‖ ≤ Real.sqrt α * ((k : ℝ) * b) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
        norm_linearStepMatrix_pow_mulVec_le hf hα0 hαL _ (hnoise.hξ_bdd (p.2 i))).trans_eq
          (by simp [nsmul_eq_mul])) (Real.sqrt_nonneg α)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
    calc 2 * |⟪(A ^ k).toEuclideanLin p.1, Real.sqrt α • S p.2⟫_ℝ|
        ≤ 2 * (‖(A ^ k).toEuclideanLin p.1‖ * ‖Real.sqrt α • S p.2‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * ((‖A ^ k‖ * ‖p.1‖) * (Real.sqrt α * ((k : ℝ) * b))) := by
          gcongr; exact norm_toEuclideanLin_le (A ^ k) p.1
      _ = 2 * ‖A ^ k‖ * (Real.sqrt α * ((k : ℝ) * b)) * ‖p.1‖ := by ring
  have hint_eq : ∫ p, ‖linearPath f ξ α p.1 p.2 k‖ ^ 2 ∂μ₀ =
      (∫ p, ‖(A ^ k).toEuclideanLin p.1‖ ^ 2 ∂μ₀) +
        (∫ p, 2 * ⟪(A ^ k).toEuclideanLin p.1, Real.sqrt α • S p.2⟫_ℝ ∂μ₀) +
        (∫ p, ‖Real.sqrt α • S p.2‖ ^ 2 ∂μ₀) := by
    simp_rw [fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      show ‖linearPath f ξ α p.1 p.2 k‖ ^ 2 = ‖(A ^ k).toEuclideanLin p.1‖ ^ 2 +
        2 * ⟪(A ^ k).toEuclideanLin p.1, Real.sqrt α • S p.2⟫_ℝ + ‖Real.sqrt α • S p.2‖ ^ 2 by
        rw [linearPath_eq, norm_add_sq_real]]
    exact (integral_add (hAk_sq.add hcross_0) hS_sq).trans
      (congrArg (· + _) (integral_add hAk_sq hcross_0))
  have hμγ_mean : ∫ y, y ∂μγ = 0 := by
    change ∫ y, y ∂(targetGaussian f P π ξ) = 0
    rw [targetGaussian_def]; exact ProbabilityTheory.integral_id_multivariateGaussian
  have hcross_zero : ∫ p, 2 * ⟪(A ^ k).toEuclideanLin p.1, Real.sqrt α • S p.2⟫_ℝ ∂μ₀ = 0 := by
    rw [MeasureTheory.integral_prod_symm _ hcross_0]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
    let Lω : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      ((2 : ℝ) • innerSL ℝ (Real.sqrt α • S ω)).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ k))
    have hLω : ∀ y₀, 2 * ⟪(A ^ k).toEuclideanLin y₀, Real.sqrt α • S ω⟫_ℝ = Lω y₀ := fun y₀ ↦ by
      simp only [Lω, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        Matrix.toEuclideanCLM_apply, real_inner_comm]
    simp_rw [hLω]; rw [Lω.integral_comp_comm hint_id, hμγ_mean, map_zero]; rfl
  have hterm1 : ∫ p, ‖(A ^ k).toEuclideanLin p.1‖ ^ 2 ∂μ₀ ≤ (targetSigma f P π ξ).trace := by
    rw [MeasureTheory.integral_prod _ hAk_sq]; simp only [integral_const, probReal_univ, one_smul]
    have hSigma_psd := (posDef_targetSigma hf P π ξ hpos).posSemidef
    have hAk_symm : (A ^ k).IsSymm := (isSymm_linearStepMatrix hf α).pow k
    simp_rw [fun y₀ : EuclideanSpace ℝ (Fin d) ↦ show ‖(A ^ k).toEuclideanLin y₀‖ ^ 2 =
        ⟪(A ^ k * A ^ k).toEuclideanLin (y₀ - ∫ y, y ∂μγ), y₀ - ∫ y, y ∂μγ⟫_ℝ by
      rw [hμγ_mean, sub_zero, ← real_inner_self_eq_norm_sq, ← Matrix.toEuclideanCLM_apply,
        ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
        Matrix.conjTranspose_eq_transpose_of_trivial, hAk_symm.eq, Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, real_inner_comm]]
    rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μγ
        ProbabilityTheory.IsGaussian.memLp_two_id,
      show TauCeti.covMatrix μγ = targetSigma f P π ξ by
        change TauCeti.covMatrix (targetGaussian f P π ξ) = targetSigma f P π ξ
        rw [targetGaussian_def]; exact TauCeti.Probability.covMatrix_multivariateGaussian 0
          hSigma_psd,
      Matrix.trace_mul_comm]
    have hnorm_mul : ‖A ^ k * A ^ k‖ ≤ 1 := opNorm_mul_le_of_le_one
      (opNorm_linearStepMatrix_pow_le hf hα0 hαL k) (opNorm_linearStepMatrix_pow_le hf hα0 hαL k)
    calc (targetSigma f P π ξ * (A ^ k * A ^ k)).trace
        ≤ |(targetSigma f P π ξ * (A ^ k * A ^ k)).trace| := le_abs_self _
      _ ≤ Matrix.nuclearNorm (targetSigma f P π ξ) :=
          Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hnorm_mul
      _ = (targetSigma f P π ξ).trace := Matrix.nuclearNorm_of_posSemidef hSigma_psd
  have hterm2 : ∫ p, ‖Real.sqrt α • S p.2‖ ^ 2 ∂μ₀ ≤ (T + 1) * cGamma P π ξ := by
    rw [MeasureTheory.integral_prod_symm _ hS_sq]
    simp only [integral_const, probReal_univ, one_smul]
    let φ (i j : ℕ) (ω : ℕ → Z) : ℝ :=
      ⟪(A ^ (k - 1 - i)).toEuclideanLin (ξ (ω i)), (A ^ (k - 1 - j)).toEuclideanLin (ξ (ω j))⟫_ℝ
    have hint_ij : ∀ i j : ℕ, Integrable (φ i j) μZ := fun i j ↦
      integrable_of_meas_bdd_local (C := b ^ 2) (continuous_inner.measurable.comp
        (((measurable_toEuclideanLin _).comp (hnoise.hξ_meas.comp (measurable_pi_apply i))).prodMk
          ((measurable_toEuclideanLin _).comp (hnoise.hξ_meas.comp (measurable_pi_apply j)))))
        fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans <| by
            simpa [sq] using mul_le_mul
              (norm_linearStepMatrix_pow_mulVec_le hf hα0 hαL _ (hnoise.hξ_bdd (ω i)))
              (norm_linearStepMatrix_pow_mulVec_le hf hα0 hαL _ (hnoise.hξ_bdd (ω j)))
              (norm_nonneg _) hb0
    have hterm_ij : ∀ i j : ℕ,
        ∫ ω, φ i j ω ∂μZ ≤ Matrix.nuclearNorm (GammaLag P π ξ ((j : ℤ) - (i : ℤ))) := fun i j ↦ by
      let B₁ := A ^ (k - 1 - i); let B₂ := A ^ (k - 1 - j); let M := B₁ᵀ * B₂
      rw [show φ i j = fun ω ↦ traceMulMatrixCLM M (Matrix.vecMulVec (ξ (ω i)) (ξ (ω j))) by
          funext ω; exact inner_toEuclideanLin_mul_toEuclideanLin B₁ B₂ (ξ (ω i)) (ξ (ω j)),
        (traceMulMatrixCLM M).integral_comp_comm (integrable_vecMulVec_eval hnoise i j),
        integral_vecMulVec_markovChainLaw hnoise i j]
      have hM_norm : ‖M‖ ≤ 1 := opNorm_mul_le_of_le_one
        (by simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.l2_opNorm_conjTranspose] using opNorm_linearStepMatrix_pow_le hf hα0 hαL _)
        (opNorm_linearStepMatrix_pow_le hf hα0 hαL _)
      calc traceMulMatrixCLM M (GammaLag P π ξ ((j : ℤ) - (i : ℤ)))
          ≤ |traceMulMatrixCLM M (GammaLag P π ξ ((j : ℤ) - (i : ℤ)))| := le_abs_self _
        _ ≤ ‖M‖ * Matrix.nuclearNorm (GammaLag P π ξ ((j : ℤ) - (i : ℤ))) :=
            Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm M _
        _ ≤ 1 * Matrix.nuclearNorm (GammaLag P π ξ ((j : ℤ) - (i : ℤ))) :=
            mul_le_mul_of_nonneg_right hM_norm (Matrix.nuclearNorm_nonneg _)
        _ = Matrix.nuclearNorm (GammaLag P π ξ ((j : ℤ) - (i : ℤ))) := one_mul _
    have hsum_j : ∀ i : ℕ, ∑ j ∈ Finset.range k,
        Matrix.nuclearNorm (GammaLag P π ξ ((j : ℤ) - (i : ℤ))) ≤ cGamma P π ξ := fun i ↦ by
      rw [cGamma_def, (Finset.sum_image (f := fun ℓ : ℤ ↦ Matrix.nuclearNorm (GammaLag P π ξ ℓ))
        (g := fun j : ℕ ↦ (j : ℤ) - (i : ℤ)) (s := Finset.range k)
        fun _ _ _ _ h ↦ by dsimp only at h; omega).symm]
      exact (summable_nuclearNorm_GammaLag hnoise).sum_le_tsum _
        (fun ℓ _ ↦ Matrix.nuclearNorm_nonneg _)
    simp_rw [fun ω : ℕ → Z ↦ show ‖Real.sqrt α • S ω‖ ^ 2 = α * ∑ i ∈ Finset.range k,
        ∑ j ∈ Finset.range k, φ i j ω by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg α), Real.sq_sqrt hα0,
        ← real_inner_self_eq_norm_sq]; simp only [S, φ, sum_inner, inner_sum]; rw [Finset.sum_comm]]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint_ij _ j]
    have hdouble : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, ∫ ω, φ i j ω ∂μZ) ≤
        (k : ℝ) * cGamma P π ξ := by
      calc _ ≤ ∑ i ∈ Finset.range k,
              ∑ j ∈ Finset.range k, Matrix.nuclearNorm (GammaLag P π ξ ((j : ℤ) - (i : ℤ))) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_ij i j
        _ ≤ ∑ _i ∈ Finset.range k, cGamma P π ξ := Finset.sum_le_sum fun i _ ↦ hsum_j i
        _ = (k : ℝ) * cGamma P π ξ := by simp [nsmul_eq_mul]
    calc α * _ ≤ α * ((k : ℝ) * cGamma P π ξ) := mul_le_mul_of_nonneg_left hdouble hα0
      _ = (α * (k : ℝ)) * cGamma P π ξ := by ring
      _ ≤ (T + 1) * cGamma P π ξ := mul_le_mul_of_nonneg_right hαk
          (by rw [cGamma_def]; exact tsum_nonneg fun _ ↦ Matrix.nuclearNorm_nonneg _)
  rw [hint_eq, hcross_zero, add_zero, blockMomentBound_def]; exact add_le_add hterm1 hterm2

/-- Block second-moment bound specialized to `n = ⌈T / α⌉` and `k ≤ n` for `0 ≤ T` and
`0 < α ≤ min 1 L⁻¹`. -/
theorem integral_norm_linearPath_sq_le_of_ceil {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (hα1 : α ≤ 1)
    {n k : ℕ} (hn : n = Nat.ceil (T / α)) (hk : k ≤ n) :
    ∫ p : EuclideanSpace ℝ (Fin d) × (ℕ → Z), ‖linearPath f ξ α p.1 p.2 k‖ ^ 2
        ∂((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) ≤
      blockMomentBound f P π ξ T :=
  integral_norm_linearPath_sq_le hf hnoise hpos hα0.le hαL
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hα0.le).trans
      (hn ▸ mul_ceil_div_le hT hα0 hα1))

private lemma integrable_scaledPath_norm {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦ ‖scaledPath f ξ α p.1 p.2 k‖)
      ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) := by
  have : IsGaussian (targetGaussian f P π ξ) := isGaussian_targetGaussian f P π ξ
  induction k with
  | zero =>
    simpa only [scaledPath_zero, id_eq] using
      (ProbabilityTheory.IsGaussian.integrable_id (μ := targetGaussian f P π ξ)).norm.comp_fst
        (TauCeti.Probability.markovChainLaw π P)
  | succ k ih =>
    refine Integrable.mono' ((ih.const_mul (1 - m * α)).add (integrable_const (Real.sqrt α * b)))
      (measurable_scaledPath f hnoise.hξ_meas α (k + 1)).norm.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), scaledPath_succ]
    have h1 := norm_scaledStepMap_sub_le hf hα0 hαL (scaledPath f ξ α p.1 p.2 k) 0
    rw [scaledStepMap_zero hf α, sub_zero, sub_zero] at h1
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
    exact mul_le_mul_of_nonneg_left (hnoise.hξ_bdd (p.2 k)) (Real.sqrt_nonneg α)

/-- Nonlinear-to-linear path comparison: `𝔼[‖Y_n - Ȳ_n‖] ≤ M C_mom(T) / (2 m) * √α`. -/
theorem integral_norm_scaledPath_sub_linearPath_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α T : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {n : ℕ} (hαn : α * (n : ℝ) ≤ T + 1) :
    ∫ p : EuclideanSpace ℝ (Fin d) × (ℕ → Z),
        ‖scaledPath f ξ α p.1 p.2 n - linearPath f ξ α p.1 p.2 n‖
        ∂((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) ≤
      M * blockMomentBound f P π ξ T / (2 * m) * Real.sqrt α := by
  let μγ := targetGaussian f P π ξ; let μ₀ := μγ.prod (TauCeti.Probability.markovChainLaw π P)
  have : IsGaussian μγ := isGaussian_targetGaussian f P π ξ; let C := blockMomentBound f P π ξ T
  have hC0 : 0 ≤ C := (integral_nonneg fun _ ↦ sq_nonneg _).trans (integral_norm_linearPath_sq_le
    hf hnoise hpos hα0 hαL (k := 0) (by simpa using (mul_nonneg hα0 (Nat.cast_nonneg n)).trans hαn))
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hzero : ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin d) × (ℕ → Z)),
        scaledPath f ξ 0 p.1 p.2 k = linearPath f ξ 0 p.1 p.2 k := fun k p ↦ by
      induction k with | zero => rfl | succ k ih =>
        simp [scaledPath_succ, linearPath_succ, scaledStepMap_def, linearStepMatrix_def, ih]
    simp [hzero]
  · have hmα_pos : 0 < m * α := mul_pos hf.hm hα_pos; have hmα1 := mul_m_le_one hf hα0 hαL
    let I (k : ℕ) : ℝ := ∫ p, ‖scaledPath f ξ α p.1 p.2 k - linearPath f ξ α p.1 p.2 k‖ ∂μ₀
    have hdiff_int : ∀ k : ℕ, Integrable (fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        ‖scaledPath f ξ α p.1 p.2 k - linearPath f ξ α p.1 p.2 k‖) μ₀ := fun k ↦
      Integrable.mono' ((integrable_scaledPath_norm hf hnoise hα0 hαL k).add
        (((memLp_two_iff_integrable_sq_norm
          (measurable_linearPath f hnoise.hξ_meas α k).aestronglyMeasurable).mpr
          (integrable_linearPath_sq (f := f) hnoise α k)).integrable one_le_two |>.norm))
        (((measurable_scaledPath f hnoise.hξ_meas α k).sub
          (measurable_linearPath f hnoise.hξ_meas α k)).norm.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
    have hstep : ∀ k : ℕ, k < n → I (k + 1) ≤ (1 - m * α) * I k + (M / 2) * α ^ (3 / 2 : ℝ) * C :=
      fun k hk ↦ by
      have h1_int := (hdiff_int k).const_mul (1 - m * α)
      have h2_int := (integrable_linearPath_sq (f := f) hnoise α k).const_mul
        ((M / 2) * α ^ (3 / 2 : ℝ))
      have hmono := integral_mono (hdiff_int (k + 1)) (h1_int.add h2_int) fun p ↦ by
        rw [show scaledPath f ξ α p.1 p.2 (k + 1) - linearPath f ξ α p.1 p.2 (k + 1) =
            (scaledStepMap f α (scaledPath f ξ α p.1 p.2 k) -
              scaledStepMap f α (linearPath f ξ α p.1 p.2 k)) +
            (scaledStepMap f α (linearPath f ξ α p.1 p.2 k) -
              (linearStepMatrix f α).toEuclideanLin (linearPath f ξ α p.1 p.2 k)) by
          simp only [scaledPath_succ, linearPath_succ]; module]
        exact (norm_add_le _ _).trans (add_le_add (norm_scaledStepMap_sub_le hf hα0 hαL _ _)
          (norm_scaledStepMap_sub_linearStepMatrix_le hf hα0 _))
      change I (k + 1) ≤ ∫ p, ((1 - m * α) *
          ‖scaledPath f ξ α p.1 p.2 k - linearPath f ξ α p.1 p.2 k‖ +
        (M / 2) * α ^ (3 / 2 : ℝ) * ‖linearPath f ξ α p.1 p.2 k‖ ^ 2) ∂μ₀ at hmono
      rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul] at hmono
      exact hmono.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (integral_norm_linearPath_sq_le hf hnoise hpos hα0 hαL
          ((mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) hα0).trans hαn))
        (mul_nonneg (div_nonneg hf.hM zero_le_two) (Real.rpow_nonneg hα0 _))) _)
    have hrec : ∀ k : ℕ, k ≤ n →
        I k ≤ ((M / 2) * α ^ (3 / 2 : ℝ) * C) * ∑ j ∈ Finset.range k, (1 - m * α) ^ j := by
      intro k hk; induction k with
      | zero => simp [I, scaledPath_zero, linearPath_zero]
      | succ k ih =>
        calc I (k + 1) ≤ (1 - m * α) * I k + (M / 2) * α ^ (3 / 2 : ℝ) * C := hstep k hk
          _ ≤ (1 - m * α) * ((M / 2) * α ^ (3 / 2 : ℝ) * C *
                ∑ j ∈ Finset.range k, (1 - m * α) ^ j) + (M / 2) * α ^ (3 / 2 : ℝ) * C := by
              gcongr; exact ih (Nat.le_of_lt hk)
          _ = (M / 2) * α ^ (3 / 2 : ℝ) * C * ∑ j ∈ Finset.range (k + 1), (1 - m * α) ^ j := by
              rw [← show (1 - m * α) * (∑ j ∈ Finset.range k, (1 - m * α) ^ j) + 1 =
                  ∑ j ∈ Finset.range (k + 1), (1 - m * α) ^ j by
                rw [Finset.mul_sum, Finset.sum_range_succ', pow_zero]
                congr 1; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' _ j).symm]; ring
    have hgeom : ∑ j ∈ Finset.range n, (1 - m * α) ^ j ≤ 1 / (m * α) := by
      rw [geom_sum_eq (by linarith) n, show (1 - m * α) - 1 = -(m * α) by ring, div_neg,
        show -(((1 - m * α) ^ n - 1) / (m * α)) = (1 - (1 - m * α) ^ n) / (m * α) by ring]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hmα1) n)) hmα_pos.le
    exact (hrec n le_rfl).trans ((mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg
      (div_nonneg hf.hM zero_le_two) (Real.rpow_nonneg hα0 _)) hC0)).trans_eq <| by
      dsimp only [C]; rw [← mul_sqrt_eq_rpow_three_halves hα0]; field_simp [hf.hm.ne', hα_pos.ne'])

/-- Nonlinear-to-linear path comparison specialized to `n = ⌈T / α⌉` for `0 ≤ T` and
`0 < α ≤ min 1 L⁻¹`. -/
theorem integral_norm_scaledPath_sub_linearPath_le_of_ceil {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L M : ℝ} (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)}
    {C_Z ρ b : ℝ} (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (hα1 : α ≤ 1)
    {n : ℕ} (hn : n = Nat.ceil (T / α)) :
    ∫ p : EuclideanSpace ℝ (Fin d) × (ℕ → Z),
        ‖scaledPath f ξ α p.1 p.2 n - linearPath f ξ α p.1 p.2 n‖
        ∂((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) ≤
      M * blockMomentBound f P π ξ T / (2 * m) * Real.sqrt α :=
  integral_norm_scaledPath_sub_linearPath_le hf hnoise hpos hα0.le hαL
    (hn ▸ mul_ceil_div_le hT hα0 hα1)

end BlockMoments

/-! ### 4. Weighted Martingale–Coboundary Decomposition -/

section CoboundaryDecomposition

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Coboundary remainder `R_{V,n}` from weighted summation by parts, returning `0` when `n = 0`. -/
def coboundaryRem (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) (ω : ℕ → Z) :
    EuclideanSpace ℝ (Fin d) :=
  if n = 0 then 0 else
    Real.sqrt α • ((linearStepMatrix f α ^ (n - 1)).toEuclideanLin (noiseCorrector P ξ (ω 0)) -
      noiseCorrector P ξ (ω n) + α • ∑ j ∈ Finset.Icc 1 (n - 1),
        (linearStepMatrix f α ^ (n - 1 - j) * eqHessian f).toEuclideanLin
          (noiseCorrector P ξ (ω j)))

theorem coboundaryRem_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) (ω : ℕ → Z) :
    coboundaryRem f P ξ α n ω = if n = 0 then 0 else
      Real.sqrt α • ((linearStepMatrix f α ^ (n - 1)).toEuclideanLin (noiseCorrector P ξ (ω 0)) -
        noiseCorrector P ξ (ω n) + α • ∑ j ∈ Finset.Icc 1 (n - 1),
          (linearStepMatrix f α ^ (n - 1 - j) * eqHessian f).toEuclideanLin
            (noiseCorrector P ξ (ω j))) := by rfl

@[fun_prop] theorem measurable_coboundaryRem (f : EuclideanSpace ℝ (Fin d) → ℝ) {P : Kernel Z Z}
    [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (n : ℕ) :
    Measurable (coboundaryRem f P ξ α n) := by
  change Measurable fun ω ↦ coboundaryRem f P ξ α n ω; by_cases hn : n = 0
  · simp only [coboundaryRem_def, hn, ↓reduceIte]; exact measurable_const
  · have hV := measurable_noiseCorrector hnoise; simp only [coboundaryRem_def, hn, ↓reduceIte]
    exact ((((measurable_toEuclideanLin _).comp (hV.comp (measurable_pi_apply 0))).sub
      (hV.comp (measurable_pi_apply n))).add ((Finset.measurable_sum _ fun j _ ↦
        (measurable_toEuclideanLin _).comp (hV.comp (measurable_pi_apply j))).const_smul
          α)).const_smul (Real.sqrt α)

private lemma sum_Icc_sub_eq_weighted_parts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : ℕ → E →ₗ[ℝ] E) (V : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 1 n, B r (V (r - 1) - V r) =
      B 1 (V 0) - B n (V n) + ∑ r ∈ Finset.Icc 1 (n - 1), (B (r + 1) - B r) (V r) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
      Finset.sum_insert (by simp), ih, show k + 1 - 1 = k by omega,
      show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by ext; simp; omega,
      Finset.sum_insert (by simp; omega), map_sub, LinearMap.sub_apply]; abel

/-- Weighted martingale--coboundary decomposition: for `1 ≤ n`,
`Ȳ_n = A^n Y_0 + ∑_{r=1}^n B_r D_r + R_{V,n}`. -/
theorem linearPath_eq_martingaleSum_add_coboundaryRem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) {n : ℕ} (hn : 1 ≤ n) :
    linearPath f ξ α y₀ ω n = (linearStepMatrix f α ^ n).toEuclideanLin y₀ +
      (∑ r ∈ Finset.Icc 1 n,
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω (r - 1))) +
      coboundaryRem f P ξ α n ω := by
  rw [linearPath_eq]; have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  let B : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun r ↦ (blockWeight f α n r).toEuclideanLin
  let V : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ noiseCorrector P ξ (ω k)
  have hsum_reindex : Real.sqrt α • ∑ i ∈ Finset.range n,
        (linearStepMatrix f α ^ (n - 1 - i)).toEuclideanLin (ξ (ω i)) =
      ∑ r ∈ Finset.Icc 1 n, B r (ξ (ω (r - 1))) := by
    rw [Finset.smul_sum]; refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h ↦ by omega) (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp hr; omega), by have := Finset.mem_Icc.mp hr; omega⟩)
      (fun i _ ↦ by simp only [B, blockWeight_def, map_smul, LinearMap.smul_apply,
        show n - (i + 1) = n - 1 - i by omega, Nat.add_sub_cancel])
  have hsplit : ∑ r ∈ Finset.Icc 1 n, B r (ξ (ω (r - 1))) =
      (∑ r ∈ Finset.Icc 1 n, B r (martingaleDiff P ξ ω (r - 1))) +
        (∑ r ∈ Finset.Icc 1 n, B r (V (r - 1) - V r)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← map_add, martingaleDiff_add_sub_eq hnoise ω (r - 1), add_sub_assoc]
    simp [V, Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1]
  have hBdiff : ∑ r ∈ Finset.Icc 1 (n - 1), (B (r + 1) - B r) (V r) =
      Real.sqrt α • (α • ∑ j ∈ Finset.Icc 1 (n - 1),
        (linearStepMatrix f α ^ (n - 1 - j) * eqHessian f).toEuclideanLin (V j)) := by
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [show (B (r + 1) - B r) (V r) = (blockWeight f α n (r + 1) -
          blockWeight f α n r).toEuclideanLin (V r) by simp [B, map_sub],
      blockWeight_sub f α (by have := (Finset.mem_Icc.mp hr).2; omega), map_smul,
      LinearMap.smul_apply, smul_smul, mul_comm (Real.sqrt α) α,
      show n - r - 1 = n - 1 - r by omega]
  have hR : ∑ r ∈ Finset.Icc 1 n, B r (V (r - 1) - V r) = coboundaryRem f P ξ α n ω := by
    have hB1 : B 1 (V 0) =
        Real.sqrt α • (linearStepMatrix f α ^ (n - 1)).toEuclideanLin (V 0) := by
      simp [B, blockWeight_def, map_smul]
    have hBn : B n (V n) = Real.sqrt α • V n := by
      simp [B, blockWeight_self, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    simp only [sum_Icc_sub_eq_weighted_parts B V hn, hBdiff, coboundaryRem_def, hn0, ↓reduceIte,
      smul_add, smul_sub, hB1, hBn, V]
  rw [hsum_reindex, hsplit, hR, add_assoc]

/-- Deterministic uniform norm bound on the coboundary remainder:
`‖R_{V,n}‖ ≤ v_V (2 + L (T + 1)) √α` whenever `1 ≤ n`, `0 ≤ α ≤ L⁻¹`, and `α n ≤ T + 1`. -/
theorem norm_coboundaryRem_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α T : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {n : ℕ} (hn : 1 ≤ n) (hαn : α * (n : ℝ) ≤ T + 1) (ω : ℕ → Z) :
    ‖coboundaryRem f P ξ α n ω‖ ≤
      noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) * Real.sqrt α := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn; have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  let vV := noiseCorrectorBound b C_Z ρ; have hvV0 : 0 ≤ vV := noiseCorrectorBound_nonneg hnoise
  let u (j : ℕ) := (linearStepMatrix f α ^ (n - 1 - j) * eqHessian f).toEuclideanLin
    (noiseCorrector P ξ (ω j))
  simp only [coboundaryRem_def, hn0, ↓reduceIte, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg α)]
  have h1 : ‖(linearStepMatrix f α ^ (n - 1)).toEuclideanLin (noiseCorrector P ξ (ω 0))‖ ≤ vV :=
    norm_linearStepMatrix_pow_mulVec_le hf hα0 hαL _ (norm_noiseCorrector_le hnoise (ω 0))
  have h3 : ‖α • ∑ j ∈ Finset.Icc 1 (n - 1), u j‖ ≤ (T + 1) * (L * vV) := by
    rw [norm_smul, Real.norm_of_nonneg hα0]
    have hsum : ‖∑ j ∈ Finset.Icc 1 (n - 1), u j‖ ≤ ((n - 1 : ℕ) : ℝ) * (L * vV) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦
        (norm_toEuclideanLin_le _ _).trans <| mul_le_mul (opNorm_mul_le_of_le_one
          (opNorm_linearStepMatrix_pow_le hf hα0 hαL _) (opNorm_eqHessian_le hf))
          (norm_noiseCorrector_le hnoise (ω j)) (norm_nonneg _) hL.le).trans_eq <| by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
          show n - 1 + 1 - 1 = n - 1 by omega]; rfl
    calc α * _ ≤ α * (((n - 1 : ℕ) : ℝ) * (L * vV)) := mul_le_mul_of_nonneg_left hsum hα0
      _ = (α * ((n - 1 : ℕ) : ℝ)) * (L * vV) := by ring
      _ ≤ (T + 1) * (L * vV) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) hα0).trans hαn)
          (mul_nonneg hL.le hvV0)
  have hinside : ‖(linearStepMatrix f α ^ (n - 1)).toEuclideanLin (noiseCorrector P ξ (ω 0)) -
        noiseCorrector P ξ (ω n) + α • ∑ j ∈ Finset.Icc 1 (n - 1), u j‖ ≤
      vV * (2 + L * (T + 1)) := by
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (vV + vV) + (T + 1) * (L * vV) := add_le_add
          ((norm_sub_le _ _).trans (add_le_add h1 (norm_noiseCorrector_le hnoise (ω n)))) h3
      _ = vV * (2 + L * (T + 1)) := by ring
  exact (mul_le_mul_of_nonneg_left hinside (Real.sqrt_nonneg α)).trans_eq (by ring)

/-- Uniform coboundary remainder bound specialized to `n = ⌈T / α⌉` for `0 < T` and
`0 < α ≤ min 1 L⁻¹`. -/
theorem norm_coboundaryRem_le_of_ceil {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {T α : ℝ} (hT : 0 < T) (hα0 : 0 < α)
    (hαL : α ≤ L⁻¹) (hα1 : α ≤ 1) {n : ℕ} (hn : n = Nat.ceil (T / α)) (ω : ℕ → Z) :
    ‖coboundaryRem f P ξ α n ω‖ ≤
      noiseCorrectorBound b C_Z ρ * (2 + L * (T + 1)) * Real.sqrt α :=
  norm_coboundaryRem_le hf hnoise hα0.le hαL (hn ▸ Nat.ceil_pos.mpr (div_pos hT hα0))
    (hn ▸ mul_ceil_div_le hT.le hα0 hα1) ω

end CoboundaryDecomposition

end Papers.arxiv_2609_39144

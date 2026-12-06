module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingjie Zhou, Shubin Fu, Eric Tsz Shun
   Chung, "An algebraic multiscale preconditioner for large sparse SPD matrices",
   arXiv:2606.04864, https://arxiv.org/abs/2606.04864v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2606_04864.CoarseSpace
public import Papers.arxiv_2606_04864.TwoLevelConvergence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import PaperLib.Analysis.Matrix.Loewner.Basic
import Papers.arxiv_2606_04864.VariationalModel
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Canonical Smoother Bounds, Two-Level Multiscale Convergence, and Non-Vacuity Witnesses

Under standard Lean axioms, this module completes the convergence analysis of Yingjie Zhou,
Shubin Fu, and Eric Tsz Shun Chung, *An algebraic multiscale preconditioner for large sparse SPD
matrices* (`arXiv:2606.04864`):

1. **Canonical damped `S`-Jacobi smoother**: closed-form smoother `R = (ω / Λ) • S⁻¹` with
   `Λ = λ_max(S^{-1/2} A S^{-1/2})`, positive definiteness of its symmetrized smoother for
   `ω ∈ (0, 2)`, and sharp smoother comparison bound `C ≤ Λ` at `ω = 1`.
2. **Main two-level algebraic multiscale convergence theorem**:
   minimum excluded local eigenvalue `μ_c = min_{m_i < |Ω_i|} λ_{m_i+1}^{(i)}`, nontrivial
   coarse-complement projector `1 - Π_A ≠ 0` when at least one subdomain omits a mode, automatic
   upper bound `μ_c ≤ C`, two-level error propagation bound `‖E_TG‖_A^2 ≤ 1 - μ_c / C`, combined
   condition number bound `κ(P_TL^{-1} A) ≤ C / μ_c`, and closed-form specialization to the
   damped `S`-Jacobi smoother (`C ≤ Λ`).
3. **Connected-subdomain positivity of `μ_c`**: characterization of the kernel of
   `localNeumannMatrix A s` as constant vectors on positive-conductance connected subdomains,
   proving `0 < localEigenvalue hA s k` for all `k ≥ 1` and hence `0 < μ_c` whenever every
   subdomain is connected and `m_i ≥ 1`.
4. **End-to-end non-vacuity witnesses**: `2 × 2` SPD two-level convergence witness and an
   explicit high-contrast 4-cell Darcy conductance network partitioned into two connected 2-node
   subdomains satisfying all hypotheses of Theorem 4 (`main-text.tex:596–608`) and Theorem 1
   (`main-text.tex:459–468`) jointly.

## Main declarations

- `Papers.arxiv_2606_04864.scaledMaxEigenvalue`,
  `Papers.arxiv_2606_04864.dampedJacobiSmoother`,
  `Papers.arxiv_2606_04864.posDef_symmetrizedSmoother_dampedJacobi`,
  `Papers.arxiv_2606_04864.smootherSpectralConst_dampedJacobi_le`.
- `Papers.arxiv_2606_04864.coarseMinExcludedEigenvalue`,
  `Papers.arxiv_2606_04864.coarseMinExcludedEigenvalue_le`,
  `Papers.arxiv_2606_04864.coarseMinExcludedEigenvalue_mono`,
  `Papers.arxiv_2606_04864.one_sub_coarseProjector_multiscale_ne_zero`,
  `Papers.arxiv_2606_04864.twoLevel_multiscale_convergence`,
  `Papers.arxiv_2606_04864.twoLevel_multiscale_convergence_minEigenvalue`,
  `Papers.arxiv_2606_04864.twoLevel_multiscale_convergence_dampedJacobi`.
- `Papers.arxiv_2606_04864.SubdomainConductanceAdj`,
  `Papers.arxiv_2606_04864.SubdomainConductanceConnected`,
  `Papers.arxiv_2606_04864.localEigenvalue_pos_of_connected`,
  `Papers.arxiv_2606_04864.coarseMinExcludedEigenvalue_pos_of_connected`.
- `Papers.arxiv_2606_04864.two_by_two_spd_witness`,
  `Papers.arxiv_2606_04864.exists_highContrast_darcy_twoLevel_convergence_witness`.

## Source correspondence

- `main-text.tex`, Section 4, Theorem 4 (`main-text.tex:596–654`): `coarseMinExcludedEigenvalue`,
  `twoLevel_multiscale_convergence`, `twoLevel_multiscale_convergence_minEigenvalue`,
  `twoLevel_multiscale_convergence_dampedJacobi`, `localEigenvalue_pos_of_connected`,
  `coarseMinExcludedEigenvalue_pos_of_connected`,
  `exists_highContrast_darcy_twoLevel_convergence_witness`.

## Formalization Notes

- Inherits the repaired sign hypotheses (`hoff` and `hrow`) of Lemma 3
  (`main-text.tex:540–593`) and includes the active-subdomain guard `hact`
  (`∃ i₀, m i₀ < (Ω i₀).card`, `0 < μ_c`) for well-definedness of `μ_c` and `C / μ_c`, as
  documented in `README.md#formalization-notes`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2606_04864

/-! ### 1. Canonical Damped `S`-Jacobi Smoother -/

section SqrtHelpers

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma isSymm_inv_sqrt (A : Matrix I I ℝ) : ((CFC.sqrt A)⁻¹).IsSymm := by
  have hsym : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]

private lemma isUnit_sqrt_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) : IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

private lemma isUnit_det_sqrt_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hA)

private lemma inv_sqrt_mul_eq_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A = CFC.sqrt A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc (CFC.sqrt A)⁻¹ * A = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) := by rw [hsq]
    _ = CFC.sqrt A := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hA),
        Matrix.one_mul]

private lemma inv_sqrt_mul_inv_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc, inv_sqrt_mul_eq_sqrt hA,
    Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hA)])).symm

private lemma sqrt_mul_inv_eq_inv_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    CFC.sqrt A * A⁻¹ = (CFC.sqrt A)⁻¹ := by
  rw [← inv_sqrt_mul_inv_sqrt hA, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_of_posDef hA), Matrix.one_mul]

end SqrtHelpers

section DampedJacobi

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positive definiteness of `(CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹` for `A.PosDef` and `S.PosDef`. -/
theorem posDef_inv_sqrt_mul_mul_inv_sqrt {A S : Matrix I I ℝ} (hA : A.PosDef) (hS : S.PosDef) :
    ((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹).PosDef := by
  rw [show (CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹ = ((CFC.sqrt S)⁻¹)ᴴ * A * (CFC.sqrt S)⁻¹ by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_inv_sqrt S).eq]]
  exact hA.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef hS)))

/-- Largest eigenvalue `Λ = λ_max(S^{-1/2} A S^{-1/2})` of `A` relative to `S`. -/
noncomputable def scaledMaxEigenvalue {A S : Matrix I I ℝ} (hA : A.PosDef) (hS : S.PosDef) : ℝ :=
  (posDef_inv_sqrt_mul_mul_inv_sqrt hA hS).isHermitian.isSymm.maxEigenvalue

/-- Definitional expansion of `scaledMaxEigenvalue`. -/
theorem scaledMaxEigenvalue_def {A S : Matrix I I ℝ} (hA : A.PosDef) (hS : S.PosDef) :
    scaledMaxEigenvalue hA hS =
      (posDef_inv_sqrt_mul_mul_inv_sqrt hA hS).isHermitian.isSymm.maxEigenvalue := by rfl

/-- Strict positivity of `scaledMaxEigenvalue` on `[Nonempty I]`. -/
theorem scaledMaxEigenvalue_pos [Nonempty I] {A S : Matrix I I ℝ} (hA : A.PosDef) (hS : S.PosDef) :
    0 < scaledMaxEigenvalue hA hS :=
  (posDef_inv_sqrt_mul_mul_inv_sqrt hA hS).maxEigenvalue_pos

/-- Canonical damped `S`-Jacobi smoother `R = (ω / Λ) • S⁻¹` with relaxation parameter `ω : ℝ`. -/
noncomputable def dampedJacobiSmoother {A S : Matrix I I ℝ} (hA : A.PosDef) (hS : S.PosDef)
    (ω : ℝ) : Matrix I I ℝ := (ω / scaledMaxEigenvalue hA hS) • S⁻¹

/-- Definitional expansion of `dampedJacobiSmoother`. -/
theorem dampedJacobiSmoother_def {A S : Matrix I I ℝ} (hA : A.PosDef) (hS : S.PosDef) (ω : ℝ) :
    dampedJacobiSmoother hA hS ω = (ω / scaledMaxEigenvalue hA hS) • S⁻¹ := by rfl

/-- Symmetry of `dampedJacobiSmoother hA hS ω`. -/
theorem isSymm_dampedJacobiSmoother {A S : Matrix I I ℝ} (hA : A.PosDef) (hS : S.PosDef)
    (ω : ℝ) : (dampedJacobiSmoother hA hS ω).IsSymm := by
  have hSinv : S⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.isHermitian.isSymm.eq]
  exact hSinv.smul _

private lemma sqrt_mul_symmetrizedSmoother_dampedJacobi {A S : Matrix I I ℝ}
    (hA : A.PosDef) (hS : S.PosDef) (ω : ℝ) :
    CFC.sqrt S * symmetrizedSmoother A (dampedJacobiSmoother hA hS ω) * CFC.sqrt S =
      (2 * (ω / scaledMaxEigenvalue hA hS)) • (1 : Matrix I I ℝ) -
        ((ω / scaledMaxEigenvalue hA hS) ^ 2) • ((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹) := by
  let α := ω / scaledMaxEigenvalue hA hS
  have hdetSqrtS := isUnit_det_sqrt_of_posDef hS
  have hSinv_Sqrt : S⁻¹ * CFC.sqrt S = (CFC.sqrt S)⁻¹ := by
    rw [← inv_sqrt_mul_inv_sqrt hS, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetSqrtS,
      Matrix.mul_one]
  rw [symmetrizedSmoother_def, (isSymm_dampedJacobiSmoother hA hS ω).eq, dampedJacobiSmoother_def]
  change CFC.sqrt S * (α • S⁻¹ + α • S⁻¹ - (α • S⁻¹) * A * (α • S⁻¹)) * CFC.sqrt S = _
  have hlin1 : CFC.sqrt S * (α • S⁻¹ + α • S⁻¹) * CFC.sqrt S = (2 * α) • 1 := by
    rw [← add_smul, two_mul, Matrix.mul_smul, Matrix.smul_mul, sqrt_mul_inv_eq_inv_sqrt hS,
      Matrix.nonsing_inv_mul _ hdetSqrtS]
  have hlin2 : CFC.sqrt S * ((α • S⁻¹) * A * (α • S⁻¹)) * CFC.sqrt S =
      (α ^ 2) • ((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; congr 1
    calc CFC.sqrt S * (S⁻¹ * A * S⁻¹) * CFC.sqrt S
        = (CFC.sqrt S * S⁻¹) * A * (S⁻¹ * CFC.sqrt S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [sqrt_mul_inv_eq_inv_sqrt hS, hSinv_Sqrt]
  rw [Matrix.mul_sub, Matrix.sub_mul, hlin1, hlin2]

/-- For `ω ∈ (0, 2)`, `symmetrizedSmoother A (dampedJacobiSmoother hA hS ω)` is
symmetric positive definite. -/
theorem posDef_symmetrizedSmoother_dampedJacobi {A S : Matrix I I ℝ}
    (hA : A.PosDef) (hS : S.PosDef) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) :
    (symmetrizedSmoother A (dampedJacobiSmoother hA hS ω)).PosDef := by
  by_cases hI : Nonempty I
  · let Λ := scaledMaxEigenvalue hA hS
    have hΛ_pos : 0 < Λ := scaledMaxEigenvalue_pos hA hS
    let α := ω / Λ
    let M := (CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹
    have hM : M.PosDef := posDef_inv_sqrt_mul_mul_inv_sqrt hA hS
    have hrhs_pd : ((2 * α) • (1 : Matrix I I ℝ) - (α ^ 2) • M).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr
          ((Matrix.isSymm_one.smul (2 * α)).sub (hM.isHermitian.isSymm.smul (α ^ 2)))) fun x hx ↦ ?_
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      have hx_pos : 0 < x ⬝ᵥ x := by
        simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
      have hM_le : x ⬝ᵥ (M *ᵥ x) ≤ Λ * (x ⬝ᵥ x) :=
        hM.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
      have hα2_le : α ^ 2 * (x ⬝ᵥ (M *ᵥ x)) ≤ (α ^ 2 * Λ) * (x ⬝ᵥ x) :=
        (mul_le_mul_of_nonneg_left hM_le (sq_nonneg α)).trans_eq (by ring)
      have hcoef_pos : 0 < 2 * α - α ^ 2 * Λ := by
        rw [show 2 * α - α ^ 2 * Λ = α * (2 - α * Λ) by ring, div_mul_cancel₀ ω hΛ_pos.ne']
        exact mul_pos (div_pos hω0 hΛ_pos) (sub_pos.mpr hω2)
      linarith [mul_pos hcoef_pos hx_pos]
    have hstar : star (CFC.sqrt S) = CFC.sqrt S := by
      have hsymS : (CFC.sqrt S).IsSymm := by
        rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hsymS.eq]
    rw [← sqrt_mul_symmetrizedSmoother_dampedJacobi hA hS ω] at hrhs_pd
    nth_rewrite 1 [← hstar] at hrhs_pd
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_sqrt_of_posDef hS)).mp hrhs_pd
  · have : IsEmpty I := not_nonempty_iff.mp hI
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_symmetrizedSmoother hA.isHermitian.isSymm _)) fun x hx ↦ ?_
    exact absurd (Subsingleton.elim x 0) hx

/-- Sharp smoother comparison bound `smootherSpectralConst A S (dampedJacobiSmoother hA hS 1) ≤ Λ`.
-/
theorem smootherSpectralConst_dampedJacobi_le [Nonempty I] {A S : Matrix I I ℝ}
    (hA : A.PosDef) (hS : S.PosDef) :
    smootherSpectralConst A S (dampedJacobiSmoother hA hS 1) hA hS
      (posDef_symmetrizedSmoother_dampedJacobi hA hS zero_lt_one one_lt_two) ≤
      scaledMaxEigenvalue hA hS := by
  let R := dampedJacobiSmoother hA hS 1
  have hR_pd := posDef_symmetrizedSmoother_dampedJacobi hA hS zero_lt_one one_lt_two
  let Λ := scaledMaxEigenvalue hA hS
  have hΛ_pos : 0 < Λ := scaledMaxEigenvalue_pos hA hS
  have hdual_eq : dualSymmetrizedSmoother A R = symmetrizedSmoother A R := by
    rw [dualSymmetrizedSmoother_eq_symmetrizedSmoother_transpose,
      (isSymm_dampedJacobiSmoother hA hS 1).eq]
  let M := (CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹
  have hM : M.PosDef := posDef_inv_sqrt_mul_mul_inv_sqrt hA hS
  have hdetSqrtS := isUnit_det_sqrt_of_posDef hS
  let B := CFC.sqrt S * dualSymmetrizedSmoother A R * CFC.sqrt S
  have hB_eq : B = (2 * Λ⁻¹) • (1 : Matrix I I ℝ) - (Λ⁻¹ ^ 2) • M := by
    simpa only [B, hdual_eq, one_div] using sqrt_mul_symmetrizedSmoother_dampedJacobi hA hS 1
  have hRtilde_pd := (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA R).mp hR_pd
  have hB_pd : B.PosDef := by
    have hsymS : (CFC.sqrt S).IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    have hB_conj : B = (CFC.sqrt S)ᴴ * dualSymmetrizedSmoother A R * CFC.sqrt S := by
      dsimp only [B]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsymS.eq]
    rw [hB_conj]
    exact hRtilde_pd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_sqrt_of_posDef hS))
  have hB_inv : B⁻¹ = (CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹ :=
    Matrix.inv_eq_left_inv <| by
      have hdetRt := (Matrix.isUnit_iff_isUnit_det _).mp hRtilde_pd.isUnit
      calc ((CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹) * B
          = (CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ *
              ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * dualSymmetrizedSmoother A R * CFC.sqrt S := by
                simp only [B, Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.nonsing_inv_mul _ hdetSqrtS, Matrix.mul_one,
                Matrix.mul_assoc (CFC.sqrt S)⁻¹ (dualSymmetrizedSmoother A R)⁻¹,
                Matrix.nonsing_inv_mul _ hdetRt, Matrix.mul_one,
                Matrix.nonsing_inv_mul _ hdetSqrtS]
  have hloewner_B : Λ⁻¹ • (1 : Matrix I I ℝ) ≤ B := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        (hB_pd.isHermitian.isSymm.sub (Matrix.isSymm_one.smul Λ⁻¹))) fun x ↦ ?_
    rw [star_trivial, hB_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hscaled : Λ⁻¹ ^ 2 * (x ⬝ᵥ (M *ᵥ x)) ≤ Λ⁻¹ * (x ⬝ᵥ x) := by
      calc Λ⁻¹ ^ 2 * (x ⬝ᵥ (M *ᵥ x))
          ≤ Λ⁻¹ ^ 2 * (Λ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left
              (hM.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x) (sq_nonneg _)
        _ = (Λ⁻¹ * (Λ⁻¹ * Λ)) * (x ⬝ᵥ x) := by ring
        _ = Λ⁻¹ * (x ⬝ᵥ x) := by rw [inv_mul_cancel₀ hΛ_pos.ne', mul_one]
    linarith
  have hinv_le : B⁻¹ ≤ (Λ⁻¹ • (1 : Matrix I I ℝ))⁻¹ :=
    (Matrix.PosDef.one.smul (inv_pos.mpr hΛ_pos)).inv_le_inv hloewner_B
  have hinv_smul1 : (Λ⁻¹ • (1 : Matrix I I ℝ))⁻¹ = Λ • (1 : Matrix I I ℝ) :=
    Matrix.inv_eq_left_inv <| by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hΛ_pos.ne', one_smul, Matrix.mul_one]
  rw [hinv_smul1, hB_inv] at hinv_le
  have hpsd := Matrix.le_iff.mp hinv_le
  rw [smootherSpectralConst_def]
  refine (posDef_inv_sqrt_mul_inv_dual_mul_inv_sqrt
    hA hS hR_pd).isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
  have hnn : 0 ≤ x ⬝ᵥ ((Λ • (1 : Matrix I I ℝ) -
      (CFC.sqrt S)⁻¹ * (dualSymmetrizedSmoother A R)⁻¹ * (CFC.sqrt S)⁻¹) *ᵥ x) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hnn
  linarith

end DampedJacobi

/-! ### 2. Two-Level Algebraic Multiscale Convergence (`thm:convergence`) -/

section MinExcludedEigenvalue

variable {ι I : Type*} [Fintype I] [DecidableEq I]

/-- Minimum first-excluded local eigenvalue
$\mu_c = \min_{m_i < |\Omega_i|} \lambda_{m_i+1}^{(i)}$ across active subdomains. -/
noncomputable def coarseMinExcludedEigenvalue {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) : ℝ :=
  sInf {lam : ℝ | ∃ (i : ι) (hi : m i < (Ω i).card), lam = localEigenvalue hA (Ω i) ⟨m i, hi⟩}

/-- Definitional unfolding of `coarseMinExcludedEigenvalue`. -/
theorem coarseMinExcludedEigenvalue_def {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) :
    coarseMinExcludedEigenvalue hA Ω m =
      sInf {lam : ℝ | ∃ (i : ι) (hi : m i < (Ω i).card),
        lam = localEigenvalue hA (Ω i) ⟨m i, hi⟩} := by rfl

private lemma finite_excludedEigenvalues [Finite ι] {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) :
    {lam : ℝ | ∃ (i : ι) (hi : m i < (Ω i).card),
      lam = localEigenvalue hA (Ω i) ⟨m i, hi⟩}.Finite := by
  refine (Set.finite_range
    (fun p : {i : ι // m i < (Ω i).card} ↦ localEigenvalue hA (Ω p.1) ⟨m p.1, p.2⟩)).subset ?_
  rintro lam ⟨i, hi, rfl⟩
  exact ⟨⟨i, hi⟩, rfl⟩

/-- Upper bound `coarseMinExcludedEigenvalue hA Ω m ≤ localEigenvalue hA (Ω i) ⟨m i, hi⟩` for
every subdomain `i` with `m i < (Ω i).card`. -/
theorem coarseMinExcludedEigenvalue_le [Finite ι] {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) (i : ι) (hi : m i < (Ω i).card) :
    coarseMinExcludedEigenvalue hA Ω m ≤ localEigenvalue hA (Ω i) ⟨m i, hi⟩ :=
  csInf_le (finite_excludedEigenvalues hA Ω m).bddBelow ⟨i, hi, rfl⟩

/-- Nonnegativity `0 ≤ coarseMinExcludedEigenvalue hA Ω m` when `A` has nonpositive off-diagonal
entries and at least one subdomain satisfies `m i < (Ω i).card`. -/
theorem coarseMinExcludedEigenvalue_nonneg {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (Ω : ι → Finset I) (m : ι → ℕ)
    (hact : ∃ i : ι, m i < (Ω i).card) :
    0 ≤ coarseMinExcludedEigenvalue hA Ω m := by
  obtain ⟨i₀, hi₀⟩ := hact
  refine le_csInf ⟨localEigenvalue hA (Ω i₀) ⟨m i₀, hi₀⟩, i₀, hi₀, rfl⟩ ?_
  rintro _ ⟨i, hi, rfl⟩
  exact localEigenvalue_nonneg hA hoff (Ω i) ⟨m i, hi⟩

/-- Strict positivity characterization for `coarseMinExcludedEigenvalue` on active subdomains. -/
theorem coarseMinExcludedEigenvalue_pos_iff [Finite ι] {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) (m : ι → ℕ) (hact : ∃ i : ι, m i < (Ω i).card) :
    0 < coarseMinExcludedEigenvalue hA Ω m ↔
      ∀ i (hi : m i < (Ω i).card), 0 < localEigenvalue hA (Ω i) ⟨m i, hi⟩ := by
  refine ⟨fun hpos i hi ↦ lt_of_lt_of_le hpos (coarseMinExcludedEigenvalue_le hA Ω m i hi),
    fun hall ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hact
  have hne : {lam : ℝ | ∃ (i : ι) (hi : m i < (Ω i).card),
      lam = localEigenvalue hA (Ω i) ⟨m i, hi⟩}.Nonempty :=
    ⟨localEigenvalue hA (Ω i₀) ⟨m i₀, hi₀⟩, i₀, hi₀, rfl⟩
  obtain ⟨lam₀, ⟨i₁, hi₁, rfl⟩, hmin⟩ :=
    (finite_excludedEigenvalues hA Ω m).exists_minimalFor id _ hne
  have hle_inf : localEigenvalue hA (Ω i₁) ⟨m i₁, hi₁⟩ ≤ coarseMinExcludedEigenvalue hA Ω m := by
    refine le_csInf hne ?_
    rintro _ ⟨i, hi, rfl⟩
    by_contra hlt; push Not at hlt
    exact not_lt.mpr (hmin ⟨i, hi, rfl⟩ hlt.le) hlt
  exact lt_of_lt_of_le (hall i₁ hi₁) hle_inf

/-- Monotonicity of `coarseMinExcludedEigenvalue` as local mode counts `m ≤ m'` increase. -/
theorem coarseMinExcludedEigenvalue_mono [Finite ι] {A : Matrix I I ℝ} (hA : A.IsSymm)
    (Ω : ι → Finset I) {m m' : ι → ℕ} (hm : ∀ i, m i ≤ m' i)
    (hact : ∃ i : ι, m' i < (Ω i).card) :
    coarseMinExcludedEigenvalue hA Ω m ≤ coarseMinExcludedEigenvalue hA Ω m' := by
  obtain ⟨i₀, hi₀⟩ := hact
  refine le_csInf ⟨localEigenvalue hA (Ω i₀) ⟨m' i₀, hi₀⟩, i₀, hi₀, rfl⟩ ?_
  rintro _ ⟨i, hi, rfl⟩
  have hmi : m i < (Ω i).card := lt_of_le_of_lt (hm i) hi
  exact (coarseMinExcludedEigenvalue_le hA Ω m i hmi).trans
    (localEigenvalue_mono hA (Ω i) (Fin.mk_le_of_le_val (hm i)))

end MinExcludedEigenvalue

section MultiscaleConvergence

variable {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]

/-- Whenever at least one subdomain omits an eigenvector (`∃ i₀, m i₀ < (Ω i₀).card`), the
multiscale coarse-complement projector `1 - coarseProjector A (multiscaleProlongation hA Ω m)` is
nonzero. -/
theorem one_sub_coarseProjector_multiscale_ne_zero
    {A : Matrix I I ℝ} (hA : A.IsSymm) {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) (m : ι → ℕ)
    (hact : ∃ i₀ : ι, m i₀ < (Ω i₀).card) :
    1 - coarseProjector A (multiscaleProlongation hA Ω m) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hact
  let W := multiscaleProlongation hA Ω m
  let S := globalWeightMatrix A Ω
  let v₀ : I → ℝ := (subdomainRestriction (Ω i₀))ᵀ *ᵥ localEigenvector hA (Ω i₀) ⟨m i₀, hi₀⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    have hres : subdomainRestriction (Ω i₀) *ᵥ v₀ = 0 := by simp [hv0]
    rw [subdomainRestriction_mulVec_transpose_self] at hres
    have hnorm := localEigenvector_orthonormal hA (hs i₀) ⟨m i₀, hi₀⟩ ⟨m i₀, hi₀⟩
    simp [hres] at hnorm
  have horth_W : Wᵀ *ᵥ (S *ᵥ v₀) = 0 := by
    ext ⟨i, k⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have hcol : ∀ j : I, W j ⟨i, k⟩ =
        (if hk : k.1 < (Ω i).card then
          (subdomainRestriction (Ω i))ᵀ *ᵥ localEigenvector hA (Ω i) ⟨k.1, hk⟩
        else 0) j := fun j ↦ congrFun (multiscaleProlongation_col hA Ω m ⟨i, k⟩) j
    simp_rw [hcol]
    split_ifs with hk
    · change dotProduct ((subdomainRestriction (Ω i))ᵀ *ᵥ localEigenvector hA (Ω i) ⟨k.1, hk⟩)
        (S *ᵥ v₀) = 0
      rw [show S = globalWeightMatrix A Ω from rfl, globalWeightMatrix_def, Matrix.sum_mulVec,
        dotProduct_sum]
      by_cases hii₀ : i = i₀
      · subst hii₀
        rw [Finset.sum_eq_single i]
        · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            subdomainRestriction_mulVec_transpose_self, Matrix.dotProduct_mulVec,
            ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.vecMul_vecMul,
            subdomainRestriction_mul_transpose_self, Matrix.vecMul_one,
            localEigenvector_orthonormal hA (hs i), ite_eq_right_iff]
          intro hmk; exact absurd (congrArg Fin.val hmk) (Nat.ne_of_lt k.2)
        · intro i' _ hi'i
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            subdomainRestriction_mulVec_transpose_of_disjoint (hpart.disjoint hi'i)]; simp
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · refine Finset.sum_eq_zero fun i' _ ↦ ?_
        by_cases hi'i₀ : i' = i₀
        · subst hi'i₀
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            subdomainRestriction_mulVec_transpose_self, Matrix.dotProduct_mulVec,
            ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.vecMul_vecMul,
            subdomainRestriction_mul_transpose_of_disjoint (hpart.disjoint hii₀)]; simp
        · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            subdomainRestriction_mulVec_transpose_of_disjoint (hpart.disjoint hi'i₀)]; simp
    · simp
  intro hproj_zero
  have hfix : coarseProjector A W *ᵥ v₀ = v₀ := by
    have h := congrArg (· *ᵥ v₀) hproj_zero
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, sub_eq_zero] at h
    exact h.symm
  let y : CoarseIdx m → ℝ := (Wᵀ * A * W).pinv *ᵥ (Wᵀ *ᵥ (A *ᵥ v₀))
  have hv₀_eq_Wy : W *ᵥ y = v₀ := by
    simpa only [y, coarseProjector_def, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hfix
  have hS_pos : 0 < dotProduct v₀ (S *ᵥ v₀) := by
    simpa only [star_trivial] using
      (posDef_globalWeightMatrix hpart hs).dotProduct_mulVec_pos hv₀_ne
  have hS_zero : dotProduct v₀ (S *ᵥ v₀) = 0 := by
    calc dotProduct v₀ (S *ᵥ v₀)
        = dotProduct (W *ᵥ y) (S *ᵥ v₀) := by rw [hv₀_eq_Wy]
      _ = dotProduct y (Wᵀ *ᵥ (S *ᵥ v₀)) := by
            rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      _ = 0 := by rw [horth_W, dotProduct_zero]
  linarith

/-- **Main Two-Level Algebraic Multiscale Convergence Theorem**:
for an SPD matrix `A` with nonpositive off-diagonals and nonnegative row sums, a non-overlapping
subdomain partition `Ω` with PD local weight matrices, a smoother `R` with PD symmetrized smoother,
and any `μ_c > 0` satisfying `μ_c ≤ λ_{m_i+1}^{(i)}` on every subdomain with `m_i < |Ω_i|`,
the two-level error operator `E_TG` and preconditioner `P_TL` satisfy `μ_c ≤ C`,
`‖E_TG‖_A^2 ≤ 1 - μ_c / C`, and `κ(P_TL^{-1} A) ≤ C / μ_c`. -/
theorem twoLevel_multiscale_convergence
    {A R : Matrix I I ℝ} (hA : A.PosDef) (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k) {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) (m : ι → ℕ)
    (hact : ∃ i₀ : ι, m i₀ < (Ω i₀).card) {μ_c : ℝ} (hμ_pos : 0 < μ_c)
    (hμ : ∀ i (hi : m i < (Ω i).card),
      μ_c ≤ localEigenvalue hA.isHermitian.isSymm (Ω i) ⟨m i, hi⟩) :
    let hS := posDef_globalWeightMatrix hpart hs
    let W := multiscaleProlongation hA.isHermitian.isSymm Ω m
    let C := smootherSpectralConst A (globalWeightMatrix A Ω) R hA hS hR
    μ_c ≤ C ∧
      energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - μ_c / C ∧
      precondCondNumber hA (posDef_twoLevelPrecond hA hR W) ≤ C / μ_c := by
  classical
  intro hS W C
  have hI : Nonempty I := by
    obtain ⟨i₀, hi₀⟩ := hact
    obtain ⟨u, _⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hi₀)
    exact ⟨u⟩
  have happrox : ∀ v : I → ℝ, ∃ y : CoarseIdx m → ℝ,
      Matrix.energyQuad (globalWeightMatrix A Ω) (v - W *ᵥ y) ≤
        (1 / μ_c) * Matrix.energyQuad A v := fun v ↦ by
    obtain ⟨x_c, hx_c, hle⟩ := exists_mem_multiscaleCoarseSpace_globalWeightMatrix_le
      hA.isHermitian.isSymm hoff hrow hpart hs m hμ v
    obtain ⟨y, rfl⟩ := (mem_multiscaleCoarseSpace_iff hA.isHermitian.isSymm Ω m x_c).mp hx_c
    refine ⟨y, ?_⟩
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ_pos, mul_comm]
    exact hle
  have hμC : μ_c ≤ C := approx_const_le_smootherSpectralConst_of_ne hA hS hR
    (one_sub_coarseProjector_multiscale_ne_zero hA.isHermitian.isSymm hpart hs m hact)
    hμ_pos happrox
  have hres := energyOpNorm_sq_twoLevelErrorOp_le_of_approx hA hS hR W hμ_pos hμC happrox
  exact ⟨hμC, hres.1, hres.2⟩

/-- Specialization of `twoLevel_multiscale_convergence` to the exact minimum excluded local
eigenvalue `μ_c = coarseMinExcludedEigenvalue hA Ω m`. -/
theorem twoLevel_multiscale_convergence_minEigenvalue
    {A R : Matrix I I ℝ} (hA : A.PosDef) (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k) {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef)
    (hR : (symmetrizedSmoother A R).PosDef) (m : ι → ℕ)
    (hact : ∃ i₀ : ι, m i₀ < (Ω i₀).card)
    (hμ_pos : 0 < coarseMinExcludedEigenvalue hA.isHermitian.isSymm Ω m) :
    let hS := posDef_globalWeightMatrix hpart hs
    let W := multiscaleProlongation hA.isHermitian.isSymm Ω m
    let μ_c := coarseMinExcludedEigenvalue hA.isHermitian.isSymm Ω m
    let C := smootherSpectralConst A (globalWeightMatrix A Ω) R hA hS hR
    μ_c ≤ C ∧
      energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - μ_c / C ∧
      precondCondNumber hA (posDef_twoLevelPrecond hA hR W) ≤ C / μ_c :=
  twoLevel_multiscale_convergence hA hoff hrow hpart hs hR m hact hμ_pos
    (coarseMinExcludedEigenvalue_le hA.isHermitian.isSymm Ω m)

/-- Closed-form two-level algebraic multiscale convergence bound using the canonical damped
`S`-Jacobi smoother `R = dampedJacobiSmoother hA hS 1`, where `C ≤ Λ = λ_max(S^{-1/2} A S^{-1/2})`
gives `‖E_TG‖_A^2 ≤ 1 - μ_c / Λ` and `κ(P_TL^{-1} A) ≤ Λ / μ_c`. -/
theorem twoLevel_multiscale_convergence_dampedJacobi
    {A : Matrix I I ℝ} (hA : A.PosDef) (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k) {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω)
    (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) (m : ι → ℕ)
    (hact : ∃ i₀ : ι, m i₀ < (Ω i₀).card) {μ_c : ℝ} (hμ_pos : 0 < μ_c)
    (hμ : ∀ i (hi : m i < (Ω i).card),
      μ_c ≤ localEigenvalue hA.isHermitian.isSymm (Ω i) ⟨m i, hi⟩) :
    let hS := posDef_globalWeightMatrix hpart hs
    let R := dampedJacobiSmoother hA hS 1
    let hR := posDef_symmetrizedSmoother_dampedJacobi hA hS zero_lt_one one_lt_two
    let W := multiscaleProlongation hA.isHermitian.isSymm Ω m
    let Λ := scaledMaxEigenvalue hA hS
    μ_c ≤ Λ ∧
      energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - μ_c / Λ ∧
      precondCondNumber hA (posDef_twoLevelPrecond hA hR W) ≤ Λ / μ_c := by
  intro hS R hR W Λ
  have : Nonempty I := by
    obtain ⟨i₀, hi₀⟩ := hact
    obtain ⟨u, _⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hi₀)
    exact ⟨u⟩
  obtain ⟨hμC, herrC, hcondC⟩ :=
    twoLevel_multiscale_convergence hA hoff hrow hpart hs hR m hact hμ_pos hμ
  have hC_le_Λ : smootherSpectralConst A (globalWeightMatrix A Ω) R hA hS hR ≤ Λ :=
    smootherSpectralConst_dampedJacobi_le hA hS
  have hμ_le_Λ : μ_c ≤ Λ := hμC.trans hC_le_Λ
  have hC_pos : 0 < smootherSpectralConst A (globalWeightMatrix A Ω) R hA hS hR :=
    hμ_pos.trans_le hμC
  refine ⟨hμ_le_Λ, ?_, ?_⟩
  · have hdiv : μ_c / Λ ≤ μ_c / smootherSpectralConst A (globalWeightMatrix A Ω) R hA hS hR :=
      div_le_div_of_nonneg_left hμ_pos.le hC_pos hC_le_Λ
    linarith
  · exact hcondC.trans (div_le_div_of_nonneg_right hC_le_Λ hμ_pos.le)

end MultiscaleConvergence

/-! ### 3. Connected-Subdomain Positivity of `μ_c` -/

section ConnectedSubdomainSpectrum

variable {I : Type*}

/-- Positive-conductance adjacency `u ≠ v ∧ A u v < 0` inside subdomain `s`. -/
def SubdomainConductanceAdj (A : Matrix I I ℝ) (s : Finset I) (u v : s) : Prop :=
  u ≠ v ∧ A u v < 0

/-- Definitional unfolding of `SubdomainConductanceAdj`. -/
theorem subdomainConductanceAdj_def (A : Matrix I I ℝ) (s : Finset I) (u v : s) :
    SubdomainConductanceAdj A s u v ↔ u ≠ v ∧ A u v < 0 := by exact Iff.rfl

/-- Reflexive-transitive connectivity along positive-conductance edges inside subdomain `s`. -/
def SubdomainConductanceConnected (A : Matrix I I ℝ) (s : Finset I) (u v : s) : Prop :=
  Relation.ReflTransGen (SubdomainConductanceAdj A s) u v

/-- Definitional unfolding of `SubdomainConductanceConnected`. -/
theorem subdomainConductanceConnected_def (A : Matrix I I ℝ) (s : Finset I) (u v : s) :
    SubdomainConductanceConnected A s u v ↔
      Relation.ReflTransGen (SubdomainConductanceAdj A s) u v := by exact Iff.rfl

section ConnectedSpectrumTheorems

variable [Fintype I] [DecidableEq I]

/-- On a connected subdomain `s`, every vector in `ker(localNeumannMatrix A s)` is constant. -/
theorem localNeumannMatrix_mulVec_eq_zero_const {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) {s : Finset I}
    (hconn : ∀ u v : s, SubdomainConductanceConnected A s u v) {y : s → ℝ}
    (hy : localNeumannMatrix A s *ᵥ y = 0) (u v : s) : y u = y v := by
  have hquad : Matrix.energyQuad (localNeumannMatrix A s) y = 0 := by
    rw [Matrix.energyQuad_apply, hy, dotProduct_zero]
  rw [energyQuad_neumannModifiedMatrix (isSymm_localStiffness hA s)] at hquad
  have hsum_zero : ∑ a : s, ∑ b : s, (if a = b then 0 else -localStiffness A s a b) *
      (y a - y b) ^ 2 = 0 := by linarith
  have hterm_nn : ∀ a b : s, 0 ≤ (if a = b then 0 else -localStiffness A s a b) *
      (y a - y b) ^ 2 := fun a b ↦ by
    split_ifs with hab
    · simp
    · rw [localStiffness_apply]
      exact mul_nonneg (neg_nonneg.mpr (hoff a b (Subtype.coe_ne_coe.mpr hab))) (sq_nonneg _)
  have hedge : ∀ {a b : s}, SubdomainConductanceAdj A s a b → y a = y b := by
    rintro a b ⟨hab, hAab⟩
    have hrow_le : ∑ b' : s, (if a = b' then 0 else -localStiffness A s a b') * (y a - y b') ^ 2 ≤
        ∑ a' : s, ∑ b' : s,
          (if a' = b' then 0 else -localStiffness A s a' b') * (y a' - y b') ^ 2 :=
      Finset.single_le_sum
        (f := fun a' : s ↦ ∑ b' : s, (if a' = b' then 0 else -localStiffness A s a' b') *
          (y a' - y b') ^ 2)
        (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hterm_nn a' b') (Finset.mem_univ a)
    have hterm_le : (if a = b then 0 else -localStiffness A s a b) * (y a - y b) ^ 2 ≤
        ∑ b' : s, (if a = b' then 0 else -localStiffness A s a b') * (y a - y b') ^ 2 :=
      Finset.single_le_sum (fun b' _ ↦ hterm_nn a b') (Finset.mem_univ b)
    have hrow_eq_zero : ∑ a' : s, ∑ b' : s,
        (if a' = b' then 0 else -localStiffness A s a' b') * (y a' - y b') ^ 2 = 0 := by
      convert hsum_zero
    have hle0 : (-A a b) * (y a - y b) ^ 2 ≤ 0 := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), localStiffness_apply] at hterm_le
      exact (hterm_le.trans hrow_le).trans_eq hrow_eq_zero
    have hsq0 : (y a - y b) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle0 (neg_pos.mpr hAab)) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hpath : Relation.ReflTransGen (SubdomainConductanceAdj A s) u v := hconn u v
  induction hpath with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (hedge hadj)

/-- On a positive-conductance connected subdomain `s`, every higher local eigenvalue (`1 ≤ k.1`)
is strictly positive (`0 < localEigenvalue hA s k`). -/
theorem localEigenvalue_pos_of_connected {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) {s : Finset I}
    (hs : (localWeightMatrix A s).PosDef)
    (hconn : ∀ u v : s, SubdomainConductanceConnected A s u v)
    (k : Fin s.card) (hk : 1 ≤ k.1) :
    0 < localEigenvalue hA s k := by
  refine lt_of_le_of_ne (localEigenvalue_nonneg hA hoff s k) fun hzero ↦ ?_
  have hk0_lt : 0 < s.card := Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_lt hk k.2)
  let k₀ : Fin s.card := ⟨0, hk0_lt⟩
  have hk₀_ne_k : k₀ ≠ k := fun h ↦ by
    have hv : (0 : ℕ) = k.1 := congrArg Fin.val h
    omega
  have hlam₀_zero : localEigenvalue hA s k₀ = 0 :=
    le_antisymm (hzero ▸ localEigenvalue_mono hA s (Fin.mk_le_of_le_val (Nat.zero_le k.1)))
      (localEigenvalue_nonneg hA hoff s k₀)
  obtain ⟨u₀_val, hu₀⟩ := Finset.card_pos.mp hk0_lt
  let u₀ : s := ⟨u₀_val, hu₀⟩
  have hker_k : localNeumannMatrix A s *ᵥ localEigenvector hA s k = 0 := by
    have hp := PaperLib.Matrix.isPencilEigenpair_iff.mp
      (isPencilEigenpair_localEigenvector hA hs k)
    rw [← hzero, zero_smul] at hp
    exact hp.2
  have hker_k₀ : localNeumannMatrix A s *ᵥ localEigenvector hA s k₀ = 0 := by
    have hp := PaperLib.Matrix.isPencilEigenpair_iff.mp
      (isPencilEigenpair_localEigenvector hA hs k₀)
    rw [hlam₀_zero, zero_smul] at hp
    exact hp.2
  let c : ℝ := localEigenvector hA s k u₀
  let c₀ : ℝ := localEigenvector hA s k₀ u₀
  have hvec_k : localEigenvector hA s k = c • (1 : s → ℝ) := funext fun u ↦ by
    simp [c, localNeumannMatrix_mulVec_eq_zero_const hA hoff hconn hker_k u u₀]
  have hvec_k₀ : localEigenvector hA s k₀ = c₀ • (1 : s → ℝ) := funext fun u ↦ by
    simp [c₀, localNeumannMatrix_mulVec_eq_zero_const hA hoff hconn hker_k₀ u u₀]
  have h1_ne : (1 : s → ℝ) ≠ 0 := fun h1 ↦ by
    have := congrFun h1 u₀; simp at this
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hp := PaperLib.Matrix.isPencilEigenpair_iff.mp
      (isPencilEigenpair_localEigenvector hA hs k)
    apply hp.1; rw [hvec_k, hc0, zero_smul]
  have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ by
    have hp := PaperLib.Matrix.isPencilEigenpair_iff.mp
      (isPencilEigenpair_localEigenvector hA hs k₀)
    apply hp.1; rw [hvec_k₀, hc0, zero_smul]
  have horth := localEigenvector_orthonormal hA hs k₀ k
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk₀_ne_k), hvec_k₀, hvec_k, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← Matrix.energyQuad_apply] at horth
  have hq_pos : 0 < Matrix.energyQuad (localWeightMatrix A s) (1 : s → ℝ) := hs.energyQuad_pos h1_ne
  exact mul_ne_zero hc₀_ne (mul_ne_zero hc_ne hq_pos.ne') horth

/-- Whenever every subdomain `Ω i` is connected in the positive-conductance graph and retains at
least one mode (`1 ≤ m i`), the minimum excluded local eigenvalue `coarseMinExcludedEigenvalue` is
strictly positive. -/
theorem coarseMinExcludedEigenvalue_pos_of_connected {ι : Type*} [Finite ι]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    {Ω : ι → Finset I} (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef)
    (hconn : ∀ i (u v : Ω i), SubdomainConductanceConnected A (Ω i) u v)
    {m : ι → ℕ} (hm_one : ∀ i, 1 ≤ m i) (hact : ∃ i : ι, m i < (Ω i).card) :
    0 < coarseMinExcludedEigenvalue hA Ω m :=
  (coarseMinExcludedEigenvalue_pos_iff hA Ω m hact).mpr fun i hi ↦
    localEigenvalue_pos_of_connected hA hoff (hs i) (hconn i) ⟨m i, hi⟩ (hm_one i)

end ConnectedSpectrumTheorems

end ConnectedSubdomainSpectrum

/-! ### 4. End-to-End Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `2 × 2` diagonal SPD witness `A = diag(1, 4)`, `P = 1`, `W = col(1, 0)` verifying
joint satisfiability of the preconditioned condition number and two-level convergence theorems on
non-scalar matrices. -/
theorem two_by_two_spd_witness :
    ∃ (A P : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 1) ℝ)
      (hA : A.PosDef) (hP : P.PosDef),
      A ≠ P ∧ 1 - coarseProjector A W ≠ 0 ∧
      (symmetrizedSmoother A (dampedJacobiSmoother hA hP 1)).PosDef ∧
      energyOpNorm A (twoLevelErrorOp A (dampedJacobiSmoother hA hP 1) W) < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP : P.PosDef := Matrix.PosDef.one
  have hAP : A ≠ P := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h; simp [A, P] at h11
  have hW_ne : 1 - coarseProjector A W ≠ 0 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    have hrow : coarseProjector A W 1 1 = 0 := by
      rw [coarseProjector_def, Matrix.mul_assoc W, Matrix.mul_assoc W, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; simp [W]
    simp [hrow] at h11
  have hR := posDef_symmetrizedSmoother_dampedJacobi hA hP zero_lt_one one_lt_two
  exact ⟨A, P, W, hA, hP, hAP, hW_ne, hR,
    (energyOpNorm_twoLevelErrorOp_lt_one_and_ciInf_le hA hR W).1⟩

private def darcyFourCellPartition : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

private lemma isSubdomainPartition_darcyFourCell :
    IsSubdomainPartition darcyFourCellPartition := by
  rw [isSubdomainPartition_iff]
  refine ⟨fun i j hij ↦ ?_, fun u ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [darcyFourCellPartition]
  · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
      exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]

/-- **End-to-end high-contrast Darcy non-vacuity witness**: for any positive high-conductivity
parameter `κ_hi > 0`, the 4-cell Darcy conductance matrix with intra-subdomain conductances `κ_hi`
on `Ω_0 = {0, 1}` and `Ω_1 = {2, 3}`, weak inter-subdomain coupling `1`, boundary anchoring
`b = ![1, 0, 0, 0]`, and `m = ![1, 1]` jointly satisfies every hypothesis of Theorem 4
(`main-text.tex:596–608`) and Theorem 1 (`main-text.tex:459–468`) with `0 < μ_c ≤ Λ`,
`‖E_TG‖_A^2 ≤ 1 - μ_c / Λ < 1`, and `κ(P_TL^{-1} A) ≤ Λ / μ_c`. -/
theorem exists_highContrast_darcy_twoLevel_convergence_witness {κ_hi : ℝ} (hκ : 0 < κ_hi) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (Ω : Fin 2 → Finset (Fin 4)) (m : Fin 2 → ℕ)
      (hA : A.PosDef) (hpart : IsSubdomainPartition Ω)
      (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef),
      A = !![κ_hi + 1, -κ_hi, 0, 0;
             -κ_hi, κ_hi + 1, -1, 0;
             0, -1, κ_hi + 1, -κ_hi;
             0, 0, -κ_hi, κ_hi] ∧
      A 0 1 = -κ_hi ∧ A 2 3 = -κ_hi ∧ A 1 2 = -1 ∧
      (∀ j k : Fin 4, j ≠ k → A j k ≤ 0) ∧
      (∀ j : Fin 4, 0 ≤ ∑ k : Fin 4, A j k) ∧
      Ω 0 = {0, 1} ∧ Ω 1 = {2, 3} ∧ m = ![1, 1] ∧
      (∃ i₀, m i₀ < (Ω i₀).card) ∧
      let hS := posDef_globalWeightMatrix hpart hs
      let R := dampedJacobiSmoother hA hS 1
      let hR := posDef_symmetrizedSmoother_dampedJacobi hA hS zero_lt_one one_lt_two
      let W := multiscaleProlongation hA.isHermitian.isSymm Ω m
      let μ_c := coarseMinExcludedEigenvalue hA.isHermitian.isSymm Ω m
      let Λ := scaledMaxEigenvalue hA hS
      1 - coarseProjector A W ≠ 0 ∧
      0 < μ_c ∧ μ_c ≤ Λ ∧
        energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ≤ 1 - μ_c / Λ ∧
        energyOpNorm A (twoLevelErrorOp A R W) < 1 ∧
        precondCondNumber hA (posDef_twoLevelPrecond hA hR W) ≤ Λ / μ_c := by
  let c : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, κ_hi, 0, 0; κ_hi, 0, 1, 0; 0, 1, 0, κ_hi; 0, 0, κ_hi, 0]
  let b : Fin 4 → ℝ := ![1, 0, 0, 0]
  let A : Matrix (Fin 4) (Fin 4) ℝ := darcyConductanceMatrix c b
  let Ω := darcyFourCellPartition
  let m : Fin 2 → ℕ := ![1, 1]
  have hc_symm : c.IsSymm := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [c]
  have hc_nonneg : ∀ j k : Fin 4, j ≠ k → 0 ≤ c j k := by
    intro j k _; fin_cases j <;> fin_cases k <;> simp [c, hκ.le]
  have hb_nonneg : ∀ j : Fin 4, 0 ≤ b j := by
    intro j; fin_cases j <;> simp [b]
  have hadj01 : ConductanceAdj c 0 1 := by
    rw [conductanceAdj_def]; exact ⟨by decide, by simpa [c] using hκ⟩
  have hadj12 : ConductanceAdj c 1 2 := by
    rw [conductanceAdj_def]; exact ⟨by decide, by simp [c]⟩
  have hadj23 : ConductanceAdj c 2 3 := by
    rw [conductanceAdj_def]; exact ⟨by decide, by simpa [c] using hκ⟩
  have hconn_glob : ∀ j : Fin 4, ConductanceConnected c 0 j := by
    intro j; rw [conductanceConnected_def]; fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hadj01
    · exact (Relation.ReflTransGen.single hadj01).tail hadj12
    · exact ((Relation.ReflTransGen.single hadj01).tail hadj12).tail hadj23
  have hA : A.PosDef :=
    posDef_darcyConductanceMatrix_of_connected hc_symm hc_nonneg hb_nonneg (by simp [b]) hconn_glob
  have hoff : ∀ j k : Fin 4, j ≠ k → A j k ≤ 0 := fun j k hjk ↦
    darcyConductanceMatrix_offDiag_nonpos hc_nonneg b hjk
  have hrow : ∀ j : Fin 4, 0 ≤ ∑ k : Fin 4, A j k := fun j ↦
    darcyConductanceMatrix_rowSum_nonneg c hb_nonneg j
  have hs : ∀ i : Fin 2, (localWeightMatrix A (Ω i)).PosDef := fun i ↦ by
    rw [posDef_localWeightMatrix_iff]; rintro ⟨u, hu⟩
    rw [localWeightDiag_eq_neg_sum_finset_erase]
    fin_cases i <;> fin_cases u <;>
      (dsimp only at hu ⊢; simp only [Ω, darcyFourCellPartition] at hu ⊢;
        first
        | exact absurd hu (by decide)
        | simp_all [A, darcyConductanceMatrix_apply_offDiag, c])
  have hsub_conn : ∀ (i : Fin 2) (u v : Ω i), SubdomainConductanceConnected A (Ω i) u v := by
    intro i ⟨u, hu⟩ ⟨v, hv⟩
    dsimp only [SubdomainConductanceConnected]
    fin_cases i <;> fin_cases u <;> fin_cases v <;>
      (dsimp only at hu hv ⊢; simp only [Ω, darcyFourCellPartition] at hu hv;
        first
        | exact absurd hu (by decide)
        | exact absurd hv (by decide)
        | exact Relation.ReflTransGen.refl
        | exact Relation.ReflTransGen.single ⟨Subtype.ext_iff.not.mpr (by dsimp only; decide), by
            simpa [A, darcyConductanceMatrix_apply_offDiag, c] using hκ⟩)
  have hact : ∃ i₀ : Fin 2, m i₀ < (Ω i₀).card := ⟨0, by decide⟩
  have hm_one : ∀ i : Fin 2, 1 ≤ m i := fun i ↦ by fin_cases i <;> simp [m]
  have hμ_pos : 0 < coarseMinExcludedEigenvalue hA.isHermitian.isSymm Ω m :=
    coarseMinExcludedEigenvalue_pos_of_connected
      hA.isHermitian.isSymm hoff hs hsub_conn hm_one hact
  obtain ⟨hμ_le_Λ, herr_sq, hcond⟩ :=
    twoLevel_multiscale_convergence_dampedJacobi hA hoff hrow
      isSubdomainPartition_darcyFourCell hs m
      hact hμ_pos (coarseMinExcludedEigenvalue_le hA.isHermitian.isSymm Ω m)
  have hA_mat : A = !![κ_hi + 1, -κ_hi, 0, 0;
      -κ_hi, κ_hi + 1, -1, 0;
      0, -1, κ_hi + 1, -κ_hi;
      0, 0, -κ_hi, κ_hi] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [A, Finset.sum_erase_eq_sub, Fin.sum_univ_four, c, b] <;>
      ring
  refine ⟨A, Ω, m, hA, isSubdomainPartition_darcyFourCell, hs, hA_mat,
    by simp [hA_mat], by simp [hA_mat], by simp [hA_mat],
    hoff, hrow, rfl, rfl, rfl, hact, ?_⟩
  intro hS R hR W μ_c Λ
  have hproj_ne : 1 - coarseProjector A W ≠ 0 :=
    one_sub_coarseProjector_multiscale_ne_zero
      hA.isHermitian.isSymm isSubdomainPartition_darcyFourCell hs m hact
  have hΛ_pos : 0 < Λ := scaledMaxEigenvalue_pos hA hS
  have herr_lt_one : energyOpNorm A (twoLevelErrorOp A R W) < 1 := by
    have hnn := energyOpNorm_nonneg A (twoLevelErrorOp A R W)
    have hdiv_pos : 0 < μ_c / Λ := div_pos hμ_pos hΛ_pos
    nlinarith
  exact ⟨hproj_ne, hμ_pos, hμ_le_Λ, herr_sq, herr_lt_one, hcond⟩

end Witnesses

end Papers.arxiv_2606_04864

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmarco Del Sarto, Franco Flandoli, Marta
   Lenzi, "A Multiplicative-Noise Mechanism for Variability Amplification under Radiative
   Forcing in an Arctic Energy-Balance Model", arXiv:2603.01617 (v1),
   https://arxiv.org/abs/2603.01617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# M-Matrix Characterization and Semi-Discrete Covariance Dynamics

This module formalizes the matrix-positivity preliminaries and the covariance ODE / vectorised
Lyapunov analysis for the semi-discrete temperature anomaly stochastic differential equation from
Del Sarto, Flandoli, and Lenzi (`arXiv:2603.01617v1`).

## Main declarations

* `Papers.arxiv_2603_01617.offDiagMatrix`,
  `Papers.arxiv_2603_01617.tfae_isNonsingularMMatrix_of_isZMatrix`,
  `Papers.arxiv_2603_01617.inv_apply_pos_of_isNonsingularMMatrix_of_offDiag_isIrreducible`,
  `Papers.arxiv_2603_01617.isZMatrix_kroneckerSum`,
  `Papers.arxiv_2603_01617.isIrreducible_offDiag_kroneckerSum`,
  `Papers.arxiv_2603_01617.sub_diagonal_isZMatrix_and_offDiag_isIrreducible`:
  nonsingular M-matrix equivalences, strict entrywise positivity of inverses of irreducible
  nonsingular M-matrices, and irreducibility of Kronecker sums minus diagonal perturbations.
* `Papers.arxiv_2603_01617.vec_mul_mul_eq_kronecker_mulVec`,
  `Papers.arxiv_2603_01617.diagonal_mulVec_comm`,
  `Papers.arxiv_2603_01617.sum_diagonal_kronecker_diagonal_eq_diagonal_vec`:
  vectorisation and Kronecker-product identities.
* `Papers.arxiv_2603_01617.IsSemiDiscreteAnomalySolution`,
  `Papers.arxiv_2603_01617.covarianceMatrix`,
  `Papers.arxiv_2603_01617.lyapunovOperator`,
  `Papers.arxiv_2603_01617.lyapunovForcing`,
  `Papers.arxiv_2603_01617.integral_eq_zero_of_isSemiDiscreteAnomalySolution`,
  `Papers.arxiv_2603_01617.hasDerivWithinAt_covarianceMatrix`,
  `Papers.arxiv_2603_01617.hasDerivAt_covarianceMatrix`,
  `Papers.arxiv_2603_01617.hasDerivWithinAt_vec_covarianceMatrix`,
  `Papers.arxiv_2603_01617.hasDerivAt_vec_covarianceMatrix`,
  `Papers.arxiv_2603_01617.isZMatrix_neg_lyapunovOperator`,
  `Papers.arxiv_2603_01617.isNonsingularMMatrix_neg_lyapunovOperator`,
  `Papers.arxiv_2603_01617.inv_neg_lyapunovOperator_isEntrywiseNonneg`,
  `Papers.arxiv_2603_01617.tendsto_vec_covarianceMatrix`,
  `Papers.arxiv_2603_01617.tendsto_covarianceMatrix`,
  `Papers.arxiv_2603_01617.exists_nontrivial_lyapunov_mmatrix_fin_two`:
  semi-discrete anomaly SDE, matrix covariance ODE, vectorised linear ODE in `ℝ^{d^2}`,
  M-matrix nonnegativity of `(-K)⁻¹`, exponential convergence to the stationary covariance
  `Γ_∞`, and a concrete two-node witness.

## Source correspondence

Corresponds to `main8.tex` (`arXiv:2603.01617v1`):
* Theorem 2.3 (`\label{thm: characterisation invertible M matrix}`):
  `tfae_isNonsingularMMatrix_of_isZMatrix`.
* `\label{eq: kron identities}` and `\label{subsec: preliminaries matrices}`:
  `vec_mul_mul_eq_kronecker_mulVec`, `diagonal_mulVec_comm`,
  `sum_diagonal_kronecker_diagonal_eq_diagonal_vec`.
* `\label{eq: SDE anomaly fd}` and Definition 2.1 (`\label{def: spatial variance}`):
  `IsSemiDiscreteAnomalySolution`, `covarianceMatrix`.
* Lemma 2.4 (covariance matrix ODE):
  `hasDerivWithinAt_covarianceMatrix`, `hasDerivAt_covarianceMatrix`.
* Lemma 2.5 (`\label{lemma: vectorisation problem in Rd}`):
  `lyapunovOperator`, `lyapunovForcing`, `hasDerivWithinAt_vec_covarianceMatrix`,
  `hasDerivAt_vec_covarianceMatrix`.
* Corollary 2.6 (`\label{cor: non negative  minus inverse K}`):
  `isZMatrix_neg_lyapunovOperator`, `isNonsingularMMatrix_neg_lyapunovOperator`,
  `inv_neg_lyapunovOperator_isEntrywiseNonneg`, `tendsto_vec_covarianceMatrix`,
  `tendsto_covarianceMatrix`.
* Proposition 2.7 (`\label{prop:monotone-covariance}`, Step 4):
  `inv_apply_pos_of_isNonsingularMMatrix_of_offDiag_isIrreducible`,
  `isIrreducible_offDiag_kroneckerSum`, `sub_diagonal_isZMatrix_and_offDiag_isIrreducible`.
-/

public section

noncomputable section

open scoped Matrix Kronecker NNReal ENNReal Topology InnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2603_01617

/-! ### 1. M-Matrix Characterization and Irreducible Inverse Positivity -/

section MMatrixTheory

/-- Off-diagonal negation of a real square matrix `A`: zero on the diagonal and `-A i j` off
the diagonal. -/
@[expose] def offDiagMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -A i j

/-- Definitional expansion of `offDiagMatrix`. -/
theorem offDiagMatrix_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    offDiagMatrix A = Matrix.of fun i j ↦ if i = j then 0 else -A i j := by rfl

/-- Diagonal entries of `offDiagMatrix A` vanish. -/
@[simp]
theorem offDiagMatrix_apply_eq {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    offDiagMatrix A i i = 0 := by simp [offDiagMatrix_def]

/-- Off-diagonal entries of `offDiagMatrix A` equal `-A i j`. -/
@[simp]
theorem offDiagMatrix_apply_ne {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι}
    (hij : i ≠ j) : offDiagMatrix A i j = -A i j := by simp [offDiagMatrix_def, hij]

/-- `offDiagMatrix A` is entrywise nonnegative if and only if `A` is a Z-matrix. -/
theorem isEntrywiseNonneg_offDiagMatrix_iff {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ} :
    (offDiagMatrix A).IsEntrywiseNonneg ↔ A.IsZMatrix := by
  rw [Matrix.isEntrywiseNonneg_iff, Matrix.isZMatrix_iff]
  refine ⟨fun hnn i j hij ↦ by simpa [hij] using hnn i j, fun hZ i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · simpa [hij] using hZ hij

private lemma pow_entrywiseNonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : R.IsEntrywiseNonneg) : ∀ k : ℕ, (R ^ k).IsEntrywiseNonneg
  | 0 => Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
      rw [pow_zero]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | k + 1 => Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦
        mul_nonneg (hR.apply i l) ((pow_entrywiseNonneg hR k).apply l j)

private lemma exists_neumann_inv_of_perronRoot_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} {B : Matrix ι ι ℝ} (hBnn : B.IsEntrywiseNonneg) (hρ : Matrix.perronRoot B < s) :
    ∃ S : Matrix ι ι ℝ, (∀ i j, S i j = s⁻¹ * ∑' k : ℕ, ((s⁻¹ • B) ^ k) i j) ∧
      (∀ i j, Summable fun k : ℕ ↦ ((s⁻¹ • B) ^ k) i j) ∧
      S.IsEntrywiseNonneg ∧ IsUnit (s • (1 : Matrix ι ι ℝ) - B) ∧
      (s • (1 : Matrix ι ι ℝ) - B)⁻¹ = S := by
  have hs : 0 < s := lt_of_le_of_lt (Matrix.perronRoot_nonneg B) hρ
  let R : Matrix ι ι ℝ := s⁻¹ • B
  have hRnn : R.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
    mul_nonneg (inv_nonneg.mpr hs.le) (hBnn.apply i j)
  obtain ⟨C, _, ρ, ⟨hρ0, hρs⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hsum_geom : Summable fun k : ℕ ↦ C * (ρ / s) ^ k :=
    (summable_geometric_of_lt_one (div_nonneg hρ0.le hs.le) ((div_lt_one hs).mpr hρs)).mul_left C
  have hsum : ∀ i j : ι, Summable fun k : ℕ ↦ (R ^ k) i j := fun i j ↦
    Summable.of_nonneg_of_le (fun k ↦ (pow_entrywiseNonneg hRnn k).apply i j) (fun k ↦ by
      simp only [R, smul_pow, Matrix.smul_apply, smul_eq_mul]
      calc s⁻¹ ^ k * (B ^ k) i j ≤ s⁻¹ ^ k * |(B ^ k) i j| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (inv_nonneg.mpr hs.le) k)
        _ ≤ s⁻¹ ^ k * (C * ρ ^ k) :=
            mul_le_mul_of_nonneg_left (hpow k i j) (pow_nonneg (inv_nonneg.mpr hs.le) k)
        _ = C * (ρ / s) ^ k := by rw [div_pow, inv_pow]; ring) hsum_geom
  let S : Matrix ι ι ℝ := Matrix.of fun i j ↦ s⁻¹ * ∑' k : ℕ, (R ^ k) i j
  have hSnn : S.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
    mul_nonneg (inv_nonneg.mpr hs.le) (tsum_nonneg fun k ↦ (pow_entrywiseNonneg hRnn k).apply i j)
  have hright : (s • (1 : Matrix ι ι ℝ) - B) * S = 1 := by
    ext i j
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
    have hts : ∑' k : ℕ, (R ^ k) i j = (1 : Matrix ι ι ℝ) i j +
        ∑ l : ι, R i l * ∑' k : ℕ, (R ^ k) l j := by
      rw [(hsum i j).tsum_eq_zero_add, pow_zero]; congr 1
      rw [show (fun k : ℕ ↦ (R ^ (k + 1)) i j) = fun k : ℕ ↦ ∑ l : ι, R i l * (R ^ k) l j from
          by ext k; rw [pow_succ', Matrix.mul_apply],
        Summable.tsum_finsetSum fun l _ ↦ (hsum l j).mul_left (R i l)]
      exact Finset.sum_congr rfl fun l _ ↦ tsum_mul_left
    have hB_eq : ∑ l : ι, B i l * S l j = ∑ l : ι, R i l * ∑' k : ℕ, (R ^ k) l j :=
      Finset.sum_congr rfl fun l _ ↦ by simp [S, R]; ring
    have hmul_s : s * (s⁻¹ * ∑' k : ℕ, (R ^ k) i j) = ∑' k : ℕ, (R ^ k) i j := by
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [hB_eq]; simp only [S, Matrix.of_apply]; linarith
  exact ⟨S, fun _ _ ↦ rfl, hsum, hSnn, (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse hright)),
    Matrix.inv_eq_right_inv hright⟩

private lemma exists_shift_pos_diag_of_isZMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix ι ι ℝ) - A).IsEntrywiseNonneg := by
  have := Fintype.ofFinite ι; let α : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hα0 : 0 < α := by
    have : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _; linarith
  have hαi : ∀ i : ι, A i i < α := fun i ↦ by
    linarith [(le_max_left (A i i) 0).trans <|
      Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)]
  refine ⟨α, hα0, hαi, Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa using (sub_pos.mpr (hαi i)).le
  · simpa [hij] using hZ.offDiag_nonpos hij

/-- **Characterization of nonsingular M-matrices**: for a real Z-matrix `A`, the following are
equivalent:
1. `A` is a nonsingular M-matrix;
2. every complex eigenvalue of `A` has strictly positive real part;
3. `A` is invertible and `A⁻¹` is entrywise nonnegative. -/
theorem tfae_isNonsingularMMatrix_of_isZMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    List.TFAE
      [ A.IsNonsingularMMatrix,
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), 0 < μ.re,
        IsUnit A ∧ A⁻¹.IsEntrywiseNonneg ] := by
  have h13 : A.IsNonsingularMMatrix → IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
    rintro ⟨s, B, _, hBnn, hρ, rfl⟩
    obtain ⟨S, _, _, hSnn, hunit, hinv⟩ := exists_neumann_inv_of_perronRoot_lt hBnn hρ
    exact ⟨hunit, hinv ▸ hSnn⟩
  have h31 : IsUnit A ∧ A⁻¹.IsEntrywiseNonneg → A.IsNonsingularMMatrix := by
    rintro ⟨hunit, hinv⟩
    rcases isEmpty_or_nonempty ι with _ | _
    · refine ⟨1, 0, zero_le_one, Matrix.isEntrywiseNonneg_zero, ?_, Subsingleton.elim _ _⟩
      have hsp : spectrum ℂ ((0 : Matrix ι ι ℝ).map Complex.ofReal) = ∅ := by
        ext μ; simp [Subsingleton.elim _ (1 : Matrix ι ι ℂ)]
      rw [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hsp]; simp
    · obtain ⟨α, hα0, _, hN⟩ := exists_shift_pos_diag_of_isZMatrix hZ
      let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
      obtain ⟨r, hr0, hspec, v, hv0, hvne, hNv⟩ :=
        Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
      have hρeq : Matrix.perronRoot N = r := by
        rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      have hAv : A *ᵥ v = (α - r) • v := by
        rw [show A = α • (1 : Matrix ι ι ℝ) - N by simp [N], Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, hNv, sub_smul]
      have hv_eq : v = (α - r) • (A⁻¹ *ᵥ v) := by
        calc v = (A⁻¹ * A) *ᵥ v := by
              rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit),
                Matrix.one_mulVec]
          _ = (α - r) • (A⁻¹ *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
      have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv0 i₀) hi₀.symm
      have hinv_v_nn : 0 ≤ (A⁻¹ *ᵥ v) i₀ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv.apply i₀ j) (hv0 j)
      have hr_lt : r < α := by
        by_contra hge; push Not at hge
        have hle0 : v i₀ ≤ 0 := by
          rw [congrFun hv_eq i₀, Pi.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hinv_v_nn
        linarith
      exact ⟨α, N, hα0.le, hN, hρeq ▸ hr_lt, by simp [N]⟩
  have h12 : A.IsNonsingularMMatrix → ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), 0 < μ.re := by
    rintro ⟨s, B, _, hBnn, hρ, rfl⟩ μ hμ
    have hshift_mem : (s : ℂ) - μ ∈ spectrum ℂ (B.map Complex.ofReal) := by
      rw [spectrum.mem_iff] at hμ ⊢; intro hu; apply hμ
      have heq : algebraMap ℂ (Matrix ι ι ℂ) μ - ((s • 1 - B).map Complex.ofReal) =
          -(algebraMap ℂ (Matrix ι ι ℂ) ((s : ℂ) - μ) - B.map Complex.ofReal) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]; ring
        · simp [Algebra.algebraMap_eq_smul_one, hij]
      rw [heq]; exact hu.neg
    have hle : (‖(s : ℂ) - μ‖₊ : ENNReal) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le ((s : ℂ) - μ) hshift_mem le_rfl
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot B,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
    have hnorm : ‖(s : ℂ) - μ‖ ≤ Matrix.perronRoot B :=
      (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg B)).mp hle
    linarith [show s - μ.re ≤ ‖(s : ℂ) - μ‖ by simpa using Complex.re_le_norm ((s : ℂ) - μ)]
  have h21 : (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), 0 < μ.re) → A.IsNonsingularMMatrix := by
    intro hre; rcases isEmpty_or_nonempty ι with _ | _
    · exact h31 ⟨isUnit_of_subsingleton A, Matrix.isEntrywiseNonneg_iff.mpr fun i ↦ isEmptyElim i⟩
    · obtain ⟨α, hα0, _, hN⟩ := exists_shift_pos_diag_of_isZMatrix hZ
      let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
      obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
        Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
      have hρeq : Matrix.perronRoot N = r := by
        rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      let vc : ι → ℂ := fun i ↦ (v i : ℂ)
      have hvc_ne : vc ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hvne; exact Function.ne_iff.mpr ⟨i, by simpa [vc]⟩
      have hAvc : (A.map Complex.ofReal) *ᵥ vc = ((α - r : ℝ) : ℂ) • vc := by
        have hAv : A *ᵥ v = (α - r) • v := by
          rw [show A = α • (1 : Matrix ι ι ℝ) - N by simp [N], Matrix.sub_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, hNv, sub_smul]
        ext i; simpa [vc, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
      have hpos : 0 < (((α - r : ℝ) : ℂ)).re :=
        hre _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vc, hvc_ne, hAvc⟩)
      simp only [Complex.ofReal_re, sub_pos] at hpos
      exact ⟨α, N, hα0.le, hN, hρeq ▸ hpos, by simp [N]⟩
  tfae_have 1 → 3 := h13; tfae_have 3 → 1 := h31
  tfae_have 1 → 2 := h12; tfae_have 2 → 1 := h21; tfae_finish

private def liftQuiverPath {ι κ : Type*}
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (f : ι → κ)
    (hstep : ∀ a b, 0 < A a b → 0 < B (f a) (f b)) {i j : ι}
    (p : @Quiver.Path ι A.toQuiver i j) : @Quiver.Path κ B.toQuiver (f i) (f j) :=
  @Quiver.Path.rec ι A.toQuiver i (fun x _ ↦ @Quiver.Path κ B.toQuiver (f i) (f x))
    (@Quiver.Path.nil κ B.toQuiver (f i))
    (fun {b c} _ e ih ↦ @Quiver.Path.cons κ B.toQuiver _ _ _ ih (PLift.up (hstep b c e.down))) j p

private lemma length_liftQuiverPath {ι κ : Type*}
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (f : ι → κ)
    (hstep : ∀ a b, 0 < A a b → 0 < B (f a) (f b)) {i j : ι}
    (p : @Quiver.Path ι A.toQuiver i j) :
    @Quiver.Path.length κ B.toQuiver (f i) (f j) (liftQuiverPath f hstep p) =
      @Quiver.Path.length ι A.toQuiver i j p := by
  refine @Quiver.Path.rec ι A.toQuiver i
    (fun x q ↦ @Quiver.Path.length κ B.toQuiver (f i) (f x) (liftQuiverPath f hstep q) =
      @Quiver.Path.length ι A.toQuiver i x q) rfl (fun {b c} _ _ ih ↦ ?_) j p
  change @Quiver.Path.length κ B.toQuiver (f i) (f b) (liftQuiverPath f hstep _) + 1 =
    @Quiver.Path.length ι A.toQuiver i b _ + 1
  rw [ih]

/-- **Inverse strict positivity for irreducible nonsingular M-matrices**: if `A` is a nonsingular
M-matrix whose off-diagonal negation `offDiagMatrix A` is irreducible, then every entry of `A⁻¹`
is strictly positive. -/
theorem inv_apply_pos_of_isNonsingularMMatrix_of_offDiag_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (hirr : (offDiagMatrix A).IsIrreducible) (i j : ι) : 0 < A⁻¹ i j := by
  obtain ⟨α, hα0, hαi, hN⟩ := exists_shift_pos_diag_of_isZMatrix hA.isZMatrix
  let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
  have hle : ∀ a b : ι, 0 < offDiagMatrix A a b → 0 < N a b := fun a b hpos ↦ by
    refine lt_of_lt_of_le hpos ?_
    by_cases hab : a = b
    · subst hab; simp [N]; linarith [hαi a]
    · simp [N, hab]
  have hNirr : N.IsIrreducible := by
    let _ : Quiver ι := N.toQuiver
    refine ⟨fun a b ↦ hN.apply a b, fun a b ↦ ?_⟩
    obtain ⟨p, _⟩ := hirr.connected a b
    refine ⟨liftQuiverPath id hle p, ?_⟩
    change 0 < @Quiver.Path.length ι N.toQuiver (id a) (id b) (liftQuiverPath id hle p)
    rwa [length_liftQuiverPath]
  have hρ : Matrix.perronRoot N < α := by
    have _ : Nonempty ι := ⟨i⟩
    obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (fun a b ↦ hN.apply a b)
    obtain ⟨a, ha⟩ := hA.isPMatrix.exists_mul_mulVec_pos hvne
    have hAv : A *ᵥ v = (α - r) • v := by
      rw [show A = α • (1 : Matrix ι ι ℝ) - N by simp [N], Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hNv, sub_smul]
    rw [hAv, Pi.smul_apply, smul_eq_mul] at ha
    have hsub_pos : 0 < α - r :=
      pos_of_mul_pos_left (show 0 < (α - r) * (v a * v a) by linarith) (mul_self_nonneg (v a))
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]; linarith
  obtain ⟨S, hS_eq, hsum, _, _, hinv⟩ := exists_neumann_inv_of_perronRoot_lt hN hρ
  obtain ⟨k, _, hk_pos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (fun a b ↦ hN.apply a b)).mp hNirr i j
  have hRk_pos : 0 < ((α⁻¹ • N) ^ k) i j := by
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos (inv_pos.mpr hα0) k) hk_pos
  have hle_tsum : ((α⁻¹ • N) ^ k) i j ≤ ∑' m : ℕ, ((α⁻¹ • N) ^ m) i j :=
    (hsum i j).le_tsum k fun m _ ↦ (pow_entrywiseNonneg (Matrix.isEntrywiseNonneg_iff.mpr fun a b ↦
      mul_nonneg (inv_nonneg.mpr hα0.le) (hN.apply a b)) m).apply i j
  rw [← show α • (1 : Matrix ι ι ℝ) - N = A by simp [N], hinv, hS_eq]
  exact mul_pos (inv_pos.mpr hα0) (lt_of_lt_of_le hRk_pos hle_tsum)

/-- The Kronecker sum `Matrix.kroneckerSum A B` of two real Z-matrices is a Z-matrix. -/
theorem isZMatrix_kroneckerSum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.IsZMatrix) (hB : B.IsZMatrix) :
    (Matrix.kroneckerSum A B).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hij; rw [Matrix.kroneckerSum_apply]
  by_cases hj : j₁ = j₂
  · subst hj; have hi : i₁ ≠ i₂ := fun h ↦ hij (by subst h; rfl); simp [hi, hA.offDiag_nonpos hi]
  · by_cases hi : i₁ = i₂
    · subst hi; simp [hj, hB.offDiag_nonpos hj]
    · simp [hi, hj]

/-- If `(-M)` is a Z-matrix with irreducible off-diagonal negation `offDiagMatrix (-M)`, then
`S := Matrix.kroneckerSum (-M) (-M)` is a Z-matrix with irreducible `offDiagMatrix S`. -/
theorem isIrreducible_offDiag_kroneckerSum {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hZ : (-M).IsZMatrix) (hirr : (offDiagMatrix (-M)).IsIrreducible) :
    (Matrix.kroneckerSum (-M) (-M)).IsZMatrix ∧
      (offDiagMatrix (Matrix.kroneckerSum (-M) (-M))).IsIrreducible := by
  let S : Matrix (ι × ι) (ι × ι) ℝ := Matrix.kroneckerSum (-M) (-M)
  have hSZ : S.IsZMatrix := isZMatrix_kroneckerSum hZ hZ
  refine ⟨hSZ, fun u v ↦ (isEntrywiseNonneg_offDiagMatrix_iff.mpr hSZ).apply u v, ?_⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  let _ : Quiver (ι × ι) := (offDiagMatrix S).toQuiver
  have hstep1 : ∀ j a b : ι, 0 < offDiagMatrix (-M) a b → 0 < offDiagMatrix S (a, j) (b, j) := by
    intro j a b hpos; have hab : a ≠ b := fun h ↦ by subst h; simp at hpos
    simp only [offDiagMatrix_apply_ne _ (fun h ↦ hab (Prod.mk.inj h).1),
      offDiagMatrix_apply_ne _ hab] at hpos ⊢
    simpa [S, Matrix.kroneckerSum_apply, hab] using hpos
  have hstep2 : ∀ i a b : ι, 0 < offDiagMatrix (-M) a b → 0 < offDiagMatrix S (i, a) (i, b) := by
    intro i a b hpos; have hab : a ≠ b := fun h ↦ by subst h; simp at hpos
    simp only [offDiagMatrix_apply_ne _ (fun h ↦ hab (Prod.mk.inj h).2),
      offDiagMatrix_apply_ne _ hab] at hpos ⊢
    simpa [S, Matrix.kroneckerSum_apply, hab] using hpos
  obtain ⟨p₁, _⟩ := hirr.connected i₁ i₂; obtain ⟨p₂, _⟩ := hirr.connected j₁ j₂
  refine ⟨Quiver.Path.comp (liftQuiverPath (fun a ↦ (a, j₁)) (hstep1 j₁) p₁)
    (liftQuiverPath (fun b ↦ (i₂, b)) (hstep2 i₂) p₂), ?_⟩
  rw [Quiver.Path.length_comp, length_liftQuiverPath, length_liftQuiverPath]; omega

/-- Subtracting any diagonal matrix preserves the Z-matrix property and irreducibility of
`offDiagMatrix`. -/
theorem sub_diagonal_isZMatrix_and_offDiag_isIrreducible {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hZ : S.IsZMatrix) (hirr : (offDiagMatrix S).IsIrreducible) (d : ι → ℝ) :
    (S - Matrix.diagonal d).IsZMatrix ∧ (offDiagMatrix (S - Matrix.diagonal d)).IsIrreducible := by
  rw [← isEntrywiseNonneg_offDiagMatrix_iff,
    show offDiagMatrix (S - Matrix.diagonal d) = offDiagMatrix S from
      by ext i j; by_cases hij : i = j <;> simp [hij]]
  exact ⟨isEntrywiseNonneg_offDiagMatrix_iff.mpr hZ, hirr⟩

end MMatrixTheory

/-! ### 2. Kronecker and Vectorisation Identities -/

section KroneckerIdentities

/-- Column-stacking vectorisation of a triple matrix product:
`(A * X * B).vec = (Bᵀ ⊗ₖ A) *ᵥ X.vec`. -/
theorem vec_mul_mul_eq_kronecker_mulVec {R l m n p : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A : Matrix l m R) (X : Matrix m n R) (B : Matrix n p R) :
    (A * X * B).vec = (Bᵀ ⊗ₖ A) *ᵥ X.vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Commutativity of diagonal matrix-vector multiplication: `diagonal a *ᵥ b = diagonal b *ᵥ a`. -/
theorem diagonal_mulVec_comm {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (a b : ι → R) : Matrix.diagonal a *ᵥ b = Matrix.diagonal b *ᵥ a := by
  ext i; simp [Matrix.mulVec_diagonal, mul_comm]

/-- Sum of Kronecker squares of columns of `L` equals `Matrix.diagonal (L * Lᵀ).vec`. -/
theorem sum_diagonal_kronecker_diagonal_eq_diagonal_vec {ι κ R : Type*} [Fintype κ]
    [DecidableEq ι] [CommSemiring R] (L : Matrix ι κ R) :
    (∑ k : κ, Matrix.diagonal (fun i ↦ L i k) ⊗ₖ Matrix.diagonal (fun i ↦ L i k)) =
      Matrix.diagonal (L * Lᵀ).vec := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.diagonal_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    by_cases hi : i₁ = i₂
    · subst hi; simp [Matrix.mul_apply, mul_comm]
    · simp [hi]
  · simp [hj]

end KroneckerIdentities

/-! ### 3. Semi-Discrete Anomaly SDE, Covariance ODE, and Stationary Limit -/

section SemiDiscreteCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Predicate characterizing a strong `L²` solution `Y : Fin d → ℝ≥0 → Ω → ℝ` of the semi-discrete
anomaly SDE `dY_t = M Y_t dt + √τ diag(D Y_t + f) L dW_t` with deterministic initial state `y₀`,
driven by independent filtered Brownian motions `W : Fin d → ℝ≥0 → Ω → ℝ`. -/
def IsSemiDiscreteAnomalySolution {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f y₀ : Fin d → ℝ) (Y : Fin d → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ i : Fin d, StronglyAdapted ℱ (Y i)) ∧
  (∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ Y i t ω)) ∧
  (∀ i : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (M *ᵥ fun j ↦ Y j t ω) i)) ∧
  (∀ i k : Fin d, BrownianIntegrable ℱ P
    (fun t ω ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j t ω) i + f i) * L i k)) ∧
  (∀ (i : Fin d) (t : ℝ≥0), Y i t =ᵐ[P] fun ω ↦
    y₀ i + (∫ s, (M *ᵥ fun j ↦ Y j s ω) i ∂(timeMeasure t)) +
      ∑ k : Fin d, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun s ω' ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j s ω') i + f i) * L i k) t ω)

/-- Definitional expansion of `IsSemiDiscreteAnomalySolution`. -/
theorem isSemiDiscreteAnomalySolution_def {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f y₀ : Fin d → ℝ) (Y : Fin d → ℝ≥0 → Ω → ℝ) :
    IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y ↔
      (∀ i : Fin d, StronglyAdapted ℱ (Y i)) ∧
      (∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ Y i t ω)) ∧
      (∀ i : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (M *ᵥ fun j ↦ Y j t ω) i)) ∧
      (∀ i k : Fin d, BrownianIntegrable ℱ P
        (fun t ω ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j t ω) i + f i) * L i k)) ∧
      (∀ (i : Fin d) (t : ℝ≥0), Y i t =ᵐ[P] fun ω ↦
        y₀ i + (∫ s, (M *ᵥ fun j ↦ Y j s ω) i ∂(timeMeasure t)) +
          ∑ k : Fin d, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j s ω') i + f i) * L i k) t ω) :=
  Iff.rfl

/-- `↔` characterization of `IsSemiDiscreteAnomalySolution`. -/
@[simp]
theorem isSemiDiscreteAnomalySolution_iff {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {hW : IsFilteredIndepPreBrownian ℱ W P} {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ} :
    IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y ↔
      (∀ i : Fin d, StronglyAdapted ℱ (Y i)) ∧
      (∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ Y i t ω)) ∧
      (∀ i : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (M *ᵥ fun j ↦ Y j t ω) i)) ∧
      (∀ i k : Fin d, BrownianIntegrable ℱ P
        (fun t ω ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j t ω) i + f i) * L i k)) ∧
      (∀ (i : Fin d) (t : ℝ≥0), Y i t =ᵐ[P] fun ω ↦
        y₀ i + (∫ s, (M *ᵥ fun j ↦ Y j s ω) i ∂(timeMeasure t)) +
          ∑ k : Fin d, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j s ω') i + f i) * L i k) t ω) :=
  Iff.rfl

/-- Covariance matrix `Γ_t = 𝔼[(Y_t - 𝔼[Y_t])(Y_t - 𝔼[Y_t])ᵀ]` at time `t : ℝ≥0`. -/
@[expose] def covarianceMatrix {d : ℕ} (P : Measure Ω) (Y : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, (Y i t ω - ∫ ω', Y i t ω' ∂P) * (Y j t ω - ∫ ω', Y j t ω' ∂P) ∂P

/-- Definitional expansion of `covarianceMatrix`. -/
theorem covarianceMatrix_def {d : ℕ} (P : Measure Ω) (Y : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    covarianceMatrix P Y t = Matrix.of fun i j ↦
      ∫ ω, (Y i t ω - ∫ ω', Y i t ω' ∂P) * (Y j t ω - ∫ ω', Y j t ω' ∂P) ∂P := by rfl

/-- Entrywise evaluation of `covarianceMatrix`. -/
@[simp]
theorem covarianceMatrix_apply {d : ℕ} (P : Measure Ω) (Y : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (i j : Fin d) :
    covarianceMatrix P Y t i j =
      ∫ ω, (Y i t ω - ∫ ω', Y i t ω' ∂P) * (Y j t ω - ∫ ω', Y j t ω' ∂P) ∂P := by rfl

/-- Vectorised Lyapunov matrix `K = I_d ⊗ M + M ⊗ I_d + τ diag(vec(C))(D ⊗ D)`. -/
@[expose] def lyapunovOperator {d : ℕ} (τ : ℝ) (M D C : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.kroneckerSum M M + τ • (Matrix.diagonal C.vec * (D ⊗ₖ D))

/-- Definitional expansion of `lyapunovOperator`. -/
theorem lyapunovOperator_def {d : ℕ} (τ : ℝ) (M D C : Matrix (Fin d) (Fin d) ℝ) :
    lyapunovOperator τ M D C =
      Matrix.kroneckerSum M M + τ • (Matrix.diagonal C.vec * (D ⊗ₖ D)) := by rfl

/-- Entrywise evaluation of `lyapunovOperator`. -/
@[simp]
theorem lyapunovOperator_apply {d : ℕ} (τ : ℝ) (M D C : Matrix (Fin d) (Fin d) ℝ)
    (ij kl : Fin d × Fin d) :
    lyapunovOperator τ M D C ij kl =
      (Matrix.kroneckerSum M M + τ • (Matrix.diagonal C.vec * (D ⊗ₖ D))) ij kl := by rfl

/-- Vectorised Lyapunov forcing vector `F = τ diag(vec(C)) vec(f fᵀ)`. -/
@[expose] def lyapunovForcing {d : ℕ} (τ : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) :
    Fin d × Fin d → ℝ :=
  τ • (Matrix.diagonal C.vec *ᵥ (Matrix.vecMulVec f f).vec)

/-- Definitional expansion of `lyapunovForcing`. -/
theorem lyapunovForcing_def {d : ℕ} (τ : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) :
    lyapunovForcing τ C f = τ • (Matrix.diagonal C.vec *ᵥ (Matrix.vecMulVec f f).vec) := by rfl

/-- Pointwise evaluation of `lyapunovForcing`. -/
@[simp]
theorem lyapunovForcing_apply {d : ℕ} (τ : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (ij : Fin d × Fin d) :
    lyapunovForcing τ C f ij =
      τ * (C ij.2 ij.1 * (f ij.2 * f ij.1)) := by
  simp only [lyapunovForcing_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]; rfl

private def driftProcess {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (Y : Fin d → ℝ≥0 → Ω → ℝ)
    (i : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s, (M *ᵥ fun j ↦ Y j s ω) i ∂(timeMeasure t)

private def itoCoordProcess {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ)
    (D L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (Y : Fin d → ℝ≥0 → Ω → ℝ)
    (i k : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (hW.coord_isFilteredPreBrownianReal k).itoIntegral
    (fun s ω' ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j s ω') i + f i) * L i k) t ω

private def driftItoProc {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (M : Matrix (Fin d) (Fin d) ℝ) (y₀ : Fin d → ℝ) (Y : Fin d → ℝ≥0 → Ω → ℝ)
    (i k : Fin d) : ℝ≥0 → Ω → ℝ :=
  (hW.coord_isFilteredPreBrownianReal k).itoProcess
    (fun _ ↦ y₀ i) (fun t ω ↦ (M *ᵥ fun j ↦ Y j t ω) i) 0

private lemma isBrownianItoProcess_driftItoProc {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) (i k : Fin d) :
    IsBrownianItoProcess (hW.coord_isFilteredPreBrownianReal k) (fun _ ↦ y₀ i)
      (fun t ω ↦ (M *ᵥ fun j ↦ Y j t ω) i) 0 (driftItoProc hW M y₀ Y i k) := by
  have := hW.isProbabilityMeasure
  exact (hW.coord_isFilteredPreBrownianReal k).isBrownianItoProcess_itoProcess (hc k)
    stronglyMeasurable_const (memLp_const (y₀ i)) (hsol.2.2.1 i)
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩)

private lemma driftItoProc_indist {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (M : Matrix (Fin d) (Fin d) ℝ) (y₀ : Fin d → ℝ) (Y : Fin d → ℝ≥0 → Ω → ℝ) (i k : Fin d) :
    driftItoProc hW M y₀ Y i k ≡ᵐ[P] fun t ω ↦ y₀ i + driftProcess M Y i t ω := by
  filter_upwards [(hW.coord_isFilteredPreBrownianReal k).itoIntegral_zero_indist (hc k)] with ω h0 t
  have h0t : (hW.coord_isFilteredPreBrownianReal k).itoIntegral 0 t ω = 0 := h0 t
  simp [driftItoProc, IsFilteredPreBrownianReal.itoProcess_apply, driftProcess, h0t]

private lemma isBrownianItoProcess_itoCoord {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) (i k : Fin d) :
    IsBrownianItoProcess (hW.coord_isFilteredPreBrownianReal k) 0 0
      (fun t ω ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j t ω) i + f i) * L i k)
      (itoCoordProcess hW τ D L f Y i k) := by
  have := hW.isProbabilityMeasure
  have hzero : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hproc := (hW.coord_isFilteredPreBrownianReal k).isBrownianItoProcess_itoProcess (hc k)
    stronglyMeasurable_zero MemLp.zero hzero (hsol.2.2.2.1 i k)
  have hadapt : StronglyAdapted ℱ (itoCoordProcess hW τ D L f Y i k) := fun t ↦ by
    have heq : (hW.coord_isFilteredPreBrownianReal k).itoProcess 0 0
        (fun t ω ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j t ω) i + f i) * L i k) t =
        itoCoordProcess hW τ D L f Y i k t := by
      ext ω; simp [IsFilteredPreBrownianReal.itoProcess_apply, itoCoordProcess]
    have hsm := hproc.stronglyAdapted t; dsimp only [StronglyAdapted] at hsm ⊢; exact heq ▸ hsm
  refine isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, hzero,
    hsol.2.2.2.1 i k, hadapt, hproc.ae_continuous.mono fun ω hω ↦ hω.congr fun t ↦ by
      simp [IsFilteredPreBrownianReal.itoProcess_apply, itoCoordProcess],
    fun t ↦ .of_forall fun ω ↦ by simp [itoCoordProcess]⟩

private lemma ae_all_eq_decomp {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) (i : Fin d) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y i t ω = y₀ i + driftProcess M Y i t ω +
      ∑ k : Fin d, itoCoordProcess hW τ D L f Y i k t ω := by
  by_cases hd : 0 < d
  · let k₀ : Fin d := ⟨0, hd⟩
    obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have _ : Countable Q := hQc.to_subtype
    filter_upwards [ae_all_iff.mpr fun q : Q ↦ hsol.2.2.2.2 i q.1, hsol.2.1 i,
      (isBrownianItoProcess_driftItoProc hW hc hsol i k₀).ae_continuous,
      driftItoProc_indist hW hc M y₀ Y i k₀,
      ae_all_iff.mpr fun k ↦ (isBrownianItoProcess_itoCoord hW hc hsol i k).ae_continuous]
      with ω hQω hcY hcA hAeq hcI
    have hcR : Continuous (fun t : ℝ≥0 ↦ y₀ i + driftProcess M Y i t ω +
        ∑ k : Fin d, itoCoordProcess hW τ D L f Y i k t ω) :=
      (hcA.congr fun t ↦ hAeq t).add (continuous_finsetSum Finset.univ fun k _ ↦ hcI k)
    exact fun t ↦ congrFun (hcY.ext_on hQd hcR fun x hx ↦ hQω ⟨x, hx⟩) t
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ i)

private lemma memLp_coord {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) (i : Fin d) (t : ℝ≥0) :
    MemLp (Y i t) 2 P := by
  have := hW.isProbabilityMeasure
  by_cases hd : 0 < d
  · let k₀ : Fin d := ⟨0, hd⟩
    have hA := ((isBrownianItoProcess_driftItoProc hW hc hsol i k₀).memLp (hc k₀) t).ae_eq
      ((driftItoProc_indist hW hc M y₀ Y i k₀).ae_eq_eval t)
    have hI : MemLp (fun ω ↦ ∑ k : Fin d, itoCoordProcess hW τ D L f Y i k t ω) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦
        (isBrownianItoProcess_itoCoord hW hc hsol i k).memLp (hc k) t
    exact (hA.add hI).ae_eq (hsol.2.2.2.2 i t).symm
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ i)

private lemma memLp_uncurry_of_isBrownianItoProcess {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {hB : IsFilteredPreBrownianReal ℱ B P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hproc : IsBrownianItoProcess hB X₀ b σ X) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)
  have hmeas : AEStronglyMeasurable (Function.uncurry X) ((timeMeasure T).prod P) := by
    obtain ⟨Xpred, hXpred, hind⟩ :=
      hproc.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
        (hproc.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
    exact (hXpred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr
      ((Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨u, _⟩ h ↦ h u)
  refine ((hproc.memLp_sSup_abs_Icc hc T).comp_snd (timeMeasure T)).mono hmeas ?_
  have hae_le : ∀ᵐ u ∂(timeMeasure T), u ≤ T := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_le,
    Measure.quasiMeasurePreserving_snd.ae hproc.ae_continuous] with ⟨u, ω⟩ hu hcω
  have hle : |X u ω| ≤ S ω :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨u, ⟨zero_le, hu⟩, rfl⟩
  change ‖X u ω‖ ≤ ‖S ω‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma memLp_uncurry_coord {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) (i : Fin d) (T : ℝ≥0) :
    MemLp (Function.uncurry (Y i)) 2 ((timeMeasure T).prod P) := by
  by_cases hd : 0 < d
  · let k₀ : Fin d := ⟨0, hd⟩
    have hA := memLp_uncurry_of_isBrownianItoProcess (hc k₀)
      (isBrownianItoProcess_driftItoProc hW hc hsol i k₀) T
    have hI : MemLp (fun p : ℝ≥0 × Ω ↦
        ∑ k : Fin d, itoCoordProcess hW τ D L f Y i k p.1 p.2) 2 ((timeMeasure T).prod P) :=
      memLp_finsetSum Finset.univ fun k _ ↦ memLp_uncurry_of_isBrownianItoProcess (hc k)
        (isBrownianItoProcess_itoCoord hW hc hsol i k) T
    refine (hA.add hI).ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_eq_decomp hW hc hsol i),
      Measure.quasiMeasurePreserving_snd.ae (driftItoProc_indist hW hc M y₀ Y i k₀)] with
      ⟨u, ω⟩ hY hAeq
    change driftItoProc hW M y₀ Y i k₀ u ω +
      ∑ k : Fin d, itoCoordProcess hW τ D L f Y i k u ω = Y i u ω
    rw [hAeq u, ← hY u]
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ i)

private lemma timeMeasure_eq_comap_Ioc (T : ℝ≥0) :
    timeMeasure T = Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
  rw [timeMeasure_def, NNReal.comap_volume_restrict_Ioc]

private lemma intervalIntegrable_toNNReal_of_timeMeasure {g : ℝ≥0 → ℝ} {h : ℝ → ℝ} {T : ℝ≥0}
    (hg : Integrable g (timeMeasure T))
    (hgh : ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) T → g s.toNNReal = h s) :
    IntervalIntegrable h volume 0 T := by
  have hmap : Integrable (fun s : ℝ ↦ g s.toNNReal) (Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T)) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr
      (hg.congr (.of_forall fun s ↦ by simp [Real.toNNReal_coe]))
  rw [timeMeasure_eq_comap_Ioc, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
    Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
    Set.inter_comm, Set.inter_eq_left.mpr (fun (x : ℝ) (hx : x ∈ Set.Ioc 0 (T : ℝ)) ↦
      (⟨⟨x, hx.1.le⟩, rfl⟩ : x ∈ Set.range ((↑) : ℝ≥0 → ℝ)))] at hmap
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
    (hmap.congr (ae_restrict_of_forall_mem measurableSet_Ioc hgh))

private lemma continuous_of_eq_toNNReal_integral {f g : ℝ → ℝ}
    (hg_int : ∀ T : ℝ≥0, IntervalIntegrable g volume 0 T)
    (hfg : ∀ u : ℝ, f u = ∫ s in (0 : ℝ)..(u.toNNReal : ℝ), g s) :
    Continuous f := by
  rw [continuous_iff_continuousAt]; intro u₀
  let T : ℝ≥0 := (max u₀ 0 + 1).toNNReal
  have hT_eq : (T : ℝ) = max u₀ 0 + 1 := Real.coe_toNNReal _ (by linarith [le_max_right u₀ 0])
  have hprim := intervalIntegral.continuousOn_primitive_interval' (hg_int T) Set.left_mem_uIcc
  rw [Set.uIcc_of_le T.coe_nonneg] at hprim
  have h_in_Icc : ∀ u ≤ u₀ + 1, (u.toNNReal : ℝ) ∈ Set.Icc (0 : ℝ) T := fun u hu ↦ by
    refine ⟨u.toNNReal.coe_nonneg, ?_⟩; rw [hT_eq]
    by_cases hu0 : 0 ≤ u
    · rw [Real.coe_toNNReal u hu0]; linarith [le_max_left u₀ 0]
    · push Not at hu0
      rw [Real.toNNReal_of_nonpos hu0.le, NNReal.coe_zero]; linarith [le_max_right u₀ 0]
  have hcomp : ContinuousAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..(u.toNNReal : ℝ), g s) u₀ :=
    ((hprim.continuousWithinAt (h_in_Icc u₀ (by linarith))).comp_of_eq
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).continuousWithinAt
        (s := Set.Iic (u₀ + 1))) (fun u hu ↦ h_in_Icc u hu) rfl).continuousAt
      (Iic_mem_nhds (lt_add_one u₀))
  rwa [show (fun u : ℝ ↦ ∫ s in (0 : ℝ)..(u.toNNReal : ℝ), g s) = f from
    funext fun u ↦ (hfg u).symm] at hcomp

/-- When `y₀ = 0`, the semi-discrete anomaly process has identically zero mean `𝔼[Y_t] = 0`. -/
theorem integral_eq_zero_of_isSemiDiscreteAnomalySolution {d : ℕ} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) (i : Fin d) (t : ℝ≥0) :
    ∫ ω, Y i t ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let m : ℝ → Fin d → ℝ := fun u j ↦ ∫ ω, Y j u.toNNReal ω ∂P
  have hmv_int : ∀ (s : ℝ≥0) (j : Fin d),
      (∫ ω, (M *ᵥ fun r ↦ Y r s ω) j ∂P) = (M *ᵥ m s) j := fun s j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum (f := fun r ω ↦ M j r * Y r s ω) Finset.univ fun r _ ↦
      ((memLp_coord hW hc hsol r s).integrable one_le_two).const_mul (M j r)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [integral_const_mul]; dsimp only [m]; rw [Real.toNNReal_coe]
  have hm_eq (u : ℝ≥0) (j : Fin d) : m (u : ℝ) j = ∫ s in (0 : ℝ)..(u : ℝ), (M *ᵥ m s) j := by
    have hb1 := ((hsol.2.2.1 j).memLp u).integrable one_le_two
    have hA_int : Integrable (driftProcess M Y j u) P := by
      unfold driftProcess; rw [timeMeasure_eq_comap_Ioc]; exact hb1.integral_prod_right
    have hI_int : ∀ k : Fin d, Integrable (itoCoordProcess hW τ D L f Y j k u) P := fun k ↦
      ((hW.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hc k)
        (hsol.2.2.2.1 j k) u).integrable one_le_two
    have hm_lhs : m (u : ℝ) j = ∫ ω, Y j u ω ∂P := by dsimp only [m]; rw [Real.toNNReal_coe]
    rw [hm_lhs, integral_congr_ae (hsol.2.2.2.2 j u)]
    change ∫ ω, ((0 : Fin d → ℝ) j + driftProcess M Y j u ω +
      ∑ k : Fin d, itoCoordProcess hW τ D L f Y j k u ω) ∂P = _
    simp only [Pi.zero_apply, zero_add]
    rw [integral_add hA_int (integrable_finsetSum Finset.univ fun k _ ↦ hI_int k),
      integral_finsetSum Finset.univ fun k _ ↦ hI_int k,
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [itoCoordProcess]
        exact (hW.coord_isFilteredPreBrownianReal k).integral_itoIntegral_eq_zero
          (hc k) (hsol.2.2.2.1 j k) u, add_zero]
    have hprod : ∫ ω, driftProcess M Y j u ω ∂P =
        ∫ s, (∫ ω, (M *ᵥ fun r ↦ Y r s ω) j ∂P) ∂(timeMeasure u) := by
      unfold driftProcess; rw [timeMeasure_eq_comap_Ioc]
      exact (integral_prod_symm _ hb1).symm.trans (integral_prod _ hb1)
    rw [hprod, integral_timeMeasure_eq_setIntegral, ← intervalIntegral.integral_of_le u.coe_nonneg]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      have h1 := hmv_int s.toNNReal j; dsimp only [m] at h1 ⊢; rwa [Real.toNNReal_coe] at h1
  have hm_int : ∀ T : ℝ≥0, ∀ j : Fin d, IntervalIntegrable (fun s ↦ (M *ᵥ m s) j) volume 0 T :=
    fun T j ↦ by
      have hfst : Integrable (fun s : ℝ≥0 ↦ ∫ ω, (M *ᵥ fun r ↦ Y r s ω) j ∂P) (timeMeasure T) := by
        rw [timeMeasure_eq_comap_Ioc]
        exact (((hsol.2.2.1 j).memLp T).integrable one_le_two).integral_prod_left
      exact intervalIntegrable_toNNReal_of_timeMeasure hfst fun s _ ↦ by
        have h1 := hmv_int s.toNNReal j; dsimp only [m] at h1 ⊢; rwa [Real.toNNReal_coe] at h1
  have hm_cont : Continuous m := continuous_pi_iff.mpr fun j ↦
    continuous_of_eq_toNNReal_integral (hm_int · j) fun u ↦ by
      have hm_u : m u j = m (u.toNNReal : ℝ) j := by dsimp only [m]; rw [Real.toNNReal_coe]
      rw [hm_u, hm_eq u.toNNReal j]
  have hm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt m (M *ᵥ m s) (Set.Icc (0 : ℝ) t) s :=
    fun s hs ↦ hasDerivWithinAt_pi.mpr fun j ↦ by
      have hcont_j : Continuous (fun u ↦ (M *ᵥ m u) j) := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun r _ ↦
          continuous_const.mul ((continuous_pi_iff.mp hm_cont) r)
      have _ : Fact (s ∈ Set.Icc (0 : ℝ) t) := ⟨hs⟩
      have hd : HasDerivWithinAt (fun x ↦ ∫ r in (0 : ℝ)..x, (M *ᵥ m r) j)
          ((M *ᵥ m s) j) (Set.Icc (0 : ℝ) t) s :=
        intervalIntegral.integral_hasDerivWithinAt_right
          (s := Set.Icc (0 : ℝ) t) (t := Set.Icc (0 : ℝ) t)
          ((hm_int t j).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs.1 hs.2)))
          (hcont_j.stronglyMeasurableAtFilter _ _) hcont_j.continuousWithinAt
      exact hd.congr (fun u hu ↦ hm_eq ⟨u, hu.1⟩ j) (hm_eq ⟨s, hs.1⟩ j)
  let K : ℝ := ∑ r : Fin d, ∑ j : Fin d, |M r j|
  have hK : 0 ≤ K := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖M *ᵥ m s‖ ≤ K * ‖m s‖ := fun s _ ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))]; intro r
    calc ‖(M *ᵥ m s) r‖ = |∑ j : Fin d, M r j * m s j| := Real.norm_eq_abs _
      _ ≤ ∑ j : Fin d, |M r j * m s j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |M r j| * ‖m s j‖ := by simp_rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, |M r j| * ‖m s‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (m s) j) (abs_nonneg _)
      _ = (∑ j : Fin d, |M r j|) * ‖m s‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ K * ‖m s‖ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := fun a ↦ ∑ j : Fin d, |M a j|)
          (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ r)) (norm_nonneg _)
  simpa [m] using congrFun (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hm_deriv hbound ⟨le_rfl, t.coe_nonneg⟩ (by ext j; simpa using hm_eq 0 j)
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩) i

private def covarianceRhs {d : ℕ} (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M * Γ + Γ * Mᵀ +
    τ • ∑ k : Fin d,
      Matrix.diagonal (fun r ↦ L r k) * (D * Γ * Dᵀ + Matrix.vecMulVec f f) *
        Matrix.diagonal (fun r ↦ L r k)

private lemma integral_covariance_quad_step {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) (i j : Fin d) (t : ℝ≥0) :
    ∫ ω,
      (Y i t ω * (M *ᵥ fun r ↦ Y r t ω) j + (M *ᵥ fun r ↦ Y r t ω) i * Y j t ω +
        ∑ k : Fin d,
          (Real.sqrt τ * ((D *ᵥ fun r ↦ Y r t ω) i + f i) * L i k) *
            (Real.sqrt τ * ((D *ᵥ fun r ↦ Y r t ω) j + f j) * L j k)) ∂P =
      covarianceRhs τ M D L f (covarianceMatrix P Y t) i j := by
  have := hW.isProbabilityMeasure
  have hmean : ∀ r, ∫ ω, Y r t ω ∂P = 0 := fun r ↦
    integral_eq_zero_of_isSemiDiscreteAnomalySolution hW hc hsol r t
  have hYlp : ∀ r, MemLp (Y r t) 2 P := fun r ↦ memLp_coord hW hc hsol r t
  have hcov : ∀ a b, ∫ ω, Y a t ω * Y b t ω ∂P = covarianceMatrix P Y t a b := fun a b ↦ by
    rw [covarianceMatrix_apply, hmean a, hmean b]; simp
  have hmv_lp : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (r : Fin d),
      MemLp (fun ω ↦ (A *ᵥ fun q ↦ Y q t ω) r) 2 P := fun A r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun q _ ↦ (hYlp q).const_mul (A r q)
  have hD_lp : ∀ r, MemLp (fun ω ↦ (D *ᵥ fun q ↦ Y q t ω) r + f r) 2 P := fun r ↦
    (hmv_lp D r).add (memLp_const _)
  let t1 : Ω → ℝ := fun ω ↦ Y i t ω * (M *ᵥ fun r ↦ Y r t ω) j
  let t2 : Ω → ℝ := fun ω ↦ (M *ᵥ fun r ↦ Y r t ω) i * Y j t ω
  let t3k : Fin d → Ω → ℝ := fun k ω ↦
    (Real.sqrt τ * ((D *ᵥ fun r ↦ Y r t ω) i + f i) * L i k) *
      (Real.sqrt τ * ((D *ᵥ fun r ↦ Y r t ω) j + f j) * L j k)
  have h1_int : Integrable t1 P := (hYlp i).integrable_mul (hmv_lp M j)
  have h2_int : Integrable t2 P := (hmv_lp M i).integrable_mul (hYlp j)
  have h3k_int : ∀ k, Integrable (t3k k) P := fun k ↦
    (((hD_lp i).const_mul (Real.sqrt τ)).mul_const (L i k)).integrable_mul
      (((hD_lp j).const_mul (Real.sqrt τ)).mul_const (L j k))
  change ∫ ω, (t1 ω + t2 ω + ∑ k : Fin d, t3k k ω) ∂P = _
  rw [integral_add (f := fun ω ↦ t1 ω + t2 ω) (h1_int.add h2_int)
      (integrable_finsetSum Finset.univ fun k _ ↦ h3k_int k), integral_add h1_int h2_int]
  have h1_eq : ∫ ω, t1 ω ∂P = (covarianceMatrix P Y t * Mᵀ) i j := by
    rw [show t1 = fun ω ↦ ∑ r : Fin d, M j r * (Y i t ω * Y r t ω) from by
        ext ω; simp only [t1, Matrix.mulVec, dotProduct, Finset.mul_sum]; congr 1; ext r; ring,
      integral_finsetSum (f := fun r ω ↦ M j r * (Y i t ω * Y r t ω)) Finset.univ fun r _ ↦
        ((hYlp i).integrable_mul (hYlp r)).const_mul (M j r), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [integral_const_mul, hcov i r, Matrix.transpose_apply]; ring
  have h2_eq : ∫ ω, t2 ω ∂P = (M * covarianceMatrix P Y t) i j := by
    rw [show t2 = fun ω ↦ ∑ r : Fin d, M i r * (Y r t ω * Y j t ω) from by
        ext ω; simp only [t2, Matrix.mulVec, dotProduct, Finset.sum_mul]; congr 1; ext r; ring,
      integral_finsetSum (f := fun r ω ↦ M i r * (Y r t ω * Y j t ω)) Finset.univ fun r _ ↦
        ((hYlp r).integrable_mul (hYlp j)).const_mul (M i r), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul, hcov r j]
  have hD_zero : ∀ r, ∫ ω, (D *ᵥ fun q ↦ Y q t ω) r ∂P = 0 := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum (f := fun q ω ↦ D r q * Y q t ω) Finset.univ fun q _ ↦
      ((hYlp q).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [integral_const_mul, hmean, mul_zero]
  have hDD : ∫ ω, (D *ᵥ fun r ↦ Y r t ω) i * (D *ᵥ fun r ↦ Y r t ω) j ∂P =
      (D * covarianceMatrix P Y t * Dᵀ) i j := by
    have hrew : (fun ω ↦ (D *ᵥ fun r ↦ Y r t ω) i * (D *ᵥ fun r ↦ Y r t ω) j) =
        fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, D i a * D j b * (Y a t ω * Y b t ω) := by
      ext ω; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew, integral_finsetSum (f := fun a ω ↦ ∑ b : Fin d, D i a * D j b * (Y a t ω * Y b t ω))
      Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        ((hYlp a).integrable_mul (hYlp b)).const_mul _]
    simp_rw [fun a ↦ integral_finsetSum (f := fun b ω ↦ D i a * D j b * (Y a t ω * Y b t ω))
      Finset.univ fun b _ ↦ ((hYlp a).integrable_mul (hYlp b)).const_mul _,
      integral_const_mul, hcov]
    rw [Finset.sum_comm]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hquad : ∫ ω, ((D *ᵥ fun r ↦ Y r t ω) i + f i) * ((D *ᵥ fun r ↦ Y r t ω) j + f j) ∂P =
      (D * covarianceMatrix P Y t * Dᵀ + Matrix.vecMulVec f f) i j := by
    let q0 : Ω → ℝ := fun ω ↦ (D *ᵥ fun r ↦ Y r t ω) i * (D *ᵥ fun r ↦ Y r t ω) j
    let q1 : Ω → ℝ := fun ω ↦ f j * (D *ᵥ fun r ↦ Y r t ω) i
    let q2 : Ω → ℝ := fun ω ↦ f i * (D *ᵥ fun r ↦ Y r t ω) j
    have hi0 : Integrable q0 P := (hmv_lp D i).integrable_mul (hmv_lp D j)
    have hi1 : Integrable q1 P := ((hmv_lp D i).integrable one_le_two).const_mul (f j)
    have hi2 : Integrable q2 P := ((hmv_lp D j).integrable one_le_two).const_mul (f i)
    rw [show (fun ω ↦ ((D *ᵥ fun r ↦ Y r t ω) i + f i) * ((D *ᵥ fun r ↦ Y r t ω) j + f j)) =
          fun ω ↦ q0 ω + q1 ω + q2 ω + f i * f j from by ext ω; dsimp only [q0, q1, q2]; ring,
      integral_add (f := fun ω ↦ q0 ω + q1 ω + q2 ω) ((hi0.add hi1).add hi2) (integrable_const _),
      integral_add (f := fun ω ↦ q0 ω + q1 ω) (hi0.add hi1) hi2, integral_add hi0 hi1]
    dsimp only [q0, q1, q2]
    rw [hDD, integral_const_mul, integral_const_mul, hD_zero, hD_zero,
      integral_const, probReal_univ, one_smul]; simp [Matrix.add_apply, Matrix.vecMulVec_apply]
  have h3_eq : ∫ ω, ∑ k : Fin d, t3k k ω ∂P =
      (τ • ∑ k : Fin d,
        Matrix.diagonal (fun r ↦ L r k) * (D * covarianceMatrix P Y t * Dᵀ + Matrix.vecMulVec f f) *
          Matrix.diagonal (fun r ↦ L r k)) i j := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ h3k_int k,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : t3k k = fun ω ↦ (τ * (L i k * L j k)) *
        (((D *ᵥ fun r ↦ Y r t ω) i + f i) * ((D *ᵥ fun r ↦ Y r t ω) j + f j)) := by
      ext ω; dsimp only [t3k]
      calc (Real.sqrt τ * ((D *ᵥ fun r ↦ Y r t ω) i + f i) * L i k) *
              (Real.sqrt τ * ((D *ᵥ fun r ↦ Y r t ω) j + f j) * L j k)
          = ((Real.sqrt τ * Real.sqrt τ) * (L i k * L j k)) *
              (((D *ᵥ fun r ↦ Y r t ω) i + f i) * ((D *ᵥ fun r ↦ Y r t ω) j + f j)) := by ring
        _ = (τ * (L i k * L j k)) *
              (((D *ᵥ fun r ↦ Y r t ω) i + f i) * ((D *ᵥ fun r ↦ Y r t ω) j + f j)) := by
            rw [Real.mul_self_sqrt hτ]
    rw [hterm, integral_const_mul, hquad]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  rw [h1_eq, h2_eq, h3_eq]; simp only [covarianceRhs, Matrix.add_apply]; ring

private lemma integrable_covariance_quad_uncurry {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) (i j : Fin d) (T : ℝ≥0) :
    Integrable (Function.uncurry fun s ω ↦
      Y i s ω * (M *ᵥ fun q ↦ Y q s ω) j + (M *ᵥ fun q ↦ Y q s ω) i * Y j s ω +
      ∑ k : Fin d, (Real.sqrt τ * ((D *ᵥ fun q ↦ Y q s ω) i + f i) * L i k) *
        (Real.sqrt τ * ((D *ᵥ fun q ↦ Y q s ω) j + f j) * L j k)) ((timeMeasure T).prod P) := by
  have := hW.isProbabilityMeasure; let μP := (timeMeasure T).prod P
  have _ : IsFiniteMeasure μP := by dsimp only [μP]; infer_instance
  have hY_μP : ∀ r, MemLp (fun p : ℝ≥0 × Ω ↦ Y r p.1 p.2) 2 μP := fun r ↦
    memLp_uncurry_coord hW hc hsol r T
  have hb_μP : ∀ r, MemLp (fun p : ℝ≥0 × Ω ↦ (M *ᵥ fun q ↦ Y q p.1 p.2) r) 2 μP := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun q _ ↦ (hY_μP q).const_mul (M r q)
  have hσ_μP : ∀ r k, MemLp (fun p : ℝ≥0 × Ω ↦
      Real.sqrt τ * ((D *ᵥ fun q ↦ Y q p.1 p.2) r + f r) * L r k) 2 μP := fun r k ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact (((memLp_finsetSum Finset.univ fun q _ ↦ (hY_μP q).const_mul (D r q)).add
      (memLp_const _)).const_mul _).mul_const _
  exact (((hY_μP i).integrable_mul (hb_μP j)).add ((hb_μP i).integrable_mul (hY_μP j))).add
    (integrable_finsetSum Finset.univ fun k _ ↦ (hσ_μP i k).integrable_mul (hσ_μP j k))

private lemma covarianceMatrix_eq_integral_rhs {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) (u : ℝ≥0) (i j : Fin d) :
    covarianceMatrix P Y u i j =
      ∫ s in (0 : ℝ)..(u : ℝ), covarianceRhs τ M D L f (covarianceMatrix P Y s.toNNReal) i j := by
  have := hW.isProbabilityMeasure; let k₀ : Fin d := ⟨0, Fin.pos i⟩
  have hmean := integral_eq_zero_of_isSemiDiscreteAnomalySolution hW hc hsol
  rw [covarianceMatrix_apply, hmean i u, hmean j u]; simp only [sub_zero]
  let A : Fin d → ℝ≥0 → Ω → ℝ := fun r ↦ driftItoProc hW M 0 Y r k₀
  let I : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun r k ↦ itoCoordProcess hW τ D L f Y r k
  let b : Fin d → ℝ≥0 → Ω → ℝ := fun r t ω ↦ (M *ᵥ fun q ↦ Y q t ω) r
  let σ : Fin d → Fin d → ℝ≥0 → Ω → ℝ :=
    fun r k t ω ↦ Real.sqrt τ * ((D *ᵥ fun q ↦ Y q t ω) r + f r) * L r k
  have hA_lp : ∀ r, MemLp (A r u) 2 P := fun r ↦
    (isBrownianItoProcess_driftItoProc hW hc hsol r k₀).memLp (hc k₀) u
  have hI_lp : ∀ r k, MemLp (I r k u) 2 P := fun r k ↦
    (isBrownianItoProcess_itoCoord hW hc hsol r k).memLp (hc k) u
  have hY_u : ∀ r, Y r u =ᵐ[P] fun ω ↦ A r u ω + ∑ k : Fin d, I r k u ω := fun r ↦ by
    filter_upwards [hsol.2.2.2.2 r u,
      (driftItoProc_indist hW hc M 0 Y r k₀).ae_eq_eval u] with ω h1 h2
    dsimp only [A, I]; rw [h1, h2]; simp [driftProcess, itoCoordProcess]
  let gAA : Ω → ℝ := fun ω ↦ A i u ω * A j u ω
  let gIA : Fin d → Ω → ℝ := fun k ω ↦ I i k u ω * A j u ω
  let gAI : Fin d → Ω → ℝ := fun l ω ↦ A i u ω * I j l u ω
  let gII : Fin d → Fin d → Ω → ℝ := fun k l ω ↦ I i k u ω * I j l u ω
  have hprod_ae : (fun ω ↦ Y i u ω * Y j u ω) =ᵐ[P]
      fun ω ↦ gAA ω + (∑ k : Fin d, gIA k ω) + (∑ l : Fin d, gAI l ω) +
        ∑ k : Fin d, ∑ l : Fin d, gII k l ω := by
    filter_upwards [hY_u i, hY_u j] with ω hi hj
    dsimp only [gAA, gIA, gAI, gII]
    rw [hi, hj, add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; ring
  have hi_AA : Integrable gAA P := (hA_lp i).integrable_mul (hA_lp j)
  have hi_IA : ∀ k, Integrable (gIA k) P := fun k ↦ (hI_lp i k).integrable_mul (hA_lp j)
  have hi_AI : ∀ l, Integrable (gAI l) P := fun l ↦ (hA_lp i).integrable_mul (hI_lp j l)
  have hi_II : ∀ k l, Integrable (gII k l) P := fun k l ↦ (hI_lp i k).integrable_mul (hI_lp j l)
  rw [integral_congr_ae hprod_ae,
    integral_add (f := fun ω ↦ gAA ω + (∑ k : Fin d, gIA k ω) + ∑ l : Fin d, gAI l ω)
      ((hi_AA.add (integrable_finsetSum Finset.univ fun k _ ↦ hi_IA k)).add
        (integrable_finsetSum Finset.univ fun l _ ↦ hi_AI l))
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hi_II k l),
    integral_add (f := fun ω ↦ gAA ω + ∑ k : Fin d, gIA k ω)
      (hi_AA.add (integrable_finsetSum Finset.univ fun k _ ↦ hi_IA k))
      (integrable_finsetSum Finset.univ fun l _ ↦ hi_AI l),
    integral_add hi_AA (integrable_finsetSum Finset.univ fun k _ ↦ hi_IA k),
    integral_finsetSum Finset.univ fun k _ ↦ hi_IA k,
    integral_finsetSum Finset.univ fun l _ ↦ hi_AI l,
    integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hi_II k l]
  simp_rw [fun k ↦ integral_finsetSum Finset.univ fun l _ ↦ hi_II k l]
  let μP := (timeMeasure u).prod P
  have _ : IsFiniteMeasure μP := by dsimp only [μP]; infer_instance
  have hAA_eq : ∫ ω, gAA ω ∂P =
      ∫ p, (A i p.1 p.2 * b j p.1 p.2 + b i p.1 p.2 * A j p.1 p.2) ∂μP := by
    simpa [gAA, A, b, μP] using (isBrownianItoProcess_driftItoProc hW hc hsol i k₀).integral_mul_eq
      (hc k₀) (isBrownianItoProcess_driftItoProc hW hc hsol j k₀) u
  have hIA_eq : ∀ k : Fin d, ∫ ω, gIA k ω ∂P = ∫ p, I i k p.1 p.2 * b j p.1 p.2 ∂μP := fun k ↦ by
    rw [integral_congr_ae (show gIA k =ᵐ[P] fun ω ↦ I i k u ω * driftItoProc hW M 0 Y j k u ω by
      filter_upwards [(driftItoProc_indist hW hc M 0 Y j k₀).ae_eq_eval u,
        (driftItoProc_indist hW hc M 0 Y j k).ae_eq_eval u] with ω h1 h2
      dsimp only [gIA, A]; rw [h1, h2])]
    simpa [I, b, μP] using (isBrownianItoProcess_itoCoord hW hc hsol i k).integral_mul_eq (hc k)
      (isBrownianItoProcess_driftItoProc hW hc hsol j k) u
  have hAI_eq : ∀ l : Fin d, ∫ ω, gAI l ω ∂P = ∫ p, b i p.1 p.2 * I j l p.1 p.2 ∂μP := fun l ↦ by
    rw [integral_congr_ae (show gAI l =ᵐ[P] fun ω ↦ driftItoProc hW M 0 Y i l u ω * I j l u ω by
      filter_upwards [(driftItoProc_indist hW hc M 0 Y i k₀).ae_eq_eval u,
        (driftItoProc_indist hW hc M 0 Y i l).ae_eq_eval u] with ω h1 h2
      dsimp only [gAI, A]; rw [h1, h2])]
    simpa [I, b, μP] using (isBrownianItoProcess_driftItoProc hW hc hsol i l).integral_mul_eq
      (hc l) (isBrownianItoProcess_itoCoord hW hc hsol j l) u
  have hII_eq : ∀ k l : Fin d, ∫ ω, gII k l ω ∂P =
      if k = l then ∫ p, σ i k p.1 p.2 * σ j k p.1 p.2 ∂μP else 0 := fun k l ↦ by
    dsimp only [gII]; by_cases hkl : k = l
    · subst hkl; simp only [ite_true]
      exact (hW.coord_isFilteredPreBrownianReal k).integral_mul_itoIntegral (hc k)
        (hsol.2.2.2.1 i k) (hsol.2.2.2.1 j k) u
    · simp only [hkl, ite_false]
      exact hW.integral_itoIntegral_mul_of_ne hkl (hc k) (hc l)
        (hsol.2.2.2.1 i k) (hsol.2.2.2.1 j l) u
  rw [hAA_eq]; simp_rw [hIA_eq, hAI_eq, hII_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hY_μP := fun r ↦ memLp_uncurry_coord hW hc hsol r u
  have hb_μP : ∀ r, MemLp (fun p : ℝ≥0 × Ω ↦ b r p.1 p.2) 2 μP := fun r ↦ by
    simp only [b, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun q _ ↦ (hY_μP q).const_mul (M r q)
  have hA_μP := fun r ↦ memLp_uncurry_of_isBrownianItoProcess (hc k₀)
    (isBrownianItoProcess_driftItoProc hW hc hsol r k₀) u
  have hI_μP := fun r k ↦ memLp_uncurry_of_isBrownianItoProcess (hc k)
    (isBrownianItoProcess_itoCoord hW hc hsol r k) u
  have hσ_μP : ∀ r k, MemLp (fun p : ℝ≥0 × Ω ↦ σ r k p.1 p.2) 2 μP := fun r k ↦ by
    simp only [σ, Matrix.mulVec, dotProduct]
    exact (((memLp_finsetSum Finset.univ fun q _ ↦ (hY_μP q).const_mul (D r q)).add
      (memLp_const _)).const_mul _).mul_const _
  let fAA : ℝ≥0 × Ω → ℝ := fun p ↦ A i p.1 p.2 * b j p.1 p.2 + b i p.1 p.2 * A j p.1 p.2
  let fIA : Fin d → ℝ≥0 × Ω → ℝ := fun k p ↦ I i k p.1 p.2 * b j p.1 p.2
  let fAI : Fin d → ℝ≥0 × Ω → ℝ := fun l p ↦ b i p.1 p.2 * I j l p.1 p.2
  let fσσ : Fin d → ℝ≥0 × Ω → ℝ := fun k p ↦ σ i k p.1 p.2 * σ j k p.1 p.2
  have hint_IA : ∀ k, Integrable (fIA k) μP := fun k ↦ (hI_μP i k).integrable_mul (hb_μP j)
  have hint_AI : ∀ l, Integrable (fAI l) μP := fun l ↦ (hb_μP i).integrable_mul (hI_μP j l)
  have hint_σσ : ∀ k, Integrable (fσσ k) μP := fun k ↦ (hσ_μP i k).integrable_mul (hσ_μP j k)
  have hint_AA : Integrable fAA μP :=
    ((hA_μP i).integrable_mul (hb_μP j)).add ((hb_μP i).integrable_mul (hA_μP j))
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_IA k,
    ← integral_finsetSum Finset.univ fun l _ ↦ hint_AI l,
    ← integral_finsetSum Finset.univ fun k _ ↦ hint_σσ k,
    ← integral_add hint_AA (integrable_finsetSum Finset.univ fun k _ ↦ hint_IA k),
    ← integral_add (f := fun p ↦ fAA p + ∑ k : Fin d, fIA k p)
      (hint_AA.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_IA k))
      (integrable_finsetSum Finset.univ fun l _ ↦ hint_AI l),
    ← integral_add (f := fun p ↦ fAA p + ∑ k : Fin d, fIA k p + ∑ l : Fin d, fAI l p)
      ((hint_AA.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_IA k)).add
        (integrable_finsetSum Finset.univ fun l _ ↦ hint_AI l))
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_σσ k)]
  have hae_μP : (fun p ↦ (fAA p + ∑ k : Fin d, fIA k p) +
      (∑ l : Fin d, fAI l p) + ∑ k : Fin d, fσσ k p) =ᵐ[μP]
      Function.uncurry fun s ω ↦
        Y i s ω * (M *ᵥ fun q ↦ Y q s ω) j + (M *ᵥ fun q ↦ Y q s ω) i * Y j s ω +
        ∑ k : Fin d, (Real.sqrt τ * ((D *ᵥ fun q ↦ Y q s ω) i + f i) * L i k) *
          (Real.sqrt τ * ((D *ᵥ fun q ↦ Y q s ω) j + f j) * L j k) := by
    have hall_Y : ∀ r, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, A r t ω + ∑ k : Fin d, I r k t ω = Y r t ω := fun r ↦ by
      filter_upwards [ae_all_eq_decomp hW hc hsol r,
        driftItoProc_indist hW hc M 0 Y r k₀] with ω h1 h2 t
      dsimp only [A, I]; rw [h2 t, h1 t]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hall_Y i),
      Measure.quasiMeasurePreserving_snd.ae (hall_Y j)] with p hi hj
    dsimp only [fAA, fIA, fAI, fσσ, Function.uncurry, b, σ]
    rw [← hi p.1, ← hj p.1]; simp_rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]; ring
  rw [integral_congr_ae hae_μP,
    integral_prod _ (integrable_covariance_quad_uncurry hW hc hsol i j u),
    integral_timeMeasure_eq_setIntegral, ← intervalIntegral.integral_of_le u.coe_nonneg]
  exact intervalIntegral.integral_congr fun s _ ↦
    integral_covariance_quad_step hW hc hτ hsol i j s.toNNReal

/-- **Matrix covariance ODE**: when `y₀ = 0` and `0 ≤ τ`, the covariance matrix `Γ_t = 𝔼[Y_t Y_tᵀ]`
satisfies the right-hand derivative equation on `[0, ∞)`
`d/dt Γ_t = M Γ_t + Γ_t Mᵀ + τ ∑_{k=1}^d diag(l^k) (D Γ_t Dᵀ + f fᵀ) diag(l^k)`
where `l^k` is the `k`-th column of `L`. -/
theorem hasDerivWithinAt_covarianceMatrix {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ covarianceMatrix P Y s.toNNReal)
      (M * covarianceMatrix P Y t.toNNReal + covarianceMatrix P Y t.toNNReal * Mᵀ +
        τ • ∑ k : Fin d,
          Matrix.diagonal (fun i ↦ L i k) *
            (D * covarianceMatrix P Y t.toNNReal * Dᵀ + Matrix.vecMulVec f f) *
            Matrix.diagonal (fun i ↦ L i k))
      (Set.Ici 0) t := by
  have := hW.isProbabilityMeasure
  let Γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ covarianceMatrix P Y s.toNNReal
  let Φ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ covarianceRhs τ M D L f (Γ s)
  have hΦ_int : ∀ (T : ℝ≥0) (i j : Fin d), IntervalIntegrable (fun s ↦ Φ s i j) volume 0 T :=
    fun T i j ↦ intervalIntegrable_toNNReal_of_timeMeasure
      ((integrable_covariance_quad_uncurry hW hc hsol i j T).integral_prod_left) fun s _ ↦
        integral_covariance_quad_step hW hc hτ hsol i j s.toNNReal
  have hΓ_cont : ∀ a b, Continuous (fun s ↦ Γ s a b) := fun a b ↦
    continuous_of_eq_toNNReal_integral (hΦ_int · a b) fun u ↦
      covarianceMatrix_eq_integral_rhs hW hc hτ hsol u.toNNReal a b
  have hmul : ∀ {X Y : ℝ → Matrix (Fin d) (Fin d) ℝ},
      (∀ a b, Continuous (fun s ↦ X s a b)) → (∀ a b, Continuous (fun s ↦ Y s a b)) →
      ∀ a b, Continuous (fun s ↦ (X s * Y s) a b) := fun hX hY a b ↦ by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum Finset.univ fun r _ ↦ (hX a r).mul (hY r b)
  have hΦ_cont : ∀ i j, Continuous (fun s ↦ Φ s i j) := fun i j ↦ by
    have hDΓD := hmul (Y := fun _ ↦ Dᵀ)
      (hmul (X := fun _ ↦ D) (fun _ _ ↦ continuous_const) hΓ_cont) (fun _ _ ↦ continuous_const)
    exact ((hmul (X := fun _ ↦ M) (fun _ _ ↦ continuous_const) hΓ_cont i j).add
      (hmul (Y := fun _ ↦ Mᵀ) hΓ_cont (fun _ _ ↦ continuous_const) i j)).add
      (continuous_const.mul (by
        simp only [Matrix.sum_apply]
        exact continuous_finsetSum Finset.univ fun k _ ↦ hmul
          (Y := fun _ ↦ Matrix.diagonal (fun r ↦ L r k))
          (hmul (X := fun _ ↦ Matrix.diagonal (fun r ↦ L r k)) (fun _ _ ↦ continuous_const)
            fun p q ↦ (hDΓD p q).add continuous_const)
          (fun _ _ ↦ continuous_const) i j))
  refine hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_
  let T : ℝ≥0 := (t + 1).toNNReal
  have hT_eq : (T : ℝ) = t + 1 := Real.coe_toNNReal _ (by linarith)
  have _ : Fact (t ∈ Set.Icc (0 : ℝ) (t + 1)) := ⟨⟨ht, by linarith⟩⟩
  have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one t))
  have hd : HasDerivWithinAt (fun x ↦ ∫ r in (0 : ℝ)..x, Φ r i j) (Φ t i j) (Set.Ici 0) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := t)
      (s := Set.Icc (0 : ℝ) (t + 1)) (t := Set.Icc (0 : ℝ) (t + 1))
      ((hΦ_int T i j).mono_set
        (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht (by rw [hT_eq]; linarith))))
      ((hΦ_cont i j).stronglyMeasurableAtFilter _ _)
      (hΦ_cont i j).continuousWithinAt).mono_of_mem_nhdsWithin hmem
  have hev : ∀ᶠ s in 𝓝[Set.Ici (0 : ℝ)] t,
      covarianceMatrix P Y s.toNNReal i j = ∫ r in (0 : ℝ)..s, Φ r i j := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [Real.coe_toNNReal s hs] using
      covarianceMatrix_eq_integral_rhs hW hc hτ hsol s.toNNReal i j
  exact hd.congr_of_eventuallyEq hev (by
    simpa [Real.coe_toNNReal t ht] using
      covarianceMatrix_eq_integral_rhs hW hc hτ hsol t.toNNReal i j)

/-- **Matrix covariance ODE (two-sided derivative on `(0, ∞)`)**: when `y₀ = 0` and `0 ≤ τ`,
`Γ_t = 𝔼[Y_t Y_tᵀ]` is differentiable at every `t > 0` with derivative
`M Γ_t + Γ_t Mᵀ + τ ∑_{k=1}^d diag(l^k) (D Γ_t Dᵀ + f fᵀ) diag(l^k)`. -/
theorem hasDerivAt_covarianceMatrix {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ covarianceMatrix P Y s.toNNReal)
      (M * covarianceMatrix P Y t.toNNReal + covarianceMatrix P Y t.toNNReal * Mᵀ +
        τ • ∑ k : Fin d,
          Matrix.diagonal (fun i ↦ L i k) *
            (D * covarianceMatrix P Y t.toNNReal * Dᵀ + Matrix.vecMulVec f f) *
            Matrix.diagonal (fun i ↦ L i k))
      t := by
  have hd := hasDerivWithinAt_covarianceMatrix hW hc hτ hsol ht.le
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hd i) j).hasDerivAt (Ici_mem_nhds ht))

private lemma vec_covarianceRhs_eq {d : ℕ} (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) :
    (covarianceRhs τ M D L f Γ).vec =
      lyapunovOperator τ M D (L * Lᵀ) *ᵥ Γ.vec + lyapunovForcing τ (L * Lᵀ) f := by
  dsimp only [covarianceRhs]
  rw [Matrix.vec_add, Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, Matrix.vec_smul,
    Matrix.vec_sum]
  have hterm : ∀ k : Fin d,
      (Matrix.diagonal (fun i ↦ L i k) * (D * Γ * Dᵀ + Matrix.vecMulVec f f) *
        Matrix.diagonal (fun i ↦ L i k)).vec =
      (Matrix.diagonal (fun i ↦ L i k) ⊗ₖ Matrix.diagonal (fun i ↦ L i k)) *ᵥ
        (D * Γ * Dᵀ + Matrix.vecMulVec f f).vec := fun k ↦ by
    rw [vec_mul_mul_eq_kronecker_mulVec, Matrix.diagonal_transpose]
  have hsum : ∑ k : Fin d,
      (Matrix.diagonal (fun i ↦ L i k) * (D * Γ * Dᵀ + Matrix.vecMulVec f f) *
        Matrix.diagonal (fun i ↦ L i k)).vec =
      Matrix.diagonal (L * Lᵀ).vec *ᵥ ((D ⊗ₖ D) *ᵥ Γ.vec + (Matrix.vecMulVec f f).vec) := by
    simp_rw [hterm]
    rw [← Matrix.sum_mulVec, sum_diagonal_kronecker_diagonal_eq_diagonal_vec, Matrix.vec_add,
      vec_mul_mul_eq_kronecker_mulVec, Matrix.transpose_transpose]
  rw [hsum, Matrix.mulVec_add, smul_add,
    Matrix.mulVec_mulVec Γ.vec (Matrix.diagonal (L * Lᵀ).vec) (D ⊗ₖ D),
    ← Matrix.smul_mulVec, ← add_assoc, ← Matrix.add_mulVec,
    ← lyapunovOperator_def, ← lyapunovForcing_def]

/-- **Vectorised Lyapunov ODE on `[0, ∞)`**: when `y₀ = 0` and `0 ≤ τ`, `q_t = vec(Γ_t)` satisfies
`d/dt q_t = K q_t + F` on `[0, ∞)` with `K = I_d ⊗ M + M ⊗ I_d + τ diag(vec(L Lᵀ))(D ⊗ D)` and
`F = τ diag(vec(L Lᵀ)) vec(f fᵀ)`. -/
theorem hasDerivWithinAt_vec_covarianceMatrix {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ (covarianceMatrix P Y s.toNNReal).vec)
      (lyapunovOperator τ M D (L * Lᵀ) *ᵥ (covarianceMatrix P Y t.toNNReal).vec +
        lyapunovForcing τ (L * Lᵀ) f)
      (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_covarianceMatrix hW hc hτ hsol ht
  rw [← vec_covarianceRhs_eq]
  exact hasDerivWithinAt_pi.mpr fun ij ↦
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hd ij.2) ij.1

/-- **Vectorised Lyapunov ODE on `(0, ∞)`**: when `y₀ = 0` and `0 ≤ τ`, `q_t = vec(Γ_t)` is
differentiable at every `t > 0` with derivative `K q_t + F`. -/
theorem hasDerivAt_vec_covarianceMatrix {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (covarianceMatrix P Y s.toNNReal).vec)
      (lyapunovOperator τ M D (L * Lᵀ) *ᵥ (covarianceMatrix P Y t.toNNReal).vec +
        lyapunovForcing τ (L * Lᵀ) f)
      t := by
  have hd := hasDerivWithinAt_vec_covarianceMatrix hW hc hτ hsol ht.le
  exact hasDerivAt_pi.mpr fun ij ↦ (hasDerivWithinAt_pi.mp hd ij).hasDerivAt (Ici_mem_nhds ht)

/-- If `-M` is a Z-matrix, `0 ≤ τ`, `C` is entrywise nonnegative, and `D` is diagonal, then
`-K = -(I_d ⊗ M + M ⊗ I_d + τ diag(vec(C))(D ⊗ D))` is a Z-matrix. -/
theorem isZMatrix_neg_lyapunovOperator {d : ℕ} {τ : ℝ} {M C : Matrix (Fin d) (Fin d) ℝ}
    (d_vec : Fin d → ℝ) (hMZ : (-M).IsZMatrix) :
    (-lyapunovOperator τ M (Matrix.diagonal d_vec) C).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro ij kl hne
  have hksum : (-Matrix.kroneckerSum M M) ij kl = Matrix.kroneckerSum (-M) (-M) ij kl := by
    simp only [Matrix.neg_apply, Matrix.kroneckerSum_apply]; split_ifs <;> ring
  have hdiag : (Matrix.diagonal C.vec *
      (Matrix.diagonal d_vec ⊗ₖ Matrix.diagonal d_vec)) ij kl = 0 := by
    rw [Matrix.diagonal_mul]; rcases ij with ⟨i₁, i₂⟩; rcases kl with ⟨k₁, k₂⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply]
    by_cases h1 : i₁ = k₁ <;> by_cases h2 : i₂ = k₂ <;> simp_all
  rw [lyapunovOperator_def, neg_add, Matrix.add_apply, hksum, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, hdiag, mul_zero, neg_zero, add_zero]
  exact (isZMatrix_kroneckerSum hMZ hMZ).offDiag_nonpos hne

/-- If `-M` is a Z-matrix, `0 ≤ τ`, `C` is entrywise nonnegative, `D` is diagonal, and `-K` is
positive definite, then `-K` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_neg_lyapunovOperator {d : ℕ} {τ : ℝ}
    {M C : Matrix (Fin d) (Fin d) ℝ} (d_vec : Fin d → ℝ) (hMZ : (-M).IsZMatrix)
    (hpos : (-lyapunovOperator τ M (Matrix.diagonal d_vec) C).PosDef) :
    (-lyapunovOperator τ M (Matrix.diagonal d_vec) C).IsNonsingularMMatrix := by
  have hZ := isZMatrix_neg_lyapunovOperator (τ := τ) (C := C) d_vec hMZ
  refine ((tfae_isNonsingularMMatrix_of_isZMatrix hZ).out 1 2).mpr fun μ hμ ↦ ?_
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨z, hzne, hz⟩ := hμ; let A := -lyapunovOperator τ M (Matrix.diagonal d_vec) C
  have heig : (A.map Complex.ofReal) *ᵥ z = μ • z := by
    ext p; have hp := congrFun hz p
    simp only [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp
    exact (sub_eq_zero.mp hp).symm
  let x : Fin d × Fin d → ℝ := fun p ↦ (z p).re; let y : Fin d × Fin d → ℝ := fun p ↦ (z p).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hzne
    exact funext fun p ↦ Complex.ext (congrFun hboth.1 p) (congrFun hboth.2 p)
  have hAx : ∀ p, (A *ᵥ x) p = μ.re * x p - μ.im * y p := fun p ↦ by
    simpa [x, y, Matrix.mulVec, dotProduct, Complex.add_re, Complex.mul_re] using
      congrArg Complex.re (congrFun heig p)
  have hAy : ∀ p, (A *ᵥ y) p = μ.re * y p + μ.im * x p := fun p ↦ by
    simpa [x, y, Matrix.mulVec, dotProduct, Complex.add_im, Complex.mul_im] using
      congrArg Complex.im (congrFun heig p)
  have hquad_eq : x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) = μ.re * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    simp only [dotProduct, hAx, hAy, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hnonneg : ∀ w : Fin d × Fin d → ℝ, 0 ≤ w ⬝ᵥ (A *ᵥ w) := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · exact (by simpa using hpos.dotProduct_mulVec_pos hw : 0 < w ⬝ᵥ (A *ᵥ w)).le
  have hquad_pos : 0 < x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
    rcases hxy_ne with hx | hy
    · linarith [show 0 < x ⬝ᵥ (A *ᵥ x) by simpa using hpos.dotProduct_mulVec_pos hx, hnonneg y]
    · linarith [show 0 < y ⬝ᵥ (A *ᵥ y) by simpa using hpos.dotProduct_mulVec_pos hy, hnonneg x]
  rw [hquad_eq] at hquad_pos
  exact pos_of_mul_pos_left hquad_pos (add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- Under the hypotheses of `isNonsingularMMatrix_neg_lyapunovOperator`, `(-K)⁻¹` is entrywise
nonnegative. -/
theorem inv_neg_lyapunovOperator_isEntrywiseNonneg {d : ℕ} {τ : ℝ}
    {M C : Matrix (Fin d) (Fin d) ℝ} (d_vec : Fin d → ℝ) (hMZ : (-M).IsZMatrix)
    (hpos : (-lyapunovOperator τ M (Matrix.diagonal d_vec) C).PosDef) :
    (-lyapunovOperator τ M (Matrix.diagonal d_vec) C)⁻¹.IsEntrywiseNonneg := by
  have h3 : IsUnit (-lyapunovOperator τ M (Matrix.diagonal d_vec) C) ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) C)⁻¹.IsEntrywiseNonneg :=
    ((tfae_isNonsingularMMatrix_of_isZMatrix
      (isZMatrix_neg_lyapunovOperator (τ := τ) (C := C) d_vec hMZ)).out 1 3).mp
      (isNonsingularMMatrix_neg_lyapunovOperator d_vec hMZ hpos)
  exact h3.2

/-- **Exponential convergence of the vectorised linear ODE**: if `-K` is symmetric positive
definite and `q : ℝ → Fin d × Fin d → ℝ` solves `d/dt q_t = K q_t + F` for all `t ≥ T`, then
`q_t → (-K)⁻¹ F` as `t → +∞`. -/
theorem tendsto_vec_covarianceMatrix {d : ℕ} {K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ}
    {F : Fin d × Fin d → ℝ} (hK : (-K).PosDef) {T : ℝ} {q : ℝ → Fin d × Fin d → ℝ}
    (hq : ∀ t ∈ Set.Ici T, HasDerivAt q (K *ᵥ q t + F) t) :
    Tendsto q atTop (nhds ((-K)⁻¹ *ᵥ F)) := by
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · rw [show q = fun _ ↦ (-K)⁻¹ *ᵥ F from by ext t ij; exact isEmptyElim ij.1]
    exact tendsto_const_nhds
  · let A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ := -K
    have hA : A.PosDef := hK
    have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    let q_inf : Fin d × Fin d → ℝ := A⁻¹ *ᵥ F
    have hstat : K *ᵥ q_inf + F = 0 := by
      rw [show K = -A by simp [A], Matrix.neg_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec, neg_add_cancel]
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    have hc0 : 0 < c := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hA.eigenvalues_pos j
    have hcoerc : ∀ r : Fin d × Fin d → ℝ, c * (r ⬝ᵥ r) ≤ r ⬝ᵥ (A *ᵥ r) := fun r ↦ by
      let b := hA.isHermitian.eigenvectorBasis; let v := WithLp.toLp 2 r
      have hv_eq : ∑ j, b.repr v j • b j = v := b.sum_repr v
      have hquad : r ⬝ᵥ (A *ᵥ r) = ∑ j, hA.isHermitian.eigenvalues j * (b.repr v j) ^ 2 := by
        have hinner := hA.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis (b.repr v)
        rw [hv_eq] at hinner
        have hlhs : ⟪v, Matrix.toEuclideanLin A v⟫_ℝ = r ⬝ᵥ (A *ᵥ r) := by
          simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
          exact Finset.sum_congr rfl fun ij _ ↦ mul_comm _ _
        rw [hlhs] at hinner; simpa [Real.norm_eq_abs, sq_abs] using hinner
      have hnorm : r ⬝ᵥ r = ∑ j, (b.repr v j) ^ 2 := by
        have hinner : ⟪∑ j, b.repr v j • b j, ∑ j, b.repr v j • b j⟫_ℝ = ∑ j, (b.repr v j) ^ 2 := by
          rw [b.orthonormal.inner_sum]; simp only [starRingEnd_apply, star_trivial, sq]
        rw [hv_eq] at hinner
        have hlhs : ⟪v, v⟫_ℝ = r ⬝ᵥ r := by
          simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        rw [← hlhs, hinner]
      rw [hquad, hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
    let r : ℝ → Fin d × Fin d → ℝ := fun t ↦ q t - q_inf
    let g : ℝ → ℝ := fun t ↦ r t ⬝ᵥ r t
    let g' : ℝ → ℝ := fun t ↦ 2 * (r t ⬝ᵥ (K *ᵥ r t))
    have hr_deriv : ∀ t ∈ Set.Ici T, HasDerivAt r (K *ᵥ r t) t := fun t ht ↦ by
      have hqt := (hq t ht).sub_const q_inf
      have hKr : K *ᵥ r t = K *ᵥ q t + F := by
        simp only [r, Matrix.mulVec_sub]
        rw [show K *ᵥ q t - K *ᵥ q_inf = (K *ᵥ q t + F) - (K *ᵥ q_inf + F) by ext ij; simp,
          hstat, sub_zero]
      rwa [← hKr] at hqt
    have hg_deriv : ∀ t ∈ Set.Ici T, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ij _ ↦
        (hasDerivAt_pi.mp (hr_deriv t ht) ij).mul (hasDerivAt_pi.mp (hr_deriv t ht) ij)
      rwa [show ∑ ij : Fin d × Fin d,
          ((K *ᵥ r t) ij * r t ij + r t ij * (K *ᵥ r t) ij) = g' t by
        simp only [g', dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        at hsum
    have hg_le : ∀ t ∈ Set.Ici T, g' t ≤ -(2 * c) * g t := fun t _ ↦ by
      have hKA : r t ⬝ᵥ (K *ᵥ r t) = -(r t ⬝ᵥ (A *ᵥ r t)) := by
        rw [show K = -A by simp [A], Matrix.neg_mulVec, dotProduct_neg]
      have hco := hcoerc (r t); dsimp only [g', g]; linarith
    obtain ⟨C, _, hC_ev⟩ := TauCeti.exists_le_mul_exp_atTop_of_hasDerivAt_le_neg_mul hg_deriv hg_le
    have hg_zero : Tendsto g atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * c)))).const_mul C)
        (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) hC_ev
    have hr_zero : Tendsto r atTop (nhds 0) := tendsto_pi_nhds.mpr fun ij ↦ by
      have hsq : Tendsto (fun t : ℝ ↦ (r t ij) ^ 2) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_zero
          (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun t ↦ by
            simpa [g, dotProduct, sq] using Finset.single_le_sum
              (f := fun kl ↦ r t kl * r t kl) (fun kl _ ↦ mul_self_nonneg _) (Finset.mem_univ ij))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsq.sqrt)
    simpa [r, q_inf, A] using hr_zero.add (tendsto_const_nhds (x := q_inf))

/-- **Convergence to the stationary covariance matrix `Γ_∞`**: when `y₀ = 0`, `0 ≤ τ`, and
`-K = -(I_d ⊗ M + M ⊗ I_d + τ diag(vec(L Lᵀ))(D ⊗ D))` is positive definite, `Γ_t` converges as
`t → +∞` to `Γ_∞` characterized by `vec(Γ_∞) = (-K)⁻¹ F`. -/
theorem tendsto_covarianceMatrix {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {τ : ℝ} (hτ : 0 ≤ τ)
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y)
    (hK : (-lyapunovOperator τ M D (L * Lᵀ)).PosDef) :
    ∃ Γ_inf : Matrix (Fin d) (Fin d) ℝ,
      Γ_inf.vec = (-lyapunovOperator τ M D (L * Lᵀ))⁻¹ *ᵥ lyapunovForcing τ (L * Lᵀ) f ∧
      Tendsto (fun t : ℝ ↦ covarianceMatrix P Y t.toNNReal) atTop (nhds Γ_inf) := by
  let q_inf := (-lyapunovOperator τ M D (L * Lᵀ))⁻¹ *ᵥ lyapunovForcing τ (L * Lᵀ) f
  let Γ_inf : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ q_inf (j, i)
  have hlim_vec := tendsto_vec_covarianceMatrix hK (T := 1)
    (fun t (ht : 1 ≤ t) ↦ hasDerivAt_vec_covarianceMatrix hW hc hτ hsol (by linarith))
  refine ⟨Γ_inf, by ext ⟨j, i⟩; rfl, ?_⟩
  change Tendsto (fun (t : ℝ) (i j : Fin d) ↦ covarianceMatrix P Y t.toNNReal i j) atTop
    (nhds fun i j ↦ Γ_inf i j)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  simpa [Γ_inf, q_inf] using (tendsto_pi_nhds.mp hlim_vec) (j, i)

/-- **Non-vacuity witness (`d = 2`)**: concrete two-node non-diagonal system (`M 0 1 ≠ 0`) where
`-M` is a positive-definite Z-matrix, `0 ≤ τ`, `D` is diagonal, `C = L * Lᵀ` is entrywise
nonnegative, `-K` is a positive-definite nonsingular M-matrix, and `(-K)⁻¹` is entrywise
nonnegative. -/
theorem exists_nontrivial_lyapunov_mmatrix_fin_two :
    ∃ (τ : ℝ) (M L : Matrix (Fin 2) (Fin 2) ℝ) (d_vec : Fin 2 → ℝ),
      0 ≤ τ ∧ M 0 1 ≠ 0 ∧ (-M).IsZMatrix ∧ (-M).PosDef ∧ (L * Lᵀ).IsEntrywiseNonneg ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ)).PosDef ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ)).IsNonsingularMMatrix ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ))⁻¹.IsEntrywiseNonneg := by
  let τ : ℝ := 1; let M : Matrix (Fin 2) (Fin 2) ℝ := !![(-3 : ℝ), 1; 1, -3]
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]; let d_vec : Fin 2 → ℝ := ![1, 1]
  have hMZ : (-M).IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [M]
  have hMpos : (-M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]) fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ ((-M) *ᵥ v) = 2 * (v 0 ^ 2 + v 1 ^ 2) + (v 0 - v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply,
        show M 0 0 = -3 by simp [M], show M 0 1 = 1 by simp [M],
        show M 1 0 = 1 by simp [M], show M 1 1 = -3 by simp [M]]; ring
    have hsum_pos : 0 < ∑ i : Fin 2, v i ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hv).choose_spec⟩
    rw [Fin.sum_univ_two] at hsum_pos; rw [hquad]; linarith [sq_nonneg (v 0 - v 1)]
  have hLL : L * Lᵀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply]
  have hD1 : Matrix.diagonal d_vec = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [d_vec]
  have hCnn : (L * Lᵀ).IsEntrywiseNonneg := by
    rw [hLL]
    exact Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hKpos : (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ)).PosDef := by
    rw [hLL, hD1]; refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
        simp [lyapunovOperator, τ, M, Matrix.kroneckerSum_apply]
    · have hquad : star x ⬝ᵥ ((-lyapunovOperator τ M 1 1) *ᵥ x) =
          3 * (x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2) +
            x (0, 1) ^ 2 + x (1, 0) ^ 2 + (x (0, 0) - x (0, 1)) ^ 2 + (x (0, 0) - x (1, 0)) ^ 2 +
            (x (0, 1) - x (1, 1)) ^ 2 + (x (1, 0) - x (1, 1)) ^ 2 := by
        simp [star_trivial, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          lyapunovOperator, τ, M, Matrix.mulVec]; ring
      have hsum_pos : 0 < ∑ ij : Fin 2 × Fin 2, x ij ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hx).choose_spec⟩
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum_pos
      have hsq_nn : 0 ≤ x (0, 1) ^ 2 + x (1, 0) ^ 2 + (x (0, 0) - x (0, 1)) ^ 2 +
          (x (0, 0) - x (1, 0)) ^ 2 + (x (0, 1) - x (1, 1)) ^ 2 + (x (1, 0) - x (1, 1)) ^ 2 := by
        positivity
      rw [hquad]; linarith
  exact ⟨τ, M, L, d_vec, zero_le_one, by simp [M], hMZ, hMpos, hCnn, hKpos,
    isNonsingularMMatrix_neg_lyapunovOperator d_vec hMZ hKpos,
    inv_neg_lyapunovOperator_isEntrywiseNonneg d_vec hMZ hKpos⟩

end SemiDiscreteCovariance

end Papers.arxiv_2603_01617

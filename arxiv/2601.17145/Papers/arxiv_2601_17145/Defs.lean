module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Core Definitions for Network Experimental Design

Foundational definitions for network experimental design under homophily, interference, and
heterogeneous variation, stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers,
together with graph-Laplacian, Schatten-norm, and design-covariance APIs.

## Main declarations

* `onesVec`, `onesMatrix`, `weightedDegree`, `weightedLaplacian`, `IsWeightedGraph`,
  `supportGraph`, `IsConnectedLaplacian`, `kernelProj`, `kernelProj_def`, `posSemidef_sqrt`,
  `isHermitian_sqrt`, `transpose_sqrt`, `sqrt_mul_sqrt_of_posSemidef`: undirected weighted graph
  Laplacians, Moore--Penrose pseudoinverses via `Matrix.covariancePseudoInverse`, square roots via
  `CFC.sqrt`, and kernel projections.
* `IsBinaryVec`, `IsRademacherVec`, `binaryToRademacher`, `IsKernelHomophilous`, `IsHomophilous`,
  `IsKernelInterferent`, `IsInterferent`: binary/Rademacher encodings and quadratic homophily and
  interference constraints.
* `potentialOutcome`, `gate`, `horvitzThompsonWeights`, `horvitzThompsonEst`,
  `diffInMeansWeights`, `diffInMeansEst`: potential outcomes model, Global Average Treatment
  Effect (GATE), vanilla Horvitz--Thompson estimator, Difference-in-Means estimator, and their
  exact centered-Rademacher error decompositions.
* `matrixSchattenNorm`: unified Schatten `q`-norm (`1 ≤ q ≤ ∞`) on real square matrices via
  `TauCeti.UnitarilyInvariantSeminorm.schatten`, with Loewner monotonicity and endpoint formulas.
* `designCovMatrix`, `secondMomentMatrix`: covariance and second-moment matrices of random
  treatment assignments via `TauCeti.covMatrix`.

## Source correspondence

* Section 1.3: weighted graph notation and Laplacian.
* Section 2.1, Definition 1 (`η`-homophily): `IsHomophilous`.
* Section 3, Definition 2 (`γ`-interference): `potentialOutcome`, `IsInterferent`.
* Section 4.1, Definition 3 (GATE): `gate`, `horvitzThompsonEst`.
* Appendix I (Difference-in-Means): `diffInMeansEst`, `diffInMeans_error_eq`.

## Formalization notes

None in this module (`arXiv:2601.17145v3`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

section BasicVectors

variable {ι : Type*}

/-- Constant all-ones vector on an index type. -/
@[expose] def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ (1 : ℝ)

/-- Constant all-ones matrix `1 1ᵀ`. -/
@[expose] def onesMatrix (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

@[simp]
theorem onesVec_apply (i : ι) : onesVec ι i = 1 := by
  rw [onesVec]

@[simp]
theorem onesMatrix_apply (i j : ι) : onesMatrix ι i j = 1 := by
  rw [onesMatrix, Matrix.of_apply]

/-- `onesMatrix ι` equals the rank-one outer product `vecMulVec (onesVec ι) (onesVec ι)`. -/
theorem onesMatrix_eq_vecMulVec :
    onesMatrix ι = Matrix.vecMulVec (onesVec ι) (onesVec ι) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- `onesMatrix ι` is positive semidefinite. -/
theorem posSemidef_onesMatrix : (onesMatrix ι).PosSemidef := by
  rw [onesMatrix_eq_vecMulVec]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (onesVec ι)

/-- The trace of `1 1ᵀ * X` equals the quadratic form `1ᵀ X 1`. -/
theorem trace_onesMatrix_mul [Fintype ι] (X : Matrix ι ι ℝ) :
    (onesMatrix ι * X).trace = dotProduct (onesVec ι) (X *ᵥ onesVec ι) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    onesMatrix_apply, onesVec_apply, one_mul, mul_one]
  exact Finset.sum_comm

/-- Adjoint identity `⟨A x, y⟩ = ⟨x, Aᵀ y⟩` for real matrices and dot products. -/
theorem dotProduct_mulVec_left [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end BasicVectors

section GraphLaplacian

variable {ι : Type*} [Fintype ι]

/-- Weighted vertex degree `d_i = ∑_j W_{ij}`. -/
@[expose] def weightedDegree (W : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, W i j

/-- Undirected weighted graph Laplacian `L = D - W`. -/
@[expose] def weightedLaplacian [DecidableEq ι] (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (weightedDegree W) - W

/-- Standing conditions for an undirected weighted graph with nonnegative weights and no
self-loops. -/
@[expose] def IsWeightedGraph (W : Matrix ι ι ℝ) : Prop :=
  W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0)

/-- The unweighted support graph of a weighted graph has edges where `0 < W i j`. -/
@[expose] def supportGraph (W : Matrix ι ι ℝ) (hW : IsWeightedGraph W) : SimpleGraph ι where
  Adj i j := 0 < W i j
  symm := ⟨fun i j hij ↦ by
    have hsym : W j i = W i j := by
      simpa [Matrix.IsSymm] using congrFun (congrFun hW.1 i) j
    rwa [hsym]⟩
  loopless := ⟨fun i hij ↦ by
    rw [hW.2.2 i] at hij
    exact lt_irrefl 0 hij⟩

/-- The weighted Laplacian of a symmetric weight matrix is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_weightedLaplacian [DecidableEq ι] {W : Matrix ι ι ℝ} (hSym : W.IsSymm) :
    (weightedLaplacian W).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, weightedLaplacian]
  exact (Matrix.isSymm_diagonal _).sub hSym

/-- Quadratic form identity `gᵀ L g = (1/2) ∑_{i, j} W_{ij} (g_i - g_j)²`. -/
theorem quadForm_weightedLaplacian [DecidableEq ι] {W : Matrix ι ι ℝ} (hSym : W.IsSymm)
    (g : ι → ℝ) :
    dotProduct g (weightedLaplacian W *ᵥ g) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (g i - g j) ^ 2 := by
  have hW : ∀ i j, W j i = W i j := fun i j ↦ by
    simpa [Matrix.IsSymm] using congrFun (congrFun hSym i) j
  have h1 : ∑ i, ∑ j, W i j * (g i - g j) ^ 2 =
      ∑ i, ∑ j, W i j * g i ^ 2 + ∑ i, ∑ j, W i j * g j ^ 2 -
        2 * ∑ i, ∑ j, W i j * g i * g j := by
    have hexp : ∀ i j, W i j * (g i - g j) ^ 2 =
        W i j * g i ^ 2 + W i j * g j ^ 2 - 2 * (W i j * g i * g j) := fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ i, ∑ j, W i j * g j ^ 2 = ∑ i, ∑ j, W i j * g i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW i j]
  have h3 : dotProduct g (weightedLaplacian W *ᵥ g) =
      ∑ i, ∑ j, W i j * g i ^ 2 - ∑ i, ∑ j, W i j * g i * g j := by
    rw [weightedLaplacian, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal, weightedDegree, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  linarith

/-- The weighted graph Laplacian of an undirected weighted graph is positive semidefinite. -/
theorem posSemidef_weightedLaplacian [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsWeightedGraph W) :
    (weightedLaplacian W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_weightedLaplacian hW.1, fun g ↦ ?_⟩
  simp only [star_trivial]
  rw [quadForm_weightedLaplacian hW.1]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hW.2.1 i j) (sq_nonneg _)

/-- The constant all-ones vector lies in the kernel of every weighted Laplacian. -/
theorem weightedLaplacian_mulVec_one [DecidableEq ι] (W : Matrix ι ι ℝ) :
    weightedLaplacian W *ᵥ onesVec ι = 0 := by
  ext i
  rw [weightedLaplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp [weightedDegree, Matrix.mulVec, dotProduct]

/-- Connected Laplacian predicate: `L` is PSD and its kernel is precisely the constant vectors. -/
@[expose] def IsConnectedLaplacian (L : Matrix ι ι ℝ) : Prop :=
  L.PosSemidef ∧ ∀ g : ι → ℝ, L *ᵥ g = 0 ↔ ∃ c : ℝ, g = fun _ ↦ c

/-- A weighted graph whose positive-weight support graph is connected has a connected
Laplacian. -/
theorem isConnectedLaplacian_of_connected [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : IsWeightedGraph W) (hconn : (supportGraph W hW).Connected) :
    IsConnectedLaplacian (weightedLaplacian W) := by
  have hL : (weightedLaplacian W).PosSemidef := posSemidef_weightedLaplacian hW
  refine ⟨hL, fun g ↦ ⟨fun hg ↦ ?_, ?_⟩⟩
  · have hq : dotProduct g (weightedLaplacian W *ᵥ g) = 0 := by simp [hg]
    rw [quadForm_weightedLaplacian hW.1] at hq
    have hsum0 : ∑ i, ∑ j, W i j * (g i - g j) ^ 2 = 0 := by linarith
    have hterm : ∀ i j, W i j * (g i - g j) ^ 2 = 0 := by
      intro i j
      have h1 : ∀ a ∈ (Finset.univ : Finset ι), 0 ≤ ∑ b, W a b * (g a - g b) ^ 2 :=
        fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hW.2.1 a b) (sq_nonneg _)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg h1).mp hsum0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg
        fun b _ ↦ mul_nonneg (hW.2.1 i b) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hadj : ∀ i j, (supportGraph W hW).Adj i j → g i = g j := by
      intro i j hij
      have h0 := hterm i j
      rcases mul_eq_zero.mp h0 with hW0 | hdiff
      · exact absurd hW0 (ne_of_gt hij)
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    have hreach : ∀ i j, (supportGraph W hW).Reachable i j → g i = g j := by
      intro i j hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨g v₀, funext fun i ↦ hreach i v₀ (hconn i v₀)⟩
  · rintro ⟨c, rfl⟩
    have : (fun _ : ι ↦ c) = c • onesVec ι := by ext; simp
    rw [this, Matrix.mulVec_smul, weightedLaplacian_mulVec_one, smul_zero]

end GraphLaplacian

section SqrtBasic

variable {ι : Type*} [Fintype ι]

local instance instNonUnitalCFCMatrixReal :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-- `CFC.sqrt L` is positive semidefinite for any matrix `L`. -/
theorem posSemidef_sqrt (L : Matrix ι ι ℝ) : (CFC.sqrt L).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (a := L))

/-- `CFC.sqrt L` is symmetric for any real matrix `L`. -/
theorem isHermitian_sqrt (L : Matrix ι ι ℝ) : (CFC.sqrt L).IsHermitian :=
  (posSemidef_sqrt L).isHermitian

/-- `(CFC.sqrt L)ᵀ = CFC.sqrt L` for any real matrix `L`. -/
theorem transpose_sqrt (L : Matrix ι ι ℝ) : (CFC.sqrt L)ᵀ = CFC.sqrt L := by
  simpa [Matrix.IsHermitian] using isHermitian_sqrt L

/-- `CFC.sqrt L * CFC.sqrt L = L` for real PSD matrices. -/
theorem sqrt_mul_sqrt_of_posSemidef {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    CFC.sqrt L * CFC.sqrt L = L := by
  simpa [transpose_sqrt L] using hL.sqrt_mul_transpose_sqrt

end SqrtBasic

section PseudoinverseAndSqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a PSD matrix `L`, `L` and `L†` annihilate the same vectors. -/
theorem covariancePseudoInverse_mulVec_eq_zero_iff {L : Matrix ι ι ℝ} (hL : L.PosSemidef)
    (v : ι → ℝ) : L.covariancePseudoInverse *ᵥ v = 0 ↔ L *ᵥ v = 0 := by
  constructor
  · intro hv
    have h1 := congrArg (fun M ↦ M *ᵥ v) (Matrix.mul_covariancePseudoInverse_mul hL)
    have hcomm := congrArg (fun M ↦ M *ᵥ v) (Matrix.commute_covariancePseudoInverse L).eq
    calc L *ᵥ v = (L * L.covariancePseudoInverse * L) *ᵥ v := h1.symm
      _ = L *ᵥ ((L.covariancePseudoInverse * L) *ᵥ v) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = L *ᵥ ((L * L.covariancePseudoInverse) *ᵥ v) := by rw [← hcomm]
      _ = L *ᵥ (L *ᵥ (L.covariancePseudoInverse *ᵥ v)) := by
            congr 1; exact (Matrix.mulVec_mulVec v L L.covariancePseudoInverse).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · intro hv
    have h1 := congrArg (fun M ↦ M *ᵥ v) (Matrix.covariancePseudoInverse_mul_self_mul L)
    have hcomm := congrArg (fun M ↦ M *ᵥ v) (Matrix.commute_covariancePseudoInverse L).eq
    calc L.covariancePseudoInverse *ᵥ v
        = (L.covariancePseudoInverse * L * L.covariancePseudoInverse) *ᵥ v := h1.symm
      _ = L.covariancePseudoInverse *ᵥ ((L * L.covariancePseudoInverse) *ᵥ v) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = L.covariancePseudoInverse *ᵥ ((L.covariancePseudoInverse * L) *ᵥ v) := by rw [hcomm]
      _ = L.covariancePseudoInverse *ᵥ (L.covariancePseudoInverse *ᵥ (L *ᵥ v)) := by
            congr 1; exact (Matrix.mulVec_mulVec v L.covariancePseudoInverse L).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- The pseudoinverse of a weighted Laplacian annihilates the all-ones vector. -/
theorem weightedLaplacian_pseudoInverse_mulVec_one {W : Matrix ι ι ℝ} (hW : IsWeightedGraph W) :
    (weightedLaplacian W).covariancePseudoInverse *ᵥ onesVec ι = 0 :=
  (covariancePseudoInverse_mulVec_eq_zero_iff (posSemidef_weightedLaplacian hW) _).mpr
    (weightedLaplacian_mulVec_one W)

/-- For a PSD matrix `L`, `CFC.sqrt L` and `CFC.sqrt L†` commute. -/
theorem commute_sqrt_sqrt_pseudoInverse {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    Commute (CFC.sqrt L) (CFC.sqrt L.covariancePseudoInverse) := by
  have hLdagger : L.covariancePseudoInverse.PosSemidef :=
    Matrix.posSemidef_covariancePseudoInverse L
  rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hL, Matrix.cfc_sqrt_eq_cfc_real_sqrt hLdagger,
    Matrix.covariancePseudoInverse_of_posSemidef hL]
  rw [← cfc_comp (R := ℝ) (g := Real.sqrt) (f := fun x : ℝ ↦ x⁻¹) L
    (hg := Real.continuous_sqrt.continuousOn) (hf := L.finite_real_spectrum.continuousOn _)]
  exact cfc_commute_cfc Real.sqrt (Real.sqrt ∘ fun x : ℝ ↦ x⁻¹) L

/-- For a PSD matrix `L`, `(CFC.sqrt L) * (CFC.sqrt L†) = L * L†`. -/
theorem sqrt_mul_sqrt_pseudoInverse {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    CFC.sqrt L * CFC.sqrt L.covariancePseudoInverse = L * L.covariancePseudoInverse := by
  have hLdagger : L.covariancePseudoInverse.PosSemidef :=
    Matrix.posSemidef_covariancePseudoInverse L
  rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hL, Matrix.cfc_sqrt_eq_cfc_real_sqrt hLdagger,
    Matrix.covariancePseudoInverse_of_posSemidef hL]
  rw [← cfc_comp (R := ℝ) (g := Real.sqrt) (f := fun x : ℝ ↦ x⁻¹) L
    (hg := Real.continuous_sqrt.continuousOn) (hf := L.finite_real_spectrum.continuousOn _)]
  rw [← cfc_mul (R := ℝ) Real.sqrt (Real.sqrt ∘ fun x : ℝ ↦ x⁻¹) L
    (L.finite_real_spectrum.continuousOn _) (L.finite_real_spectrum.continuousOn _)]
  conv_rhs => arg 1; rw [← cfc_id' ℝ L hL.isHermitian.isSelfAdjoint]
  rw [← cfc_mul (R := ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x⁻¹) L
    (L.finite_real_spectrum.continuousOn _) (L.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hL.nonneg hx
  simp only [Function.comp_apply]
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · rw [← Real.sqrt_mul hx0, mul_inv_cancel₀ hpos.ne', Real.sqrt_one]

/-- Orthogonal projection `I - L L†` onto `ker(L)`. -/
@[expose] def kernelProj (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - L * L.covariancePseudoInverse

/-- Definitional equation for `kernelProj`. -/
theorem kernelProj_def (L : Matrix ι ι ℝ) :
    kernelProj L = 1 - L * L.covariancePseudoInverse := rfl

/-- `kernelProj L` is symmetric for any matrix `L`. -/
theorem isHermitian_kernelProj (L : Matrix ι ι ℝ) : (kernelProj L).IsHermitian := by
  rw [kernelProj]
  exact Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_covariancePseudoInverse L)

/-- `kernelProj L` is idempotent for any PSD matrix `L`. -/
theorem kernelProj_mul_self {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    kernelProj L * kernelProj L = kernelProj L := by
  have hP : (L * L.covariancePseudoInverse) * (L * L.covariancePseudoInverse) =
      L * L.covariancePseudoInverse := by
    calc (L * L.covariancePseudoInverse) * (L * L.covariancePseudoInverse)
        = (L * L.covariancePseudoInverse * L) * L.covariancePseudoInverse := by
            simp [Matrix.mul_assoc]
      _ = L * L.covariancePseudoInverse := by rw [Matrix.mul_covariancePseudoInverse_mul hL]
  simp only [kernelProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
  abel

/-- `kernelProj L` is positive semidefinite for any PSD matrix `L`. -/
theorem posSemidef_kernelProj {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    (kernelProj L).PosSemidef := by
  have hsym : (kernelProj L)ᴴ = kernelProj L := isHermitian_kernelProj L
  have hsq : (kernelProj L)ᴴ * kernelProj L = kernelProj L := by
    rw [hsym, kernelProj_mul_self hL]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (kernelProj L)

/-- `L * kernelProj L = 0` for any PSD matrix `L`. -/
theorem mul_kernelProj_eq_zero {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    L * kernelProj L = 0 := by
  rw [kernelProj, Matrix.mul_sub, Matrix.mul_one]
  calc L - L * (L * L.covariancePseudoInverse)
      = L - L * (L.covariancePseudoInverse * L) := by
          rw [(Matrix.commute_covariancePseudoInverse L).eq]
    _ = L - (L * L.covariancePseudoInverse * L) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [Matrix.mul_covariancePseudoInverse_mul hL, sub_self]

/-- `L† * kernelProj L = 0` for any PSD matrix `L`. -/
theorem pseudoInverse_mul_kernelProj_eq_zero (L : Matrix ι ι ℝ) :
    L.covariancePseudoInverse * kernelProj L = 0 := by
  rw [kernelProj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.covariancePseudoInverse_mul_self_mul, sub_self]

/-- For a PSD matrix `L`, a vector orthogonal to `ker(L)` is fixed by `L * L†`. -/
theorem mul_pseudoInverse_mulVec_of_orth_ker {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {v : ι → ℝ}
    (hv : ∀ u : ι → ℝ, L *ᵥ u = 0 → dotProduct u v = 0) :
    (L * L.covariancePseudoInverse) *ᵥ v = v := by
  have hker : L *ᵥ (kernelProj L *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, mul_kernelProj_eq_zero hL, Matrix.zero_mulVec]
  have horth : dotProduct (kernelProj L *ᵥ v) v = 0 := hv _ hker
  have hnorm : dotProduct (kernelProj L *ᵥ v) (kernelProj L *ᵥ v) = 0 := by
    have hsym : (kernelProj L)ᵀ = kernelProj L := by
      simpa [Matrix.IsHermitian] using isHermitian_kernelProj L
    calc dotProduct (kernelProj L *ᵥ v) (kernelProj L *ᵥ v)
        = dotProduct v ((kernelProj L)ᵀ *ᵥ (kernelProj L *ᵥ v)) :=
            dotProduct_mulVec_left _ _ _
      _ = dotProduct v ((kernelProj L * kernelProj L) *ᵥ v) := by
            rw [hsym, Matrix.mulVec_mulVec]
      _ = dotProduct v (kernelProj L *ᵥ v) := by rw [kernelProj_mul_self hL]
      _ = dotProduct (kernelProj L *ᵥ v) v := dotProduct_comm _ _
      _ = 0 := horth
  have hzero : kernelProj L *ᵥ v = 0 := by
    ext i
    have hsum : ∑ j, (kernelProj L *ᵥ v) j ^ 2 = 0 := by
      simpa [dotProduct, sq] using hnorm
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hterm
  have hsub : v - (L * L.covariancePseudoInverse) *ᵥ v = 0 := by
    simpa [kernelProj, Matrix.sub_mulVec, Matrix.one_mulVec] using hzero
  exact (sub_eq_zero.mp hsub).symm

/-- For a connected Laplacian `L`, every mean-zero vector satisfies `L * L† *ᵥ v = v`. -/
theorem mul_pseudoInverse_mulVec_of_dotProduct_one_eq_zero {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {v : ι → ℝ} (hv : dotProduct v (onesVec ι) = 0) :
    (L * L.covariancePseudoInverse) *ᵥ v = v := by
  refine mul_pseudoInverse_mulVec_of_orth_ker hL.1 fun u hu ↦ ?_
  obtain ⟨c, rfl⟩ := (hL.2 u).mp hu
  have : (fun _ : ι ↦ c) = c • onesVec ι := by ext; simp
  rw [this, smul_dotProduct, dotProduct_comm, hv, smul_zero]

/-- For a connected Laplacian `L`, `CFC.sqrt L *ᵥ (CFC.sqrt L† *ᵥ v) = v` when `⟨v, 1⟩ = 0`. -/
theorem sqrt_mulVec_sqrt_pseudoInverse_of_dotProduct_one_eq_zero {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {v : ι → ℝ} (hv : dotProduct v (onesVec ι) = 0) :
    CFC.sqrt L *ᵥ (CFC.sqrt L.covariancePseudoInverse *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, sqrt_mul_sqrt_pseudoInverse hL.1,
    mul_pseudoInverse_mulVec_of_dotProduct_one_eq_zero hL hv]

/-- For a connected Laplacian `L`, `CFC.sqrt L† *ᵥ (CFC.sqrt L *ᵥ v) = v` when `⟨v, 1⟩ = 0`. -/
theorem sqrt_pseudoInverse_mulVec_sqrt_of_dotProduct_one_eq_zero {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {v : ι → ℝ} (hv : dotProduct v (onesVec ι) = 0) :
    CFC.sqrt L.covariancePseudoInverse *ᵥ (CFC.sqrt L *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← (commute_sqrt_sqrt_pseudoInverse hL.1).eq,
    sqrt_mul_sqrt_pseudoInverse hL.1,
    mul_pseudoInverse_mulVec_of_dotProduct_one_eq_zero hL hv]

/-- For a PSD matrix `L`, `(1 - kernelProj L) *ᵥ v` is fixed by `L * L†`. -/
theorem mul_pseudoInverse_mulVec_one_sub_kernelProj {L : Matrix ι ι ℝ} (hL : L.PosSemidef)
    (v : ι → ℝ) :
    (L * L.covariancePseudoInverse) *ᵥ ((1 - kernelProj L) *ᵥ v) = (1 - kernelProj L) *ᵥ v := by
  have h1 : (1 - kernelProj L) = L * L.covariancePseudoInverse := by simp [kernelProj]
  rw [h1, Matrix.mulVec_mulVec]
  congr 1
  calc (L * L.covariancePseudoInverse) * (L * L.covariancePseudoInverse)
      = (L * L.covariancePseudoInverse * L) * L.covariancePseudoInverse := by
          simp [Matrix.mul_assoc]
    _ = L * L.covariancePseudoInverse := by rw [Matrix.mul_covariancePseudoInverse_mul hL]

end PseudoinverseAndSqrt

section PotentialOutcomes

variable {ι : Type*}

/-- Binary treatment vector predicate: `z_i ∈ {0, 1}` for all units `i`. -/
@[expose] def IsBinaryVec (z : ι → ℝ) : Prop := ∀ i, z i = 0 ∨ z i = 1

/-- Rademacher assignment vector predicate: `x_i ∈ {-1, 1}` for all units `i`. -/
@[expose] def IsRademacherVec (x : ι → ℝ) : Prop := ∀ i, x i = -1 ∨ x i = 1

/-- Affine map `x = 2z - 1` sending `{0, 1}ⁿ` to `{-1, 1}ⁿ`. -/
@[expose] def binaryToRademacher (z : ι → ℝ) : ι → ℝ := fun i ↦ 2 * z i - 1

/-- `binaryToRademacher` maps binary vectors to Rademacher vectors. -/
theorem isRademacherVec_binaryToRademacher {z : ι → ℝ} (hz : IsBinaryVec z) :
    IsRademacherVec (binaryToRademacher z) := by
  intro i
  rcases hz i with h | h
  · left; simp [binaryToRademacher, h]
  · right; simp [binaryToRademacher, h]; norm_num

/-- Generalized `(η, K)`-homophily: `gᵀ K g ≤ η` (Section 2.1, Remark 2; Appendix C.1, Remark 6). -/
@[expose] def IsKernelHomophilous [Fintype ι] (K : Matrix ι ι ℝ) (η : ℝ) (g : ι → ℝ) : Prop :=
  dotProduct g (K *ᵥ g) ≤ η

/-- `η`-homophily with respect to a graph Laplacian `L`: `gᵀ L g ≤ η`
(Definition `m-homophily`). -/
@[expose] def IsHomophilous [Fintype ι] (L : Matrix ι ι ℝ) (η : ℝ) (g : ι → ℝ) : Prop :=
  IsKernelHomophilous L η g

/-- Generalized `(γ, K)`-interference: `s(z)ᵀ K† s(z) ≤ γ` for all binary assignments `z`. -/
@[expose] def IsKernelInterferent [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (γ : ℝ)
    (s : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ z : ι → ℝ, IsBinaryVec z → dotProduct (s z) (K.covariancePseudoInverse *ᵥ s z) ≤ γ

/-- `γ`-interference with respect to a graph Laplacian `L`: `s(z)ᵀ L† s(z) ≤ γ` for all
`z ∈ {0, 1}ⁿ` (Definition `gamma-interference`). -/
@[expose] def IsInterferent [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (γ : ℝ)
    (s : (ι → ℝ) → ι → ℝ) : Prop :=
  IsKernelInterferent L γ s

/-- Potential outcomes model `Y_i(z) = α_i + φ_i z_i + s_i(z)` (`potential_outcome_model`). -/
@[expose] def potentialOutcome (α φ : ι → ℝ) (s : (ι → ℝ) → ι → ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ α i + φ i * z i + s z i

/-- Global Average Treatment Effect (GATE) `τ = (1/n) ⟨1, Y(1) - Y(0)⟩` (Definition `def:gate`). -/
@[expose] def gate [Fintype ι] (α φ : ι → ℝ) (s : (ι → ℝ) → ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) *
    dotProduct (onesVec ι) (potentialOutcome α φ s (onesVec ι) - potentialOutcome α φ s 0)

/-- When interference vanishes at all-treated and all-control (`s(0) = s(1) = 0`),
`gate α φ s = (1/n) ⟨1, φ⟩`. -/
theorem gate_eq_mean_phi [Fintype ι] (α φ : ι → ℝ) (s : (ι → ℝ) → ι → ℝ)
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) :
    gate α φ s = (1 / (Fintype.card ι : ℝ)) * dotProduct (onesVec ι) φ := by
  simp only [gate, dotProduct, onesVec_apply, potentialOutcome, Pi.sub_apply, Pi.zero_apply,
    hs0, hs1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Weight vector `z / (pn) - (1 - z) / ((1 - p)n)` for the vanilla Horvitz--Thompson estimator. -/
@[expose] def horvitzThompsonWeights [Fintype ι] (p : ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ z i / (p * (Fintype.card ι : ℝ)) - (1 - z i) / ((1 - p) * (Fintype.card ι : ℝ))

/-- Vanilla Horvitz--Thompson GATE estimator `τ̂ = ⟨Y, z / (pn) - (1 - z) / ((1 - p)n)⟩`. -/
@[expose] def horvitzThompsonEst [Fintype ι] (p : ℝ) (z Y : ι → ℝ) : ℝ :=
  dotProduct Y (horvitzThompsonWeights p z)

/-- Weight vector `z / n₁ - (1 - z) / n₀` for the Difference-in-Means estimator. -/
@[expose] def diffInMeansWeights (n₁ n₀ : ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ z i / n₁ - (1 - z i) / n₀

/-- Difference-in-Means GATE estimator `τ̂_DiM = ⟨Y, z / n₁ - (1 - z) / n₀⟩`. -/
@[expose] def diffInMeansEst [Fintype ι] (n₁ n₀ : ℝ) (z Y : ι → ℝ) : ℝ :=
  dotProduct Y (diffInMeansWeights n₁ n₀ z)

/-- Exact Horvitz--Thompson estimation error decomposition in terms of the centered Rademacher
vector `x - μ`, where `x = 2z - 1`, `μ = (2p - 1) 1`, `β₁ = 1 / (2np(1-p))`, and
`β₂ = 1 / (2np)`. -/
theorem horvitzThompson_error_eq [Fintype ι] {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hn : (Fintype.card ι : ℝ) ≠ 0) (α φ : ι → ℝ) (s : (ι → ℝ) → ι → ℝ)
    {z : ι → ℝ} (hz : IsBinaryVec z) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let x : ι → ℝ := binaryToRademacher z
    let μ : ι → ℝ := fun _ ↦ 2 * p - 1
    let β₁ : ℝ := 1 / (2 * n * p * (1 - p))
    let β₂ : ℝ := 1 / (2 * n * p)
    horvitzThompsonEst p z (potentialOutcome α φ s z) - (1 / n) * dotProduct (onesVec ι) φ =
      dotProduct (α + s z) (β₁ • (x - μ)) + dotProduct φ (β₂ • (x - μ)) := by
  intro n x μ β₁ β₂
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hnd : n = (Fintype.card ι : ℝ) := rfl
  simp only [horvitzThompsonEst, horvitzThompsonWeights, potentialOutcome, dotProduct,
    onesVec_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [x, μ, β₁, β₂, binaryToRademacher, hnd]
  rcases hz i with h | h
  · rw [h]
    field_simp [hp0, h1p, hn]
    ring
  · rw [h]
    field_simp [hp0, h1p, hn]
    ring

/-- Exact Difference-in-Means estimation error decomposition in terms of `x - μ`, where
`x = 2z - 1`, `μ = ((n₁ - n₀)/n) 1`, `β₁ = n / (2 n₁ n₀)`, and `β₂ = 1 / (2 n₁)`. -/
theorem diffInMeans_error_eq [Fintype ι] {n₁ n₀ : ℝ} (hn₁ : n₁ ≠ 0) (hn₀ : n₀ ≠ 0)
    (hsum : n₁ + n₀ = (Fintype.card ι : ℝ)) (hn : (Fintype.card ι : ℝ) ≠ 0)
    (α φ : ι → ℝ) (s : (ι → ℝ) → ι → ℝ) {z : ι → ℝ} (hz : IsBinaryVec z) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let x : ι → ℝ := binaryToRademacher z
    let μ : ι → ℝ := fun _ ↦ (n₁ - n₀) / n
    let β₁ : ℝ := n / (2 * n₁ * n₀)
    let β₂ : ℝ := 1 / (2 * n₁)
    diffInMeansEst n₁ n₀ z (potentialOutcome α φ s z) - (1 / n) * dotProduct (onesVec ι) φ =
      dotProduct (α + s z) (β₁ • (x - μ)) + dotProduct φ (β₂ • (x - μ)) := by
  intro n x μ β₁ β₂
  have hnd : n = (Fintype.card ι : ℝ) := rfl
  simp only [diffInMeansEst, diffInMeansWeights, potentialOutcome, dotProduct,
    onesVec_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [x, μ, β₁, β₂, binaryToRademacher, hnd]
  rw [← hsum] at hn ⊢
  rcases hz i with h | h
  · rw [h]
    field_simp [hn₁, hn₀, hn]
    ring
  · rw [h]
    field_simp [hn₁, hn₀, hn]
    ring

end PotentialOutcomes

section SchattenAndOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unified Schatten `q`-norm (`1 ≤ q ≤ ∞`) of a real square matrix, defined directly via
`TauCeti.UnitarilyInvariantSeminorm.schatten`. -/
@[expose] def matrixSchattenNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix ι ι ℝ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) q
    A.toEuclideanLin

/-- The matrix Schatten `q`-norm is always nonnegative. -/
theorem matrixSchattenNorm_nonneg (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix ι ι ℝ) :
    0 ≤ matrixSchattenNorm q A :=
  apply_nonneg _ _

/-- The matrix Schatten `q`-norm of zero is zero. -/
@[simp]
theorem matrixSchattenNorm_zero (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    matrixSchattenNorm q (0 : Matrix ι ι ℝ) = 0 := by
  simp [matrixSchattenNorm]

/-- Positive homogeneity of the matrix Schatten `q`-norm. -/
theorem matrixSchattenNorm_smul (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : ℝ) (A : Matrix ι ι ℝ) :
    matrixSchattenNorm q (c • A) = |c| * matrixSchattenNorm q A := by
  simpa [matrixSchattenNorm, Real.norm_eq_abs] using
    map_smul_eq_mul (TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) q) c A.toEuclideanLin

/-- Triangle inequality for the matrix Schatten `q`-norm. -/
theorem matrixSchattenNorm_add_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (A B : Matrix ι ι ℝ) :
    matrixSchattenNorm q (A + B) ≤ matrixSchattenNorm q A + matrixSchattenNorm q B := by
  simpa [matrixSchattenNorm] using
    map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) q) A.toEuclideanLin B.toEuclideanLin

/-- The matrix Schatten `q`-norm vanishes iff the matrix is zero. -/
@[simp]
theorem matrixSchattenNorm_eq_zero_iff (q : ℝ≥0∞) [Fact (1 ≤ q)] {A : Matrix ι ι ℝ} :
    matrixSchattenNorm q A = 0 ↔ A = 0 := by
  rw [matrixSchattenNorm, TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrArg WithLp.ofLp
      (LinearMap.congr_fun h (EuclideanSpace.single j 1))) i
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hij
  · rintro rfl
    simp

/-- For finite `q`, `matrixSchattenNorm q A` agrees with `Matrix.schattenNorm q.toReal A`. -/
theorem matrixSchattenNorm_eq_schattenNorm {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (A : Matrix ι ι ℝ) :
    matrixSchattenNorm q A = Matrix.schattenNorm q.toReal A :=
  (Matrix.schattenNorm_eq_tauCeti_schatten hq A).symm

/-- For `q = ∞`, `matrixSchattenNorm ⊤ A` is the Euclidean operator norm `‖A.toEuclideanCLM‖`. -/
theorem matrixSchattenNorm_top_eq_opNorm (A : Matrix ι ι ℝ) :
    matrixSchattenNorm ⊤ A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  rw [matrixSchattenNorm, TauCeti.UnitarilyInvariantSeminorm.schatten_top,
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  congr 1

/-- For PSD `A`, `matrixSchattenNorm 1 A = A.trace`. -/
theorem matrixSchattenNorm_one_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    matrixSchattenNorm 1 A = A.trace := by
  rw [matrixSchattenNorm_eq_schattenNorm ENNReal.one_ne_top, ENNReal.toReal_one,
    Matrix.schattenNorm_one]
  simp_rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hA]
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
    (fun i ↦ hA.isHermitian.eigenvalues i)
    (fun k ↦ hA.isHermitian.eigenvalues₀ k)
    fun i ↦ rfl).symm

/-- For symmetric `A`, `matrixSchattenNorm 2 A ^ 2 = (A * A).trace`. -/
theorem matrixSchattenNorm_two_sq_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    matrixSchattenNorm 2 A ^ 2 = (A * A).trace := by
  rw [matrixSchattenNorm_eq_schattenNorm (q := 2) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  simp [hsym]

/-- For symmetric `A`, `matrixSchattenNorm 2 A = √((A * A).trace)`. -/
theorem matrixSchattenNorm_two_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    matrixSchattenNorm 2 A = Real.sqrt (A * A).trace := by
  rw [← matrixSchattenNorm_two_sq_of_isHermitian hA,
    Real.sqrt_sq (matrixSchattenNorm_nonneg 2 A)]

/-- For PSD `A` and finite `q ≥ 1`, `matrixSchattenNorm q A = (∑ i, λ_i(A)^q)^(1/q)`. -/
theorem matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    matrixSchattenNorm q A =
      (∑ i : ι, (hA.isHermitian.eigenvalues i) ^ q.toReal) ^ (1 / q.toReal) := by
  rw [matrixSchattenNorm_eq_schattenNorm hq, Matrix.schattenNorm_def]
  congr 1
  simp_rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hA]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
    (fun i ↦ (hA.isHermitian.eigenvalues i) ^ q.toReal)
    (fun k ↦ (hA.isHermitian.eigenvalues₀ k) ^ q.toReal)
    fun i ↦ rfl).symm

/-- For PSD `A` on a nonempty index type, `matrixSchattenNorm ⊤ A` equals the largest eigenvalue
`hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem matrixSchattenNorm_top_of_posSemidef [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    matrixSchattenNorm ⊤ A = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [matrixSchattenNorm_top_eq_opNorm]
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = A.toEuclideanLin.singularValues (0 : ℕ) := by
    change ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ =
      A.toEuclideanLin.singularValues (0 : ℕ)
    exact A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
  rw [h1]
  exact Matrix.singularValues_toEuclideanLin_of_posSemidef hA ⟨0, Fintype.card_pos⟩

/-- For the identity matrix `1 : Matrix ι ι ℝ` and finite `q ≥ 1`,
`matrixSchattenNorm q 1 = (Fintype.card ι : ℝ) ^ (1 / q.toReal)`. -/
theorem matrixSchattenNorm_one_matrix {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) :
    matrixSchattenNorm q (1 : Matrix ι ι ℝ) = (Fintype.card ι : ℝ) ^ (1 / q.toReal) := by
  rw [matrixSchattenNorm_of_posSemidef_eq_sum_eigenvalues hq Matrix.PosSemidef.one]
  have heig : ∀ i : ι, (Matrix.PosSemidef.one (n := ι) (R := ℝ)).isHermitian.eigenvalues i = 1 := by
    intro i
    have hmem :=
      (Matrix.PosSemidef.one (n := ι) (R := ℝ)).isHermitian.eigenvalues_mem_spectrum_real i
    have hspec : spectrum ℝ (1 : Matrix ι ι ℝ) ⊆ {1} := by
      intro x hx
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hunit : IsUnit ((algebraMap ℝ (Matrix ι ι ℝ) x) - 1) := by
        have hsub : (algebraMap ℝ (Matrix ι ι ℝ) x) - 1 = algebraMap ℝ (Matrix ι ι ℝ) (x - 1) := by
          simp
        rw [hsub]
        exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℝ (Matrix ι ι ℝ))
      exact hx hunit
    exact Set.mem_singleton_iff.mp (hspec hmem)
  simp [heig]

/-- For the identity matrix on a nonempty index set, `matrixSchattenNorm ⊤ 1 = 1`. -/
theorem matrixSchattenNorm_top_one_matrix [Nonempty ι] :
    matrixSchattenNorm ⊤ (1 : Matrix ι ι ℝ) = 1 := by
  rw [matrixSchattenNorm_top_eq_opNorm]
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ _ := by
    ext x i
    simp
  rw [h1, ContinuousLinearMap.norm_id]

/-- Loewner monotonicity of Schatten `q`-norms on PSD matrices: `0 ≤ A ≤ B → ‖A‖_q ≤ ‖B‖_q`. -/
theorem matrixSchattenNorm_le_of_le (q : ℝ≥0∞) [Fact (1 ≤ q)] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    matrixSchattenNorm q A ≤ matrixSchattenNorm q B := by
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      RCLike.re ⟪A.toEuclideanLin x, x⟫ ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫ := by
    intro x
    have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
    have hnn := hdiff.dotProduct_mulVec_nonneg x.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    have hEq : ∀ M : Matrix ι ι ℝ, RCLike.re ⟪M.toEuclideanLin x, x⟫ =
        dotProduct x.ofLp (M *ᵥ x.ofLp) := fun M ↦ by
      simp [RCLike.re_to_real, PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]
    rw [hEq A, hEq B]
    exact hnn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  have hmono : ∀ k : Fin (Fintype.card ι),
      A.toEuclideanLin.singularValues k ≤ B.toEuclideanLin.singularValues k := by
    intro k
    rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hA,
      Matrix.singularValues_toEuclideanLin_of_posSemidef hB]
    have hsymA : A.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    have hsymB : B.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    simpa [Matrix.IsHermitian.eigenvalues₀] using
      hsymA.eigenvalue_mono hsymB hdim hquad k
  by_cases hq : q = ⊤
  · subst hq
    rcases isEmpty_or_nonempty ι with hempty | hne
    · have hA0 : A = 0 := Subsingleton.elim _ _
      have hB0 : B = 0 := Subsingleton.elim _ _
      simp [hA0, hB0]
    · rw [matrixSchattenNorm_top_of_posSemidef hA, matrixSchattenNorm_top_of_posSemidef hB]
      have h0 := hmono ⟨0, Fintype.card_pos⟩
      rwa [Matrix.singularValues_toEuclideanLin_of_posSemidef hA,
        Matrix.singularValues_toEuclideanLin_of_posSemidef hB] at h0
  · rw [matrixSchattenNorm_eq_schattenNorm hq, matrixSchattenNorm_eq_schattenNorm hq,
      Matrix.schattenNorm_def, Matrix.schattenNorm_def]
    have hq0 : 0 < q.toReal :=
      ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hq
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg _) _)
      (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg _)
        (hmono k) hq0.le)
      (by positivity)

/-- Quadratic form upper bound by the operator norm (`matrixSchattenNorm ⊤`). -/
theorem dotProduct_mulVec_le_opNorm (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct v (M *ᵥ v) ≤ matrixSchattenNorm ⊤ M * dotProduct v v := by
  rw [matrixSchattenNorm_top_eq_opNorm]
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h1 : dotProduct v (M *ᵥ v) = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M x⟫ := by
    simp [x, PiLp.inner_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      dotProduct, mul_comm]
  have h2 : dotProduct v v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  rw [h1, h2]
  calc ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M x⟫
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖ ^ 2 := by ring

end SchattenAndOrder

section TraceOrder

variable {ι : Type*} [Fintype ι]

/-- For PSD matrices `A, B, C` with `B ≤ C` in the Loewner order, `Tr(A B) ≤ Tr(A C)`. -/
theorem trace_mul_le_trace_mul_of_le {A B C : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hBC : B ≤ C) : (A * B).trace ≤ (A * C).trace := by
  classical
  have hdiff : (C - B).PosSemidef := Matrix.le_iff.mp hBC
  have hnn : 0 ≤ (A * (C - B)).trace := hA.trace_mul_nonneg hdiff
  rw [Matrix.mul_sub, Matrix.trace_sub] at hnn
  linarith

end TraceOrder

section DesignCovariance

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Covariance matrix `Cov(x)` of a random vector `x : Ω → ι → ℝ`, defined directly via
`TauCeti.covMatrix`. -/
@[expose] def designCovMatrix (P : Measure Ω) (x : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x ω))

/-- Uncentered second-moment matrix `𝔼[x xᵀ]` of a random vector `x : Ω → ι → ℝ`. -/
@[expose] def secondMomentMatrix (P : Measure Ω) (x : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, x ω i * x ω j ∂P

/-- Coordinatewise entry formula for `designCovMatrix`. -/
theorem designCovMatrix_apply [Finite ι] {P : Measure Ω} {x : Ω → ι → ℝ}
    (hx : AEMeasurable (fun ω ↦ WithLp.toLp 2 (x ω)) P) (i j : ι) :
    designCovMatrix P x i j = cov[fun ω ↦ x ω i, fun ω ↦ x ω j; P] := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [designCovMatrix, TauCeti.covMatrix_apply]
  have hpi : Measurable (fun v : EuclideanSpace ℝ ι ↦ v i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hpj : Measurable (fun v : EuclideanSpace ℝ ι ↦ v j) :=
    (EuclideanSpace.proj j).continuous.measurable
  simp only [covariance, integral_map hx hpi.aestronglyMeasurable,
    integral_map hx hpj.aestronglyMeasurable]
  rw [integral_map hx]
  exact ((hpi.sub_const _).mul (hpj.sub_const _)).aestronglyMeasurable

/-- `designCovMatrix P x` is positive semidefinite for any square-integrable random vector `x`. -/
theorem posSemidef_designCovMatrix [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P] {x : Ω → ι → ℝ}
    (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) :
    (designCovMatrix P x).PosSemidef := by
  have hmap : MemLp id 2 (P.map fun ω ↦ WithLp.toLp 2 (x ω)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hx.aestronglyMeasurable.aemeasurable).2 hx
  exact TauCeti.posSemidef_covMatrix _ hmap

/-- Expected centered quadratic form `𝔼[(x - μ)ᵀ B (x - μ)] = Tr(B Cov(x))`. -/
theorem integral_quadForm_centered_eq_trace_designCovMatrix [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ι → ℝ}
    (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) (B : Matrix ι ι ℝ) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    ∫ ω, dotProduct (x ω - μ) (B *ᵥ (x ω - μ)) ∂P = (B * designCovMatrix P x).trace := by
  classical
  intro μ
  have hcoord : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦ by
    simpa [EuclideanSpace.coe_proj] using
      hx.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hmean : ∀ i, (∫ ω', WithLp.toLp 2 (x ω') ∂P) i = μ i := fun i ↦
    eval_integral_piLp (q := 2) (fun j ↦ (hcoord j).integrable one_le_two) i
  have htau := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hx B
  rw [designCovMatrix, ← htau]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    PiLp.sub_apply, hmean, dotProduct, Matrix.mulVec, Pi.sub_apply]

/-- Expected uncentered quadratic form `𝔼[xᵀ B x] = Tr(B 𝔼[x xᵀ])`. -/
theorem integral_quadForm_eq_trace_secondMomentMatrix [Fintype ι] {P : Measure Ω}
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (B : Matrix ι ι ℝ) :
    ∫ ω, dotProduct (x ω) (B *ᵥ x ω) ∂P = (B * secondMomentMatrix P x).trace := by
  have hint : ∀ i j, Integrable (fun ω ↦ B i j * (x ω i * x ω j)) P :=
    fun i j ↦ ((hx i).integrable_mul (hx j)).const_mul _
  have hpt : ∀ ω, dotProduct (x ω) (B *ᵥ x ω) = ∑ i, ∑ j, B i j * (x ω i * x ω j) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMomentMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- `secondMomentMatrix P x` is positive semidefinite for square-integrable `x`. -/
theorem posSemidef_secondMomentMatrix [Finite ι] {P : Measure Ω} {x : Ω → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    (secondMomentMatrix P x).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp only [secondMomentMatrix, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  · simp only [star_trivial]
    have hEq : dotProduct v (secondMomentMatrix P x *ᵥ v) =
        ∫ ω, (dotProduct v (x ω)) ^ 2 ∂P := by
      have hint : ∀ i j, Integrable (fun ω ↦ v i * v j * (x ω i * x ω j)) P :=
        fun i j ↦ ((hx i).integrable_mul (hx j)).const_mul _
      have hsq : ∀ ω, (dotProduct v (x ω)) ^ 2 = ∑ i, ∑ j, v i * v j * (x ω i * x ω j) := by
        intro ω
        simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hsq]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      simp only [dotProduct, Matrix.mulVec, secondMomentMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      ring
    rw [hEq]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Identity `Cov(x) = 𝔼[x xᵀ] - μ μᵀ`. -/
theorem designCovMatrix_eq_secondMomentMatrix_sub_outer [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    designCovMatrix P x = secondMomentMatrix P x - Matrix.vecMulVec μ μ := by
  intro μ
  have hcoord : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦ by
    simpa [EuclideanSpace.coe_proj] using
      hx.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  ext i j
  rw [designCovMatrix_apply hx.aestronglyMeasurable.aemeasurable,
    covariance_eq_sub (hcoord i) (hcoord j)]
  simp [secondMomentMatrix, Matrix.vecMulVec_apply, μ]

/-- When `x` is centered (`𝔼[x_i] = 0`), `Cov(x) = 𝔼[x xᵀ]`. -/
theorem designCovMatrix_eq_secondMomentMatrix_of_mean_zero [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (hmean : ∀ i, ∫ ω, x ω i ∂P = 0) :
    designCovMatrix P x = secondMomentMatrix P x := by
  rw [designCovMatrix_eq_secondMomentMatrix_sub_outer hx]
  ext i j
  simp [Matrix.vecMulVec_apply, hmean]

/-- `Cov(x) ≤ 𝔼[x xᵀ]` in the Loewner order. -/
theorem designCovMatrix_le_secondMomentMatrix [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) :
    designCovMatrix P x ≤ secondMomentMatrix P x := by
  rw [Matrix.le_iff, designCovMatrix_eq_secondMomentMatrix_sub_outer hx, sub_sub_cancel]
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (fun i ↦ ∫ ω, x ω i ∂P)

end DesignCovariance

end Papers.arxiv_2601_17145

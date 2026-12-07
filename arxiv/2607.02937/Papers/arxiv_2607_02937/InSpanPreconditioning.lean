module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirpasha Hedayat, Laura Balzano, Karthik
   Duraisamy, "In-context learning from self-generated trajectories for adaptive model
   reduction", arXiv:2607.02937 (v3), https://arxiv.org/abs/2607.02937. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_02937.SnapshotAndISVD

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Subspace-Preserving Spectral Preconditioning by In-Span Learning

This module formalizes the subspace-preserving in-span incremental singular value decomposition
(iSVD) update, its rank-one Cauchy singular-value interlacing inequalities, the multi-step
in-span reduced covariance recursion, directional energy reinforcement and suppression thresholds,
and the local rank-competition ratio quantifying how spectral preconditioning amplifies
out-of-span residual absorption, using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.02937».reducedCovariance`,
  `Papers.«arxiv-2607.02937».inSpanReducedCov`: pre-update diagonal reduced covariance `C = Σ²`
  and post-update rank-one perturbed reduced covariance `C⁺ = γ_in² Σ² + a aᵀ`.
* `Papers.«arxiv-2607.02937».isInSpanCoreSVD`, `Papers.«arxiv-2607.02937».inSpanUpdateU`,
  `Papers.«arxiv-2607.02937».inSpanUpdatePhi`, `Papers.«arxiv-2607.02937».inSpanUpdateSigma`,
  `Papers.«arxiv-2607.02937».IsInSpanISVDUpdate`: canonical ordered thin SVD of the reduced core
  matrix `K_in = [γ_in Σ | a]`, updated orthonormal basis `Φ⁺ = Φ U`, updated singular spectrum
  `σ⁺`, subspace preservation `span(Φ⁺) = span(Φ)`, and the rank-one Cauchy interlacing bounds
  `γ_in σ_i ≤ σ_i⁺` and `σ_{i+1}⁺ ≤ γ_in σ_i`.
* `Papers.«arxiv-2607.02937».multiStepReducedCov`: multi-step reduced covariance recursion
  `C_{s+1} = γ_in² C_s + a_{s+1} a_{s+1}ᵀ`, closed-form weighted sum expansion, positive
  semidefiniteness, and ambient second-moment lift `Φ C_s Φᵀ`.
* `Papers.«arxiv-2607.02937».directionalEnergy`,
  `Papers.«arxiv-2607.02937».postDirectionalEnergy`,
  `Papers.«arxiv-2607.02937».IsDirectionReinforced`,
  `Papers.«arxiv-2607.02937».IsDirectionSuppressed`: pre- and post-update directional energies,
  exact energy-change identity `E_ξ⁺ - E_ξ = (ξᵀ a)² - (1 - γ_in²) E_ξ`, general threshold
  equivalences, and coordinate basis specializations.
* `Papers.«arxiv-2607.02937».corrCompMatrix`, `Papers.«arxiv-2607.02937».weakestModeEnergy`,
  `Papers.«arxiv-2607.02937».rankCompetitionRatio`: in-plane correction competition matrix
  `C_corr = γ_out² Σ_pre² + α αᵀ`, smallest eigenvalue `λ_min(C_corr)`, and local rank-competition
  ratio `η = ρ² / λ_min(C_corr)`, together with residual-norm invariance under orthogonal basis
  rotations and amplification of `η` under weakest-mode suppression.

## Source correspondence

This module corresponds to `draft.tex` (`arXiv:2607.02937v3`):
* Eqs. `\label{eq:inspan_covariance_update_results}`,
  `\label{eq:inspan_subspace_preservation_results}`, `\label{eq:inspan_snapshot}`, Theorem 3
  (`\label{thm:inspan_update}`), and Eqs. `\label{eq:inspan_update_result}`–
  `\label{eq:inspan_interlacing}`: `reducedCovariance`, `inSpanReducedCov`, `isInSpanCoreSVD`,
  `inSpanUpdateU`, `inSpanUpdatePhi`, `inSpanUpdateSigma`, `IsInSpanISVDUpdate`,
  `isInSpanISVDUpdate_canonical`, `IsInSpanISVDUpdate.isOrthonormalCols`,
  `IsInSpanISVDUpdate.range_mulVecLin_eq`, `IsInSpanISVDUpdate.le_sigmaPlus`,
  `IsInSpanISVDUpdate.sigmaPlus_succ_le`, `IsInSpanISVDUpdate.interlacing`,
  `inSpan_subspace_preserving_preconditioning`.
* Eqs. `\label{eq:spiral_covariance_results}` and `\label{eq:inspan_covariance_after_s}`:
  `multiStepReducedCov`, `multiStepReducedCov_snoc`, `multiStepReducedCov_eq_sum`,
  `posSemidef_multiStepReducedCov`, `ambient_multiStepReducedCov_eq`,
  `multiStepInSpanBasisSigma`, `multiStepInSpanBasisSigma_eq_initial_frame`.
* Definition 4 (`\label{def:directional_reinforcement}`) and
  Eqs. `\label{eq:directional_energies}`–`\label{eq:coordinate_reinforcement_threshold}`:
  `directionalEnergy`, `postDirectionalEnergy`, `IsDirectionReinforced`, `IsDirectionSuppressed`,
  `postDirectionalEnergy_sub_directionalEnergy`, `isDirectionReinforced_iff_lt_abs`,
  `isDirectionSuppressed_iff_abs_lt`, `directionalEnergy_single`,
  `postDirectionalEnergy_single_sub`, `isDirectionReinforced_single_iff`,
  `isDirectionSuppressed_single_iff`.
* Section 2.3 and Appendix B.2 local rank-competition diagnostic (`C_corr`, `λ_min(C_corr)`, `η`):
  `corrCompMatrix`, `weakestModeEnergy`, `rankCompetitionRatio`,
  `orthoResidualNorm_mul_orthogonal`, `rankCompetitionRatio_le_of_orthoRot`,
  `rankCompetitionRatio_lt_of_orthoRot`.
-/

public section

namespace Papers.arxiv_2607_02937

open scoped Matrix

/-! ### 1. In-Span Reduced Covariance and Subspace-Preserving Spectral Update -/

section InSpanUpdate

/-- Pre-update diagonal reduced covariance matrix `C := diag(σ_1², …, σ_r²)`. -/
def reducedCovariance {r : ℕ} (σ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i ↦ σ i ^ 2

theorem reducedCovariance_def {r : ℕ} (σ : Fin r → ℝ) :
    reducedCovariance σ = Matrix.diagonal fun i ↦ σ i ^ 2 := by rfl

@[simp, grind =]
theorem reducedCovariance_apply {r : ℕ} (σ : Fin r → ℝ) (i j : Fin r) :
    reducedCovariance σ i j = if i = j then σ i ^ 2 else 0 := by
  rw [reducedCovariance_def, Matrix.diagonal_apply]

/-- The diagonal reduced covariance `C = Σ²` is positive semidefinite. -/
theorem posSemidef_reducedCovariance {r : ℕ} (σ : Fin r → ℝ) :
    (reducedCovariance σ).PosSemidef := by
  rw [reducedCovariance_def]
  exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sq_nonneg (σ i)

/-- The diagonal reduced covariance `C = Σ²` is Hermitian (symmetric). -/
theorem isHermitian_reducedCovariance {r : ℕ} (σ : Fin r → ℝ) :
    (reducedCovariance σ).IsHermitian :=
  (posSemidef_reducedCovariance σ).isHermitian

/-- Post-update reduced covariance `C⁺ := γ_in² Σ² + a aᵀ` after an in-span snapshot `y = Φ a`
with forgetting factor `γ_in`. -/
def inSpanReducedCov {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  γIn ^ 2 • reducedCovariance σ + Matrix.vecMulVec a a

theorem inSpanReducedCov_def {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    inSpanReducedCov σ γIn a = γIn ^ 2 • reducedCovariance σ + Matrix.vecMulVec a a := by rfl

@[simp, grind =]
theorem inSpanReducedCov_apply {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) (i j : Fin r) :
    inSpanReducedCov σ γIn a i j =
      (if i = j then γIn ^ 2 * σ i ^ 2 else 0) + a i * a j := by
  simp only [inSpanReducedCov_def, Matrix.add_apply, Matrix.smul_apply, reducedCovariance_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero]

/-- The reduced core matrix `K_in = [γ_in Σ | a]` factors `inSpanReducedCov`:
`K_in * K_inᵀ = γ_in² Σ² + a aᵀ`. -/
theorem isvdReducedCoreCov_eq_inSpanReducedCov {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin r → ℝ) :
    isvdReducedCoreMatrix σ γIn a * (isvdReducedCoreMatrix σ γIn a)ᵀ =
      inSpanReducedCov σ γIn a := by
  rw [isvdReducedCoreCov_eq, inSpanReducedCov_def, reducedCovariance_def]

/-- For an in-span snapshot `y = Φ a` with orthonormal basis `Φ`, the `(r + 1) × (r + 1)` core
covariance `K Kᵀ` is block-diagonal with top-left block `inSpanReducedCov σ γIn a` and zero final
row and column. -/
theorem isvdCoreCov_inSpan_eq {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    isvdCoreCov σ γIn (projCoeff Phi (Phi *ᵥ a)) (orthoResidualNorm Phi (Phi *ᵥ a)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (inSpanReducedCov σ γIn a) 0 0 0) := by
  rw [projCoeff_mulVec hPhi, orthoResidualNorm_mulVec hPhi, isvdCoreCov_zero,
    isvdReducedCoreCov_eq_inSpanReducedCov]

/-- Ambient second-moment identity for `inSpanReducedCov`:
`Φ C⁺ Φᵀ = γ_in² (Φ Σ² Φᵀ) + (Φ a)(Φ a)ᵀ`. -/
theorem ambient_inSpanReducedCov_eq {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    Phi * inSpanReducedCov σ γIn a * Phiᵀ =
      γIn ^ 2 • (Phi * reducedCovariance σ * Phiᵀ) + Matrix.vecMulVec (Phi *ᵥ a) (Phi *ᵥ a) := by
  rw [← isvdReducedCoreCov_eq_inSpanReducedCov, isvd_inSpan_ambient_second_moment_eq,
    reducedCovariance_def]

/-- The updated reduced covariance `C⁺ = γ_in² Σ² + a aᵀ` is positive semidefinite. -/
theorem posSemidef_inSpanReducedCov {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    (inSpanReducedCov σ γIn a).PosSemidef := by
  rw [← isvdReducedCoreCov_eq_inSpanReducedCov,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (isvdReducedCoreMatrix σ γIn a)

/-- The updated reduced covariance `C⁺ = γ_in² Σ² + a aᵀ` is Hermitian. -/
theorem isHermitian_inSpanReducedCov {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    (inSpanReducedCov σ γIn a).IsHermitian :=
  (posSemidef_inSpanReducedCov σ γIn a).isHermitian

private lemma posSemidef_vecMulVec_self {r : ℕ} (a : Fin r → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  have h := posSemidef_inSpanReducedCov (fun _ : Fin r ↦ 0) 0 a
  simpa [inSpanReducedCov_def] using h

private lemma rank_vecMulVec_self_le_one {r : ℕ} (a : Fin r → ℝ) :
    (Matrix.vecMulVec a a).rank ≤ 1 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.replicateCol (Fin 1) a, (Matrix.replicateCol (Fin 1) a)ᵀ, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Canonical ordered thin SVD of the `r × (r + 1)` reduced core matrix `K_in = [γ_in Σ | a]`. -/
noncomputable def isInSpanCoreSVD {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    Matrix.CompactSVD r (r + 1) r :=
  (Matrix.canonicalThinSVD (isvdReducedCoreMatrix σ γIn a)).castRank
    (min_eq_left (Nat.le_succ r))

theorem isInSpanCoreSVD_def {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    isInSpanCoreSVD σ γIn a =
      (Matrix.canonicalThinSVD (isvdReducedCoreMatrix σ γIn a)).castRank
        (min_eq_left (Nat.le_succ r)) := by rfl

/-- Canonical `r × r` orthogonal rotation matrix `U` extracted from the left singular vectors of
`K_in = [γ_in Σ | a]`. -/
noncomputable def inSpanUpdateU {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (isInSpanCoreSVD σ γIn a).U

theorem inSpanUpdateU_def {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    inSpanUpdateU σ γIn a = (isInSpanCoreSVD σ γIn a).U := by rfl

/-- Canonical in-span updated basis `Φ⁺ := Φ U`. -/
noncomputable def inSpanUpdatePhi {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (γIn : ℝ) (a : Fin r → ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  Phi * inSpanUpdateU σ γIn a

theorem inSpanUpdatePhi_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (γIn : ℝ) (a : Fin r → ℝ) :
    inSpanUpdatePhi Phi σ γIn a = Phi * inSpanUpdateU σ γIn a := by rfl

@[simp, grind =]
theorem inSpanUpdatePhi_apply {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (γIn : ℝ) (a : Fin r → ℝ) (i : Fin N) (j : Fin r) :
    inSpanUpdatePhi Phi σ γIn a i j = ∑ k : Fin r, Phi i k * inSpanUpdateU σ γIn a k j := by
  rw [inSpanUpdatePhi_def, Matrix.mul_apply]

/-- Canonical in-span updated singular values `σ⁺` extracted from `K_in = [γ_in Σ | a]`. -/
noncomputable def inSpanUpdateSigma {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    Fin r → ℝ :=
  (isInSpanCoreSVD σ γIn a).s

theorem inSpanUpdateSigma_def {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    inSpanUpdateSigma σ γIn a = (isInSpanCoreSVD σ γIn a).s := by rfl

@[simp, grind =]
theorem inSpanUpdateSigma_apply {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) (i : Fin r) :
    inSpanUpdateSigma σ γIn a i = (isInSpanCoreSVD σ γIn a).s i := by rfl

/-- `isInSpanCoreSVD σ γIn a` is a valid compact SVD of `isvdReducedCoreMatrix σ γIn a`. -/
theorem isCompactSVD_isInSpanCoreSVD {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    (isInSpanCoreSVD σ γIn a).IsCompactSVD (isvdReducedCoreMatrix σ γIn a) := by
  rw [isInSpanCoreSVD_def]
  exact (Matrix.isOrderedThinSVD_canonicalThinSVD
    (isvdReducedCoreMatrix σ γIn a)).1.castRank (min_eq_left (Nat.le_succ r))

/-- The canonical left singular matrix `inSpanUpdateU σ γIn a` is orthogonal (`U ∈ O(r)`). -/
theorem inSpanUpdateU_mem_orthogonalGroup {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    inSpanUpdateU σ γIn a ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', ← Matrix.isOrthonormalCols_iff, inSpanUpdateU_def]
  exact (isCompactSVD_isInSpanCoreSVD σ γIn a).1

/-- The canonical updated singular values `inSpanUpdateSigma σ γIn a` are nonnegative. -/
theorem inSpanUpdateSigma_nonneg {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) (i : Fin r) :
    0 ≤ inSpanUpdateSigma σ γIn a i :=
  (isCompactSVD_isInSpanCoreSVD σ γIn a).2.2.1 i

/-- The canonical updated singular values `inSpanUpdateSigma σ γIn a` are nonincreasing. -/
theorem inSpanUpdateSigma_antitone {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    Antitone (inSpanUpdateSigma σ γIn a) := by
  intro i j hij
  have hanti := (Matrix.isOrderedThinSVD_canonicalThinSVD (isvdReducedCoreMatrix σ γIn a)).2
  rw [inSpanUpdateSigma_def, isInSpanCoreSVD_def, Matrix.CompactSVD.castRank_s]
  exact hanti (show Fin.cast (min_eq_left (Nat.le_succ r)).symm i ≤
    Fin.cast (min_eq_left (Nat.le_succ r)).symm j from hij)

/-- The canonical in-span rotation `U` and singular spectrum `σ⁺` diagonalize
`inSpanReducedCov`: `U diag((σ⁺)²) Uᵀ = γ_in² Σ² + a aᵀ`. -/
theorem inSpanUpdateU_cov_eq {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    inSpanUpdateU σ γIn a * reducedCovariance (inSpanUpdateSigma σ γIn a) *
        (inSpanUpdateU σ γIn a)ᵀ =
      inSpanReducedCov σ γIn a := by
  rcases isCompactSVD_isInSpanCoreSVD σ γIn a with ⟨_, hV, _, hA⟩
  have hVV : (isInSpanCoreSVD σ γIn a).Vᵀ * (isInSpanCoreSVD σ γIn a).V = 1 :=
    Matrix.isOrthonormalCols_iff.mp hV
  rw [← isvdReducedCoreCov_eq_inSpanReducedCov, hA, Matrix.CompactSVD.eval_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, inSpanUpdateU_def, inSpanUpdateSigma_def, reducedCovariance_def]
  exact (calc
    ((isInSpanCoreSVD σ γIn a).U * Matrix.diagonal (isInSpanCoreSVD σ γIn a).s *
          (isInSpanCoreSVD σ γIn a).Vᵀ) *
        ((isInSpanCoreSVD σ γIn a).V * (Matrix.diagonal (isInSpanCoreSVD σ γIn a).s *
          (isInSpanCoreSVD σ γIn a).Uᵀ))
        = (isInSpanCoreSVD σ γIn a).U * Matrix.diagonal (isInSpanCoreSVD σ γIn a).s *
            ((isInSpanCoreSVD σ γIn a).Vᵀ * (isInSpanCoreSVD σ γIn a).V) *
            Matrix.diagonal (isInSpanCoreSVD σ γIn a).s * (isInSpanCoreSVD σ γIn a).Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = (isInSpanCoreSVD σ γIn a).U *
          (Matrix.diagonal (isInSpanCoreSVD σ γIn a).s *
            Matrix.diagonal (isInSpanCoreSVD σ γIn a).s) *
          (isInSpanCoreSVD σ γIn a).Uᵀ := by
          rw [hVV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (isInSpanCoreSVD σ γIn a).U *
          Matrix.diagonal (fun i ↦ (isInSpanCoreSVD σ γIn a).s i ^ 2) *
          (isInSpanCoreSVD σ γIn a).Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          exact (sq _).symm).symm

/-- Every singular value of the `(r + 1) × (r + 1)` zero-residual core matrix
`K = [[γ_in Σ, a], [0ᵀ, 0]]` equals the corresponding singular value of `K_in = [γ_in Σ | a]`. -/
theorem singularValue_isvdCoreMatrix_zero_eq {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ)
    (k : ℕ) :
    (isvdCoreMatrix σ γIn a 0).singularValue k =
      (isvdReducedCoreMatrix σ γIn a).singularValue k := by
  let P : Matrix (Fin (r + 1)) (Fin r) ℝ := Matrix.of fun i j ↦ if i = j.castSucc then 1 else 0
  have hP : P.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Matrix.one_apply]
    rw [Finset.sum_eq_single i.castSucc]
    · simp [Fin.castSucc_inj]
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hmul : P * isvdReducedCoreMatrix σ γIn a = isvdCoreMatrix σ γIn a 0 := by
    ext i j
    induction i using Fin.lastCases with
    | last =>
      have hlast : ∀ x : Fin r, Fin.last r ≠ x.castSucc := fun x h ↦
        (Fin.castSucc_lt_last x).ne h.symm
      induction j using Fin.lastCases with
      | last => simp [P, Matrix.mul_apply, hlast]
      | cast j => simp [P, Matrix.mul_apply, hlast]
    | cast i =>
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · induction j using Fin.lastCases with
        | last => simp [P]
        | cast j => simp [P]
      · intro x _ hxi
        simp [P, Fin.castSucc_inj, Ne.symm hxi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  rw [← hmul, hP.singularValue_mul_left]

/-- Predicate characterizing any valid subspace-preserving in-span iSVD update `(Φ⁺, σ⁺)` of
`(Φ, σ)` for reduced coordinate `a` and nonnegative forgetting factor `γ_in`. -/
def IsInSpanISVDUpdate {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (a : Fin r → ℝ) (γIn : ℝ) (PhiPlus : Matrix (Fin N) (Fin r) ℝ) (σPlus : Fin r → ℝ) :
    Prop :=
  0 ≤ γIn ∧ (∀ i, 0 ≤ σPlus i) ∧ Antitone σPlus ∧
    ∃ U ∈ Matrix.orthogonalGroup (Fin r) ℝ,
      PhiPlus = Phi * U ∧
      U * Matrix.diagonal (fun i ↦ σPlus i ^ 2) * Uᵀ = inSpanReducedCov σ γIn a

theorem isInSpanISVDUpdate_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (a : Fin r → ℝ) (γIn : ℝ) (PhiPlus : Matrix (Fin N) (Fin r) ℝ) (σPlus : Fin r → ℝ) :
    IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus ↔
      0 ≤ γIn ∧ (∀ i, 0 ≤ σPlus i) ∧ Antitone σPlus ∧
        ∃ U ∈ Matrix.orthogonalGroup (Fin r) ℝ,
          PhiPlus = Phi * U ∧
          U * Matrix.diagonal (fun i ↦ σPlus i ^ 2) * Uᵀ = inSpanReducedCov σ γIn a :=
  Iff.rfl

@[simp, grind =]
theorem isInSpanISVDUpdate_iff {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (a : Fin r → ℝ) (γIn : ℝ) (PhiPlus : Matrix (Fin N) (Fin r) ℝ) (σPlus : Fin r → ℝ) :
    IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus ↔
      0 ≤ γIn ∧ (∀ i, 0 ≤ σPlus i) ∧ Antitone σPlus ∧
        ∃ U ∈ Matrix.orthogonalGroup (Fin r) ℝ,
          PhiPlus = Phi * U ∧
          U * Matrix.diagonal (fun i ↦ σPlus i ^ 2) * Uᵀ = inSpanReducedCov σ γIn a :=
  Iff.rfl

/-- For `0 ≤ γIn`, the canonical reduced-core SVD update `(inSpanUpdatePhi, inSpanUpdateSigma)`
satisfies `IsInSpanISVDUpdate`. -/
theorem isInSpanISVDUpdate_canonical {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) (a : Fin r → ℝ) {γIn : ℝ} (hγ : 0 ≤ γIn) :
    IsInSpanISVDUpdate Phi σ a γIn (inSpanUpdatePhi Phi σ γIn a)
      (inSpanUpdateSigma σ γIn a) := by
  refine ⟨hγ, inSpanUpdateSigma_nonneg σ γIn a, inSpanUpdateSigma_antitone σ γIn a,
    inSpanUpdateU σ γIn a, inSpanUpdateU_mem_orthogonalGroup σ γIn a,
    inSpanUpdatePhi_def Phi σ γIn a, ?_⟩
  rw [← reducedCovariance_def]
  exact inSpanUpdateU_cov_eq σ γIn a

/-- Any valid in-span iSVD update preserves column orthonormality (`(Φ⁺)ᵀ Φ⁺ = I`). -/
theorem IsInSpanISVDUpdate.isOrthonormalCols {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ a : Fin r → ℝ} {γIn : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ} {σPlus : Fin r → ℝ}
    (hPhi : Phi.IsOrthonormalCols) (hUpd : IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus) :
    PhiPlus.IsOrthonormalCols := by
  rcases hUpd with ⟨_, _, _, U, hU, rfl, _⟩
  exact hPhi.mul (Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU))

/-- The canonical in-span basis update `inSpanUpdatePhi` preserves column orthonormality. -/
theorem isOrthonormalCols_inSpanUpdatePhi {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    (inSpanUpdatePhi Phi σ γIn a).IsOrthonormalCols := by
  rw [inSpanUpdatePhi_def]
  exact hPhi.mul (Matrix.isOrthonormalCols_iff.mpr
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp (inSpanUpdateU_mem_orthogonalGroup σ γIn a)))

private lemma range_mulVecLin_orthoRot {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    LinearMap.range (Phi * U).mulVecLin = LinearMap.range Phi.mulVecLin := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨U *ᵥ x, Matrix.mulVec_mulVec x Phi U⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Uᵀ *ᵥ x, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one]

/-- Any valid in-span iSVD update preserves the column subspace: `span(Φ⁺) = span(Φ)`. -/
theorem IsInSpanISVDUpdate.range_mulVecLin_eq {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ a : Fin r → ℝ} {γIn : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ} {σPlus : Fin r → ℝ}
    (hUpd : IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus) :
    LinearMap.range PhiPlus.mulVecLin = LinearMap.range Phi.mulVecLin := by
  rcases hUpd with ⟨_, _, _, U, hU, rfl, _⟩
  exact range_mulVecLin_orthoRot Phi hU

/-- The canonical in-span basis update preserves the column subspace:
`span(inSpanUpdatePhi Φ σ γ_in a) = span(Φ)`. -/
theorem range_mulVecLin_inSpanUpdatePhi {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ) :
    LinearMap.range (inSpanUpdatePhi Phi σ γIn a).mulVecLin = LinearMap.range Phi.mulVecLin :=
  range_mulVecLin_orthoRot Phi (inSpanUpdateU_mem_orthogonalGroup σ γIn a)

/-- Any valid in-span iSVD update realizes the ambient second-moment recursion
`Φ⁺ (Σ⁺)² (Φ⁺)ᵀ = γ_in² (Φ Σ² Φᵀ) + (Φ a)(Φ a)ᵀ`. -/
theorem IsInSpanISVDUpdate.ambient_second_moment_eq {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ a : Fin r → ℝ} {γIn : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ} {σPlus : Fin r → ℝ}
    (hUpd : IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus) :
    PhiPlus * reducedCovariance σPlus * PhiPlusᵀ =
      γIn ^ 2 • (Phi * reducedCovariance σ * Phiᵀ) + Matrix.vecMulVec (Phi *ᵥ a) (Phi *ᵥ a) := by
  rcases hUpd with ⟨_, _, _, U, _, rfl, hCov⟩
  calc
    (Phi * U) * reducedCovariance σPlus * (Phi * U)ᵀ
        = Phi * (U * Matrix.diagonal (fun i ↦ σPlus i ^ 2) * Uᵀ) * Phiᵀ := by
          rw [reducedCovariance_def, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = Phi * inSpanReducedCov σ γIn a * Phiᵀ := by rw [hCov]
    _ = γIn ^ 2 • (Phi * reducedCovariance σ * Phiᵀ) +
          Matrix.vecMulVec (Phi *ᵥ a) (Phi *ᵥ a) :=
          ambient_inSpanReducedCov_eq Phi σ γIn a

private lemma eigenvalues₀_congr_eq {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma eigenvalues₀_diagonal_antitone {r : ℕ} {d : Fin r → ℝ} (hd : Antitone d)
    (hD : (Matrix.diagonal d).IsHermitian) (k : Fin (Fintype.card (Fin r))) :
    hD.eigenvalues₀ k = d (Fin.cast (Fintype.card_fin r) k) := by
  have hmono : Monotone (fun i ↦ -d i) := fun i j hij ↦ neg_le_neg (hd hij)
  have hneg_eq : -Matrix.diagonal d = Matrix.diagonal fun i : Fin r ↦ (-d i : ℝ) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hNegD : (Matrix.diagonal fun i : Fin r ↦ (-d i : ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have h1 := hD.eigenvaluesInc_neg k
  rw [hD.eigenvaluesInc_rev_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvaluesInc_congr hneg_eq hD.neg hNegD,
    hNegD.eigenvaluesInc_diagonal hmono k] at h1
  linarith

private lemma eigenvalues₀_unitary_conj {r : ℕ} {A V : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (hV : Vᴴ * V = 1) (k : Fin (Fintype.card (Fin r))) :
    (Matrix.isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ k = hA.eigenvalues₀ k := by
  rw [← (Matrix.isHermitian_conjTranspose_mul_mul V hA).eigenvaluesInc_rev_eq_eigenvalues₀,
    hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hV k.rev,
    hA.eigenvaluesInc_rev_eq_eigenvalues₀]

private lemma eigenvalues₀_scaled_reducedCovariance {r : ℕ} {σ : Fin r → ℝ} {γIn : ℝ}
    (hγ : 0 ≤ γIn) (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hA : (γIn ^ 2 • reducedCovariance σ).IsHermitian) (k : Fin (Fintype.card (Fin r))) :
    hA.eigenvalues₀ k = (γIn * σ (Fin.cast (Fintype.card_fin r) k)) ^ 2 := by
  let d₀ : Fin r → ℝ := fun i ↦ (γIn * σ i) ^ 2
  have hd₀_anti : Antitone d₀ := by
    intro i j hij
    have h1 : 0 ≤ γIn * σ j := mul_nonneg hγ (hσ_nonneg j)
    have h2 : γIn * σ j ≤ γIn * σ i := mul_le_mul_of_nonneg_left (hσ_anti hij) hγ
    exact pow_le_pow_left₀ h1 h2 2
  have hdiag : γIn ^ 2 • reducedCovariance σ = Matrix.diagonal d₀ := by
    ext i j
    simp only [Matrix.smul_apply, reducedCovariance_apply, Matrix.diagonal_apply, smul_eq_mul, d₀]
    split_ifs <;> ring
  rw [eigenvalues₀_congr_eq hdiag hA (Matrix.isHermitian_diagonal d₀),
    eigenvalues₀_diagonal_antitone hd₀_anti (Matrix.isHermitian_diagonal d₀) k]

private lemma eigenvalues₀_inSpanReducedCov_eq_sq {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ a : Fin r → ℝ} {γIn : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ} {σPlus : Fin r → ℝ}
    (hUpd : IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus)
    (hC : (inSpanReducedCov σ γIn a).IsHermitian) (k : Fin (Fintype.card (Fin r))) :
    hC.eigenvalues₀ k = σPlus (Fin.cast (Fintype.card_fin r) k) ^ 2 := by
  rcases hUpd with ⟨_, hσPlus_nonneg, hσPlus_anti, U, hU, _, hCov⟩
  let dPlus : Fin r → ℝ := fun i ↦ σPlus i ^ 2
  have hdPlus_anti : Antitone dPlus := fun i j hij ↦
    pow_le_pow_left₀ (hσPlus_nonneg j) (hσPlus_anti hij) 2
  have hV : (Uᵀ)ᴴ * Uᵀ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  have hconj : (Uᵀ)ᴴ * Matrix.diagonal dPlus * Uᵀ = inSpanReducedCov σ γIn a := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hCov
  have hD : (Matrix.diagonal dPlus).IsHermitian := Matrix.isHermitian_diagonal dPlus
  rw [eigenvalues₀_congr_eq hconj.symm hC (Matrix.isHermitian_conjTranspose_mul_mul Uᵀ hD),
    eigenvalues₀_unitary_conj hD hV k,
    eigenvalues₀_diagonal_antitone hdPlus_anti hD k]

/-- Lower rank-one Cauchy interlacing bound: for any valid in-span iSVD update, each updated
singular value satisfies `γ_in * σ_i ≤ σ_i⁺`. -/
theorem IsInSpanISVDUpdate.le_sigmaPlus {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ a : Fin r → ℝ} {γIn : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ} {σPlus : Fin r → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hUpd : IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus) (i : Fin r) :
    γIn * σ i ≤ σPlus i := by
  have hγ : 0 ≤ γIn := hUpd.1
  have hσPlus_nonneg : 0 ≤ σPlus i := hUpd.2.1 i
  have hA : (γIn ^ 2 • reducedCovariance σ).IsHermitian :=
    ((posSemidef_reducedCovariance σ).smul (sq_nonneg γIn)).isHermitian
  have hB_psd : (Matrix.vecMulVec a a).PosSemidef := posSemidef_vecMulVec_self a
  have hB : (Matrix.vecMulVec a a).IsHermitian := hB_psd.isHermitian
  let i' : Fin (Fintype.card (Fin r)) := Fin.cast (Fintype.card_fin r).symm i
  have hcard_pos : 0 < Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact Nat.zero_lt_of_lt i.2
  let j' : Fin (Fintype.card (Fin r)) :=
    ⟨Fintype.card (Fin r) - 1, Nat.sub_lt hcard_pos Nat.one_pos⟩
  have hk : (i' : ℕ) + Fintype.card (Fin r) ≤ (i' : ℕ) + (j' : ℕ) + 1 := by
    simp only [j']
    omega
  have hle := hA.le_eigenvalues₀_add hB hk
  have hB_nonneg : 0 ≤ hB.eigenvalues₀ j' := hB_psd.eigenvalues₀_nonneg j'
  have hA_eq := eigenvalues₀_scaled_reducedCovariance hγ hσ_nonneg hσ_anti hA i'
  have hC_eq := eigenvalues₀_inSpanReducedCov_eq_sq hUpd
    (isHermitian_inSpanReducedCov σ γIn a) i'
  have hC_congr := eigenvalues₀_congr_eq (inSpanReducedCov_def σ γIn a)
    (isHermitian_inSpanReducedCov σ γIn a) (hA.add hB)
  rw [← hC_congr] at hle
  have hcast : Fin.cast (Fintype.card_fin r) i' = i := rfl
  rw [hcast] at hA_eq hC_eq
  have hsq : (γIn * σ i) ^ 2 ≤ σPlus i ^ 2 := by linarith
  have hlhs_nonneg : 0 ≤ γIn * σ i := mul_nonneg hγ (hσ_nonneg i)
  nlinarith

/-- Upper rank-one Cauchy interlacing bound: for any valid in-span iSVD update and `i + 1 < r`,
`σ_{i+1}⁺ ≤ γ_in * σ_i`. -/
theorem IsInSpanISVDUpdate.sigmaPlus_succ_le {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ a : Fin r → ℝ} {γIn : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ} {σPlus : Fin r → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hUpd : IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus) (i : Fin r) (hi : i.1 + 1 < r) :
    σPlus ⟨i.1 + 1, hi⟩ ≤ γIn * σ i := by
  have hγ : 0 ≤ γIn := hUpd.1
  have hσPlus_nonneg : 0 ≤ σPlus ⟨i.1 + 1, hi⟩ := hUpd.2.1 ⟨i.1 + 1, hi⟩
  have hA : (γIn ^ 2 • reducedCovariance σ).IsHermitian :=
    ((posSemidef_reducedCovariance σ).smul (sq_nonneg γIn)).isHermitian
  have hC : (inSpanReducedCov σ γIn a).IsHermitian := isHermitian_inSpanReducedCov σ γIn a
  have hsub : inSpanReducedCov σ γIn a - γIn ^ 2 • reducedCovariance σ = Matrix.vecMulVec a a := by
    rw [inSpanReducedCov_def, add_sub_cancel_left]
  have hrank : (inSpanReducedCov σ γIn a - γIn ^ 2 • reducedCovariance σ).rank ≤ 1 := by
    rw [hsub]
    exact rank_vecMulVec_self_le_one a
  let i' : Fin (Fintype.card (Fin r)) := Fin.cast (Fintype.card_fin r).symm i
  let k' : Fin (Fintype.card (Fin r)) := Fin.cast (Fintype.card_fin r).symm ⟨i.1 + 1, hi⟩
  have hk : (i' : ℕ) + 1 ≤ (k' : ℕ) := by simp [i', k']
  have hle := hC.eigenvalues₀_le_of_rank_sub_le hA hrank hk
  have hA_eq := eigenvalues₀_scaled_reducedCovariance hγ hσ_nonneg hσ_anti hA i'
  have hC_eq := eigenvalues₀_inSpanReducedCov_eq_sq hUpd hC k'
  have hcast_i : Fin.cast (Fintype.card_fin r) i' = i := rfl
  have hcast_k : Fin.cast (Fintype.card_fin r) k' = ⟨i.1 + 1, hi⟩ := rfl
  rw [hcast_i] at hA_eq
  rw [hcast_k] at hC_eq
  have hsq : σPlus ⟨i.1 + 1, hi⟩ ^ 2 ≤ (γIn * σ i) ^ 2 := by linarith
  have hrhs_nonneg : 0 ≤ γIn * σ i := mul_nonneg hγ (hσ_nonneg i)
  nlinarith

/-- Complete rank-one singular-value interlacing chain for any valid in-span iSVD update:
`γ_in σ_i ≤ σ_i⁺` for all `i` and `σ_{i+1}⁺ ≤ γ_in σ_i` for all `i + 1 < r`. -/
theorem IsInSpanISVDUpdate.interlacing {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    {σ a : Fin r → ℝ} {γIn : ℝ} {PhiPlus : Matrix (Fin N) (Fin r) ℝ} {σPlus : Fin r → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hUpd : IsInSpanISVDUpdate Phi σ a γIn PhiPlus σPlus) :
    (∀ i : Fin r, γIn * σ i ≤ σPlus i) ∧
      (∀ (i : Fin r) (hi : i.1 + 1 < r), σPlus ⟨i.1 + 1, hi⟩ ≤ γIn * σ i) :=
  ⟨hUpd.le_sigmaPlus hσ_nonneg hσ_anti, hUpd.sigmaPlus_succ_le hσ_nonneg hσ_anti⟩

/-- Canonical lower interlacing inequality `γ_in * σ_i ≤ inSpanUpdateSigma σ γ_in a i`. -/
theorem le_inSpanUpdateSigma {r : ℕ} {σ : Fin r → ℝ} {γIn : ℝ} (hγ : 0 ≤ γIn)
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ) (a : Fin r → ℝ) (i : Fin r) :
    γIn * σ i ≤ inSpanUpdateSigma σ γIn a i :=
  (isInSpanISVDUpdate_canonical (1 : Matrix (Fin r) (Fin r) ℝ) σ a hγ).le_sigmaPlus
    hσ_nonneg hσ_anti i

/-- Canonical upper interlacing inequality
`inSpanUpdateSigma σ γ_in a ⟨i + 1, hi⟩ ≤ γ_in * σ_i`. -/
theorem inSpanUpdateSigma_succ_le {r : ℕ} {σ : Fin r → ℝ} {γIn : ℝ} (hγ : 0 ≤ γIn)
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ) (a : Fin r → ℝ)
    (i : Fin r) (hi : i.1 + 1 < r) :
    inSpanUpdateSigma σ γIn a ⟨i.1 + 1, hi⟩ ≤ γIn * σ i :=
    (isInSpanISVDUpdate_canonical (1 : Matrix (Fin r) (Fin r) ℝ) σ a hγ).sigmaPlus_succ_le
    hσ_nonneg hσ_anti i hi

/-- Subspace-preserving spectral preconditioning by an in-span iSVD update: for any orthonormal
basis `Φ`, nonnegative nonincreasing singular spectrum `σ`, forgetting factor `0 ≤ γ_in`, and
reduced coordinate vector `a`, the in-span snapshot `Φ *ᵥ a` updates `(Φ, σ)` via an orthogonal
rotation `U ∈ O(r)` diagonalizing `γ_in² Σ² + a aᵀ`, preserves `span(Φ⁺) = span(Φ)` and column
orthonormality, and satisfies the rank-one Cauchy singular-value interlacing bounds. -/
theorem inSpan_subspace_preserving_preconditioning {N r : ℕ}
    {Phi : Matrix (Fin N) (Fin r) ℝ} {σ : Fin r → ℝ} {γIn : ℝ}
    (hPhi : Phi.IsOrthonormalCols) (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hγ : 0 ≤ γIn) (a : Fin r → ℝ) :
    let U := inSpanUpdateU σ γIn a
    let PhiPlus := inSpanUpdatePhi Phi σ γIn a
    let σPlus := inSpanUpdateSigma σ γIn a
    IsInSpanSnapshot Phi (Phi *ᵥ a) ∧
      U ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      (PhiPlus = Phi * U ∧ PhiPlus.IsOrthonormalCols) ∧
      U * reducedCovariance σPlus * Uᵀ = inSpanReducedCov σ γIn a ∧
      LinearMap.range PhiPlus.mulVecLin = LinearMap.range Phi.mulVecLin ∧
      ((∀ i, 0 ≤ σPlus i) ∧ Antitone σPlus) ∧
      ((∀ i : Fin r, γIn * σ i ≤ σPlus i) ∧
        (∀ (i : Fin r) (hi : i.1 + 1 < r), σPlus ⟨i.1 + 1, hi⟩ ≤ γIn * σ i)) := by
  have hUpd := isInSpanISVDUpdate_canonical Phi σ a hγ
  exact ⟨isInSpanSnapshot_mulVec hPhi a, inSpanUpdateU_mem_orthogonalGroup σ γIn a,
    ⟨inSpanUpdatePhi_def Phi σ γIn a, hUpd.isOrthonormalCols hPhi⟩,
    inSpanUpdateU_cov_eq σ γIn a, hUpd.range_mulVecLin_eq,
    ⟨inSpanUpdateSigma_nonneg σ γIn a, inSpanUpdateSigma_antitone σ γIn a⟩,
    hUpd.interlacing hσ_nonneg hσ_anti⟩

end InSpanUpdate

/-! ### 2. Multi-Step In-Span Reduced Covariance Recursion -/

section MultiStepCovariance

/-- Reduced covariance matrix `C_s` in the initial basis after `s` consecutive in-span updates
starting from initial singular spectrum `σ₀` with forgetting factor `γ_in`. -/
def multiStepReducedCov {r : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ) :
    {s : ℕ} → (Fin s → Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ
  | 0, _ => reducedCovariance σ₀
  | s + 1, a =>
      γIn ^ 2 • multiStepReducedCov σ₀ γIn (Fin.init a) +
        Matrix.vecMulVec (a (Fin.last s)) (a (Fin.last s))

theorem multiStepReducedCov_zero_def {r : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin 0 → Fin r → ℝ) :
    multiStepReducedCov σ₀ γIn a = reducedCovariance σ₀ := by rfl

@[simp, grind =]
theorem multiStepReducedCov_zero {r : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ) (a : Fin 0 → Fin r → ℝ) :
    multiStepReducedCov σ₀ γIn a = reducedCovariance σ₀ := by rfl

theorem multiStepReducedCov_succ_def {r s : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin (s + 1) → Fin r → ℝ) :
    multiStepReducedCov σ₀ γIn a =
      γIn ^ 2 • multiStepReducedCov σ₀ γIn (Fin.init a) +
        Matrix.vecMulVec (a (Fin.last s)) (a (Fin.last s)) := by rfl

/-- Step recursion `C_{s+1} = γ_in² C_s + aNew aNewᵀ` when appending a new reduced coordinate
vector `aNew`. -/
@[simp, grind =]
theorem multiStepReducedCov_snoc {r s : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin s → Fin r → ℝ) (aNew : Fin r → ℝ) :
    multiStepReducedCov σ₀ γIn (Fin.snoc a aNew) =
      γIn ^ 2 • multiStepReducedCov σ₀ γIn a + Matrix.vecMulVec aNew aNew := by
  rw [multiStepReducedCov_succ_def, Fin.init_snoc, Fin.snoc_last]

/-- After a single in-span step `s = 1`, `multiStepReducedCov` coincides with `inSpanReducedCov`. -/
theorem multiStepReducedCov_one {r : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ) (a : Fin 1 → Fin r → ℝ) :
    multiStepReducedCov σ₀ γIn a = inSpanReducedCov σ₀ γIn (a 0) := by
  rw [multiStepReducedCov_succ_def, multiStepReducedCov_zero, Fin.last_zero, inSpanReducedCov_def]

/-- Decomposition of `multiStepReducedCov` into the discounted initial covariance plus the
exponentially weighted second moment of the reduced coordinate stream. -/
theorem multiStepReducedCov_eq_add_weightedSecondMoment {r s : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin s → Fin r → ℝ) :
    multiStepReducedCov σ₀ γIn a =
      γIn ^ (2 * s) • reducedCovariance σ₀ + weightedSecondMoment γIn a := by
  induction s with
  | zero =>
    have hw : weightedSecondMoment γIn a = 0 := by
      rw [weightedSecondMoment_eq_sum]
      simp
    simp [hw]
  | succ s ih =>
    conv_lhs => rw [← Fin.snoc_init_self a]
    conv_rhs => rw [← Fin.snoc_init_self a]
    rw [multiStepReducedCov_snoc, weightedSecondMoment_snoc, ih (Fin.init a), smul_add, smul_smul,
      ← pow_add, add_assoc]
    congr 3
    ring

/-- Closed-form sum expansion for the multi-step reduced covariance:
`C_s = γ_in^{2s} Σ_0² + ∑_{j=0}^{s-1} γ_in^{2(s-1-j)} a_j a_jᵀ`. -/
theorem multiStepReducedCov_eq_sum {r s : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin s → Fin r → ℝ) :
    multiStepReducedCov σ₀ γIn a =
      γIn ^ (2 * s) • reducedCovariance σ₀ +
        ∑ j : Fin s, γIn ^ (2 * (s - 1 - j.1)) • Matrix.vecMulVec (a j) (a j) := by
  rw [multiStepReducedCov_eq_add_weightedSecondMoment, weightedSecondMoment_eq_sum]

/-- At every step `s`, the multi-step reduced covariance `C_s` is positive semidefinite. -/
theorem posSemidef_multiStepReducedCov {r s : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin s → Fin r → ℝ) :
    (multiStepReducedCov σ₀ γIn a).PosSemidef := by
  rw [multiStepReducedCov_eq_add_weightedSecondMoment]
  have hpow : 0 ≤ γIn ^ (2 * s) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg γIn) s
  exact ((posSemidef_reducedCovariance σ₀).smul hpow).add (posSemidef_weightedSecondMoment γIn a)

/-- At every step `s`, the multi-step reduced covariance `C_s` is Hermitian. -/
theorem isHermitian_multiStepReducedCov {r s : ℕ} (σ₀ : Fin r → ℝ) (γIn : ℝ)
    (a : Fin s → Fin r → ℝ) :
    (multiStepReducedCov σ₀ γIn a).IsHermitian :=
  (posSemidef_multiStepReducedCov σ₀ γIn a).isHermitian

/-- Ambient lift of the multi-step reduced covariance onto `ℝ^N`:
`Φ C_s Φᵀ = γ_in^{2s} (Φ Σ_0² Φᵀ) + ∑_{j=0}^{s-1} γ_in^{2(s-1-j)} (Φ a_j)(Φ a_j)ᵀ`. -/
theorem ambient_multiStepReducedCov_eq {N r s : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ₀ : Fin r → ℝ) (γIn : ℝ) (a : Fin s → Fin r → ℝ) :
    Phi * multiStepReducedCov σ₀ γIn a * Phiᵀ =
      γIn ^ (2 * s) • (Phi * reducedCovariance σ₀ * Phiᵀ) +
        ∑ j : Fin s, γIn ^ (2 * (s - 1 - j.1)) •
          Matrix.vecMulVec (Phi *ᵥ a j) (Phi *ᵥ a j) := by
  rw [multiStepReducedCov_eq_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

/-- Frame-transport invariance across rotated bases: if `Φ = Φ_0 U` (`U ∈ O(r)`) represents
reduced covariance `C = U Σ² Uᵀ` in the initial `Φ_0` frame, then any single-step in-span update
of `(Φ, σ)` driven by `Uᵀ a` (the `Φ`-coordinates of `Φ_0 a`) yields `Φ⁺ = Φ_0 U⁺` (`U⁺ ∈ O(r)`)
representing `γ_in² C + a aᵀ` in the `Φ_0` frame. -/
theorem IsInSpanISVDUpdate.step_in_initial_frame {N r : ℕ}
    {Phi₀ Phi PhiPlus : Matrix (Fin N) (Fin r) ℝ}
    {U : Matrix (Fin r) (Fin r) ℝ} {C : Matrix (Fin r) (Fin r) ℝ} {σ σPlus a : Fin r → ℝ}
    {γIn : ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hPhi : Phi = Phi₀ * U)
    (hC : U * reducedCovariance σ * Uᵀ = C)
    (hUpd : IsInSpanISVDUpdate Phi σ (Uᵀ *ᵥ a) γIn PhiPlus σPlus) :
    ∃ UPlus ∈ Matrix.orthogonalGroup (Fin r) ℝ,
      PhiPlus = Phi₀ * UPlus ∧
      UPlus * reducedCovariance σPlus * UPlusᵀ = γIn ^ 2 • C + Matrix.vecMulVec a a := by
  rcases hUpd with ⟨_, _, _, W, hW, rfl, hWCov⟩
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  refine ⟨U * W, Submonoid.mul_mem _ hU hW, by rw [hPhi, Matrix.mul_assoc], ?_⟩
  calc
    (U * W) * reducedCovariance σPlus * (U * W)ᵀ
        = U * (W * Matrix.diagonal (fun i ↦ σPlus i ^ 2) * Wᵀ) * Uᵀ := by
          rw [reducedCovariance_def, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = U * inSpanReducedCov σ γIn (Uᵀ *ᵥ a) * Uᵀ := by rw [hWCov]
    _ = γIn ^ 2 • (U * reducedCovariance σ * Uᵀ) +
          U * Matrix.vecMulVec (Uᵀ *ᵥ a) (Uᵀ *ᵥ a) * Uᵀ := by
          rw [inSpanReducedCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.smul_mul]
    _ = γIn ^ 2 • C + Matrix.vecMulVec a a := by
          rw [hC, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
            Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]

/-- Sequential `s`-step rotating-frame in-span update `(Φ_s, σ_s)` driven by ambient snapshots
`Φ₀ *ᵥ (a j)` (`j : Fin s`), re-projecting each snapshot onto the current rotated basis. -/
noncomputable def multiStepInSpanBasisSigma {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    (σ₀ : Fin r → ℝ) (γIn : ℝ) :
    {s : ℕ} → (Fin s → Fin r → ℝ) → Matrix (Fin N) (Fin r) ℝ × (Fin r → ℝ)
  | 0, _ => (Phi₀, σ₀)
  | s + 1, a =>
      let prev := multiStepInSpanBasisSigma Phi₀ σ₀ γIn (Fin.init a)
      let aCurr := projCoeff prev.1 (Phi₀ *ᵥ a (Fin.last s))
      (inSpanUpdatePhi prev.1 prev.2 γIn aCurr, inSpanUpdateSigma prev.2 γIn aCurr)

theorem multiStepInSpanBasisSigma_zero_def {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    (σ₀ : Fin r → ℝ) (γIn : ℝ) (a : Fin 0 → Fin r → ℝ) :
    multiStepInSpanBasisSigma Phi₀ σ₀ γIn a = (Phi₀, σ₀) := by rfl

@[simp, grind =]
theorem multiStepInSpanBasisSigma_zero {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    (σ₀ : Fin r → ℝ) (γIn : ℝ) (a : Fin 0 → Fin r → ℝ) :
    multiStepInSpanBasisSigma Phi₀ σ₀ γIn a = (Phi₀, σ₀) := by rfl

theorem multiStepInSpanBasisSigma_succ_def {N r s : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    (σ₀ : Fin r → ℝ) (γIn : ℝ) (a : Fin (s + 1) → Fin r → ℝ) :
    multiStepInSpanBasisSigma Phi₀ σ₀ γIn a =
      let prev := multiStepInSpanBasisSigma Phi₀ σ₀ γIn (Fin.init a)
      let aCurr := projCoeff prev.1 (Phi₀ *ᵥ a (Fin.last s))
      (inSpanUpdatePhi prev.1 prev.2 γIn aCurr, inSpanUpdateSigma prev.2 γIn aCurr) := by rfl

/-- Streaming `s` consecutive in-span snapshots `Φ₀ *ᵥ (a j)` through single-step rotating-frame
in-span updates produces an orthonormal basis `Φ_s = Φ₀ * U_s` (`U_s ∈ O(r)`) spanning `span(Φ₀)`
that diagonalizes `multiStepReducedCov σ₀ γ_in a` in the initial `Φ₀` frame. -/
theorem multiStepInSpanBasisSigma_eq_initial_frame {N r s : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin r) ℝ} (hPhi₀ : Phi₀.IsOrthonormalCols)
    (σ₀ : Fin r → ℝ) {γIn : ℝ} (hγ : 0 ≤ γIn) (a : Fin s → Fin r → ℝ) :
    let res := multiStepInSpanBasisSigma Phi₀ σ₀ γIn a
    res.1.IsOrthonormalCols ∧
      LinearMap.range res.1.mulVecLin = LinearMap.range Phi₀.mulVecLin ∧
      ∃ U ∈ Matrix.orthogonalGroup (Fin r) ℝ,
        res.1 = Phi₀ * U ∧
        U * reducedCovariance res.2 * Uᵀ = multiStepReducedCov σ₀ γIn a := by
  induction s with
  | zero =>
    refine ⟨hPhi₀, rfl, 1, Submonoid.one_mem _, (Matrix.mul_one Phi₀).symm, ?_⟩
    simp [multiStepReducedCov_zero]
  | succ s ih =>
    obtain ⟨hPhiPrev, _, U, hU, hPrevEq, hPrevCov⟩ := ih (Fin.init a)
    set prev := multiStepInSpanBasisSigma Phi₀ σ₀ γIn (Fin.init a)
    have haCurr : projCoeff prev.1 (Phi₀ *ᵥ a (Fin.last s)) = Uᵀ *ᵥ a (Fin.last s) := by
      rw [hPrevEq, projCoeff_def, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (a (Fin.last s)) Phi₀ᵀ Phi₀,
        Matrix.isOrthonormalCols_iff.mp hPhi₀, Matrix.one_mulVec]
    have hUpd : IsInSpanISVDUpdate prev.1 prev.2 (Uᵀ *ᵥ a (Fin.last s)) γIn
        (multiStepInSpanBasisSigma Phi₀ σ₀ γIn a).1
        (multiStepInSpanBasisSigma Phi₀ σ₀ γIn a).2 := by
      rw [multiStepInSpanBasisSigma_succ_def]
      dsimp only
      rw [haCurr]
      exact isInSpanISVDUpdate_canonical prev.1 prev.2 _ hγ
    obtain ⟨UPlus, hUPlus, hPhiPlus, hCovPlus⟩ :=
      hUpd.step_in_initial_frame hU hPrevEq hPrevCov
    have hOrthoPlus : (multiStepInSpanBasisSigma Phi₀ σ₀ γIn a).1.IsOrthonormalCols :=
      hUpd.isOrthonormalCols hPhiPrev
    refine ⟨hOrthoPlus, range_mulVecLin_orthoRot Phi₀ hUPlus ▸ hPhiPlus ▸ rfl,
      UPlus, hUPlus, hPhiPlus, ?_⟩
    rw [hCovPlus, multiStepReducedCov_succ_def]

end MultiStepCovariance

/-! ### 3. Directional Energy Reinforcement, Suppression, and Thresholds -/

section DirectionalReinforcement

/-- Pre-update directional energy `E_ξ := ξᵀ Σ² ξ` along a reduced direction `ξ ∈ ℝ^r`. -/
def directionalEnergy {r : ℕ} (σ ξ : Fin r → ℝ) : ℝ :=
  ξ ⬝ᵥ (reducedCovariance σ *ᵥ ξ)

theorem directionalEnergy_def {r : ℕ} (σ ξ : Fin r → ℝ) :
    directionalEnergy σ ξ = ξ ⬝ᵥ (reducedCovariance σ *ᵥ ξ) := by rfl

/-- Coordinate sum formula `E_ξ = ∑_i σ_i² ξ_i²`. -/
theorem directionalEnergy_eq_sum {r : ℕ} (σ ξ : Fin r → ℝ) :
    directionalEnergy σ ξ = ∑ i : Fin r, σ i ^ 2 * ξ i ^ 2 := by
  rw [directionalEnergy_def, reducedCovariance_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- The pre-update directional energy `E_ξ` is nonnegative for every `σ` and `ξ`. -/
theorem directionalEnergy_nonneg {r : ℕ} (σ ξ : Fin r → ℝ) :
    0 ≤ directionalEnergy σ ξ := by
  rw [directionalEnergy_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp, grind =]
theorem directionalEnergy_zero_right {r : ℕ} (σ : Fin r → ℝ) :
    directionalEnergy σ 0 = 0 := by
  simp [directionalEnergy_def]

/-- Post-update directional energy `E_ξ⁺ := ξᵀ (γ_in² Σ² + a aᵀ) ξ` along a fixed pre-update
direction `ξ ∈ ℝ^r`. -/
def postDirectionalEnergy {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) : ℝ :=
  ξ ⬝ᵥ (inSpanReducedCov σ γIn a *ᵥ ξ)

theorem postDirectionalEnergy_def {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) :
    postDirectionalEnergy σ γIn a ξ = ξ ⬝ᵥ (inSpanReducedCov σ γIn a *ᵥ ξ) := by rfl

private lemma dotProduct_vecMulVec_self_mulVec {r : ℕ} (a ξ : Fin r → ℝ) :
    ξ ⬝ᵥ (Matrix.vecMulVec a a *ᵥ ξ) = (ξ ⬝ᵥ a) ^ 2 := by
  calc
    ξ ⬝ᵥ (Matrix.vecMulVec a a *ᵥ ξ)
        = ∑ i : Fin r, (ξ i * a i) * (ξ ⬝ᵥ a) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (∑ i : Fin r, ξ i * a i) * (ξ ⬝ᵥ a) :=
          (Finset.sum_mul Finset.univ (fun i : Fin r ↦ ξ i * a i) (ξ ⬝ᵥ a)).symm
    _ = (ξ ⬝ᵥ a) ^ 2 := by rw [← dotProduct, sq]

/-- Decomposition `E_ξ⁺ = γ_in² E_ξ + (ξᵀ a)²`. -/
theorem postDirectionalEnergy_eq {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) :
    postDirectionalEnergy σ γIn a ξ = γIn ^ 2 * directionalEnergy σ ξ + (ξ ⬝ᵥ a) ^ 2 := by
  rw [postDirectionalEnergy_def, inSpanReducedCov_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, directionalEnergy_def,
    dotProduct_vecMulVec_self_mulVec]

/-- The post-update directional energy `E_ξ⁺` is nonnegative. -/
theorem postDirectionalEnergy_nonneg {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) :
    0 ≤ postDirectionalEnergy σ γIn a ξ := by
  rw [postDirectionalEnergy_eq]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (directionalEnergy_nonneg σ ξ)) (sq_nonneg _)

/-- A fixed pre-update direction `ξ` is *reinforced* if `E_ξ < E_ξ⁺`. -/
def IsDirectionReinforced {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) : Prop :=
  directionalEnergy σ ξ < postDirectionalEnergy σ γIn a ξ

theorem isDirectionReinforced_def {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) :
    IsDirectionReinforced σ γIn a ξ ↔
      directionalEnergy σ ξ < postDirectionalEnergy σ γIn a ξ := Iff.rfl

@[simp, grind =]
theorem isDirectionReinforced_iff {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) :
    IsDirectionReinforced σ γIn a ξ ↔
      directionalEnergy σ ξ < postDirectionalEnergy σ γIn a ξ := Iff.rfl

/-- A fixed pre-update direction `ξ` is *suppressed* if `E_ξ⁺ < E_ξ`. -/
def IsDirectionSuppressed {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) : Prop :=
  postDirectionalEnergy σ γIn a ξ < directionalEnergy σ ξ

theorem isDirectionSuppressed_def {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) :
    IsDirectionSuppressed σ γIn a ξ ↔
      postDirectionalEnergy σ γIn a ξ < directionalEnergy σ ξ := Iff.rfl

@[simp, grind =]
theorem isDirectionSuppressed_iff {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a ξ : Fin r → ℝ) :
    IsDirectionSuppressed σ γIn a ξ ↔
      postDirectionalEnergy σ γIn a ξ < directionalEnergy σ ξ := Iff.rfl

/-- Directional reinforcement and suppression are mutually exclusive. -/
theorem IsDirectionReinforced.not_suppressed {r : ℕ} {σ : Fin r → ℝ} {γIn : ℝ} {a ξ : Fin r → ℝ}
    (h : IsDirectionReinforced σ γIn a ξ) :
    ¬ IsDirectionSuppressed σ γIn a ξ := by
  rw [isDirectionReinforced_iff] at h
  rw [isDirectionSuppressed_iff]
  exact h.asymm

/-- Exact directional energy-change identity:
`E_ξ⁺ - E_ξ = (ξᵀ a)² - (1 - γ_in²) E_ξ`. -/
theorem postDirectionalEnergy_sub_directionalEnergy {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ)
    (a ξ : Fin r → ℝ) :
    postDirectionalEnergy σ γIn a ξ - directionalEnergy σ ξ =
      (ξ ⬝ᵥ a) ^ 2 - (1 - γIn ^ 2) * directionalEnergy σ ξ := by
  rw [postDirectionalEnergy_eq]
  ring

private lemma nonneg_lt_iff_sq_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x < y ↔ x ^ 2 < y ^ 2 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Directional reinforcement threshold for `0 ≤ γ_in ≤ 1`:
`IsDirectionReinforced σ γ_in a ξ ↔ √(1 - γ_in²) * √E_ξ < |ξᵀ a|`. -/
theorem isDirectionReinforced_iff_lt_abs {r : ℕ} (σ : Fin r → ℝ) {γIn : ℝ}
    (hγ₀ : 0 ≤ γIn) (hγ₁ : γIn ≤ 1) (a ξ : Fin r → ℝ) :
    IsDirectionReinforced σ γIn a ξ ↔
      Real.sqrt (1 - γIn ^ 2) * Real.sqrt (directionalEnergy σ ξ) < |ξ ⬝ᵥ a| := by
  have h1 : 0 ≤ 1 - γIn ^ 2 := by nlinarith
  have hE : 0 ≤ directionalEnergy σ ξ := directionalEnergy_nonneg σ ξ
  have hR_nonneg : 0 ≤ Real.sqrt (1 - γIn ^ 2) * Real.sqrt (directionalEnergy σ ξ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR_sq : (Real.sqrt (1 - γIn ^ 2) * Real.sqrt (directionalEnergy σ ξ)) ^ 2 =
      (1 - γIn ^ 2) * directionalEnergy σ ξ := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt hE]
  rw [isDirectionReinforced_iff, nonneg_lt_iff_sq_lt hR_nonneg (abs_nonneg _), hR_sq, sq_abs]
  have hdiff := postDirectionalEnergy_sub_directionalEnergy σ γIn a ξ
  constructor <;> intro h <;> linarith

/-- Directional suppression threshold for `0 ≤ γ_in ≤ 1`:
`IsDirectionSuppressed σ γ_in a ξ ↔ |ξᵀ a| < √(1 - γ_in²) * √E_ξ`. -/
theorem isDirectionSuppressed_iff_abs_lt {r : ℕ} (σ : Fin r → ℝ) {γIn : ℝ}
    (hγ₀ : 0 ≤ γIn) (hγ₁ : γIn ≤ 1) (a ξ : Fin r → ℝ) :
    IsDirectionSuppressed σ γIn a ξ ↔
      |ξ ⬝ᵥ a| < Real.sqrt (1 - γIn ^ 2) * Real.sqrt (directionalEnergy σ ξ) := by
  have h1 : 0 ≤ 1 - γIn ^ 2 := by nlinarith
  have hE : 0 ≤ directionalEnergy σ ξ := directionalEnergy_nonneg σ ξ
  have hR_nonneg : 0 ≤ Real.sqrt (1 - γIn ^ 2) * Real.sqrt (directionalEnergy σ ξ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR_sq : (Real.sqrt (1 - γIn ^ 2) * Real.sqrt (directionalEnergy σ ξ)) ^ 2 =
      (1 - γIn ^ 2) * directionalEnergy σ ξ := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt hE]
  rw [isDirectionSuppressed_iff, nonneg_lt_iff_sq_lt (abs_nonneg _) hR_nonneg, hR_sq, sq_abs]
  have hdiff := postDirectionalEnergy_sub_directionalEnergy σ γIn a ξ
  constructor <;> intro h <;> linarith

/-- Pre-update directional energy along the `i`-th standard basis vector `e_i` equals `σ_i²`. -/
@[simp, grind =]
theorem directionalEnergy_single {r : ℕ} (σ : Fin r → ℝ) (i : Fin r) :
    directionalEnergy σ (Pi.single i 1) = σ i ^ 2 := by
  rw [directionalEnergy_def, reducedCovariance_def, Matrix.diagonal_mulVec_single,
    single_dotProduct, Pi.single_eq_same, one_mul, mul_one]

/-- Post-update directional energy along `e_i` equals `γ_in² σ_i² + a_i²`. -/
@[simp, grind =]
theorem postDirectionalEnergy_single {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ)
    (i : Fin r) :
    postDirectionalEnergy σ γIn a (Pi.single i 1) = γIn ^ 2 * σ i ^ 2 + a i ^ 2 := by
  rw [postDirectionalEnergy_eq, directionalEnergy_single, single_dotProduct, one_mul]

/-- Coordinate energy-change identity `E_{e_i}⁺ - E_{e_i} = a_i² - (1 - γ_in²) σ_i²`. -/
theorem postDirectionalEnergy_single_sub {r : ℕ} (σ : Fin r → ℝ) (γIn : ℝ) (a : Fin r → ℝ)
    (i : Fin r) :
    postDirectionalEnergy σ γIn a (Pi.single i 1) - directionalEnergy σ (Pi.single i 1) =
      a i ^ 2 - (1 - γIn ^ 2) * σ i ^ 2 := by
  rw [postDirectionalEnergy_sub_directionalEnergy, directionalEnergy_single, single_dotProduct,
    one_mul]

/-- Coordinate reinforcement threshold for `0 ≤ γ_in ≤ 1` and `0 ≤ σ_i`:
`IsDirectionReinforced σ γ_in a e_i ↔ √(1 - γ_in²) * σ_i < |a_i|`. -/
theorem isDirectionReinforced_single_iff {r : ℕ} (σ : Fin r → ℝ) {γIn : ℝ}
    (hγ₀ : 0 ≤ γIn) (hγ₁ : γIn ≤ 1) (a : Fin r → ℝ) {i : Fin r} (hσ : 0 ≤ σ i) :
    IsDirectionReinforced σ γIn a (Pi.single i 1) ↔
      Real.sqrt (1 - γIn ^ 2) * σ i < |a i| := by
  rw [isDirectionReinforced_iff_lt_abs σ hγ₀ hγ₁ a (Pi.single i 1), directionalEnergy_single,
    Real.sqrt_sq hσ, single_dotProduct, one_mul]

/-- Coordinate suppression threshold for `0 ≤ γ_in ≤ 1` and `0 ≤ σ_i`:
`IsDirectionSuppressed σ γ_in a e_i ↔ |a_i| < √(1 - γ_in²) * σ_i`. -/
theorem isDirectionSuppressed_single_iff {r : ℕ} (σ : Fin r → ℝ) {γIn : ℝ}
    (hγ₀ : 0 ≤ γIn) (hγ₁ : γIn ≤ 1) (a : Fin r → ℝ) {i : Fin r} (hσ : 0 ≤ σ i) :
    IsDirectionSuppressed σ γIn a (Pi.single i 1) ↔
      |a i| < Real.sqrt (1 - γIn ^ 2) * σ i := by
  rw [isDirectionSuppressed_iff_abs_lt σ hγ₀ hγ₁ a (Pi.single i 1), directionalEnergy_single,
    Real.sqrt_sq hσ, single_dotProduct, one_mul]

end DirectionalReinforcement

/-! ### 4. Local Rank-Competition Ratio and Preconditioned Residual Absorption -/

section RankCompetition

/-- In-plane competition covariance block `C_corr := γ_out² Σ_pre² + α αᵀ` with
`α = Φ_preᵀ q_corr` for an incoming correction snapshot `q_corr`. -/
def corrCompMatrix {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ) (σPre : Fin r → ℝ)
    (γOut : ℝ) (qCorr : Fin N → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  inSpanReducedCov σPre γOut (projCoeff PhiPre qCorr)

theorem corrCompMatrix_def {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ) (σPre : Fin r → ℝ)
    (γOut : ℝ) (qCorr : Fin N → ℝ) :
    corrCompMatrix PhiPre σPre γOut qCorr =
      inSpanReducedCov σPre γOut (projCoeff PhiPre qCorr) := by rfl

@[simp, grind =]
theorem corrCompMatrix_apply {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ) (σPre : Fin r → ℝ)
    (γOut : ℝ) (qCorr : Fin N → ℝ) (i j : Fin r) :
    corrCompMatrix PhiPre σPre γOut qCorr i j =
      (if i = j then γOut ^ 2 * σPre i ^ 2 else 0) +
        projCoeff PhiPre qCorr i * projCoeff PhiPre qCorr j := by
  rw [corrCompMatrix_def, inSpanReducedCov_apply]

/-- `corrCompMatrix` equals the top-left `r × r` in-plane block of the `(r + 1) × (r + 1)` iSVD
core covariance `isvdCoreCov`. -/
theorem isvdCoreCov_topLeft_eq_corrCompMatrix {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) (i j : Fin r) :
    isvdCoreCov σPre γOut (projCoeff PhiPre qCorr) (orthoResidualNorm PhiPre qCorr)
        i.castSucc j.castSucc =
      corrCompMatrix PhiPre σPre γOut qCorr i j := by
  simp [isvdCoreCov_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply, mul_ite, mul_zero]

/-- The in-plane competition matrix `C_corr` is positive semidefinite. -/
theorem posSemidef_corrCompMatrix {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    (corrCompMatrix PhiPre σPre γOut qCorr).PosSemidef :=
  posSemidef_inSpanReducedCov σPre γOut (projCoeff PhiPre qCorr)

/-- The in-plane competition matrix `C_corr` is Hermitian. -/
theorem isHermitian_corrCompMatrix {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    (corrCompMatrix PhiPre σPre γOut qCorr).IsHermitian :=
  (posSemidef_corrCompMatrix PhiPre σPre γOut qCorr).isHermitian

/-- Weakest retained in-plane modal energy `λ_min(C_corr) = λ_r(C_corr)` for `0 < r` (guarded to
`0` when `r = 0`). -/
noncomputable def weakestModeEnergy {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) : ℝ :=
  if hr : 0 < r then
    (isHermitian_corrCompMatrix PhiPre σPre γOut qCorr).eigenvalues₀
      ⟨r - 1, by simp; omega⟩
  else 0

theorem weakestModeEnergy_def {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    weakestModeEnergy PhiPre σPre γOut qCorr =
      if hr : 0 < r then
        (isHermitian_corrCompMatrix PhiPre σPre γOut qCorr).eigenvalues₀
          ⟨r - 1, by simp; omega⟩
      else 0 := by rfl

@[simp, grind =]
theorem weakestModeEnergy_zero {N : ℕ} (PhiPre : Matrix (Fin N) (Fin 0) ℝ)
    (σPre : Fin 0 → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    weakestModeEnergy PhiPre σPre γOut qCorr = 0 := by
  simp [weakestModeEnergy_def]

theorem weakestModeEnergy_of_pos {N r : ℕ} (hr : 0 < r) (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    weakestModeEnergy PhiPre σPre γOut qCorr =
      (isHermitian_corrCompMatrix PhiPre σPre γOut qCorr).eigenvalues₀
        ⟨r - 1, by simp; omega⟩ := by
  simp [weakestModeEnergy_def, hr]

/-- `weakestModeEnergy` is nonnegative for all dimensions and parameters. -/
theorem weakestModeEnergy_nonneg {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    0 ≤ weakestModeEnergy PhiPre σPre γOut qCorr := by
  by_cases hr : 0 < r
  · rw [weakestModeEnergy_of_pos hr]
    exact (posSemidef_corrCompMatrix PhiPre σPre γOut qCorr).eigenvalues₀_nonneg _
  · simp [weakestModeEnergy_def, hr]

/-- When `0 < r`, `weakestModeEnergy` is a lower bound on every eigenvalue of `C_corr`. -/
theorem weakestModeEnergy_le_eigenvalues₀ {N r : ℕ} (hr : 0 < r)
    (PhiPre : Matrix (Fin N) (Fin r) ℝ) (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ)
    (k : Fin (Fintype.card (Fin r))) :
    weakestModeEnergy PhiPre σPre γOut qCorr ≤
      (isHermitian_corrCompMatrix PhiPre σPre γOut qCorr).eigenvalues₀ k := by
  rw [weakestModeEnergy_of_pos hr]
  apply (isHermitian_corrCompMatrix PhiPre σPre γOut qCorr).eigenvalues₀_antitone
  have hk : k.1 < r := by simpa [Fintype.card_fin] using k.2
  change k.1 ≤ r - 1
  omega

/-- Cauchy lower bound `(γ_out * σ_pre(r - 1))² ≤ λ_min(C_corr)` ensuring strict positivity of the
rank-competition denominator whenever `0 < γ_out` and `0 < σ_pre(r - 1)`. -/
theorem sq_mul_sigma_last_le_weakestModeEnergy {N r : ℕ} (hr : 0 < r)
    (PhiPre : Matrix (Fin N) (Fin r) ℝ) {σPre : Fin r → ℝ} {γOut : ℝ} (hγ : 0 ≤ γOut)
    (hσ_nonneg : ∀ i, 0 ≤ σPre i) (hσ_anti : Antitone σPre) (qCorr : Fin N → ℝ) :
    (γOut * σPre ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) ^ 2 ≤
      weakestModeEnergy PhiPre σPre γOut qCorr := by
  rw [weakestModeEnergy_of_pos hr]
  have hA : (γOut ^ 2 • reducedCovariance σPre).IsHermitian :=
    ((posSemidef_reducedCovariance σPre).smul (sq_nonneg γOut)).isHermitian
  have hB_psd : (Matrix.vecMulVec (projCoeff PhiPre qCorr) (projCoeff PhiPre qCorr)).PosSemidef :=
    posSemidef_vecMulVec_self _
  have hB : (Matrix.vecMulVec (projCoeff PhiPre qCorr) (projCoeff PhiPre qCorr)).IsHermitian :=
    hB_psd.isHermitian
  let idx : Fin (Fintype.card (Fin r)) := ⟨r - 1, by simp; omega⟩
  have hk : (idx : ℕ) + Fintype.card (Fin r) ≤ (idx : ℕ) + (idx : ℕ) + 1 := by
    simp only [idx, Fintype.card_fin]
    omega
  have hle := hA.le_eigenvalues₀_add hB hk
  have hB_nonneg : 0 ≤ hB.eigenvalues₀ idx := hB_psd.eigenvalues₀_nonneg idx
  have hA_eq := eigenvalues₀_scaled_reducedCovariance hγ hσ_nonneg hσ_anti hA idx
  have hC_congr := eigenvalues₀_congr_eq
    ((corrCompMatrix_def PhiPre σPre γOut qCorr).trans
      (inSpanReducedCov_def σPre γOut (projCoeff PhiPre qCorr)))
    (isHermitian_corrCompMatrix PhiPre σPre γOut qCorr) (hA.add hB)
  rw [hC_congr]
  change (γOut * σPre ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) ^ 2 ≤ (hA.add hB).eigenvalues₀ idx
  have hcast : Fin.cast (Fintype.card_fin r) idx = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := rfl
  rw [hcast] at hA_eq
  linarith

/-- Local rank-competition ratio `η := ρ² / λ_min(C_corr)` comparing squared out-of-span residual
norm against the weakest retained in-plane modal energy. -/
noncomputable def rankCompetitionRatio {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) : ℝ :=
  orthoResidualNorm PhiPre qCorr ^ 2 / weakestModeEnergy PhiPre σPre γOut qCorr

theorem rankCompetitionRatio_def {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    rankCompetitionRatio PhiPre σPre γOut qCorr =
      orthoResidualNorm PhiPre qCorr ^ 2 / weakestModeEnergy PhiPre σPre γOut qCorr := by rfl

/-- The local rank-competition ratio `η` is nonnegative. -/
theorem rankCompetitionRatio_nonneg {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    (σPre : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ) :
    0 ≤ rankCompetitionRatio PhiPre σPre γOut qCorr := by
  rw [rankCompetitionRatio_def]
  exact div_nonneg (sq_nonneg _) (weakestModeEnergy_nonneg PhiPre σPre γOut qCorr)

/-- Rotating a basis on the right by an orthogonal matrix `U ∈ O(r)` leaves the orthogonal
residual vector `orthoResidual` unchanged. -/
theorem orthoResidual_mul_orthogonal {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (qCorr : Fin N → ℝ) :
    orthoResidual (PhiPre * U) qCorr = orthoResidual PhiPre qCorr := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  rw [orthoResidual_def, orthoResidual_def, projCoeff_def, projCoeff_def, Matrix.transpose_mul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᵀ PhiPreᵀ, hUU, Matrix.one_mul]

/-- Rotating a basis on the right by an orthogonal matrix `U ∈ O(r)` leaves the Euclidean
orthogonal residual norm `ρ = orthoResidualNorm` invariant. -/
theorem orthoResidualNorm_mul_orthogonal {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (qCorr : Fin N → ℝ) :
    orthoResidualNorm (PhiPre * U) qCorr = orthoResidualNorm PhiPre qCorr := by
  rw [orthoResidualNorm_def, orthoResidualNorm_def, orthoResidual_mul_orthogonal PhiPre hU qCorr]

/-- Spectral preconditioning competition monotonicity: if `PhiIn = PhiPre * U` (`U ∈ O(r)`), then
`span(PhiIn) = span(PhiPre)`, `orthoResidualNorm PhiIn qCorr = orthoResidualNorm PhiPre qCorr`,
and reducing `weakestModeEnergy` (`0 < λ_in ≤ λ_out`) increases the rank-competition ratio
(`η_out ≤ η_in`). -/
theorem rankCompetitionRatio_le_of_orthoRot {N r : ℕ} (PhiPre PhiIn : Matrix (Fin N) (Fin r) ℝ)
    (σOut σIn : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hPhiIn : PhiIn = PhiPre * U)
    (hLam_pos : 0 < weakestModeEnergy PhiIn σIn γOut qCorr)
    (hLam_le : weakestModeEnergy PhiIn σIn γOut qCorr ≤
      weakestModeEnergy PhiPre σOut γOut qCorr) :
    LinearMap.range PhiIn.mulVecLin = LinearMap.range PhiPre.mulVecLin ∧
      orthoResidualNorm PhiIn qCorr = orthoResidualNorm PhiPre qCorr ∧
      rankCompetitionRatio PhiPre σOut γOut qCorr ≤
        rankCompetitionRatio PhiIn σIn γOut qCorr := by
  subst hPhiIn
  refine ⟨range_mulVecLin_orthoRot PhiPre hU, orthoResidualNorm_mul_orthogonal PhiPre hU qCorr, ?_⟩
  rw [rankCompetitionRatio_def, rankCompetitionRatio_def,
    orthoResidualNorm_mul_orthogonal PhiPre hU qCorr]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hLam_pos hLam_le

/-- Strict amplification of `rankCompetitionRatio` (`η_out < η_in`) for an out-of-span correction
(`0 < ρ`) whenever in-span preconditioning strictly suppresses `weakestModeEnergy`
(`0 < λ_in < λ_out`). -/
theorem rankCompetitionRatio_lt_of_orthoRot {N r : ℕ} (PhiPre PhiIn : Matrix (Fin N) (Fin r) ℝ)
    (σOut σIn : Fin r → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hPhiIn : PhiIn = PhiPre * U) (hOut : IsOutOfSpanSnapshot PhiPre qCorr)
    (hLam_pos : 0 < weakestModeEnergy PhiIn σIn γOut qCorr)
    (hLam_lt : weakestModeEnergy PhiIn σIn γOut qCorr <
      weakestModeEnergy PhiPre σOut γOut qCorr) :
    rankCompetitionRatio PhiPre σOut γOut qCorr <
      rankCompetitionRatio PhiIn σIn γOut qCorr := by
  subst hPhiIn
  rw [isOutOfSpanSnapshot_iff] at hOut
  rw [rankCompetitionRatio_def, rankCompetitionRatio_def,
    orthoResidualNorm_mul_orthogonal PhiPre hU qCorr]
  exact div_lt_div_of_pos_left (pow_pos hOut 2) hLam_pos hLam_lt

/-- Expressing `corrCompMatrix` after an `IsInSpanISVDUpdate` directly in the initial `PhiPre`
coordinate frame via orthogonal conjugation `U C_{corr,in} Uᵀ`. -/
theorem IsInSpanISVDUpdate.conj_corrCompMatrix_eq {N r : ℕ}
    {PhiPre PhiIn : Matrix (Fin N) (Fin r) ℝ} {σPre a σIn : Fin r → ℝ} {γIn : ℝ}
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hPhiIn : PhiIn = PhiPre * U)
    (hCov : U * Matrix.diagonal (fun i ↦ σIn i ^ 2) * Uᵀ = inSpanReducedCov σPre γIn a)
    (γOut : ℝ) (qCorr : Fin N → ℝ) :
    U * corrCompMatrix PhiIn σIn γOut qCorr * Uᵀ =
      γOut ^ 2 • inSpanReducedCov σPre γIn a +
        Matrix.vecMulVec (projCoeff PhiPre qCorr) (projCoeff PhiPre qCorr) := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  subst hPhiIn
  have hv : U *ᵥ projCoeff (PhiPre * U) qCorr = projCoeff PhiPre qCorr := by
    rw [projCoeff_def, projCoeff_def, Matrix.transpose_mul, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  calc
    U * corrCompMatrix (PhiPre * U) σIn γOut qCorr * Uᵀ
        = γOut ^ 2 • (U * Matrix.diagonal (fun i ↦ σIn i ^ 2) * Uᵀ) +
            U * Matrix.vecMulVec (projCoeff (PhiPre * U) qCorr)
              (projCoeff (PhiPre * U) qCorr) * Uᵀ := by
          rw [corrCompMatrix_def, inSpanReducedCov_def, reducedCovariance_def, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = γOut ^ 2 • inSpanReducedCov σPre γIn a +
          Matrix.vecMulVec (projCoeff PhiPre qCorr) (projCoeff PhiPre qCorr) := by
          rw [hCov, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hv]

end RankCompetition

/-! ### 5. Concrete Non-Vacuity Witness (`N = 3`, `r = 2`) -/

section Witness

private lemma sq_sum_and_prod_of_ortho_diag_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ}
    {U : Matrix (Fin 2) (Fin 2) ℝ} {d : Fin 2 → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hCov : U * Matrix.diagonal d * Uᵀ = M) :
    d 0 + d 1 = M 0 0 + M 1 1 ∧ d 0 * d 1 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  have hUU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hU
  have htr : (U * Matrix.diagonal d * Uᵀ).trace = M.trace := congrArg Matrix.trace hCov
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul] at htr
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
    ↓reduceIte] at htr
  have hdet : (U * Matrix.diagonal d * Uᵀ).det = M.det := congrArg Matrix.det hCov
  have hdetU : U.det ^ 2 = 1 := by
    have h1 : (Uᵀ * U).det = 1 := by rw [hUU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    exact h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_two] at hdet
  have hdet_eq : d 0 * d 1 = M.det := by linear_combination hdet - (d 0 * d 1) * hdetU
  rw [hdet_eq, Matrix.det_fin_two]
  exact ⟨htr, rfl⟩

/-- Non-degenerate `3 × 2` concrete witness (`σ = ![3, 1 / 4]`, `γ_in = 1 / 10`,
`a = ![3, 1 / 20]`, `q_corr = ![1 / 2, 0, 2 / 5]`, `γ_out = 1`) jointly realizing:
1. column orthonormality and subspace preservation `span(Φ⁺) = span(Φ₀)`,
2. strict rank-one Cauchy interlacing `γ_in σ_1 < σ_1⁺ < γ_in σ_0 < σ_0⁺` in every slot,
3. simultaneous directional reinforcement of coordinate `0` and suppression of coordinate `1`, and
4. strict amplification `η_out < η_in` of `rankCompetitionRatio` on an out-of-span correction. -/
theorem inSpanPreconditioning_finTwo_witness :
    let Phi₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let σ : Fin 2 → ℝ := ![3, 1 / 4]
    let γIn : ℝ := 1 / 10
    let a : Fin 2 → ℝ := ![3, 1 / 20]
    let PhiIn := inSpanUpdatePhi Phi₀ σ γIn a
    let σPlus := inSpanUpdateSigma σ γIn a
    let qCorr : Fin 3 → ℝ := ![1 / 2, 0, 2 / 5]
    Phi₀.IsOrthonormalCols ∧
      IsInSpanISVDUpdate Phi₀ σ a γIn PhiIn σPlus ∧
      PhiIn.IsOrthonormalCols ∧
      LinearMap.range PhiIn.mulVecLin = LinearMap.range Phi₀.mulVecLin ∧
      (γIn * σ 1 < σPlus 1 ∧ σPlus 1 < γIn * σ 0 ∧ γIn * σ 0 < σPlus 0) ∧
      IsDirectionReinforced σ γIn a (Pi.single 0 1) ∧
      IsDirectionSuppressed σ γIn a (Pi.single 1 1) ∧
      IsOutOfSpanSnapshot Phi₀ qCorr ∧
      0 < weakestModeEnergy PhiIn σPlus 1 qCorr ∧
      weakestModeEnergy PhiIn σPlus 1 qCorr < weakestModeEnergy Phi₀ σ 1 qCorr ∧
      rankCompetitionRatio Phi₀ σ 1 qCorr < rankCompetitionRatio PhiIn σPlus 1 qCorr := by
  intro Phi₀ σ γIn a PhiIn σPlus qCorr
  have hPhi₀ : Phi₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Phi₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hγ : (0 : ℝ) ≤ γIn := by norm_num [γIn]
  have hUpd : IsInSpanISVDUpdate Phi₀ σ a γIn PhiIn σPlus :=
    isInSpanISVDUpdate_canonical Phi₀ σ a hγ
  have hPhiIn : PhiIn.IsOrthonormalCols := hUpd.isOrthonormalCols hPhi₀
  have hRange : LinearMap.range PhiIn.mulVecLin = LinearMap.range Phi₀.mulVecLin :=
    hUpd.range_mulVecLin_eq
  -- Strict Cauchy interlacing via trace & determinant of inSpanReducedCov
  have hCovU : inSpanUpdateU σ γIn a * Matrix.diagonal (fun i ↦ σPlus i ^ 2) *
      (inSpanUpdateU σ γIn a)ᵀ = inSpanReducedCov σ γIn a := by
    rw [← reducedCovariance_def]
    exact inSpanUpdateU_cov_eq σ γIn a
  obtain ⟨htrPlus, hdetPlus⟩ := sq_sum_and_prod_of_ortho_diag_finTwo
    (inSpanUpdateU_mem_orthogonalGroup σ γIn a) hCovU
  have hM00 : inSpanReducedCov σ γIn a 0 0 = 909 / 100 := by
    simp [inSpanReducedCov_apply, σ, γIn, a]; norm_num
  have hM11 : inSpanReducedCov σ γIn a 1 1 = 5 / 1600 := by
    simp [inSpanReducedCov_apply, σ, γIn, a]; norm_num
  have hM01 : inSpanReducedCov σ γIn a 0 1 = 3 / 20 := by
    simp [inSpanReducedCov_apply, σ, γIn, a]; norm_num
  have hM10 : inSpanReducedCov σ γIn a 1 0 = 3 / 20 := by
    simp [inSpanReducedCov_apply, σ, γIn, a]; norm_num
  rw [hM00, hM11] at htrPlus
  rw [hM00, hM11, hM01, hM10] at hdetPlus
  have hσPlus0_nonneg : 0 ≤ σPlus 0 := inSpanUpdateSigma_nonneg σ γIn a 0
  have hσPlus1_nonneg : 0 ≤ σPlus 1 := inSpanUpdateSigma_nonneg σ γIn a 1
  have hσPlus_ord : σPlus 1 ≤ σPlus 0 :=
    inSpanUpdateSigma_antitone σ γIn a (by decide : (0 : Fin 2) ≤ 1)
  have hσPlus_ord_sq : σPlus 1 ^ 2 ≤ σPlus 0 ^ 2 :=
    pow_le_pow_left₀ hσPlus1_nonneg hσPlus_ord 2
  have hp_d0 : ((9 / 100 : ℝ) - σPlus 0 ^ 2) * ((9 / 100 : ℝ) - σPlus 1 ^ 2) < 0 := by nlinarith
  have hd0_between : σPlus 1 ^ 2 < 9 / 100 ∧ (9 / 100 : ℝ) < σPlus 0 ^ 2 := by
    constructor <;> nlinarith
  have hp_d1 : 0 < ((1 / 1600 : ℝ) - σPlus 0 ^ 2) * ((1 / 1600 : ℝ) - σPlus 1 ^ 2) := by
    nlinarith
  have hd1_lt : (1 / 1600 : ℝ) < σPlus 1 ^ 2 := by nlinarith
  have hInterStrict : γIn * σ 1 < σPlus 1 ∧ σPlus 1 < γIn * σ 0 ∧ γIn * σ 0 < σPlus 0 := by
    have hγσ0 : γIn * σ 0 = 3 / 10 := by simp [γIn, σ]; norm_num
    have hγσ1 : γIn * σ 1 = 1 / 40 := by simp [γIn, σ]; norm_num
    rw [hγσ0, hγσ1]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  -- Directional reinforcement of e_0 and suppression of e_1
  have hReinf0 : IsDirectionReinforced σ γIn a (Pi.single 0 1) := by
    rw [isDirectionReinforced_iff, directionalEnergy_single, postDirectionalEnergy_single]
    simp [σ, γIn, a]
  have hSupp1 : IsDirectionSuppressed σ γIn a (Pi.single 1 1) := by
    rw [isDirectionSuppressed_iff, directionalEnergy_single, postDirectionalEnergy_single]
    simp [σ, γIn, a]
    norm_num
  -- Out-of-span correction & strict rankCompetitionRatio amplification
  have hproj₀ : projCoeff Phi₀ qCorr = ![1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [projCoeff_apply, Phi₀, qCorr, Fin.sum_univ_three]
  have hres₀ : orthoResidual Phi₀ qCorr = ![0, 0, 2 / 5] := by
    ext i
    rw [orthoResidual_apply, hproj₀]
    fin_cases i <;>
      norm_num [Phi₀, qCorr, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hOut : IsOutOfSpanSnapshot Phi₀ qCorr := by
    rw [isOutOfSpanSnapshot_iff, orthoResidualNorm_def, hres₀, Real.sqrt_pos]
    simp [dotProduct, Fin.sum_univ_three]
  -- Baseline weakestModeEnergy = 1 / 16
  have hWeakOut : weakestModeEnergy Phi₀ σ 1 qCorr = 1 / 16 := by
    rw [weakestModeEnergy_of_pos (by decide : 0 < 2)]
    let dOut : Fin 2 → ℝ := ![37 / 4, 1 / 16]
    have hdOut_anti : Antitone dOut := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [dOut] at hij ⊢; norm_num
    have hCOut_eq : corrCompMatrix Phi₀ σ 1 qCorr = Matrix.diagonal dOut := by
      ext i j
      rw [corrCompMatrix_apply, hproj₀]
      fin_cases i <;> fin_cases j <;> norm_num [σ, dOut]
    rw [eigenvalues₀_congr_eq hCOut_eq (isHermitian_corrCompMatrix Phi₀ σ 1 qCorr)
        (Matrix.isHermitian_diagonal dOut),
      eigenvalues₀_diagonal_antitone hdOut_anti (Matrix.isHermitian_diagonal dOut)]
    simp [dOut]
  -- Preconditioned weakestModeEnergy: 0 < λ_in ≤ 5 / 1600 < 1 / 16 via Rayleigh quotient
  have hLamIn_pos : 0 < weakestModeEnergy PhiIn σPlus 1 qCorr := by
    have hle := sq_mul_sigma_last_le_weakestModeEnergy (by decide : 0 < 2) PhiIn
      (by norm_num : (0 : ℝ) ≤ 1) (inSpanUpdateSigma_nonneg σ γIn a)
      (inSpanUpdateSigma_antitone σ γIn a) qCorr
    have h1 : (1 : ℝ) * σPlus ⟨2 - 1, by decide⟩ = σPlus 1 := one_mul (σPlus 1)
    rw [h1] at hle
    nlinarith
  have hLamIn_lt : weakestModeEnergy PhiIn σPlus 1 qCorr < weakestModeEnergy Phi₀ σ 1 qCorr := by
    rw [hWeakOut, weakestModeEnergy_of_pos (by decide : 0 < 2)]
    let U := inSpanUpdateU σ γIn a
    have hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := inSpanUpdateU_mem_orthogonalGroup σ γIn a
    have hV : (Uᵀ)ᴴ * Uᵀ = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hU
    let MIn : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) ^ 2 • inSpanReducedCov σ γIn a +
      Matrix.vecMulVec (projCoeff Phi₀ qCorr) (projCoeff Phi₀ qCorr)
    have hMIn_psd : MIn.PosSemidef :=
      ((posSemidef_inSpanReducedCov σ γIn a).smul (sq_nonneg 1)).add
        (posSemidef_vecMulVec_self _)
    have hMIn : MIn.IsHermitian := hMIn_psd.isHermitian
    have hConjIn : (Uᵀ)ᴴ * corrCompMatrix PhiIn σPlus 1 qCorr * Uᵀ = MIn := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      exact IsInSpanISVDUpdate.conj_corrCompMatrix_eq hU (inSpanUpdatePhi_def Phi₀ σ γIn a)
        hCovU 1 qCorr
    have heig_eq : (isHermitian_corrCompMatrix PhiIn σPlus 1 qCorr).eigenvalues₀ ⟨1, by simp⟩ =
        hMIn.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
      have hc := eigenvalues₀_congr_eq hConjIn.symm hMIn
        (Matrix.isHermitian_conjTranspose_mul_mul Uᵀ
          (isHermitian_corrCompMatrix PhiIn σPlus 1 qCorr))
      have hu := eigenvalues₀_unitary_conj (isHermitian_corrCompMatrix PhiIn σPlus 1 qCorr) hV
        ⟨1, by simp⟩
      rw [← hu, ← hc, ← hMIn.eigenvaluesInc_rev_eq_eigenvalues₀]
      congr 1
    rw [heig_eq]
    let e₁ : Fin 2 → ℝ := ![0, 1]
    have he₁ : e₁ ≠ 0 := fun h ↦ by
      have h1 := congrFun h 1
      norm_num [e₁] at h1
    have hray_le := hMIn.eigenvaluesInc_zero_le_rayleighQuotient he₁
    have hray_val : Matrix.rayleighQuotient MIn e₁ = 5 / 1600 := by
      rw [Matrix.rayleighQuotient_def]
      simp [e₁, MIn, hproj₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, σ, γIn, a]
      norm_num
    linarith
  have hRatioLt : rankCompetitionRatio Phi₀ σ 1 qCorr <
      rankCompetitionRatio PhiIn σPlus 1 qCorr :=
    rankCompetitionRatio_lt_of_orthoRot Phi₀ PhiIn σ σPlus 1 qCorr
      (inSpanUpdateU_mem_orthogonalGroup σ γIn a) (inSpanUpdatePhi_def Phi₀ σ γIn a)
      hOut hLamIn_pos hLamIn_lt
  exact ⟨hPhi₀, hUpd, hPhiIn, hRange, hInterStrict, hReinf0, hSupp1, hOut,
    hLamIn_pos, hLamIn_lt, hRatioLt⟩

end Witness

end Papers.arxiv_2607_02937

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2601_00266.Subentropy
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Scrooge Ensembles, Moment Operators, Schatten Bounds, and Projected Ensembles

Core definitions and algebraic/analytic infrastructure for `arXiv:2601.00266v3` (`main_v8.tex`,
Sec. II–V.A, App. A–B, F, H): pure-state projectors, tensor powers, ensemble moments, POVMs,
accessible information, subentropy, canonical Scrooge moments on `uniformSphereMeasure`,
unnormalized proxy moments, Schatten ideal/rank bounds, additive/relative Scrooge designs,
Markov's inequality, bipartite projected ensembles, effective dimensions, diagonal-unitary
invariance, and product-state exact Scrooge identities. Source discrepancies: None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker InnerProductSpace

namespace Papers.arxiv_2601_00266

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

/-! ### 1. Pure-state projectors, tensor powers, and ensemble moments -/

section PureState
variable {d : Type*} (ψ : d → ℂ)

/-- Rank-1 pure-state projector `|ψ⟩⟨ψ|` of `ψ : d → ℂ`. -/
def pureStateProjector (ψ : d → ℂ) : Matrix d d ℂ := Matrix.of fun i j ↦ ψ i * star (ψ j)
theorem pureStateProjector_def :
    pureStateProjector ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) := by rfl
@[simp, grind =] theorem pureStateProjector_apply (i j : d) :
    pureStateProjector ψ i j = ψ i * star (ψ j) := by rfl
@[simp] theorem pureStateProjector_zero : pureStateProjector (0 : d → ℂ) = 0 := by ext; simp
theorem pureStateProjector_smul (c : ℂ) (ψ : d → ℂ) :
    pureStateProjector (c • ψ) = ((‖c‖ ^ 2 : ℝ) : ℂ) • pureStateProjector ψ := by
  ext; simp only [pureStateProjector_apply, Pi.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply]
  push_cast; rw [← Complex.mul_conj' c, ← Complex.star_def]; ring
theorem isHermitian_pureStateProjector : (pureStateProjector ψ).IsHermitian := by
  ext; simp [pureStateProjector_apply, mul_comm]
@[simp] theorem conjTranspose_pureStateProjector :
    (pureStateProjector ψ)ᴴ = pureStateProjector ψ := (isHermitian_pureStateProjector ψ).eq
theorem posSemidef_pureStateProjector : (pureStateProjector ψ).PosSemidef := by
  let v : Matrix Unit d ℂ := Matrix.of fun _ j ↦ star (ψ j)
  exact (show pureStateProjector ψ = vᴴ * v by ext; simp [v, Matrix.mul_apply]) ▸
    Matrix.posSemidef_conjTranspose_mul_self v
theorem trace_pureStateProjector [Fintype d] :
    (pureStateProjector ψ).trace = ∑ i : d, (‖ψ i‖ ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureStateProjector_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa using Complex.mul_conj' (ψ i)
theorem re_trace_pureStateProjector [Fintype d] :
    (pureStateProjector ψ).trace.re = ∑ i : d, ‖ψ i‖ ^ 2 := by
  simp only [trace_pureStateProjector, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
theorem isDensityMatrix_pureStateProjector [Fintype d] {ψ : d → ℂ} (hψ : ∑ i : d, ‖ψ i‖ ^ 2 = 1) :
    (pureStateProjector ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_pureStateProjector ψ, by
    simpa only [trace_pureStateProjector, ← Complex.ofReal_pow, ← Complex.ofReal_sum, hψ] using
      Complex.ofReal_one⟩
end PureState

section TensorPower
variable {d : Type*} (k : ℕ) (A B : Matrix d d ℂ)

/-- The `k`-fold tensor power `A^{⊗ k}` on `Fin k → d` via `Matrix.piKronecker`. -/
def tensorPower (k : ℕ) (A : Matrix d d ℂ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.piKronecker fun _ : Fin k ↦ A
theorem tensorPower_def : tensorPower k A = Matrix.piKronecker fun _ : Fin k ↦ A := by rfl
@[simp, grind =] theorem tensorPower_apply (I J : Fin k → d) :
    tensorPower k A I J = ∏ r : Fin k, A (I r) (J r) := by
  rw [tensorPower_def, Matrix.piKronecker_apply]
@[simp] theorem tensorPower_one [DecidableEq d] :
    tensorPower k (1 : Matrix d d ℂ) = 1 := Matrix.piKronecker_one
theorem tensorPower_smul (k : ℕ) (c : ℂ) (A : Matrix d d ℂ) :
    tensorPower k (c • A) = (c ^ k) • tensorPower k A := by
  ext; simp [tensorPower_apply, Finset.prod_mul_distrib]
@[simp] theorem tensorPower_conjTranspose :
    (tensorPower k A)ᴴ = tensorPower k Aᴴ := Matrix.piKronecker_conjTranspose _
theorem isHermitian_tensorPower {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (tensorPower k A).IsHermitian := Matrix.IsHermitian.piKronecker fun _ ↦ hA
theorem posSemidef_tensorPower [Finite d] {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    (tensorPower k A).PosSemidef := Matrix.PosSemidef.piKronecker fun _ ↦ hA
theorem tensorPower_mul [Fintype d] :
    tensorPower k A * tensorPower k B = tensorPower k (A * B) := Matrix.piKronecker_mul _ _
theorem trace_tensorPower [Fintype d] : (tensorPower k A).trace = A.trace ^ k := by
  rw [tensorPower_def, Matrix.trace_piKronecker, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
@[simp] theorem trace_tensorPower_one [Fintype d] : (tensorPower 1 A).trace = A.trace := by
  rw [trace_tensorPower, pow_one]
theorem symSubspaceProj_mul_tensorPower_pureState [Fintype d] [DecidableEq d]
    (ψ : d → ℂ) (k : ℕ) :
    Matrix.symSubspaceProj d k * tensorPower k (pureStateProjector ψ) =
      tensorPower k (pureStateProjector ψ) := by
  rw [Matrix.symSubspaceProj_def, Matrix.smul_mul, Finset.sum_mul]
  have hperm (π : Equiv.Perm (Fin k)) : Matrix.replicaPerm (d := d) π *
      tensorPower k (pureStateProjector ψ) = tensorPower k (pureStateProjector ψ) := by
    ext I J; rw [tensorPower_def, Matrix.replicaPerm_mul_piKronecker_apply,
      Matrix.piKronecker_apply]
    simpa only [pureStateProjector_apply, Finset.prod_mul_distrib] using
      congrArg (· * _) (Equiv.prod_comp π (fun r ↦ ψ (I r)))
  simp_rw [hperm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
end TensorPower

section EnsembleMoments
variable {Ω d : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψ : Ω → d → ℂ) (k : ℕ)

/-- Measure-theoretic `k`-th moment operator `\int (|\psi\rangle\langle\psi|)^{\otimes k} d\mu`. -/
def ensembleMoment (μ : Measure Ω) (ψ : Ω → d → ℂ) (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.of fun I J ↦ ∫ ω, (tensorPower k (pureStateProjector (ψ ω))) I J ∂μ
theorem ensembleMoment_def : ensembleMoment μ ψ k =
    Matrix.of fun I J ↦ ∫ ω, (tensorPower k (pureStateProjector (ψ ω))) I J ∂μ := by rfl
@[simp, grind =] theorem ensembleMoment_apply (I J : Fin k → d) :
    ensembleMoment μ ψ k I J = ∫ ω, (tensorPower k (pureStateProjector (ψ ω))) I J ∂μ := by rfl
theorem isHermitian_ensembleMoment : (ensembleMoment μ ψ k).IsHermitian := by
  ext I J; change (starRingEnd ℂ) (∫ ω, (tensorPower k (pureStateProjector (ψ ω))) J I ∂μ) = _
  rw [← integral_conj]; congr 1; funext ω
  exact congrFun (congrFun (isHermitian_tensorPower k (isHermitian_pureStateProjector _)).eq I) J
theorem trace_ensembleMoment [Fintype d] (hint : ∀ I : Fin k → d,
    Integrable (fun ω ↦ (tensorPower k (pureStateProjector (ψ ω))) I I) μ) :
    (ensembleMoment μ ψ k).trace = ∫ ω, ((pureStateProjector (ψ ω)).trace ^ k) ∂μ := by
  change (∑ I : Fin k → d, ∫ ω, (tensorPower k (pureStateProjector (ψ ω))) I I ∂μ) = _
  rw [← integral_finsetSum Finset.univ fun I _ ↦ hint I]; congr 1; funext ω
  exact trace_tensorPower ..
end EnsembleMoments

section FiniteEnsembleMoments
variable {ι d : Type*} [Fintype ι] (p : ι → ℝ) (ψ : ι → d → ℂ) (k : ℕ)

/-- Finite-ensemble `k`-th moment `\sum_x p_x (|\psi_x\rangle\langle\psi_x|)^{\otimes k}`. -/
def finiteEnsembleMoment (p : ι → ℝ) (ψ : ι → d → ℂ) (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ∑ x : ι, (p x : ℂ) • tensorPower k (pureStateProjector (ψ x))
theorem finiteEnsembleMoment_def : finiteEnsembleMoment p ψ k =
    ∑ x : ι, (p x : ℂ) • tensorPower k (pureStateProjector (ψ x)) := by rfl
@[simp, grind =] theorem finiteEnsembleMoment_apply (I J : Fin k → d) :
    finiteEnsembleMoment p ψ k I J =
      ∑ x : ι, (p x : ℂ) * (tensorPower k (pureStateProjector (ψ x))) I J := by
  simp [finiteEnsembleMoment_def, Matrix.sum_apply]
theorem isHermitian_finiteEnsembleMoment : (finiteEnsembleMoment p ψ k).IsHermitian := by
  rw [Matrix.IsHermitian, finiteEnsembleMoment_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Matrix.conjTranspose_smul,
      (isHermitian_tensorPower k (isHermitian_pureStateProjector _)).eq]; simp
theorem posSemidef_finiteEnsembleMoment [Finite d] {p : ι → ℝ} (hp : ∀ x, 0 ≤ p x)
    (ψ : ι → d → ℂ) (k : ℕ) : (finiteEnsembleMoment p ψ k).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun x _ ↦
    (posSemidef_tensorPower k (posSemidef_pureStateProjector (ψ x))).smul
      (ofReal_nonneg_complex (hp x))
theorem trace_finiteEnsembleMoment [Fintype d] : (finiteEnsembleMoment p ψ k).trace =
    ∑ x : ι, (p x : ℂ) * ((pureStateProjector (ψ x)).trace ^ k) := by
  simp only [finiteEnsembleMoment_def, Matrix.trace_sum, Matrix.trace_smul, trace_tensorPower,
    smul_eq_mul]

/-- Average state `\sum_x p_x |\psi_x\rangle\langle\psi_x|` of a discrete pure-state ensemble. -/
def ensembleAverageState (p : ι → ℝ) (ψ : ι → d → ℂ) : Matrix d d ℂ :=
  ∑ x : ι, (p x : ℂ) • pureStateProjector (ψ x)
theorem ensembleAverageState_def :
    ensembleAverageState p ψ = ∑ x : ι, (p x : ℂ) • pureStateProjector (ψ x) := by rfl
@[simp, grind =] theorem ensembleAverageState_apply (i j : d) :
    ensembleAverageState p ψ i j = ∑ x : ι, (p x : ℂ) * pureStateProjector (ψ x) i j := by
  simp [ensembleAverageState_def, Matrix.sum_apply]
theorem finiteEnsembleMoment_one_submatrix : (finiteEnsembleMoment p ψ 1).submatrix
    (Equiv.funUnique (Fin 1) d).symm (Equiv.funUnique (Fin 1) d).symm = ensembleAverageState p ψ :=
  by ext; simp [finiteEnsembleMoment_apply, ensembleAverageState_apply, tensorPower_apply]
end FiniteEnsembleMoments

/-! ### 2. POVMs, accessible information, and subentropy -/

section POVMAndAccessibleInfo
variable {ι m d : Type*} [Fintype ι] [Fintype m]

/-- A finite POVM: positive semidefinite effects summing to `1`. -/
def IsPOVM [DecidableEq d] (M : m → Matrix d d ℂ) : Prop := (∀ y, (M y).PosSemidef) ∧ (∑ y, M y) = 1
theorem isPOVM_def [DecidableEq d] (M : m → Matrix d d ℂ) :
    IsPOVM M ↔ (∀ y, (M y).PosSemidef) ∧ (∑ y, M y) = 1 := by rfl
theorem IsPOVM.posSemidef [DecidableEq d] {M : m → Matrix d d ℂ} (hM : IsPOVM M) (y : m) :
    (M y).PosSemidef := hM.1 y
theorem IsPOVM.sum_eq_one [DecidableEq d] {M : m → Matrix d d ℂ} (hM : IsPOVM M) :
    ∑ y, M y = 1 := hM.2

variable [Fintype d]

/-- Born-rule measurement outcome probability `\mathrm{Re}\,\mathrm{Tr}(M_y \rho)`. -/
def povmOutcomeProb (ρ My : Matrix d d ℂ) : ℝ := (My * ρ).trace.re
@[grind =] theorem povmOutcomeProb_def (ρ My : Matrix d d ℂ) :
    povmOutcomeProb ρ My = (My * ρ).trace.re := by rfl
theorem sum_povmOutcomeProb_of_isPOVM [DecidableEq d] {M : m → Matrix d d ℂ} (hM : IsPOVM M)
    (ρ : Matrix d d ℂ) : ∑ y : m, povmOutcomeProb ρ (M y) = ρ.trace.re := by
  simp only [povmOutcomeProb_def, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    hM.sum_eq_one, Matrix.one_mul]

/-- Classical mutual information `I(\mathcal{E} : M)` between an ensemble and a POVM `M`. -/
def ensembleMeasurementMutualInfo (p : ι → ℝ) (ψ : ι → d → ℂ) (M : m → Matrix d d ℂ) : ℝ :=
  ∑ x : ι, ∑ y : m, p x * povmOutcomeProb (pureStateProjector (ψ x)) (M y) *
    Real.log (povmOutcomeProb (pureStateProjector (ψ x)) (M y) /
      povmOutcomeProb (ensembleAverageState p ψ) (M y))
theorem ensembleMeasurementMutualInfo_def (p : ι → ℝ) (ψ : ι → d → ℂ) (M : m → Matrix d d ℂ) :
    ensembleMeasurementMutualInfo p ψ M = ∑ x : ι, ∑ y : m, p x *
      povmOutcomeProb (pureStateProjector (ψ x)) (M y) *
      Real.log (povmOutcomeProb (pureStateProjector (ψ x)) (M y) /
        povmOutcomeProb (ensembleAverageState p ψ) (M y)) := by rfl

/-- Accessible information `\sup_{M \in \mathrm{POVM}} I(\mathcal{E} : M)` of an ensemble. -/
def accessibleInfo [DecidableEq d] (p : ι → ℝ) (ψ : ι → d → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix d d ℂ),
    IsPOVM M ∧ r = ensembleMeasurementMutualInfo p ψ M }
theorem accessibleInfo_def [DecidableEq d] (p : ι → ℝ) (ψ : ι → d → ℂ) :
    accessibleInfo p ψ = sSup { r : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix d d ℂ),
      IsPOVM M ∧ r = ensembleMeasurementMutualInfo p ψ M } := by rfl

end POVMAndAccessibleInfo

/-! ### 3. Canonical Scrooge ensemble and exact / proxy Scrooge `k`-th moments -/

section ScroogeOverlap
variable {d : Type*} [Fintype d]

private lemma dotProduct_star_mulVec_eq_trace_mul (ρ : Matrix d d ℂ) (ψ : d → ℂ) :
    dotProduct (star ψ) (ρ.mulVec ψ) = (ρ * pureStateProjector ψ).trace := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, pureStateProjector_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_tensorPower_pureState (k : ℕ) (K L : Fin k → d) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (tensorPower k (pureStateProjector φ.val.ofLp)) K L)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) :=
  (show Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (tensorPower k (pureStateProjector φ.val.ofLp)) K L) by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact continuous_finsetProd _ fun r _ ↦
      ((EuclideanSpace.proj (K r)).continuous.comp continuous_subtype_val).mul
        (continuous_star.comp ((EuclideanSpace.proj (L r)).continuous.comp
          continuous_subtype_val))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Real overlap `\mathrm{Re}\,\langle\psi|\rho|\psi\rangle` governing Scrooge distortion. -/
def scroogeOverlap (ρ : Matrix d d ℂ) (ψ : d → ℂ) : ℝ := (dotProduct (star ψ) (ρ.mulVec ψ)).re
theorem scroogeOverlap_def (ρ : Matrix d d ℂ) (ψ : d → ℂ) :
    scroogeOverlap ρ ψ = (dotProduct (star ψ) (ρ.mulVec ψ)).re := by rfl
theorem scroogeOverlap_nonneg {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (ψ : d → ℂ) :
    0 ≤ scroogeOverlap ρ ψ := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg ψ)).1
theorem scroogeOverlap_eq_re_trace_mul (ρ : Matrix d d ℂ) (ψ : d → ℂ) :
    scroogeOverlap ρ ψ = (ρ * pureStateProjector ψ).trace.re := by
  rw [scroogeOverlap_def, dotProduct_star_mulVec_eq_trace_mul]

/-- Jozsa–Robb–Wootters subentropy `Q(\sigma)` of a quantum state `σ`
(`arXiv:2601.00266v3`, Sec. II.A Eq. (290); Jozsa–Robb–Wootters 1994), expressed via the
degeneracy-free Haar sphere integral
`D \mathbb{E}_\phi[-\langle\phi|\sigma|\phi\rangle \ln\langle\phi|\sigma|\phi\rangle] -
\sum_{k=2}^D k^{-1}`, which avoids the `main_v8.tex:292` `\lambda_k/(\lambda_k - \lambda_j)`
typo and degenerate-eigenvalue `0/0` singularities. -/
def subentropy (σ : Matrix d d ℂ) : ℝ :=
  (Fintype.card d : ℝ) *
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      -(scroogeOverlap σ φ.val.ofLp * Real.log (scroogeOverlap σ φ.val.ofLp))
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) -
    ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹

theorem subentropy_def (σ : Matrix d d ℂ) :
    subentropy σ = (Fintype.card d : ℝ) *
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
        -(scroogeOverlap σ φ.val.ofLp * Real.log (scroogeOverlap σ φ.val.ofLp))
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) -
      ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹ := by rfl

theorem subentropy_maximallyMixed [DecidableEq d] [Nonempty d] :
    subentropy (((Fintype.card d : ℝ)⁻¹ : ℂ) • (1 : Matrix d d ℂ)) =
      Real.log (Fintype.card d) - ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹ := by
  have hov (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      scroogeOverlap (((Fintype.card d : ℝ)⁻¹ : ℂ) • (1 : Matrix d d ℂ)) φ.val.ofLp =
        (Fintype.card d : ℝ)⁻¹ := by
    rw [scroogeOverlap_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hnorm : dotProduct (star φ.val.ofLp) φ.val.ofLp = 1 := by
      rw [dotProduct]; simp only [Pi.star_apply]
      have hsq : ∑ i : d, ‖φ.val.ofLp i‖ ^ 2 = 1 := by
        have hp := mem_sphere_zero_iff_norm.mp φ.property
        simpa [hp] using (EuclideanSpace.norm_sq_eq φ.val).symm
      calc ∑ i : d, star (φ.val.ofLp i) * φ.val.ofLp i
          = ∑ i : d, ((‖φ.val.ofLp i‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
        _ = 1 := by rw [← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    rw [hnorm, Complex.one_re, mul_one]
  have : Nontrivial (EuclideanSpace ℂ d) := by
    obtain ⟨i₀⟩ := ‹Nonempty d›
    exact ⟨⟨EuclideanSpace.single i₀ 1, 0, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℂ d ↦ v i₀) h⟩⟩
  rw [subentropy_def]
  simp_rw [hov, Real.log_inv, mul_neg, neg_neg, integral_const, probReal_univ, one_smul]
  have hD : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul]

private lemma integral_scroogeOverlap_hermitian [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsHermitian) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, f (scroogeOverlap σ φ.val.ofLp)
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) =
      ∫ x : EuclideanSpace ℝ d, f (∑ i : d, hσ.eigenvalues i * x i)
        ∂TauCeti.Probability.dirichletMeasure (fun _ : d ↦ (1 : ℝ)) := by
  let U : Matrix.unitaryGroup d ℂ := star hσ.eigenvectorUnitary
  let fU := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  let eU : EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℂ d :=
    { toLinearEquiv := fU.toLinearEquiv.restrictScalars ℝ
      norm_map' := fU.norm_map }
  let gU : sphere (0 : EuclideanSpace ℂ d) 1 → sphere (0 : EuclideanSpace ℂ d) 1 :=
    Subtype.map fU fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx
  have hmapU : (uniformSphereMeasure (EuclideanSpace ℂ d)).map gU =
      uniformSphereMeasure (EuclideanSpace ℂ d) := eU.map_uniformSphereMeasure
  have hcomp : (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ f (scroogeOverlap σ φ.val.ofLp)) =
      fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        f (∑ i : d, hσ.eigenvalues i * ‖(gU φ).val i‖ ^ 2) := funext fun φ ↦ by
    dsimp only [gU, Subtype.map_coe]
    congr 1; rw [scroogeOverlap_def]
    let V : Matrix.unitaryGroup d ℂ := hσ.eigenvectorUnitary
    let D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues)
    have hinner : dotProduct (star φ.val.ofLp) (σ.mulVec φ.val.ofLp) =
        ⟪φ.val, Matrix.toEuclideanCLM (𝕜 := ℂ) σ φ.val⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct, Pi.star_apply] using Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hspec : σ = (V : Matrix d d ℂ) * D * (V : Matrix d d ℂ)ᴴ := by
      simpa [V, D, Matrix.star_eq_conjTranspose] using hσ.spectral_theorem
    rw [hinner]; conv_lhs => rw [hspec]
    rw [Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose]
    set ψ : EuclideanSpace ℂ d := Matrix.toEuclideanCLM (𝕜 := ℂ) (V : Matrix d d ℂ)ᴴ φ.val
    rw [show (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) D ψ⟫_ℂ).re =
        (⟪Matrix.toEuclideanCLM (𝕜 := ℂ) D ψ, ψ⟫_ℂ).re by rw [← inner_conj_symm, Complex.conj_re]]
    have hψ : ψ = fU φ.val := by
      ext i; simp [ψ, fU, U, V, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
        Matrix.star_eq_conjTranspose]
    have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℂ) hσ.eigenvalues ψ
    simpa [D, Function.comp_def, hψ, mul_comm] using hdiag
  have hmeas_sphere : Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      f (∑ i : d, hσ.eigenvalues i * ‖ψ.val i‖ ^ 2)) := by fun_prop
  have hmeas_dir : Continuous (fun x : EuclideanSpace ℝ d ↦
      f (∑ i : d, hσ.eigenvalues i * x i)) := by fun_prop
  rw [hcomp, ← MeasureTheory.integral_map (by fun_prop) hmeas_sphere.aestronglyMeasurable,
    hmapU, ← map_norm_sq_uniformSphereMeasure,
    MeasureTheory.integral_map (by fun_prop) hmeas_dir.aestronglyMeasurable]

/-- For any density matrix `σ` with distinct eigenvalues, `subentropy σ` equals the
Jozsa–Robb–Wootters (1994) eigenvalue formula
`-\sum_j \lambda_j \ln \lambda_j \prod_{k \neq j} \lambda_j / (\lambda_j - \lambda_k)`. -/
theorem IsHermitian.subentropy_eq [DecidableEq d] {σ : Matrix d d ℂ} (hσ : σ.IsHermitian)
    (hpos : σ.PosSemidef) (htr : σ.trace = 1) (hinj : Function.Injective hσ.eigenvalues) :
    subentropy σ = -∑ j : d, hσ.eigenvalues j * Real.log (hσ.eigenvalues j) *
      ∏ k ∈ Finset.univ.erase j,
        (hσ.eigenvalues j / (hσ.eigenvalues j - hσ.eigenvalues k)) := by
  have : Nonempty d := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have h0 : σ.trace = 0 := by simp [Matrix.trace]
    rw [h0] at htr; exact zero_ne_one htr
  have hsum_a : ∑ j : d, hσ.eigenvalues j = 1 := by
    have htr_re : σ.trace.re = 1 := by rw [htr, Complex.one_re]
    have hspec : (∑ j : d, (hσ.eigenvalues j : ℂ)) = σ.trace := hσ.trace_eq_sum_eigenvalues.symm
    have hre := congrArg Complex.re hspec
    simpa [Complex.re_sum, htr_re] using hre
  have hf : Continuous (fun x : ℝ ↦ -(x * Real.log x)) := Real.continuous_mul_log.neg
  rw [subentropy_def, integral_scroogeOverlap_hermitian hσ hf]
  exact subentropy_dirichlet_eq_eigenvalue_formula
    (fun j ↦ hpos.eigenvalues_nonneg j) hsum_a hinj


/-- Scrooge distortion density weight `D \langle\psi|\rho|\psi\rangle`. -/
def scroogeWeight (ρ : Matrix d d ℂ) (ψ : d → ℂ) : ℝ := (Fintype.card d : ℝ) * scroogeOverlap ρ ψ
theorem scroogeWeight_def (ρ : Matrix d d ℂ) (ψ : d → ℂ) :
    scroogeWeight ρ ψ = (Fintype.card d : ℝ) * scroogeOverlap ρ ψ := by rfl
theorem scroogeWeight_nonneg {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (ψ : d → ℂ) :
    0 ≤ scroogeWeight ρ ψ := mul_nonneg (Nat.cast_nonneg _) (scroogeOverlap_nonneg hρ ψ)

/-- Integrating `scroogeWeight ρ φ` over `uniformSphereMeasure` equals `ρ.trace` for PSD `ρ`. -/
theorem integral_scroogeWeight_eq_trace [Nonempty d] {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (scroogeWeight ρ φ.val.ofLp : ℂ)
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) = ρ.trace := by
  classical
  have hreal (φ : sphere (0 : EuclideanSpace ℂ d) 1) : (scroogeWeight ρ φ.val.ofLp : ℂ) =
      (Fintype.card d : ℂ) * ∑ i : d, ∑ j : d, ρ i j * (φ.val j * star (φ.val i)) := by
    rw [scroogeWeight_def, scroogeOverlap_def, Complex.ofReal_mul, Complex.ofReal_natCast]; congr 1
    rw [show ((dotProduct (star φ.val.ofLp) (ρ.mulVec φ.val.ofLp)).re : ℂ) =
        dotProduct (star φ.val.ofLp) (ρ.mulVec φ.val.ofLp) from Complex.ext rfl
          (by simpa using (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg φ.val.ofLp)).2),
      dotProduct_star_mulVec_eq_trace_mul]
    simp [Matrix.trace, Matrix.mul_apply, pureStateProjector_apply]
  have hentry (i j : d) : ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, φ.val j * star (φ.val i)
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) = if j = i then (Fintype.card d : ℂ)⁻¹ else 0 := by
    have h := congrFun (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState
      (d := d) 1) (fun _ ↦ j)) (fun _ ↦ i)
    simp only [Matrix.of_apply, Fin.prod_univ_one, Matrix.haarStateMoment_apply,
      Matrix.symSubspaceDim_one_right, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      Fintype.sum_unique, funext_iff, Fin.forall_fin_one] at h; simpa [mul_ite] using h
  have hint (i j : d) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ρ i j * (φ.val j * star (φ.val i))) (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
    simpa [tensorPower_apply, pureStateProjector_apply] using
      (integrable_tensorPower_pureState 1 (fun _ ↦ j) (fun _ ↦ i)).const_mul (ρ i j)
  simp_rw [hreal, integral_const_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j, show
    (∑ i : d, ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, ∑ j : d, ρ i j * (φ.val j * star (φ.val i))
      ∂uniformSphereMeasure (EuclideanSpace ℂ d)) = ρ.trace * (Fintype.card d : ℂ)⁻¹ by
    rw [Matrix.trace, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    simp_rw [integral_const_mul, hentry, mul_ite, mul_zero]; simp [Finset.sum_ite_eq'],
    mul_comm ρ.trace, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
    one_mul]
end ScroogeOverlap

section ScroogeEnsembleMoments
variable {d : Type*} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) (ψ φ : d → ℂ) (k : ℕ)

/-- Operator square root `\sqrt{\rho} = CFC.sqrt ρ`. -/
def sqrtDensity (ρ : Matrix d d ℂ) : Matrix d d ℂ := CFC.sqrt ρ
theorem sqrtDensity_def : sqrtDensity ρ = CFC.sqrt ρ := by rfl
theorem posSemidef_sqrtDensity : (sqrtDensity ρ).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
theorem isHermitian_sqrtDensity : (sqrtDensity ρ).IsHermitian :=
  (posSemidef_sqrtDensity ρ).isHermitian
@[simp] theorem conjTranspose_sqrtDensity :
    (sqrtDensity ρ)ᴴ = sqrtDensity ρ := (isHermitian_sqrtDensity ρ).eq
theorem sqrtDensity_mul_self {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    sqrtDensity ρ * sqrtDensity ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg

/-- Unnormalized Scrooge-distorted state vector `\sqrt{\rho} |\psi\rangle`. -/
def scroogeDistortVec (ρ : Matrix d d ℂ) (ψ : d → ℂ) : d → ℂ := (sqrtDensity ρ).mulVec ψ
theorem scroogeDistortVec_def : scroogeDistortVec ρ ψ = (sqrtDensity ρ).mulVec ψ := by rfl
@[simp, grind =] theorem scroogeDistortVec_apply (i : d) :
    scroogeDistortVec ρ ψ i = ((sqrtDensity ρ).mulVec ψ) i := by rfl
theorem pureStateProjector_scroogeDistortVec : pureStateProjector (scroogeDistortVec ρ ψ) =
    sqrtDensity ρ * pureStateProjector ψ * sqrtDensity ρ := by
  ext i j; simp only [pureStateProjector_apply, scroogeDistortVec_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show star (sqrtDensity ρ j l) = sqrtDensity ρ l j by
    rw [← Matrix.conjTranspose_apply, conjTranspose_sqrtDensity]]; ring
theorem scroogeOverlap_eq_norm_sq_scroogeDistortVec {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef)
    (ψ : d → ℂ) : scroogeOverlap ρ ψ = ∑ i : d, ‖scroogeDistortVec ρ ψ i‖ ^ 2 := by
  rw [← re_trace_pureStateProjector, pureStateProjector_scroogeDistortVec, sqrtDensity_def,
    hρ.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm, scroogeOverlap_eq_re_trace_mul]

/-- Normalized Scrooge state `\sqrt{\rho}|\psi\rangle / \sqrt{\langle\psi|\rho|\psi\rangle}`. -/
def scroogeState (ρ : Matrix d d ℂ) (ψ : d → ℂ) : d → ℂ :=
  ((Real.sqrt (scroogeOverlap ρ ψ))⁻¹ : ℂ) • scroogeDistortVec ρ ψ
theorem scroogeState_def :
    scroogeState ρ ψ = ((Real.sqrt (scroogeOverlap ρ ψ))⁻¹ : ℂ) • scroogeDistortVec ρ ψ := by rfl
@[simp, grind =] theorem scroogeState_apply (i : d) : scroogeState ρ ψ i =
    ((Real.sqrt (scroogeOverlap ρ ψ))⁻¹ : ℂ) * scroogeDistortVec ρ ψ i := by rfl
theorem pureStateProjector_scroogeState {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (ψ : d → ℂ) :
    pureStateProjector (scroogeState ρ ψ) =
      ((scroogeOverlap ρ ψ)⁻¹ : ℂ) • (sqrtDensity ρ * pureStateProjector ψ * sqrtDensity ρ) := by
  rw [scroogeState_def, ← Complex.ofReal_inv, pureStateProjector_smul,
    pureStateProjector_scroogeDistortVec, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (scroogeOverlap_nonneg hρ ψ), Complex.ofReal_inv]

/-- Rational Scrooge moment integrand. -/
def scroogeIntegrand (ρ : Matrix d d ℂ) (k : ℕ) (φ : d → ℂ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ((Fintype.card d : ℂ) * (scroogeOverlap ρ φ : ℂ) ^ (1 - (k : ℤ))) •
    tensorPower k (sqrtDensity ρ * pureStateProjector φ * sqrtDensity ρ)
theorem scroogeIntegrand_def : scroogeIntegrand ρ k φ =
    ((Fintype.card d : ℂ) * (scroogeOverlap ρ φ : ℂ) ^ (1 - (k : ℤ))) •
      tensorPower k (sqrtDensity ρ * pureStateProjector φ * sqrtDensity ρ) := by rfl
@[simp, grind =] theorem scroogeIntegrand_apply (I J : Fin k → d) : scroogeIntegrand ρ k φ I J =
    ((Fintype.card d : ℂ) * (scroogeOverlap ρ φ : ℂ) ^ (1 - (k : ℤ))) *
      (tensorPower k (sqrtDensity ρ * pureStateProjector φ * sqrtDensity ρ)) I J := by rfl
theorem scroogeWeight_smul_tensorPower_scroogeState {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef)
    (k : ℕ) (φ : d → ℂ) :
    (scroogeWeight ρ φ : ℂ) • tensorPower k (pureStateProjector (scroogeState ρ φ)) =
      scroogeIntegrand ρ k φ := by
  by_cases hφ : scroogeOverlap ρ φ = 0
  · rw [scroogeWeight_def, scroogeIntegrand_def, hφ, mul_zero, Complex.ofReal_zero, zero_smul]
    cases k with
    | zero => simp
    | succ k =>
      have hvec : scroogeDistortVec ρ φ = 0 := by
        have hsum := scroogeOverlap_eq_norm_sq_scroogeDistortVec hρ φ; rw [hφ] at hsum; ext i
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          sq_nonneg _).mp hsum.symm i (Finset.mem_univ i)))
      rw [show sqrtDensity ρ * pureStateProjector φ * sqrtDensity ρ = 0 by
        rw [← pureStateProjector_scroogeDistortVec, hvec, pureStateProjector_zero]]
      ext; simp [tensorPower_apply, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1)))]
  · set w : ℂ := (scroogeOverlap ρ φ : ℂ); have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
    rw [scroogeWeight_def, Complex.ofReal_mul, Complex.ofReal_natCast,
      pureStateProjector_scroogeState hρ φ, tensorPower_smul, smul_smul, scroogeIntegrand_def]
    congr 1; change (Fintype.card d : ℂ) * w * w⁻¹ ^ k = (Fintype.card d : ℂ) * w ^ (1 - (k : ℤ))
    rw [mul_assoc, sub_eq_add_neg, zpow_add₀ hw, zpow_one, zpow_neg, zpow_natCast, inv_pow]

/-- Canonical Scrooge `k`-th moment averaged over `uniformSphereMeasure (EuclideanSpace ℂ d)`. -/
def scroogeMoment (ρ : Matrix d d ℂ) (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.of fun I J ↦ ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (scroogeWeight ρ φ.val.ofLp : ℂ) *
    (tensorPower k (pureStateProjector (scroogeState ρ φ.val.ofLp))) I J
    ∂uniformSphereMeasure (EuclideanSpace ℂ d)
theorem scroogeMoment_def : scroogeMoment ρ k = Matrix.of fun I J ↦
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (scroogeWeight ρ φ.val.ofLp : ℂ) *
      (tensorPower k (pureStateProjector (scroogeState ρ φ.val.ofLp))) I J
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by rfl
@[simp, grind =] theorem scroogeMoment_apply (I J : Fin k → d) : scroogeMoment ρ k I J =
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (scroogeWeight ρ φ.val.ofLp : ℂ) *
      (tensorPower k (pureStateProjector (scroogeState ρ φ.val.ofLp))) I J
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by rfl
theorem isHermitian_scroogeMoment : (scroogeMoment ρ k).IsHermitian := by
  ext I J; change (starRingEnd ℂ) (∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
    (scroogeWeight ρ φ.val.ofLp : ℂ) * (tensorPower k (pureStateProjector _)) J I ∂_) = _
  rw [← integral_conj]; congr 1; funext φ; rw [map_mul, Complex.conj_ofReal]; congr 1
  exact congrFun (congrFun (isHermitian_tensorPower k (isHermitian_pureStateProjector _)).eq I) J
theorem scroogeMoment_eq_integral_scroogeIntegrand {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    scroogeMoment ρ k = Matrix.of fun I J ↦ ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      scroogeIntegrand ρ k φ.val.ofLp I J ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by
  ext I J; simp only [scroogeMoment_apply, Matrix.of_apply]; congr 1; funext φ
  exact congrFun (congrFun (scroogeWeight_smul_tensorPower_scroogeState hρ k φ.val.ofLp) I) J
theorem scroogeMoment_inv_card_smul_one [Nonempty d] (k : ℕ) :
    scroogeMoment ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) k = Matrix.haarStateMoment d k := by
  set c : ℝ := (Fintype.card d : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsqrt : sqrtDensity (c • (1 : Matrix d d ℂ)) = (Real.sqrt c : ℝ) • (1 : Matrix d d ℂ) := by
    rw [sqrtDensity_def, CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul hc.le).nonneg
      (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c)).nonneg, smul_mul_smul_comm,
      Real.mul_self_sqrt hc.le, mul_one]
  rw [← Matrix.integral_uniformSphereMeasure_tensorPower_pureState k, scroogeMoment_def]
  ext I J; simp only [Matrix.of_apply]; congr 1; funext φ
  have hov : scroogeOverlap (c • (1 : Matrix d d ℂ)) φ.val.ofLp = c := by
    rw [scroogeOverlap_eq_re_trace_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, re_trace_pureStateProjector,
      ← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp φ.2, one_pow, mul_one]
  have hw : scroogeWeight (c • (1 : Matrix d d ℂ)) φ.val.ofLp = 1 := by
    rw [scroogeWeight_def, hov, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  have hst : scroogeState (c • (1 : Matrix d d ℂ)) φ.val.ofLp = φ.val.ofLp := by
    rw [scroogeState_def, scroogeDistortVec_def, hsqrt, hov, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne',
      Complex.ofReal_one, one_mul]
  rw [hw, hst, Complex.ofReal_one, one_mul, tensorPower_apply]; rfl

/-- Unnormalized proxy Scrooge `k`-th moment `D^k √ρ^{⊗ k} ρ_Haar^{(k)} √ρ^{⊗ k}`. -/
def unnormalizedScroogeMoment (ρ : Matrix d d ℂ) (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ((Fintype.card d : ℂ) ^ k) •
    (tensorPower k (sqrtDensity ρ) * Matrix.haarStateMoment d k * tensorPower k (sqrtDensity ρ))
theorem unnormalizedScroogeMoment_def : unnormalizedScroogeMoment ρ k = ((Fintype.card d : ℂ) ^ k) •
    (tensorPower k (sqrtDensity ρ) * Matrix.haarStateMoment d k *
      tensorPower k (sqrtDensity ρ)) := by rfl
theorem unnormalizedScroogeMoment_eq_mul_haarStateMoment {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef)
    (k : ℕ) : unnormalizedScroogeMoment ρ k =
      ((Fintype.card d : ℂ) ^ k) • (tensorPower k ρ * Matrix.haarStateMoment d k) := by
  rw [unnormalizedScroogeMoment_def]; congr 1
  have hcomm : Matrix.haarStateMoment d k * tensorPower k (sqrtDensity ρ) =
      tensorPower k (sqrtDensity ρ) * Matrix.haarStateMoment d k := by
    rw [Matrix.haarStateMoment_def, Matrix.smul_mul, Matrix.mul_smul, tensorPower_def,
      Matrix.commute_symSubspaceProj_piKronecker]
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, tensorPower_mul, sqrtDensity_mul_self hρ]
theorem unnormalizedScroogeMoment_eq_integral [Nonempty d] :
    unnormalizedScroogeMoment ρ k = Matrix.of fun I J ↦ ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      (tensorPower k (pureStateProjector
        ((Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec ρ φ.val.ofLp))) I J
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by
  set S := tensorPower k (sqrtDensity ρ)
  have hhaar (K L : Fin k → d) : ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      (tensorPower k (pureStateProjector φ.val.ofLp)) K L
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) = Matrix.haarStateMoment d k K L := by
    simpa only [Matrix.of_apply, tensorPower_apply, pureStateProjector_apply] using congrFun
      (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState (d := d) k) K) L
  ext I J
  have hpt (φ : sphere (0 : EuclideanSpace ℂ d) 1) : (tensorPower k (pureStateProjector
      ((Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec ρ φ.val.ofLp))) I J =
      ((Fintype.card d : ℂ) ^ k) * ∑ K : Fin k → d, ∑ L : Fin k → d,
        S I K * ((tensorPower k (pureStateProjector φ.val.ofLp)) K L * S L J) := by
    rw [pureStateProjector_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), pureStateProjector_scroogeDistortVec, tensorPower_smul,
      Complex.ofReal_natCast, ← tensorPower_mul, ← tensorPower_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1; simp only [S, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [Matrix.of_apply, hpt, integral_const_mul]
  rw [integral_finsetSum _ fun K _ ↦ integrable_finsetSum _ fun L _ ↦
    ((integrable_tensorPower_pureState k K L).mul_const (S L J)).const_mul (S I K),
    unnormalizedScroogeMoment_def, Matrix.smul_apply, smul_eq_mul]; congr 1
  simp only [S, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [integral_finsetSum _ fun L _ ↦
    ((integrable_tensorPower_pureState k K L).mul_const (S L J)).const_mul (S I K)]
  exact Finset.sum_congr rfl fun L _ ↦ by rw [integral_const_mul, integral_mul_const, hhaar]; ring
theorem isHermitian_unnormalizedScroogeMoment : (unnormalizedScroogeMoment ρ k).IsHermitian := by
  rw [Matrix.IsHermitian, unnormalizedScroogeMoment_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_tensorPower k (isHermitian_sqrtDensity ρ)).eq,
    Matrix.conjTranspose_haarStateMoment, Matrix.mul_assoc]; congr 1; simp
theorem posSemidef_unnormalizedScroogeMoment : (unnormalizedScroogeMoment ρ k).PosSemidef := by
  rw [unnormalizedScroogeMoment_def]
  have hM := (Matrix.posSemidef_haarStateMoment (d := d) k).mul_mul_conjTranspose_same
    (tensorPower k (sqrtDensity ρ))
  rw [(isHermitian_tensorPower k (isHermitian_sqrtDensity ρ)).eq] at hM
  rw [show (Fintype.card d : ℂ) ^ k = (((Fintype.card d : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl]
  exact hM.smul (ofReal_nonneg_complex (by positivity))
end ScroogeEnsembleMoments

/-! ### 4. Schatten norms, ideal/rank inequalities, Scrooge designs, and Markov bound -/

section NormsAndScroogeDesigns
variable {n d : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ)

/-- Trace norm (Schatten `1`-norm) `\|A\|_1`. -/
def traceNorm (A : Matrix n n ℂ) : ℝ := Matrix.schattenNorm 1 A
theorem traceNorm_def : traceNorm A = Matrix.schattenNorm 1 A := by rfl
theorem traceNorm_nonneg : 0 ≤ traceNorm A := Matrix.schattenNorm_nonneg 1 A
@[simp] theorem traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 :=
  Matrix.schattenNorm_zero zero_lt_one
@[simp] theorem traceNorm_eq_zero_iff {A : Matrix n n ℂ} : traceNorm A = 0 ↔ A = 0 :=
  Matrix.schattenNorm_eq_zero_iff zero_lt_one
theorem traceNorm_smul (c : ℂ) (A : Matrix n n ℂ) : traceNorm (c • A) = ‖c‖ * traceNorm A :=
  Matrix.schattenNorm_smul zero_lt_one c A
@[simp] theorem traceNorm_neg : traceNorm (-A) = traceNorm A := by
  rw [← neg_one_smul ℂ A, traceNorm_smul, norm_neg, norm_one, one_mul]
@[simp] theorem traceNorm_conjTranspose : traceNorm Aᴴ = traceNorm A :=
  Matrix.schattenNorm_conjTranspose zero_lt_one A
theorem traceNorm_add_le : traceNorm (A + B) ≤ traceNorm A + traceNorm B :=
  Matrix.schattenNorm_add_le le_rfl A B
theorem traceNorm_sub_comm : traceNorm (A - B) = traceNorm (B - A) := by
  rw [← neg_sub B A, traceNorm_neg]
theorem traceNorm_sub_le : traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using traceNorm_add_le (A - B) (B - C)

/-- Trace distance `\frac{1}{2} \|A - B\|_1`. -/
def traceDist (A B : Matrix n n ℂ) : ℝ := (1 / 2 : ℝ) * traceNorm (A - B)
theorem traceDist_def : traceDist A B = (1 / 2 : ℝ) * traceNorm (A - B) := by rfl
theorem traceDist_nonneg : 0 ≤ traceDist A B := mul_nonneg (by positivity) (traceNorm_nonneg _)
@[simp] theorem traceDist_self : traceDist A A = 0 := by simp [traceDist_def]
@[simp] theorem traceDist_eq_zero_iff {A B : Matrix n n ℂ} : traceDist A B = 0 ↔ A = B := by
  rw [traceDist_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    traceNorm_eq_zero_iff, sub_eq_zero]
theorem traceDist_comm : traceDist A B = traceDist B A := by
  simp [traceDist_def, traceNorm_sub_comm]
theorem traceDist_triangle : traceDist A C ≤ traceDist A B + traceDist B C := by
  rw [traceDist_def, traceDist_def, traceDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (traceNorm_sub_le A B C) (by positivity)

/-- Hilbert–Schmidt norm (Schatten `2`-norm) `\|A\|_2`. -/
def hsNorm (A : Matrix n n ℂ) : ℝ := Matrix.schattenNorm 2 A
theorem hsNorm_def : hsNorm A = Matrix.schattenNorm 2 A := by rfl
theorem hsNorm_nonneg : 0 ≤ hsNorm A := Matrix.schattenNorm_nonneg 2 A
@[simp] theorem hsNorm_zero : hsNorm (0 : Matrix n n ℂ) = 0 := Matrix.schattenNorm_zero zero_lt_two
@[simp] theorem hsNorm_eq_zero_iff {A : Matrix n n ℂ} : hsNorm A = 0 ↔ A = 0 :=
  Matrix.schattenNorm_eq_zero_iff zero_lt_two
theorem hsNorm_smul (c : ℂ) (A : Matrix n n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A :=
  Matrix.schattenNorm_smul zero_lt_two c A
@[simp] theorem hsNorm_neg : hsNorm (-A) = hsNorm A := by
  rw [← neg_one_smul ℂ A, hsNorm_smul, norm_neg, norm_one, one_mul]
theorem hsNorm_add_le : hsNorm (A + B) ≤ hsNorm A + hsNorm B :=
  Matrix.schattenNorm_add_le one_le_two A B
theorem hsNorm_sub_le : hsNorm (A - C) ≤ hsNorm (A - B) + hsNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using hsNorm_add_le (A - B) (B - C)
theorem hsNorm_sq : hsNorm A ^ 2 = (Aᴴ * A).trace.re :=
  Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul A
theorem hsNorm_sq_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hsNorm A ^ 2 = (A * A).trace.re := by rw [hsNorm_sq, hA.eq]
theorem hsNorm_le_traceNorm : hsNorm A ≤ traceNorm A :=
  Matrix.schattenNorm_anti_left zero_lt_one one_le_two A

/-- Hilbert–Schmidt distance `\frac{1}{2} \|A - B\|_2`. -/
def hsDist (A B : Matrix n n ℂ) : ℝ := (1 / 2 : ℝ) * hsNorm (A - B)
theorem hsDist_def : hsDist A B = (1 / 2 : ℝ) * hsNorm (A - B) := by rfl
theorem hsDist_nonneg : 0 ≤ hsDist A B := mul_nonneg (by positivity) (hsNorm_nonneg _)
@[simp] theorem hsDist_self : hsDist A A = 0 := by simp [hsDist_def]
@[simp] theorem hsDist_eq_zero_iff {A B : Matrix n n ℂ} : hsDist A B = 0 ↔ A = B := by
  rw [hsDist_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    hsNorm_eq_zero_iff, sub_eq_zero]
theorem hsDist_comm : hsDist A B = hsDist B A := by
  rw [hsDist_def, hsDist_def, ← neg_sub B A, hsNorm_neg]
theorem hsDist_triangle : hsDist A C ≤ hsDist A B + hsDist B C := by
  rw [hsDist_def, hsDist_def, hsDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hsNorm_sub_le A B C) (by positivity)

/-- Euclidean operator norm (Schatten `∞`-norm) `\|A\|_\infty`. -/
def opNorm (A : Matrix n n ℂ) : ℝ := ‖A‖
theorem opNorm_def : opNorm A = ‖A‖ := by rfl
theorem opNorm_nonneg : 0 ≤ opNorm A := norm_nonneg A
theorem opNorm_le_hsNorm : opNorm A ≤ hsNorm A := Matrix.l2_opNorm_le_schattenNorm zero_lt_two A
theorem opNorm_le_traceNorm : opNorm A ≤ traceNorm A :=
  Matrix.l2_opNorm_le_schattenNorm zero_lt_one A
theorem traceNorm_le_sqrt_card_mul_hsNorm :
    traceNorm A ≤ Real.sqrt (Fintype.card n) * hsNorm A := by
  rw [traceNorm_def, hsNorm_def, Matrix.schattenNorm_one]
  simpa [show Real.sqrt (∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ 2) =
      Matrix.schattenNorm 2 A by
    rw [← Matrix.schattenNorm_two_sq A, Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 A)]] using
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (Fintype.card n))) (fun _ ↦ (1 : ℝ))
      (fun i ↦ A.toEuclideanLin.singularValues i)

private lemma traceNorm_eq_tauCeti (X : Matrix n n ℂ) : traceNorm X =
    TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n) 1
      X.toEuclideanLin := by
  simpa [traceNorm_def] using Matrix.schattenNorm_eq_tauCeti_schatten (p := 1) ENNReal.one_ne_top X

theorem traceNorm_mul_le_opNorm_mul_traceNorm : traceNorm (A * B) ≤ opNorm A * traceNorm B := by
  rw [traceNorm_eq_tauCeti, traceNorm_eq_tauCeti, opNorm_def, show (A * B).toEuclideanLin =
    A.toEuclideanLin ∘ₗ B.toEuclideanLin from Matrix.toLpLin_mul_same 2 A B]
  exact TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_left 1 A.toEuclideanLin
    B.toEuclideanLin fun y ↦ A.l2_opNorm_mulVec y
theorem traceNorm_mul_le_traceNorm_mul_opNorm : traceNorm (A * B) ≤ traceNorm A * opNorm B := by
  rw [traceNorm_eq_tauCeti, traceNorm_eq_tauCeti, opNorm_def, show (A * B).toEuclideanLin =
    A.toEuclideanLin ∘ₗ B.toEuclideanLin from Matrix.toLpLin_mul_same 2 A B, mul_comm]
  exact TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right 1 A.toEuclideanLin
    B.toEuclideanLin (norm_nonneg B) fun x ↦ B.l2_opNorm_mulVec x
theorem traceNorm_mul_mul_le : traceNorm (A * B * C) ≤ opNorm A * traceNorm B * opNorm C :=
  (traceNorm_mul_le_traceNorm_mul_opNorm (A * B) C).trans
    (mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_mul_traceNorm A B) (opNorm_nonneg C))
theorem traceNorm_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  rw [traceNorm_def, Matrix.schattenNorm_eq_re_trace_rpow 1 A, Matrix.abs_of_posSemidef hA,
    CFC.rpow_one A hA.nonneg, div_one, Real.rpow_one]; rfl
theorem traceNorm_pureStateProjector (ψ : n → ℂ) :
    traceNorm (pureStateProjector ψ) = ∑ i : n, ‖ψ i‖ ^ 2 := by
  rw [traceNorm_of_posSemidef (posSemidef_pureStateProjector ψ), re_trace_pureStateProjector]
theorem traceNorm_tensorPower_pureStateProjector (k : ℕ) (ψ : n → ℂ) :
    traceNorm (tensorPower k (pureStateProjector ψ)) = (∑ i : n, ‖ψ i‖ ^ 2) ^ k := by
  rw [traceNorm_of_posSemidef (posSemidef_tensorPower k (posSemidef_pureStateProjector ψ)),
    trace_tensorPower, trace_pureStateProjector, show (∑ i : n, (‖ψ i‖ ^ 2 : ℂ)) ^ k =
      (((∑ i : n, ‖ψ i‖ ^ 2) ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

private lemma trace_eq_sum_inner_orthonormalBasis (A : Matrix n n ℂ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    A.trace = ∑ i : ι, ⟪b i, A.toEuclideanLin (b i)⟫_ℂ := by
  rw [← LinearMap.trace_eq_sum_inner A.toEuclideanLin b,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

theorem norm_trace_le_traceNorm : ‖A.trace‖ ≤ traceNorm A := by
  let v := A.toEuclideanLin.rightSingularBasis
  rw [trace_eq_sum_inner_orthonormalBasis A v, traceNorm_def, Matrix.schattenNorm_one]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
    (norm_inner_le_norm _ _).trans_eq <| by
      rw [v.orthonormal.1 i, one_mul, LinearMap.norm_apply_rightSingularBasis]).trans_eq
    (Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp)
theorem norm_trace_mul_le_traceNorm_mul_opNorm : ‖(A * B).trace‖ ≤ traceNorm A * opNorm B :=
  (norm_trace_le_traceNorm (A * B)).trans (traceNorm_mul_le_traceNorm_mul_opNorm A B)

private lemma exists_unitary_trace_mul_eq_traceNorm (A : Matrix n n ℂ) :
    ∃ U : Matrix.unitaryGroup n ℂ, (U.1 * A).trace = (traceNorm A : ℂ) := by
  let T := A.toEuclideanLin; let v := T.rightSingularBasis; let e := EuclideanSpace.basisFun n ℂ
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let Ulin := w.equiv v (Equiv.refl _)
  let U : Matrix.unitaryGroup n ℂ :=
    ⟨Ulin.toMatrix e.toBasis e.toBasis, Ulin.toMatrix_mem_unitaryGroup e e⟩
  refine ⟨U, ?_⟩
  have hUA : (U.1 * A).toEuclideanLin = Ulin.toLinearEquiv.toLinearMap ∘ₗ T := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul (v₂ := e.toBasis),
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact congrArg (· ∘ₗ T) (Matrix.toLin_toMatrix e.toBasis e.toBasis _)
  have hterm (i) : ⟪v i, (U.1 * A).toEuclideanLin (v i)⟫_ℂ = (T.singularValues i : ℂ) := by
    rw [hUA, LinearMap.comp_apply, T.apply_rightSingularBasis i]
    rcases eq_or_ne (T.singularValues i) 0 with hσ | hσ
    · simp [hσ]
    · rw [← hw i i rfl hσ, map_smul, show Ulin.toLinearEquiv.toLinearMap (w i) = v i by
        change w.equiv v (Equiv.refl _) (w i) = v i; simp,
        inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i]; simp
  rw [trace_eq_sum_inner_orthonormalBasis (U.1 * A) v, traceNorm_def, Matrix.schattenNorm_one,
    Complex.ofReal_sum, Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp [T]

private lemma traceNorm_sum_le {ι : Type*} (s : Finset ι) (g : ι → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, traceNorm (g i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Bochner-integral triangle inequality `\|∫ f(ω) dμ\|_1 ≤ ∫ \|f(ω)\|_1 dμ`. -/
theorem traceNorm_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Matrix n n ℂ) (hf : ∀ i j, Integrable (fun ω ↦ f ω i j) μ) :
    traceNorm (Matrix.of fun i j ↦ ∫ ω, f ω i j ∂μ) ≤ ∫ ω, traceNorm (f ω) ∂μ := by
  set M : Matrix n n ℂ := Matrix.of fun i j ↦ ∫ ω, f ω i j ∂μ
  obtain ⟨U, hU⟩ := exists_unitary_trace_mul_eq_traceNorm M
  have hU_op : opNorm U.1 ≤ 1 := by
    rw [opNorm_def, Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [one_mul] using le_of_eq (ContinuousLinearMap.norm_map_of_mem_unitary
        (Unitary.map_mem (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) U.2) x)
  have htr_eq : (U.1 * M).trace = ∫ ω, (U.1 * f ω).trace ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M, Matrix.of_apply]; symm
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hf j i).const_mul (U.1 i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hf j i).const_mul (U.1 i j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hcont : Continuous (traceNorm : Matrix n n ℂ → ℝ) := by
    refine (LipschitzWith.of_dist_le_mul (K := (Fintype.card n : NNReal)) fun A B ↦ ?_).continuous
    have h1 := traceNorm_add_le (A - B) B; rw [sub_add_cancel] at h1
    have h2 := traceNorm_add_le (B - A) A; rw [sub_add_cancel, traceNorm_sub_comm] at h2
    have hdiff : |traceNorm A - traceNorm B| ≤ traceNorm (A - B) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [Real.dist_eq, dist_eq_norm]
    exact hdiff.trans (by simpa [traceNorm_def] using
      Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm zero_lt_one (A - B))
  have hf_eq (ω : Ω) : f ω = ∑ i : n, ∑ j : n, f ω i j • Matrix.single i j (1 : ℂ) := by
    ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hint_tr : Integrable (fun ω ↦ traceNorm (f ω)) μ :=
    Integrable.mono' (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hf i j).norm.mul_const (traceNorm (Matrix.single i j (1 : ℂ))))
      (hcont.comp_aestronglyMeasurable (by
        rw [show f = fun ω ↦ ∑ i : n, ∑ j : n, f ω i j • Matrix.single i j (1 : ℂ) from
          funext hf_eq]
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            (hf i j).aestronglyMeasurable.smul_const (Matrix.single i j (1 : ℂ))))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
        calc traceNorm (f ω) = traceNorm (∑ i : n, ∑ j : n, f ω i j • Matrix.single i j (1 : ℂ)) :=
              congrArg traceNorm (hf_eq ω)
          _ ≤ ∑ i : n, ∑ j : n, ‖f ω i j‖ * traceNorm (Matrix.single i j (1 : ℂ)) :=
              (traceNorm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
                (traceNorm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
                  le_of_eq (traceNorm_smul _ _))
  calc traceNorm M = ‖∫ ω, (U.1 * f ω).trace ∂μ‖ := by
        rw [← htr_eq, hU, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]
    _ ≤ ∫ ω, ‖(U.1 * f ω).trace‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, traceNorm (f ω) ∂μ :=
        integral_mono ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hf j i).const_mul (U.1 i j)).norm) hint_tr fun ω ↦
          (norm_trace_le_traceNorm _).trans <| (traceNorm_mul_le_opNorm_mul_traceNorm _ _).trans <|
            by simpa using mul_le_mul_of_nonneg_right hU_op (traceNorm_nonneg (f ω))

private lemma norm_trace_conjTranspose_mul_le_hsNorm_mul_hsNorm (A B : Matrix n n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B := by
  have hsq (X : Matrix n n ℂ) : ∑ p : n × n, ‖X p.2 p.1‖ ^ 2 = hsNorm X ^ 2 := by
    rw [hsNorm_sq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  calc ‖(Aᴴ * B).trace‖ ≤ ∑ p : n × n, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
        rw [show (Aᴴ * B).trace = ∑ p : n × n, star (A p.2 p.1) * B p.2 p.1 by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_star])
    _ ≤ Real.sqrt (∑ p : n × n, ‖A p.2 p.1‖ ^ 2) * Real.sqrt (∑ p : n × n, ‖B p.2 p.1‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = hsNorm A * hsNorm B := by
        rw [hsq A, hsq B, Real.sqrt_sq (hsNorm_nonneg A), Real.sqrt_sq (hsNorm_nonneg B)]

/-- **Symmetric-subspace trace-to-HS bound**: `P_sym X = X → ‖X‖_1 ≤ √D_k ‖X‖_2`. -/
theorem traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm [Fintype d] [DecidableEq d] {k : ℕ}
    {X : Matrix (Fin k → d) (Fin k → d) ℂ} (hX : Matrix.symSubspaceProj d k * X = X) :
    traceNorm X ≤ Real.sqrt (Matrix.symSubspaceDim (Fintype.card d) k) * hsNorm X := by
  obtain ⟨U, hU⟩ := exists_unitary_trace_mul_eq_traceNorm X; set P := Matrix.symSubspaceProj d k
  have hPU : hsNorm (P * U.1ᴴ) = Real.sqrt (Matrix.symSubspaceDim (Fintype.card d) k) := by
    rw [← Real.sqrt_sq (hsNorm_nonneg _), hsNorm_sq, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_symSubspaceProj, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P, Matrix.symSubspaceProj_mul_self, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2,
      Matrix.one_mul, Matrix.trace_symSubspaceProj, Complex.natCast_re]
  calc traceNorm X = ‖((P * U.1ᴴ)ᴴ * X).trace‖ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_symSubspaceProj, Matrix.mul_assoc, hX, hU, Complex.norm_real,
          Real.norm_of_nonneg (traceNorm_nonneg _)]
    _ ≤ hsNorm (P * U.1ᴴ) * hsNorm X := norm_trace_conjTranspose_mul_le_hsNorm_mul_hsNorm _ _
    _ = Real.sqrt (Matrix.symSubspaceDim (Fintype.card d) k) * hsNorm X := by rw [hPU]

theorem hsDist_le_traceDist : hsDist A B ≤ traceDist A B :=
  mul_le_mul_of_nonneg_left (hsNorm_le_traceNorm (A - B)) (by positivity)
theorem traceDist_le_sqrt_symSubspaceDim_mul_hsDist [Fintype d] [DecidableEq d] {k : ℕ}
    {A B : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hA : Matrix.symSubspaceProj d k * A = A) (hB : Matrix.symSubspaceProj d k * B = B) :
    traceDist A B ≤ Real.sqrt (Matrix.symSubspaceDim (Fintype.card d) k) * hsDist A B := by
  rw [traceDist_def, hsDist_def, ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (by rw [Matrix.mul_sub, hA, hB])) (by positivity)

/-- Additive Scrooge `k`-design: `traceDist ρE ρScrooge ≤ ε`. -/
def IsAdditiveScroogeDesign [Fintype d] [DecidableEq d] {k : ℕ}
    (ρE ρScrooge : Matrix (Fin k → d) (Fin k → d) ℂ) (ε : ℝ) : Prop := traceDist ρE ρScrooge ≤ ε
theorem isAdditiveScroogeDesign_def [Fintype d] [DecidableEq d] {k : ℕ}
    (ρE ρScrooge : Matrix (Fin k → d) (Fin k → d) ℂ) (ε : ℝ) :
    IsAdditiveScroogeDesign ρE ρScrooge ε ↔ traceDist ρE ρScrooge ≤ ε := by rfl
theorem isAdditiveScroogeDesign_self [Fintype d] [DecidableEq d] {k : ℕ}
    (ρScrooge : Matrix (Fin k → d) (Fin k → d) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsAdditiveScroogeDesign ρScrooge ρScrooge ε := by simpa [isAdditiveScroogeDesign_def] using hε
theorem IsAdditiveScroogeDesign.mono [Fintype d] [DecidableEq d] {k : ℕ}
    {ρE ρScrooge : Matrix (Fin k → d) (Fin k → d) ℂ} {ε₁ ε₂ : ℝ}
    (h : IsAdditiveScroogeDesign ρE ρScrooge ε₁) (hε : ε₁ ≤ ε₂) :
    IsAdditiveScroogeDesign ρE ρScrooge ε₂ := le_trans h hε

/-- Relative operator approximation in Loewner order: `(1 - ε) B ≼ A ≼ (1 + ε) B`. -/
def IsRelativeOperatorApprox {m : Type*} (A B : Matrix m m ℂ) (ε : ℝ) : Prop :=
  ((1 - ε : ℝ) : ℂ) • B ≤ A ∧ A ≤ ((1 + ε : ℝ) : ℂ) • B
theorem isRelativeOperatorApprox_def {m : Type*} (A B : Matrix m m ℂ) (ε : ℝ) :
    IsRelativeOperatorApprox A B ε ↔
      ((1 - ε : ℝ) : ℂ) • B ≤ A ∧ A ≤ ((1 + ε : ℝ) : ℂ) • B := by rfl
theorem isRelativeOperatorApprox_iff_posSemidef {m : Type*} (A B : Matrix m m ℂ) (ε : ℝ) :
    IsRelativeOperatorApprox A B ε ↔
      (A - ((1 - ε : ℝ) : ℂ) • B).PosSemidef ∧ (((1 + ε : ℝ) : ℂ) • B - A).PosSemidef := by
  rw [isRelativeOperatorApprox_def, Matrix.le_iff, Matrix.le_iff]
theorem isRelativeOperatorApprox_self {m : Type*} {A : Matrix m m ℂ} (hA : A.PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) : IsRelativeOperatorApprox A A ε := by
  rw [isRelativeOperatorApprox_iff_posSemidef]
  exact ⟨(show A - ((1 - ε : ℝ) : ℂ) • A = (ε : ℝ) • A by ext; simp [Complex.real_smul]; ring) ▸
      hA.smul hε,
    (show ((1 + ε : ℝ) : ℂ) • A - A = (ε : ℝ) • A by ext; simp [Complex.real_smul]; ring) ▸
      hA.smul hε⟩
theorem IsRelativeOperatorApprox.conj {m : Type*} [Fintype m] {A B : Matrix m m ℂ} {ε : ℝ}
    (h : IsRelativeOperatorApprox A B ε) {p : Type*} (C : Matrix p m ℂ) :
    IsRelativeOperatorApprox (C * A * Cᴴ) (C * B * Cᴴ) ε := by
  rw [isRelativeOperatorApprox_iff_posSemidef] at h ⊢
  exact ⟨by simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using
      h.1.mul_mul_conjTranspose_same C,
    by simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using
      h.2.mul_mul_conjTranspose_same C⟩
theorem IsRelativeOperatorApprox.trans {m : Type*} {A B C : Matrix m m ℂ} {ε₁ ε₂ : ℝ}
    (h1 : IsRelativeOperatorApprox A B ε₁) (h2 : IsRelativeOperatorApprox B C ε₂)
    (hC : C.PosSemidef) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    IsRelativeOperatorApprox A C (ε₁ + ε₂ + ε₁ * ε₂) := by
  rw [isRelativeOperatorApprox_iff_posSemidef] at h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · rcases le_or_gt ε₁ 1 with hle | hgt
    · rw [show A - ((1 - (ε₁ + ε₂ + ε₁ * ε₂) : ℝ) : ℂ) • C =
        (A - ((1 - ε₁ : ℝ) : ℂ) • B) + ((1 - ε₁ : ℝ) : ℂ) • (B - ((1 - ε₂ : ℝ) : ℂ) • C) +
          ((2 * ε₁ * ε₂ : ℝ) : ℂ) • C by ext; simp; ring]
      exact (h1.1.add (h2.1.smul (ofReal_nonneg_complex (sub_nonneg.mpr hle)))).add
        (hC.smul (ofReal_nonneg_complex (by positivity)))
    · rw [show A - ((1 - (ε₁ + ε₂ + ε₁ * ε₂) : ℝ) : ℂ) • C =
        (A - ((1 - ε₁ : ℝ) : ℂ) • B) + ((ε₁ - 1 : ℝ) : ℂ) • (((1 + ε₂ : ℝ) : ℂ) • C - B) +
          ((2 * ε₂ : ℝ) : ℂ) • C by ext; simp; ring]
      exact (h1.1.add (h2.2.smul (ofReal_nonneg_complex (sub_nonneg.mpr hgt.le)))).add
        (hC.smul (ofReal_nonneg_complex (by positivity)))
  · rw [show ((1 + (ε₁ + ε₂ + ε₁ * ε₂) : ℝ) : ℂ) • C - A =
      (((1 + ε₁ : ℝ) : ℂ) • B - A) + ((1 + ε₁ : ℝ) : ℂ) • (((1 + ε₂ : ℝ) : ℂ) • C - B) by
      ext; simp; ring]
    exact h1.2.add (h2.2.smul (ofReal_nonneg_complex (by linarith)))

/-- Relative operator approximation implies `\|A - B\|_1 ≤ ε \mathrm{Re}\,\mathrm{Tr}(B)`. -/
theorem traceNorm_sub_le_of_isRelativeOperatorApprox {A B : Matrix n n ℂ} {ε : ℝ}
    (h : IsRelativeOperatorApprox A B ε) (hB : B.PosSemidef) :
    traceNorm (A - B) ≤ ε * B.trace.re := by
  rw [isRelativeOperatorApprox_iff_posSemidef] at h; set X := A - B
  have hplus : (((ε : ℝ) : ℂ) • B + X).PosSemidef :=
    (show ((ε : ℝ) : ℂ) • B + X = A - ((1 - ε : ℝ) : ℂ) • B by ext; simp [X]; ring) ▸ h.1
  have hminus : (((ε : ℝ) : ℂ) • B - X).PosSemidef :=
    (show ((ε : ℝ) : ℂ) • B - X = ((1 + ε : ℝ) : ℂ) • B - A by ext; simp [X]; ring) ▸ h.2
  have hX : X.IsHermitian := (show X = (A - ((1 - ε : ℝ) : ℂ) • B) - ((ε : ℝ) : ℂ) • B by
    ext; simp [X]; ring) ▸ h.1.isHermitian.sub (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.isHermitian.eq]; simp)
  let b := hX.eigenvectorBasis
  have heig (i : n) : |hX.eigenvalues i| ≤ ε * (⟪b i, B.toEuclideanLin (b i)⟫_ℂ).re := by
    have hq (M : Matrix n n ℂ) (hM : M.PosSemidef) : 0 ≤ (⟪b i, M.toEuclideanLin (b i)⟫_ℂ).re := by
      rw [show ⟪b i, M.toEuclideanLin (b i)⟫_ℂ = dotProduct (star (b i).ofLp) (M.mulVec (b i).ofLp)
        by simp [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]]
      exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (b i).ofLp)).1
    have hXinn : ⟪b i, X.toEuclideanLin (b i)⟫_ℂ = (hX.eigenvalues i : ℂ) := by
      rw [show X.toEuclideanLin (b i) = (hX.eigenvalues i : ℂ) • b i from WithLp.ofLp_injective 2
        (by simpa [b, Matrix.toLpLin_apply, Complex.real_smul] using hX.mulVec_eigenvectorBasis i),
        inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    have h1 := hq _ hminus; have h2 := hq _ hplus
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_smul_right, hXinn,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc traceNorm X = ∑ i : n, |hX.eigenvalues i| := by
        rw [traceNorm_def, Matrix.schattenNorm_eq_re_trace_rpow 1 X,
          CFC.rpow_one _ (CFC.abs_nonneg X), div_one, Real.rpow_one,
          CFC.abs_eq_cfcₙ_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX),
          cfcₙ_eq_cfc, hX.trace_cfc]; simp
    _ ≤ ∑ i : n, ε * (⟪b i, B.toEuclideanLin (b i)⟫_ℂ).re := Finset.sum_le_sum fun i _ ↦ heig i
    _ = ε * B.trace.re := by
        rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_eq_sum_inner_orthonormalBasis B b]

/-- Relative Scrooge `k`-design: `(1 - ε) ρScrooge ≼ ρE ≼ (1 + ε) ρScrooge`. -/
def IsRelativeScroogeDesign {k : ℕ} (ρE ρScrooge : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ε : ℝ) : Prop := IsRelativeOperatorApprox ρE ρScrooge ε
theorem isRelativeScroogeDesign_def {k : ℕ} (ρE ρScrooge : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ε : ℝ) : IsRelativeScroogeDesign ρE ρScrooge ε ↔ IsRelativeOperatorApprox ρE ρScrooge ε := by
  rfl
theorem IsRelativeScroogeDesign.to_isAdditiveScroogeDesign [Fintype d] [DecidableEq d] {k : ℕ}
    {ρE ρScrooge : Matrix (Fin k → d) (Fin k → d) ℂ} {ε : ℝ}
    (hrel : IsRelativeScroogeDesign ρE ρScrooge ε) (hρ : ρScrooge.PosSemidef)
    (htr : ρScrooge.trace.re ≤ 1) (hε : 0 ≤ ε) : IsAdditiveScroogeDesign ρE ρScrooge ε := by
  rw [isAdditiveScroogeDesign_def, traceDist_def]
  have := traceNorm_sub_le_of_isRelativeOperatorApprox hrel hρ; nlinarith

/-- Markov's inequality for the trace distance of random moment operators. -/
theorem markov_traceDist_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρE : Ω → Matrix n n ℂ} {ρRef : Matrix n n ℂ}
    (hint : Integrable (fun ω ↦ traceDist (ρE ω) ρRef) μ) {δ : ℝ} (hδ : 0 < δ) :
    (μ {ω | δ < traceDist (ρE ω) ρRef}).toReal ≤ (∫ ω, traceDist (ρE ω) ρRef ∂μ) / δ := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ traceDist_nonneg (ρE ω) ρRef) hint δ
  have hfin : μ {ω | δ ≤ traceDist (ρE ω) ρRef} ≠ ⊤ := fun htop ↦ by
    have hle := mul_meas_ge_le_lintegral₀ hint.aestronglyMeasurable.eNorm (ENNReal.ofReal δ)
    rw [show {ω | ENNReal.ofReal δ ≤ ‖traceDist (ρE ω) ρRef‖ₑ} = {ω | δ ≤ traceDist (ρE ω) ρRef}
      by ext; simp [Real.eNorm_eq_ofReal (traceDist_nonneg _ _),
        ENNReal.ofReal_le_ofReal_iff (traceDist_nonneg _ _)],
      htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne'] at hle
    exact hint.2.not_ge (top_le_iff.mp hle).ge
  have hsub : {ω | δ < traceDist (ρE ω) ρRef} ⊆ {ω | δ ≤ traceDist (ρE ω) ρRef} :=
    fun _ (h : δ < _) ↦ le_of_lt h
  rw [le_div_iff₀' hδ]
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hsub)) hδ.le).trans
    (by simpa [measureReal_def] using hmarkov)
end NormsAndScroogeDesigns

/-! ### 5. Bipartite projected ensembles, effective dimensions, and structural identities -/

section ProjectedBlocks
variable {dA dB : Type*} (ψ : dA × dB → ℂ) (σ : Matrix (dA × dB) (dA × dB) ℂ) (zB : dB)

/-- Unnormalized conditional state vector `(I_A ⊗ ⟨z_B|)|\psi\rangle_{AB}` on subsystem `A`. -/
def condStateVec (ψ : dA × dB → ℂ) (zB : dB) : dA → ℂ := fun iA ↦ ψ (iA, zB)
theorem condStateVec_def : condStateVec ψ zB = fun iA ↦ ψ (iA, zB) := by rfl
@[simp, grind =] theorem condStateVec_apply (iA : dA) : condStateVec ψ zB iA = ψ (iA, zB) := by rfl

/-- Unnormalized conditional block projector `|\tilde{\psi}(z_B)\rangle\langle\tilde{\psi}(z_B)|`.
-/
def condBlockProjector (ψ : dA × dB → ℂ) (zB : dB) : Matrix dA dA ℂ :=
  pureStateProjector (condStateVec ψ zB)
theorem condBlockProjector_def :
    condBlockProjector ψ zB = pureStateProjector (condStateVec ψ zB) := by rfl
@[simp, grind =] theorem condBlockProjector_apply (iA jA : dA) :
    condBlockProjector ψ zB iA jA = ψ (iA, zB) * star (ψ (jA, zB)) := by rfl
theorem isHermitian_condBlockProjector : (condBlockProjector ψ zB).IsHermitian :=
  isHermitian_pureStateProjector _
theorem posSemidef_condBlockProjector : (condBlockProjector ψ zB).PosSemidef :=
  posSemidef_pureStateProjector _

/-- Conditional mixed-state block `(I_A ⊗ ⟨z_B|)\sigma(I_A ⊗ |z_B⟩)`. -/
def condMixedBlock (σ : Matrix (dA × dB) (dA × dB) ℂ) (zB : dB) : Matrix dA dA ℂ :=
  Matrix.of fun iA jA ↦ σ (iA, zB) (jA, zB)
theorem condMixedBlock_def :
    condMixedBlock σ zB = Matrix.of fun iA jA ↦ σ (iA, zB) (jA, zB) := by rfl
@[simp, grind =] theorem condMixedBlock_apply (iA jA : dA) :
    condMixedBlock σ zB iA jA = σ (iA, zB) (jA, zB) := by rfl
@[simp] theorem condMixedBlock_pureStateProjector :
    condMixedBlock (pureStateProjector ψ) zB = condBlockProjector ψ zB := by rfl
theorem sum_condMixedBlock_eq_partialTraceRight [Fintype dB] :
    ∑ zB : dB, condMixedBlock σ zB = σ.partialTraceRight := by
  ext; simp [Matrix.sum_apply, condMixedBlock_apply]
theorem sum_condBlockProjector_eq_partialTraceRight [Fintype dB] :
    ∑ zB : dB, condBlockProjector ψ zB = (pureStateProjector ψ).partialTraceRight :=
  sum_condMixedBlock_eq_partialTraceRight (pureStateProjector ψ)

/-- Unnormalized proxy projected `k`-th moment operator with deterministic weights `q`. -/
def unnormalizedProjectedMoment [Fintype dB] (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ) :
    Matrix (Fin k → dA) (Fin k → dA) ℂ :=
  ∑ zB : dB, ((q zB : ℂ) ^ (1 - (k : ℤ))) • tensorPower k (condBlockProjector ψ zB)
theorem unnormalizedProjectedMoment_def [Fintype dB] (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ) :
    unnormalizedProjectedMoment q ψ k =
      ∑ zB : dB, ((q zB : ℂ) ^ (1 - (k : ℤ))) • tensorPower k (condBlockProjector ψ zB) := by rfl
@[simp, grind =] theorem unnormalizedProjectedMoment_apply [Fintype dB] (q : dB → ℝ)
    (ψ : dA × dB → ℂ) (k : ℕ) (I J : Fin k → dA) :
    unnormalizedProjectedMoment q ψ k I J = ∑ zB : dB, ((q zB : ℂ) ^ (1 - (k : ℤ))) *
      (tensorPower k (condBlockProjector ψ zB)) I J := by
  simp [unnormalizedProjectedMoment_def, Matrix.sum_apply]
theorem isHermitian_unnormalizedProjectedMoment [Fintype dB] (q : dB → ℝ) (ψ : dA × dB → ℂ)
    (k : ℕ) : (unnormalizedProjectedMoment q ψ k).IsHermitian := by
  rw [Matrix.IsHermitian, unnormalizedProjectedMoment_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun zB _ ↦ by
    rw [Matrix.conjTranspose_smul, (isHermitian_tensorPower k
      (isHermitian_condBlockProjector ψ zB)).eq, ← Complex.ofReal_zpow, Complex.star_def,
      Complex.conj_ofReal]
theorem posSemidef_unnormalizedProjectedMoment [Finite dA] [Fintype dB] {q : dB → ℝ}
    (hq : ∀ zB, 0 ≤ q zB) (ψ : dA × dB → ℂ) (k : ℕ) :
    (unnormalizedProjectedMoment q ψ k).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun zB _ ↦ by
    rw [← Complex.ofReal_zpow]
    exact (posSemidef_tensorPower k (posSemidef_condBlockProjector ψ zB)).smul
      (ofReal_nonneg_complex (zpow_nonneg (hq zB) _))
end ProjectedBlocks

section ProjectedStates
variable {dA dB : Type*} [Fintype dA] (ψ : dA × dB → ℂ) (σ : Matrix (dA × dB) (dA × dB) ℂ) (zB : dB)

/-- Born probability `p(z_B) = \sum_{i_A} |\psi(i_A, z_B)|^2` on subsystem `B`. -/
def projOutcomeProb (ψ : dA × dB → ℂ) (zB : dB) : ℝ := ∑ iA : dA, ‖ψ (iA, zB)‖ ^ 2
theorem projOutcomeProb_def : projOutcomeProb ψ zB = ∑ iA : dA, ‖ψ (iA, zB)‖ ^ 2 := by rfl
theorem projOutcomeProb_nonneg : 0 ≤ projOutcomeProb ψ zB := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp] theorem trace_condBlockProjector :
    (condBlockProjector ψ zB).trace = (projOutcomeProb ψ zB : ℂ) := by
  rw [condBlockProjector_def, trace_pureStateProjector, projOutcomeProb_def]; push_cast; rfl

/-- Normalized conditional mixed state `\sigma_{A|z_B} / \langle z_B|\sigma_B|z_B\rangle`. -/
def normalizedCondMixedBlock (σ : Matrix (dA × dB) (dA × dB) ℂ) (zB : dB) : Matrix dA dA ℂ :=
  ((σ.partialTraceLeft zB zB)⁻¹) • condMixedBlock σ zB
theorem normalizedCondMixedBlock_def :
    normalizedCondMixedBlock σ zB = ((σ.partialTraceLeft zB zB)⁻¹) • condMixedBlock σ zB := by rfl
@[simp] theorem trace_condMixedBlock : (condMixedBlock σ zB).trace = σ.partialTraceLeft zB zB := by
  simp [Matrix.trace, condMixedBlock_apply]

/-- Normalized post-measurement projected state `p(z_B)^{-1/2} |\tilde{\psi}(z_B)\rangle`. -/
def projCondState (ψ : dA × dB → ℂ) (zB : dB) : dA → ℂ :=
  ((Real.sqrt (projOutcomeProb ψ zB))⁻¹ : ℂ) • condStateVec ψ zB
theorem projCondState_def :
    projCondState ψ zB = ((Real.sqrt (projOutcomeProb ψ zB))⁻¹ : ℂ) • condStateVec ψ zB := by rfl
@[simp, grind =] theorem projCondState_apply (iA : dA) :
    projCondState ψ zB iA = ((Real.sqrt (projOutcomeProb ψ zB))⁻¹ : ℂ) * ψ (iA, zB) := by rfl
theorem pureStateProjector_projCondState : pureStateProjector (projCondState ψ zB) =
    ((projOutcomeProb ψ zB : ℂ)⁻¹) • condBlockProjector ψ zB := by
  rw [projCondState_def, ← Complex.ofReal_inv, pureStateProjector_smul, condBlockProjector_def,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (projOutcomeProb_nonneg ψ zB), Complex.ofReal_inv]
end ProjectedStates

section ProjectedMoments
variable {dA dB : Type*} [Fintype dA] [Fintype dB] (ψ : dA × dB → ℂ) (k : ℕ)

theorem sum_projOutcomeProb : ∑ zB : dB, projOutcomeProb ψ zB = ∑ p : dA × dB, ‖ψ p‖ ^ 2 := by
  simp only [projOutcomeProb_def, Fintype.sum_prod_type]; exact Finset.sum_comm

/-- Projected ensemble `k`-th moment operator. -/
def projectedMoment (ψ : dA × dB → ℂ) (k : ℕ) : Matrix (Fin k → dA) (Fin k → dA) ℂ :=
  unnormalizedProjectedMoment (projOutcomeProb ψ) ψ k
theorem projectedMoment_def : projectedMoment ψ k = ∑ zB : dB,
    ((projOutcomeProb ψ zB : ℂ) ^ (1 - (k : ℤ))) • tensorPower k (condBlockProjector ψ zB) := by rfl
@[simp, grind =] theorem projectedMoment_apply (I J : Fin k → dA) : projectedMoment ψ k I J =
    ∑ zB : dB, ((projOutcomeProb ψ zB : ℂ) ^ (1 - (k : ℤ))) *
      (tensorPower k (condBlockProjector ψ zB)) I J := by
  simp [projectedMoment_def, Matrix.sum_apply]
theorem isHermitian_projectedMoment : (projectedMoment ψ k).IsHermitian :=
  isHermitian_unnormalizedProjectedMoment _ ψ k
theorem posSemidef_projectedMoment : (projectedMoment ψ k).PosSemidef :=
  posSemidef_unnormalizedProjectedMoment (projOutcomeProb_nonneg ψ) ψ k
theorem unnormalizedProjectedMoment_projOutcomeProb :
    unnormalizedProjectedMoment (projOutcomeProb ψ) ψ k = projectedMoment ψ k := by rfl
theorem finiteEnsembleMoment_projCondState_eq_projectedMoment
    (hp : ∀ zB : dB, projOutcomeProb ψ zB ≠ 0) :
    finiteEnsembleMoment (projOutcomeProb ψ) (projCondState ψ) k = projectedMoment ψ k := by
  rw [finiteEnsembleMoment_def, projectedMoment_def]; refine Finset.sum_congr rfl fun zB _ ↦ ?_
  have hz : (projOutcomeProb ψ zB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp zB)
  rw [pureStateProjector_projCondState, tensorPower_smul, smul_smul, sub_eq_add_neg, zpow_add₀ hz,
    zpow_one, zpow_neg, zpow_natCast, inv_pow]
theorem projectedMoment_one_submatrix : (projectedMoment ψ 1).submatrix
    (Equiv.funUnique (Fin 1) dA).symm (Equiv.funUnique (Fin 1) dA).symm =
      (pureStateProjector ψ).partialTraceRight := by
  rw [← sum_condBlockProjector_eq_partialTraceRight ψ]; ext
  simp [projectedMoment_apply, Matrix.sum_apply, tensorPower_apply, condBlockProjector_apply]

/-- Applying a diagonal unitary `I_A ⊗ diag(u)` on `B` leaves `projectedMoment` invariant. -/
theorem projectedMoment_diagUnitary_B [DecidableEq dA] [DecidableEq dB]
    (u : dB → ℂ) (hu : ∀ zB, ‖u zB‖ = 1) (ψ : dA × dB → ℂ) (k : ℕ) :
    projectedMoment (((1 : Matrix dA dA ℂ) ⊗ₖ Matrix.diagonal u).mulVec ψ) k =
      projectedMoment ψ k := by
  set ψ' := ((1 : Matrix dA dA ℂ) ⊗ₖ Matrix.diagonal u).mulVec ψ
  have hψ' (iA : dA) (zB : dB) : ψ' (iA, zB) = u zB * ψ (iA, zB) := by
    simp only [ψ', Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single iA (fun a _ ha ↦ Finset.sum_eq_zero fun z _ ↦ by simp [Ne.symm ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single zB
      (fun z _ hz ↦ by simp [Ne.symm hz]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hblk (zB : dB) : condBlockProjector ψ' zB = condBlockProjector ψ zB := by
    rw [condBlockProjector_def, show condStateVec ψ' zB = u zB • condStateVec ψ zB by
      ext; simp [hψ'], pureStateProjector_smul, hu zB]; simp [condBlockProjector_def]
  simp [projectedMoment_def, hblk, show ∀ zB, projOutcomeProb ψ' zB = projOutcomeProb ψ zB from
    fun zB ↦ by simp [projOutcomeProb_def, hψ', hu zB]]

/-- A normalized product state `|ψ_A⟩ ⊗ |ψ_B⟩` has projected `k`-th moment `(|ψ_A⟩⟨ψ_A|)^{⊗ k}`. -/
theorem projectedMoment_prodState {ψA : dA → ℂ} {ψB : dB → ℂ}
    (hA : ∑ iA : dA, ‖ψA iA‖ ^ 2 = 1) (hB : ∑ zB : dB, ‖ψB zB‖ ^ 2 = 1) (k : ℕ) :
    projectedMoment (fun p : dA × dB ↦ ψA p.1 * ψB p.2) k =
      tensorPower k (pureStateProjector ψA) := by
  set ψ : dA × dB → ℂ := fun p ↦ ψA p.1 * ψB p.2
  have hterm (zB : dB) : ((projOutcomeProb ψ zB : ℂ) ^ (1 - (k : ℤ))) •
      tensorPower k (condBlockProjector ψ zB) =
      ((‖ψB zB‖ ^ 2 : ℝ) : ℂ) • tensorPower k (pureStateProjector ψA) := by
    rw [show projOutcomeProb ψ zB = ‖ψB zB‖ ^ 2 by
        simp only [projOutcomeProb_def, ψ, norm_mul, mul_pow, ← Finset.sum_mul, hA, one_mul],
      show condBlockProjector ψ zB = ((‖ψB zB‖ ^ 2 : ℝ) : ℂ) • pureStateProjector ψA by
        rw [condBlockProjector_def, show condStateVec ψ zB = ψB zB • ψA by ext; simp [ψ, mul_comm],
          pureStateProjector_smul], tensorPower_smul, smul_smul]; congr 1
    by_cases hz : ((‖ψB zB‖ ^ 2 : ℝ) : ℂ) = 0
    · rw [hz]; cases k <;> simp
    · rw [sub_eq_add_neg, zpow_add₀ hz, zpow_one, zpow_neg, zpow_natCast, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k hz), mul_one]
  rw [projectedMoment_def]; simp_rw [hterm, ← Finset.sum_smul]
  rw [show (∑ zB : dB, ((‖ψB zB‖ ^ 2 : ℝ) : ℂ)) = 1 by rw [← Complex.ofReal_sum, hB]; simp,
    one_smul]

/-- For a unit vector `ψ`, `scroogeMoment (|ψ⟩⟨ψ|) k = (|ψ⟩⟨ψ|)^{⊗ k}`. -/
theorem scroogeMoment_pureStateProjector [DecidableEq dA] {ψ : dA → ℂ}
    (hψ : ∑ iA : dA, ‖ψ iA‖ ^ 2 = 1) (k : ℕ) :
    scroogeMoment (pureStateProjector ψ) k = tensorPower k (pureStateProjector ψ) := by
  have : Nonempty dA := by
    by_contra h; let _ : IsEmpty dA := not_nonempty_iff.mp h; simp at hψ
  set ρ := pureStateProjector ψ; have hρ_psd : ρ.PosSemidef := posSemidef_pureStateProjector ψ
  have hsqrt : sqrtDensity ρ = ρ := by
    rw [sqrtDensity_def, CFC.sqrt_eq_iff _ _ hρ_psd.nonneg hρ_psd.nonneg]
    ext i j; simp only [ρ, Matrix.mul_apply, pureStateProjector_apply]
    rw [show ∑ l : dA, ψ i * star (ψ l) * (ψ l * star (ψ j)) =
        ψ i * (∑ l : dA, ((‖ψ l‖ ^ 2 : ℝ) : ℂ)) * star (ψ j) by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Complex.ofReal_pow, ← Complex.mul_conj' (ψ l), ← Complex.star_def]; ring,
      ← Complex.ofReal_sum, hψ, Complex.ofReal_one, mul_one]
  have hpt (φ : dA → ℂ) : (scroogeWeight ρ φ : ℂ) •
      tensorPower k (pureStateProjector (scroogeState ρ φ)) =
      (scroogeWeight ρ φ : ℂ) • tensorPower k ρ := by
    by_cases hov : scroogeOverlap ρ φ = 0
    · simp [scroogeWeight_def, hov]
    · have hdist : scroogeDistortVec ρ φ = (dotProduct (star ψ) φ) • ψ := by
        ext i; simp only [scroogeDistortVec_apply, hsqrt, ρ, Matrix.mulVec, dotProduct,
          pureStateProjector_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hnorm_ov : scroogeOverlap ρ φ = ‖dotProduct (star ψ) φ‖ ^ 2 := by
        rw [scroogeOverlap_eq_norm_sq_scroogeDistortVec hρ_psd φ, hdist]
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hψ, mul_one]
      rw [scroogeState_def, ← Complex.ofReal_inv, pureStateProjector_smul, hdist,
        pureStateProjector_smul, smul_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (scroogeOverlap_nonneg hρ_psd φ), hnorm_ov, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (hnorm_ov ▸ hov), Complex.ofReal_one, one_smul]
  ext I J; simp only [scroogeMoment_apply]
  simp_rw [show ∀ φ : sphere (0 : EuclideanSpace ℂ dA) 1, (scroogeWeight ρ φ.val.ofLp : ℂ) *
      (tensorPower k (pureStateProjector (scroogeState ρ φ.val.ofLp))) I J =
    (scroogeWeight ρ φ.val.ofLp : ℂ) * (tensorPower k ρ) I J from
    fun φ ↦ congrFun (congrFun (hpt φ.val.ofLp) I) J, integral_mul_const]
  rw [integral_scroogeWeight_eq_trace hρ_psd,
    (Matrix.isDensityMatrix_iff.mp (isDensityMatrix_pureStateProjector hψ)).2, one_mul]

/-- Normalized product states form exact Scrooge ensembles at every moment `k`. -/
theorem traceDist_projectedMoment_prodState_eq_zero [DecidableEq dA] {ψA : dA → ℂ} {ψB : dB → ℂ}
    (hA : ∑ iA : dA, ‖ψA iA‖ ^ 2 = 1) (hB : ∑ zB : dB, ‖ψB zB‖ ^ 2 = 1) (k : ℕ) :
    traceDist (projectedMoment (fun p : dA × dB ↦ ψA p.1 * ψB p.2) k)
      (scroogeMoment (pureStateProjector ψA) k) = 0 := by
  rw [projectedMoment_prodState hA hB k, scroogeMoment_pureStateProjector hA k, traceDist_self]
end ProjectedMoments

section EffectiveDimensionsAndDiagonalEnsemble
variable {d dA : Type*} [DecidableEq d] (ψ₀ : d → ℂ)

/-- Diagonal ensemble density matrix `\sum_j |\psi_0(j)|^2 |j⟩⟨j|`. -/
def diagonalEnsemble (ψ₀ : d → ℂ) : Matrix d d ℂ := Matrix.diagonal fun j : d ↦ (‖ψ₀ j‖ ^ 2 : ℂ)
theorem diagonalEnsemble_def :
    diagonalEnsemble ψ₀ = Matrix.diagonal fun j : d ↦ (‖ψ₀ j‖ ^ 2 : ℂ) := by rfl
theorem isHermitian_diagonalEnsemble : (diagonalEnsemble ψ₀).IsHermitian := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagonalEnsemble_def]
  · simp [diagonalEnsemble_def, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]
theorem posSemidef_diagonalEnsemble : (diagonalEnsemble ψ₀).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ ↦ by positivity
@[simp] theorem trace_diagonalEnsemble [Fintype d] :
    (diagonalEnsemble ψ₀).trace = (pureStateProjector ψ₀).trace := by
  simp [diagonalEnsemble_def, trace_pureStateProjector]
end EffectiveDimensionsAndDiagonalEnsemble

section EffectiveDimensions
variable {d dA : Type*} [Fintype d] [DecidableEq d] [Fintype dA] [DecidableEq dA]

/-- Second-moment (inverse purity) effective dimension `(\|\rho\|_2^2)^{-1}`. -/
def effDim2 (ρ : Matrix d d ℂ) : ℝ := (hsNorm ρ ^ 2)⁻¹
theorem effDim2_def (ρ : Matrix d d ℂ) : effDim2 ρ = (hsNorm ρ ^ 2)⁻¹ := by rfl
theorem effDim2_nonneg (ρ : Matrix d d ℂ) : 0 ≤ effDim2 ρ := inv_nonneg.mpr (sq_nonneg _)
theorem effDim2_eq_inv_re_trace_mul_self {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    effDim2 ρ = ((ρ * ρ).trace.re)⁻¹ := by rw [effDim2_def, hsNorm_sq_of_isHermitian hρ]

/-- Fourth-moment effective dimension `(\|\sigma_A\|_2 / \|\sigma_A\|_4)^4`. -/
def effDim4 (σA : Matrix dA dA ℂ) : ℝ := (hsNorm σA / Matrix.schattenNorm 4 σA) ^ (4 : ℕ)
theorem effDim4_def (σA : Matrix dA dA ℂ) :
    effDim4 σA = (hsNorm σA / Matrix.schattenNorm 4 σA) ^ (4 : ℕ) := by rfl
theorem effDim4_nonneg (σA : Matrix dA dA ℂ) : 0 ≤ effDim4 σA := by rw [effDim4_def]; positivity
end EffectiveDimensions
end Papers.arxiv_2601_00266

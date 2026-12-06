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

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import Papers.arxiv_2601_00266.CondOffDiagBlocks
public import Papers.arxiv_2601_00266.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScroogeApprox
import Papers.arxiv_2601_00266.ScroogeMomentProperties
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Unnormalized Scrooge Generator Outcomes, Pullback States, and Proxy Error Bounds

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. D lines 1589–1636): the unnormalized
Scrooge generator `unnormScroogeGen σ φ`, conditional pullback matrices `condPullbackRaw` and
`condPullbackState`, exact and bounded outcome-probability moments `E[p_z^l]`, and the expected
trace-norm approximation bound between `projectedMoment` and `unnormalizedProjectedMoment`.

## Main declarations
* `unnormScroogeGen`, `unnormScroogeGen_def`, `unnormScroogeGen_apply`,
  `ensembleMoment_unnormScroogeGen`: unnormalized Scrooge generator and its `k`-th moment.
* `condPullbackRaw`, `condPullbackState`, `isDensityMatrix_condPullbackState`,
  `hsNorm_condPullbackState`: conditional pullback operators and normalization identities.
* `projOutcomeProb_eq_mul_scroogeWeight_condPullbackState`,
  `integral_unnormScrooge_projOutcomeProb_pow`, `integral_unnormScrooge_projOutcomeProb_pow_ge`,
  `integral_unnormScrooge_projOutcomeProb_pow_le`: exact formula and upper/lower moment bounds for
  outcome probabilities (`App. D Eqs. (1625)–(1629)`).
* `integral_traceNorm_projectedMoment_sub_unnormalized_unnormScrooge_le`: expected trace-norm gap
  between normalized and unnormalized projected moments (`App. D Eqs. (1619)–(1635)`).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): App. D, lines 1589–1636
(`Eqs. (1619)–(1635)`).

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_2601_00266

/-- Unnormalized Scrooge generator state `\sqrt{D} \sqrt{\sigma} |\phi\rangle`
(`arXiv:2601.00266v3`, Sec. II.C and App. B line 1242). -/
def unnormScroogeGen {d : Type*} [Fintype d] [DecidableEq d] (σ : Matrix d d ℂ) (φ : d → ℂ) :
    d → ℂ :=
  (Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec σ φ

/-- Definitional expansion of `unnormScroogeGen`. -/
theorem unnormScroogeGen_def {d : Type*} [Fintype d] [DecidableEq d] (σ : Matrix d d ℂ)
    (φ : d → ℂ) :
    unnormScroogeGen σ φ = (Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec σ φ := by rfl

/-- Coordinatewise evaluation of `unnormScroogeGen`. -/
@[simp, grind =] theorem unnormScroogeGen_apply {d : Type*} [Fintype d] [DecidableEq d]
    (σ : Matrix d d ℂ) (φ : d → ℂ) (i : d) :
    unnormScroogeGen σ φ i = (Real.sqrt (Fintype.card d) : ℂ) * scroogeDistortVec σ φ i := by rfl

/-- The `k`-th ensemble moment of `unnormScroogeGen σ` over `uniformSphereMeasure` equals
`unnormalizedScroogeMoment σ k`. -/
theorem ensembleMoment_unnormScroogeGen {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (σ : Matrix d d ℂ) (k : ℕ) :
    ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ d))
      (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ unnormScroogeGen σ φ.val.ofLp) k =
      unnormalizedScroogeMoment σ k := by
  rw [ensembleMoment_def, unnormalizedScroogeMoment_eq_integral]; rfl

section BipartiteUnnormScrooge
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Conditional pullback operator `(I_A \otimes \langle z|) \sqrt{\sigma}` from `dA × dB` to
`dA`. -/
def condPullbackRaw (σ : Matrix (dA × dB) (dA × dB) ℂ) (z : dB) :
    Matrix dA (dA × dB) ℂ :=
  Matrix.of fun iA p ↦ sqrtDensity σ (iA, z) p

/-- Definitional expansion of `condPullbackRaw`. -/
theorem condPullbackRaw_def (σ : Matrix (dA × dB) (dA × dB) ℂ) (z : dB) :
    condPullbackRaw σ z = Matrix.of fun iA p ↦ sqrtDensity σ (iA, z) p := by rfl

/-- Entrywise evaluation of `condPullbackRaw`. -/
@[simp, grind =] theorem condPullbackRaw_apply (σ : Matrix (dA × dB) (dA × dB) ℂ) (z : dB)
    (iA : dA) (p : dA × dB) :
    condPullbackRaw σ z iA p = sqrtDensity σ (iA, z) p := by rfl

/-- Normalized conditional pullback density matrix
`q_z^{-1} \sqrt{\sigma} (I_A \otimes |z\rangle\langle z|) \sqrt{\sigma}` on `dA × dB`. -/
def condPullbackState (σ : Matrix (dA × dB) (dA × dB) ℂ) (z : dB) :
    Matrix (dA × dB) (dA × dB) ℂ :=
  ((σ.partialTraceLeft z z)⁻¹) • ((condPullbackRaw σ z)ᴴ * condPullbackRaw σ z)

/-- Definitional expansion of `condPullbackState`. -/
theorem condPullbackState_def (σ : Matrix (dA × dB) (dA × dB) ℂ) (z : dB) :
    condPullbackState σ z =
      ((σ.partialTraceLeft z z)⁻¹) • ((condPullbackRaw σ z)ᴴ * condPullbackRaw σ z) := by rfl

/-- Diagonal Gram identity `R_z R_zᴴ = σ_{A|z}` for positive semidefinite `σ`. -/
theorem condPullbackRaw_mul_conjTranspose {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.PosSemidef) (z : dB) :
    condPullbackRaw σ z * (condPullbackRaw σ z)ᴴ = condMixedBlock σ z := by
  ext iA jA
  simp only [condPullbackRaw_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    condMixedBlock_apply]
  rw [show (∑ p : dA × dB, sqrtDensity σ (iA, z) p * star (sqrtDensity σ (jA, z) p)) =
      (sqrtDensity σ * sqrtDensity σ) (iA, z) (jA, z) by
    simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Matrix.conjTranspose_apply, conjTranspose_sqrtDensity],
    sqrtDensity_mul_self hσ]

/-- Off-diagonal Gram identity `R_z R_{z'}ᴴ = σ_{A|z z'}` for positive semidefinite `σ`. -/
theorem condPullbackRaw_mul_conjTranspose_offDiag {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.PosSemidef) (z z' : dB) :
    condPullbackRaw σ z * (condPullbackRaw σ z')ᴴ = condOffDiagBlock σ z z' := by
  ext iA jA; simp only [condPullbackRaw_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, condOffDiagBlock_apply]
  rw [show (∑ p : dA × dB, sqrtDensity σ (iA, z) p * star (sqrtDensity σ (jA, z') p)) =
      (sqrtDensity σ * sqrtDensity σ) (iA, z) (jA, z') by
    simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Matrix.conjTranspose_apply, conjTranspose_sqrtDensity], sqrtDensity_mul_self hσ]

private lemma projOutcomeProb_unnormScroogeGen (σ : Matrix (dA × dB) (dA × dB) ℂ)
    (φ : dA × dB → ℂ) (z : dB) :
    projOutcomeProb (unnormScroogeGen σ φ) z =
      (Fintype.card (dA × dB) : ℝ) *
        scroogeOverlap ((condPullbackRaw σ z)ᴴ * condPullbackRaw σ z) φ := by
  let R := condPullbackRaw σ z
  have hquad : scroogeOverlap (Rᴴ * R) φ = ∑ iA : dA, ‖R.mulVec φ iA‖ ^ 2 := by
    rw [scroogeOverlap_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hv : star φ ᵥ* Rᴴ = star (R.mulVec φ) := by
      ext iA; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul']; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hv]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun iA _ ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hquad, projOutcomeProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun iA _ ↦ ?_
  rw [unnormScroogeGen_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    scroogeDistortVec_def]
  rfl

/-- If `σ` is positive semidefinite and `Re⟨z|σ_B|z⟩ = 0`, then `condPullbackRaw σ z = 0`. -/
theorem condPullbackRaw_eq_zero_of_partialTraceLeft_re_eq_zero
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : (σ.partialTraceLeft z z).re = 0) :
    condPullbackRaw σ z = 0 := by
  let R := condPullbackRaw σ z
  have hsum : ∑ iA : dA, ∑ p : dA × dB, ‖R iA p‖ ^ 2 = 0 := by
    have htr : (R * Rᴴ).trace.re = (σ.partialTraceLeft z z).re := by
      rw [condPullbackRaw_mul_conjTranspose hσ z, trace_condMixedBlock]
    have hsq : (R * Rᴴ).trace.re = ∑ iA : dA, ∑ p : dA × dB, ‖R iA p‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun iA _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  ext iA p
  have hi : ∑ p : dA × dB, ‖R iA p‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _).mp hsum iA (Finset.mem_univ iA)
  have hp : ‖R iA p‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi p (Finset.mem_univ p)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

end BipartiteUnnormScrooge

/-- If `σ` is positive semidefinite and `Re⟨z|σ_B|z⟩ = 0`, then `condMixedBlock σ z = 0`. -/
theorem condMixedBlock_eq_zero_of_partialTraceLeft_re_eq_zero {dA dB : Type*} [Fintype dA]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : (σ.partialTraceLeft z z).re = 0) :
    condMixedBlock σ z = 0 := by
  classical
  let M : Matrix dA dA ℂ := condMixedBlock σ z
  have hM : M.PosSemidef := by
    rw [show M = σ.submatrix (·, z) (·, z) from by ext a b; simp [M, condMixedBlock_apply]]
    exact hσ.submatrix (·, z)
  have htr : ∑ i : dA, (M i i).re = 0 := by
    rw [← Complex.re_sum]
    simpa [M, Matrix.partialTraceLeft_apply, condMixedBlock_apply] using hz
  have hdiag (i : dA) : M i i = 0 := by
    have hnn := Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))
    have hre : (M i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        (Complex.nonneg_iff.mp (hM.diag_nonneg (i := j))).1).mp htr i (Finset.mem_univ i)
    exact Complex.ext hre hnn.2.symm
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · let v : dA → ℂ := fun k ↦ (if k = i then 1 else 0) + (if k = j then (-M j i) else 0)
    have hquad : 0 ≤ (star v ⬝ᵥ M *ᵥ v).re :=
      (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
    have hinner (k : dA) : (M *ᵥ v) k = M k i + M k j * (-M j i) := by
      simp only [Matrix.mulVec, dotProduct, v, mul_add, mul_ite, mul_zero, mul_one,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have houter : star v ⬝ᵥ M *ᵥ v =
        (M i i + M i j * (-M j i)) + star (-M j i) * (M j i + M j j * (-M j i)) := by
      simp only [dotProduct, hinner, v, Pi.star_apply, star_add, apply_ite star, star_zero,
        star_one, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hji : M j i = star (M i j) :=
      (congrFun (congrFun hM.isHermitian.eq j) i).symm
    have hnorm_eq : star v ⬝ᵥ M *ᵥ v = -((2 * ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [houter, hdiag i, hdiag j, zero_add, zero_mul, add_zero, hji, star_neg, star_star,
        neg_mul, mul_neg, Complex.star_def, Complex.mul_conj']
      push_cast; ring
    rw [hnorm_eq, Complex.neg_re, Complex.ofReal_re] at hquad
    have hnorm0 : ‖M i j‖ = 0 := by nlinarith [sq_nonneg ‖M i j‖]
    exact norm_eq_zero.mp hnorm0

/-- If `σ` is positive semidefinite and `Re⟨z|σ_B|z⟩ = 0`, then
`normalizedCondMixedBlock σ z = 0`. -/
theorem normalizedCondMixedBlock_eq_zero_of_partialTraceLeft_re_eq_zero {dA dB : Type*} [Fintype dA]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : (σ.partialTraceLeft z z).re = 0) :
    normalizedCondMixedBlock σ z = 0 := by
  rw [normalizedCondMixedBlock_def, condMixedBlock_eq_zero_of_partialTraceLeft_re_eq_zero hσ hz,
    smul_zero]

section BipartiteUnnormScrooge
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- If `σ` is positive semidefinite and `Re⟨z|σ_B|z⟩ = 0`, then `unnormScroogeGen σ φ` assigns
zero outcome probability to `z` everywhere. -/
theorem projOutcomeProb_unnormScroogeGen_eq_zero {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.PosSemidef) {z : dB} (hz : (σ.partialTraceLeft z z).re = 0) (φ : dA × dB → ℂ) :
    projOutcomeProb (unnormScroogeGen σ φ) z = 0 := by
  rw [projOutcomeProb_unnormScroogeGen,
    condPullbackRaw_eq_zero_of_partialTraceLeft_re_eq_zero hσ hz, Matrix.conjTranspose_zero,
    Matrix.mul_zero, scroogeOverlap_def, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re,
    mul_zero]

private lemma trace_pow_conjTranspose_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (R : Matrix m n ℂ) (l : ℕ) :
    ((Rᴴ * R) ^ (l + 1)).trace = ((R * Rᴴ) ^ (l + 1)).trace := by
  have hpow : ∀ r : ℕ, R * (Rᴴ * R) ^ r * Rᴴ = (R * Rᴴ) ^ (r + 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      calc R * (Rᴴ * R) ^ (r + 1) * Rᴴ
          = (R * (Rᴴ * R) ^ r * Rᴴ) * (R * Rᴴ) := by rw [pow_succ]; simp only [Matrix.mul_assoc]
        _ = (R * Rᴴ) ^ (r + 2) := by rw [ih, ← pow_succ]
  calc ((Rᴴ * R) ^ (l + 1)).trace
      = (((Rᴴ * R) ^ l * Rᴴ) * R).trace := by rw [pow_succ, Matrix.mul_assoc]
    _ = (R * (Rᴴ * R) ^ l * Rᴴ).trace := by
        rw [Matrix.trace_mul_comm ((Rᴴ * R) ^ l * Rᴴ) R, Matrix.mul_assoc]
    _ = ((R * Rᴴ) ^ (l + 1)).trace := by rw [hpow l]

private lemma trace_replicaPerm_condPullbackRaw {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.PosSemidef) (z : dB) {l : ℕ} (π : Equiv.Perm (Fin l)) :
    (Matrix.replicaPerm (d := dA × dB) π *
        tensorPower l ((condPullbackRaw σ z)ᴴ * condPullbackRaw σ z)).trace =
      (Matrix.replicaPerm (d := dA) π * tensorPower l (condMixedBlock σ z)).trace := by
  rw [tensorPower_def, tensorPower_def, Matrix.trace_replicaPerm_mul_piKronecker_const,
    Matrix.trace_replicaPerm_mul_piKronecker_const]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c hc ↦ ?_)
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, Multiset.mem_add,
    Multiset.mem_replicate] at hc
  rcases hc with hc | ⟨_, rfl⟩
  · have hc2 := Equiv.Perm.two_le_of_mem_cycleType hc
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, c = m + 1 := ⟨c - 1, by omega⟩
    rw [trace_pow_conjTranspose_mul, condPullbackRaw_mul_conjTranspose hσ]
  · simpa only [zero_add, pow_one, condPullbackRaw_mul_conjTranspose hσ] using
      trace_pow_conjTranspose_mul (condPullbackRaw σ z) 0

/-- When `0 < Re⟨z|σ_B|z⟩` for positive semidefinite `σ`, `condPullbackState σ z` is a density
matrix on `dA × dB`. -/
theorem isDensityMatrix_condPullbackState {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.PosSemidef) {z : dB} (hz : 0 < (σ.partialTraceLeft z z).re) :
    (condPullbackState σ z).IsDensityMatrix := by
  have hdiag := partialTraceLeft_diag_nonneg hσ z
  have hq : σ.partialTraceLeft z z = ((σ.partialTraceLeft z z).re : ℂ) :=
    Complex.ext rfl hdiag.2
  have hne : σ.partialTraceLeft z z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [condPullbackState_def, hq, ← Complex.ofReal_inv]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul
      (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hz.le, rfl⟩)
  · rw [condPullbackState_def, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm (condPullbackRaw σ z)ᴴ, condPullbackRaw_mul_conjTranspose hσ,
      trace_condMixedBlock, inv_mul_cancel₀ hne]

/-- Hilbert–Schmidt norm of `condPullbackState σ z` equals that of `normalizedCondMixedBlock σ z`.
-/
theorem hsNorm_condPullbackState {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    {z : dB} (hz : 0 < (σ.partialTraceLeft z z).re) :
    hsNorm (condPullbackState σ z) = hsNorm (normalizedCondMixedBlock σ z) := by
  have hd1 := (isDensityMatrix_condPullbackState hσ hz).isHermitian
  have hd2 := (isDensityMatrix_normalizedCondMixedBlock hσ hz).isHermitian
  have hsq : hsNorm (condPullbackState σ z) ^ 2 = hsNorm (normalizedCondMixedBlock σ z) ^ 2 := by
    rw [hsNorm_sq_of_isHermitian hd1, hsNorm_sq_of_isHermitian hd2, condPullbackState_def,
      normalizedCondMixedBlock_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Matrix.trace_smul, ← sq, ← sq,
      ← sq (condMixedBlock σ z)]
    rw [trace_pow_conjTranspose_mul (condPullbackRaw σ z) 1,
      condPullbackRaw_mul_conjTranspose hσ z]
  nlinarith [hsNorm_nonneg (condPullbackState σ z), hsNorm_nonneg (normalizedCondMixedBlock σ z)]

/-- Born outcome probability under `unnormScroogeGen σ` equals `q_z` times the Scrooge weight of
`condPullbackState σ z`. -/
theorem projOutcomeProb_eq_mul_scroogeWeight_condPullbackState
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : 0 < (σ.partialTraceLeft z z).re) (φ : dA × dB → ℂ) :
    projOutcomeProb (unnormScroogeGen σ φ) z =
      (σ.partialTraceLeft z z).re * scroogeWeight (condPullbackState σ z) φ := by
  have hdiag := partialTraceLeft_diag_nonneg hσ z
  have hq : σ.partialTraceLeft z z = ((σ.partialTraceLeft z z).re : ℂ) :=
    Complex.ext rfl hdiag.2
  rw [projOutcomeProb_unnormScroogeGen, scroogeWeight_def, condPullbackState_def, hq,
    ← Complex.ofReal_inv, scroogeOverlap_def, scroogeOverlap_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  field_simp [hz.ne']; rw [Complex.ofReal_re]

/-- Exact `l`-th moment of the projected outcome probability under `unnormScroogeGen σ`
(`arXiv:2601.00266v3`, App. D Eq. (1625)). -/
theorem integral_unnormScrooge_projOutcomeProb_pow [Nonempty dA] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : 0 < (σ.partialTraceLeft z z).re) (l : ℕ) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ l
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) =
      ((Fintype.card (dA × dB) : ℝ) ^ l /
        (l.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ)) *
        (σ.partialTraceLeft z z).re ^ l *
        ∑ π : Equiv.Perm (Fin l),
          ((Matrix.replicaPerm (d := dA) π *
            tensorPower l (normalizedCondMixedBlock σ z)).trace).re := by
  let R := condPullbackRaw σ z
  have hmom := factorial_mul_symSubspaceDim_mul_integral_scroogeOverlap_pow
    (Matrix.posSemidef_conjTranspose_mul_self R).isHermitian l
  have hden_pos :
      (0 : ℝ) < (l.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos l))
      (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos l))
  have hdiag := partialTraceLeft_diag_nonneg hσ z
  have hcond_eq : condMixedBlock σ z = ((σ.partialTraceLeft z z).re : ℂ) •
      normalizedCondMixedBlock σ z := by
    have hq : σ.partialTraceLeft z z = ((σ.partialTraceLeft z z).re : ℂ) :=
      Complex.ext rfl hdiag.2
    have hne : σ.partialTraceLeft z z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
    rw [normalizedCondMixedBlock_def, ← hq, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hsum_eq : ∑ π : Equiv.Perm (Fin l),
      ((Matrix.replicaPerm (d := dA × dB) π * tensorPower l (Rᴴ * R)).trace).re =
      (σ.partialTraceLeft z z).re ^ l * ∑ π : Equiv.Perm (Fin l),
        ((Matrix.replicaPerm (d := dA) π *
          tensorPower l (normalizedCondMixedBlock σ z)).trace).re := by
    refine (Finset.sum_congr rfl fun π _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    rw [trace_replicaPerm_condPullbackRaw hσ z, hcond_eq, tensorPower_smul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp_rw [projOutcomeProb_unnormScroogeGen σ _ z, mul_pow]
  rw [integral_const_mul]
  rw [show (∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        scroogeOverlap (Rᴴ * R) φ.val.ofLp ^ l
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) =
      (∑ π : Equiv.Perm (Fin l),
        ((Matrix.replicaPerm (d := dA × dB) π * tensorPower l (Rᴴ * R)).trace).re) /
        (l.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ) by
    rw [eq_div_iff hden_pos.ne', mul_comm]; exact hmom, hsum_eq]
  ring

/-- Lower bound on `E[p_z^l]` under `unnormScroogeGen σ` (`arXiv:2601.00266v3`, App. D
Eqs. (1625)–(1629)). -/
theorem integral_unnormScrooge_projOutcomeProb_pow_ge [Nonempty dA] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : 0 < (σ.partialTraceLeft z z).re) (l : ℕ) :
    ((Fintype.card (dA × dB) : ℝ) ^ l /
      (l.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) l : ℝ)) *
      (σ.partialTraceLeft z z).re ^ l *
      (1 + (Nat.choose l 2 : ℝ) * hsNorm (normalizedCondMixedBlock σ z) ^ 2) ≤
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ l
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) := by
  rw [integral_unnormScrooge_projOutcomeProb_pow hσ hz l]
  exact mul_le_mul_of_nonneg_left
    (sum_re_trace_replicaPerm_mul_tensorPower_ge (isDensityMatrix_normalizedCondMixedBlock hσ hz) l)
    (mul_nonneg (by positivity) (pow_nonneg hz.le l))

/-- Upper bound on `E[p_z^l]` under `unnormScroogeGen σ` (`arXiv:2601.00266v3`, App. D
Eq. (1629)). -/
theorem integral_unnormScrooge_projOutcomeProb_pow_le [Nonempty dA] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : 0 < (σ.partialTraceLeft z z).re) (l : ℕ)
    (hsmall : (Nat.choose l 2 : ℝ) * hsNorm (normalizedCondMixedBlock σ z) < 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ l
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      (σ.partialTraceLeft z z).re ^ l *
        (1 + (Nat.choose l 2 : ℝ) * hsNorm (normalizedCondMixedBlock σ z) ^ 2 /
          (1 - (Nat.choose l 2 : ℝ) * hsNorm (normalizedCondMixedBlock σ z))) := by
  simp_rw [projOutcomeProb_eq_mul_scroogeWeight_condPullbackState hσ hz, mul_pow]
  rw [integral_const_mul]
  have hd := isDensityMatrix_condPullbackState hσ hz
  have hhs := hsNorm_condPullbackState hσ hz
  exact mul_le_mul_of_nonneg_left
    (by simpa only [hhs] using integral_scroogeWeight_pow_le hd l (by rwa [hhs]))
    (pow_nonneg hz.le l)

/-- Continuity of each coordinate `φ ↦ unnormScroogeGen σ φ p` on the unit sphere. -/
theorem continuous_unnormScroogeGen_coord (σ : Matrix (dA × dB) (dA × dB) ℂ) (p : dA × dB) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      unnormScroogeGen σ φ.val.ofLp p) := by
  simp only [unnormScroogeGen_apply, scroogeDistortVec_apply, Matrix.mulVec, dotProduct]
  exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
    continuous_const.mul ((EuclideanSpace.proj q).continuous.comp continuous_subtype_val))

/-- Measurability of each matrix entry of `projectedMoment (unnormScroogeGen σ φ) k` on the
unit sphere. -/
theorem measurable_projectedMoment_entry (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ)
    (I J : Fin k → dA) :
    Measurable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      projectedMoment (unnormScroogeGen σ φ.val.ofLp) k I J) := by
  simp_rw [projectedMoment_apply, tensorPower_apply, condBlockProjector_apply, projOutcomeProb_def]
  refine Finset.measurable_sum Finset.univ fun zB _ ↦ ?_
  have hp : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      ∑ iA : dA, ‖unnormScroogeGen σ φ.val.ofLp (iA, zB)‖ ^ 2) :=
    continuous_finsetSum _ fun iA _ ↦ ((continuous_unnormScroogeGen_coord σ (iA, zB)).norm).pow 2
  have hpr : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      ∏ r : Fin k, unnormScroogeGen σ φ.val.ofLp (I r, zB) *
        star (unnormScroogeGen σ φ.val.ofLp (J r, zB))) :=
    continuous_finsetProd _ fun r _ ↦ (continuous_unnormScroogeGen_coord σ (I r, zB)).mul
      (continuous_star.comp (continuous_unnormScroogeGen_coord σ (J r, zB)))
  exact ((Complex.continuous_ofReal.measurable.comp hp.measurable).pow_const _).mul hpr.measurable

/-- Continuity of each matrix entry of `unnormalizedProjectedMoment q (unnormScroogeGen σ φ) k` on
the unit sphere. -/
theorem continuous_unnormalizedProjectedMoment_entry (q : dB → ℝ)
    (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) (I J : Fin k → dA) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      unnormalizedProjectedMoment q (unnormScroogeGen σ φ.val.ofLp) k I J) := by
  simp_rw [unnormalizedProjectedMoment_apply, tensorPower_apply, condBlockProjector_apply]
  exact continuous_finsetSum _ fun zB _ ↦ continuous_const.mul <|
    continuous_finsetProd _ fun r _ ↦ (continuous_unnormScroogeGen_coord σ (I r, zB)).mul
      (continuous_star.comp (continuous_unnormScroogeGen_coord σ (J r, zB)))

/-- Elementary binomial bound `2 * n.choose 2 ≤ n ^ 2`. -/
theorem two_mul_choose_two_le_sq_nat (n : ℕ) : 2 * Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) :=
    mul_comm 2 _ ▸ Nat.div_mul_le_self (n * (n - 1)) 2
  simpa [sq] using h1.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

/-- Expected trace-norm error between `projectedMoment` and `unnormalizedProjectedMoment` under
`unnormScroogeGen σ` (`arXiv:2601.00266v3`, App. D Eqs. (1619)–(1635)). -/
theorem integral_traceNorm_projectedMoment_sub_unnormalized_unnormScrooge_le
    [Nonempty dA] [Nonempty dB] {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        traceNorm (projectedMoment (unnormScroogeGen σ φ.val.ofLp) k -
          unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
            (unnormScroogeGen σ φ.val.ofLp) k)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) ≤
      3 * ((k - 1 : ℕ) : ℝ) * ∑ z : dB,
        (σ.partialTraceLeft z z).re * hsNorm (normalizedCondMixedBlock σ z) := by
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let q : dB → ℝ := fun z ↦ (σ.partialTraceLeft z z).re
  have hq_nn : ∀ z : dB, 0 ≤ q z := fun z ↦ (partialTraceLeft_diag_nonneg hσ z).1
  have hzero : ∀ z : dB, q z = 0 → ∀ᵐ φ ∂μS,
      projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z = 0 := fun z hz ↦
    Filter.Eventually.of_forall fun φ ↦ projOutcomeProb_unnormScroogeGen_eq_zero hσ hz φ.val.ofLp
  have hp_cont (z : dB) (l : ℕ) : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ l) := by
    simp_rw [projOutcomeProb_def]
    exact (continuous_finsetSum _ fun iA _ ↦
      ((continuous_unnormScroogeGen_coord σ (iA, z)).norm).pow 2).pow l
  have hmeas : AEStronglyMeasurable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      traceNorm (projectedMoment (unnormScroogeGen σ φ.val.ofLp) k -
        unnormalizedProjectedMoment q (unnormScroogeGen σ φ.val.ofLp) k)) μS :=
    continuous_traceNorm.comp_aestronglyMeasurable <|
      aestronglyMeasurable_matrix_of_entries fun I J ↦
        ((measurable_projectedMoment_entry σ k I J).sub
          (continuous_unnormalizedProjectedMoment_entry q σ k I J).measurable).aestronglyMeasurable
  refine (integral_traceNorm_projectedMoment_sub_unnormalized_le_of_nonneg hq_nn hk hzero hmeas
    (fun z ↦ integrable_of_continuous_sphere (hp_cont z 2))
    (fun z ↦ integrable_of_continuous_sphere (hp_cont z (2 * k - 2)))).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun z hz ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun z ↦
      mul_nonneg (by positivity) (mul_nonneg (hq_nn z) (hsNorm_nonneg _)))
  have hqz : 0 < q z := (Finset.mem_filter.mp hz).2
  have hd := isDensityMatrix_condPullbackState hσ hqz
  have hhs := hsNorm_condPullbackState hσ hqz
  let X : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 → ℝ :=
    fun φ ↦ scroogeWeight (condPullbackState σ z) φ.val.ofLp
  have hX_cont : Continuous X := continuous_scroogeWeight _
  have hp_eq (l : ℕ) : ∫ φ, projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ l ∂μS =
      q z ^ l * ∫ φ, X φ ^ l ∂μS := by
    simp_rw [projOutcomeProb_eq_mul_scroogeWeight_condPullbackState hσ hqz, mul_pow]
    exact integral_const_mul _ _
  have hhs_le : hsNorm (condPullbackState σ z) ≤ 1 / 4 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 k hk
    have := hsmall z; rw [← hhs] at this; nlinarith [hsNorm_nonneg (condPullbackState σ z)]
  have h1 : ∫ φ, projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ 2 ∂μS ≤
      (9 / 5 : ℝ) * q z ^ 2 := by
    rw [hp_eq 2, integral_scroogeWeight_sq hd]
    have hD : (Fintype.card (dA × dB) : ℝ) / ((Fintype.card (dA × dB) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have h17 : 1 + hsNorm (condPullbackState σ z) ^ 2 ≤ 17 / 16 := by
      nlinarith [hsNorm_nonneg (condPullbackState σ z)]
    have hprod : (Fintype.card (dA × dB) : ℝ) / ((Fintype.card (dA × dB) : ℝ) + 1) *
        (1 + hsNorm (condPullbackState σ z) ^ 2) ≤ 9 / 5 := by
      calc _ ≤ 1 * (17 / 16 : ℝ) := mul_le_mul hD h17 (by positivity) zero_le_one
        _ ≤ 9 / 5 := by norm_num
    nlinarith [sq_nonneg (q z)]
  set p := k - 1
  have h2p : 2 * k - 2 = 2 * p := by omega
  have h2 : 1 - 2 / q z ^ p * (∫ φ, projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ p ∂μS) +
      1 / q z ^ (2 * k - 2) *
        (∫ φ, projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ (2 * k - 2) ∂μS) ≤
      5 * (p : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2 := by
    rw [h2p, hp_eq p, hp_eq (2 * p)]
    have hq1 : 2 / q z ^ p * (q z ^ p * ∫ φ, X φ ^ p ∂μS) = 2 * ∫ φ, X φ ^ p ∂μS := by
      rw [div_eq_mul_inv, mul_assoc, mul_left_comm (q z ^ p)⁻¹,
        mul_inv_cancel_left₀ (pow_pos hqz p).ne']
    have hq2 : 1 / q z ^ (2 * p) * (q z ^ (2 * p) * ∫ φ, X φ ^ (2 * p) ∂μS) =
        ∫ φ, X φ ^ (2 * p) ∂μS := by
      rw [one_div, inv_mul_cancel_left₀ (pow_pos hqz (2 * p)).ne']
    rw [hq1, hq2]
    have hexp : 1 - 2 * (∫ φ, X φ ^ p ∂μS) + ∫ φ, X φ ^ (2 * p) ∂μS =
        ∫ φ, (1 - X φ ^ p) ^ 2 ∂μS := by
      have hsub := integral_quad_expand (a := fun φ ↦ X φ ^ (2 * p)) (b := fun φ ↦ X φ ^ p)
        (integrable_of_continuous_sphere (hX_cont.pow (2 * p)))
        (integrable_of_continuous_sphere (hX_cont.pow p)) 1
      have hpt : (fun φ ↦ (1 - X φ ^ p) ^ 2) = fun φ ↦ X φ ^ (2 * p) - 2 * X φ ^ p + 1 :=
        funext fun φ ↦ by simp only [pow_mul']; ring
      rw [hpt, hsub]; ring
    rw [hexp, ← hhs]
    refine integral_one_sub_scroogeWeight_pow_sq_le hd p ?_
    have hch : (2 * Nat.choose (2 * p) 2 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      have hle : (2 * p) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact_mod_cast (two_mul_choose_two_le_sq_nat (2 * p)).trans (hle.trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_right hch (hsNorm_nonneg _)).trans (by rw [hhs]; exact hsmall z)
  refine (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity), show ((9 / 5 : ℝ) * q z ^ 2) *
      (5 * (p : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2) =
      (3 * (p : ℝ) * (q z * hsNorm (normalizedCondMixedBlock σ z))) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (by positivity) (mul_nonneg hqz.le (hsNorm_nonneg _)))]

end BipartiteUnnormScrooge

end Papers.arxiv_2601_00266
